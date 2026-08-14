//! Line folding and unfolding.
//!
//! Implements the folding (and unfolding) procedure described in [section 3.1 of RFC
//! 5545][rfc5545sec3_1] and [section 3.2 of RFC 6350][rfc6350sec3_2].
//!
//! [rfc5545sec3_1]: https://www.rfc-editor.org/rfc/rfc5545#section-3.1
//! [rfc6350sec3_2]: https://www.rfc-editor.org/rfc/rfc6350#section-3.2

use {
    crate::ParseError,
    std::{
        cmp,
        io::{self, Read, Write},
        str,
    },
};

/// The default maximum length of an unfolded line, in bytes.
///
/// Chosen to sit comfortably above any legitimate content line, including the base64 payload of an
/// inline `PHOTO` or `ATTACH` property, while still bounding the memory that a hostile input can
/// make the parser allocate. Override it with
/// [`Parser::max_line_length()`](crate::Parser::max_line_length).
pub const DEFAULT_MAX_LINE_LENGTH: usize = 16 * 1024 * 1024;

/// The capacity that the line buffer grows to on its first allocation.
const MIN_BUFFER_CAPACITY: usize = 64;

/// Indicates that a line did not fit within [`LineBuffer::max_line_length`].
#[derive(Debug)]
struct LineTooLong {
    limit: usize,
}

impl From<LineTooLong> for ParseError {
    fn from(err: LineTooLong) -> Self {
        Self::LineTooLong { limit: err.limit }
    }
}

/// The buffer that an unfolded line is read into.
///
/// Bounds its own length, so that reading a line uses an amount of memory that does not depend on
/// the size of the input.
#[derive(Debug)]
struct LineBuffer {
    buffer: Vec<u8>,
    max_line_length: usize,
    /// Latches once a push exceeded `max_line_length`, after which the buffer holds no allocation
    /// and refuses every push.
    ///
    /// [`LineBuffer::clear()`] deliberately does not reset this. Once a line has been cut short,
    /// the reader gives up rather than resuming at the start of the next one. Resuming would be
    /// possible, by discarding bytes until the next line break, but it is not implemented.
    exceeded: bool,
}

impl LineBuffer {
    fn new(max_line_length: usize) -> Self {
        Self {
            buffer: Vec::new(),
            max_line_length,
            exceeded: false,
        }
    }

    /// Appends `byte` to the buffer.
    ///
    /// Capacity grows in doubling steps clamped to `max_line_length`, so the buffer never requests
    /// more capacity than the limit permits. The limit check sits on the growth path rather than
    /// on every push, so it costs one comparison per byte and stops firing once the capacity has
    /// settled.
    ///
    /// Once the limit has been exceeded the allocation is released, because the line that was cut
    /// short is never read again. Freeing it leaves the buffer empty, which means every later push
    /// takes the growth path and is refused there, so the buffer cannot start filling up again.
    ///
    /// # Errors
    ///
    /// Fails if the buffer already holds `max_line_length` bytes, or if a previous push already
    /// exceeded the limit.
    fn push(&mut self, byte: u8) -> Result<(), LineTooLong> {
        if self.buffer.len() == self.buffer.capacity() {
            if self.exceeded || self.buffer.len() >= self.max_line_length {
                self.exceeded = true;
                self.buffer = Vec::new();
                return Err(LineTooLong {
                    limit: self.max_line_length,
                });
            }

            let target = cmp::min(
                self.max_line_length,
                cmp::max(
                    self.buffer.capacity().saturating_mul(2),
                    MIN_BUFFER_CAPACITY,
                ),
            );
            self.buffer.reserve_exact(target - self.buffer.len());
        }

        self.buffer.push(byte);
        Ok(())
    }

    /// Empties the buffer, keeping its capacity and its `exceeded` flag.
    fn clear(&mut self) {
        self.buffer.clear();
    }

    /// Changes the limit, dropping the allocation so that the capacity cannot outlive a lower
    /// limit.
    ///
    /// Discarding the buffered bytes is safe because [`UnfoldingReader::read_line()`] clears the
    /// buffer before filling it, so between two calls the contents are the previously returned
    /// line and no longer needed. The `exceeded` flag is deliberately kept, since a reader that
    /// has given up must not come back to life when the limit is changed.
    fn set_max_line_length(&mut self, max_line_length: usize) {
        self.buffer = Vec::new();
        self.max_line_length = max_line_length;
    }

    fn is_empty(&self) -> bool {
        self.buffer.is_empty()
    }

    /// Whether a line has exceeded `max_line_length`, which makes the buffer permanently unusable.
    fn has_exceeded(&self) -> bool {
        self.exceeded
    }

    /// Returns the buffered line.
    ///
    /// # Errors
    ///
    /// Fails if the buffered bytes are not valid UTF-8.
    fn as_str(&self) -> Result<&str, str::Utf8Error> {
        str::from_utf8(&self.buffer)
    }
}

/// Unfolding implementation.
///
/// # Usage
///
/// This is implemented as a streaming iterator. Call [`UnfoldingReader::next_line()`] to get a
/// reference to the next unfolded line. That reference will only be valid until
/// [`UnfoldingReader::next_line()`] as it takes a mutable borrow of the [`UnfoldingReader`].
///
/// This implementation will correctly restore lines that were folded in the middle of a UTF-8
/// multi-octet sequence.
///
/// # Security
///
/// [`UnfoldingReader::next_line()`] reads an entire unfolded line into memory, so the length of a
/// line is bounded by [`UnfoldingReader::max_line_length()`]. The buffer never requests more
/// capacity than that limit, which bounds the memory held by an [`UnfoldingReader`].
///
/// A line that exceeds the limit ends the reader: it reports [`ParseError::LineTooLong`] once and
/// yields nothing afterwards. Resuming at the start of the next line would be possible, by
/// discarding bytes until the next line break, but it is not implemented.
#[derive(Debug)]
pub struct UnfoldingReader<R: Read> {
    reader: io::Bytes<R>,
    buffer: LineBuffer,
    overflow: Option<u8>,
}

impl<R: Read> UnfoldingReader<R> {
    /// Creates a new [`UnfoldingReader`].
    ///
    /// The maximum line length defaults to [`DEFAULT_MAX_LINE_LENGTH`].
    #[allow(
        clippy::unbuffered_bytes,
        reason = "Buffering is left to the caller, who knows whether the reader needs it. Both \
                  `Parser` and `Writer` document this."
    )]
    pub fn new(reader: R) -> Self {
        Self {
            reader: reader.bytes(),
            buffer: LineBuffer::new(DEFAULT_MAX_LINE_LENGTH),
            overflow: None,
        }
    }

    /// Sets the maximum length in bytes of a single unfolded line.
    ///
    /// Defaults to [`DEFAULT_MAX_LINE_LENGTH`]. Pass [`usize::MAX`] to lift the limit, which
    /// restores unbounded memory use. See [Security](UnfoldingReader#security) for more
    /// information.
    #[must_use]
    pub fn max_line_length(mut self, max_line_length: usize) -> Self {
        self.buffer.set_max_line_length(max_line_length);
        self
    }
}

impl<R: Read> UnfoldingReader<R> {
    /// Reads and returns the next line
    ///
    /// Returns [`None`] once the input is exhausted, and also once a line has exceeded
    /// [`UnfoldingReader::max_line_length()`].
    ///
    /// # Errors
    ///
    /// Fails if the underlying [`Read`] returns an error, if invalid UTF-8 is encountered, or if a
    /// line is longer than [`UnfoldingReader::max_line_length()`].
    pub fn next_line(&mut self) -> Option<Result<&str, ParseError>> {
        if self.buffer.has_exceeded() {
            return None;
        }

        match self.read_line() {
            Ok(true) => Some(self.buffer.as_str().map_err(|err| {
                ParseError::IoError(io::Error::new(io::ErrorKind::InvalidData, err))
            })),
            Ok(false) => None,
            Err(err) => Some(Err(err)),
        }
    }

    /// Reads the next unfolded line into the buffer.
    ///
    /// Returns whether a line was read. A line was read even if it is empty, so this is not the
    /// same as the buffer being non-empty.
    ///
    /// # Errors
    ///
    /// Fails if the underlying [`Read`] returns an error, or if the line is longer than the
    /// maximum line length.
    fn read_line(&mut self) -> Result<bool, ParseError> {
        #[derive(Eq, PartialEq)]
        enum State {
            None,
            /// A CR was read, but it is not yet known whether it terminates a line. It does if the
            /// next byte is an LF, otherwise it is line content.
            Cr,
            /// The bytes just read terminated a line, either as CRLF or as a lone LF.
            Terminated,
        }

        self.buffer.clear();

        let mut state = State::None;
        // Whether a line terminator was consumed during this call. This cannot be recovered from
        // `state` alone: unfolding resets the state to `State::None`, so a line that ends in a
        // terminator followed by a fold marker would otherwise look like it never ended.
        let mut terminated = false;

        // The byte that ended the previous line was already read from the reader. Replaying it in
        // front of the remaining bytes lets it go through the same classification as every other
        // byte.
        let overflow = self.overflow.take().map(Ok);

        for byte in overflow.into_iter().chain(&mut self.reader) {
            let byte = byte.map_err(ParseError::IoError)?;

            match state {
                State::None => {
                    if byte == b'\r' {
                        state = State::Cr;
                    } else if byte == b'\n' {
                        state = State::Terminated;
                        terminated = true;
                    } else {
                        self.buffer.push(byte)?;
                    }
                }
                State::Cr => {
                    if byte == b'\n' {
                        state = State::Terminated;
                        terminated = true;
                    } else if byte == b'\r' {
                        self.buffer.push(b'\r')?;
                    } else {
                        self.buffer.push(b'\r')?;
                        self.buffer.push(byte)?;
                        state = State::None;
                    }
                }
                State::Terminated => {
                    if byte == b' ' || byte == b'\t' {
                        state = State::None;
                    } else {
                        self.overflow = Some(byte);
                        return Ok(true);
                    }
                }
            }
        }

        if state == State::Cr {
            self.buffer.push(b'\r')?;
        }

        Ok(!self.buffer.is_empty() || terminated)
    }
}

const FOLDING_LINE_LENGTH: usize = 75;

/// Writes lines to a [`Write`] and folds them as necessary.
///
/// Guarantees that only valid UTF-8 is written to the underlying [`Write`].
#[derive(Debug)]
pub struct FoldingWriter<W: Write> {
    writer: W,
    current_line_length: u8,
}

impl<W: Write> FoldingWriter<W> {
    /// Create a new [`FoldingWriter`].
    pub fn new(writer: W) -> Self {
        Self {
            writer,
            current_line_length: 0,
        }
    }

    /// Appends a string to the current line.
    ///
    /// Expects that the first character of the string is not a space (`' '`) and not a tab (`'\t'`)
    /// and that the string contains no control characters other than tabs. This function will
    /// behave unexpectedly if above conditions are not met.
    ///
    /// # Errors
    ///
    /// Fails if the underlying [`Write`] returns an error.
    pub fn write(&mut self, mut string: &str) -> io::Result<()> {
        debug_assert!(!string.starts_with([' ', '\t']));
        debug_assert!(!string.bytes().any(crate::is_control));

        while string.len() + usize::from(self.current_line_length) > FOLDING_LINE_LENGTH {
            let fold_index = floor_char_boundary(
                string,
                FOLDING_LINE_LENGTH - usize::from(self.current_line_length),
            );

            self.writer.write_all(&string.as_bytes()[..fold_index])?;
            string = &string[fold_index..];

            self.writer.write_all(b"\r\n ")?;
            self.current_line_length = 1;
        }

        self.current_line_length += u8::try_from(string.len())
            .expect("string.len() + self.current_line_length <= FOLDING_LINE_LENGTH = 75");
        self.writer.write_all(string.as_bytes())
    }

    /// Ends the current line.
    ///
    /// # Errors
    ///
    /// Fails if the underlying [`Write`] returns an error.
    pub fn end_line(&mut self) -> io::Result<()> {
        self.current_line_length = 0;
        self.writer.write_all(b"\r\n")
    }

    /// Calls flush on the underlying [`Write`] instance.
    pub fn flush(&mut self) -> io::Result<()> {
        self.writer.flush()
    }

    /// Returns a reference to the inner [`Write`].
    pub fn inner(&self) -> &W {
        &self.writer
    }

    /// Returns a mutable reference to the inner [`Write`].
    pub fn inner_mut(&mut self) -> &mut W {
        &mut self.writer
    }

    /// Returns the inner [`Write`].
    pub fn into_inner(self) -> W {
        self.writer
    }
}

// TODO replace all uses of this function with std::str::floor_char_boundary()
// as soon as it is stable
/// Finds the smallest char boundary `<= index`.
fn floor_char_boundary(s: &str, index: usize) -> usize {
    let mut char_boundary = index;

    while !s.is_char_boundary(char_boundary) {
        char_boundary -= 1;
    }

    char_boundary
}

#[cfg(test)]
#[allow(
    clippy::unwrap_used,
    reason = "A test that unwraps a value it expects to be there fails by panicking, which is \
              exactly what should happen"
)]
mod tests {
    mod unfold {
        use crate::{folding::UnfoldingReader, ParseError};

        #[test]
        fn empty() {
            assert!(UnfoldingReader::new("".as_bytes()).next_line().is_none());
        }

        #[test]
        fn first_line_empty() {
            let file_crlf = "\r\nsecond line is not empty";
            let file_lf = "\nsecond line is not empty";

            let expected_line_1 = "";
            let expected_line_2 = "second line is not empty";

            let mut reader_crlf = UnfoldingReader::new(file_crlf.as_bytes());
            let mut reader_lf = UnfoldingReader::new(file_lf.as_bytes());

            let actual_line_1_crlf = reader_crlf.next_line().unwrap().unwrap().to_owned();
            let actual_line_1_lf = reader_lf.next_line().unwrap().unwrap().to_owned();
            assert_eq!(actual_line_1_crlf, expected_line_1);
            assert_eq!(actual_line_1_lf, expected_line_1);

            let actual_line_2_crlf = reader_crlf.next_line().unwrap().unwrap().to_owned();
            let actual_line_2_lf = reader_lf.next_line().unwrap().unwrap().to_owned();
            assert_eq!(actual_line_2_crlf, expected_line_2);
            assert_eq!(actual_line_2_lf, expected_line_2);

            assert!(reader_crlf.next_line().is_none());
            assert!(reader_lf.next_line().is_none());
        }

        #[test]
        fn just_newlines() {
            for num_lines in [0, 1, 2, 3, 4, 7, 14, 543, 2345] {
                let file_crlf = "\r\n".repeat(num_lines);
                let file_lf = "\n".repeat(num_lines);
                let mut reader_crlf = UnfoldingReader::new(file_crlf.as_bytes());
                let mut reader_lf = UnfoldingReader::new(file_lf.as_bytes());

                let mut counter = 0;
                while let Some(next_line) = reader_crlf.next_line() {
                    assert!(next_line.unwrap().is_empty());
                    counter += 1;
                }
                assert_eq!(counter, num_lines);

                let mut counter = 0;
                while let Some(next_line) = reader_lf.next_line() {
                    assert!(next_line.unwrap().is_empty());
                    counter += 1;
                }
                assert_eq!(counter, num_lines);
            }
        }

        #[test]
        fn just_newlines_mixed() {
            let file = "\r\n\n\r\r\n\n\r";
            let expected = vec!["", "", "\r", "", "\r"];
            let mut unfold = UnfoldingReader::new(file.as_bytes());
            let mut unfolded = vec![];
            while let Some(line) = unfold.next_line() {
                unfolded.push(line.unwrap().to_string());
            }
            assert_eq!(unfolded, expected);
        }

        #[test]
        fn single_line_spaces() {
            let expected = "NOTE:This is a long description that exists on a long line.";

            let folded_crlf =
                "NOTE:This is a long descrip\r\n tion that\r\n  exists o\r\n n a long line.";
            let folded_lf = "NOTE:This is a long descrip\n tion that\n  exists o\n n a long line.";

            let mut unfold_crlf = UnfoldingReader::new(folded_crlf.as_bytes());
            let mut unfold_lf = UnfoldingReader::new(folded_lf.as_bytes());

            assert_eq!(unfold_crlf.next_line().unwrap().unwrap(), expected);
            assert_eq!(unfold_lf.next_line().unwrap().unwrap(), expected);
            assert!(unfold_crlf.next_line().is_none());
            assert!(unfold_lf.next_line().is_none());
        }

        #[test]
        fn single_line_tabs() {
            let expected = "NOTE:This is a long description that exists on a long line.";

            let folded =
                "NOTE:This is a long descrip\r\n\ttion that\r\n\t exists o\r\n\tn a long line.";

            let mut unfold = UnfoldingReader::new(folded.as_bytes());

            assert_eq!(unfold.next_line().unwrap().unwrap(), expected);
            assert!(unfold.next_line().is_none());
        }

        #[test]
        fn invalid_utf8_0() {
            let expected = "愿原力与你同在";

            let shitty_vcard = {
                let mut builder = Vec::new();
                builder.extend_from_slice("愿原力".as_bytes());
                builder.push(228);
                builder.extend_from_slice(b"\r\n\t");
                builder.push(184);
                builder.push(142);
                builder.extend_from_slice("你同在".as_bytes());
                builder
            };

            let mut unfold = UnfoldingReader::new(shitty_vcard.as_slice());

            assert_eq!(unfold.next_line().unwrap().unwrap(), expected);
            assert!(unfold.next_line().is_none());
        }

        #[test]
        fn invalid_utf8_1() {
            let not_so_funny =
                ['\u{f0}', '\u{9f}', '\r', '\n', '\t', '\u{98}', '\u{82}'].map(|c| c as u8);

            let mut reader = UnfoldingReader::new(not_so_funny.as_slice());
            let unfolded = reader.next_line().unwrap().unwrap();

            assert_eq!(unfolded, "😂");
        }

        #[test]
        fn multiple_lines() {
            let folded = "\
NOTE:This is a long descrip\r
\ttion that exists o\r
 n a long line.\r
NOTE:And here goes another\r
  long description on anoth\r
\ter long line.";

            let unfolded = [
                "NOTE:This is a long description that exists on a long line.",
                "NOTE:And here goes another long description on another long line.",
            ];

            let mut reader = UnfoldingReader::new(folded.as_bytes());
            for expected in unfolded {
                let actual = reader.next_line().unwrap().unwrap();
                assert_eq!(actual, expected);
            }
            assert!(reader.next_line().is_none());
        }

        #[test]
        fn a_bunch_of_crlfs() {
            let expected_count = 10;

            let mut counter = 0;

            let string = "\r\n".repeat(expected_count);
            let mut reader = UnfoldingReader::new(string.as_bytes());
            while let Some(next_line) = reader.next_line() {
                assert_eq!(next_line.unwrap(), "");
                counter += 1;
            }

            assert_eq!(counter, expected_count);
        }

        #[test]
        fn double_cr() {
            let file = "\r\r\nxx";
            let expected = vec!["\r", "xx"];

            let mut unfold = UnfoldingReader::new(file.as_bytes());
            let mut unfolded = vec![];
            while let Some(line) = unfold.next_line() {
                unfolded.push(line.unwrap().to_string());
            }
            assert_eq!(unfolded, expected);
        }

        /// A line at the limit is still returned. Only a longer one is rejected.
        #[test]
        fn line_at_max_line_length() {
            let file = format!("{}\r\n", "a".repeat(10));
            let mut unfold = UnfoldingReader::new(file.as_bytes()).max_line_length(10);

            assert_eq!(unfold.next_line().unwrap().unwrap(), "a".repeat(10));
            assert!(unfold.next_line().is_none());
        }

        /// Exceeding the limit is reported once, after which the reader yields nothing. The rest
        /// of the line cannot be skipped without reading an unbounded number of bytes.
        #[test]
        fn line_over_max_line_length_is_terminal() {
            let file = "a".repeat(100);
            let mut unfold = UnfoldingReader::new(file.as_bytes()).max_line_length(10);

            assert!(matches!(
                unfold.next_line(),
                Some(Err(ParseError::LineTooLong { limit: 10 }))
            ));
            assert!(unfold.next_line().is_none());
            assert!(unfold.next_line().is_none());
        }

        /// The limit applies to the unfolded length. A logical line assembled from many short
        /// physical lines is bounded just the same.
        #[test]
        fn max_line_length_applies_after_unfolding() {
            let mut file = String::from("aaaaaaaaaa");
            for _ in 0..19 {
                file.push_str("\r\n aaaaaaaaaa");
            }
            file.push_str("\r\n");

            let mut unfold = UnfoldingReader::new(file.as_bytes()).max_line_length(50);

            assert!(matches!(
                unfold.next_line(),
                Some(Err(ParseError::LineTooLong { limit: 50 }))
            ));
        }

        /// Changing the limit must not revive a reader that has already given up.
        #[test]
        fn max_line_length_does_not_reset_exceeded() {
            let file = "a".repeat(100);
            let mut unfold = UnfoldingReader::new(file.as_bytes()).max_line_length(10);

            assert!(matches!(
                unfold.next_line(),
                Some(Err(ParseError::LineTooLong { limit: 10 }))
            ));

            let mut unfold = unfold.max_line_length(1000);
            assert!(unfold.next_line().is_none());
        }

        /// The limit counts unfolded content, so a folded line whose content sits exactly at the
        /// limit is still returned, no matter how many physical lines it is spread over.
        #[test]
        fn folded_line_at_max_line_length() {
            let file = "a\r\n\t".repeat(10);
            let mut unfold = UnfoldingReader::new(file.as_bytes()).max_line_length(10);

            assert_eq!(unfold.next_line().unwrap().unwrap(), "a".repeat(10));
            assert!(unfold.next_line().is_none());
        }

        /// A file may end with a fold marker whose continuation is empty. The line that the
        /// marker continues still exists, even if unfolding leaves it empty.
        #[test]
        fn trailing_fold_marker() {
            let expected = vec!["a", ""];

            for file in ["a\n\n ", "a\r\n\r\n ", "a\n\n\t", "a\r\n\r\n\t"] {
                let mut unfold = UnfoldingReader::new(file.as_bytes());
                let mut unfolded = vec![];
                while let Some(line) = unfold.next_line() {
                    unfolded.push(line.unwrap().to_string());
                }
                assert_eq!(unfolded, expected, "unexpected unfolding of {file:?}");
            }
        }
    }

    mod fold {
        use {crate::folding::FoldingWriter, std::str};

        #[test]
        fn empty() {
            let mut buffer = Vec::new();

            let mut writer = FoldingWriter::new(&mut buffer);
            for _ in 0..100 {
                writer.write("").unwrap();
            }

            assert!(buffer.is_empty());
        }

        #[test]
        fn write_75_bytes() {
            let before = "abcdefghijklmno".repeat(5);
            assert_eq!(before.len(), 75);

            let after = {
                let mut buffer = Vec::new();
                let mut writer = FoldingWriter::new(&mut buffer);
                writer.write(&before).unwrap();
                str::from_utf8(&buffer).unwrap().to_owned()
            };

            assert_eq!(after, before);
        }

        #[test]
        fn write_once_ascii() {
            let first_line = "abcde".repeat(15);
            assert_eq!(first_line.len(), 75);

            let line = "ab".repeat(37);
            assert_eq!(line.len(), 74);

            let folded_line = {
                let mut folded_line = line.clone();
                folded_line.push_str("\r\n ");
                folded_line
            };

            let last_line = "this is the last line...";

            for num_lines in [1, 2, 3, 4, 5, 10, 20, 33, 47, 98, 155, 200] {
                let file = {
                    let mut file = String::new();
                    file.push_str(&first_line);
                    file.push_str(&line.repeat(num_lines - 1));
                    file.push_str(last_line);
                    file
                };

                let expected = {
                    let mut expected = String::new();
                    expected.push_str(&first_line);
                    expected.push_str("\r\n ");
                    expected.push_str(&folded_line.repeat(num_lines - 1));
                    expected.push_str(last_line);
                    expected
                };

                let actual = {
                    let mut buffer = Vec::new();
                    let mut writer = FoldingWriter::new(&mut buffer);
                    writer.write(&file).unwrap();
                    str::from_utf8(&buffer).unwrap().to_owned()
                };

                assert_eq!(actual, expected);
            }
        }

        #[test]
        fn write_once_utf8() {
            let num_chars_on_last_line = 7;

            let line = {
                // 🧪 is 4 bytes long, 18 * 4 = 72 bytes should be on each line
                let mut line = "🧪".repeat(18);
                line.push_str("\r\n ");
                line
            };

            let last_line = "🧪".repeat(num_chars_on_last_line);

            for num_lines in [1, 2, 3, 4, 5, 11, 54, 101] {
                let file = "🧪".repeat(18 * num_lines + num_chars_on_last_line);

                let expected = {
                    let mut expected = line.repeat(num_lines);
                    expected.push_str(&last_line);
                    expected
                };

                let actual = {
                    let mut buffer = Vec::new();
                    let mut writer = FoldingWriter::new(&mut buffer);
                    writer.write(&file).unwrap();
                    str::from_utf8(&buffer).unwrap().to_owned()
                };

                assert_eq!(actual, expected);
            }
        }
    }

    mod proptests {
        use {
            crate::{FoldingWriter, UnfoldingReader},
            proptest::{collection, prop_assert, prop_assert_eq, proptest},
            std::str,
        };

        /// A regex that will match any line that can be written by a [`FoldingWriter`].
        ///
        /// See [`FoldingWriter::write`] for more information.
        const VALID_LINE: &str = r"(?:[^\p{C} ][\P{C}\t]*)?";

        proptest! {
            #[test]
            fn folding_is_correct(lines in collection::vec(VALID_LINE, 1..100)) {
                let written = {
                    let mut buffer = Vec::new();
                    let mut writer = FoldingWriter::new(&mut buffer);
                    for line in &lines {
                        writer.write(line).unwrap();
                        writer.end_line().unwrap();
                    }

                    str::from_utf8(&buffer).unwrap().to_owned()
                };

                let mut previous_line_length = 0;
                for line in written.split("\r\n") {
                    assert!(line.len() <= 75);

                    // if the line is folded
                    if line.starts_with([' ', '\t']) {
                        let first_char_len = line[1..].chars().next().map_or(0, char::len_utf8);
                        assert!(first_char_len + previous_line_length > 75);
                    }

                    previous_line_length = line.len();
                }
            }
        }

        proptest! {
            #[test]
            fn fold_and_unfold_random(lines in collection::vec(VALID_LINE, 1..100)) {
                let written = {
                    let mut buffer = Vec::new();
                    let mut writer = FoldingWriter::new(&mut buffer);
                    for line in &lines {
                        writer.write(line).unwrap();
                        writer.end_line().unwrap();
                    }
                    prop_assert!(str::from_utf8(&buffer).is_ok());
                    buffer
                };

                let mut reader = UnfoldingReader::new(written.as_slice());
                for original_line in &lines {
                    let read_line = reader.next_line().unwrap().unwrap();
                    prop_assert_eq!(read_line, original_line);
                }

                prop_assert!(reader.next_line().is_none());
            }
        }
    }
}
