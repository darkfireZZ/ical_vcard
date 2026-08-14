#!/bin/sh
#
# Runs every check this project gates on, in order of increasing cost, and stops at the first
# failure. Exits with the status of the check that failed, or 0 if all of them passed.
#
# The hooks in .githooks/ run this script. Enable the hooks once per clone:
#
#     git config core.hooksPath .githooks
#
# The toolchain the checks run on is pinned in rust-toolchain.toml, because rustc, clippy, rustfmt
# and rustdoc all change their diagnostics between releases.
#
# `cargo test` is deliberately not reproducible: proptest draws a fresh seed every run, which is
# the point of property testing. Cases it finds are recorded in proptest-regressions/.

set -eu

cd "$(dirname "$0")"

run() {
    printf '\n=== %s\n' "$*"

    set +e
    "$@"
    status=$?
    set -e

    if [ "$status" -ne 0 ]; then
        printf '\nFAILED (exit %s): %s\n' "$status" "$*" >&2
        exit "$status"
    fi
}

# Formatting. Cheapest, and needs no compilation.
run cargo fmt --check

# Lints, and a type check of every target. Subsumes `cargo check`.
run cargo clippy --all-targets -- -D warnings

# Codegen. Catches post-monomorphisation errors that a check-only build cannot see.
run cargo build

# Unit tests, integration tests and doctests.
run cargo test

# Documentation, including private items, so that internal doc links are checked too.
run env RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --document-private-items

# Documentation as published. Catches public docs that link to private items, which the run above
# accepts because there everything is documented.
run env RUSTDOCFLAGS="-D warnings" cargo doc --no-deps

printf '\nAll checks passed.\n'
