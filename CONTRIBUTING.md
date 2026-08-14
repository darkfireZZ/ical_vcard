# Contributing

Thank you for taking an interest in this crate. Contributions are genuinely welcome, whatever their
size: a bug report, a question, a typo in a doc comment, or a change to the parser itself are all
appreciated. If you are unsure whether an idea fits, open an issue and ask. That is never a bother.

## Setting up

You need [rustup]. The toolchain is pinned in [rust-toolchain.toml](./rust-toolchain.toml) and
rustup installs it on demand, so there is nothing else to set up.

## Running the checks

```sh
./check.sh
```

The script runs every check this project gates on and stops at the first failure.

To have the checks run automatically before every commit and every push:

```sh
git config core.hooksPath .githooks
```

That is needed once per clone, because git does not version control `.git/hooks`. An individual run
can be skipped with `git commit --no-verify` or `git push --no-verify`.

## Documentation

Every public item needs a doc comment, and the checks fail without one. Documentation for private
items is checked too, including the links inside it.

## Tests

`cargo test` is deliberately not reproducible. The property tests draw a fresh random seed on every
run, which is what makes them worth having. When a run discovers a failing case, proptest records
it under [proptest-regressions/](./proptest-regressions); please include those files in your change
so the case is kept.

## Changelog

Add an entry to the `[Unreleased]` section of [CHANGELOG.md](./CHANGELOG.md) for anything a user of
the crate would notice, following [Keep a Changelog][keep_a_changelog]. Purely internal changes do
not need one.

## Sending changes

The repository lives at <https://codeberg.org/darkfire/ical_vcard>. Open a pull request there.
Commit messages are short and in the imperative mood, matching the existing history.

[keep_a_changelog]: https://keepachangelog.com/en/1.1.0/
[rustup]: https://rustup.rs
