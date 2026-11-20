# Re-verification of PR #607 at head fdb023dd

Status: independent verification, awaiting the owner's review. Recorded as written. The answer to each finding is in the last section.

Date: 2026-11-12. AuthorityEffect: None. This file checks the section "Answer to the findings" of
`docs/overclaim/reviews/2026-11-12_pr-607-final-head-verification.md` against the code at fdb023dd.
It reruns the attacks of the previous round against the new rules and tries new attacks against the
new code only. I assumed each answer might be wrong and tested it.

## Heads

| item | value |
|---|---|
| verified head | `fdb023dd904bde27b301d8b7845270ec7820ebdd` (`git rev-parse HEAD` in a new detached worktree) |
| range | 5bc96b86..fdb023dd: 6c65dab2 (R9), 0f3ceb81 (harness), fdb023dd (harness follow-up, mutation record, companions, answers); 21 files |
| base for R9 attacks | 6e4f3244 (as in the previous round) |
| base for gates | 54222f1d |
| tools | rustc 1.97.0 (2d8144b78 2026-07-07), cargo 1.97.0, Python 3.13.18 |
| run rules | `--offline`, own `CARGO_TARGET_DIR` (deleted at the end), no write switches set, `python3 -I -X utf8`, no `prepare` run, nothing committed or pushed |

`evidence/least_action/verification.json` is not changed in this range. The record still comes from
the 823cc348 harness run, and `--check` passes on it. This is the stated limit that the record does not
hash the harness code.

## Each answer checked

| finding | verdict | evidence |
|---|---|---|
| P2-1 | **true** | `scripts/overclaim_scan.py:1044-1048` refuses a row whose sources list more than one `Cargo.toml`. `rust_dir_files` (`:855-868`) lists every `Cargo.toml` at any depth, so a folder with other crates under it cannot pass the completeness check either. The test `test_r9_a_row_binds_one_crate_not_a_parent_of_crates` is at `scripts/test_overclaim_scan.py:623`. N29 and N29b now give HIGH with "sources list 27 Cargo.toml files". X13 (a second `Cargo.toml` under `variety_graph`, listed in the row) gives HIGH with "sources list 2 Cargo.toml files". A mutant that weakens the rule to "at most 99" is killed. |
| P3-1 | **partly** | The plain forms are refused. R9 does this through `rust_compile_reads` (`overclaim_scan.py:939-962`) and `rust_target_path_problem` (`:965-983`, called at `:1057`). N8, N9, N33, X10 and X11 give HIGH. The harness does this through `forbidden_source_forms` (`code/rust/src/least_action_replay/lib.rs:1672-1709`, called at `:1749`). B6, B6b, B7 and B7b now exit 1. The stated limits are in `evidence/least_action/README.md:256-259` (manifest paths for the harness, dependency includes for both): B8 and B9 still exit 0. But the answer says each tool "refuses `include!` and `#[path]`", and that does not hold for forms rustc 1.97 compiles. Both tools pass `include!` renamed by `use`, `#[r#path = ...]`, `#[path /* c */ = ...]`, a `path` attribute made by a macro, and `cfg_attr` with a `]` in its predicate (X2-X5, X16; HX2-HX5, HX8, HX10). See finding P3-1 below. |
| P3-2 | **true as scoped** | `RUST_INCLUDE_USE` and `RUST_INCLUDE_ARG` (`overclaim_scan.py:116-117`) read any delimiter, a trailing comma and spaces before `!`. Raw strings, `concat!`, absolute paths and escaping paths are refused (`:950-958`). N2-N7 and N10 now give HIGH. The same forms are read as in `include_literals` (`lib.rs:1613-1665`). Two forms are not read by either tool: `include_str!` renamed by `use` (X1, HX1), and a block comment between the name and `!` (X15, HX7). The answer does not claim them, but the commit title of 6c65dab2 says "every include form". |
| P3-3 | **partly** | R9 is true. `overclaim_scan.py:1100-1102` refuses an `errors` value that is not `[]` (a18, N18, N19 give HIGH). `rust_tool_report` with `RUST_TOOL_REPORT_LINES` (`:120`, `:986-989`, used at `:1103-1106`) requires the version, a 40-hex commit hash, `host` and `release` lines: N17 and X9 give HIGH, and X8 (well-formed fake reports) passes, as stated. The harness errors rule is true: `lib.rs:2367-2371` refuses absent, non-array or non-empty `errors` (B15, B16, B17 exit 1). But the README says the harness requires "full reports" (`evidence/least_action/README.md:243`, `:268`). Its `check_toolchain` (`lib.rs:2410-2420`) only requires the tool name at the start and the substrings `commit-hash:` and `host:`. B14 (`rustc commit-hash: host:`) still exits 0. The two tools now disagree on what a full report is. |
| P3-4 | **true** | `[patch]` and `[replace]` in `code/rust/Cargo.toml` are refused (`overclaim_scan.py:1060-1062`; N28 and X12 give HIGH). A `[lib] path` that leaves the folder is refused (N33). The rubric row (`overclaim-hunter/rubric.md:23`) states as limits the names of a ref before its last one (N20 passes) and a `.rs` file that no module declares (N32 passes). This check reads the workspace manifest only. A `[patch]` in `code/rust/.cargo/config.toml` passes R9 (X7, finding P3-3 below). |
| P3-5 | **true** | "the equal-amplitude and reflection-sign checks of Example 3.7" is in `dag/derivation_dag.json` (2 places), `dag/derivations/implementation/theory_of_finite_qm.jsonl`, `dag/derivations/implementation/theory_of_finite_qm.md`, `dag/derivations/20_continuum_interface/tfq_2652_caw_residual_engine_rust.md:41` and `docs/evidence/nodes/CAW-RESIDUAL-ENGINE-RUST.md`. The old wording is gone everywhere except the review files. With it, the parenthetical accounts for all 15 unported checks. |
| P3-6 | **true** | `COMPILER_SWITCHES` (`lib.rs:1943-1958`, 14 names), `CLEANED_PREFIXES` and `KEPT_VARIABLE` (`:1963`, `:1966`), `clean_environment` (`:1971-1987`), `version_command` (`:1990-1995`, used by `tool_version` at `:1919`) and `cargo_command` (`:1997-2005`, used for `cargo metadata` at `:1853` and the test runs at `:2023`) match the answer. The variables that still pass are listed in `evidence/least_action/README.md:260-267`. The title of 823cc348 is not rewritten, as the answer says. |
| P3-7 | **true** | The header of `2026-11-11_pr-607-head-review.md` names the three passages (Method, the CAW-RESIDUAL-ENGINE-RUST note, P3-6), and the comma splice is gone. A related small point about the committed copy of my previous report is finding P3-6 below. |
| P3-8 | **true** | Unchanged by design (merge commits). |
| P3-9 | **true** | The message is not rewritten. The 21 scanner mutants are listed in the answer section. Five that I reapplied were all killed (see below). Harness mutants k1-k19 are in `evidence/least_action/least_action_replay_mutations.txt`, 214/214 counted with earlier rounds. k13 and k18, which I reapplied, were killed. The two companions `least_action_replay/bin` and `lib` are current. `code/rust/Cargo.contract.score.yaml` and `lean4/ClassicalActionWave.contract.score.yaml` are still stale, as the answer says. |
| P3-10 | **true** | Unchanged: no workflow file in the range. |

The counts in the answer are confirmed: scanner tests 101 (186 with the auto tests), harness tests
108 (two runs).

Mutants I reapplied, one edit each, then the test file run, then the source restored:

| tool | mutant | outcome |
|---|---|---|
| scanner | one `Cargo.toml` per row weakened to "at most 99" | killed (1 failed) |
| scanner | `cfg_attr` scan not stopped at `]` | killed |
| scanner | `[patch]` check off | killed |
| scanner | `include!` not refused | killed |
| scanner | `errors` list not required | killed |
| harness | k18 `cfg_attr` scan not stopped at `]` | killed (107 passed, 1 failed) |
| harness | k13 `-vV` calls not cleaned | killed (107 passed, 1 failed) |

## Attack outcomes, 5bc96b86 against fdb023dd

**R9.** Of the 77 attacks of the previous round:

- **No regression.** The 48 that gave HIGH at 5bc96b86 all still give HIGH.
- **Now HIGH (14 of the 29 that passed).** N2-N10, N17, N18, N28, N29b and N33.
- **Still pass: controls (5).** a0, a0b, a0c, a24 and a37.
- **Still pass: stated limits (10).**
  - a5, a6, a7 and a7b: lexical item rule (`cfg`, macro bodies, `extern` blocks).
  - a17 and N15: whether the result lines and the expected file are the ones the table declares. `--check` decides both.
  - N12: any list counts.
  - N20: leaf-only refs.
  - N22: a module is an item.
  - N32: a `.rs` file that no module declares.

**Harness `--check`.**

- **No regression.** The 25 attacks that were refused at 5bc96b86 are all still refused: A1-A4, A6-A12, A15, A16, A20, A22, B0-B5, B10-B13. The request counted 23; my count from the previous log is 25.
- **Now refused.** B6, B6b, B7, B7b and B15.
- **Still exit 0, stated in the README.**
  - A5 and B9/B9b: non-`.rs` files and includes of a dependency.
  - A13, A14 and A17: configuration and toolchain files that are not under `code/rust`.
  - A18 and A19: policy and companion files.
  - A21: the harness code.
  - A23: the root package.
  - B8/B8b: a manifest path, for the harness.
- **Still exit 0, not as stated.** B14: minimal toolchain strings. See P3-3 above.

## New attacks (against the new code only)

Every bypass form below was first compiled with rustc 1.97 in a scratch crate. Each one compiled and
read the file it names.

| id | change (sources or record re-hashed where needed) | R9 | harness `--check` |
|---|---|---|---|
| X1 / HX1 | `use std::include_str as read_text;` then `read_text!("../../../../evidence/least_action/README.md")` | **pass** | **exit 0**; still 0 after the read file is edited (HX1b) |
| X2 / HX2 | `mod pulled { use std::include as pull_in; pull_in!("...attack.rs"); }` | **pass** | **exit 0**; still 0 after the file is edited |
| X3 / HX3 | `#[cfg_attr(not(feature = "]"), path = "...attack.rs")] mod attack;` | **pass** | **exit 0**; still 0 after edit |
| X4 / HX4 | `macro_rules! with_attr { ($a:meta) => { #[$a] mod m; } } with_attr!(path = "...");` | **pass** | **exit 0**; still 0 after edit |
| X5 / HX5 | `#[r#path = "...attack.rs"] mod raw_attr;` | **pass** | **exit 0**; still 0 after edit |
| X15 / HX7 | `include_str /* gap */ !("...README.md")` | **pass** | **exit 0**; still 0 after edit |
| X16 / HX8 | `#[path /* gap */ = "...attack.rs"] mod gap;` | **pass** | **exit 0**; still 0 after edit |
| HX10 | `include /* gap */ !("...attack.rs");` | (not run; same regex as X15) | **exit 0**; still 0 after edit |
| X6 / HX6 | symlinked module folder `variety_graph/linked` pointing to `evidence/least_action/linkdir`, `mod linked;`, row lists `lib.rs` only | **pass** | exit 1 (`linked/mod.rs: source file is not in the record`) |
| X7 | `code/rust/.cargo/config.toml` with `[patch.crates-io]` and `rustflags`, record untouched | **pass** | exit 1 (A15) |
| X8 | well-formed fake toolchain reports | pass (stated, form only) | n/a |
| X9 | commit hash of 39 hex digits | HIGH | n/a |
| X10 | `[package] build` that leaves the folder | HIGH | n/a (harness does not read manifest paths, stated) |
| X11 | `[[test]] path` that leaves the folder | HIGH | n/a (stated) |
| X12 | `[replace]` in the workspace manifest | HIGH | n/a |
| X13 | a second `Cargo.toml` under `variety_graph`, listed in the row | HIGH ("2 Cargo.toml files") | n/a |
| X14 | `#[path = "x.rs"]` only in a doc comment | HIGH (over-approximation, as stated) | n/a |
| X17 | a test reads `evidence/least_action/README.md` at run time through `std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), ...))` | **pass** | not run (no code reads run-time reads) |
| HX9 | `include_bytes!(concat!(...))` | n/a | exit 1 (not a plain literal) |
| B16, B17 | record `errors` removed; `errors` a string | HIGH for absent or null (N18, N19) | exit 1 |

**End-to-end run for X1/HX1.**

- **Setup.** I added this test module to `code/rust/src/variety_graph/lib.rs` and re-hashed the record:
  ```rust
  #[cfg(test)] mod hx_demo {
      use std::include_str as read_text;
      const T: &str = read_text!("../../../../evidence/least_action/README.md");
      #[test] fn readme_starts_with_a_heading() { assert!(T.starts_with("# ")); }
  }
  ```
- **Before the edit.** `--check` exits 0. `cargo test --offline --release -p tfqm_variety_graph --lib hx_demo` gives `1 passed`.
- **The edit.** I put one byte at the start of the README.
- **After the edit.** `--check` still exits 0. The same cargo command now gives `0 passed; 1 failed`.
- **R9.** It passes on the same form (X1).

So a record that both tools accept can describe a build whose test outcome depends on an unbound file.
The worktree was restored after each attack.

No table crate uses any of these forms today. I grepped `classical_action_wave`, `variety_graph`,
`variety_fisher` and `governance` for:

- `use std::include`;
- `r#path`;
- `#[$`;
- `cfg_attr`;
- a comment after an include name;
- symlinks.

There were no hits. The table crates have no `std::fs` reads, apart from writes behind the write
switches. So the current record is not affected.

## Check results

| check | result |
|---|---|
| `overclaim_scan.py --changed-since 54222f1d --strict` | exit 0, `HIGH=0 MEDIUM=0 LOW=10` |
| `overclaim_scan.py --changed-since 6e4f3244 --strict` | exit 0, `HIGH=0 MEDIUM=0 LOW=10` |
| scanner tests | `101 passed, 1 warning` |
| scanner and auto tests | `186 passed, 1 warning` |
| `cargo test --offline --release -p least_action_replay`, twice | `108 passed; 0 failed` (1.78 s, 1.80 s) |
| `least-action-replay --check` | exit 0, "the Lean receipt matches the working tree (6 rows)", "the verification record matches the working tree" |
| DAG validator | `nodes=1026 routes=1034 records=1078 failures=0` |
| `render_dag_views --check` | `views match derivation_dag.json` |
| `build_evidence --check` | `evidence map current` |
| `source_digest --check` | matches `verification/source_digest.txt` (1791 files) |
| `readme_facts --check` | `README facts current` |
| `contracts.py check` | 301 PROVED_LEAN nodes: 232 fully, 69 partly, 0 without a contract |
| `score_scope_contracts check` | `"passed": true`, 0 blocking errors, 21 sources |
| `governance-check --changed-since 54222f1d` | `checked 21: 17 pass, 0 grandfathered, 4 boilerplate, 0 failed` |
| anti-pattern lint | `0 HIGH, 0 MEDIUM, 0 LOW` (47 changed files) |
| symmetry scan | `0 HIGH, 0 MEDIUM, 0 LOW` (50 prose files) |
| `pytest dag/derivations/implementation/tests` | `5 failed, 99 passed, 1 skipped`, the same five known test ids |
| companions touched since 5bc96b86 | 2, both current |
| companions touched since 54222f1d | 19: 17 current, the 2 known stale ones unchanged |

## Findings

No P1 and no P2. The P2-1 fix holds: a row now binds exactly one crate. Every attack that was refused
at 5bc96b86 is still refused.

**P3-1. Both tools still miss compile-time reads written in forms that rustc accepts. The answer, the README, the rubric and the doc comments say these are refused.**

- `RUST_INCLUDE_USE` (`scripts/overclaim_scan.py:116`) and `forbidden_source_forms`/`include_literals` (`code/rust/src/least_action_replay/lib.rs:1613-1709`) look for the literal name followed by whitespace and `!`. `RUST_PATH_ATTRIBUTE` (`overclaim_scan.py:118`) and the `#[path` branch (`lib.rs:1694-1706`) look for `path` right after `[`, or for `path =` after `cfg_attr(` up to the first `]`.
- So neither tool sees six forms:
  - a macro renamed by `use` (X1, X2);
  - a block comment between tokens (X15, X16, HX10);
  - `r#path` (X5);
  - an attribute made by a `macro_rules!` meta argument (X4);
  - a `]` in a string of the `cfg_attr` predicate (X3).
- Scenario: a later change adds a test that reads `evidence/.../expected.json` through `use std::include_str as read;`. The run record is rewritten once, and then the JSON file is edited. `--check` exits 0, R9 passes, and the crate test now fails, as in the end-to-end run above.
- The sentences that claim more than this:
  - `evidence/least_action/README.md:256-258` ("either form in any `.rs` file ... is refused");
  - the R9 row of `overclaim-hunter/rubric.md:23`;
  - the doc comments at `lib.rs:1667-1671` and `:1732-1738`;
  - the 6c65dab2 title ("every include form").
- Fix: either state these forms as limits, or refuse them. To refuse them, the scans would need to:
  - refuse any `use` path that ends in `include`, `include_str` or `include_bytes`, and the token `r#path`;
  - refuse `#[$` in a table crate;
  - strip comments before matching;
  - scan `cfg_attr` to its matching bracket, skipping strings.
- All of this is a lexical approximation, so the README should say so either way.

**P3-2. A symlinked module folder passes R9 but not the harness.**

- `rust_dir_files` (`overclaim_scan.py:855-868`) uses `Path.rglob`, which does not descend into a symlinked folder on Python 3.13. `walk_sources` (`lib.rs:1574-1590`) follows it through `is_dir()`.
- Scenario: `code/rust/src/variety_graph/linked` points to a folder under `evidence/`, and `mod linked;` compiles `linked/mod.rs` from there. The row lists `lib.rs` only. R9 passes (X6), and `--check` refuses (HX6).
- The rubric does not state this. Since `--check` is not run by CI (previous P3-10), R9 is the gate that matters.
- Fix: refuse a symlink under a crate folder in R9, or walk with `os.walk(followlinks=True)` as the harness does.

**P3-3. R9 does not bind the build files that the harness binds when they exist.**

- `RUST_WORKSPACE_INPUTS` (`overclaim_scan.py:112`) has `Cargo.toml` and `Cargo.lock` only. The harness also hashes `code/rust/.cargo/config.toml`, `rust-toolchain.toml` and `rust-toolchain` when they exist (`lib.rs:1770-1776`).
- Scenario: adding `code/rust/.cargo/config.toml` with `[patch.crates-io]` or `rustflags` leaves R9 passing (X7) on a record that no longer describes the build. Only `--check` refuses it (A15).
- The new `[patch]` check (`overclaim_scan.py:1060-1062`) reads the workspace manifest only, as the answer says. The rubric does not state the configuration file as a limit.
- Fix: require each of the three files in `build_inputs` when it exists, or state the limit.

**P3-4. Reads at run time and through a build script are not bound, and this is not stated.**

- Neither tool looks at `std::fs` reads in tests, or at a crate's own `build.rs` reading a file and passing it on through `cargo:rustc-env`. X17 passes R9.
- The README states the build-time case only for dependencies (`evidence/least_action/README.md:254-255`).
- Scenario: a test compares with `fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../evidence/x.json"))`. Here `x.json` is not an expected output, and editing it changes the test outcome without making the record stale.
- Fix: one sentence in the Limits section, or a lexical refusal of `std::fs` in the table crates, apart from the write paths behind the switches.

**P3-5. The two tools disagree on what a full toolchain report is.**

- R9 requires the version, a 40-hex `commit-hash`, `host` and `release` lines (`overclaim_scan.py:120`). The harness's `check_toolchain` (`lib.rs:2410-2420`) accepts `rustc commit-hash: host:` (B14 exit 0).
- Yet the README says the harness "only requires them to be full reports" (`evidence/least_action/README.md:242-243`) and "a full `-vV` report" (`:268`).
- Scenario: a hand-edited record with stub reports passes `--check` and fails R9, or passes both if the stub has the four lines.
- Fix: use the same four line patterns in `check_toolchain`, or reword the README.

**P3-6. The header of the committed copy of the previous verification undercounts its edits.**

- `docs/overclaim/reviews/2026-11-12_pr-607-final-head-verification.md:3` says "two phrases ... are reworded". Compared with the report as delivered, three lines differ (38, 128 and 272 of the committed file). Each replaces one word with "in", and the meaning is unchanged.
- Fix: "three places (two phrasings)".

## Recommendation

Mergeable: no P1 or P2 remains. Before merge, narrow the "refused" sentences of P3-1 to the literal token forms, or extend the scans; the other P3s can follow in a separate change.

## Answer to the findings

In the commit that adds this file. It changes only prose and comments: the README of
`evidence/least_action`, the overclaim-hunter rubric and skill, three doc comments of
`code/rust/src/least_action_replay/lib.rs` (its companion is re-recorded), one docstring of
`scripts/overclaim_scan.py`, and the header of the final-head verification. No check changes, and
nothing below changes a node status. The scans are not extended here; that can follow in a separate
change.

| finding | answer |
|---|---|
| P3-1 | Narrowed in the text: the README, the R9 row of the rubric, the skill and the doc comments say that both scans are lexical and find only the plain spellings, and name what they do not find (a macro renamed by `use`, `r#path`, a comment between the tokens, an attribute made by a macro, a `cfg_attr` predicate containing `]`). The pushed title of 6c65dab2 ("every include form") is not rewritten; the rubric is the statement of record. |
| P3-2 | Stated in the rubric: R9 does not follow a module folder reached through a symbolic link (the harness's walk follows it and refuses). |
| P3-3 | Stated in the rubric: R9 does not require the cargo configuration and toolchain files in `code/rust`; only `--check` hashes them. |
| P3-4 | Stated in the README and the rubric: files read at run time or by a build script are not bound. |
| P3-5 | Stated: the README and the doc comment of `check_toolchain` now say what `--check` requires of each report (the tool's name, a `commit-hash:` and a `host:` line) and that R9 requires more. |
| P3-6 | Fixed: the header says three phrases, one word each. |
