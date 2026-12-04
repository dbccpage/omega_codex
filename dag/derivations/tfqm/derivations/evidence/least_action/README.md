# Least-action replay

One command reruns every Lean module and every Rust computation of the least-action work and
writes receipts. AuthorityEffect: None. The receipts bind source bytes and recorded outputs; they
promote no status.

    cd code/rust
    cargo run --offline --release -p least_action_replay -- --lean /path/to/lean-4.35.0/bin/lean

The harness is the crate `code/rust/src/least_action_replay/` (binary `least-action-replay`). It uses
no Python. Its table of modules, DAG nodes, anchors, crates and expected-output files is
one block at the top of `lib.rs`.

## Options

| option | effect |
|---|---|
| `--lean PATH` | the Lean binary; default `lean` on `PATH`. Refused unless it reports version 4.35.0. |
| `--only lean` / `--only rust` | run one half. |
| `--check` | no Lean or cargo run: compare the committed receipts with the working tree (what is compared is listed under Limits); stale rows are reported with typed errors. |
| `--modules a,b` | restrict the Lean half to these table modules. Such a run never writes or withdraws the receipt. |
| `--lean-timeout S`, `--cargo-timeout S` | deadline of each child process (defaults 1800 s and 7200 s). |
| `--root DIR` | repository root (made absolute); default is found from the working directory. |

Exit status: 0 success, 1 at least one refusal (each printed as `refused: <Kind>: ...`), 2 command-line error.

## Lean half

`ClassicalActionWave.lean` is compiled first, then `VarietyFisher`, `ClassicalActionCounterexamples`
and `VarietyGraph`, in a fresh scratch directory under the cargo target directory
(`lean -o <scratch>/<module>.olean <scratch>/<module>.lean`, `LEAN_PATH` set to the scratch
directory). Each source is read once; the SHA-256 and the admission scan are taken from those bytes,
and the compiler is given a copy of exactly those bytes. The SHA-256 of the original is taken again
after the build and a difference is refused (`SourceChanged`). A module whose compiler output
mentions a warning or an error is refused (`CompilerDiagnostics`), also when the exit status is 0,
as `evidence/classical_action_wave/verify.py` does for its `no_warnings` check.

For each table row the harness compiles a scratch file that imports the module and runs
`#print axioms` for each anchor. Only the standard output of that run is read. It must consist of
exactly one report per anchor and nothing else: an anchor that is not reported (`AnchorMissing`), is
reported twice (`AnchorDuplicated`), or any other text or a report for another name (`AuditNoise`) is
a refusal. Every anchor must depend only on `propext`, `Classical.choice`, `Quot.sound`.

The admission scan is an allow-list. The four modules (`ClassicalActionWave`, `VarietyFisher`,
`ClassicalActionCounterexamples`, `VarietyGraph`) may use only the following. Outside comments the
code of a module contains:

* no double quote (so no string literal of any kind: plain, raw, interpolated), no guillemet `«` or
  `»`, no backtick (no name literal, no syntax quotation), and no character literal (a `'` that does
  not follow an identifier character; identifiers such as `h'` are allowed);
* no `@[` (no attribute);
* no `#` except on a line that is `#print axioms` followed by one identifier (so no `#eval`,
  `#eval!`, `#guard_msgs`, `#check`, `#reduce`, `#exit`);
* none of these words, as whole words anywhere in a line: `attribute`, `set_option`, `macro`,
  `macro_rules`, `syntax`, `elab`, `elab_rules`, `notation`, `infix`, `infixl`, `infixr`, `prefix`,
  `postfix`, `initialize`, `builtin_initialize`, `opaque`, `run_cmd`, `run_elab`, `run_meta`, `init`,
  `builtin_init`, `eval`, `IO`, `dbg_trace`, `dbgTrace`, `unsafe`, `partial`, `implemented_by`,
  `extern`, `axiom`, `sorry`, `sorryAx`, `admit`, `native_decide`, `ofReduceBool`, `trustCompiler`,
  `addDecl`, `skipKernelTC`, `guard_msgs`, and five further words, `declare_syntax_cat`, `run_tac`,
  `prelude`, `native`, `stop`;
* every non-ASCII character (`λ`, `Σ`, a subscript, ...) is a separator: a refused word against one
  (`λsorry`, `Σnative`) is still a whole word, and a `'` after one (`Σ'`) is refused as a possible
  character literal. This can refuse a primed identifier whose last letter is non-ASCII; none occurs
  in the four modules;
* no comment opener (`--` or `/-`) that directly follows a symbol character (the compiler reads
  `<--` as the token `<-` and then `-`, which is code, where a lexer that sees `--` would see a
  comment); an opener after blank space, an identifier character or a closing bracket is fine;
* no `import` line other than `import ClassicalActionWave` (the base module itself imports nothing).

Comments are the only thing the scan lexes: `--` to the end of the line, and block comments
`/- ... -/`, which nest by their own two-character marks and do not read strings. With strings,
guillemets, backticks and character literals refused, no string or name mode exists that a payload
could flip to hide a later line from the scan (the earlier scan, which understood strings, was
defeated that way twice). Before this rule was fixed, each refused character and word was counted in
the code of the four modules; none occurs (the only `#` lines are the `#print axioms` lines at the
end of `ClassicalActionWave.lean`). If a module needs one of these in future, the scan refuses it and
the rule is to be reviewed, not dropped.

Output: `evidence/lean_receipts/least_action_lean_replay.json`, schema `omega.pfp.lean-replay.v1`, one
row per DAG node, fields as in `evidence/lean_receipts/classical_action_wave_lean_replay.json`, plus
one extra field, `imports_sha256`, on each row whose module imports `ClassicalActionWave` (the SHA-256
of `fm/lean/Math/Analysis/ClassicalActionWave.lean` at the build). The receipt is written through a temporary file and
a rename in the same folder, and only if every row passes. On any refusal the receipt file is deleted,
so a stale success never remains. The `limits` field of the receipt points to the per-package READMEs
and claims files under `evidence/least_action/`, which say what each anchor states.

Table of DAG nodes and anchors (module, node, anchors): one block at the top of `lib.rs`. The node
`VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN` covers connected graphs on 2 to 4 vertices; the name
excludes `n = 1`, where the one-point graph is Leibnizian.

## Rust half

For each of `tfqm_classical_action_wave`, `tfqm_variety_graph`, `tfqm_variety_fisher` the harness runs
`cargo test --offline --release -p <crate>` and then
`cargo test --offline --release -p <crate> -- --ignored`. It requires of each crate that its tests
render the crate's evidence output and compare it byte for byte with a committed expected file
(`include_str!`), with the slow ones marked `#[ignore]`; the harness does not itself compare those
bytes and cannot tell whether a crate does. A crate whose default run passed no case is refused
(`NoTestsRan`), so a placeholder is not a success, and passed ignored tests do not make up for a
default run that passed none. No example program is run. The harness records the
SHA-256 of each committed expected-output file:

| crate | expected-output files | other included files |
|---|---|---|
| `tfqm_classical_action_wave` | `evidence/least_action/classical_action_wave_engine/rust_rows.jsonl`, `.../mutation_receipt.json` | `.../python_reference.json` |
| `tfqm_variety_graph` | `evidence/least_action/variety_graph_engine/n6_output.txt`, `.../n7_output.txt` | `.../mutation_receipt.json` |
| `tfqm_variety_fisher` | `evidence/least_action/variety_fisher_engine/table_output.txt` | `.../mutation_receipt.json` |

The tests also read other committed files with `include_str!` (the third column). The harness reads
the crate's sources, finds every `include_str!` and `include_bytes!` in them, resolves each path
against the source file, and refuses (`UndeclaredInclude`) a source that includes a repository file
that the table lists neither as expected nor as included, or whose argument is not one plain string
literal. Every file found is recorded under `included_files` with its SHA-256.

A missing file is the typed error `ExpectedMissing`. `n6_output.txt` is to equal the standard output
of `checks/independent/var-graph-leibniz-iff-asymmetric.py`; the harness does not call that check.

Output: `evidence/least_action/verification.json`, schema `tfqm.least-action-verification.v2`, with the
full reports of `rustc -vV` and `cargo -vV` under `toolchain` (release, commit hash, host, LLVM
version for `rustc`), and per crate: both commands, whether each run succeeded,
the number passed and every `test result:` line of both runs, per expected file its path and
SHA-256, the `included_files` list described above, and the source and build-input lists described below. It is written after every run, including a run that stops because `rustc` or `cargo` does not
report a version: a record with `"passed": true` on success, otherwise a record with `"passed": false`
and the refusals; if that record cannot be written, the file is deleted. `--check` accepts only
`"passed": true`, and for each table crate requires `default_run.ok` and `ignored_run.ok`, and a
passed count above zero in the default run, to agree with it. The `included_files` key is new in this
revision; the other keys of schema v2 keep their meaning, so the schema string is unchanged and an
older v2 record without the key is refused by `--check` until the record is regenerated.

Child processes (both halves) run without a shell, with a deadline that also covers reading
their output. On Unix each child has a separate process group; termination of that group is
requested when the child exits and at the deadline. A descendant that starts a new session can
survive. On Windows there is no isolated group: only direct-child termination is requested,
and descendants can survive. A deadline expiry refuses the run (`Timeout`).

The closing line after refusals says, for each half that ran, whether it passed or refused, and
what is on disk afterwards, read from the files and not assumed. Lean: "withdrawn" only when a
receipt existed before the run and is gone now; "no Lean receipt exists" when none existed; and, when
the receipt is still there after a refusal (it could not be removed), that an older receipt may
remain in place. A receipt write that fails after a successful run also withdraws the receipt.
Rust: "written with passed false" when the record exists and says so, "withdrawn" when it existed
and is gone, "no record exists", or that an older record with passed true may remain in place. With
`--modules` the Lean receipt is never touched.

Source hashes. For each crate the record lists, under `sources`, every source file of the crate,
sorted by path, with its SHA-256: each `.rs` file at any depth under `code/rust/src/<dir>/` (`lib.rs`,
the other modules, `tests/`, `examples/`, `build.rs`) and the crate's `Cargo.toml`. Companion `.yaml`
files and expected-output files are not in the list (the expected files are hashed separately).

Build inputs (schema v2). A crate is built from more than its own directory, so each crate row has two
more fields:

* `local_dependencies`: the sorted repository-relative directories of every local package (path
  dependency or workspace member) in the transitive closure of the crate's normal, dev and build
  dependencies, without the crate itself. The harness reads it at run time from
  `cargo metadata --offline --format-version 1` (the `resolve` graph of the package, every
  dependency kind). Registry packages are not listed: the lockfile covers them. For the three table
  crates the list is `["code/rust/src/governance"]` (the build-dependency every engine crate has).
* `build_inputs`: sorted `{path, sha256}` of `code/rust/Cargo.toml`, `code/rust/Cargo.lock`,
  `code/rust/.cargo/config.toml`, `code/rust/rust-toolchain.toml` and `code/rust/rust-toolchain`
  (the last three when they exist), and every source file of each local dependency directory (same
  rule as `sources`: each `.rs` file at any depth and each `Cargo.toml`, folders named `target`
  skipped).

The sources, the build inputs, the expected files and the included files are hashed before and after
the test runs, and a difference is refused (`SourceChanged`). Cargo runs with `WRITE_EVIDENCE` and
`TFQM_WRITE_EVIDENCE` removed from its environment, so a variable set in the caller's shell cannot make
a test rewrite its expected output before the harness records it. If `cargo metadata` fails or does not describe a table crate, the run is
refused (`Metadata`) and the record says `"passed": false`.

`--check` does not need cargo. It recomputes the source, build-input and included-file lists (the
last by scanning the sources again, which also refuses an undeclared include) and refuses on any
difference: a changed file,
a source file or build input that is not in the record, a recorded file that is gone, a missing,
empty, unsorted or repeating list. It requires `code/rust/Cargo.toml` and `code/rust/Cargo.lock` to
be in `build_inputs`, re-walks each recorded `local_dependencies` directory (a recorded directory that
is gone, absolute, or contains `..` is refused), refuses a row without `build_inputs` or
`local_dependencies`, refuses a row whose `expected_outputs` is empty or is not exactly the crate's
declared expected files (each once), refuses a row without `default_run` or `ignored_run` recorded as
ok, and refuses a `toolchain` entry that is not a full `rustc -vV` / `cargo -vV` report. A changed
`Cargo.lock`, a changed workspace manifest, and a file added to, edited in or removed from a local
dependency directory each make the record stale (tests in the crate; the mutants tried are in
`least_action_replay_mutations.txt`). This binds the record to the sources and build inputs that were
tested; it does not say that the tests cover them.

The two ignored regeneration tests of `tfqm_classical_action_wave` (`regenerate_rows` in
`tests/reference_agreement.rs`, `regenerate_receipt` in `tests/mutation_campaign.rs`) write their
committed file only when the environment variable `TFQM_WRITE_EVIDENCE` is set (the variable of
`tfqm_variety_fisher`; `tfqm_variety_graph` uses `WRITE_EVIDENCE`). Without it they compare, so the
harness's `--ignored` run does not change the files it then hashes. Run for this revision: the two
files were byte-identical before and after the harness run (SHA-256 `f323052b...` for `rust_rows.jsonl`,
`6e40dfb7...` for `mutation_receipt.json`).

Result recorded in the tree. Both halves were run for real on this tree in one default two-half run
(`--lean` named, Lean 4.35.0), on 2026-11-11: the Lean receipt has `checked_at` 23:23:43 UTC and its 6
rows passed, and the Rust record has `checked_at` 23:27:51 UTC, with `rustc 1.97.0` (commit 2d8144b78)
and `cargo 1.97.0` (commit c980f4866), host `x86_64-unknown-linux-gnu`. `evidence/least_action/verification.json`
has `"passed": true`, no errors, and per crate (passed in the default run; passed in the `--ignored`
run; tests marked ignored in the default run; source files hashed; build inputs hashed; included
files hashed):

| crate | default run | `--ignored` run | ignored in the default run | sources | build inputs | included files |
|---|---|---|---|---|---|---|
| `tfqm_classical_action_wave` | 95 passed | 2 passed | 2 | 10 | 11 | 3 |
| `tfqm_variety_graph` | 27 passed | 1 passed | 1 | 3 | 11 | 3 |
| `tfqm_variety_fisher` | 33 passed | 2 passed | 2 | 4 | 11 | 2 |

`--check` (both halves) then printed that the Lean receipt matches the working tree (6 rows) and that
the verification record matches the working tree, and exited 0. With one byte appended in turn to
`classical_action_wave_engine/python_reference.json`, `variety_graph_engine/mutation_receipt.json` and
`variety_fisher_engine/mutation_receipt.json` (files that the crates' tests include and that no
earlier record bound), `--check` exited 1 with one `StaleReceipt ... include hashes to ...` for the
file; each was then restored. This says what the crates' own tests reported; the harness does not
itself compare their output with the expected files.

Mutation accounting of the harness itself: `evidence/least_action/least_action_replay_mutations.txt`.

## Limits

Trust boundary. The Lean half is a lexical scan of the source plus the compiler's own axiom report.
There is no independent kernel replay (no `lean4checker`). The scan is an allow-list for the four
modules (see above); a construct outside the allow-list is refused, not judged. Module code runs
during the build and during the audit: elaboration of a module runs its tactics, and the audit
imports the compiled module, which runs its initializers. The scan exists so that the four modules
contain nothing that runs code of its own, but the harness is not a sandbox: it does not confine the
compiler, the file system or the network, and a change that is not in the four modules (a different
module added to the table, a changed compiler) is outside what it checks. Unix children have a
separate process group; a descendant that starts its own session (`setsid`) can survive termination
of that group. Windows children have no such group, and their descendants may survive direct-child
termination. A surviving descendant that keeps an output stream open makes the run a `Timeout`
refusal at the deadline, but it is not stopped. The receipts show that the recorded commands succeeded on the
recorded bytes; they say nothing about the statements beyond what the anchors state.

`--check` compares, for the Lean receipt: the toolchain (`leanprover/lean4:v4.35.0`) and a reported
version that parses to 4.35.0; for every table node a row with the table's module, source path and
anchors, the flags `exit_code == 0`, `admission_scan_passed`, `axiom_audit_passed`, `anchors_reported`,
axioms within `propext`, `Classical.choice`, `Quot.sound` (the keys of the `axioms` map equal the row's anchors), and the SHA-256 of the module source now;
for each module that imports it, the SHA-256 of `fm/lean/Math/Analysis/ClassicalActionWave.lean` now; and the row
count. For the verification record it compares the items listed under the Rust half and the SHA-256
of every expected-output file. It refuses a record whose top-level `errors` key is absent, is not an
array or is a non-empty array, as stale, even when `passed` is true. It also recomputes the SHA-256 of every source file and build input of
each crate (see Source hashes and Build inputs) and compares them with the record. It does not re-run
Lean or cargo, does not re-hash the compiler binary, and does not compare the recorded `toolchain`
reports with the tools installed now (it only requires each to start with the tool's name and to
contain a `commit-hash:` and a `host:` line; the overclaim scanner's rule R9 also requires the
version and `release` lines and a 40-digit commit hash).

What `--check` and the record do not cover, stated plainly:

* The record does not hash the harness's own code (`code/rust/src/least_action_replay`). A change
  to the harness does not make the record stale; the record shows what a run of the harness at that
  time found.
* `--check` does not re-derive the dependency closure (`local_dependencies` is what `cargo metadata`
  reported at run time).
* It does not read `.cargo/config.toml` outside `code/rust`, nor a toolchain file outside
  `code/rust`; only the files listed in `build_inputs` are hashed.
* It does not hash the non-`.rs` files of a dependency directory (only each `.rs` file and each
  `Cargo.toml`), so a data file read at build time by a dependency is not bound.
* Sources of a table crate may not use `include!` or `#[path = "..."]` (also set through
  `#[cfg_attr(..., path = "...")]`): either form in any `.rs` file under the crate's folder is
  refused (`UndeclaredInclude`), because the compiled file it names would not be hashed. A mention
  in a comment counts. The scan is lexical and finds only the plain spellings: a macro renamed by
  `use` (`use std::include_str as read;`), a raw identifier (`#[r#path = ...]`), a comment between
  the tokens, an attribute produced by a macro, and a `cfg_attr` whose predicate contains `]` are
  not found. A file that a test reads at run time (`std::fs`) or that a build script reads is not
  bound either. A manifest target path (`[lib] path`, `[[test]] path`) and the includes of a
  dependency are still not checked.
* Cargo and the `rustc -vV` and `cargo -vV` calls run with these variables removed:
  `WRITE_EVIDENCE`, `TFQM_WRITE_EVIDENCE`, `RUSTFLAGS`, `CARGO_ENCODED_RUSTFLAGS`, `RUSTDOCFLAGS`,
  `CARGO_ENCODED_RUSTDOCFLAGS`, `RUSTC`, `RUSTC_WRAPPER`, `RUSTC_WORKSPACE_WRAPPER`, `RUSTDOC`,
  `CARGO_BUILD_RUSTFLAGS`, `CARGO_BUILD_RUSTDOCFLAGS`, `CARGO_BUILD_RUSTC`,
  `CARGO_BUILD_RUSTC_WRAPPER`, `CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER`, `CARGO_BUILD_RUSTDOC`, every
  variable that starts with `CARGO_PROFILE_`, and every `CARGO_TARGET_<triple>_*` variable
  (`CARGO_TARGET_DIR` is kept). Other variables still reach cargo: `RUSTUP_TOOLCHAIN`, `CARGO_HOME`,
  `PATH`, the other `CARGO_*` settings, and the linker.
* It checks only the form of the toolchain reports (the tool's name, a `commit-hash:` line and a
  `host:` line), not that they name the tools installed now.

What the build inputs do not bind. `local_dependencies` is what `cargo metadata` reported when the
record was written; check mode does not recompute the closure (that needs cargo), so a dependency
edit that adds a new local package to a crate's closure is noticed only because the crate's own
`Cargo.toml` or `Cargo.lock` changes, and the record is regenerated by a run. The governance build
script (the `build.rs` of each crate calls the `governance` package) also reads
`governance/policy.json` and the `*.contract.score.yaml` companion files at build time. Those files
are not in `build_inputs`. They affect the warnings the build prints, not the compiled code, and
changing them does not make the record stale. The environment variables listed under Limits are removed from the cargo and `-vV` runs, so
they cannot change what the recorded run compiled. Other environment variables are not removed and
not bound: a `.cargo/config.toml` outside `code/rust`, `RUSTUP_TOOLCHAIN`, `CARGO_HOME`, the other
`CARGO_*` settings, and the linker. The registry sources behind the lockfile checksums and the
operating system are also not bound, apart from the toolchain reports. `include!` and `#[path]` are
refused in the sources of a table crate; a manifest target path (`[lib] path`, `[[test]] path`) and
the includes of a dependency are not checked.
