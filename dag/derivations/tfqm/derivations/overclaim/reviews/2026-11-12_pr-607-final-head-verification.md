# Verification of the answers to the review of PR #607, at head 5bc96b86

Status: independent verification, awaiting the owner's review. Recorded as written, except that three phrases about where a resolved path lands are reworded (one word each) to follow the repository's writing rules. The answer to each finding is in the last section.

Date: 2026-11-12. AuthorityEffect: None. This file checks the section "Answer to the findings" of
`docs/overclaim/reviews/2026-11-11_pr-607-head-review.md` against the code at 5bc96b86. It also checks
whether the three commits after 8369a91e (eeeea70c, 823cc348, 5bc96b86) broke anything or claim more
than they do. I assumed the answers might be wrong and tested each one.

## Heads

| item | value |
|---|---|
| worktree HEAD (`git rev-parse HEAD`) | `5bc96b8609d05838ef318c6ae3d1d1242ffe5244` |
| commit of the earlier review | `505705232e080364184a3d741a1568f615619cc1` |
| merge reviewed separately in the earlier report | `8369a91e` |
| commits checked here | eeeea70c (R9, records), 823cc348 (harness, record), 5bc96b86 (views, review file) |
| bases used | `54222f1d` (rebased #604 head) and `6e4f3244` (old base) |
| tools | rustc 1.97.0 (2d8144b78), cargo 1.97.0 (c980f4866), Python 3.13.18 |

How I worked:
- Everything ran in one detached worktree under the scratchpad (`verify_head`). For the base runs I checked
  out 54222f1d, 8369a91e or eeeea70c in that worktree and then returned it to 5bc96b86.
- After every attack the worktree was restored with `git checkout -- . && git clean -fdxq`, and
  `git status --porcelain` was empty at the end.
- The main checkout was not edited.
- Every cargo command used `--offline` and a separate `CARGO_TARGET_DIR` in the scratchpad. That folder is
  deleted at the end.
- `WRITE_EVIDENCE` and `TFQM_WRITE_EVIDENCE` were never set; the cargo script runs `unset` on both first.
- `score_scope_contracts.py prepare` was not run. Nothing was committed, pushed or posted.
- `governance-check` was rebuilt from the worktree with `cargo build --offline --locked --release --bin
  governance-check`. The binary is byte-identical to the one in the main checkout (`cmp` printed nothing).

## Each answer checked

| finding | verdict | evidence (file:line at 5bc96b86) |
|---|---|---|
| P2-1 | **partly** | **Harness, true.** It scans the crate sources for `include_str!` and `include_bytes!` and refuses undeclared, non-literal or escaping includes (`code/rust/src/least_action_replay/lib.rs:1613-1716`). The table declares the three files (`lib.rs:187, 196, 202`). It records them (`lib.rs:2044-2050`) and rechecks them (`check_included`, `lib.rs:2349`). One byte appended to each of the three files gives `--check` exit 1 with "include hashes to" (A10, A11, A12, B0). An undeclared plain, brace or raw-string include gives `UndeclaredInclude` (B2-B4). **R9, true only for the plain form.** a36 now gives HIGH on VAR-GRAPH-CENSUS-N7-RUST. But the R9 pattern (`scripts/overclaim_scan.py:114`) reads only `include_str!("...")` with parentheses and no trailing comma. Five forms that compile pass R9 with the file unhashed: raw string, braces, brackets, trailing comma, space before `!` (N2-N7). An absolute include path is resolved in the crate folder (`joined`, `overclaim_scan.py:868-880`, N10). **Neither tool** sees `include!`, `#[path]`, a manifest target path or an include in a dependency (B6-B9, N8, N9, N33; see P3-1 below). |
| P2-2 | **partly** | **Holds:** a18, a19, a27-a33, a35, N13, N14, N16, N19, N21, N23-N27, N30, N31 give HIGH (`overclaim_scan.py:960-1010, 1030-1037`). **"One crate (every source under the folder of its one Cargo.toml)" is false as coded.** `crate_dir = min(crate_dirs, key=len)` (`overclaim_scan.py:985-987`) accepts many manifests. A row for the workspace-root package `theory_of_finite_qm` covers `variety_graph/lib.rs` and passes R9 (N29b; see P2-1 below). **The toolchain check is form only:** the strings `"rustc commit-hash: host:"` and `"cargo commit-hash: host:"` pass (N17). **Other gaps:** a record without an `errors` key passes (N18); `[patch]` is not read (N28). The stated gaps a17 and N15 remain, as the answer says. |
| P2-3 | **true** | `evidence/least_action/README.md:193-213` matches `evidence/least_action/verification.json`: `checked_at` 2026-11-11T23:27:51+00:00, rustc and cargo commits, and per crate 95/2/2, 27/1/1, 33/2/2 passed, with 10/3/4 sources, 11 build inputs each and 3/3/2 included files. It also matches `evidence/lean_receipts/least_action_lean_replay.json` (`checked_at` 23:23:43, 6 rows, each exit 0 with scan and audit passed; only `checked_at` changed in 823cc348). The rust_rows and mutation-receipt hashes (`f323052b`, `6e40dfb7`) match the record. The "include hashes to" sentence matches A10-A12. |
| P2-4 | **true** | For TFQ-2640 (`dag/derivation_dag.json:70962`) and TFQ-2644 (`:71061`): obligation equals the node's bottleneck, `rust` equals the node's `rust`, summary equals the statement. The same holds for all 15 records whose nodes changed since 6e4f3244. The `dag/derivations/implementation/theory_of_finite_qm.jsonl` lines 657 and 661 equal the DAG records. `dag/derivations/implementation/theory_of_finite_qm.md:7771` and `:7811` carry the new obligation text; that view never prints `rust` fields, so the test name appears only through the obligation text. `dag/derivations/implementation/tools/render_dag_views.py --check` prints "views match derivation_dag.json". |
| P3-1 | **true** | A bare file ref gives "cited without an item name" (`overclaim_scan.py:825-826`; a8, N21). The limit is stated in the overclaim-hunter rubric (`overclaim-hunter/rubric.md:23`). a5, a6, a7, a7b still pass, as stated. The check is on the last name only: `lib.rs::no_such_module::<real test>` passes (N20). |
| P3-2 | **true** | `lib.rs:1851` (`passed`), `:2075` (`NoTestsRan`), `:2274` (check); B11 gives exit 1, and the unit tests pass. |
| P3-3 | **true** | The limits are listed in `evidence/least_action/README.md:244-256`; A5, A13, A14 and A17 still exit 0, as stated. |
| P3-4 | **true** (by code and unit test) | `cargo_command` removes both variables (`lib.rs:1889-1900`). The expected and included files are hashed before the runs (`:2044-2051`) and compared after them (`:2063-2074`). The unit tests `cargo_runs_without_the_evidence_write_switches` and `an_expected_or_included_file_changed_during_the_run_is_refused` pass. Not exercised with the variables set, by rule. |
| P3-5 | **true** | I parsed `table_output.txt`: 30 series, 210 rows, N = 8..512. 17 distinct value sequences; K2 = K3 in all 12 pairs; K1 C0 = C1 for F0 and F1 at scaling b; K2 C0 = C1 for F1 at scaling b. All 30 rise strictly, the ratio V_512/V_256 lies in (3/2, 5/2), and the gap at 512 is larger than at 8. The text is at `dag/derivation_dag.json:21906`, `evidence/least_action/variety_fisher_engine/README.md:37` and `report.md:44`. |
| P3-6 | **partly** | The forbidden word is gone from the node, the record, the note and the views. The new wording "the reflection-sign check of Example 3.7" (`dag/derivation_dag.json:22000`, `:71437`; `dag/derivations/implementation/theory_of_finite_qm.md:7941`) names only one of the two unported checks of Example 3.7. The equal-amplitude check is the other one. The parenthetical now accounts for 14 of the 15 unported checks (see P3-5 below). |
| P3-7 | **true** | At 54222f1d, `pytest dag/derivations/implementation/tests` gives `5 failed, 99 passed, 1 skipped`, with the same five test ids as at head. The first fails with 1067 against 1040 at base and 1078 at head. |
| P3-8 | **true** | `evidence/least_action/README.md:246-248`; A21 still exits 0, as stated. |

Other claims checked:
- **Contract companions: true.** Four companions bind files that changed after 8369a91e: `least_action_replay/bin`, `least_action_replay/lib`, `variety_fisher/lib` and `variety_fisher/tests/fisher_q_identities`. Each was re-recorded. In each, the artifact, every evidence hash and the rubric hash of the current contract and the current score equal the files. Each entry's sha256 equals the hash of its raw text.
- **Two older companions are stale, but not from these commits.** Of the 19 companions touched since 6e4f3244, two are stale: `code/rust/Cargo.contract.score.yaml` and `lean4/ClassicalActionWave.contract.score.yaml`. Both were already stale at 6e4f3244, and no commit after 8369a91e touches them or their bound files (see P3-9 below).

## Attack outcomes (old vs new)

R9 attacks run with `--changed-since 6e4f3244 --strict`. The driver re-hashes every hashed list of a row,
including `included_files`, where an attack needs a hash-current record. "pass" means no HIGH finding.

| id | edit | 50570523 | 5bc96b86 | changed |
|---|---|---|---|---|
| a0, a0b, a0c | controls | pass | pass | |
| a1, a2, a2b, a3, a4 | name only in a comment or a string | HIGH | HIGH | |
| a5 | name only in `stringify!` | pass | pass | stated limit |
| a6 | name only in an uninvoked `macro_rules!` | pass | pass | stated limit |
| a7 | name only under `#[cfg(any())]` | pass | pass | stated limit |
| a7b | bodiless fn in an `extern` block | pass | pass | stated limit |
| a8 | bare file ref | pass | **HIGH** ("cited without an item name") | fixed |
| a9 | ref to a file in no row | HIGH | HIGH | |
| a10-a16b | incomplete or badly typed runs | HIGH | HIGH | |
| a17 | `ok: true` with FAILED result lines | pass | pass | stated gap |
| a18 | `errors` not empty | pass | **HIGH** ("records errors") | fixed |
| a19 | `toolchain` removed | pass | **HIGH** | fixed |
| a20, a21 | schema v1; `passed: false` | HIGH | HIGH | |
| a22, a23 | stale lib.rs; stale Cargo.lock | HIGH | HIGH | |
| a24 | Cargo.lock edited and re-hashed | pass | pass | control |
| a25, a26 | Cargo.lock or a governance file missing | HIGH | HIGH | |
| a27 | `local_dependencies: []` | pass | **HIGH** ("lacks code/rust/src/governance") | fixed |
| a28 | dependency folder does not exist | pass | **HIGH** ("is not a crate folder") | fixed |
| a29 | absolute dependency path | pass | **HIGH** ("not a plain repository-relative path") | fixed |
| a30 | `..` dependency path | HIGH | HIGH | |
| a31 | graph file covered by the fisher row | pass | **HIGH** ("outside the crate folder") | fixed |
| a32 | `variety_fisher/../variety_graph/lib.rs` | pass | **HIGH** (not plain) | fixed |
| a33, a34 | absolute source; duplicated rows | HIGH | HIGH | |
| a35 | expected output README.md | pass | **HIGH** ("not an evidence file") | fixed |
| a36 | include input edited, record untouched | pass | **HIGH** ("mutation_receipt.json does not match") | fixed |
| a37 | record under a new name | pass | pass | control |

That is 43 attacks: 12 changed from pass to HIGH, none changed from HIGH to pass, and a5, a6, a7, a7b and a17 still pass, as the answers state.

Harness attacks (`least_action_replay --check`, binary built from 5bc96b86):

| id | edit | 50570523 exit | 5bc96b86 exit | changed |
|---|---|---|---|---|
| baseline | none | 0 | 0 | |
| A1-A4 | Cargo.lock, Cargo.toml, governance source edited or added | 1 | 1 | |
| A5 | non-.rs file added in governance | 0 | 0 | stated limit |
| A6-A9 | crate test edited, .rs added, expected output edited or deleted | 1 | 1 | |
| A10 | variety_graph mutation receipt edited | 0 | **1** ("include hashes to") | fixed |
| A11 | variety_fisher mutation receipt edited | 0 | **1** | fixed |
| A12 | classical python_reference.json edited | 0 | **1** | fixed |
| A13, A14 | `.cargo/config.toml` at the root or in `code/` | 0 | 0 | stated limit |
| A15, A16 | `code/rust/.cargo/config.toml`, `code/rust/rust-toolchain.toml` | 1 | 1 | |
| A17 | root `rust-toolchain.toml` | 0 | 0 | stated limit |
| A18, A19 | policy.json, companion yaml | 0 | 0 | stated limit |
| A20 | ClassicalActionWave.lean edited | 1 | 1 | |
| A21 | harness lib.rs edited | 0 | 0 | stated limit |
| A22 | symlinked .rs | 1 | 1 | |
| A23 | root package lib.rs edited | 0 | 0 | correct |

That is 23 attacks: A10-A12 changed from 0 to 1; nothing regressed.

## New attacks

R9, against the code added in eeeea70c (each attack is one edit, re-hashed where noted, then `--changed-since 6e4f3244 --strict`):

| id | edit | result |
|---|---|---|
| N1 | plain `include_str!("../../../../evidence/least_action/README.md")` added, sources re-hashed | HIGH ("reads ... at compile time, and the row does not hash it") |
| N2 | the same include written as a raw string | **pass** |
| N3 | the same include written with braces `include_str!{"..."}` | **pass** |
| N4 | the same include written with brackets `include_bytes!["..."]` | **pass** |
| N5 | the same include with a trailing comma `include_str!("...",)` | **pass** |
| N6 | the same include with a space before the bang, `include_str !("...")` | **pass** |
| N7 | `include_str!(concat!(...))` | **pass** |
| N8 | `include!` of an unhashed .rs file in evidence/ | **pass** |
| N9 | `#[path = "../../../../evidence/least_action/attack.rs"] mod attack;` | **pass** |
| N10 | `include_str!("/etc/hostname")` plus a stand-in at `variety_graph/etc/hostname`, hashed in an extra list | **pass** (R9 resolves the absolute path in the crate folder) |
| N11 | `included_files` removed from the row | HIGH |
| N12 | `included_files` renamed to another key | pass (any list counts, as stated) |
| N13 | extra hashed list with a stale hash | HIGH |
| N14 | extra hashed list with a path that is not plain | HIGH |
| N15 | expected output set to another evidence file | pass (stated gap) |
| N16 | expected output `evidence/../README.md` | HIGH |
| N17 | toolchain strings `rustc commit-hash: host:` and `cargo commit-hash: host:` | **pass** |
| N18 | record without an `errors` key | **pass** |
| N19 | `errors: null` | HIGH |
| N20 | ref `lib.rs::no_such_module::<real test>` | **pass** (only the last name is checked) |
| N21 | ref `lib.rs::` | HIGH |
| N22 | ref `lib.rs::tests` (a module) | pass (it is an item) |
| N23 | row package renamed | HIGH ("named 'tfqm_variety_graph'") |
| N24 | target-specific path dependency added, record re-hashed | HIGH (transitive: "lacks code/rust/src/category_theory") |
| N25 | `workspace = true` path dependency | HIGH |
| N26 | path dependency added to governance (a dependency of a dependency) | HIGH for all three crates |
| N27 | renamed dependency in dotted-table form | HIGH |
| N28 | `[patch.crates-io]` to a local folder in the workspace manifest, record re-hashed | **pass** |
| N29 | one row for the workspace-root package `theory_of_finite_qm` (1478 sources, 52 dependencies, 2701 build inputs), variety_graph row deleted | HIGH, only because six dead tests under `code/rust/tests/mub` include files that do not exist |
| N29b | N29 with empty stand-ins at those six paths | **pass**: the root row covers the refs of all three crates |
| N30 | dependency path with a trailing slash | HIGH |
| N31 | extra real dependency whose files are not hashed | HIGH |
| N32 | stray .rs file in the crate folder that no module declares, with a cited test fn | pass (falls under the stated "whether a defined name is compiled") |
| N33 | `[lib] path` moved to a copy in evidence/, record re-hashed | **pass** |

Harness, against the code added in 823cc348 (`--check`, record re-hashed by hand where noted, which is what a rerun would write for these fields):

| id | edit | exit | line |
|---|---|---|---|
| B0 | all three include inputs edited | 1 | StaleReceipt "include hashes to" |
| B1 | included file deleted | 1 | Hash: cannot read |
| B2 | undeclared plain include added | 1 | UndeclaredInclude "lists neither as expected nor as included" |
| B3 | undeclared raw-string include | 1 | UndeclaredInclude "not a plain string literal" |
| B4 | undeclared brace-form include | 1 | UndeclaredInclude |
| B5 | include named only in a comment | 1 | UndeclaredInclude (stated over-approximation) |
| B6, B6b | `include!` of a file in evidence/, then that file edited | **0, 0** | "the verification record matches the working tree" |
| B7, B7b | `#[path]` module in evidence/, then that file edited | **0, 0** | same |
| B8, B8b | `[lib] path` moved to evidence/, then that file edited | **0, 0** | same |
| B9, B9b | undeclared `include_str!` in governance (a dependency), then the included file edited | **0, 0** | same |
| B10 | `included_files` removed from a row | 1 | "no list of included files is recorded" |
| B11 | default passed 0, ignored passed 5 | 1 | "no passed test case is recorded for the default run" |
| B12, B13 | included hash altered; extra included entry | 1, 1 | StaleReceipt |
| B14 | toolchain strings `rustc commit-hash: host:` and `cargo commit-hash: host:` | 0 | (form only, stated in README:255) |
| B15 | `errors` not empty while `passed: true` | **0** | R9 refuses the same record (a18) |

End-to-end check of B7:
1. I added `#[cfg(test)] #[path = "../../../../evidence/least_action/attack_extra.rs"] mod attack_extra;` to `code/rust/src/variety_graph/lib.rs`, with a passing test in that file, and re-hashed the record.
2. `--check` exited 0 and R9 passed (`HIGH=0 MEDIUM=0 LOW=10`). `cargo test --offline --release -p tfqm_variety_graph` printed `test result: ok. 28 passed; 0 failed; 1 ignored`.
3. I then changed the assertion in the evidence file only. `--check` still exited 0. The same cargo command printed "test attack_extra::attack_extra_holds ... FAILED" and `test result: FAILED. 27 passed; 1 failed; 1 ignored`.
4. The tree was restored.

No current crate uses `include!`, `#[path]` or a target path outside its folder (`git grep` finds none), so this gap is latent.

The 28 harness mutants listed in `evidence/least_action/least_action_replay_mutations.txt` were not rerun. I read the tests behind two of them (i5, i28) and they would kill those mutants.

## Check results

All at 5bc96b86 unless noted.

| command | exit | result line |
|---|---|---|
| `overclaim_scan.py --changed-since 54222f1d --strict` | 0 | `overclaim_scan: scope=changes since 54222f1d (merge base 54222f1d6ad5); HIGH=0 MEDIUM=0 LOW=10` |
| `overclaim_scan.py --changed-since 6e4f3244 --strict` | 0 | `overclaim_scan: scope=changes since 6e4f3244 (merge base 6e4f32442822); HIGH=0 MEDIUM=0 LOW=10` |
| `pytest scripts/test_overclaim_scan.py` | 0 | `80 passed, 1 warning in 13.39s` (68 tests collected at 8369a91e) |
| `pytest scripts/test_overclaim_scan.py scripts/auto/test_auto_checks.py` | 0 | `165 passed, 1 warning in 15.53s` |
| `cargo test --release -p least_action_replay`, run 1 | 0 | `test result: ok. 103 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.76s` |
| the same, run 2 | 0 | same counts, `finished in 1.80s` |
| the same, run 3 | 0 | same counts, `finished in 1.76s` |
| the same, run 4 | 0 | same counts, `finished in 1.79s` |
| the same, `-- --ignored` | 0 | `0 passed; ... 103 filtered out` |
| `cargo test --release -p tfqm_classical_action_wave` | 0 | `21`, `65`, `2 (1 ignored)`, `4`, `3 (1 ignored)`, `0` passed, 0 failed: 95 in all |
| the same, `-- --ignored` | 0 | `1 passed; ... 2 filtered out` and `1 passed; ... 3 filtered out`: 2 in all |
| `cargo test --release -p tfqm_variety_graph` | 0 | `test result: ok. 27 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 3.32s` |
| the same, `-- --ignored` | 0 | `test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 27 filtered out; finished in 36.87s` |
| `cargo test --release -p tfqm_variety_fisher` | 0 | `test result: ok. 27 passed; 0 failed; 2 ignored; ... finished in 3.20s` and `test result: ok. 6 passed; 0 failed; 0 ignored; ... finished in 0.79s` |
| the same, `-- --ignored` | 0 | `test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 27 filtered out; finished in 170.36s` |
| `least-action-replay --root <worktree> --check` | 0 | `check: the Lean receipt matches the working tree (6 rows)` / `check: the verification record matches the working tree` |
| `dag/derivations/implementation/validate_derivation_dag.py --repo-root .` | 0 | `nodes=1026 routes=1034 records=1078 failures=0` |
| `dag/derivations/implementation/tools/render_dag_views.py --check` | 0 | `views match derivation_dag.json` |
| `dag/derivations/implementation/evidence/build_evidence.py --check` | 0 | `evidence map current` |
| `verification/source_digest.py --check` | 0 | `source digest: 4c50b47687939a8df55bc4c8f9e4d206010ff8866577c49a130150fc3a37dce5 (1791 files) (matches verification/source_digest.txt)` |
| `scripts/build_readme_facts.py --check` | 0 | `README facts current` |
| `verification/contracts.py check` | 0 | `contracts: 301 PROVED_LEAN nodes: 232 fully contracted, 69 partly, 0 without a contract; 1492 contracted theorems in 7 comparator groups (files and comparator configurations agree with the DAG)` |
| `score_scope_contracts.py check --changed-since 54222f1d` | 0 | JSON with `"passed": true`, `"blocking_errors": 0`, `"errors": []`, 21 sources, 17 completed scores, 4 pinned boilerplate |
| `governance-check --root <worktree> check --changed-since 54222f1d` | 0 | `checked 21: 17 pass, 0 grandfathered, 4 boilerplate, 0 failed` |
| `anti_pattern_lint.py --changed-since 54222f1d` | 0 | `anti_pattern_lint: 0 HIGH, 0 MEDIUM, 0 LOW (47 changed .lean/.py files since 54222f1d (Lean rules: added lines))` |
| `symmetry_scan.py` | 0 | `symmetry_scan: 0 HIGH, 0 MEDIUM, 0 LOW (50 prose files; code constants always compared)` |
| `pytest dag/derivations/implementation/tests` | 1 | `5 failed, 99 passed, 1 skipped, 1 warning in 24.81s` |
| `pytest dag/derivations/implementation/tests` at 54222f1d | 1 | `5 failed, 99 passed, 1 skipped, 1 warning in 24.69s` (the same five ids) |
| `overclaim_scan.py --changed-since 54222f1d --strict` at eeeea70c | 1 | `NEW HIGH R9 ...`: the three Rust nodes, "reads ... mutation_receipt.json at compile time, and the row does not hash it" |

These are the five failing ids, at head and at base:
- `test_application_branches.py::test_branches_have_resolved_papers_parents_and_local_source_symbols`
- `test_pfp_results.py::test_review_is_the_latest_review_file_of_its_folder`
- `test_pfp_results.py::test_boilerplate_is_replaced_by_the_does_not_support_obligation`
- `test_tensor_countermodel_receipt.py::test_countermodel_manifest_and_promotion_match_verified_scope`
- `test_tensor_measurement_receipt.py::test_historical_measurement_manifest_and_current_dag_claims_remain_bound`

The cargo counts equal the record (95/2, 27/1, 33/2). The worktree was clean after the cargo runs, so the
ignored runs wrote nothing.

## Findings

### P1

None. Every gate passes at 5bc96b86, the record and the receipt are current, the TFQ records match their
nodes, and no node status changed.

### P2

**P2-1. The R9 rule "a covering row must be one crate" is not enforced when the crate's folder contains other crates.**

Where: `scripts/overclaim_scan.py:984-992`. The code collects every listed `Cargo.toml` and takes the
shortest folder as the crate (`crate_dir = min(crate_dirs, key=len)`). It then requires only that every
source lies under that folder and that its manifest names the row's package. The answer to P2-2 says
"every source under the folder of its one `Cargo.toml`", but a row with many manifests is accepted.

Scenario (N29b):
1. Delete the `tfqm_variety_graph` row.
2. Add a row for the workspace-root package `theory_of_finite_qm`, whose folder `code/rust` holds all 25 other crates. List every file under `code/rust` and the 52 local dependencies, all hash-current.
3. R9 then passes VAR-GRAPH-CENSUS-N7-RUST, CAW-RESIDUAL-ENGINE-RUST and VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST, although the root crate does not depend on `tfqm_variety_graph` and never compiles `variety_graph/lib.rs`.

The only obstacle today is incidental: six dead tests under `code/rust/tests/mub` include files that do not
exist. Six empty stand-in files remove it. This reopens the class of a31, and R9 is still the only
automatic gate, since no CI job runs `--check` or the crate tests.

Fix: require that the `Cargo.toml` nearest to each cited file is the row's crate manifest, or require
exactly one `Cargo.toml` among the sources, or restrict rows to the harness table packages.

### P3

**P3-1. Neither the harness nor R9 binds files that a crate compiles from outside its folder other than through `include_str!`/`include_bytes!`.**
- What is missed: `include!`, `#[path = ...] mod`, a `[lib]`, `[[test]]` or `[[bin]]` path in the manifest, and any include in a dependency's source.
- Where: `crate_sources` walks only the crate folder (`code/rust/src/least_action_replay/lib.rs:1603-1606`); `include_literals` looks only for two macro names (`:1613`); dependency sources are hashed but not scanned (`:1734-1750`). R9 has the same blind spot (`overclaim_scan.py:1003-1008`).
- Demonstrated end to end (B7, above): `--check` exits 0 and R9 passes while `cargo test -p tfqm_variety_graph` fails 27/1.
- Latent: no crate uses these constructs now.
- The limits list in `evidence/least_action/README.md:244-256` does not mention them.
- Scenario: a later change moves a test into a `#[path]` module under `evidence/`. A real harness run records it as passing, and a later hand edit of that file leaves the record "current".
- Fix: refuse `include!`, `#[path` and non-default target paths in the scan, or state the limit.

**P3-2. The R9 include pattern is narrower than the harness and than Rust.**
- Where: `RUST_INCLUDE` at `scripts/overclaim_scan.py:114` misses braces, brackets, a trailing comma, a space before `!` and raw strings (N2-N6), and `concat!` (N7).
- These forms compile, and the harness reads or refuses them. So the answer's sentence "R9 also requires that every file a crate source reads this way is hashed" holds only for the plain form.
- `joined` (`:868-880`) turns an absolute include path into a path in the crate folder, so a stand-in file satisfies R9 (N10).
- Scenario: a hand-made row for a crate that reads `include_str!{"..."}` passes R9 with that file unhashed.
- Fix: reuse the harness rules (any delimiter, a trailing comma, a space before `!`), and treat a non-literal or absolute argument as a HIGH.

**P3-3. The R9 and `--check` record checks are form-only or disagree with each other.**
- R9 accepts the toolchain strings `rustc commit-hash: host:` and `cargo commit-hash: host:` (N17). The rubric and the answer call these "the full `rustc -vV` and `cargo -vV` reports" (`overclaim_scan.py:1033-1037`). `--check` checks only the form as well (B14), which its README states.
- R9 accepts a record with no `errors` key (N18; `overclaim_scan.py:1030`).
- `--check` accepts a record whose `errors` list is not empty while `passed` is true (B15; `lib.rs:2259-2262` reads only `passed`), whereas R9 refuses the same record (a18).
- Scenario: a hand-edited record that keeps a refusal under `errors` but sets `passed: true` checks as current.

**P3-4. Other R9 gaps for hand-made records.**
- `[patch]` and `[replace]` in the workspace manifest are not read, so a dependency redirected to a local folder needs no `local_dependencies` entry (N28; `declared_path_dependencies`, `overclaim_scan.py:894-928`).
- Only the last name of a ref is checked (N20).
- A `[lib] path` outside the folder passes (N33).
- A stray .rs file that no module declares can carry a cited test (N32). This falls under the rubric's stated limit.

**P3-5. The P3-6 rewording drops one unported check.**
- Example 3.7 has two unported Python checks: the equal-amplitude check and the reflection-sign check.
- The new parenthetical names only "the reflection-sign check of Example 3.7". The E-NOTPORTED list therefore accounts for 14 of the 15 checks it counts. I counted 2 + 2 + 1 + 2 + 4 + 1 + 2 from `python_reference.json` and `rust_rows.jsonl`.
- Where: `dag/derivation_dag.json:22000` and `:71437`, `dag/derivations/implementation/theory_of_finite_qm.md:7941`, `docs/evidence/nodes/CAW-RESIDUAL-ENGINE-RUST.md`, and `dag/derivations/20_continuum_interface/tfq_2652_caw_residual_engine_rust.md`.
- Fix: say "the two reflection-branch checks of Example 3.7".

**P3-6. The title of commit 823cc348 says "close the cargo environment", but only two variables are removed.**
- `WRITE_SWITCHES` and `cargo_command` are at `lib.rs:1889-1900`. `RUSTFLAGS`, `RUSTC`, `RUSTC_WRAPPER` and `CARGO_PROFILE_*` (for example `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false`, which undoes the workspace's `overflow-checks = true`) still reach cargo.
- The recorded `rustc -vV` comes from the `rustc` on `PATH` (`lib.rs:2094`). That is not the compiler cargo uses when `RUSTC` or `RUSTC_WRAPPER` is set.
- The README text (`evidence/least_action/README.md:165-167`) is accurate; only the commit title claims more.
- Scenario: a run with `RUSTFLAGS` set in the caller's shell records the standard toolchain report for a differently built crate.

**P3-7. The committed review is not "recorded as written, except that one check name is rephrased".**
- Header: `docs/overclaim/reviews/2026-11-11_pr-607-head-review.md:3`.
- Compared with the reviewer's file, three passages differ (lines 65, 139 and 471 at head): a phrase about who sent a note during the review, the per-node note on CAW-RESIDUAL-ENGINE-RUST, and P3-6.
- The P3-6 change also removes the reviewer's suggested wording. That wording would have covered both Example 3.7 checks (see P3-5).
- Line 3 has a comma splice ("rules, The").

**P3-8. Commit eeeea70c on its own fails `overclaim_scan --strict`.**
- At eeeea70c the scanner gives 3 HIGH on the three Rust nodes, as its message says. The record gained `included_files` only in 823cc348.
- This matters only if the branch is merged without squashing and then bisected, or checked per commit.

**P3-9. Commit messages and pre-existing staleness.**
- eeeea70c reports "15 new scanner test cases", but pytest collects 12 more (68 to 80).
- Its "15 hand mutants of the new code" are recorded nowhere in the tree.
- `code/rust/Cargo.contract.score.yaml` (artifact hash) and `lean4/ClassicalActionWave.contract.score.yaml` (three evidence hashes, including `evidence/classical_action_wave/verification.json`) were already stale at 6e4f3244.
- Earlier commits of this PR changed their bound files again (155b68b9 for Cargo.toml; 14ff1acf and others for verification.json).
- Neither is in the scope of `score_scope_contracts` or `governance-check`, so no gate notices.

**P3-10. Carried over: no CI job runs `least_action_replay --check` or the tests of the three crates.**
The answer leaves this to the owner. Until then, P2-1 and P3-1 to P3-4 are reachable by a hand-edited
record with no automatic check failing.

## Merge recommendation

Do not merge until P2-1 is fixed (or the answer to the earlier P2-2 is narrowed to sibling crates); the rest is P3 and can follow, starting with the E-NOTPORTED wording (P3-5).

## Answer to the findings

Fixed on the branch after this verification, in 6c65dab2 (scanner, rubric, Example 3.7 wording), 0f3ceb81
(harness) and the commit that adds this section (harness follow-up, mutation record, companions, views).
Nothing below changes a node status.

| finding | answer |
|---|---|
| P2-1 | Fixed in R9: the sources of a row must hold exactly one `Cargo.toml`, so a folder that holds other crates cannot be a row (the folder's completeness check makes every manifest under it a source). `test_r9_a_row_binds_one_crate_not_a_parent_of_crates` is N29b in small: a row for a root package that lists every file under `code/rust` gives HIGH with "sources list 3 Cargo.toml files". |
| P3-1 | R9 refuses `include!`, a `#[path]` attribute (also set through `#[cfg_attr(..., path = ...)]`) and a manifest that names a file to compile outside the crate folder (`[lib]`, `[[bin]]`, `[[test]]`, `[[example]]`, `[[bench]]` path, `build`). The harness refuses `include!` and `#[path]` (also through `cfg_attr`) in every source of a table crate. Still not checked, and stated in the README limits: manifest target paths by the harness, and includes in the sources of a dependency by either tool. |
| P3-2 | Fixed: R9 reads `include_str!` and `include_bytes!` with any delimiter, a trailing comma and a space before `!`, as the harness does, and refuses a raw string, `concat!`, an absolute path and a path that leaves the repository (N2 to N7 and N10 are test cases now). |
| P3-3 | R9 requires an `errors` list and that it is empty; `--check` refuses a record whose `errors` is absent, not a list, or not empty. R9 now requires the lines of a `-vV` report (version, a 40-digit `commit-hash`, `host`, `release`). Both tools still check the reports by form only, not against the installed tools, as stated. |
| P3-4 | R9 refuses a `[patch]` or `[replace]` table in the workspace manifest and a `[lib] path` outside the folder. Names of a ref before its last one, and a `.rs` file that no module declares, stay stated limits in the rubric. |
| P3-5 | Fixed: the text reads "the equal-amplitude and reflection-sign checks of Example 3.7" in the node, its record, the jsonl and md views, the TFQ-2652 note and the node page, so the list accounts for all 15 unported checks. |
| P3-6 | The pushed commit title is not rewritten. The code now matches it: every cargo run and both `-vV` calls run without the compiler, flag, wrapper and rustdoc variables (and their `CARGO_BUILD_*` forms), every `CARGO_PROFILE_*` and every `CARGO_TARGET_<triple>_*` variable; `CARGO_TARGET_DIR` is kept. `RUSTUP_TOOLCHAIN`, `CARGO_HOME`, `PATH`, the other `CARGO_*` variables and the linker still reach cargo (README). |
| P3-7 | Fixed: the header of the head review names the three rephrased passages, and the comma splice is gone. |
| P3-8 | Known and not changed: the stack is merged with merge commits, so eeeea70c stays a commit at which `--strict` gives 3 HIGH (its message says so). |
| P3-9 | The pushed message of eeeea70c overcounts its test cases (12 collected) and is not rewritten. The scanner mutants of this round are listed below. The two older companions (`code/rust/Cargo.contract.score.yaml`, `lean4/ClassicalActionWave.contract.score.yaml`) were stale before this branch and are outside its gates; they are left for a separate change. |
| P3-10 | Unchanged: adding a CI job for `--check` and the crate tests is the owner's call. |

Scanner mutants of this round (one edit each, `scripts/test_overclaim_scan.py` run, source restored), all
killed: one `Cargo.toml` per row weakened to at least one; `include!` not refused; `#[path]` not refused;
an absolute path accepted; a path that leaves the repository accepted; the manifest-path check off; the
`build` key not read; `[[test]]` not read; `[lib] path` not read; the end of a manifest path's check
weakened; `[patch]` check off; a missing `errors` list accepted; the `release` line not required; a short
commit hash accepted; a trailing comma refused; a space before `!` not read; braces not read; spaces in
`# [ path` not read; the `cfg_attr` form not read; the `cfg_attr` scan not stopped at `]`; no word
boundary before `path` in `cfg_attr` (survived at first; killed by a negative case `my_path = "x"`).
21/21. Scanner tests: 101 (186 with the auto tests). Harness mutants: 19/19, in
`evidence/least_action/least_action_replay_mutations.txt`; harness tests: 108.
