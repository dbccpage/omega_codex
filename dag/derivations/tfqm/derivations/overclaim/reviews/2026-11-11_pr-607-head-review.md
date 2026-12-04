# Review of the final head of PR #607 (commit 50570523)

Status: independent review, awaiting the owner's review. AuthorityEffect: None. Recorded as written, except for three passages rephrased to follow the repository's writing rules: who sent a note during the review (Method), the per-node note on CAW-RESIDUAL-ENGINE-RUST, and finding P3-6, which no longer quote the check name or the suggested replacement. The review's own scripts under `<scratchpad>` were not committed. The answer to each finding is in the last section; the verification of those answers at the next head is `2026-11-12_pr-607-final-head-verification.md`.

Reviewed commit: `505705232e080364184a3d741a1568f615619cc1` (from `git rev-parse HEAD` in the review worktree).
Base: `6e4f3244` (merge base `6e4f32442822`). Date: 2026-11-11.

The branch head later moved to `8369a91eb8f070894bf231ae3ed5c2f1b862e0db`. That commit is a merge with parents
50570523 and `54222f1d6ad525ff936fe1e61f2688d3dfe45df0`, the rebased #604 head. The review is of 50570523.
The delta to 8369a91e was checked separately; see "Later head 8369a91e".

This review looks for what is wrong. It is the second review of the final head that
`docs/overclaim/reviews/2026-11-11_least-action-mechanization.md:276` promises; that earlier review
covered 1f3ed6e5.

## Scope

The changes in the 24 commits from 6e4f3244 to 50570523, as follows.

- DAG: 11 new nodes, which are records TFQ-2648 to TFQ-2658:
  - VAR-FISHER-EL-IS-Q-LEAN, VAR-WAVE-EXACT-WITH-Q-LEAN
  - CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN, CAW-LEMMA31-CONSTANT-START-LEAN
  - VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN, VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN
  - VAR-GRAPH-CENSUS-N7-RUST, VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST, CAW-RESIDUAL-ENGINE-RUST
  - VAR-LEAST-ACTION-ADMISSION-LEDGER, CAW-LEAST-ACTION-ADMISSION-LEDGER

  Four existing nodes also changed:
  - VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC (TFQ-2640)
  - VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL (TFQ-2644)
  - VAR-SMOLIN-LARGE-N-ADMISSIONS (TFQ-2645)
  - VAR-SMOLIN-FINITE-N-DEPARTURES (TFQ-2647)

  That makes 15 changed nodes. No existing node changed status.
- Lean: `lean4/VarietyFisher.lean`, `lean4/ClassicalActionCounterexamples.lean` and `fm/lean/Math/Combinatorics/VarietyGraph.lean`, plus their import `fm/lean/Math/Analysis/ClassicalActionWave.lean`.
- Rust crates:
  - `code/rust/src/classical_action_wave`
  - `code/rust/src/variety_graph`
  - `code/rust/src/variety_fisher`
  - `code/rust/src/least_action_replay` (the harness)
- Evidence: `evidence/least_action/` and `evidence/lean_receipts/least_action_lean_replay.json`.
- Rule R9 in `scripts/overclaim_scan.py` and its tests.

The task listed 4 owner items and 3 points carried over from #604. All of them are answered below.

## Method

All work was done in detached worktrees at 50570523, both under the scratchpad:
- `review_head` was used for reading, the scanner and the tests.
- `review_attack` was used for the attacks. It was restored with `git checkout -- . && git clean -fdxq` after each attack.

The main checkout was not edited. One pytest invocation ran with the main checkout as its working
directory after a failed `cd` (the disk was full at that moment). Afterwards
`git status --porcelain` in the main checkout printed nothing. Ignored `__pycache__` folders may have
been written there.

The disk filled up once during the review, when 27 MB was free. While it was full:
- `git worktree add` of a base worktree at 6e4f3244 failed with "No space left on device";
- the pytest run described above went to the main checkout and its result was discarded.

I freed space with `git worktree prune` and by deleting `review_target/debug`. The base comparison of
`pytest dag/derivations/implementation/tests` was then rerun with review_attack checked out at 6e4f3244 (result below).

No cargo or Lean command failed. Every one ended with a complete result line, and a full disk produces a
failure, not a pass. I could not rule out that an attack edit had silently not been written while the disk
was full, so after a note during the review I reran both attack sets, once more than 7 GB was free:
- the 23 harness attacks: same exit code for every attack;
- the 43 R9 attacks, controls included: same outcome for every attack.

There is one target folder (`review_target`).

Every cargo command used `CARGO_TARGET_DIR=<scratchpad>/review_target` and `--offline`. `WRITE_EVIDENCE` and
`TFQM_WRITE_EVIDENCE` were never set; the test script runs `unset WRITE_EVIDENCE TFQM_WRITE_EVIDENCE` first.
`scripts/score_scope_contracts.py prepare` was not run. Nothing was committed, pushed or posted.

Commands run, with the exact result lines further below:

1. Scanner:
   - `python3 -I -X utf8 scripts/overclaim_scan.py --changed-since 6e4f3244 --strict`
2. Cargo tests, run from `code/rust` in review_head:
   - `cargo test --offline --release -p P` for P in tfqm_classical_action_wave, tfqm_variety_graph, tfqm_variety_fisher, least_action_replay
   - `cargo test --offline -p tfqm_classical_action_wave` (debug)
   - `cargo test --offline --release -p P -- --ignored` for the same four packages
   - then `git status --porcelain` in the worktree, which printed nothing: the ignored tests of tfqm_classical_action_wave (and the others) changed no file.
3. Harness: the `least_action_replay --check` binary (copied to the scratchpad, run with `--root` at the attack worktree), once at head and once after each of 23 single-input edits (attack log below).
4. R9 attacks: a Python driver (`<scratchpad>/tools/r9_attacks.py`). It applies one edit to the DAG or record in review_attack, re-hashes the record where the attack needs a hash-current record, and runs the scanner with `--changed-since 6e4f3244 --strict`. It then restores the tree.
5. Lean:
   - each module was compiled in a scratch folder with `LEAN_PATH=<scratchpad>/lean_build <lean-4.35.0>/bin/lean -o M.olean M.lean`, in import order: ClassicalActionWave, VarietyFisher, ClassicalActionCounterexamples, VarietyGraph;
   - then an `Audit.lean` with `#print axioms` for every declaration cited by a node;
   - then `sha256sum` of the sources, compared with the receipt;
   - then a grep for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` and `extern` over the three new modules and the evidence mutation files.
6. Governance (from the worktree root):
   - `python3 -I -X utf8 dag/derivations/implementation/validate_derivation_dag.py --repo-root .`
   - `python3 -I -X utf8 dag/derivations/implementation/evidence/build_evidence.py --check`
   - `python3 -I -X utf8 verification/source_digest.py --check`
   - `python3 -I -X utf8 scripts/build_readme_facts.py --check`
   - `python3 -I -X utf8 verification/contracts.py check`
   - `python3 -I -X utf8 scripts/score_scope_contracts.py check --changed-since 6e4f3244`
   - `governance-check --root . check --changed-since 6e4f3244` (built with `cargo build --offline --locked --release --bin governance-check`)
   - `python3 -I -X utf8 scripts/auto/anti_pattern_lint.py --changed-since 6e4f3244`
   - `python3 -I -X utf8 scripts/auto/symmetry_scan.py`
   - `python3 -m pytest -q -p no:cacheprovider dag/derivations/implementation/tests`
   - `python3 -m pytest -q -p no:cacheprovider scripts/test_overclaim_scan.py scripts/auto/test_auto_checks.py`

   The one failing command was rerun with review_attack checked out at 6e4f3244 and then returned to 50570523.
7. Independent recomputation, with scripts written for this review in `<scratchpad>/indep/`:
   - a C enumeration of all labelled graphs (`census.c`);
   - exact-fraction Python for the variety table (`variety_series.py`, `triple_rows.py`, `variety_pairs.py`);
   - SymPy for the two counterexamples (`caw_check.py`);
   - plus the repository's own `dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py` and `dag/derivations/20_continuum_interface/checks/var-fisher-variation-is-bohm-potential.py`.
8. Reading: every changed node, the four TFQ records whose nodes changed, the evidence READMEs and admissions files, and the prose of the new modules, checked against the writing rules.

## Results of the owner items and the #604 points

| item | verdict | evidence |
|---|---|---|
| (1, P1) R9 requires complete run records; a hash-current record with `ignored_run` missing and `expected_outputs=[]` gives HIGH | fixed | Attack a12, the owner's exact case, gives HIGH ("tfqm_variety_graph: no ignored_run"). a10 (no ignored run) and a11 (empty outputs) each give HIGH alone. a13-a16b (boolean, float, string, zero or negative counts) give HIGH. The test `test_r9_review_case_no_ignored_run_and_no_expected_outputs_is_high` passes. |
| (2, P1) `// fn nonexistent_proof() {}` is not a definition | fixed as stated; small gaps remain | a1 (line comment), a2 (nested block comment), a2b (doc comment), a3 (string) and a4 (raw string) all give HIGH. Not caught: a name that only occurs in `stringify!(fn x() {})` (a5), in an uninvoked `macro_rules!` body (a6), under `#[cfg(any())]` (a7), or as a bodiless `extern` declaration (a7b); and a bare file ref with no symbol (a8). See P3-1. |
| (3, P2) the record binds Cargo.toml, Cargo.lock, dependency sources and toolchain; a modified Cargo.lock is detected | partly | The harness records all four, and `--check` refuses an edited Cargo.lock (A1), Cargo.toml (A2), dependency source (A3, A4), `code/rust/.cargo/config.toml` (A15) and `code/rust/rust-toolchain.toml` (A16). R9 gives HIGH on a stale Cargo.lock (a23) and on a missing Cargo.lock entry (a25). Gaps: (a) the test inputs read through `include_str!` are bound by neither, and a tree whose crate test fails passes both (P2-1); (b) R9 does not require the toolchain (a19) and trusts `local_dependencies` as declared, so `[]`, a missing folder or an absolute path passes (a27-a29) (P2-2); (c) `--check` only checks the form of the toolchain report and ignores ancestor `.cargo/config.toml` and `rust-toolchain.toml` files (A13, A14, A17) (P3-3); (d) no CI job runs `--check` (P2-2). |
| (4, P2) a review of the final head, with the exact HEAD and governance outcomes | fixed by this file | HEAD `505705232e080364184a3d741a1568f615619cc1`; the outcomes are listed below. |
| #604-1: TFQ-2640/2644 cite runnable Rust `#[test]`s, including one asserting the N=6 distribution {4:1,5:6,6:1} | fixed in the nodes, not in the records (partly) | VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC cites `six_points_variety_distribution_has_a_unique_maximizer` (`code/rust/src/variety_graph/lib.rs:1510-1524`). It is `#[test]`, not ignored, and asserts {4:1,5:6,6:1}, a total of 8 and one graph at the maximum 6. It ran in the default run ("27 passed; 0 failed; 1 ignored"). VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL cites four `#[test]`s in `code/rust/src/variety_fisher/tests/fisher_q_identities.rs` ("6 passed"). The records TFQ-2640 and TFQ-2644 in `dag/derivation_dag.json` still have `"rust": []` and obligations that contradict the nodes (P2-4). |
| #604-2: S-GAP stated against the renormalised target -(hbar^2/8m)(Z_V(N) V_N - C_R) vs (hbar^2/8m)∫(grad rho)^2/rho, with normalisation, constant, density map, cutoff scaling and boundaries | fixed | All five are declared in VAR-SMOLIN-LARGE-N-ADMISSIONS, in `evidence/least_action/variety_fisher_engine/admissions.json` and in the variety_fisher README and report. The old unrenormalised wording survives only as a quotation in the historical review file at line 151, which is acceptable. |
| #604-3: the N=6 maximum is unique and no text says otherwise; N=7 has 25 graphs at V'=7 | fixed | The independent census gives N=6: {4:1, 5:6, 6:1} and N=7: 25 graphs at 7. I found no text that says the N=6 maximum is shared. The record copy of TFQ-2640 still says "N = 7 ... was not run", which is false but is not a uniqueness claim (P2-4). |

## Per-node table

FULL means the evidence supports the statement as written. NARROWED means it supports less than the
statement says. OVERCLAIM means the status or prose goes beyond the evidence.

| node (record) | status | evidence | verdict | note |
|---|---|---|---|---|
| VAR-FISHER-EL-IS-Q-LEAN (TFQ-2648) | PROVED_LEAN | `fisher_variation_is_bohm_potential`, `fisher_el_eq_q`, `fisher_el_eq_q2`, `fisher_el_eq_q3`; standard three axioms | FULL | The statement is a ring identity with derivations, rho = a*a, a*ai = 1 and D k = 0, and so are the theorems. The statement does not claim analytic content. |
| VAR-WAVE-EXACT-WITH-Q-LEAN (TFQ-2649) | PROVED_LEAN | `wave_exact_with_q`, `wave_exact_with_q3`, `residual_is_minus_q`, `residual_is_minus_q3` | FULL | Every hypothesis in the statement (I*I = -1, h*hi = 1, the phase laws, 8k = h^2 mi, doubled residuals) is a hypothesis of the theorems, and none is missing. |
| CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN (TFQ-2650) | PROVED_LEAN | `gaussian_classical_equations`, `gaussian_residual`, `gaussian_residual_ne_zero` | FULL | G is a symbol with the law 2 Dx G = -(x si si) G, as the statement says. The hypotheses are not vacuous: the finite ring F_3[x]/(x^3) satisfies all of them and gives residual 1, which is not 0. |
| CAW-LEMMA31-CONSTANT-START-LEAN (TFQ-2651) | PROVED_LEAN | `cs_classical_equations`, `cs_residual`, `cs_residual_ne_zero` | FULL | SymPy gives HJ = C = 0 and S/E = 2 hbar^2 m^-1 c^2 t^4 u^-3; the undoubled value is 18/125 at the sample point. |
| VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN (TFQ-2653) | PROVED_LEAN | 6 declarations, including `leibnizian_iff_trivial_automorphisms` and `aut_of_indiff_all` | FULL | The theorem is for every N, with Lean-core definitions matching the statement's Within, Indiff, K, R and Leibnizian. |
| VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN (TFQ-2654) | PROVED_LEAN | 10 declarations; `checkAll_sound` plus `decide +kernel` for N = 2, 3, 4 | FULL | Claims N = 2, 3, 4 only. The witness `gk2` (mask 694) was recomputed: edges (0,2)(0,3)(0,5)(1,2)(1,4)(2,3), K_02 = 2, K_13 = 1, K_45 = 2, R = [2,1,2,1,2,2], V' = 4. |
| VAR-GRAPH-CENSUS-N7-RUST (TFQ-2655) | COMPUTATIONALLY_CHECKED | 6 Rust refs; record row tfqm_variety_graph (27 passed, 1 ignored passed) | FULL | Every count was recomputed independently (below). |
| VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST (TFQ-2656) | COMPUTATIONALLY_CHECKED | 9 Rust refs; record row tfqm_variety_fisher (33 passed, 2 ignored passed) | FULL | All 210 table rows were recomputed. "All 30 series" counts readings that are identical (P3-5). |
| CAW-RESIDUAL-ENGINE-RUST (TFQ-2652) | COMPUTATIONALLY_CHECKED | 6 Rust refs; record row tfqm_classical_action_wave (95 passed, 2 ignored passed) | FULL | The statement says each verdict is about a presentation, and its bottleneck keeps E-PRES open. Of the 27 Python checks, 12 are ported and 15 are not, as stated. One check name trips a writing rule (P3-6). |
| VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC (TFQ-2640) | COMPUTATIONALLY_CHECKED | the Rust test above plus the Python check | FULL for the node | The record copy is stale (P2-4). The general step "K_ij <= N-1" is prose, which the bottleneck admits. |
| VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL (TFQ-2644) | COMPUTATIONALLY_CHECKED | 4 Rust tests plus the SymPy check (PASS for d = 1, 2, 3) | FULL for the node | The record copy is stale and says "Not yet in Lean", although TFQ-2648 now proves items (2) and (3) and more (P2-4). |
| VAR-SMOLIN-LARGE-N-ADMISSIONS (TFQ-2645) | OPEN | admissions list | FULL as an OPEN list | Restates S-GAP against the renormalised target. My readings of the source equations (eq. 30 and similar) were not recomputed. |
| VAR-SMOLIN-FINITE-N-DEPARTURES (TFQ-2647) | OPEN | departures list | FULL as an OPEN list | Claims nothing proved. |
| VAR-LEAST-ACTION-ADMISSION-LEDGER (TFQ-2658) | OPEN | 29 ledger rows | FULL | The row counts match the statement: 7 CS open, 1 CS paid, 2 CS_Q, 10 finite open, 9 finite paid. |
| CAW-LEAST-ACTION-ADMISSION-LEDGER (TFQ-2657) | OPEN | 4 ledger rows | FULL | The counts match. |

Verdict counts: 15 FULL, 0 NARROWED, 0 OVERCLAIM. No status change is needed.

## Numbers recomputed

All of these match the repository unless stated otherwise.

- Graph census, by an independent C enumeration of every labelled graph, N = 2 to 7.
  - Connected graphs: 1, 4, 38, 728, 26704, 1866256.
  - Leibnizian is the same as having only the trivial automorphism in every case, with 0 disagreements.
  - N = 6: 5760 labelled Leibnizian graphs, 5760/720 = 8 classes, with V' distribution {4:1, 5:6, 6:1}.
  - N = 7: 725760 labelled graphs, 725760/5040 = 144 classes, with distribution {19/6:1, 11/3:2, 4:4, 9/2:7, 5:29, 11/2:14, 6:62, 7:25}; 2^21 = 2097152 labelled graphs in all.
- The Python check prints PASS, and its output is byte-identical to `evidence/least_action/variety_graph_engine/n6_output.txt`.
- The mask-694 witness, as in the table above.
- Variety table:
  - All 210 rows of `table_output.txt` (N = 8 to 512; F0 and F1; scalings a, b, c; K1, K2, K3; C0 and C1) recomputed with an O(N^2) per-k formula: 0 mismatches. The 90 rows at N = 8, 16 and 32 were also checked by brute triple sum: 0 mismatches.
  - 30 series: all strictly increasing, all with V_512/V_256 strictly between 3/2 and 5/2, and all with |gap| at 512 greater than at 8. Only 17 of the series are distinct (K2 = K3 always, and C0 = C1 where no distance equals R).
  - The F0, K1, R = infinity closed form and its m = 1 bound hold for N = 2 to 24, 32, 64, 100 and 200.
  - The pair-sum identity holds on random rationals for N = 2 to 14 (K1, and K2 = K3).
  - N = 2: K1 = 0 and K2 = K3 = 1/(2 D^2).
  - Eq. 56: E - C/(V/A) = 27/2 on {0,1,3} and on {0,2,6}.
- Fisher integral of family F1: 7/96 (by hand).
- Counterexamples (SymPy):
  - Gaussian: HJ = C = 0, and the 4S identity holds.
  - Constant start: HJ = C = 0, S/E = 2 hbar^2 m^-1 c^2 t^4 u^-3, undoubled value 18/125.
  - The finite model F_3[x]/(x^3) meets every Gaussian hypothesis, with residual 1.
- 216 instances in `fisher_q_identities.rs` = 3·4·3·2·3, of which 72 are stationary.
- Ledger row counts, as in the table above.
- Not recomputed: "17 of 19 mutants" and the other mutation-campaign counts, the review-round claims, the L4C and L4D grades, clippy, and the Lean mutation files.

## R9 attack log

Unless noted, each attack targets VAR-GRAPH-CENSUS-N7-RUST. It is one edit, re-hashed where the attack needs a hash-current record, then `--changed-since 6e4f3244 --strict`.

Controls:

| id | edit | expected | result |
|---|---|---|---|
| a0 | none | pass | pass |
| a0b | DAG and record re-serialised | pass | pass |
| a0c | real test added as a new ref | pass | pass |

Symbol resolution:

| id | edit | expected | result |
|---|---|---|---|
| a1 | ref to a fn only in `// fn nonexistent_proof() {}` | HIGH | HIGH |
| a2 | only in a nested block comment | HIGH | HIGH |
| a2b | only in a doc-comment code block | HIGH | HIGH |
| a3 | only in a string literal | HIGH | HIGH |
| a4 | only in a raw string `r##"..."##` | HIGH | HIGH |
| a5 | only in `stringify!(fn nonexistent_proof() {})` | HIGH | **pass** |
| a6 | only in an uninvoked `macro_rules!` body | HIGH | **pass** |
| a7 | only under `#[cfg(any())]` | HIGH | **pass** |
| a7b | bodiless fn in an `extern "C"` block | HIGH | **pass** |
| a8 | bare file ref with no symbol | HIGH | **pass** |
| a9 | real fn in a file no row lists (`code/rust/src/fsp/bqnf.rs`) | HIGH | HIGH |

Run records:

| id | edit | expected | result |
|---|---|---|---|
| a10 | `ignored_run` removed | HIGH | HIGH |
| a11 | `expected_outputs: []` | HIGH | HIGH |
| a12 | the owner's case: both of the above, hash-current | HIGH | HIGH |
| a13, a14, a15 | `default_run.passed` as true, 27.0, "27" | HIGH | HIGH |
| a16 | default passed 0, ignored passed 1 | HIGH | HIGH |
| a16b | `ignored_run.passed = -1` | HIGH | HIGH |
| a17 | `ok: true` while `result_lines` say "26 passed; 1 failed" | HIGH | **pass** |
| a18 | top-level `errors` not empty while `passed: true` | HIGH | **pass** |
| a19 | `toolchain` removed | HIGH | **pass** |
| a20 | schema v1 | HIGH | HIGH (no row covers) |
| a21 | top-level `passed: false` | HIGH | HIGH |

Hashes and build inputs:

| id | edit | expected | result |
|---|---|---|---|
| a22 | lib.rs edited, record not re-hashed | HIGH | HIGH |
| a23 | Cargo.lock edited, not re-hashed | HIGH | HIGH (all three crates) |
| a24 | Cargo.lock edited and re-hashed, as a rerun would do | pass | pass |
| a25 | `build_inputs` lacks Cargo.lock | HIGH | HIGH |
| a26 | one governance file dropped while `local_dependencies` lists governance | HIGH | HIGH |
| a27 | `local_dependencies: []`, `build_inputs` only the workspace Cargo.toml and Cargo.lock (the crate depends on governance) | HIGH | **pass** |
| a28 | `local_dependencies` names a folder that does not exist | HIGH | **pass** |
| a29 | `local_dependencies` has an absolute path (`/usr/share/doc`) | HIGH | **pass** |
| a30 | `local_dependencies` has a `..` path | HIGH | HIGH |

Row coverage and outputs:

| id | edit | expected | result |
|---|---|---|---|
| a31 | variety_graph row deleted; `variety_graph/lib.rs` added to the variety_fisher row's sources | HIGH | **pass** |
| a32 | ref file listed as `variety_fisher/../variety_graph/lib.rs` in the fisher row | HIGH | **pass** |
| a33 | absolute source path in a row | HIGH | HIGH |
| a34 | a complete row plus an incomplete copy for the same crate | HIGH | HIGH |
| a35 | `expected_outputs` set to README.md (hash-current, unrelated) | HIGH | **pass** |
| a36 | include_str input `variety_graph_engine/mutation_receipt.json` edited, record untouched | HIGH | **pass** |
| a37 | record moved to a new filename (schema v2), old file removed | pass | pass |

Scanner tests: `153 passed, 1 warning in 13.71s`. They include the two new tests for the owner's items
and the lockfile staleness tests.

## Harness check attack log

Each attack is one edit in review_attack, then `least_action_replay --check --root <review_attack>`, then a restore with `git clean -fdxq`.

| id | edit | exit | result |
|---|---|---|---|
| baseline | none | 0 | "check: the Lean receipt matches the working tree (6 rows)" / "check: the verification record matches the working tree" |
| A1 | byte appended to `code/rust/Cargo.lock` | 1 | StaleReceipt, build input hash |
| A2 | comment added to `code/rust/Cargo.toml` | 1 | StaleReceipt |
| A3 | `code/rust/src/governance/src/lib.rs` edited | 1 | StaleReceipt |
| A4 | `governance/src/added.rs` added | 1 | "build input file is not in the record" |
| A5 | `governance/src/added.json` added (not .rs) | 0 | not noticed |
| A6 | `variety_fisher/tests/fisher_q_identities.rs` edited | 1 | StaleReceipt |
| A7 | `.rs` file added in variety_graph | 1 | "source file is not in the record" |
| A8 | `n7_output.txt` edited | 1 | StaleReceipt |
| A9 | `table_output.txt` deleted | 1 | ExpectedMissing |
| A10 | `variety_graph_engine/mutation_receipt.json` edited (include_str input) | 0 | **not noticed** |
| A11 | `variety_fisher_engine/mutation_receipt.json` edited (include_str input) | 0 | **not noticed** |
| A12 | `classical_action_wave_engine/python_reference.json` edited (include_str input) | 0 | **not noticed** |
| A13 | repository-root `.cargo/config.toml` added (gitignored at `.gitignore:36`) | 0 | not noticed |
| A14 | `code/.cargo/config.toml` added | 0 | not noticed |
| A15 | `code/rust/.cargo/config.toml` added | 1 | refused |
| A16 | `code/rust/rust-toolchain.toml` added | 1 | refused |
| A17 | repository-root `rust-toolchain.toml` added | 0 | not noticed |
| A18 | `governance/policy.json` edited | 0 | not noticed (documented) |
| A19 | variety_graph companion yaml edited | 0 | not noticed (documented) |
| A20 | `fm/lean/Math/Analysis/ClassicalActionWave.lean` edited | 1 | StaleReceipt in the Lean receipt |
| A21 | the harness's own lib.rs edited | 0 | not noticed (the harness does not bind itself) |
| A22 | symlink `.rs` added in variety_graph | 1 | refused |
| A23 | root package `src/lib.rs` edited | 0 | correct: it is not a dependency |

Consequence of A10, shown end to end: with one byte appended to
`evidence/least_action/variety_graph_engine/mutation_receipt.json`, `--check` exits 0, but
`cargo test --offline --release -p tfqm_variety_graph` prints
"test tests::mutation_campaign_matches_receipt ... FAILED", panics at
`src/variety_graph/lib.rs:1184:9` and ends with "test result: FAILED. 26 passed; 1 failed". R9 also passes
this tree (a36).

## Lean rebuild and axioms

Each module compiled with exit 0 and no diagnostics:
- ClassicalActionWave: about 1 s; its own `#print axioms` lines show only the standard three.
- VarietyFisher: exit 0.
- ClassicalActionCounterexamples: about 2 s.
- VarietyGraph: about 68 s.

The SHA-256 of each source matches the receipt `evidence/lean_receipts/least_action_lean_replay.json`:

| module | SHA-256 prefix |
|---|---|
| ClassicalActionCounterexamples | 633c7531 |
| ClassicalActionWave | bb70b0e2 |
| VarietyFisher | 61bef108 |
| VarietyGraph | a491bd9e |

The receipt has 6 rows, exit 0, scan and audit passed, `checked_at` 22:20:54, and `imports_sha256` bb70b0e2
on the four rows that import ClassicalActionWave.

`#print axioms` of all 30 cited declarations matches the receipt row for row:
- `aut_of_indiff_all` uses `[propext, Quot.sound]`;
- `automorphism_indiff`, `indiff_zero`, `k_ge_one` and `r_ge_one` use no axioms;
- `path3_K01` uses `[propext]`;
- the other 23 use `[propext, Classical.choice, Quot.sound]`.

No declaration uses any other axiom.

The token search found 0 hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or
`extern` in the three new modules and the evidence mutation files. Hits elsewhere are only in the generated
`lean4/contract/challenge/*.lean` files, where they are intended.

## Governance and test outcomes

Head 50570523:

| # | command | exit | result line |
|---|---|---|---|
| 1 | validate_derivation_dag | 0 | `nodes=1026 routes=1034 records=1078 failures=0` |
| 2 | build_evidence --check | 0 | `evidence map current` |
| 3 | source_digest --check | 0 | `source digest: 4c50b47687939a8df55bc4c8f9e4d206010ff8866577c49a130150fc3a37dce5 (1791 files) (matches verification/source_digest.txt)` |
| 4 | build_readme_facts --check | 0 | `README facts current` |
| 5 | contracts.py check | 0 | `contracts: 301 PROVED_LEAN nodes: 232 fully contracted, 69 partly, 0 without a contract; 1492 contracted theorems in 7 comparator groups (files and comparator configurations agree with the DAG)` |
| 6 | score_scope_contracts check --changed-since 6e4f3244 | 0 | JSON with `"blocking_errors": 0`, `"errors": []`, 17 completed scores, 4 pinned boilerplate |
| 7 | governance-check check --changed-since 6e4f3244 | 0 | `checked 21: 17 pass, 0 grandfathered, 4 boilerplate, 0 failed` |
| 8 | anti_pattern_lint --changed-since 6e4f3244 | 0 | `anti_pattern_lint: 0 HIGH, 0 MEDIUM, 0 LOW (48 changed .lean/.py files since 6e4f3244 (Lean rules: added lines))` |
| 9 | symmetry_scan | 0 | `symmetry_scan: 0 HIGH, 0 MEDIUM, 0 LOW (50 prose files; code constants always compared)` |
| 10 | pytest dag/derivations/implementation/tests | 1 | `5 failed, 99 passed, 1 skipped, 1 warning in 24.62s` |
| 11 | overclaim_scan --changed-since 6e4f3244 --strict | 0 | `overclaim_scan: scope=changes since 6e4f3244 (merge base 6e4f32442822); HIGH=0 MEDIUM=0 LOW=10` |
| 12 | pytest scanner and auto tests | 0 | `153 passed, 1 warning in 13.71s` |

The 10 LOW findings of the scanner are all R5 (unexplained fractions or numbers):
- CAW-LEMMA31-GAUSSIAN "2/4", which comes from the text "x^2/4 sigma^2" and is not a number;
- README.md:21 "0/1";
- 1/8 and 1/2 in VAR-FISHER-EL-IS-Q-LEAN;
- 19/6, 11/3, 9/2 and 11/2 in VAR-GRAPH-CENSUS-N7-RUST;
- 1506 (the arXiv id) and 27/2 in VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST;
- "216" in the TFQ-2644 note;
- the notes of TFQ-2648, 2650, 2655 and 2656.

None of them is a wrong number.

The five failures of command 10 are:
- `test_application_branches.py::test_branches_have_resolved_papers_parents_and_local_source_symbols` (1078 records against 1040 expected);
- `test_pfp_results.py::test_review_is_the_latest_review_file_of_its_folder`;
- `test_pfp_results.py::test_boilerplate_is_replaced_by_the_does_not_support_obligation`;
- `test_tensor_countermodel_receipt.py::test_countermodel_manifest_and_promotion_match_verified_scope` (pinned DAG hash);
- `test_tensor_measurement_receipt.py::test_historical_measurement_manifest_and_current_dag_claims_remain_bound` (commit 93b0f10a is absent from this shallow clone).

At base 6e4f3244 the same command gives `5 failed, 99 passed, 1 skipped`: the same five tests fail, the first with 1067 against 1040. The PR did not cause them.

Cargo (release; `--offline`):

| package | default run | `--ignored` run |
|---|---|---|
| tfqm_classical_action_wave | 21 + 65 + 2 (1 ignored) + 4 + 3 (1 ignored) + 0 = 95 passed, 0 failed; the debug build gives the same | 1 + 1 = 2 passed |
| tfqm_variety_graph | `test result: ok. 27 passed; 0 failed; 1 ignored` | `test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 27 filtered out; finished in 31.32s` |
| tfqm_variety_fisher | lib `test result: ok. 27 passed; 0 failed; 2 ignored`; `fisher_q_identities` `test result: ok. 6 passed; 0 failed` | `test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 27 filtered out; finished in 170.82s` |
| least_action_replay | `test result: ok. 95 passed; 0 failed; 0 ignored` | 0 tests |

These numbers match `evidence/least_action/verification.json` (95/2, 27/1, 33/2). The worktree was clean afterwards.

CI: no workflow runs `least_action_replay --check` or `cargo test` for the three new crates.
`.github/workflows/governance.yml:60` tests only the governance package. `overclaim.yml` runs the scanner,
so R9 is the only automatic gate on the Rust record.

## Later head 8369a91e

`git diff --name-only 50570523 8369a91e` lists 59 files: 58 under `competitions/` and `README.md`.
The README diff touches only two rows of the facts block, both produced by `scripts/build_readme_facts.py`:
- Python test functions: 4757 to 4837;
- Rust test functions: 16627 to 16663.

Nothing in the scope of this review changed: no DAG, Lean, Rust, evidence or scanner file. The harness
source is therefore the same, and the harness binary built from 50570523 applies to 8369a91e.

At 8369a91e, in review_attack:

| command | exit | result line |
|---|---|---|
| `python3 -I -X utf8 scripts/overclaim_scan.py --changed-since 54222f1d --strict` | 0 | `overclaim_scan: scope=changes since 54222f1d (merge base 54222f1d6ad5); HIGH=0 MEDIUM=0 LOW=10` |
| `least_action_replay --root . --check` | 0 | `check: the Lean receipt matches the working tree (6 rows)` / `check: the verification record matches the working tree` |
| `python3 -I -X utf8 scripts/build_readme_facts.py --check` | 0 | `README facts current` |

The worktree was clean afterwards. The findings below apply unchanged to 8369a91e.

## Findings

### P1

None.

### P2

**P2-1. Test inputs read through `include_str!` are bound by neither `--check` nor R9, so a tree whose crate tests fail is reported as current.**

Where the files are read:
- `code/rust/src/variety_graph/lib.rs:953` reads `variety_graph_engine/mutation_receipt.json`;
- `code/rust/src/variety_fisher/lib.rs:1170` reads `variety_fisher_engine/mutation_receipt.json`;
- `code/rust/src/classical_action_wave/tests/reference_agreement.rs:9` reads `classical_action_wave_engine/python_reference.json`.

None of these files is a source, an expected output or a build input:
- the harness sources take only `.rs` and `Cargo.toml` files of the crate folder (`code/rust/src/least_action_replay/lib.rs`, `crate_sources`);
- `BUILD_FILES` (`lib.rs:1593`) does not list them;
- the expected outputs of variety_graph and variety_fisher do not list them.

Scenario: someone edits the variety_graph mutation receipt by hand, for example to drop a surviving mutant. `--check` exits 0 (A10) and R9 passes (a36), but `cargo test -p tfqm_variety_graph` now fails at `lib.rs:1184`. The record says `passed: true` for a tree whose tests fail, and no CI job reruns them.

The limits section `evidence/least_action/README.md:229-238` does not mention these inputs.

Fix: the harness could collect `include_str!`/`include_bytes!` paths, or list these files as expected outputs or as build inputs. Otherwise the README should state the limit.

**P2-2. R9 accepts hand-made records that the harness would never write, and it is the only automatic gate.**

In `scripts/overclaim_scan.py`:
- Coverage (`rust_evidence_gap`, lines 926-942) accepts any new row whose `sources` list the ref's file. It does not check that the row's package owns that file, so a variety_fisher row can cover a variety_graph ref after the variety_graph row is deleted (a31, a32).
- `rust_row_problem` (lines 870-902) trusts `local_dependencies` as declared. `[]`, a folder that does not exist, or an absolute path all pass (a27-a29), so the dependency binding can be removed by editing one field.
- `expected_outputs` may be any hash-current file (a35).
- The toolchain report is not required (a19).
- `result_lines` and top-level `errors` are not read (a17, a18).

Scenario: a record row with `local_dependencies: []` passes R9. A later edit to `code/rust/src/governance` then changes the build of every crate with no HIGH. With no CI job running `--check` or the crate tests, nothing else notices.

Fix: in R9, require that the covering row's package owns the ref file; reject `local_dependencies` entries that are absolute or missing; require the toolchain block; require `errors == []`. Or run `least_action_replay --check` in CI.

**P2-3. `evidence/least_action/README.md:180-192` describes a run that is not the recorded one.**

| field | README | `verification.json` at head |
|---|---|---|
| `checked_at` | 22:14 UTC | `2026-11-11T22:24:41+00:00` |
| how the record was written | "regenerated for schema v2 with `--only rust` (no Lean binary was at hand)" | — |
| tfqm_variety_graph default run | 26 passed | 27 passed |
| tfqm_variety_fisher default run | 27 passed | 33 passed |
| tfqm_variety_fisher sources | 3 | 4 |

The last commit regenerated the record but not the README, which was last changed in f6a67dfa.

Scenario: a reader checks the README against the record, finds the counts differ, and cannot tell which run is the evidence.

Fix: regenerate the paragraph and the table from the record.

**P2-4. The records TFQ-2640 and TFQ-2644 contradict their nodes and cite no Rust test.**

The stale text is at:
- `dag/derivation_dag.json:70966` (TFQ-2640 obligation): "N <= 6 only (N = 7 has 2^21 labelled graphs and was not run)". N = 7 is now run and recorded (TFQ-2655).
- `dag/derivation_dag.json:71063` (TFQ-2644 obligation): "Not yet in Lean; the derivation-ring method ... needs a division by a for item (1)". TFQ-2648 and TFQ-2649 now prove these in Lean.

Both records have `"rust": []` (lines 70972 and 71069), while their nodes cite the tests. The same text appears in:
- `dag/derivations/implementation/theory_of_finite_qm.md:7771` and `:7811`;
- `dag/derivations/implementation/theory_of_finite_qm.jsonl:657` and `:661`.

At 177ae284 the TFQ-2640 record matched its node; the node bottleneck changed later and the record was not synced. The validator passes because it does not compare the two.

Scenario: a reader of the generated `theory_of_finite_qm.md` is told N = 7 was never run and that the Fisher identity has no Lean proof.

Fix: sync the obligation and rust fields of the two records with their nodes, and regenerate the two derived files.

### P3

- **P3-1. The R9 symbol check is lexical** (`scripts/overclaim_scan.py:730-855`). A name defined only in `stringify!`, in an uninvoked `macro_rules!`, under `#[cfg(any())]` or in an `extern` block counts as defined (a5-a7b). A bare file ref with no symbol is accepted (a8). Scenario: a ref resolves to code that is never compiled as a test.
- **P3-2. The harness and R9 disagree on what passing means.** `CrateResult::passed` (`code/rust/src/least_action_replay/lib.rs:1716-1723`) accepts a default run of 0 passed if the ignored run passed one or more. R9 (`overclaim_scan.py:865`) requires the default run to pass at least one. The harness can therefore write a record that R9 rejects. This is harmless but inconsistent.
- **P3-3. `--check` does not see some files that cargo reads.** It ignores `.cargo/config.toml` in ancestor folders (`code/.cargo/`, and the repository root, which `.gitignore:36` ignores) and a repository-root `rust-toolchain.toml` (A13, A14, A17). It also ignores non-`.rs` files in dependency folders (A5). The toolchain is checked only for form (`check_toolchain`, `lib.rs:2142-2152`). Scenario: a record written on a machine with a root `.cargo/config.toml` that changes `rustflags` checks as current everywhere.
- **P3-4. The harness passes its environment to cargo unchanged** (`cargo_command`, `lib.rs:1757-1760`), so `WRITE_EVIDENCE` or `TFQM_WRITE_EVIDENCE` set by the caller reaches the `--ignored` run. That run then rewrites the expected files, and `expected_files` hashes them only after the runs (`lib.rs:1921`). The sources and build inputs, by contrast, are hashed before and after. Scenario: an operator with the variable exported records a passing run whose expected outputs were written by that same run. Fix: call `env_remove` for both variables, and hash the expected files before the runs as well.
- **P3-5. "In all 30 series"** (`dag/derivation_dag.json:21906`, `evidence/least_action/variety_fisher_engine/README.md:37`) is true, but only 17 of the series are distinct, because K2 = K3 always and C0 = C1 where no distance equals R. The count suggests more independent evidence than there is. Say "30 series (17 distinct)".
- **P3-6. Writing rule:** the CAW-RESIDUAL-ENGINE-RUST bottleneck (`dag/derivation_dag.json:22000`) and the TFQ-2652 note name one unported check by a word that the spatial-word rule forbids. It is the name of a physics case, not imagery, but it should be rephrased. I found no tool or vendor names and none of the forbidden words.
- **P3-7. `pytest dag/derivations/implementation/tests` has 5 failures**, which are present at base too. They are not caused by this PR, but they mean the DAG test suite is not a usable gate for it.
- **P3-8. The harness does not bind its own code** (A21). An edit to `least_action_replay/lib.rs` leaves the record current. This is minor, because the record is about the crates, but a record written by a changed harness cannot be told apart.

## Merge recommendation

Do not merge as is. All 15 nodes are supported as stated and no status change is needed, but before merging, fix P2-3 and P2-4 (stale README and records, both quick) and either fix P2-1 and P2-2 or state them as limits and run `least_action_replay --check` in CI.

## Answer to the findings

Fixed on the branch after this review, in eeeea70c (scanner and records) and 823cc348 (harness), with the views regenerated in the commit that adds this section. Nothing below changes a node status.

| finding | answer |
|---|---|
| P2-1 | Fixed. The harness scans every `.rs` source of a table crate for `include_str!` and `include_bytes!`, resolves each path against its file, refuses an include the crate table does not declare (or a non-literal or escaping argument), and records the files under `included_files` with their SHA-256; `--check` rescans and compares. One byte appended to each of the three files named above now makes `--check` exit 1. R9 also requires that every file a crate source reads this way is hashed in the row, and checks every extra hashed list against the working tree; one byte appended to `variety_graph_engine/mutation_receipt.json` gives HIGH on VAR-GRAPH-CENSUS-N7-RUST. |
| P2-2 | Fixed in R9 for a18, a19 and a27 to a32, and in part for a35: a covering row must be one crate (every source under the folder of its one `Cargo.toml`; at 5bc96b86 several manifests were still accepted, closed in the next round, see the final-head verification) whose manifest names the row's package; `local_dependencies` must cover every local path dependency the manifest declares, and theirs, each a crate folder; every path must be plain and repository-relative; expected outputs must be under `evidence/`; the record must have no `errors` and the full `rustc -vV` and `cargo -vV` reports. Still not read: `result_lines` (a17), and whether an expected output under `evidence/` is the one the crate table declares (a35); `--check` decides both. No CI job is added here; that is the owner's call. |
| P2-3 | Fixed. The passage of `evidence/least_action/README.md` is rewritten from the regenerated record (full run, Lean receipt 23:23:43, Rust record 23:27:51, counts 95/2, 27/1, 33/2). |
| P2-4 | Fixed. The records TFQ-2640 and TFQ-2644 in `dag/derivation_dag.json`, `dag/derivations/implementation/theory_of_finite_qm.jsonl` and `dag/derivations/implementation/theory_of_finite_qm.md` carry their nodes' obligation text and Rust refs. |
| P3-1 | A bare file ref is now refused. The lexical limit stays and is stated in the rubric: R9 does not decide whether a defined name is compiled (`cfg`, macro bodies, `extern` blocks). |
| P3-2 | Fixed: the harness, like R9, requires a passed test in the default run. |
| P3-3 | Stated as limits in the README. |
| P3-4 | Fixed: cargo runs with `WRITE_EVIDENCE` and `TFQM_WRITE_EVIDENCE` removed, and the expected and included files are hashed before and after the runs. |
| P3-5 | Fixed: the text says 17 of the 30 series have distinct values (K2 = K3 throughout, and some cutoff settings coincide), checked against `table_output.txt`. |
| P3-6 | Fixed: the two unported checks of Example 3.7 are named by what they check (equal amplitudes and the reflection sign); the first wording named only one of them, which the final-head verification caught. |
| P3-7 | Not caused by this branch; the same five tests fail at the base 54222f1d. |
| P3-8 | Stated as a limit in the README. |
