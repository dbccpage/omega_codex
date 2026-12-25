# Below, Above, and Outside Lean — Change Log

`AuthorityEffect: None.`
**Companion Manuscript:** [paper.md](paper.md) · **Claim Ledger:** [paper_claim_ledger.md](paper_claim_ledger.md)

## Entry 001 — 2026-12-24

- **Scope:** Initial source-bound entry authored strictly from the 11 user-specified files under `experiments/006_below_above_outside_lean/`.
- **Registered Claim IDs:** `BAOL-01` through `BAOL-15` (15 claims, 1-to-1 between [paper.md](paper.md) and [paper_claim_ledger.md](paper_claim_ledger.md)).
- **Decisions Recorded:**
  - Claim-ID prefix `BAOL-*` with 15 claims approved.
  - Both `BAOL-13` (`SPK-001-UAWD` vs `SPK-001-D1` policy mismatch) and `BAOL-14` (proposal-only `SPK-001-UAWD` content marked `MODEL_PROPOSAL` / `UNCOMPILED`) retained.
- **Exact 11-File Input Manifest:**
  1. [000_deepseek_full_review.md](000_deepseek_full_review.md) (361 lines)
  2. [001_gamma38_residual_wire_v001.md](001_gamma38_residual_wire_v001.md) (1415 lines)
  3. [002_gamma38_review_of_v001.md](002_gamma38_review_of_v001.md) (356 lines)
  4. [003_gamma38_residual_wire_v002.md](003_gamma38_residual_wire_v002.md) (236 lines)
  5. [004_gamma38_residual_wire_v003.md](004_gamma38_residual_wire_v003.md) (576 lines)
  6. [005_gamma38_review_of_v001-v003.md](005_gamma38_review_of_v001-v003.md) (116 lines)
  7. [006_gamma38_operad_review.md](006_gamma38_operad_review.md) (52 lines)
  8. [007_gamma38_residual_wire_v004.md](007_gamma38_residual_wire_v004.md) (288 lines)
  9. [delusional_idea/001_delusion_idea_prompt_v001.md](delusional_idea/001_delusion_idea_prompt_v001.md) (472 lines)
  10. [delusional_idea/002_delusion_response_v001.md](delusional_idea/002_delusion_response_v001.md) (162 lines)
  11. `lean4/OperationalAndRound003.lean` (59 lines; pre-split path, split in Entry 002 into [lean4/ReportDecoderFiberLaw.lean](lean4/ReportDecoderFiberLaw.lean) and [lean4/DeterministicLocalPRBox.lean](lean4/DeterministicLocalPRBox.lean))
- **Live Lean 4 Receipt Captured for Entry 001:**
  - Command: `lean --version; lean -DwarningAsError=true experiments/006_below_above_outside_lean/lean4/OperationalAndRound003.lean`
  - Toolchain: `Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`
  - Exit status: `0` (zero warnings)
  - `#print axioms`:
    - `'Operational.decoder_preserves_fibers' does not depend on any axioms`
    - `'Operational.finite_no_decoder' does not depend on any axioms`
    - `'Round003.no_local_pr_box' depends on axioms: [propext]`
- **Provenance Anomalies Recorded:**
  - `delusional_idea/002_delusion_response_v001.md` contains two JSON responses carrying `derived_under_policy: SPK-001-UAWD` rather than `SPK-001-D1`, leaving `SPK-001-D1` Round 1 without a matching response (`BAOL-13`).
  - `006_gamma38_operad_review.md` summarizes Rust crates not present in the 11-file set and is quarantined as `UNSEEN_REPORT / OPEN` (`BAOL-09`).
- **Explicit Exclusions:** No content was imported from `delusional_idea/archive/`, sibling experiment directories, or external repository files.


## Entry 002 — 2026-12-24 (BAOL-15 execution)

- **Scope:** Execute the five `BAOL-15` obligations as far as evidence
  allows; full ledger and receipts in
  [baol15_execution/BAOL15_EXECUTION.md](baol15_execution/BAOL15_EXECUTION.md).
  Claim IDs unchanged (`BAOL-01`–`BAOL-15`, 1-to-1 parity preserved).
- **Dispositions:** #1 host replay runner executed
  ([baol15_execution/host_replay_v4.py](baol15_execution/host_replay_v4.py),
  exit `0`); #2 SPK-001-D1 dispatch packet prepared + validator executed,
  live dispatch fenced (no model call made; model/budget/seed Jeremy's);
  #3 UAWD 6-theorem snippet extracted and compiled (both Lean lanes);
  #4 Glue recast as replayable local checks, equivalence open; #5 Rust
  crates located in estate (`code/rust/protocol/operad_canon`,
  `code/rust/protocol/operads`, `code/rust/protocol/pfp_operads`),
  admitted by inspection, claims unpromoted, no cargo test run.
- **Rename mapping:** `lean4/OperationalAndRound003.lean` split into
  [lean4/ReportDecoderFiberLaw.lean](lean4/ReportDecoderFiberLaw.lean)
  (namespace `Operational` → `ReportDecoder`) and
  [lean4/DeterministicLocalPRBox.lean](lean4/DeterministicLocalPRBox.lean)
  (namespace `Round003` → `DeterministicLocalPRBox`); theorem names
  unchanged, old file deleted, no shim. Live references rewired in
  `paper.md`, `paper_claim_ledger.md`, and the 007 v4 calibration lines.
  Historical records (`delusional_idea/001`, `delusional_idea/archive/**`,
  Entry 001 manifest above) keep their original text.
- **UAWD003 receipt:** extracted byte-exactly from `003_univ_alg_wit_diff_response.md`
  (renamed from `003_univ_alg_wit_diff_response_v003.md` in PR #1618; blob `e640454b883f551527be61f2f63a6c3b879cb598`)
  §1.7, compiled warning-clean under Lean 4.33.0 and 4.35.0
  (13/19 zero-axiom, 6/19 `[propext]`), confirming the README/paper
  `CHECKED` claim (and the identical supplied receipt in PR #1618's
  appended DeepSeek response). PR #1618 already merged (`82b3e4f1`) and
  resolved the stale `_v003` references; nothing inside
  `the_universal_algebra_of_witnessed_distinction/` is edited here, and
  only the §1.7 `UNCOMPILED` status line in the renamed 003 response
  remains superseded by the `UAWD003.lean` receipt.
- **PR #1619 review repairs (2026-12-24):** aligned `host_replay_v4.py`
  to `007`'s wrapped-head wire syntax (`<<o><<p>...>...>` and `p`-root
  refusal in `n`), verified `007`'s own `user_prompt` and
  `canonical_refusal_wire` parse cleanly, fixed `--wire` CLI exit code
  to return nonzero on refusal, completed the 4-node DAG minifamily
  (distinct renamed `node_c`, guarded `O_forget`/`O_non_descent`,
  replayable 3-polygraph obstruction cell, exercised `rank_r`), made
  `substituted_check_refused` non-vacuous in `check_glue_recast`, added
  `AD06` file SHA-256 hashes and strict `process_integrity` checks plus
  UTF-8 I/O to `spk001d1_validate.py` (regenerated packet), rewired
  remaining `007` §2 calibration references and `UAWD003.lean` header
  filename, restored Lean `/--` doc comments, fixed this changelog's
  pre-split link, and synced `paper.md` / `paper_claim_ledger.md`.

## Entry 003 — 2026-12-25 (BAOL-15 obligation #5 Rust receipts)

- **Scope:** Execute sequential offline `cargo test` for the three Rust
  crates referenced in `006_gamma38_operad_review.md` (`BAOL-09`) and
  audit all 6 reported seams against on-disk source on `main`
  (`2e6832f0e4`). Full table in
  [baol15_execution/BAOL15_EXECUTION.md](baol15_execution/BAOL15_EXECUTION.md).
- **Receipts:** `omega_operad_canon` 12/12 passed (3.21s), `omega_operads`
  90/90 passed (14 binaries/doc-tests, 26.15s), `pfp_operads` 1,305/1,305
  passed (73 binaries/doc-tests, ~1m) — total **1,407 passed, 0 failed,
  0 ignored**, exit `0`.
- **Seam Audit:** 5 of 6 seams confirmed on disk (`BoundaryRecord` count
  updated from 8 to 9 files in `code/rust/protocol/operads/`); Seam 2
  (`immune_port.rs` `decide()`) is stale/fixed on `main` (`:393–395` now
  returns `TWO_SIGNAL_COLLAPSE` when `!matched`).
- **Remaining Open:** live `SPK-001-D1` dispatch (`BAOL-15` #2), formal
  `Glue` equivalence (`BAOL-03`), and canonical `operad_canon` copy
  decision (`code/rust/protocol/` vs `src/omega_engine/operad_canon/`).

## Entry 004 — 2026-12-25 (confirmed `006` Rust seam repairs)

- **Scope:** Branch `fix/006-rust-seams` repairing Seams 1, 3, 5a, 5b and
  adding Seam 6 goal-slicing in `omega_operads/compose.rs`, while keeping
  Seam 4's 4 `Status::Proposed` entries honestly `Proposed` pending
  cross-estate migrations. Details in
  [baol15_execution/BAOL15_EXECUTION.md](baol15_execution/BAOL15_EXECUTION.md).
- **Receipts (offline `cargo test`, sequential):** `omega_operad_canon`
  12/12 passed (15.62s), `omega_operads` 84/84 passed (14 binaries/doc-tests,
  16.78s), `pfp_operads` 1,306/1,306 passed (73 binaries/doc-tests, 44s) —
  total **1,402 passed, 0 failed, 0 ignored**, exit `0`.
