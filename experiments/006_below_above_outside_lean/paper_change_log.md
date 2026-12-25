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
  11. [lean4/OperationalAndRound003.lean](lean4/OperationalAndRound003.lean) (59 lines)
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

