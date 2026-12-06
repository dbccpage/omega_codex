# Omega Codex Cosmos Atlas — Post-Review Steady-State Cutover Runbook

**AuthorityEffect:** None.
**Status:** Chunk 6 Planning Runbook (baseline legacy tree remains 100% preserved until explicit human cutover approval).
**Baseline Revision:** `origin/main` at `10f3346a48` (`2,537` legacy files; `419` caller census rows).

---

## 1. Purpose & Safety Fence

No legacy file under `atlas/papers/000_genesis/` and no external caller outside `atlas/papers/000_genesis/` is modified or deleted in Chunks 0–6. This runbook records the exact ordered checklist to execute **only after** human review and merge of stacked PRs for Chunks 2–6 and explicit authorization for legacy retirement.

---

## 2. Ordered Cutover Checklist

1. **Merge Prerequisites:** Confirm Chunks 2–6 (`genesis-cosmos-atlas-chunk-2` through `genesis-cosmos-atlas-chunk-6`) are merged onto `origin/main`, and verify the pre-cutover tree with:
   - `py -3.12 -B atlas/papers/000_genesis/code/verify_lean4_atlas.py --also-v435`
   - `py -3.12 -B atlas/papers/000_genesis/code/verify_atlas_bindings.py`
   - `py -3.12 -B atlas/papers/000_genesis/code/verify_chunk0_custody.py --check-callers`
2. **Retarget Editable Active Callers (`354` rows in [caller_impact_audit.tsv](caller_impact_audit.tsv)):**
   - Process the `354` `editable_active` paths across the `28` documented repository areas in [caller_impact_audit.md](caller_impact_audit.md), beginning with the high-priority Rust, Python, Lean, and tooling callers.
   - Replace references to retiring legacy subpaths (`000_u0_eschaton/`, `001_pregenesis_mssn/`, `002_sn_mssn/`, `003_u1_genesis/`, `004_genesis_ongoing/`, legacy `paper/`, legacy `README.md`) with canonical targets ([paper.md](../paper.md), [claim_ledger.md](../claim_ledger.md), `lean4/GenesisAtlas/Ch01..Ch08`, `code/controls/`, `code/tests/`, `docs/`).
   - Where legacy paths intentionally remain inside historical session notes or experiment logs, leave read-only archives untouched and update only live tooling/DAG/paper pointers.
3. **Preserve Non-Editable & Out-of-Scope Fences:**
   - **Never modify** the `34` `frozen_or_hash_locked` paths recorded in [caller_impact_audit.tsv](caller_impact_audit.tsv).
   - **Never modify** the `2` `excluded_education_9_out_of_scope` files (`education/9_omega_engine_documentation/`) per original scope rules.
   - Keep `25` internal non-deleted or superseded references inside `atlas/papers/000_genesis/` reconciled against the new root before legacy removal.
   - Regenerate any `4` `generated_inventory_or_manifest` files only via their owning generators after cutover.
4. **Authorized Legacy Subtree Retirement (`2,537` rows in [provenance_crosswalk.tsv](provenance_crosswalk.tsv)):**
   - Remove only paths marked for retirement in [provenance_crosswalk.tsv](provenance_crosswalk.tsv) after all `editable_active` external callers are verified clean.
   - Promote steady-state `README.md` at `atlas/papers/000_genesis/README.md` indexing [paper.md](../paper.md), [claim_ledger.md](../claim_ledger.md), [change_log.md](../change_log.md), `lean4/`, `code/`, and `docs/`.
5. **Post-Cutover Verification Gates:**
   - `py -3.12 -B atlas/papers/000_genesis/code/verify_lean4_atlas.py --also-v435`
   - `py -3.12 -B atlas/papers/000_genesis/code/verify_atlas_bindings.py`
   - `py -3.12 -B -m unittest discover -s atlas/papers/000_genesis/code/tests -p "test_chunk*.py" -v` and `test_atlas_bindings.py`
   - Repository-wide link check and Rust/Python/CI gates owning the updated external callers.

---

## 3. Known Legacy-Tree Defect Recorded for Cutover Cleanup

During Chunk 5 test discovery over legacy `atlas/papers/000_genesis/code/tests/test_witness_tower.py`, `test_seed_2312_coordinate_projections` failed with `FileNotFoundError` because `experiments/product_paper_ripper/mub6_classification/evidence/b2312/tree.json` is absent from `origin/main`. Cutover review should explicitly archive, retire, or re-scope legacy `code/tests/` tests (`test_axiom_reports.py`, `test_eschaton.py`, `test_release_retirement.py`, `test_witness_tower.py`) once the steady-state `code/` suite becomes sole active harness.

---

## 4. Claim Hygiene Summary

1. **What it supports:** A reproducible, ordered cutover sequence anchored to [caller_impact_audit.tsv](caller_impact_audit.tsv) (`419` classified paths, `354` `editable_active`, `34` `frozen_or_hash_locked`) and [provenance_crosswalk.tsv](provenance_crosswalk.tsv) (`2,537` baseline files), plus documented disposition of legacy `test_witness_tower.py`.
2. **What it does not support:** Executing caller edits, deleting baseline files, or mutating locked hashes without separate human approval.
3. **Narrowest defensible claim:** Cutover remains deferred and zero baseline/external files are altered during Chunks 0–6 while this runbook records exact preconditions for post-PR retirement.
4. **Next test needed:** Complete Chunk 6 verification (`verify_lean4_atlas.py --also-v435`, `verify_atlas_bindings.py`, `unittest`, and `verify_chunk0_custody.py --check-callers`) before tagging stacked PRs for human review.

