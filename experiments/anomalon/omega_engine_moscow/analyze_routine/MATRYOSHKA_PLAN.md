# Matryoshka Distillation Plan v1.1 — `omega_engine_moscow` + Extra Live Roots

**AuthorityEffect:** None.  
**Primary index:** `experiments/anomalon/omega_engine_moscow/_omega_engine_files_sorted.tsv`  
**Optional `--extra-roots` (read in place, flagged `retirement_candidate_after_harvest`):** `anomalon/omega_engine`, `src/rust/omega_engine`, `.agents`  
**Runner:** `experiments/anomalon/omega_engine_moscow/analyze_routine/matryoshka_distill.py`

## Corrections Incorporated (`M-01`–`M-08`)

- **M-01 (Calibration separation):** Wave 0 scans only the `5` surviving original `omega_engine/moscow/*` docs; `002_first_consolidation.md` and `003_kwik_kwio_and_matryoshka_design.md` stay outside the extraction corpus and serve only for post-hoc calibration comparison.
- **M-02 (Immutable source custody):** `source_manifest.json` pins `git_head`, file `sha256`, and snapshots any dirty/untracked files under `runs/<id>/snapshots/`.
- **M-03 (Verification authority):** L2/L3 strip unbacked `VERIFIED` status tags whenever `evidence` is empty; only `RECOVERED` / `CORROBORATED` / `FORMALIZED` / `CONTESTED` / `SUPERSEDED` / `UNRESOLVED` may be assigned without scoped verification evidence.
- **M-04 (L4 descent):** L4 receives retrieved `L0_SOURCE_EXCERPTS` plus `parent_ids` lineage from `L3`/`L2`/`L1` and targets minimum faithful description rather than inventing architecture.
- **M-05 (Accounting partition):** Every L2/L3 fold emits `distillation/fold_receipts.jsonl` tracking $X_i = K_i \dot\cup M_i \dot\cup C_i \dot\cup E_i$ (`retained_K`, `merged_M`, `contested_C`, `excluded_E`, `unaccounted_ids`).
- **M-06 (Source lineage):** Preserves `origin_root` and `ancestry` alongside `duplicate_sha256` entries in `exclusions.json`.
- **M-07 (Four recovery modalities):** Classifies every source & record as `design`, `implementation`, `test`, or `receipt`, forbidding conflation across modalities.
- **M-08 (Dynamic cross-family enforcement):** Rejects same-family `(L2, L3)` pairs even when `--l2-model` or `--l3-model` overrides defaults.

## Unified Record Store & Deterministic Projections

```text
distillation/
├── records.jsonl              # Canonical L3-audited atomic records
├── fold_receipts.jsonl        # Layer-by-layer K/M/C/E accounting receipts
├── source_manifest.json       # Git HEAD + SHA-256 + modality + lineage
├── exclusions.json            # Recoverable deduplication & slop exclusions
├── core_invariants.json       # L4 recovered spine + mechanisms
├── definitions.json           # Projection of records.jsonl (primitive/definition/law/invariant)
├── operations.json            # Projection of records.jsonl (operation/fence/design_decision)
├── dependencies.json          # Projection of records.jsonl (assumptions/dependencies)
├── obstructions.json          # Projection of records.jsonl (obstruction)
├── negative_controls.json     # Projection of records.jsonl (negative_control)
├── contradictions.json        # Contested claims + cross-structure contradictions
├── unresolved_decisions.json  # Open questions + open decisions
└── CORE_INVARIANTS.md         # Human-readable narrative projection
```

## Wave 0 Ablation Controls (`--stop-after {l0,l1,l2,l3,l4}`)

- **Config A (`--stop-after l0`):** Deterministic SHA-256 deduplication & manifest only
- **Config B (`--stop-after l1`):** L0 + L1 atomic extraction
- **Config C (`--stop-after l2`):** L0 + L1 + L2 consolidation
- **Config D (`--stop-after l3`):** L0 + L1 + L2 + L3 cross-family audit with L0 descent
- **Config E (`--stop-after l4`, default):** Complete Matryoshka + `wave0_calibration.md`
