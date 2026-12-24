---
id: "DER-16001"
code: "LGGR-ATLAS-INTEGRATION-AND-REORGANIZATION"
title: "LGGR Atlas Integration, Archive Consolidation, and Sub-DAG Registration"
stage: "09_information"
status: "DERIVED"
uuid: "b2184560-639a-412e-9dcb-cf01bb264101"
parents:
  - "OWE-01"
children:
  - "DER-16002"
  - "DER-16038"
ledger_rows:
  - "LGGR-C01"
rust_oracle: "code/rust/lggr/repo.rs"
rust_checks:
  - "code/rust/tests/lggr/archive_review.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-16001 · LGGR Atlas Integration, Archive Consolidation, and Sub-DAG Registration

## Summary

This node records the comprehensive integration and consolidation of the Local Green, Global Red (LGGR) sub-DAG, archive trees, and governance documentation into the canonical Omega Codex Atlas and derivation graph.

## Structural Reorganization and Custody

1. **Archive Consolidation**:
   - The duplicate monograph and paper materials in `atlas/archive/050_lggr_local_green_global_red/` were unified into `atlas/archive/040_lggr/`, and the duplicate directory was deleted.
   - The intermediate `papers/` directory wrapper was eliminated; all 19 published research packages (`010_lggr_i_evaluated_path_kernels` through `190_authority_firewall_and_verification_limits`) are placed directly under `atlas/archive/040_lggr/`.
   - Preserved monograph variants that differed from Volume V were placed under `atlas/archive/040_lggr/_support/monograph_2026_10_15/`.
   - The 3 standalone chord-square notes (`editable_chord_square.md`, `hidden_chord_square.md`, `priced_hidden_chord_square.md`) and monograph index were placed directly at `atlas/archive/040_lggr/`.
   - The unverified response text (`atlas/archive/040_lggr/source/research_response.txt`) was deleted, and the empty `source/` folder was removed.

2. **Atlas Consolidation**:
   - The separate sub-folder `dag/derivations/lggr/` was decommissioned and removed.
   - Core repository custody documents (`MANIFEST.sha256`, `provenance.json`, `LGGR_README.md`, `LICENSE`, `README.md`) were relocated to `dag/derivations/lggr/`.
   - All 662 claim rows from `atlas/lggr/atlas_claim_ledger.md` were unified into `atlas/documentation/claims_and_dag/atlas_claim_ledger.md` alongside individual node entries.
   - Narrative synthesis and layout entries were merged into `atlas/documentation/claims_and_dag/atlas.md`, and dated records were merged into `atlas/documentation/claims_and_dag/atlas_change_log.md`.

3. **Sub-DAG Node Allocations**:
   - `DER-16001` .. `DER-16037`: Core LGGR mathematical claims (`LGGR-C01` through `LGGR-C37`), backed by constructive Lean theorems in `lean4/LGGR/` and exact finite tests in `code/rust/lggr/`.
   - `DER-16038`: Constructive Lean inventory and retained kernel evaluations (`10_lean_inventory`).
   - `OWE-8101` .. `OWE-8107`: Empirical workflow observations (`LGGR-E01` through `LGGR-E07`).
   - `OWE-8108` .. `OWE-8112`: Open theoretical obligations (`LGGR-O01` through `LGGR-O05`).
   - `OWE-8113`: Classical and non-constructive Lean declarations in `lean4/LGGR/` retained as host admissions.
   - `OWE-8114` .. `OWE-8132`: Archived paper package obligations for the 19 research packages (`LGGR-P01` through `LGGR-P19`).

## Verification

- `code/rust/lggr`: Passes all 94 offline tests (`cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p lggr_derivations`), including exact path mapping round-trips (`test_path_mapping_round_trips`) and complete byte-preservation checks over all 941 published archive files (`every_archived_file_retains_its_bytes_and_path`).
- `lean4/LGGR`: Compiles cleanly under Lean 4.33.0 (`lake -d lean4/LGGR build`) with zero `sorry`.
