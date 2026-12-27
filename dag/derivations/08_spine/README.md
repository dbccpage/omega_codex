# Stage 08 · Codex Spine, Unpointed Orbit & Hypothesis H Campaign

- **Folder Path**: `dag/derivations/08_spine/`
- **Place in the Derivation**: Rung 1–10 (Central Codex Spine reading sequence, Unpointed unnamed structure registration, Stages 1–10 spine rungs, and Hypothesis H review)
- **Canonical Reading Entry**: [`dag/derivations/08_spine/codex_spine.md`](codex_spine.md)
- **Primary DAG Claims**: 179 (`DERIVED`: 131, `OWED`: 48)
- **Total Referencing DAG Claims**: 225

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_12101_floor_dependency_ledger.md` in `08_spine` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`.
- **Concrete Example in This Folder**: `der_12101_floor_dependency_ledger.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `222` tracked files in `dag/derivations/08_spine/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 70 |
| `receipt` | 106 |
| `review` | 4 |
| `source_material` | 42 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 204 |
| `historical_intake` | 18 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 158 |
| `DERIVED_CONDITIONALLY` | 13 |
| `OWED` | 1 |
| `SUPPORT_ARTIFACT` | 50 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **179** DAG claims (`DERIVED`: 131, `OWED`: 48; status breakdown: `DERIVED_CONDITIONALLY`: 8, `DISCHARGED_PROOF_OBLIGATION`: 43, `LEAN4_AND_RUST_VERIFIED`: 54, `LEAN4_VERIFIED`: 67, `LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS`: 2, `OPEN_PROOF_OBLIGATION`: 2, `PRICED_PROOF_OBLIGATION`: 2, `SUPPLIED_HOST_TERMS`: 1) and is referenced by **225** total DAG claims.

To keep this folder overview fast to scan while providing the complete five-question canonical derivation record (statement and `holds_on` terms, typed input edges, constructive argument or discharging result, Lean/Rust verification and receipts, and conditional/open/discharged scope) for every claim, see the companion ledger [`CLAIM_LEDGER.md`](claim_ledger.md).
