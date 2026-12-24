# Stage 03 · Finite Obstruction Calculus, Projections & Dual Witnesses

- **Folder Path**: `dag/derivations/03_finite_obstruction/`
- **Place in the Derivation**: Rung 3 (Finite Obstruction Calculus, L1 projection factors, curved derivations, dual witness certificates, and sheaf contextuality)
- **Canonical Reading Entry**: [`dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md`](der_338_hidden_chord_square.md)
- **Primary DAG Claims**: 91 (`DERIVED`: 21, `OWED`: 70)
- **Total Referencing DAG Claims**: 123

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_338_hidden_chord_square.md` in `03_finite_obstruction` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`.
- **Concrete Example in This Folder**: `der_338_hidden_chord_square.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `258` tracked files in `dag/derivations/03_finite_obstruction/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 60 |
| `fixture` | 1 |
| `historical_archive` | 31 |
| `receipt` | 131 |
| `review` | 5 |
| `source_material` | 30 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 217 |
| `historical_intake` | 7 |
| `tfqm_pinned` | 34 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 91 |
| `DERIVED_CONDITIONALLY` | 12 |
| `OWED` | 8 |
| `SUPPORT_ARTIFACT` | 146 |
| `TFQM_STAGE_RECORD` | 1 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **91** DAG claims (`DERIVED`: 21, `OWED`: 70; status breakdown: `DERIVED_CONDITIONALLY`: 5, `DISCHARGED_PROOF_OBLIGATION`: 27, `LEAN4_AND_RUST_VERIFIED`: 14, `LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS`: 1, `OPEN_PROOF_OBLIGATION`: 43, `RUST_VERIFIED`: 1) and is referenced by **123** total DAG claims.

To keep this folder overview fast to scan while providing the complete five-question canonical derivation record (statement and `holds_on` terms, typed input edges, constructive argument or discharging result, Lean/Rust verification and receipts, and conditional/open/discharged scope) for every claim, see the companion ledger [`CLAIM_LEDGER.md`](claim_ledger.md).
