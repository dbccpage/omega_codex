# Stage 10 · Normal Forms (1NF–6NF/BCNF/DKNF/BQNF) Rust Port & Retirement

- **Folder Path**: `dag/derivations/10_snf_retirement/`
- **Place in the Derivation**: Rung 4–5 (Relational & quantum normal forms, BQNF slice exactness, and Python-to-Rust retirement receipts)
- **Canonical Reading Entry**: [`dag/derivations/10_snf_retirement/source_file_receipts.md`](source_file_receipts.md)
- **Primary DAG Claims**: 89 (`DERIVED`: 19, `OWED`: 70)
- **Total Referencing DAG Claims**: 91

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Descriptive snake_case dossier or register filename (for example, `PLAN.md` in `10_snf_retirement`), with node-specific files following `der_<id>_<subject_slug>.md` and verification artifacts stored under `evidence/` or `receipts/`.
- **Concrete Example in This Folder**: `PLAN.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `154` tracked files in `dag/derivations/10_snf_retirement/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 20 |
| `fixture` | 8 |
| `receipt` | 4 |
| `source_material` | 122 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 154 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 6 |
| `DISCHARGED_PROOF_OBLIGATION` | 1 |
| `OWED` | 6 |
| `SUPPORT_ARTIFACT` | 141 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **89** DAG claims (`DERIVED`: 19, `OWED`: 70; status breakdown: `DISCHARGED_PROOF_OBLIGATION`: 11, `LEAN4_AND_RUST_VERIFIED`: 13, `OPEN_PROOF_OBLIGATION`: 59, `RUST_VERIFIED`: 6) and is referenced by **91** total DAG claims.

To keep this folder overview fast to scan while providing the complete five-question canonical derivation record (statement and `holds_on` terms, typed input edges, constructive argument or discharging result, Lean/Rust verification and receipts, and conditional/open/discharged scope) for every claim, see the companion ledger [`CLAIM_LEDGER.md`](claim_ledger.md).
