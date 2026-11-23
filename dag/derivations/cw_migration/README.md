# Cognitive Warfare & Relational Reasoning Migration (`DER-10500`..`DER-10606`)

- **Folder Path**: `dag/derivations/cw_migration/`
- **Place in the Derivation**: Rung 8–9 (Milestones M1–M35: capability adequacy, perception divergence, deficiency L_p, cochain boundary, guarded query, and RSI no-go)
- **Canonical Reading Entry**: [`dag/derivations/cw_migration/PROGRESS.md`](PROGRESS.md)
- **Primary DAG Claims**: 144 (`DERIVED`: 108, `OWED`: 36)
- **Total Referencing DAG Claims**: 145

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_10500_paper000_relational.md` in `cw_migration` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`.
- **Concrete Example in This Folder**: `der_10500_paper000_relational.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `717` tracked files in `dag/derivations/cw_migration/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 144 |
| `receipt` | 94 |
| `source_material` | 479 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 103 |
| `recovered_source` | 614 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 214 |
| `OWED` | 2 |
| `SUPPORT_ARTIFACT` | 501 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **144** DAG claims (`DERIVED`: 108, `OWED`: 36; status breakdown: `DISCHARGED_PROOF_OBLIGATION`: 1, `LEAN4_AND_RUST_VERIFIED`: 102, `LEAN4_VERIFIED`: 5, `OPEN_PROOF_OBLIGATION`: 34, `RUST_VERIFIED`: 1, `SUPPLIED_HOST_TERMS`: 1) and is referenced by **145** total DAG claims.

To keep this folder overview fast to scan while providing the complete five-question canonical derivation record (statement and `holds_on` terms, typed input edges, constructive argument or discharging result, Lean/Rust verification and receipts, and conditional/open/discharged scope) for every claim, see the companion ledger [`CLAIM_LEDGER.md`](CLAIM_LEDGER.md).
