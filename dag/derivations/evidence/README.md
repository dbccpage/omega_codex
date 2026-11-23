# Shared Source-Layout Successor Lean Receipts

- **Folder Path**: `dag/derivations/evidence/`
- **Place in the Derivation**: Cross-stage verification evidence (`dag/derivations/evidence/source_layout/*.json`)
- **Canonical Reading Entry**: [`dag/evidence_relocation.md`](../../evidence_relocation.md)
- **Primary DAG Claims**: 0 (none (stage record / shared evidence folder))
- **Total Referencing DAG Claims**: 0

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Descriptive snake_case dossier or register filename (for example, `mutation_receipt.json` in `evidence`), with node-specific files following `der_<id>_<subject_slug>.md` and verification artifacts stored under `evidence/` or `receipts/`.
- **Concrete Example in This Folder**: `mutation_receipt.json`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `120` tracked files in `dag/derivations/evidence/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `receipt` | 113 |
| `source_material` | 7 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 119 |
| `tfqm_pinned` | 1 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 1 |
| `SUPPORT_ARTIFACT` | 118 |
| `TFQM_STAGE_RECORD` | 1 |

## 3. Canonical Claim Records (Five Questions)

This folder holds pinned stage records, historical comparison dossiers, or shared relocated verification artifacts (`120` tracked files). No live DAG node uses this folder as its sole primary derivation home; total referencing DAG claims: **0**.
