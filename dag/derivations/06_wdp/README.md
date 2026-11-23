# Stage 06 · Witnessed Difference Programme (WDP) Core

- **Folder Path**: `dag/derivations/06_wdp/`
- **Place in the Derivation**: Rung 2–5 (Finite Distinction, Relational Retention, Behavioral Quotient, Observer Descent, Guarded History Coherence, and Cochain Transport)
- **Canonical Reading Entry**: [`dag/derivations/06_wdp/route/README.md`](route/README.md)
- **Primary DAG Claims**: 151 (`DERIVED`: 63, `OWED`: 88)
- **Total Referencing DAG Claims**: 370

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_163_wdp_completion_relative_2adic_obstruction_moving_witness.md` in `06_wdp` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`.
- **Concrete Example in This Folder**: `der_163_wdp_completion_relative_2adic_obstruction_moving_witness.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `632` tracked files in `dag/derivations/06_wdp/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 165 |
| `executable_check` | 3 |
| `fixture` | 1 |
| `historical_archive` | 142 |
| `receipt` | 278 |
| `source_material` | 43 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 446 |
| `historical_intake` | 36 |
| `recovered_source` | 8 |
| `tfqm_pinned` | 142 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 474 |
| `DERIVED_CONDITIONALLY` | 3 |
| `DISCHARGED_PROOF_OBLIGATION` | 5 |
| `OWED` | 6 |
| `SUPPORT_ARTIFACT` | 144 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **151** DAG claims (`DERIVED`: 63, `OWED`: 88; status breakdown: `DERIVED_CONDITIONALLY`: 1, `DISCHARGED_PROOF_OBLIGATION`: 46, `LEAN4_AND_RUST_VERIFIED`: 59, `LEAN4_VERIFIED`: 3, `OPEN_PROOF_OBLIGATION`: 40, `PRICED_PROOF_OBLIGATION`: 1, `SUPPLIED_HOST_TERMS`: 1) and is referenced by **370** total DAG claims.

To keep this folder overview fast to scan while providing the complete five-question canonical derivation record (statement and `holds_on` terms, typed input edges, constructive argument or discharging result, Lean/Rust verification and receipts, and conditional/open/discharged scope) for every claim, see the companion ledger [`CLAIM_LEDGER.md`](CLAIM_LEDGER.md).
