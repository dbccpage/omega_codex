# Stage 09 · Information, Fisher Geometry, LGGR Volume I & F2 Calculus

- **Folder Path**: `dag/derivations/09_information/`
- **Place in the Derivation**: Rung 5–7 (Cross-incidence identity, discrete Fisher information, LGGR Volume I E1–E18/F2–F5 derivations, and decoder minimax)
- **Canonical Reading Entry**: [`dag/derivations/09_information/incidence_identity.md`](incidence_identity.md)
- **Primary DAG Claims**: 181 (`DERIVED`: 57, `OWED`: 124)
- **Total Referencing DAG Claims**: 223

[OWE-3568 on target-relative compression](owe_3568_relative_compression.md) is an open information-theory obligation. The DAG links it to [DER-109 on observer redundancy](der_109_seat_redundancy_robustness_threshold.md).

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_100_coloured_window_capacity_local_strategy_class.md` in `09_information` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`.
- **Concrete Example in This Folder**: `der_100_coloured_window_capacity_local_strategy_class.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `1024` tracked files in `dag/derivations/09_information/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 103 |
| `executable_check` | 6 |
| `fixture` | 33 |
| `receipt` | 729 |
| `review` | 31 |
| `source_material` | 122 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 998 |
| `historical_intake` | 16 |
| `recovered_source` | 10 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 236 |
| `DERIVED_CONDITIONALLY` | 15 |
| `DISCHARGED_PROOF_OBLIGATION` | 4 |
| `OWED` | 4 |
| `SUPPORT_ARTIFACT` | 765 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **181** DAG claims (`DERIVED`: 57, `OWED`: 124; status breakdown: `DERIVED_CONDITIONALLY`: 5, `DISCHARGED_PROOF_OBLIGATION`: 112, `LEAN4_AND_RUST_VERIFIED`: 48, `LEAN4_VERIFIED`: 2, `OPEN_PROOF_OBLIGATION`: 12, `RUST_VERIFIED`: 2) and is referenced by **223** total DAG claims.

To keep this folder overview fast to scan while providing the complete five-question canonical derivation record (statement and `holds_on` terms, typed input edges, constructive argument or discharging result, Lean/Rust verification and receipts, and conditional/open/discharged scope) for every claim, see the companion ledger [`CLAIM_LEDGER.md`](CLAIM_LEDGER.md).
