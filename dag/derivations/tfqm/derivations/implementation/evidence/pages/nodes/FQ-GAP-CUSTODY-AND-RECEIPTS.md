# FQ-GAP-CUSTODY-AND-RECEIPTS

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Receipt and custody items: 48 (ledger) vs 24 (GAP-FQM-002 text) untyped claim rows; GAP-FQM-017 QM_208-211 claim maps point at nonexistent *_lib libraries (tautology tests); GAP-FQM-019 eight claims need a Mathlib build to promote; GAP-FQM-020 QM_122 axiom report covers 22 of 53 files and hides a Classical.choice dependency (H019.basisGen8_eval_pos); GAP-FQM-022 QM_122 provenance cites nonexistent sources; QM_020 and QM_080 are published (Zenodo) and not free to rewrite; README states the code-companion --check fails on the current tree.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 8
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Not run here: a recount of the ledger rows behind the numeral 48, a check that the GAP-FQM-002 text says 24, a search for the QM_208-211 libraries, the eight Mathlib claims of GAP-FQM-019, the Classical.choice dependency named H019.basisGen8_eval_pos, the GAP-FQM-022 provenance pointers, the Zenodo status of QM_020 and QM_080, and the README code-companion check. A stale receipt over H000..H018 coexists with Lean headers that say Candidate only. The three Nat identities do not discharge that inventory.

## Source status

gap_register GAP-FQM-002/003/004/006..010/012/014/017/019/020/022 (statuses absent or stale in several)

## Review

- PFP review: [dag/derivations/evidence/results/FQ-GAP-CUSTODY-AND-RECEIPTS/reviews/20261019_scope_audit/review_result.json](../../../../../../dag/derivations/evidence/results/FQ-GAP-CUSTODY-AND-RECEIPTS/reviews/20261019_scope_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_numeral_slice_reviewed`; scope effect `caveat_added`; prior status `OPEN`; qualifies for E4: yes.
  - narrowest claim: The named untyped-row numerals satisfy 48 - 24 = 24. The named coverage numerals satisfy 53 - 22 = 31 and 22 \< 53.
  - does not support: A recount of ledger rows, missing libraries, Mathlib promotion, the named Classical.choice dependency, provenance pointers, Zenodo publication status, or the README code-companion check.
  - next test: Recount the ledger rows, the named libraries, the Mathlib claims, the Classical.choice dependency, the provenance pointers, the Zenodo records, and the README check on a clean tree.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/CustodyReceiptNumerals.lean`

- file: [lean4/CustodyReceiptNumerals.lean](../../../../../../lean4/CustodyReceiptNumerals.lean)
- sha256 (`bytes`): `c339d7f806140b1b2e9a957e4b7b03067ce6371df0bb9a34603bb5df43562502`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fq-gap-custody-and-receipts_lean_replay.json (CustodyReceiptNumerals), record TFQ-1023
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gap-custody-and-receipts_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gap-custody-and-receipts_lean_replay.json) (module `CustodyReceiptNumerals`): recorded sha256 `c339d7f806140b1b2e9a957e4b7b03067ce6371df0bb9a34603bb5df43562502` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build CustodyReceiptNumerals`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `CustodyReceiptNumerals.coverageIsProper` | yes | yes | yes | none | `#print axioms CustodyReceiptNumerals.coverageIsProper` |
| `CustodyReceiptNumerals.coverageNumeralRemainder` | yes | yes | yes | none | `#print axioms CustodyReceiptNumerals.coverageNumeralRemainder` |
| `CustodyReceiptNumerals.untypedRowNumeralGap` | yes | yes | yes | none | `#print axioms CustodyReceiptNumerals.untypedRowNumeralGap` |
| `coverageIsProper` | yes | yes | yes | none | `#print axioms coverageIsProper` |
| `coverageNumeralRemainder` | yes | yes | yes | none | `#print axioms coverageNumeralRemainder` |
| `untypedRowNumeralGap` | yes | yes | yes | none | `#print axioms untypedRowNumeralGap` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-1023

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche5_full_dag_177_node_coverage_witness` (rust_symbol) | yes | yes | yes | - | - |
| `verify_tranche6_conditional_and_open_boundary_certificates_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml`

- file: [atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml](../../../../../../atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml)
- sha256 (`lf-normalised`): `722a38e963f9ae31ac005968a71e39dff5964e452f5aca1e5cb4506dc0ece190`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_1023_fq_gap_custody_and_receipts.md`

- file: [dag/derivations/10_finite_qm_core/tfq_1023_fq_gap_custody_and_receipts.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_1023_fq_gap_custody_and_receipts.md)
- sha256 (`lf-normalised`): `23c5a5868332f68fa83aed0e95858102cb9894dcf75b18423061f3b752e108a6`
- generated view: listed, not counted
- cited in: record TFQ-1023
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche6_conditional_and_open_boundary_certificates_witness`

## Routes

Incoming (0):


Outgoing (0):


No incoming route.
