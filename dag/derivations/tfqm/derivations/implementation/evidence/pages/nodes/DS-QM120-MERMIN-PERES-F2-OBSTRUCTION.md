# DS-QM120-MERMIN-PERES-F2-OBSTRUCTION

Stage: [FINITE_QM_STRUCTURE](../stages/FINITE_QM_STRUCTURE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The six signed parity contexts of the Mermin-Peres square have no global assignment: for every assignment of the nine entries in F2, the row parities and column parities cannot equal the declared values 0, 0, 0, 0, 0, 1, because the sum of the row parities equals the sum of the column parities.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

- `receipt_not_current`: fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.

## Imported structure

None recorded.

## Bottleneck

In Lean: no assignment in F2 satisfies the six parity constraints (ds_qm120_mermin_peres_f2_no_global_section, mermin_peres_parity_obstruction). Satisfiability of each single context and each five-context subset is a native check and is not part of this statement. It derives neither QM nor Hilbert space.

## Source status

MECHANIZED / PYTHON-EXACT (QM-120-C5, C7, C11)

## Review

- PFP review: [dag/derivations/evidence/results/DS-QM120-MERMIN-PERES-F2-OBSTRUCTION/reviews/20261019_boundaries_audit/review_result.json](../../../../../../dag/derivations/evidence/results/DS-QM120-MERMIN-PERES-F2-OBSTRUCTION/reviews/20261019_boundaries_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `statement_narrowed`; prior status `PROVED_LEAN`; qualifies for E4: yes.
  - narrowest claim: Actual subset solution counts and five-context witnesses are exact; global signed-parity obstruction and each explicit dropped-context witness are kernel checked.
  - does not support: Transport the enumeration to a fully formal incidence/cochain object and any physical observable realization. This finite parity packet does not derive Hilbert space or quantum mechanics.
  - next test: Transport the enumeration to a fully formal incidence/cochain object and any physical observable realization. This finite parity packet does not derive Hilbert space or quantum mechanics.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Algebra/ContextualityObstruction.lean`

- file: [fm/lean/Math/Algebra/ContextualityObstruction.lean](../../../../../../../../fm/lean/Math/Algebra/ContextualityObstruction.lean)
- sha256 (`bytes`): `712a6a817e5b6991910e8e6ed1a394997262e62b71fc89908426866e60773627`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `ContextualityObstruction`): recorded sha256 `712a6a817e5b6991910e8e6ed1a394997262e62b71fc89908426866e60773627` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ContextualityObstruction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `d0_of_global_section` | yes | yes | yes | propext | `#print axioms d0_of_global_section` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-0250 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.ds_qm120_mermin_peres_f2_no_global_section` | yes | yes | yes | none | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_qm120_mermin_peres_f2_no_global_section` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/QuantumInfo/DualWitness.lean`

- file: [fm/lean/Math/QuantumInfo/DualWitness.lean](../../../../../../../../fm/lean/Math/QuantumInfo/DualWitness.lean)
- sha256 (`bytes`): `a2ae9441b216285da098b6f68407b5d3aaf3373a97d99e130fce8703fb720688`
- cited in: node.lean
- replay: `failed`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DualWitness`): recorded sha256 `a2ae9441b216285da098b6f68407b5d3aaf3373a97d99e130fce8703fb720688` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: no; axioms recorded: propext; only standard axioms: yes
- check: `cd lean4 && lake build DualWitness`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `mermin_peres_parity_obstruction` | yes | yes | yes | - | `#print axioms mermin_peres_parity_obstruction` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/12_finite_qm_structure/tfq_0250_mermin_peres_contextuality_on_a_finite_cochain.md`

- file: [dag/derivations/12_finite_qm_structure/tfq_0250_mermin_peres_contextuality_on_a_finite_cochain.md](../../../../../../dag/derivations/12_finite_qm_structure/tfq_0250_mermin_peres_contextuality_on_a_finite_cochain.md)
- sha256 (`lf-normalised`): `21976552d5038b57c2ed5c0bb01876e331c793f554c3fa89ae90bb4a3906a4dc`
- generated view: listed, not counted
- cited in: record TFQ-0250 (shared)
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:548be8ce94a17a91d70f87aa6ddd92b68ab38df11f95e8943a6ae35fe0a9d2b4::construct_cabello_scenario`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche2_row_sparsity_bell_torsion_and_structure_witness`
- `external:sha256:de93b23ad139457f3078b29a144f8f775421734fdf702c85dc6141e40049b71f#QM-120-C11`
- `external:sha256:de93b23ad139457f3078b29a144f8f775421734fdf702c85dc6141e40049b71f#QM-120-C5`
- `external:sha256:de93b23ad139457f3078b29a144f8f775421734fdf702c85dc6141e40049b71f#QM-120-C9`

## Absences recorded by the TFQ records

- TFQ-0250 python: no local python twin located for atlas/archive/finite_quantum_mechanics/python/finite_qm
- TFQ-0250 rust: no local rust twin located for external:sha256:604e2768b7d0ee3423792a93ba46749403a8df2cdfa61198bf69fa12243b52f7

## Routes

Incoming (2):

- `DS-R-MERMIN-PERES-F2` `DERIVED_LEAN`: [FQ-CONTEXTUALITY-CECH-F2](FQ-CONTEXTUALITY-CECH-F2.md) (PROVED_LEAN)
- `DS-R-MP-FROM-COCHAIN` `DERIVED_LEAN`: [L1-CHAIN-D1D0-AXIOM](L1-CHAIN-D1D0-AXIOM.md) (ADMITTED_PRIMITIVE)

Outgoing (2):

- `DS-R-MERMIN-PERES-TO-CONTEXTUALITY` `COMPUTED`: [DS-QM206-BOUNDARY-SYNTHESIS](DS-QM206-BOUNDARY-SYNTHESIS.md) (COMPUTATIONALLY_CHECKED)
- `DS-R-MP-UNKNOWN` `DERIVED_LEAN`: [DS-QM212-MAJORANA-PROBLEM](DS-QM212-MAJORANA-PROBLEM.md) (PROVED_LEAN)
