# FQ-PRIM-TO-QM-SELECTION-OPEN

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Primitive difference does not select the declared quantum model or readout. Direct packet-walk execution is an integration result: the complexes, Cayley parameter, cyclotomic weights, detector and squared-amplitude readout were supplied independently of the computed difference value.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 6
- cited Lean, Rust or Python symbols found in their in-repo files: 7
- distinct cited Lean declarations covered by a current replay receipt: 5
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (2 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- all of FQ-DECLARED-QUANTUM-INTERFACE (assumption)

## Bottleneck

Selection of a declared quantum model or readout from primitive difference stays open. Packet-walk execution, the complexes, the Cayley parameter, cyclotomic weights, the detector and a squared-amplitude readout are not this integer witness. Continuum M_n(C) and Gleason n\>=3 remain external imports. The D2, D3, D2xD3, D3^2 and D3^3 counts and the gap d-1 \< d^2-1 for d \>= 2 stay outside this witness.

## Source status

7-stage finite relational operad chain (D2, D3, D2xD3, D3^2, D3^3) and d-dimensional diagonal vs rebit vs qubit state-parameter gap (d-1 \< d^2-1) mechanized in CoupledRelationalProjectors.lean and DerivationDagQMClosure.lean; continuum Hilbert/Gleason imports remain external

## Review

- PFP review: [dag/derivations/evidence/results/FQ-PRIM-TO-QM-SELECTION-OPEN/reviews/20261019_structure_audit/review_result.json](../../../../../../dag/derivations/evidence/results/FQ-PRIM-TO-QM-SELECTION-OPEN/reviews/20261019_structure_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `caveat_added`; prior status `CONDITIONAL`; qualifies for E4: yes.
  - narrowest claim: Identical two-label input carrier and amplitudes admit distinct positive normalized quadratic and quartic rules, with a symmetric agreement control; the 1:2 example is checked in Lean.
  - does not support: Derive a quantum carrier/readout selection principle and its hypotheses. Full continuum matrix/Hilbert/Gleason imports are not discharged by executing a declared packet walk.
  - next test: Derive a quantum carrier/readout selection principle and its hypotheses. Full continuum matrix/Hilbert/Gleason imports are not discharged by executing a declared packet walk.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-1010
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.fq_prim_to_qm_selection_finite_quotient_vs_continuum_gap` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_prim_to_qm_selection_finite_quotient_vs_continuum_gap` |

- counts toward the grade: yes

### Lean: `lean4/PrimToQmSelection.lean`

- file: [lean4/PrimToQmSelection.lean](../../../../../../lean4/PrimToQmSelection.lean)
- sha256 (`bytes`): `d82e237575aa64b9e2816bab66d47842137f13faaca2adb13ba259e6bf452371`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fq-prim-to-qm-selection-open_lean_replay.json (PrimToQmSelection), receipt dag/derivations/evidence/lean_receipts/pr_365_review_replay.json (PrimToQmSelection), record TFQ-1010
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-prim-to-qm-selection-open_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-prim-to-qm-selection-open_lean_replay.json) (module `PrimToQmSelection`): recorded sha256 `d82e237575aa64b9e2816bab66d47842137f13faaca2adb13ba259e6bf452371` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr_365_review_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr_365_review_replay.json) (module `PrimToQmSelection`): recorded sha256 `d82e237575aa64b9e2816bab66d47842137f13faaca2adb13ba259e6bf452371` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build PrimToQmSelection`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `normalized_first_weights_differ` | yes | yes | yes | none | `#print axioms normalized_first_weights_differ` |
| `quad_weights` | yes | yes | yes | none | `#print axioms quad_weights` |
| `quart_weights` | yes | yes | yes | none | `#print axioms quart_weights` |
| `symmetric_agreement` | yes | yes | yes | none | `#print axioms symmetric_agreement` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-1010

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness` (rust_symbol) | yes | yes | yes | - | - |
| `verify_tranche9_bloch_gap_cayley_u1_hadamard_coherence_and_destructive_interference_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Python: `dag/derivations/10_finite_qm_core/checks/ds-positive-form-controls.py`

- file: [dag/derivations/10_finite_qm_core/checks/ds-positive-form-controls.py](../../../../../../dag/derivations/10_finite_qm_core/checks/ds-positive-form-controls.py)
- sha256 (`bytes`): `e5bd77377b79033e2a567413d631a5d19c86263b3aa521474310046103cc52d6`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml`

- file: [atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml](../../../../../../atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml)
- sha256 (`lf-normalised`): `722a38e963f9ae31ac005968a71e39dff5964e452f5aca1e5cb4506dc0ece190`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md`

- file: [atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md](../../../../../../atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md)
- sha256 (`lf-normalised`): `85ca7b22b1c1e360a4c17ad8a9e0bddae03433592585b01d23a74cd09c82929e`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_1010_fq_prim_to_qm_selection_open.md`

- file: [dag/derivations/10_finite_qm_core/tfq_1010_fq_prim_to_qm_selection_open.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_1010_fq_prim_to_qm_selection_open.md)
- sha256 (`lf-normalised`): `354f791ea45a36c6fd3443ed660e77dab05bfd76433b40ece276e4b0ed02af14`
- generated view: listed, not counted
- cited in: record TFQ-1010
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:3dab36e238ec5c724db50e333358961506db6e3c22a04fbd6a26402ffe48f7fc::DeclaredRealComposite`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche9_bloch_gap_cayley_u1_hadamard_coherence_and_destructive_interference_witness`
- `external:sha256:77726675ace7bc93c8e8203260618f203aa20359b38d15cd48dee38f04c7a89f::readout_quadratic`
- `external:sha256:90a3d4db1c5ee741479f5a5ecbdd3100a808824a748a726b863e2d48bae270ad::evaluate_coupled_relational_operad`

## Routes

Incoming (1):

- `FQ-R-GAP-PRIM-TO-SELECTION` `CONDITIONAL_ON_IMPORT`: [FQ-PRIMDIFF-QUOTIENT-KERNEL](FQ-PRIMDIFF-QUOTIENT-KERNEL.md) (PROVED_LEAN)

Outgoing (1):

- `SCI-R-QG-FULL-THEORY-COMPLETION-OPEN` `GAP_NO_DERIVATION`: [QG-FULL-THEORY-COMPLETION-OPEN](QG-FULL-THEORY-COMPLETION-OPEN.md) (OPEN)
