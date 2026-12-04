# FQ-GAP-TENSOR-UNIQUENESS

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `CONDITIONAL`. Evidence grade: **E4**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> General finite-dimensional quantum composition follows from supplied local complex QM, independent preparation and testing, local tomography, local unitaries, and a fully calibrated reversible controlled shift. The state and generated effect cones are PSD; full effect and POVM availability has explicit saturation assumptions. Primitive difference has not supplied these operational premises. On integer coefficients, every 2 by 2 outer product of two vectors has determinant 0, and the matrix with entries 1, 0, 0 and 1 has determinant 1, so that matrix is not an outer product of two integer vectors.

## Grade

Evidence grade **E4** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 16
- cited Lean, Rust or Python symbols found in their in-repo files: 12
- distinct cited Lean declarations covered by a current replay receipt: 7
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 4
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: none: all E4 conditions hold

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- local finite complex quantum state and effect spaces with trace probabilities
- independent preparation, testing and convex composition
- local tomography
- all local unitary operations
- fully coherently calibrated reversible controlled shift
- effect and finite-test saturation for full measurement availability

## Bottleneck

The state and measurement corollaries are verified under their stated operational hypotheses. Deriving local complex QM, tomography, calibrated reversible interactions and both saturation assumptions from primitive difference remains conditional. The integer determinant split separates the matrix with entries 1, 0, 0 and 1 from the outer products of integer vectors. It does not select a tensor product, compare state or effect cones, or discharge the operational premises. AuthorityEffect: None.

## Source status

The 20261019 scope audit remains a determinant obstruction on a supplied rational host. TFQ-0410--TFQ-0412 verify general Lean tomography, Schmidt reachability and operational state-cone reconstruction. TFQ-0414--TFQ-0416 verify the generated effect cone, saturated binary interval and finite POVM corollaries. TFQ-0413 verifies assumption countermodels in Lean: full-cone duality, all-dimension cone separations, exact two-qubit calibration failures and hidden-coordinate tomography failure; external classification and primitive selection remain outside scope.

## Review

- PFP review: [dag/derivations/evidence/reviews/pr442_statement_review_20261026.json](../../../../../../dag/derivations/evidence/reviews/pr442_statement_review_20261026.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `consistent`; prior status `CONDITIONAL`; qualifies for E4: yes.
  - narrowest claim: Every 2 by 2 outer product of integer vectors has determinant zero; the identity matrix has determinant one and is not such an outer product.
  - does not support: This integer coefficient-matrix obstruction does not select a tensor product or establish state/effect-cone reconstruction. Previously verified conditional reconstruction and measurement results remain separately cited; local complex QM, tomography, calibrated reversible interactions and saturation hypotheses remain supplied.
  - next test: Derive the supplied operational hypotheses from primitive difference; do not replace the existing conditional reconstruction with this finite obstruction.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/DerivationDagQMClosure.lean`

- file: [fm/lean/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-1019
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.ds_qm070_071_product_nonfactorization_and_entanglement_witness` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_qm070_071_product_nonfactorization_and_entanglement_witness` |
| `QuantumMechanics.DerivationDagQMClosure.fq_gap_tensor_uniqueness_min_vs_max_tensor_and_covariance` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_gap_tensor_uniqueness_min_vs_max_tensor_and_covariance` |

- counts toward the grade: yes

### Lean: `lean4/TensorUniquenessOuterProducts.lean`

- file: [lean4/TensorUniquenessOuterProducts.lean](../../../../../../lean4/TensorUniquenessOuterProducts.lean)
- sha256 (`bytes`): `704f7257117a184fde850bb9fe6ff1c9d642db392ff75379b2b0f50806b0e43c`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/campaign_fq-gap-tensor-uniqueness_lean_replay.json (TensorUniquenessOuterProducts), receipt dag/derivations/evidence/lean_receipts/pr442_review_lean_replay.json (TensorUniquenessOuterProducts), record TFQ-1019
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gap-tensor-uniqueness_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gap-tensor-uniqueness_lean_replay.json) (module `TensorUniquenessOuterProducts`): recorded sha256 `704f7257117a184fde850bb9fe6ff1c9d642db392ff75379b2b0f50806b0e43c` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr442_review_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr442_review_lean_replay.json) (module `TensorUniquenessOuterProducts`): recorded sha256 `704f7257117a184fde850bb9fe6ff1c9d642db392ff75379b2b0f50806b0e43c` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
- check: `cd lean4 && lake build TensorUniquenessOuterProducts`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `TensorUniquenessOuterProducts.det` | yes | yes | yes | none | `#print axioms TensorUniquenessOuterProducts.det` |
| `TensorUniquenessOuterProducts.identityDet` | yes | yes | yes | propext | `#print axioms TensorUniquenessOuterProducts.identityDet` |
| `TensorUniquenessOuterProducts.identityNotOuter` | yes | yes | yes | propext | `#print axioms TensorUniquenessOuterProducts.identityNotOuter` |
| `TensorUniquenessOuterProducts.outerDet` | yes | yes | yes | propext | `#print axioms TensorUniquenessOuterProducts.outerDet` |
| `TensorUniquenessOuterProducts.productsEq` | yes | yes | yes | propext | `#print axioms TensorUniquenessOuterProducts.productsEq` |

- counts toward the grade: yes

### Rust: `code/rust/src/finite_probability/operational_independence.rs`

- file: [code/rust/src/finite_probability/operational_independence.rs](../../../../../../code/rust/src/finite_probability/operational_independence.rs)
- sha256 (`bytes`): `f8d2544b27318c180040d2579d5d8a86db62901ba7ec4ca74fc66a4bf7ad9ec4`
- cited in: node.rust, record TFQ-1019
- check: `cd code/rust && cargo test -p tfqm_finite_probability exact_orbit_partitions_and_disjoint_support_ranks`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `Certificate` (rust_symbol) | yes | yes | yes | - | - |
| `exact_orbit_partitions_and_disjoint_support_ranks` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_finite_probability exact_orbit_partitions_and_disjoint_support_ranks` |
| `verify` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-1019

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche8_tensor_stone_continuum_embedding_and_leftover_mnc_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/tensor_composition/lib.rs`

- file: [code/rust/src/tensor_composition/lib.rs](../../../../../../code/rust/src/tensor_composition/lib.rs)
- sha256 (`bytes`): `e6749dd40c6de70d53eec4a9038710d199859a50bbef09d7f96af13542374b09`
- cited in: record TFQ-1019

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `tensor` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Python: `dag/derivations/10_finite_qm_core/checks/fq-gap-tensor-uniqueness.py`

- file: [dag/derivations/10_finite_qm_core/checks/fq-gap-tensor-uniqueness.py](../../../../../../dag/derivations/10_finite_qm_core/checks/fq-gap-tensor-uniqueness.py)
- sha256 (`bytes`): `a5c1428c28a2ca59b151db9392c074d0d9eab21d27832c1489f5b39510f1e8e8`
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

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_1019_fq_gap_tensor_uniqueness.md`

- file: [dag/derivations/10_finite_qm_core/tfq_1019_fq_gap_tensor_uniqueness.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_1019_fq_gap_tensor_uniqueness.md)
- sha256 (`lf-normalised`): `171b7e65cfe828fdfeedb93fe5b6befcb9d8e79deacb55f643777f85b6d8c211`
- generated view: listed, not counted
- cited in: record TFQ-1019
- counts toward the grade: no

### Documents and data: `dag/derivations/27_tensor_composition/tfq_0412_tensor_controlled_shift_reconstruction.md`

- file: [dag/derivations/27_tensor_composition/tfq_0412_tensor_controlled_shift_reconstruction.md](../../../../../../dag/derivations/27_tensor_composition/tfq_0412_tensor_controlled_shift_reconstruction.md)
- sha256 (`lf-normalised`): `ea8acad56c4810823d9c9fec38070c5017af65677cb5b4a851f0b6bb8bd4fba6`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/27_tensor_composition/tfq_0413_tensor_assumption_countermodels.md`

- file: [dag/derivations/27_tensor_composition/tfq_0413_tensor_assumption_countermodels.md](../../../../../../dag/derivations/27_tensor_composition/tfq_0413_tensor_assumption_countermodels.md)
- sha256 (`lf-normalised`): `ff5b2eb39a2dc0ae92ac5de81a7ca4512e71a58025dfd1ce6e401e7980599908`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/27_tensor_composition/tfq_0414_tensor_generated_effect_cone.md`

- file: [dag/derivations/27_tensor_composition/tfq_0414_tensor_generated_effect_cone.md](../../../../../../dag/derivations/27_tensor_composition/tfq_0414_tensor_generated_effect_cone.md)
- sha256 (`lf-normalised`): `888da9b1b8fecedee279edc4d8e95cd1f8c99080e08f029b82eaa1395e396050`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/27_tensor_composition/tfq_0415_tensor_binary_effect_interval.md`

- file: [dag/derivations/27_tensor_composition/tfq_0415_tensor_binary_effect_interval.md](../../../../../../dag/derivations/27_tensor_composition/tfq_0415_tensor_binary_effect_interval.md)
- sha256 (`lf-normalised`): `a418f23327ab621a909b7cdb5e9c7ee6da23c546fc7fc95241921b91ae1240da`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/27_tensor_composition/tfq_0416_tensor_finite_povm_availability.md`

- file: [dag/derivations/27_tensor_composition/tfq_0416_tensor_finite_povm_availability.md](../../../../../../dag/derivations/27_tensor_composition/tfq_0416_tensor_finite_povm_availability.md)
- sha256 (`lf-normalised`): `b56b90fa2540e45130adc0d25224029efafaeccce786e6ef99aa6b1b967d3bee`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/lean_receipts/campaign_fq-gap-tensor-uniqueness_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/campaign_fq-gap-tensor-uniqueness_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gap-tensor-uniqueness_lean_replay.json)
- sha256 (`lf-normalised`): `d5c2ce6d0f8f44b64c52a6e3f02149de0a93d547fa0500cf7b3728c42f569abe`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/lean_receipts/pr442_review_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/pr442_review_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr442_review_lean_replay.json)
- sha256 (`lf-normalised`): `c63a6d23a78dbb859f2f832ad7b299d933dff0295bf52b376cf5c1cf66ea6a8d`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/lean_receipts/tensor_composition_validation.json`

- file: [dag/derivations/evidence/lean_receipts/tensor_composition_validation.json](../../../../../../dag/derivations/evidence/lean_receipts/tensor_composition_validation.json)
- sha256 (`lf-normalised`): `9f4014f2485a76aeaa79e6ea0a10f50ce6176aa3f66df26ccbbe86e6f0621c3a`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/lean_receipts/tensor_countermodel_validation.json`

- file: [dag/derivations/evidence/lean_receipts/tensor_countermodel_validation.json](../../../../../../dag/derivations/evidence/lean_receipts/tensor_countermodel_validation.json)
- sha256 (`lf-normalised`): `b0719f4cfbb4c04a3e00193a8f17c090dc931a70d8dc9f5af6b7ab69c8127d1e`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/lean_receipts/tensor_formalization_validation.json`

- file: [dag/derivations/evidence/lean_receipts/tensor_formalization_validation.json](../../../../../../dag/derivations/evidence/lean_receipts/tensor_formalization_validation.json)
- sha256 (`lf-normalised`): `ca55404cc4a6e1f125b85d21f9bd60a7bc9dfe0e65c85207110c788f0203c120`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/lean_receipts/tensor_measurement_validation.json`

- file: [dag/derivations/evidence/lean_receipts/tensor_measurement_validation.json](../../../../../../dag/derivations/evidence/lean_receipts/tensor_measurement_validation.json)
- sha256 (`lf-normalised`): `742d2bee15a9e179c8f432a8bb2a90415cc64d4e542f201c7568ae83edb74ae8`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/reviews/pr442_statement_review_20261026.json`

- file: [dag/derivations/evidence/reviews/pr442_statement_review_20261026.json](../../../../../../dag/derivations/evidence/reviews/pr442_statement_review_20261026.json)
- sha256 (`lf-normalised`): `d51b5f63eb5406f70a7bf87f880fd5cf0ccdd505bc219db36a8b62f11f493299`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/independent/fq-gap-tensor-uniqueness.md`

- file: [dag/derivations/independent/fq-gap-tensor-uniqueness.md](../../../../../../dag/derivations/independent/fq-gap-tensor-uniqueness.md)
- sha256 (`lf-normalised`): `04eb1d6dc825b1a3232910843d1dc5c132ec230a8a1b7b9c32fa1f91ff6af1bb`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche2_row_sparsity_bell_torsion_and_structure_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche8_tensor_stone_continuum_embedding_and_leftover_mnc_witness`
- `external:sha256:90a3d4db1c5ee741479f5a5ecbdd3100a808824a748a726b863e2d48bae270ad::evaluate_coupled_relational_operad`

## Routes

Incoming (2):

- `FQ-R-GAP-TENSOR` `CONDITIONAL_ON_IMPORT`: [FQ-TENSOR-LU-RIVAL-EXCLUSION](FQ-TENSOR-LU-RIVAL-EXCLUSION.md) (PROVED_LEAN)
- `FRO-R-BACK-CT-INTEROP-TO-TENSOR` `GAP_NO_DERIVATION`: [CT-INFORMATION-MEDIA-INTEROPERABILITY](CT-INFORMATION-MEDIA-INTEROPERABILITY.md) (IMPORTED_ASSUMPTION)

Outgoing (2):

- `APP-R-TENSOR-TOMOGRAPHIC-COORDINATES` `DERIVED_LEAN`: [TENSOR-TOMOGRAPHIC-COORDINATES](TENSOR-TOMOGRAPHIC-COORDINATES.md) (PROVED_LEAN)
- `SCI-R-QI-MODEL-ADMISSION` `CONDITIONAL_ON_IMPORT`: [QI-MODEL-ADMISSION](QI-MODEL-ADMISSION.md) (IMPORTED_ASSUMPTION)
