# DS-QM030-GRADED-PATHSUM

Stage: [FINITE_QM_DYNAMICS](../stages/FINITE_QM_DYNAMICS.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Reviewed scope: Exact two-state path enumeration, matrix powers and graded composition agree on retained lengths, including zero.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 5
- cited Lean, Rust or Python symbols found in their in-repo files: 8
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 3
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- grading / time-slicing of the category (assumption)
- commutative semiring of weights (assumption)
- finite fibers (assumption)

## Bottleneck

Unmet after the PFP review: Prove the full path-enumeration/matrix-power bridge and transport to a selected physical dynamics; a weighted graph and chosen grading are inputs. The broader source statement is kept in pfp_review.prior_statement.

## Source status

\[PROVEN, CONDITIONAL-DERIVED + H1\] (QM-030-C3); QM-031-C5 \[PROVEN, MECHANIZED ENC-1128\]

## Review

- PFP review: [dag/derivations/evidence/results/DS-QM030-GRADED-PATHSUM/reviews/20261019_dynamics_audit/review_result.json](../../../../../../dag/derivations/evidence/results/DS-QM030-GRADED-PATHSUM/reviews/20261019_dynamics_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `status_lowered`; prior status `PROVED_LEAN`; qualifies for E4: no.
  - narrowest claim: Exact two-state path enumeration, matrix powers and graded composition agree on retained lengths, including zero.
  - does not support: Prove the full path-enumeration/matrix-power bridge and transport to a selected physical dynamics; a weighted graph and chosen grading are inputs.
  - next test: Prove the full path-enumeration/matrix-power bridge and transport to a selected physical dynamics; a weighted graph and chosen grading are inputs.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-0239, record TFQ-0240 (shared), record TFQ-0242
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.ds_qm030_032_033_041_043_dynamics_and_heisenberg_duality` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_qm030_032_033_041_043_dynamics_and_heisenberg_duality` |
| `QuantumMechanics.DerivationDagQMClosure.ds_qm030_032_graded_pathsum_overcount_transfer_and_feynman_shadow` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_qm030_032_graded_pathsum_overcount_transfer_and_feynman_shadow` |
| `QuantumMechanics.DerivationDagQMClosure.qm030_ungraded_overcount_witness` | no | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.qm030_ungraded_overcount_witness` |

- counts toward the grade: yes

### Lean: `lean4/PathSumCayleyEulerStep.lean`

- file: [lean4/PathSumCayleyEulerStep.lean](../../../../../../lean4/PathSumCayleyEulerStep.lean)
- sha256 (`bytes`): `7e56a98ebabae29b358a662e21787924d8e9474a1788bf724804fe535c64575d`
- cited in: record TFQ-0239, record TFQ-0242
- replay: `none`
- check: `cd lean4 && lake build PathSumCayleyEulerStep`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `PathSumCayleyEulerStep.path_len2_product` | yes | yes | yes | - | `#print axioms PathSumCayleyEulerStep.path_len2_product` |

- counts toward the grade: yes

### Rust: `code/rust/math/finite_probability/dynamics_exact.rs`

- file: [code/rust/math/finite_probability/dynamics_exact.rs](../../../../../../../../code/rust/math/finite_probability/dynamics_exact.rs)
- sha256 (`bytes`): `1233798e9730295343d8f59a286b5d6e1d93e4fdf89df41cc19bf4ce574fd482`
- cited in: record TFQ-0239, record TFQ-0240 (shared), record TFQ-0242
- check: `cd code/rust && cargo test -p tfqm_finite_probability dynamics_path`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `dynamics_path` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_finite_probability dynamics_path` |
| `evaluate` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/discrete_walk.rs`

- file: [code/rust/src/qm/campaigns/discrete_walk.rs](../../../../../../code/rust/src/qm/campaigns/discrete_walk.rs)
- sha256 (`bytes`): `eab2845ecc6781f08a33945d789b8b8c8de4450ce65d4f8e9579d2effe6df74f`
- cited in: node.rust, record TFQ-0239, record TFQ-0240 (shared), record TFQ-0242

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `trace_of_square` (rust_symbol) | no | yes | yes | - | - |
| `verify` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-0239, record TFQ-0240 (shared), record TFQ-0242

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_ds_qm_dynamics_structure_and_majorana_witness` (rust_symbol) | no | yes | yes | - | - |
| `verify_tranche13_ds_qm_final_16_second_witness_closure_witness` (rust_symbol) | yes | yes | yes | - | - |
| `verify_tranche3_emergence_dynamics_heisenberg_and_qec_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_0239_finite_path_sum_on_a_unique_intermediate_cut.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_0239_finite_path_sum_on_a_unique_intermediate_cut.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_0239_finite_path_sum_on_a_unique_intermediate_cut.md)
- sha256 (`lf-normalised`): `a1102df87085797310f31cb002c294ce7e47e632ece824591368e563d6897849`
- generated view: listed, not counted
- cited in: record TFQ-0239
- counts toward the grade: no

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_0240_ungraded_overcount_and_multiplicative_gauge_residual.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_0240_ungraded_overcount_and_multiplicative_gauge_residual.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_0240_ungraded_overcount_and_multiplicative_gauge_residual.md)
- sha256 (`lf-normalised`): `77772c8f51521fb12fe71ffc5fc933c0812a2a32861dc3a5fc0bbaafebb23f2f`
- generated view: listed, not counted
- cited in: record TFQ-0240 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_0242_graded_path_sum_as_finite_transport.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_0242_graded_path_sum_as_finite_transport.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_0242_graded_path_sum_as_finite_transport.md)
- sha256 (`lf-normalised`): `2b231711a7229192c10bf0aaad7d2c53217e89f897ab2314eb0562bdaa7d83df`
- generated view: listed, not counted
- cited in: record TFQ-0242
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche13_ds_qm_final_16_second_witness_closure_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche16_master_177_node_172_route_dag_completeness_and_operad_audit_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche3_emergence_dynamics_heisenberg_and_qec_witness`
- `external:sha256:8b651bc7f47a6021985dd235362573dd4b5d92943b82749b13242b6ca35d4709#QM-031-C5`
- `external:sha256:e5ae08fbe8e7f3276392db13249b8444caff1fa746dec306f66e0a26fbbf9d2e#QM-030-C3`
- `external:sha256:f51cea05c639d8d39b42c50d466f3fdf2ef0bb52291a1196d9ff27bc5e4111a1::TimeSlicedTransport`

## Routes

Incoming (1):

- `DS-R-GRADED-PATHSUM-FROM-CARRIER` `COMPUTED`: [FQ-CARRIER-CONTRACT-V2](FQ-CARRIER-CONTRACT-V2.md) (DEFINITION), [DS-QM030-UNGRADED-OVERCOUNT](DS-QM030-UNGRADED-OVERCOUNT.md) (COMPUTATIONALLY_CHECKED)

Outgoing (3):

- `DS-R-DYNAMICS-FROM-L1` `COMPUTED`: [DS-QM207-211-FIVE-IMPORT-CASCADE](DS-QM207-211-FIVE-IMPORT-CASCADE.md) (COMPUTATIONALLY_CHECKED)
- `DS-R-FEYNMAN-SHADOW` `COMPUTED`: [DS-QM032-FINITE-FEYNMAN-SHADOW](DS-QM032-FINITE-FEYNMAN-SHADOW.md) (COMPUTATIONALLY_CHECKED)
- `DS-R-PATHSUM` `COMPUTED`: [DS-QM030-TRANSFER-OPERATOR-SHADOW](DS-QM030-TRANSFER-OPERATOR-SHADOW.md) (COMPUTATIONALLY_CHECKED)
