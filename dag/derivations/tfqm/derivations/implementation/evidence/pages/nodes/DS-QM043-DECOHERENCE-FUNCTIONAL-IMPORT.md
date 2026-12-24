# DS-QM043-DECOHERENCE-FUNCTIONAL-IMPORT

Stage: [FINITE_QM_DYNAMICS](../stages/FINITE_QM_DYNAMICS.md). Status: `IMPORTED_ASSUMPTION`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> D_jk = Tr(C_j rho C_k^dagger) is imported with no representation bridge to the programme; positive semidefiniteness (rho\>=0) and trace-one (completeness) are standard consequences under imported premises.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 24
- distinct cited Lean declarations covered by a current replay receipt: 22
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (2 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- density operator rho and trace (assumption)
- class operators C_j (assumption)
- complex field (assumption)

## Bottleneck

The formula D_jk = Tr(C_j rho C_k^dagger), a density operator, class operators, and a bridge from finite transport stay imported. Positive semidefiniteness and trace one for a general history model stay imported. The integer Gram square, the determinant identity, and the cleared witnesses (1, 1) over 2 and (3, 4) over 5 are one finite case.

## Source status

\[IMPORTED\] SOURCE_ADMITTED; NO_LEAN (QM_043-C1); C2/C6 \[STANDARD, CONDITIONAL, IMPORTED\]

## Review

- PFP review: [dag/derivations/evidence/results/DS-QM043-DECOHERENCE-FUNCTIONAL-IMPORT/reviews/20261019_dynamics_audit/review_result.json](../../../../../../dag/derivations/evidence/results/DS-QM043-DECOHERENCE-FUNCTIONAL-IMPORT/reviews/20261019_dynamics_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `caveat_added`; prior status `IMPORTED_ASSUMPTION`; qualifies for E4: yes.
  - narrowest claim: Actual class-operator Gram tables are positive semidefinite, and exact controls separate class completeness, Kraus completeness, diagonal trace and global weight.
  - does not support: Justify the class-operator family, density and physical history normalization, and formalize the native Gram-table bridge. No general decoherence functional is derived.
  - next test: Justify the class-operator family, density and physical history normalization, and formalize the native Gram-table bridge. No general decoherence functional is derived.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/DecoherenceFunctionalGram.lean`

- file: [lean4/DecoherenceFunctionalGram.lean](../../../../../../lean4/DecoherenceFunctionalGram.lean)
- sha256 (`bytes`): `456535c1ea379be8081e785984de7183d3890d78c3e000ce5843f9144c6e2a86`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_ds-qm043-decoherence-functional-import_lean_replay.json (DecoherenceFunctionalGram), record TFQ-0248 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_ds-qm043-decoherence-functional-import_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_ds-qm043-decoherence-functional-import_lean_replay.json) (module `DecoherenceFunctionalGram`): recorded sha256 `456535c1ea379be8081e785984de7183d3890d78c3e000ce5843f9144c6e2a86` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DecoherenceFunctionalGram`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `DecoherenceFunctionalGram.classSeparates` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.classSeparates` |
| `DecoherenceFunctionalGram.classSum` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.classSum` |
| `DecoherenceFunctionalGram.diagNonneg` | yes | yes | yes | propext | `#print axioms DecoherenceFunctionalGram.diagNonneg` |
| `DecoherenceFunctionalGram.fiveSquare` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.fiveSquare` |
| `DecoherenceFunctionalGram.gramAtOnes` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.gramAtOnes` |
| `DecoherenceFunctionalGram.gramDet` | yes | yes | yes | Quot.sound, propext | `#print axioms DecoherenceFunctionalGram.gramDet` |
| `DecoherenceFunctionalGram.gramProd` | yes | yes | yes | propext | `#print axioms DecoherenceFunctionalGram.gramProd` |
| `DecoherenceFunctionalGram.gramValueNonneg` | yes | yes | yes | propext | `#print axioms DecoherenceFunctionalGram.gramValueNonneg` |
| `DecoherenceFunctionalGram.halfClass` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.halfClass` |
| `DecoherenceFunctionalGram.halfDenom` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.halfDenom` |
| `DecoherenceFunctionalGram.halfGlobal` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.halfGlobal` |
| `DecoherenceFunctionalGram.halfGlobalOne` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.halfGlobalOne` |
| `DecoherenceFunctionalGram.halfSeparates` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.halfSeparates` |
| `DecoherenceFunctionalGram.halfSquares` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.halfSquares` |
| `DecoherenceFunctionalGram.krausHolds` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.krausHolds` |
| `DecoherenceFunctionalGram.krausSquares` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.krausSquares` |
| `DecoherenceFunctionalGram.negMulNeg` | yes | yes | yes | propext | `#print axioms DecoherenceFunctionalGram.negMulNeg` |
| `DecoherenceFunctionalGram.sevenSquare` | yes | yes | yes | none | `#print axioms DecoherenceFunctionalGram.sevenSquare` |
| `DecoherenceFunctionalGram.squareNonneg` | yes | yes | yes | propext | `#print axioms DecoherenceFunctionalGram.squareNonneg` |
| `DecoherenceFunctionalGram.traceSquaresNonneg` | yes | yes | yes | Quot.sound, propext | `#print axioms DecoherenceFunctionalGram.traceSquaresNonneg` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-0248 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.ds_qm021_040_041_043_commutator_heisenberg_global_weight_and_conditioning` | no | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_qm021_040_041_043_commutator_heisenberg_global_weight_and_conditioning` |
| `QuantumMechanics.DerivationDagQMClosure.ds_qm030_032_033_041_043_dynamics_and_heisenberg_duality` | no | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_qm030_032_033_041_043_dynamics_and_heisenberg_duality` |
| `QuantumMechanics.DerivationDagQMClosure.l1_and_ds_imported_assumption_separation_certificates` | yes | yes | yes | module-level | `#print axioms QuantumMechanics.DerivationDagQMClosure.l1_and_ds_imported_assumption_separation_certificates` |
| `QuantumMechanics.DerivationDagQMClosure.l1_minkowski_sqrt_decoherence_and_scoped_custody_witness` | yes | yes | yes | module-level | `#print axioms QuantumMechanics.DerivationDagQMClosure.l1_minkowski_sqrt_decoherence_and_scoped_custody_witness` |

- counts toward the grade: yes

### Rust: `code/rust/math/finite_probability/dynamics_exact.rs`

- file: [code/rust/math/finite_probability/dynamics_exact.rs](../../../../../../../../code/rust/math/finite_probability/dynamics_exact.rs)
- sha256 (`bytes`): `1233798e9730295343d8f59a286b5d6e1d93e4fdf89df41cc19bf4ce574fd482`
- cited in: record TFQ-0248 (shared)
- check: `cd code/rust && cargo test -p tfqm_finite_probability dynamics_path`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `dynamics_path` (rust_test) | no | yes | yes | - | `cd code/rust && cargo test -p tfqm_finite_probability dynamics_path` |
| `evaluate` (rust_symbol) | no | yes | yes | - | - |

- counts toward the grade: no

### Rust: `code/rust/src/qm/campaigns/interference.rs`

- file: [code/rust/src/qm/campaigns/interference.rs](../../../../../../code/rust/src/qm/campaigns/interference.rs)
- sha256 (`bytes`): `5db1c01610f239403c97275373286e9e217c31d4eb1a73f55de4b1b0ffb74134`
- cited in: node.rust, record TFQ-0248 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-0248 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche13_ds_qm_final_16_second_witness_closure_witness` (rust_symbol) | no | yes | yes | - | - |
| `verify_tranche3_emergence_dynamics_heisenberg_and_qec_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_0248_finite_history_decoherence_matrix.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_0248_finite_history_decoherence_matrix.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_0248_finite_history_decoherence_matrix.md)
- sha256 (`lf-normalised`): `b2ca41b44e77bae6f5964a9e16f1a0fb40dae3c48d6cacfcddc6ff8639a3b392`
- generated view: listed, not counted
- cited in: record TFQ-0248 (shared)
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche10_chsh_tsirelson_pr_box_tier3_uniqueness_edgewise_l1_and_import_boundaries_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`
- `external:sha256:b8d1e64a85f47e699eb62a1b7ef5e64823d7155e38e1d01e547bd5eb2d723994#QM_043-C1`
- `external:sha256:b8d1e64a85f47e699eb62a1b7ef5e64823d7155e38e1d01e547bd5eb2d723994#QM_043-C2`
- `external:sha256:b8d1e64a85f47e699eb62a1b7ef5e64823d7155e38e1d01e547bd5eb2d723994#QM_043-C6`

## Routes

Incoming (0):


Outgoing (2):

- `APP-R-FSP-CAR-EXTERIOR-FOCK` `DERIVED_PROSE`: [FSP-CAR-EXTERIOR-FOCK](FSP-CAR-EXTERIOR-FOCK.md) (PROVED_PROSE)
- `DS-R-DECOHERENCE-FUNCTIONAL` `DERIVED_LEAN`: [DS-QM043-OFFDIAG-GLOBAL-WEIGHT-IDENTITY](DS-QM043-OFFDIAG-GLOBAL-WEIGHT-IDENTITY.md) (PROVED_LEAN)

No incoming route.
