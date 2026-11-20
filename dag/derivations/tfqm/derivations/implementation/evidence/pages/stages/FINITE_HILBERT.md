# Stage FINITE_HILBERT

Part of the [evidence map](../README.md). AuthorityEffect: None.

Nodes: 8. Grades: E0 3, E1 2, E2 1, E3 2. Statuses: SOURCE_RECORD 4, OPEN 4.

| Node | Status | Grade | Statement | Counted in-repo evidence | Flags |
|---|---|---|---|---|---|
| [TFQ-0289](../nodes/TFQ-0289.md) | `SOURCE_RECORD` | E1 | qm_012_density_matrices_as_diagonal_residual_weights.md reads a finite residual-weight distribution as a diagonal density: nonnegative di... | [FiniteDensity.lean](../../../../../../lean4/FiniteDensity.lean)<br>[density_matrix.rs](../../../../../../code/rust/src/qm/campaigns/density_matrix.rs) | - |
| [TFQ-0297](../nodes/TFQ-0297.md) | `OPEN` | E0 | qm_200_inner_product_admission.md is an internal draft whose status box says it does not derive continuum quantum mechanics and mints no... | none in this checkout | - |
| [TFQ-0298](../nodes/TFQ-0298.md) | `OPEN` | E0 | qm_201_braket_section_admission.md titles the bra-ket section non-canonical. Its status box says the draft does not derive continuum quan... | none in this checkout | - |
| [TFQ-0308](../nodes/TFQ-0308.md) | `OPEN` | E1 | qm_204_born_uniqueness_import_boundary.md and its claim ledger leave QM_204-C0 as a reserved band slot with stub status. The finite oblig... | [FiniteQM.lean](../../../../../../lean4/FiniteQM.lean) | - |
| [TFQ-0313](../nodes/TFQ-0313.md) | `OPEN` | E3 | qm_202_operator_algebra_shadow.md is an internal draft. The status box says it does not derive continuum quantum mechanics and mints no a... | [Z4ModuleOperatorAlgebra.lean](../../../../../../lean4/Z4ModuleOperatorAlgebra.lean): `A_additive`, `A_homogeneous`, `A_not_scalar` +19<br>[tfq-0313.py](../../../../../../dag/derivations/09_finite_hilbert/checks/tfq-0313.py)<br>[campaign_tfq-0313_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_tfq-0313_lean_replay.json)<br>[tfq-0313.md](../../../../../../dag/derivations/independent/tfq-0313.md) | - |
| [TFQ-0314](../nodes/TFQ-0314.md) | `SOURCE_RECORD` | E0 | The qm_206 cochain-lift paper file proposes a descent functor from finite cochain data to a finite-dimensional Hilbert state space and sa... | none in this checkout | - |
| [TFQ-0315](../nodes/TFQ-0315.md) | `SOURCE_RECORD` | E3 | density_matrix.rs accepts an exact density over Gaussian rationals only when it is Hermitian, positive semidefinite by an exact test, and... | [FiniteDensity.lean](../../../../../../lean4/FiniteDensity.lean)<br>[GaussianMatrixRecoveryLift.lean](../../../../../../lean4/GaussianMatrixRecoveryLift.lean): `pureDensity2Q_coherence_norm_identity`, `pureDensity2Q_hermitian`, `pureDensity2Q_idempotent` +2<br>[density_matrix.rs](../../../../../../code/rust/src/qm/campaigns/density_matrix.rs) | - |
| [TFQ-0316](../nodes/TFQ-0316.md) | `SOURCE_RECORD` | E2 | The package README in 001_from_primitive_difference_to_quantum_mechanics says the book does not derive quantum mechanics from primitive d... | [DualWitness.lean](../../../../../../lean4/DualWitness.lean): `gramBraSection_non_canonical`, `sesqNormSqList_pos_of_ne_zero`, `sesqPairList_conj_symm`<br>[FiniteDensity.lean](../../../../../../lean4/FiniteDensity.lean)<br>[qm_122_finite_hilbert_boundary_from_primitive_difference.md](../../../../../../dag/derivations/09_finite_hilbert/sources/qm_122_finite_hilbert_boundary_from_primitive_difference.md) | receipt_not_current |

