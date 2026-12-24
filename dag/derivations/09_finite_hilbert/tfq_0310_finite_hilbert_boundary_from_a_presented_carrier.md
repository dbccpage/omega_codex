# [TFQ-0310] Finite Hilbert boundary from a presented carrier

> **Stage**: `FINITE_HILBERT` | **Status**: `SOURCE_RECORD`  
> **UUID**: `4464a24c-50b8-59df-817c-e4b35e1f2ae2`  
> **Parent Derivation**: [TFQ-0309](tfq_0309_ingredient_ladder_stops_before_the_imported_ceiling.md)

---

## 1. Abstract & Formal Statement

qm_122_finite_hilbert_boundary_from_primitive_difference.md starts from a finite list of report labels. Hilbert space is not part of that picture. Complex amplitudes, inner products, and continuous time count as smuggling unless listed as extra assumptions. The finite obligation is the walk's fence, quoted by the claim ledger as QM-122-C0: the paper does not derive quantum mechanics, Hilbert space, uniqueness of the Born square, tensor uniqueness, channels, or continuous time. A reversible report update extends to an isometry of the admitted finite module, and the paper says that is not a Hilbert-space unitary.

### Governing Obligation
Keep the finite report walk inside its fence and list every Hilbert ingredient that is still extra.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `unit phases: assumption`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Elaboration not rebuilt here. The ledger and the Lean headers disagree on the proof status.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Formalization
- [`fm/lean/Sciences/Physics/Quantum/FiniteHilbertBoundary.lean::HilbertWalk.FiniteHilbertBoundary.row_monomial_intensity_descent`](../../../fm/lean/Sciences/Physics/Quantum/FiniteHilbertBoundary.lean)
- [`fm/lean/Sciences/Physics/Quantum/FiniteHilbertBoundary.lean::HilbertWalk.FiniteHilbertBoundary.row_two_nonzero_cross_term_obstruction`](../../../fm/lean/Sciences/Physics/Quantum/FiniteHilbertBoundary.lean)
- [`fm/lean/Sciences/Physics/Quantum/FiniteHilbertBoundary.lean::HilbertWalk.FiniteHilbertBoundary.dim3_projective_readout_non_descent`](../../../fm/lean/Sciences/Physics/Quantum/FiniteHilbertBoundary.lean)
- [`fm/lean/Derivations/Studies/GaussianMatrixRecoveryLift.lean::GaussianMatrixRecoveryLift.toGaussRat_add`](../../../fm/lean/Derivations/Studies/GaussianMatrixRecoveryLift.lean)
- [`fm/lean/Derivations/Studies/GaussianMatrixRecoveryLift.lean::GaussianMatrixRecoveryLift.toGaussRat_mul`](../../../fm/lean/Derivations/Studies/GaussianMatrixRecoveryLift.lean)
- [`fm/lean/Derivations/Studies/GaussianMatrixRecoveryLift.lean::GaussianMatrixRecoveryLift.toGaussRat_conj`](../../../fm/lean/Derivations/Studies/GaussianMatrixRecoveryLift.lean)
- [`fm/lean/Derivations/Studies/GaussianMatrixRecoveryLift.lean::GaussianMatrixRecoveryLift.toGaussRat_normSq`](../../../fm/lean/Derivations/Studies/GaussianMatrixRecoveryLift.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `absent: no local rust twin located for external:sha256:a2c0d7450948662c89ffb80f0ebcfa02f1f013179a207d3d24db3421e81e84c6`
- `absent: no local rust twin located for external:sha256:904a09d9ca4b18f97838457416046361842e537e895afce0374f8b6c670a1ef1`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0311](tfq_0311_ordinary_matrix_algebra_over_c_is_not_recovered.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001`, `F001.S000`, `F001.S000:001_from_primitive_difference_to_quantum_mechanics`
- **Primary Source Paths**:
  - `external:sha256:ddbf8bad986fa5587b534c0f96f2c4ff370f95cb696c6245df0526d4bad32351`
  - `external:sha256:3429888abb5e68b4f86f2bd9efe085b8dcdc981179166df315b7b6acf23de0b6`
  - `external:sha256:aa96a8bb76ae8bc4e83571f57783f369b645332421db0e1fdd8a7d9cf333aac9`
