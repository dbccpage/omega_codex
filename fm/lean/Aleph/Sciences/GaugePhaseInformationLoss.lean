import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugePhaseInformationLoss

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugePhaseInformationLoss.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: aad90af6618b287736869d3a68e4678f05bc8037209a1e43441440881d9bc91c
-/

/-!
The phase/entropy inference on PDF pp. 77-78 must distinguish quotienting
global phase from tracing out a tensor factor. This module uses Mathlib's
actual complex unit circle and rank-one matrices. It does not define a new
partial-trace implementation or claim to formalize the Hopf bundle itself.

For every complex vector, multiplying by any circle phase leaves its outer
product unchanged. Normalized vectors give Hermitian, trace-one idempotents;
finite normalized averages over global phases leave that same matrix intact.
The quantum interpretation and extension from finite mixtures to a continuous
phase integral remain written bridges, not additional formal declarations.
-/
noncomputable section
open scoped Matrix
namespace GaugePhaseInformationLoss

variable {ι : Type*}

theorem circle_outer_invariant (z : Circle) (v : ι → ℂ) :
    Matrix.vecMulVec ((z : ℂ) • v) (star ((z : ℂ) • v)) =
      Matrix.vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    star_mul]
  calc
    _ = ((z : ℂ) * star (z : ℂ)) * (v i * star (v j)) := by ring
    _ = _ := by simp [Complex.mul_conj, Circle.normSq_coe]

theorem outer_hermitian (v : ι → ℂ) :
    (Matrix.vecMulVec v (star v))ᴴ = Matrix.vecMulVec v (star v) := by
  simp

theorem normalized_outer_idempotent [Fintype ι] (v : ι → ℂ)
    (hnorm : star v ⬝ᵥ v = 1) :
    Matrix.vecMulVec v (star v) * Matrix.vecMulVec v (star v) =
      Matrix.vecMulVec v (star v) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, hnorm, one_smul]

theorem normalized_outer_trace [Fintype ι] (v : ι → ℂ)
    (hnorm : star v ⬝ᵥ v = 1) :
    Matrix.trace (Matrix.vecMulVec v (star v)) = 1 := by
  rw [Matrix.trace_vecMulVec, dotProduct_comm]
  exact hnorm

theorem finite_phase_average {κ : Type*} (s : Finset κ) (w : κ → ℝ)
    (hw : ∑ k ∈ s, w k = 1) (z : κ → Circle) (v : ι → ℂ) :
    ∑ k ∈ s, w k • Matrix.vecMulVec ((z k : ℂ) • v) (star ((z k : ℂ) • v)) =
      Matrix.vecMulVec v (star v) := by
  simp_rw [circle_outer_invariant]
  rw [← Finset.sum_smul, hw, one_smul]

end GaugePhaseInformationLoss

#print axioms GaugePhaseInformationLoss.circle_outer_invariant
#print axioms GaugePhaseInformationLoss.outer_hermitian
#print axioms GaugePhaseInformationLoss.normalized_outer_idempotent
#print axioms GaugePhaseInformationLoss.normalized_outer_trace
#print axioms GaugePhaseInformationLoss.finite_phase_average
