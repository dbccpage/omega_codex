import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeTorsionQuadraticObstruction

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeTorsionQuadraticObstruction.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-full-or-basic-shim-fence.
AuthorityEffect: None. Original sha256: 22478ccff2b97ccd512cbf2c9fab0cc250e0aa8fb1ee1e861cc3e241c6102b33
-/

/-!
Theorem 29, PDF pp. 66-67, assumes separated spatial/internal contractions.
After Hodge-identifying the spatial two-form index in dimension three,
frame-valued torsion has the pointwise representation of a real 3x3 matrix,
with simultaneous orthogonal frame change M -> Q*M*Q^T.

This module uses Mathlib matrices, adjoints, traces and positivity. It proves
that the norm contraction and norm-plus-trace-squared contraction are positive,
invariant and not proportional on that representation. The Hodge/tensor
identification and passage to global torsion actions remain written bridges;
no full connection, manifold or Einstein-equation formalization is claimed.
-/
noncomputable section
open scoped Matrix
namespace GaugeTorsionQuadraticObstruction

abbrev M := Matrix (Fin 3) (Fin 3) ℝ

def normQuadratic (A : M) : ℝ := Matrix.trace (Aᴴ * A)
def alternativeQuadratic (A : M) : ℝ := normQuadratic A + (Matrix.trace A) ^ 2

theorem alternative_homogeneous (r : ℝ) (A : M) :
    alternativeQuadratic (r • A) = r ^ 2 * alternativeQuadratic A := by
  simp [alternativeQuadratic, normQuadratic, Matrix.trace_smul, smul_eq_mul]
  ring

theorem alternative_parallelogram (A B : M) :
    alternativeQuadratic (A + B) + alternativeQuadratic (A - B) =
      2 * alternativeQuadratic A + 2 * alternativeQuadratic B := by
  simp only [alternativeQuadratic, normQuadratic, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, add_mul, mul_add, sub_mul, mul_sub,
    Matrix.trace_add, Matrix.trace_sub]
  ring

theorem norm_nonnegative (A : M) : 0 ≤ normQuadratic A :=
  (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg

theorem norm_zero_iff (A : M) : normQuadratic A = 0 ↔ A = 0 :=
  Matrix.trace_conjTranspose_mul_self_eq_zero_iff

theorem norm_positive (A : M) (hA : A ≠ 0) : 0 < normQuadratic A := by
  have hn : normQuadratic A ≠ 0 := fun h => hA ((norm_zero_iff A).mp h)
  exact lt_of_le_of_ne (norm_nonnegative A) (Ne.symm hn)

theorem alternative_positive (A : M) (hA : A ≠ 0) :
    0 < alternativeQuadratic A := by
  exact lt_of_lt_of_le (norm_positive A hA)
    (le_add_of_nonneg_right (sq_nonneg (Matrix.trace A)))

theorem trace_frame_invariant (Q A : M) (hQ : Qᴴ * Q = 1) :
    Matrix.trace (Q * A * Qᴴ) = Matrix.trace A := by
  rw [Matrix.trace_mul_cycle, hQ, one_mul]

theorem norm_frame_invariant (Q A : M) (hQ : Qᴴ * Q = 1) :
    normQuadratic (Q * A * Qᴴ) = normQuadratic A := by
  have hproduct : (Q * A * Qᴴ)ᴴ * (Q * A * Qᴴ) = Q * (Aᴴ * A) * Qᴴ := by
    calc
      _ = Q * Aᴴ * (Qᴴ * Q) * A * Qᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = _ := by rw [hQ]; simp only [mul_one, Matrix.mul_assoc]
  unfold normQuadratic
  rw [hproduct, trace_frame_invariant Q (Aᴴ * A) hQ]

theorem alternative_frame_invariant (Q A : M) (hQ : Qᴴ * Q = 1) :
    alternativeQuadratic (Q * A * Qᴴ) = alternativeQuadratic A := by
  unfold alternativeQuadratic
  rw [norm_frame_invariant Q A hQ, trace_frame_invariant Q A hQ]

theorem alternative_not_proportional :
    ¬ ∃ c : ℝ, ∀ A : M, alternativeQuadratic A = c * normQuadratic A := by
  rintro ⟨c, hc⟩
  have hI := hc 1
  have hP := hc !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  norm_num [alternativeQuadratic, normQuadratic, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ] at hI hP
  linarith

end GaugeTorsionQuadraticObstruction

#print axioms GaugeTorsionQuadraticObstruction.norm_positive
#print axioms GaugeTorsionQuadraticObstruction.alternative_homogeneous
#print axioms GaugeTorsionQuadraticObstruction.alternative_parallelogram
#print axioms GaugeTorsionQuadraticObstruction.alternative_positive
#print axioms GaugeTorsionQuadraticObstruction.trace_frame_invariant
#print axioms GaugeTorsionQuadraticObstruction.norm_frame_invariant
#print axioms GaugeTorsionQuadraticObstruction.alternative_frame_invariant
#print axioms GaugeTorsionQuadraticObstruction.alternative_not_proportional
