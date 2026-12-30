import Gln.ForMathlib.Elimination.Specialization.TranscendenceBasis
import Gln.ForMathlib.LinearAlgebra.SmallEntries.Span
import Gln.ForMathlib.LinearAlgebra.Spectrum.MinimalDegree
import Gln.ForMathlib.LinearAlgebra.Denominator.Projector

namespace Matrix.PosDef

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Q a b : Matrix ι ι ℝ} (hQ : Q.PosDef)
include hQ

variable (adjoint : aᵀ * Q = Q * b)
include adjoint

theorem form_mulVec_le_trace_mul (x : ι → ℝ) :
    (a *ᵥ x) ⬝ᵥ Q *ᵥ (a *ᵥ x) ≤ (a * b).trace * (x ⬝ᵥ Q *ᵥ x) := by
  have := hQ.isUnit.invertible
  have trace_eq : (a * b).trace = (Q⁻¹ * (aᵀ * Q * a)).trace := by
    rw [adjoint, mul_assoc, inv_mul_cancel_left_of_invertible, trace_mul_comm]
  rw [trace_eq, ← dotProduct_transpose_mul_mul_mulVec]
  exact hQ.dotProduct_mulVec_le_trace_mul (hQ.posSemidef.conjTranspose_mul_mul_same a) x

theorem trace_mul_adjoint_pos (ne : a ≠ 0) : 0 < (a * b).trace := by
  obtain ⟨x, moves⟩ : ∃ x, a *ᵥ x ≠ 0 := by simpa [ext_iff_mulVec] using ne
  exact pos_of_mul_pos_left
    ((hQ.dotProduct_mulVec_pos moves).trans_le (hQ.form_mulVec_le_trace_mul adjoint x))
    (hQ.posSemidef.dotProduct_mulVec_nonneg x)

theorem trace_mul_nonneg : 0 ≤ (a * b).trace :=
  (eq_or_ne a 0).elim (by simp [·]) fun ne ↦ (hQ.trace_mul_adjoint_pos adjoint ne).le

omit adjoint in
theorem trace_one_sub_mem_Ioc_of_isometry {T} (isometry : Tᵀ * Q * T = Q) (ne : T ≠ 1) :
    (1 - T).trace ∈ Set.Ioc 0 (2 * Fintype.card ι : ℝ) := by
  have := hQ.isUnit.invertible
  have adjoint (a) : aᵀ * Q = Q * (Q⁻¹ * (aᵀ * Q)) := by simp
  have norm_eq {S} (hS : Sᵀ * Q * S = Q) :
      ((1 - S) * (Q⁻¹ * ((1 - S)ᵀ * Q))).trace = 2 * (1 - S).trace := by
    simp [mul_sub, sub_mul, trace_mul_comm S, mul_assoc Q⁻¹, hS, trace_mul_comm Q⁻¹]
    ring
  have pos : 0 < 2 * (1 - T).trace :=
    norm_eq isometry ▸ hQ.trace_mul_adjoint_pos (adjoint _) (sub_ne_zero.2 ne.symm)
  have nonneg : 0 ≤ 2 * (1 - -T).trace :=
    norm_eq (S := -T) (by simpa) ▸ hQ.trace_mul_nonneg (adjoint _)
  simp only [trace_sub, trace_one, trace_neg] at *
  exact ⟨by linarith, by linarith⟩

end Matrix.PosDef
