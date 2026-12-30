import Gln.ForMathlib.LinearAlgebra.Spectrum.Semisimple
import Gln.ForMathlib.LinearAlgebra.Nilpotent.MatrixExponential
import Gln.ForMathlib.LinearAlgebra.PositiveForm.IntegralVectors
import Gln.ForMathlib.LinearAlgebra.Spectrum.Diagonalizable
import Gln.ForMathlib.LinearAlgebra.PositiveForm.Basic

open Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q T T' M : Matrix ι ι ℝ} {a : ℝ} {v : ι → ℝ}

omit [DecidableEq ι] in
theorem PosDef.eq_zero_of_dotProduct_mulVec_self_eq_zero (hQ : Q.PosDef) (zero : v ⬝ᵥ Q *ᵥ v = 0) :
    v = 0 := by
  by_contra ne
  exact (hQ.dotProduct_mulVec_pos ne).ne' zero

omit [DecidableEq ι] in
theorem mulVec_dotProduct_mulVec (T Q : Matrix ι ι ℝ) (v w : ι → ℝ) :
    T *ᵥ v ⬝ᵥ Q *ᵥ w = v ⬝ᵥ (Tᵀ * Q) *ᵥ w := by
  rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

theorem exp_mulVec_of_mulVec_eq_smul (hv : M *ᵥ v = a • v) :
    NormedSpace.exp M *ᵥ v = Real.exp a • v := by
  rw [exp_mulVec_eq_smul hv, Real.exp_eq_exp_ℝ]

theorem IsDiagonalizable.trace_mul_self_le (hT : T.IsDiagonalizable) {μ : ℝ}
    (h : ∀ a ∈ spectrum ℝ T, |a| ≤ μ) : (T * T).trace ≤ Fintype.card ι * μ ^ 2 := by
  obtain ⟨P, ν, rfl⟩ := hT.exists_eq_conjDiagonal
  rw [← sq, ← map_pow, trace_conjDiagonal, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ ↦
    sq_le_sq.2 ((h (ν i) (by simp)).trans (le_abs_self μ))

namespace PosDef

variable (hQ : Q.PosDef) (selfAdjoint : Tᵀ * Q = Q * T)
include hQ selfAdjoint

theorem exists_orthonormal_eq_conjDiagonal :
    ∃ (P : GL ι ℝ) (μ : ι → ℝ), T = conjDiagonal P μ ∧ star P.1 * Q * P.1 = 1 := by
  have symmetric : (Q * T).IsHermitian := by
    rwa [IsHermitian, conjTranspose_mul, hQ.isHermitian.eq]
  obtain ⟨_, μ, ⟨S, rfl⟩, rfl, eq⟩ := hQ.exists_simultaneous_diagonalization symmetric
  refine ⟨S⁻¹, μ, hQ.isUnit.mul_left_cancel ?_, ?_⟩
  · simpa [conjDiagonal_apply, mul_assoc, -coe_units_inv] using eq
  · simp [← mul_assoc, ← star_mul, -coe_units_inv]

theorem isDiagonalizable : T.IsDiagonalizable := by
  obtain ⟨P, μ, rfl, -⟩ := hQ.exists_orthonormal_eq_conjDiagonal selfAdjoint
  exact isDiagonalizable_conjDiagonal P μ

theorem forall_form_le_iff {C : ℝ} :
    (∀ v, v ⬝ᵥ (Q * T) *ᵥ v ≤ C * (v ⬝ᵥ Q *ᵥ v)) ↔ ∀ a ∈ spectrum ℝ T, a ≤ C := by
  obtain ⟨P, μ, rfl, orthonormal : P.1ᵀ * Q * P.1 = 1⟩ :=
    hQ.exists_orthonormal_eq_conjDiagonal selfAdjoint
  have form (u w : ι → ℝ) : P.1 *ᵥ u ⬝ᵥ Q *ᵥ P.1 *ᵥ w = u ⬝ᵥ w := by
    rw [mulVec_dotProduct_mulVec, mulVec_mulVec, orthonormal, one_mulVec]
  have acts (w : ι → ℝ) :
      (Q * conjDiagonal P μ) *ᵥ P.1 *ᵥ w = Q *ᵥ P.1 *ᵥ diagonal μ *ᵥ w := by
    simp [conjDiagonal_apply, mul_assoc, -coe_units_inv]
  rw [(mulVec_surjective_iff_isUnit.2 P.isUnit).forall]
  simp only [acts, form, spectrum_conjDiagonal, Set.forall_mem_range]
  refine ⟨fun le i ↦ by simpa using le (Pi.single i 1), fun le w ↦ ?_⟩
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [mul_left_comm (w i)] using mul_le_mul_of_nonneg_right (le i) (mul_self_nonneg (w i))

end PosDef

end Matrix
