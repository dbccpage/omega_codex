import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.IwasawaBound

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDiagonalEntries
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {n : ℕ}

theorem inj (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) : Function.Injective A.mulVec := by
  intro v w h
  have h1 : A⁻¹ * A = 1 := nonsing_inv_mul A hA.isUnit
  calc v = (A⁻¹ * A) *ᵥ v := by rw [h1, one_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ v) := (mulVec_mulVec _ _ _).symm
    _ = A⁻¹ *ᵥ (A *ᵥ w) := by rw [h]
    _ = w := by rw [mulVec_mulVec, h1, one_mulVec]

theorem diag_entry (M S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : (M * S * Mᵀ) i i = star (M i) ⬝ᵥ (S *ᵥ M i) := by
  rw [star_trivial]
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem exists_unitriangular_ldl_decomposition (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, M.det ≠ 0 ∧ (∀ i j, i < j → M i j = 0) ∧ (∀ i, M i i = 1) ∧
      ∃ e : Fin n → ℝ, (∀ i, 0 < e i) ∧ M * (Aᵀ * A) * Mᵀ = diagonal e := by
  have hS : (Aᵀ * A).PosDef := by
    have := PosDef.conjTranspose_mul_self A (inj A hA)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hdiag : diagonal (LDL.diagEntries hS) = LDL.lowerInv hS * (Aᵀ * A) * (LDL.lowerInv hS)ᵀ := by
    have := LDL.diag_eq_lowerInv_conj hS
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hPdet := (isUnit_det_of_invertible (LDL.lowerInv hS)).ne_zero
  have hP0 : ∀ i j, i < j → LDL.lowerInv hS i j = 0 := fun i j h => LDL.isLowerTriangular_lowerInv hS (OrderDual.toDual_lt_toDual.2 h)
  generalize LDL.lowerInv hS = P at hdiag hPdet hP0
  generalize LDL.diagEntries hS = d0 at hdiag
  have hdg : ∀ i, P i i ≠ 0 := by
    have h := det_of_isLowerTriangular P (fun i j h => hP0 i j (OrderDual.toDual_lt_toDual.mp h))
    rw [h] at hPdet
    exact fun i => Finset.prod_ne_zero_iff.mp hPdet i (Finset.mem_univ i)
  let q : Fin n → ℝ := fun i => (P i i)⁻¹
  let M := diagonal q * P
  have hMa : ∀ i j, M i j = q i * P i j := fun i j => diagonal_mul q P i j
  have hMd : M.det ≠ 0 := by
    rw [det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hdg i)) hPdet
  have hMS : M * (Aᵀ * A) * Mᵀ = diagonal fun i => q i * d0 i * q i := by
    have : M * (Aᵀ * A) * Mᵀ = diagonal q * (P * (Aᵀ * A) * Pᵀ) * diagonal q := by
      simp only [M, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [this, ← hdiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine ⟨M, hMd, fun i j h => by rw [hMa, hP0 i j h, mul_zero], fun i => by rw [hMa]; exact inv_mul_cancel₀ (hdg i), _, ?_, hMS⟩
  intro i
  have hne : M i ≠ 0 := fun h0 => hMd (det_eq_zero_of_row_eq_zero i fun j => congrFun h0 j)
  have := hS.dotProduct_mulVec_pos hne
  rw [← diag_entry, hMS, diagonal_apply_eq] at this
  exact this

end GeneralLinearForms.Proofs₂.IwasawaDiagonalEntries
