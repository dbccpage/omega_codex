import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.ThetaPairingDefs

open Complex Matrix

namespace MumfordTateTateForms

variable {g n : ℕ}

section
variable {S : Type} [NormedCommRing S] {a b : Type} [Fintype a] [Fintype b]
theorem sum_norm_row_le_nm (X : Matrix a b S) (i : a) : ∑ j, ‖X i j‖ ≤ nm X :=
  Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖)
    (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
theorem matrixNorm_neg (X : Matrix a b S) : nm (-X) = nm X := by
  simp [nm]
end
theorem matrix_inv_map_fieldHom {K L : Type} [Field K] [Field L] (f : K →+* L) (T : Mat K n) :
    (T⁻¹).map f = (T.map f)⁻¹ := by
  by_cases h : IsUnit T.det
  · symm
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ h, Matrix.map_one _ f.map_zero f.map_one]
  · have hd : (T.map f).det = f T.det := (RingHom.map_det f T).symm
    have h' : ¬ IsUnit (T.map f).det := by
      rw [hd]
      simpa [isUnit_iff_ne_zero] using h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h']
    ext i j
    simp
section
variable {S : Type} [NormedCommRing S]
theorem matrixNorm_submatrix_equiv {a a' b b' : Type} [Fintype a] [Fintype a'] [Fintype b] [Fintype b']
    (M : Matrix a b S) (e₁ : a' ≃ a) (e₂ : b' ≃ b) : nm (M.submatrix e₁ e₂) = nm M := by
  unfold nm
  simp only [submatrix_apply]
  refine Fintype.sum_equiv e₁ _ _ fun i => ?_
  exact Fintype.sum_equiv e₂ _ _ fun j => rfl
theorem matrixNorm_fromBlocks {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    (A : Matrix a c S) (B : Matrix a e S) (C : Matrix b c S) (D : Matrix b e S) :
    nm (fromBlocks A B C D) = nm A + nm B + nm C + nm D := by
  unfold nm
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Finset.sum_add_distrib]
  ring
theorem matrixNorm_symplecticForm_mul (M : Mat S (g + g)) : nm (StandardAlternatingMatrix₂ S g * M) = nm M := by
  have hM : M = (M.submatrix finSumFinEquiv finSumFinEquiv).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm := by
    simp [submatrix_submatrix]
  rw [hM, StandardAlternatingMatrix₂, reindex_apply, submatrix_mul_equiv, matrixNorm_submatrix_equiv, matrixNorm_submatrix_equiv,
    ← fromBlocks_toBlocks (M.submatrix finSumFinEquiv finSumFinEquiv), fromBlocks_multiply,
    matrixNorm_fromBlocks, matrixNorm_fromBlocks]
  simp only [zero_mul, one_mul, zero_add, add_zero, neg_mul, matrixNorm_neg, mul_zero]
  ring
theorem matrixNorm_mul_symplecticForm (M : Mat S (g + g)) : nm (M * StandardAlternatingMatrix₂ S g) = nm M := by
  have hM : M = (M.submatrix finSumFinEquiv finSumFinEquiv).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm := by
    simp [submatrix_submatrix]
  rw [hM, StandardAlternatingMatrix₂, reindex_apply, submatrix_mul_equiv, matrixNorm_submatrix_equiv, matrixNorm_submatrix_equiv,
    ← fromBlocks_toBlocks (M.submatrix finSumFinEquiv finSumFinEquiv), fromBlocks_multiply,
    matrixNorm_fromBlocks, matrixNorm_fromBlocks]
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg, matrixNorm_neg]
  ring
end

end MumfordTateTateForms
