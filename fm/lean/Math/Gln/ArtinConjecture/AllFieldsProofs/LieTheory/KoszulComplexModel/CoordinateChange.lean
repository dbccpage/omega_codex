import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.CoordinateChangeDefs
set_option autoImplicit false
noncomputable section
open scoped Matrix Kronecker
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosC

namespace ArtinAllFieldsLemmas.KoszulCoordinateChangeAssembly

theorem minorMatrix_one {ι : Type} [LinearOrder ι] : MinorMatrix₂ (1 : Matrix ι ι ℂ) = 1 := by
  ext S T
  simp only [MinorMatrix₂, Matrix.of_apply]
  split_ifs with h
  · by_cases e : S = T
    · subst e
      rw [Matrix.submatrix_one _ (S.orderEmbOfFin rfl).injective, Matrix.det_one, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne e]
      obtain ⟨x, hxS, hxT⟩ : ∃ x ∈ S, x ∉ T := by
        by_contra hh
        push Not at hh
        exact e (Finset.eq_of_subset_of_card_le hh h.le)
      obtain ⟨i, hi⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hxS
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      rw [Matrix.submatrix_apply, Matrix.one_apply_ne]
      intro hij
      exact hxT (hi ▸ hij ▸ T.orderEmbOfFin_mem h j)
  · rw [Matrix.one_apply_ne]
    intro e
    exact h (e ▸ rfl)

theorem lam_eq {ι : Type} [LinearOrder ι] (A : Matrix ι ι ℂ) : UnitaryBaseChange.Lam A = MinorMatrix₂ A := rfl

theorem koszulCoordinateChange_of (hM : LamMul) (hD : KoszulDifferentialChangeBasis) : KoszulCoordinateChange := by
  intro κ κ' δ _ _ _ _ _ _ Pn Pm h1 h2 F
  refine ⟨?_, ?_, ?_, hD κ κ' δ Pn Pm h1 h2 F, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, ← hM, ← Matrix.transpose_mul, h1, Matrix.transpose_one, minorMatrix_one,
      one_mul, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, ← hM, ← Matrix.transpose_mul, h2, Matrix.transpose_one, minorMatrix_one,
      one_mul, Matrix.one_kronecker_one]
  · intro S T h
    simp only [MinorMatrix₂, Matrix.of_apply]
    exact dif_neg fun e => h e.symm
  · intro D' M
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, lam_eq, lam_eq, ← hM, ← hM, one_mul, mul_one]
    congr 2
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.mul_assoc, h1, Matrix.mul_one]

end ArtinAllFieldsLemmas.KoszulCoordinateChangeAssembly

theorem ArtinAllFieldsProofs.P3_11.koszulChangeReduction_holds : ArtinAllFieldsProofs.P3_11.KoszulChangeReduction := by
  unfold ArtinAllFieldsProofs.P3_11.KoszulChangeReduction
  exact ArtinAllFieldsLemmas.KoszulCoordinateChangeAssembly.koszulCoordinateChange_of
