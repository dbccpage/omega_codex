import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.Unramified
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis

theorem Jm_zero_row_apply (n : ℕ) (j : Fin (2 * n + 1)) : DegenerateAlternatingMatrix n 0 j = 0 := by
  simp only [DegenerateAlternatingMatrix, Matrix.of_apply, Fin.val_zero, zero_add]
  rw [if_neg (by omega)]

theorem Jm_zero_col_apply (n : ℕ) (i : Fin (2 * n + 1)) : DegenerateAlternatingMatrix n i 0 = 0 := by
  simp only [DegenerateAlternatingMatrix, Matrix.of_apply, Fin.val_zero, add_zero]
  rw [if_neg (by omega)]

def eP (n : ℕ) : Fin n ⊕ Fin n → Fin (2 * n) := fun x => match x with
  | Sum.inl i => ⟨2 * n - 1 - i.val, by omega⟩
  | Sum.inr i => ⟨i.val, by omega⟩

theorem eP_injective (n : ℕ) : Function.Injective (eP n) := by
  intro x y h
  rcases x with i | i <;> rcases y with j | j <;> simp only [eP, Fin.mk.injEq] at h
  · congr 1; ext; omega
  · omega
  · omega
  · congr 1; ext; omega

def ePe (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  Equiv.ofBijective (eP n) ((Fintype.bijective_iff_injective_and_card _).2 ⟨eP_injective n, by simp; ring⟩)

theorem J_eq (n : ℕ) : ((DegenerateAlternatingMatrix n).submatrix Fin.succ Fin.succ).submatrix (ePe n) (ePe n) = Matrix.J (Fin n) ℂ := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [ePe, Equiv.ofBijective_apply, eP, Matrix.submatrix_apply, DegenerateAlternatingMatrix, Matrix.of_apply, Fin.val_succ,
      Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, Fin.lt_def]
  · rw [if_neg (by omega)]
  · by_cases h : i = j
    · subst h; rw [if_pos (by omega), if_neg (by omega), if_pos rfl]
    · rw [if_neg (by intro h'; apply h; ext; omega), if_neg h, neg_zero]
  · by_cases h : i = j
    · subst h; rw [if_pos (by omega), if_pos (by omega), if_pos rfl]
    · rw [if_neg (by intro h'; apply h; ext; omega), if_neg h]
  · rw [if_neg (by omega)]

theorem symp_det (n : ℕ) (G : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (hS : Gᵀ * DegenerateAlternatingMatrix n * G = DegenerateAlternatingMatrix n)
    (hcol : G *ᵥ Pi.single 0 1 = Pi.single 0 1) : G.det = 1 := by
  have hc : ∀ i, G i 0 = if i = 0 then 1 else 0 := fun i => by
    have := congrFun hcol i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hdet : G.det = (G.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [hc, Fin.succ_ne_zero, if_false, if_true, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  have hS' : (G.submatrix Fin.succ Fin.succ)ᵀ * (DegenerateAlternatingMatrix n).submatrix Fin.succ Fin.succ * G.submatrix Fin.succ Fin.succ =
      (DegenerateAlternatingMatrix n).submatrix Fin.succ Fin.succ := by
    ext a b
    have := congrFun (congrFun hS a.succ) b.succ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply] at this ⊢
    rw [Fin.sum_univ_succ] at this
    simp only [Fin.sum_univ_succ, Jm_zero_row_apply, Jm_zero_col_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      zero_add] at this
    exact this
  have hmem : (G.submatrix Fin.succ Fin.succ).submatrix (ePe n) (ePe n) ∈ Matrix.symplecticGroup (Fin n) ℂ := by
    rw [SymplecticGroup.mem_iff', ← J_eq, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hS']
  rw [hdet, ← Matrix.det_submatrix_equiv_self (ePe n), SymplecticGroup.det_eq_one hmem]

theorem grpDet : GrpDet := by
  intro n sp x
  obtain ⟨g, hg⟩ := x
  have h : if sp then g.val.det = 1 else g.valᵀ * DegenerateAlternatingMatrix n * g.val = DegenerateAlternatingMatrix n ∧ g.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := hg
  by_cases hsp : sp
  · rw [if_pos hsp] at h; exact h
  · rw [if_neg hsp] at h; exact symp_det n g.val h.1 h.2

end ArtinGaloisProofs.SystemCentralCharacter
