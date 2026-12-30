import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.UpperSpan
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ : Type} [Field k] [Group Γ] (X : Γ →* MatrixVectorAlgebra n k)

theorem isLowerOffBlock_single {i l : Fin (n + 1)} (h : C.edge < i.1 ∧ l.1 ≤ C.edge) : IsLowerOffBlock C.edge (Matrix.single i l (1 : k)) :=
  fun a b hab => by
    rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; exact hab h

theorem b'_corner (g : Γ) : b' C X g (E1 C) (E0 C) = (sg C : k) * ((X g).y (E1 C) (E1 C) * (X g⁻¹).y (E1 C) (E0 C)) := by
  rw [b', Matrix.smul_apply, Lo_mul_M_row _ (isLowerOffBlock_lowerOffBlockPart _), smul_eq_mul]
  simp [lowerOffBlockPart, j0]

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
include hγ hind

theorem single_mem_lowerCocycleSpan {Y : Mat n k} (hY : Y ∈ SecondCocycleSpan C X) (hM : IsLowerOffBlock C.edge Y) {i l : Fin (n + 1)} (hne : Y i l ≠ 0) :
    Matrix.single i l 1 ∈ SecondCocycleSpan C X := by
  classical
  have hil : C.edge < i.1 ∧ l.1 ≤ C.edge := by by_contra h; exact hne (hM i l h)
  refine single_mem_of_stable (fun a b => (X γ).y b b / (X γ).y a a) (SecondCocycleSpan C X) (fun Z hZ => ?_)
    (Finset.univ.filter fun p => p.1 ≠ p.2) (fun p hp q hq hpq => ratio_inj X γ hind
      (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 hpq) Y hY (fun a b hab => ?_) i l ?_ hne
  · rw [← conj_γ_Lo X γ hγ hind]; exact conj_mem_WM X γ⁻¹ hZ
  · apply hM a b; intro h; apply hab; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    intro h'; rw [h'] at h; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]; intro h'; rw [h'] at hil; omega

theorem corner_mem_lowerCocycleSpan (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y) :
    Matrix.single (E1 C) (E0 C) 1 ∈ SecondCocycleSpan C X := by
  obtain ⟨g, hg⟩ := exists_entry_inv X hspan (E1 C) (E0 C)
  refine single_mem_lowerCocycleSpan X γ hγ hind (Submodule.subset_span ⟨g, rfl⟩) (isLowerOffBlock_lowerCocycle X g) ?_
  rw [b'_corner]
  refine mul_ne_zero ?_ (mul_ne_zero (diag_ne_zero X _ _) hg)
  unfold sg; split_ifs <;> simp

theorem mem_lowerCocycleSpan_of_isLowerOffBlock (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y)
    {Y : Mat n k} (hY : IsLowerOffBlock C.edge Y) : Y ∈ SecondCocycleSpan C X := by
  have hc := corner_mem_lowerCocycleSpan (C := C) X γ hγ hind hspan
  have hE0 : (E0 C).1 = C.edge := rfl
  have hE1 : (E1 C).1 = C.edge + 1 := rfl
  have hcol : ∀ l : Fin (n + 1), C.edge < l.1 → Matrix.single l (E0 C) 1 ∈ SecondCocycleSpan C X := by
    intro l hl
    obtain ⟨g, hg⟩ := exists_entry X hspan l (E1 C)
    have hZ := conj_mem_WM X g hc
    refine single_mem_lowerCocycleSpan X γ hγ hind hZ (isLowerOffBlock_mul_lower _ (isLowerOffBlock_lower_mul _ (isLowerOffBlock_single (by omega)))) ?_
    rw [conj_single_apply, Lo_diag, Lo_apply, if_pos (by simp only [Fin.le_def]; omega)]
    exact mul_ne_zero hg (diag_ne_zero X _ _)
  have hall : ∀ l i : Fin (n + 1), C.edge < l.1 → i.1 ≤ C.edge → Matrix.single l i 1 ∈ SecondCocycleSpan C X := by
    intro l i hl hi
    obtain ⟨g, hg⟩ := exists_entry_inv X hspan (E0 C) i
    have hZ := conj_mem_WM X g (hcol l hl)
    refine single_mem_lowerCocycleSpan X γ hγ hind hZ (isLowerOffBlock_mul_lower _ (isLowerOffBlock_lower_mul _ (isLowerOffBlock_single (by omega)))) ?_
    rw [conj_single_apply, Lo_diag, Lo_apply, if_pos (by simp only [Fin.le_def]; omega)]
    exact mul_ne_zero (diag_ne_zero X _ _) hg
  rw [eq_sum_single_M hY]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hall _ _ r.2.2 r.2.1)

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
