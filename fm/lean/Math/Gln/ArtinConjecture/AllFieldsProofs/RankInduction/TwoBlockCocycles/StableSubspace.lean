import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.LowerSpan
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ : Type} [Field k] [Group Γ] (X : Γ →* MatrixVectorAlgebra n k)
variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
  (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y)
include hγ hind hspan

theorem gen_P (W : Submodule k (Mat n k)) (hW : ∀ g, ∀ Y ∈ W, Up (X g) * Y * Up (X g⁻¹) ∈ W)
    (hWP : ∀ Y ∈ W, IsUpperOffBlock C.edge Y) (hc : Matrix.single (E0 C) (E1 C) 1 ∈ W) {Y : Mat n k} (hY : IsUpperOffBlock C.edge Y) : Y ∈ W := by
  classical
  have hE0 : (E0 C).1 = C.edge := rfl
  have hE1 : (E1 C).1 = C.edge + 1 := rfl
  have ext1 : ∀ Z ∈ W, ∀ i l, Z i l ≠ 0 → Matrix.single i l 1 ∈ W := by
    intro Z hZ i l hne
    have hil : i.1 ≤ C.edge ∧ C.edge < l.1 := by by_contra h; exact hne (hWP Z hZ i l h)
    refine single_mem_of_stable (fun a b => (X γ).y b b / (X γ).y a a) W (fun Z' hZ' => ?_)
      (Finset.univ.filter fun p => p.1 ≠ p.2) (fun p hp q hq hpq => ratio_inj X γ hind
        (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 hpq) Z hZ (fun a b hab => ?_) i l ?_ hne
    · rw [← conj_γ_Up X γ hγ hind]; exact hW γ⁻¹ Z' hZ'
    · apply hWP Z hZ a b; intro h; apply hab; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      intro h'; rw [h'] at h; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]; intro h'; rw [h'] at hil; omega
  have hrow : ∀ l : Fin (n + 1), C.edge < l.1 → Matrix.single (E0 C) l 1 ∈ W := by
    intro l hl
    obtain ⟨g, hg⟩ := exists_entry_inv X hspan (E1 C) l
    refine ext1 _ (hW g _ hc) (E0 C) l ?_
    rw [conj_single_apply, Up_diag, Up_apply, if_pos (by simp only [Fin.le_def]; omega)]
    exact mul_ne_zero (diag_ne_zero X _ _) hg
  have hall : ∀ i l : Fin (n + 1), i.1 ≤ C.edge → C.edge < l.1 → Matrix.single i l 1 ∈ W := by
    intro i l hi hl
    obtain ⟨g, hg⟩ := exists_entry X hspan i (E0 C)
    refine ext1 _ (hW g _ (hrow l hl)) i l ?_
    rw [conj_single_apply, Up_diag, Up_apply, if_pos (by simp only [Fin.le_def]; omega)]
    exact mul_ne_zero hg (diag_ne_zero X _ _)
  rw [eq_sum_single_P hY]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hall _ _ r.2.1 r.2.2)

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
