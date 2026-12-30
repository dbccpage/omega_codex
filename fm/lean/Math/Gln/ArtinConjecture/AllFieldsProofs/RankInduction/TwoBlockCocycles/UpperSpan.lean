import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.StableSpans
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ : Type} [Field k] [Group Γ] (X : Γ →* MatrixVectorAlgebra n k)

theorem exists_entry (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y) (i l : Fin (n + 1)) :
    ∃ g, (X g).y i l ≠ 0 := by
  by_contra hall
  push Not at hall
  let φ : MatrixVectorAlgebra n k →ₗ[k] k := { toFun := fun b => b.y i l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨b, hb, hby⟩ := hspan (Matrix.single i l 1)
  have hle : Submodule.span k (Set.range X) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hall g)
  have h0 : φ b = 0 := hle hb
  have : b.y i l = 1 := by rw [hby]; simp
  exact one_ne_zero (this.symm.trans h0)

theorem exists_entry_inv (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y) (i l : Fin (n + 1)) :
    ∃ g, (X g⁻¹).y i l ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_entry X hspan i l
  exact ⟨g⁻¹, by rwa [inv_inv]⟩

theorem conj_single_apply (U U' : Mat n k) (i j a b : Fin (n + 1)) :
    (U * (Matrix.single i j (1 : k) : Mat n k) * U') a b = U a i * U' j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Matrix.mul_apply, Matrix.single_apply]
  · intro x _ hx; simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hx]
  · simp

theorem isUpperOffBlock_single {i l : Fin (n + 1)} (h : i.1 ≤ C.edge ∧ C.edge < l.1) : IsUpperOffBlock C.edge (Matrix.single i l (1 : k)) :=
  fun a b hab => by
    rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; exact hab h

theorem a'_corner (h : Γ) : a' C X h (E0 C) (E1 C) = (sg C : k) * ((X h).y (E0 C) (E1 C) * (X h⁻¹).y (E1 C) (E1 C)) := by
  rw [a', Matrix.smul_apply, P_mul_Up_col (isUpperOffBlock_upperOffBlockPart _), smul_eq_mul]
  simp [upperOffBlockPart, j0]

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
include hγ hind

theorem single_mem_WP {Y : Mat n k} (hY : Y ∈ UpperCocycleSpan C X) (hP : IsUpperOffBlock C.edge Y) {i l : Fin (n + 1)} (hne : Y i l ≠ 0) :
    Matrix.single i l 1 ∈ UpperCocycleSpan C X := by
  classical
  have hil : i.1 ≤ C.edge ∧ C.edge < l.1 := by by_contra h; exact hne (hP i l h)
  refine single_mem_of_stable (fun a b => (X γ).y b b / (X γ).y a a) (UpperCocycleSpan C X) (fun Z hZ => ?_)
    (Finset.univ.filter fun p => p.1 ≠ p.2) (fun p hp q hq hpq => ratio_inj X γ hind
      (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 hpq) Y hY (fun a b hab => ?_) i l ?_ hne
  · rw [← conj_γ_Up X γ hγ hind]; exact WP_stable X γ⁻¹ hZ
  · apply hP a b; intro h; apply hab; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    intro h'; rw [h'] at h; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]; intro h'; rw [h'] at hil; omega

theorem corner_mem_WP (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y) :
    Matrix.single (E0 C) (E1 C) 1 ∈ UpperCocycleSpan C X := by
  obtain ⟨h, hh⟩ := exists_entry X hspan (E0 C) (E1 C)
  refine single_mem_WP X γ hγ hind (Submodule.subset_span ⟨h, rfl⟩) (isUpperOffBlock_upperCocycle X h) ?_
  rw [a'_corner]
  refine mul_ne_zero ?_ (mul_ne_zero hh (diag_ne_zero X _ _))
  unfold sg; split_ifs <;> simp

theorem mem_upperCocycleSpan_of_isUpperOffBlock (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y)
    {Y : Mat n k} (hY : IsUpperOffBlock C.edge Y) : Y ∈ UpperCocycleSpan C X := by
  have hc := corner_mem_WP (C := C) X γ hγ hind hspan
  have hE0 : (E0 C).1 = C.edge := rfl
  have hE1 : (E1 C).1 = C.edge + 1 := rfl
  have hrow : ∀ l : Fin (n + 1), C.edge < l.1 → Matrix.single (E0 C) l 1 ∈ UpperCocycleSpan C X := by
    intro l hl
    obtain ⟨g, hg⟩ := exists_entry_inv X hspan (E1 C) l
    have hZ := WP_stable X g hc
    refine single_mem_WP X γ hγ hind hZ (isUpperOffBlock_mul_upper _ (isUpperOffBlock_upper_mul _ (isUpperOffBlock_single (by omega)))) ?_
    rw [conj_single_apply, Up_diag, Up_apply, if_pos (by simp only [Fin.le_def]; omega)]
    exact mul_ne_zero (diag_ne_zero X _ _) hg
  have hall : ∀ i l : Fin (n + 1), i.1 ≤ C.edge → C.edge < l.1 → Matrix.single i l 1 ∈ UpperCocycleSpan C X := by
    intro i l hi hl
    obtain ⟨g, hg⟩ := exists_entry X hspan i (E0 C)
    have hZ := WP_stable X g (hrow l hl)
    refine single_mem_WP X γ hγ hind hZ (isUpperOffBlock_mul_upper _ (isUpperOffBlock_upper_mul _ (isUpperOffBlock_single (by omega)))) ?_
    rw [conj_single_apply, Up_diag, Up_apply, if_pos (by simp only [Fin.le_def]; omega)]
    exact mul_ne_zero hg (diag_ne_zero X _ _)
  rw [eq_sum_single_P hY]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hall _ _ r.2.1 r.2.2)

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
