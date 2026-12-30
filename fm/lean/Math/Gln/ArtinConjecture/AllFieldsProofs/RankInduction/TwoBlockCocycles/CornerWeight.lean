import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.FormInvariance
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ E : Type} [Field k] [Group Γ] [AddCommGroup E] [Module k E] (X : Γ →* MatrixVectorAlgebra n k)

omit [Group Γ] in
theorem Ψ_add_left (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (p p' : Mat n k) (f : Γ →₀ k) : Ψ y (p + p') f = Ψ y p f + Ψ y p' f := by
  simp only [Ψ, ofX_add, map_add, smul_add]; rw [Finsupp.sum_add]
omit [Group Γ] in
theorem Ψ_smul_left (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (c : k) (p : Mat n k) (f : Γ →₀ k) : Ψ y (c • p) f = c • Ψ y p f := by
  simp only [Ψ, ofX_smul, map_smul, smul_comm _ c]; rw [Finsupp.smul_sum]
omit [Group Γ] in
theorem Ψ_zero_left (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (f : Γ →₀ k) : Ψ y 0 f = 0 := by simp [Ψ, ofX_zero]

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
  (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y)
  (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (hy : ∀ g h, ∀ a ∈ hMod' C k, y (g * h) a = y g a + y h (act X g a))
  (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod' C k, act X g a = a → y g a = 0)
  (hyγ : ∀ a ∈ hMod' C k, y γ a = 0)
  (R : LowerOffBlockSubmodule C k →ₗ[k] (Γ →₀ k)) (hR : Λ C X ∘ₗ R = LinearMap.id)
include hγ hind hspan hy hinv hyγ hR

theorem Φ_corner_weight {l i : Fin (n + 1)} (hli : C.edge < l.1 ∧ i.1 ≤ C.edge) (hne : (l, i) ≠ (E1 C, E0 C)) :
    Ψ y (Matrix.single (E0 C) (E1 C) 1) (R ⟨Matrix.single l i 1, isLowerOffBlock_single hli⟩) = 0 := by
  have hsc : IsUpperOffBlock C.edge (Matrix.single (E0 C) (E1 C) (1 : k)) := isUpperOffBlock_single (by simp [j0])
  have h1 := Φ_inv X γ hγ hind hspan y hy hinv hyγ R hR hsc γ⁻¹ ⟨Matrix.single l i 1, isLowerOffBlock_single hli⟩
  have eU : Up (X γ⁻¹⁻¹) * Matrix.single (E0 C) (E1 C) 1 * Up (X γ⁻¹) =
      ((X γ).y (E0 C) (E0 C) / (X γ).y (E1 C) (E1 C)) • Matrix.single (E0 C) (E1 C) (1 : k) := by
    have ha := Up_γm X γ hγ 1; have hb := Up_γm_inv X γ hγ hind 1
    simp only [pow_one] at ha hb
    rw [inv_inv, ha, hb]
    ext a b; simp only [diag_conj_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; ring
    · ring
  have eB : LowerConjugationMap X γ⁻¹ ⟨Matrix.single l i 1, isLowerOffBlock_single hli⟩ =
      ((X γ).y i i / (X γ).y l l) • (⟨Matrix.single l i 1, isLowerOffBlock_single hli⟩ : LowerOffBlockSubmodule C k) := by
    refine Subtype.ext ?_
    rw [Bc_val_eq_conj, Submodule.coe_smul, conj_γ_Lo X γ hγ hind]
    ext a b; simp only [of_apply, Matrix.smul_apply, Submodule.coe_mk, Matrix.single_apply, smul_eq_mul]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; ring
    · ring
  have hΨs : ∀ (p : Mat n k) (c : k) (f : Γ →₀ k), Ψ y p (c • f) = c • Ψ y p f :=
    fun p c f => by rw [← ΨL_apply, map_smul, ΨL_apply]
  rw [eU, eB, map_smul, Ψ_smul_left, hΨs] at h1
  have hr : (X γ).y (E0 C) (E0 C) / (X γ).y (E1 C) (E1 C) ≠ (X γ).y i i / (X γ).y l l := by
    intro h
    have := ratio_inj X γ hind (p := (E1 C, E0 C)) (q := (l, i)) (by simp [Fin.ext_iff]) (by
      intro h'; simp only at h'; rw [h'] at hli; omega) h
    exact hne this.symm
  have h2 : ((X γ).y (E0 C) (E0 C) / (X γ).y (E1 C) (E1 C) - (X γ).y i i / (X γ).y l l) •
      Ψ y (Matrix.single (E0 C) (E1 C) 1) (R ⟨Matrix.single l i 1, isLowerOffBlock_single hli⟩) = 0 := by
    rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hr)

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
