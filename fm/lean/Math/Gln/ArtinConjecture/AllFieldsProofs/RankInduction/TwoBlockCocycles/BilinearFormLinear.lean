import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.BilinearForm
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ E : Type} [Field k] [Group Γ] [AddCommGroup E] [Module k E] (X : Γ →* MatrixVectorAlgebra n k)

def ΨL (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (p : Mat n k) : (Γ →₀ k) →ₗ[k] E :=
  Finsupp.linearCombination k fun g => y g (ofX p)
theorem ΨL_apply (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (p : Mat n k) (f : Γ →₀ k) : ΨL y p f = Ψ y p f := by
  rw [ΨL, Finsupp.linearCombination_apply]; rfl

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
  (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y)
  (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (hy : ∀ g h, ∀ a ∈ hMod' C k, y (g * h) a = y g a + y h (act X g a))
  (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod' C k, act X g a = a → y g a = 0)
  (hyγ : ∀ a ∈ hMod' C k, y γ a = 0)

include hγ hind hspan in
theorem Λ_surj : Function.Surjective (Λ C X) := by
  rintro ⟨Y, hY⟩
  have hW : Y ∈ SecondCocycleSpan C X := mem_lowerCocycleSpan_of_isLowerOffBlock X γ hγ hind hspan hY
  rw [SecondCocycleSpan, ← Finsupp.range_linearCombination] at hW
  obtain ⟨f, hf⟩ := hW
  exact ⟨f, Subtype.ext hf⟩

variable (R : LowerOffBlockSubmodule C k →ₗ[k] (Γ →₀ k)) (hR : Λ C X ∘ₗ R = LinearMap.id)

include hR in
theorem lc_R (q : LowerOffBlockSubmodule C k) : Finsupp.linearCombination k (b' C X) (R q) = q := by
  have := congrArg Subtype.val (LinearMap.congr_fun hR q)
  rwa [LinearMap.comp_apply, Λ_val] at this

include hγ hind hspan hy hinv hyγ hR in
theorem Φ_b' {p : Mat n k} (hp : IsUpperOffBlock C.edge p) (g : Γ) : Ψ y p (R ⟨b' C X g, isLowerOffBlock_lowerCocycle X g⟩) = y g (ofX p) := by
  have h0 : Finsupp.linearCombination k (b' C X) (R ⟨b' C X g, isLowerOffBlock_lowerCocycle X g⟩ - Finsupp.single g 1) = 0 := by
    rw [map_sub, lc_R X R hR, Finsupp.linearCombination_single, one_smul, sub_self]
  have := Ψ_ker X γ hγ hind y hy hinv hyγ (mem_upperCocycleSpan_of_isUpperOffBlock X γ hγ hind hspan hp) _ h0
  rw [Ψ_sub, Ψ_single, sub_eq_zero] at this
  exact this

include hγ hind hy hinv hyγ hR in
theorem Φ_a' (h : Γ) (q : LowerOffBlockSubmodule C k) : Ψ y (a' C X h) (R q) = y h (ofX (q : Mat n k)) := by
  rw [Ψ_a' X γ hγ hind y hy hinv hyγ, lc_R X R hR]

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
