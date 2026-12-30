import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.StableSubspace
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ E : Type} [Field k] [Group Γ] [AddCommGroup E] [Module k E] (X : Γ →* MatrixVectorAlgebra n k)

variable (C k) in
def LowerOffBlockSubmodule : Submodule k (Mat n k) where
  carrier := {Y | IsLowerOffBlock C.edge Y}
  add_mem' := fun ha hb i l h => by rw [Matrix.add_apply, ha i l h, hb i l h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c Y hY i l h => by rw [Matrix.smul_apply, hY i l h, smul_zero]

theorem ofX_zero : ofX (0 : Mat n k) = 0 := Prod.ext (MatrixVectorAlgebra.ext (by simp [ofX]) fun j => by simp [ofX]) rfl

variable (C) in
def Λ : (Γ →₀ k) →ₗ[k] LowerOffBlockSubmodule C k :=
  (Finsupp.linearCombination k (b' C X)).codRestrict (LowerOffBlockSubmodule C k) fun f => by
    have : Finsupp.linearCombination k (b' C X) f ∈ Submodule.span k (Set.range (b' C X)) := by
      rw [← Finsupp.range_linearCombination]; exact LinearMap.mem_range_self _ f
    exact Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact isLowerOffBlock_lowerCocycle X g) this

theorem Λ_val (f : Γ →₀ k) : (Λ C X f : Mat n k) = Finsupp.linearCombination k (b' C X) f := rfl

def Ψ (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (p : Mat n k) (f : Γ →₀ k) : E := f.sum fun g a => a • y g (ofX p)

theorem Ψ_sub (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (p : Mat n k) (f f' : Γ →₀ k) : Ψ y p (f - f') = Ψ y p f - Ψ y p f' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _
theorem Ψ_single (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (p : Mat n k) (g : Γ) : Ψ y p (Finsupp.single g 1) = y g (ofX p) := by
  simp [Ψ, Finsupp.sum_single_index]

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
  (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y)
  (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (hy : ∀ g h, ∀ a ∈ hMod' C k, y (g * h) a = y g a + y h (act X g a))
  (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod' C k, act X g a = a → y g a = 0)
  (hyγ : ∀ a ∈ hMod' C k, y γ a = 0)

include hγ hind hy hinv hyγ in
theorem Ψ_a' (h : Γ) (f : Γ →₀ k) : Ψ y (a' C X h) f = y h (ofX (Finsupp.linearCombination k (b' C X) f)) := by
  rw [Ψ, Finsupp.linearCombination_apply]
  have e : ∀ g, y g (ofX (a' C X h)) = y h (ofX (b' C X g)) := fun g => step5 X γ hγ hind y hy hinv hyγ g h
  simp only [e]
  change _ = (y h).comp ofMatrixLinear (f.sum fun i a => a • b' C X i)
  simp only [Finsupp.sum, map_sum, map_smul]
  rfl

include hγ hind hy hinv hyγ in
theorem Ψ_ker {p : Mat n k} (hp : p ∈ UpperCocycleSpan C X) (f : Γ →₀ k) (hf : Finsupp.linearCombination k (b' C X) f = 0) :
    Ψ y p f = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    rw [Ψ_a' X γ hγ hind y hy hinv hyγ, hf, ofX_zero, map_zero]
  | zero => simp [Ψ, ofX_zero]
  | add x z _ _ hx hz =>
    rw [Ψ] at hx hz ⊢
    simp only [ofX_add, map_add, smul_add]
    rw [Finsupp.sum_add, hx, hz, add_zero]
  | smul c x _ hx =>
    rw [Ψ] at hx ⊢
    simp only [ofX_smul, map_smul, smul_comm _ c]
    rw [← Finsupp.smul_sum, hx, smul_zero]

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
