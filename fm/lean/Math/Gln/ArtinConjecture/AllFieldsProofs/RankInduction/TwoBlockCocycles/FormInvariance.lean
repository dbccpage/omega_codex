import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.BilinearFormLinear
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ E : Type} [Field k] [Group Γ] [AddCommGroup E] [Module k E] (X : Γ →* MatrixVectorAlgebra n k)

def LowerConjugationMap (g : Γ) : LowerOffBlockSubmodule C k →ₗ[k] LowerOffBlockSubmodule C k :=
  (LinearMap.mulLeft k (Lo (X g)) ∘ₗ LinearMap.mulRight k (Lo (X g⁻¹))).restrict fun q hq => by
    show Lo (X g) * (q * Lo (X g⁻¹)) ∈ LowerOffBlockSubmodule C k
    rw [← mul_assoc]
    have := isLowerOffBlock_conj X g⁻¹ (C := C) hq
    rwa [inv_inv] at this
theorem Bc_val_eq_conj (g : Γ) (q : LowerOffBlockSubmodule C k) : (LowerConjugationMap X g q : Mat n k) = Lo (X g) * q * Lo (X g⁻¹) := by
  simp [LowerConjugationMap, LinearMap.restrict_apply, mul_assoc]

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
  (hspan : ∀ Y : Mat n k, ∃ b ∈ Submodule.span k (Set.range X), b.y = Y)
  (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (hy : ∀ g h, ∀ a ∈ hMod' C k, y (g * h) a = y g a + y h (act X g a))
  (hinv : ∀ g, (toMat 0 (X g).y).charpoly.Separable → ∀ a ∈ hMod' C k, act X g a = a → y g a = 0)
  (hyγ : ∀ a ∈ hMod' C k, y γ a = 0)
  (R : LowerOffBlockSubmodule C k →ₗ[k] (Γ →₀ k)) (hR : Λ C X ∘ₗ R = LinearMap.id)
include hγ hind hspan hy hinv hyγ hR

theorem Φ_inv {p : Mat n k} (hp : IsUpperOffBlock C.edge p) (g : Γ) (q : LowerOffBlockSubmodule C k) :
    Ψ y (Up (X g⁻¹) * p * Up (X g)) (R q) = Ψ y p (R (LowerConjugationMap X g q)) := by
  let L1 := ΨL y (Up (X g⁻¹) * p * Up (X g)) ∘ₗ R
  let L2 := ΨL y p ∘ₗ R ∘ₗ LowerConjugationMap X g
  have hL : L1 ∘ₗ Λ C X = L2 ∘ₗ Λ C X := by
    refine Finsupp.lhom_ext fun g' a => ?_
    have hΛ : Λ C X (Finsupp.single g' a) = a • (⟨b' C X g', isLowerOffBlock_lowerCocycle X g'⟩ : LowerOffBlockSubmodule C k) :=
      Subtype.ext (by rw [Λ_val, Finsupp.linearCombination_single]; rfl)
    simp only [LinearMap.comp_apply, hΛ, map_smul]
    congr 1
    show ΨL y (Up (X g⁻¹) * p * Up (X g)) (R ⟨b' C X g', isLowerOffBlock_lowerCocycle X g'⟩) = ΨL y p (R (LowerConjugationMap X g ⟨b' C X g', isLowerOffBlock_lowerCocycle X g'⟩))
    rw [ΨL_apply, ΨL_apply]
    rw [Φ_b' X γ hγ hind hspan y hy hinv hyγ R hR (isUpperOffBlock_conj X g hp)]
    have hB : LowerConjugationMap X g ⟨b' C X g', isLowerOffBlock_lowerCocycle X g'⟩ = ⟨b' C X (g * g'), isLowerOffBlock_lowerCocycle X _⟩ - ⟨b' C X g, isLowerOffBlock_lowerCocycle X g⟩ :=
      Subtype.ext (by
        rw [Bc_val_eq_conj, Submodule.coe_sub]
        show Lo (X g) * b' C X g' * Lo (X g⁻¹) = b' C X (g * g') - b' C X g
        rw [b'_mul]; abel)
    rw [hB, map_sub, Ψ_sub, Φ_b' X γ hγ hind hspan y hy hinv hyγ R hR hp,
      Φ_b' X γ hγ hind hspan y hy hinv hyγ R hR hp]
    have hc := hy g g' (ofX p) (ofX_mem_of_isUpperOffBlock hp)
    rw [act_ofX_of_isUpperOffBlock X g hp, map_add, map_smul, cocycle_edgeCentral_eq_zero X y hy hinv γ hγ hind hyγ, smul_zero, add_zero] at hc
    rw [hc]; abel
  obtain ⟨f, rfl⟩ := Λ_surj X γ hγ hind hspan q
  have := LinearMap.congr_fun hL f
  simpa only [LinearMap.comp_apply, L1, L2, ΨL_apply] using this

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
