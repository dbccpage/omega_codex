import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.SaturatedLattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem cl_mat {R h : ℕ} (G : Subgroup (padicInertiaSubgroup p)) (A : Submodule ℤ_[p] (Fin R → ℤ_[p]))
    (aH : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) ℤ_[p])
    (hst : ∀ σ ∈ G, ∀ a ∈ A, a ᵥ* aH σ ∈ A) (h1 : ∀ a, a ᵥ* aH 1 = a)
    (hmul : ∀ σ ∈ G, ∀ τ ∈ G, aH (σ * τ) = aH τ * aH σ)
    (κ : (Fin R → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (hκ : Function.Surjective κ)
    (hker : ∀ a, κ a = 0 ↔ a ∈ A) :
    ∃ M : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p], M 1 = 1 ∧
      (∀ σ ∈ G, ∀ τ ∈ G, M (σ * τ) = M σ * M τ) ∧
      ∀ σ ∈ G, ∀ a, M σ *ᵥ κ a = κ (a ᵥ* aH σ) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property κ LinearMap.id hκ
  let N : padicInertiaSubgroup p → (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]) :=
    fun σ => κ ∘ₗ (aH σ).vecMulLinear ∘ₗ s
  have hsκ : ∀ a, s (κ a) - a ∈ A := fun a => by
    refine (hker _).mp ?_
    have h2 := LinearMap.congr_fun hs (κ a)
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h2
    rw [map_sub, h2, sub_self]
  have hN : ∀ σ ∈ G, ∀ a, N σ (κ a) = κ (a ᵥ* aH σ) := by
    intro σ hσ a
    have h2 := hst σ hσ _ (hsκ a)
    rw [Matrix.sub_vecMul, ← hker, map_sub, sub_eq_zero] at h2
    exact h2
  refine ⟨fun σ => LinearMap.toMatrix' (N σ), ?_, ?_, ?_⟩
  · have hN1 : N 1 = LinearMap.id := LinearMap.ext fun y => by
      obtain ⟨a, rfl⟩ := hκ y
      rw [hN 1 G.one_mem, h1, LinearMap.id_apply]
    show LinearMap.toMatrix' (N 1) = 1
    rw [hN1, LinearMap.toMatrix'_id]
  · intro σ hσ τ hτ
    have hNm : N (σ * τ) = N σ ∘ₗ N τ := LinearMap.ext fun y => by
      obtain ⟨a, rfl⟩ := hκ y
      show N (σ * τ) (κ a) = N σ (N τ (κ a))
      rw [hN _ (G.mul_mem hσ hτ), hN τ hτ, hN σ hσ, hmul σ hσ τ hτ,
        ← Matrix.vecMul_vecMul]
    show LinearMap.toMatrix' (N (σ * τ)) = LinearMap.toMatrix' (N σ) * LinearMap.toMatrix' (N τ)
    rw [hNm, LinearMap.toMatrix'_comp]
  · intro σ hσ a
    show LinearMap.toMatrix' (N σ) *ᵥ κ a = _
    rw [LinearMap.toMatrix'_mulVec, hN σ hσ]

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
