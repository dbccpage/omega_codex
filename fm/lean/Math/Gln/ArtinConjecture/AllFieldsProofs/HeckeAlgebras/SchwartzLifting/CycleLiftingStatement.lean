import Mathlib
set_option autoImplicit false
open CategoryTheory
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def HomLiftCls : Prop :=
  ∀ {O Γ : Type} [CommRing O] [Group Γ] (B : Rep O Γ) (k : ℕ) (x : groupHomology B k),
    ∃ (S : Finset B) (Γ₀ : Finset Γ), ∀ (A : Rep O Γ) (E : A ⟶ B) (B₀ : Submodule O B) (s : B₀ →ₗ[O] A),
      (∀ b ∈ S, b ∈ B₀) → (∀ b ∈ S, ∀ γ ∈ Γ₀, B.ρ γ b ∈ B₀) → (∀ b : B₀, E.hom (s b) = b) →
      (∀ b ∈ S, ∀ γ ∈ Γ₀, ∀ (h₁ : b ∈ B₀) (h₂ : B.ρ γ b ∈ B₀), s ⟨B.ρ γ b, h₂⟩ = A.ρ γ (s ⟨b, h₁⟩)) →
      ∃ y, (groupHomology.map (MonoidHom.id Γ) E k).hom y = x

end ArtinAllFieldsProofs.P3_11
