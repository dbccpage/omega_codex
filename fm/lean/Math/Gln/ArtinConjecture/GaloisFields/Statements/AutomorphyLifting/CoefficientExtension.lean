import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Newton
noncomputable section
namespace ArtinGalois.BMid
def Enlarge : Prop := AllData fun p _ _ _ _ _ _ _ _ d8 => ∀ (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) S x₀ x₁ r₀ r₁,
  AtData d10 S x₀ x₁ r₀ r₁ → ∀ E₀ : LocalLiftingRing.Cf p, FiniteDimensional ℚ_[p] E₀ →
    ∃ S' y₀ y₁ s₀ s₁, E₀ ≤ S'.E ∧ AtData d10 S' y₀ y₁ s₀ s₁
def SetupLarge : Prop := AllData fun p _ _ _ _ _ _ _ _ d8 => ∃ d9 : I9 d8, ∀ E₀ : LocalLiftingRing.Cf p, FiniteDimensional ℚ_[p] E₀ →
  ∀ d10 : AuxiliaryFieldDatum d9, ∃ S x₀ x₁ r₀ r₁, E₀ ≤ S.E ∧ AtData d10 S x₀ x₁ r₀ r₁
def N_large : Prop := SetupAll → Enlarge → SetupLarge
end ArtinGalois.BMid
