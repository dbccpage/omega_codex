import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.CoefficientExtension
set_option autoImplicit false
namespace ArtinGaloisProofs.B3large
open ArtinGalois.BMid
theorem nLarge : ArtinGalois.BMid.N_large := by
  unfold ArtinGalois.BMid.N_large
  intro hS hE
  unfold SetupLarge AllData
  intro p hp d1 d2 d3 d4 d5 d6 d7 d8
  obtain ⟨d9, h9⟩ := hS p d1 d2 d3 d4 d5 d6 d7 d8
  refine ⟨d9, fun E₀ hE₀ d10 => ?_⟩
  obtain ⟨S, x₀, x₁, r₀, r₁, h⟩ := h9 d10
  exact hE p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ h E₀ hE₀
end ArtinGaloisProofs.B3large
