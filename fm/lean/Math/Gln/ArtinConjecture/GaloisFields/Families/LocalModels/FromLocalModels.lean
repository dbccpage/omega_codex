import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.MatrixModels
import Gln.ArtinConjecture.GaloisFields.Families.LocalModels.Specification
set_option autoImplicit false
namespace ArtinGalois.Fam
theorem interpolatingComplexOfLocalModels_holds : InterpolatingComplexOfLocalModels := by
  unfold InterpolatingComplexOfLocalModels
  intro hL hB
  refine specificationUniformizer_holds ?_ ?_
  · intro B D c W0 hN hS πU hU n 𝔞 h𝔞
    obtain ⟨C, hC⟩ := hB B D c W0 hN hS πU hU (hL B D c W0 hN hS πU hU)
    exact ⟨C, hC n 𝔞 h𝔞⟩
  · intro B D c W0 hN hS πU hU _
    exact hB B D c W0 hN hS πU hU (hL B D c W0 hN hS πU hU)
end ArtinGalois.Fam
