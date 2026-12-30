import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.FamilyDecomposition
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations

theorem artinFamiliesStable_of (hS : LocalCorrespondence.LocalDataNonempty) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) : ArtinGalois.E.ArtinFamiliesStable := by
  intro F K _ _ h n ρ
  letI := ArtinGalois.Top.alg h
  refine ⟨clause1 hS F K h n ρ, fun A' θ hρ hA hI' => ?_,
    fun m ρ' A A' η hρ hρ' hA hA' hop => clause3 hR F n ρ m ρ' A A' η hρ hρ' hA hA' hop,
    fun A hρ hA => clause4 F n ρ A hρ hA⟩
  obtain ⟨ρ₀, h1, h2, h3, -⟩ := hI F K h n ρ A' θ hρ hA hI'
  exact ⟨ρ₀, h1, h2, h3⟩

end ArtinGaloisProofs.ArtinFamilyOperations
