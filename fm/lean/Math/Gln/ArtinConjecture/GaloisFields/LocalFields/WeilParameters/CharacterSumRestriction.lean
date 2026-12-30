import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.RestrictedCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Transfer.IsomorphicCompletions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilDeligneConductors.WeilGroupImage
set_option autoImplicit false

namespace ArtinGalois.CharacterMultiplicity
theorem resChars_holds : ArtinGalois.CharacterMultiplicity.ResChars := by
  unfold ArtinGalois.CharacterMultiplicity.ResChars
  intro x y e m χ V U h hU
  choose χ' hχ' using fun i => ArtinGaloisProofs.LocalParameterResInd.res_ex e (χ i)
  exact ⟨χ', ArtinGaloisProofs.DegreeOneInductionRestriction.isSum_res e (ArtinGalois.BrauerLocalParameter.imSurj_holds x y e) (fun _ => rfl) h hχ' hU⟩
end ArtinGalois.CharacterMultiplicity
