import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.AbelianTwists.UnramifiedPlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterMultiplicities

theorem of_stepChars (hs : ArtinGalois.AbelianExtensionCharacters.StepChars) : ArtinGalois.LocalConstantInductionReductions.ParameterMatchOfLocalConstants := by
  unfold ArtinGalois.LocalConstantInductionReductions.ParameterMatchOfLocalConstants
  exact fun _ hM hB ho hG _ h22 => unramifiedParameterMatch_of_inputs (ArtinGalois.EL.weilRepFirstReduction_holds hM.llc) hs hM hB ho hG h22

end ArtinGaloisProofs.AbelianParameterMultiplicities
