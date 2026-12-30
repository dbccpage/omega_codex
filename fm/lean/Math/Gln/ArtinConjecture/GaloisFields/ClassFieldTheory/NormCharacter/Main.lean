import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.Parameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistsAndDuals.Main
set_option autoImplicit false

theorem ArtinGalois.ComparisonReductions.nNorm_holds : ArtinGalois.ComparisonReductions.NormCharacterOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.NormCharacterOfLocalGlobal ArtinGalois.LocalConstantInductionReductions.NormCharacterOfLocalConstants
  intro L2 hLoc L hBr
  exact ArtinGaloisProofs.e_norm.normChar (ArtinGalois.ComparisonReductions.nComp_holds L2 hLoc L hBr.1) (ArtinGalois.ComparisonReductions.nCompTw_holds L2 hLoc L hBr.1).2
    ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds L.fn.1.1
