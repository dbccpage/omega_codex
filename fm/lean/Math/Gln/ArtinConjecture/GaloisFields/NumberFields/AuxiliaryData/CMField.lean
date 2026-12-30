import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.SmallerField
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.MultiquadraticGenerators
set_option autoImplicit false

theorem ArtinGalois.BNodes32.kFacts_holds : ArtinGalois.BNodes32.KFacts := by
  unfold ArtinGalois.BNodes32.KFacts ArtinGaloisProofs.DataTransportSubfield.KFacts
  exact ArtinGaloisProofs.MultiquadraticCMField.isCMField_and_isGalois_abelian
