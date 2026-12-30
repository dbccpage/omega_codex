import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModels.ModelFromMarkedPrimes
set_option autoImplicit false

namespace ArtinGalois.ModelFromHalves

def ModelFirstHalfOfFamily : Prop := ArtinGalois.ZZ.FamF → ArtinGalois.J3.F_R_model_X

def F_R_model_h : Prop := ArtinGalois.J3.F_R_model_X → ArtinGalois.ModelFromMarkedPrimes.ModelSecondHalfOfMarkedPrimes → ArtinGalois.ModelFromMarkedPrimes.MarksEx → ArtinGalois.Fam.AutomorphicInputs → ArtinGalois.J3.F_R_model

end ArtinGalois.ModelFromHalves
