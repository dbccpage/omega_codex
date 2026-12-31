import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.CuspidalSupports
import Gln.Functoriality.Statements.Statements.LocalLanglands.Conductors
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.RestrictionConductorUpper
def CondResUpL : Prop := LocalCorrespondence.LLC → WeilDeligneDictionary.Conductors → ArtinGalois.TopFieldSupport.CondResUp
end ArtinGalois.RestrictionConductorUpper
