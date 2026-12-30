import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.TopFieldSteps
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.KrasnerFieldConstruction
def FieldsC : Prop := LocalCorrespondence.LLC → ArtinGalois.LocalGlobalInputs.Lent2 → ArtinGalois.WeilRepBoundedConductorFiniteness.FinSub → ArtinGalois.TopFieldSteps.Fields
end ArtinGalois.KrasnerFieldConstruction
