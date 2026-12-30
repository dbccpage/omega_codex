import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.LevelPoints
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Main
set_option autoImplicit false
open ArtinGalois.Fam (CanP Up AutomorphicInputs)
namespace ArtinGalois.ZApV
def HidaExtV : Prop := ∀ [CanP], Up → AutomorphicInputs → ArtinGalois.Fam.AxisOpenLocus → ArtinGalois.Fam.HidaFamilyLimitTheorem → ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.FiniteOrderLevelPoints.HidaExt
end ArtinGalois.ZApV
