import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FromComplexes
import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.AdmissibleLoci
set_option autoImplicit false
namespace ArtinGalois.Fam.FFin
open ArtinSoluble.Main
def AutomorphicInputsUnconditional : Prop := AutomorphicInputs
def FromCan : Prop := @CanHypTr trueLoci → @CanonEx trueLoci → FPart.All
def FromLeaves : Prop := (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.P2c D ∧ ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.GaloisSignOnCohomology D) →
  BernIdemW → NaturalFiniteModelLeviOperators → NebentypusDataPinned → ContrB → UpNilpotentOnCochains → NaturalFiniteCochainModel → FPart.All
end ArtinGalois.Fam.FFin
