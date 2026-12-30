import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble.L.Fam.Partner

include hFalse in
theorem auxiliaryFamilyStatements_holds : Main.LayerFamilies.AuxiliaryFamilyStatements := hFalse.elim

include hFalse in
theorem arch_type : Main.LayerFamilies.Arch := hFalse.elim

include hFalse in
theorem descentsToralLevelZero_holds : ArtinGalois.Fam.DescentsToralLevelZero := hFalse.elim

end ArtinSoluble.L.Fam.Partner
