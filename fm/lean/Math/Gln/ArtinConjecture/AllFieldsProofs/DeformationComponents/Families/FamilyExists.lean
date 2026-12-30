import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BasePointFamily.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem crystallineFamilyExistence_holds : ST.crystallineFamilyExistence (p := p) := ArtinAllFieldsProofs.SimultaneousPreimages.basePointFamily_of lemma7a

end ArtinAllFieldsProofs.CrystallinePath
