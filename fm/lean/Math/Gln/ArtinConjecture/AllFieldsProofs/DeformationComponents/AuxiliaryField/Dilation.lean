import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DeepDilation.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l7_dil : ST.splittingComponentDeepDilation (p := p) := ArtinAllFieldsProofs.DeepDilation.main

end ArtinAllFieldsProofs.CrystallinePath
