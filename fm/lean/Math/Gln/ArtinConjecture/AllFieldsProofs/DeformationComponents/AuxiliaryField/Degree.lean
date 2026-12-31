import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamilyConclusion.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l7_d : ST.splittingComponentIsFamily (p := p) := ArtinAllFieldsProofs.PointDescent.main

end ArtinAllFieldsProofs.CrystallinePath
