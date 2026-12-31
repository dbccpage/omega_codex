import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DualCrystallinePeriods.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem atCrystallinePoint : ST.atCrystallinePoint (p := p) := ArtinAllFieldsProofs.DualCrystallineWeights.main

end ArtinAllFieldsProofs.CrystallinePath
