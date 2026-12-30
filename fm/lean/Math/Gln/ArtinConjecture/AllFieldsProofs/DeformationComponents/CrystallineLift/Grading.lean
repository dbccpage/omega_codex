import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GradedRing.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l8grade : ST.l8grade (p := p) := ArtinAllFieldsProofs.CompletedGradedRing.grade

end ArtinAllFieldsProofs.CrystallinePath
