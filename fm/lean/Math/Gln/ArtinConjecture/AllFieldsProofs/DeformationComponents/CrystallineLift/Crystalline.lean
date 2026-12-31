import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularCrystalline.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l8crys : ST.l8crys (p := p) := ArtinAllFieldsProofs.TriangularFamilyCrystalline.l8crys

end ArtinAllFieldsProofs.CrystallinePath
