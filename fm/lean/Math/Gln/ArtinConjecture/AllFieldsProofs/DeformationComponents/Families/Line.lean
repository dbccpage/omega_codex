import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularPeriodLine.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem deformationFamily_line : ST.ordinaryPointPeriodLine (p := p) := ArtinAllFieldsProofs.TriangularPeriodLine.line_main

end ArtinAllFieldsProofs.CrystallinePath
