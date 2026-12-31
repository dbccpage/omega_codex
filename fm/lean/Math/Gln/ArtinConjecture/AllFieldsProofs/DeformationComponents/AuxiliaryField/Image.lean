import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FamilyImage.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l7_image : ST.crystallineFamilyImage (p := p) := ArtinAllFieldsProofs.ClosedGeneratedSubring.main

end ArtinAllFieldsProofs.CrystallinePath
