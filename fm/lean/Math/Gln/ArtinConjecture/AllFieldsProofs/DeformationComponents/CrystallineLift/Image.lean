import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniversalFamilyImage.Image
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l8image : ST.l8image (p := p) := LocalPQuotientGenerators.l8image

end ArtinAllFieldsProofs.CrystallinePath
