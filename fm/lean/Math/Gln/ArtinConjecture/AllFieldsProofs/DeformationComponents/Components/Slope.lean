import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.NearbySlopes.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l5b_slope : ST.frobeniusRootSmallSlopePoint (p := p) := fun C w 𝒦 _ h c hc => ArtinAllFieldsProofs.NearbySlopes.main C w 𝒦 h c hc

end ArtinAllFieldsProofs.CrystallinePath
