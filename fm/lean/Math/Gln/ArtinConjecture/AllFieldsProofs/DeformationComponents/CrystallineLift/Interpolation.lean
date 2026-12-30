import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CocycleInterpolation.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l8interp : ST.l8interp (p := p) := by
  intro 𝒦 _ E _ ϖ hϖ ψ hψ c hc hK
  exact ArtinAllFieldsProofs.PowerSeriesInterpolation.interp hϖ hψ hc hK

end ArtinAllFieldsProofs.CrystallinePath
