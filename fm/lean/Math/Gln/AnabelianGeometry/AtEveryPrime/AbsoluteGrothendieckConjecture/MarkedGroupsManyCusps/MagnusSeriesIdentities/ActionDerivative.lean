import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements


namespace AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem derivTensorSumAnyBasis_holds_atEveryPrime : DerivTensorSumAnyBasisAtEveryPrime p := by
  intro H0 V _ _ _ _ _ _ ρ R b μ A Θ hG
  obtain ⟨-, hμ, hA, hD⟩ := hG
  exact derivative_wordOfPair_eq_tensor_sum p hμ hA hD

end

end AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
