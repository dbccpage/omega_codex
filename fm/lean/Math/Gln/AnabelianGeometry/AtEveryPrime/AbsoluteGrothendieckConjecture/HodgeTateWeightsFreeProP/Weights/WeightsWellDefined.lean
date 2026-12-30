import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem diffQuotientLimitZero_holds_atEveryPrime (hp : 2 ≤ p) : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p := by
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  exact AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen_atEveryPrime hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
