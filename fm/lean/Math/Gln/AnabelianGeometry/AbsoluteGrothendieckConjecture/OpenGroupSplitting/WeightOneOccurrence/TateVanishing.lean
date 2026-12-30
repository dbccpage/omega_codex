import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights

variable {p : ℕ} [Fact p.Prime]

theorem tateTwistNoInvariants_holds : AbsoluteGrothendieck.SenSplittingMarkedGroup.TateTwistNoInvariants p := by
  intro hp2 H k z hH hk hz
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p :=
    AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3)
  refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul hD0 H hH (-k) (neg_ne_zero.2 hk) z ?_
  intro σ hσ
  have h := hz σ hσ
  calc σ • z = cyclotomicCharPow p σ (-k) * (cyclotomicCharPow p σ k * (σ • z)) := by
        rw [← mul_assoc, chiPow_add, neg_add_cancel, chiPow_zero, one_mul]
    _ = cyclotomicCharPow p σ (-k) * z := by rw [h]

end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
