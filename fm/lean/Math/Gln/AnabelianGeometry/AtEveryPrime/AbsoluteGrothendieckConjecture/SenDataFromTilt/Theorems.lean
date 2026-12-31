import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.TiltFaithfulness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.AlmostSurjectiveTrace.PadicComplex

namespace AbsoluteGrothendieck.SenDataFromTilt.Top
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

def padicComplexTiltDataAtEveryPrime (p : ℕ) [Fact p.Prime] (hp2 : 2 ≤ p) : CyclotomicTiltData p (AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p) :=
  AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful.tiltDataOfApproxAtEveryPrime (AbsoluteGrothendieck.SenDataFromTilt.T1.padicComplexPreTiltData p) hp2 (AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.hasSharpApproxModP_cyclotomicCharKer _)

theorem tateSenTraceCp_of_two_le_atEveryPrime (p : ℕ) [Fact p.Prime] (hp3 : 2 ≤ p) : tateSenTraceCp p :=
  AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData_atEveryPrime p hp3 (padicComplexTiltDataAtEveryPrime p (by omega))

theorem derivative_eq_zero_of_fixed_by_open_subgroup_atEveryPrime : ∀ (p : ℕ) [Fact p.Prime], 2 ≤ p → tateSenTraceCp p →
    AbsoluteGrothendieck.SenDataFromTilt.Arch.cyclotomicTateSenProjectionAtEveryPrime p → AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p :=
  fun _ _ hp3 hT1C hT23 => AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen_atEveryPrime hp3 hT1C hT23

end

end AbsoluteGrothendieck.SenDataFromTilt.Top
