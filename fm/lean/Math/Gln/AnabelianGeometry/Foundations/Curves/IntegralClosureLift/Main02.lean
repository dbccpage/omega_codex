import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.SmallConstantDivision
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Shift
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.BezoutLift
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.FiniteGeneration
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem reductionLiftBoundedPole_holds (hM1 : M1) (hM2 : M2) (hM3 : M3) : ReductionLiftBoundedPole :=
  reductionLiftBoundedPole_isAwayFromConstantTerms hM1 (integralClosureFinitelyGenerated_holds hM1) integralShift_holds (reductionFromIntegral_isAwayFromConstantTerms hM1 hM2 hM3 integralShift_holds) (reductionZeroSmallMultiple_isAwayFromConstantTerms hM1)
end PadicSections.G.LocalCurveModels
