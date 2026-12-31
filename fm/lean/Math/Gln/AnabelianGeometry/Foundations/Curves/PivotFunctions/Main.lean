import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.Elimination
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.Residue
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.CoefficientBound
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.PoleClearing
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Main02
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem pivotIsLeadingPivot_holds (h0 : L0) (h1 : M1) (h2 : M2) (h3 : M3) (hCe : DiscOrdersSumDegree) : PivotIsLeadingPivot :=
  pivotIsLeadingPivot_of (reductionLiftBoundedPole_holds h1 h2 h3) hCe (pivotWitnessSmallCoeffs_isAwayFromConstantTerms h0) (clearPolesInDiscs_isAwayFromConstantTerms h0 h1 h2) (smallPolarReductionRegular_isAwayFromConstantTerms h0 h1) (equalReductionCongruentExpansion_isAwayFromConstantTerms h0 h1)
end PadicSections.G.LocalCurveModels
