import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.BasisConditional
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Part01
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Part02
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.IntegralityCriterion
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.RankLowerBound
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ResiduesFree
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem chartIntegralBasisExists_of_noDefect (h0 : M0) (hnd : NoDefect₂) : ChartIntegralBasisExists :=
  chartIntegralBasisExists_of_residuesFree hnd (chartIntegralityCriterion_holds h0) residuesFreeModule_holds (residueDegreeSumLeRank_of_prolongation h0) residueLiftsIndependent_holds integralCoeffsUpToUnitDenominator_holds
    (denominatorResidueOne_of_criterion (chartIntegralityCriterion_holds h0))

end PadicSections.G.LocalCurveModels
