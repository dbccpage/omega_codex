import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.IntegralityCriterion
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.BothCharts
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem integralModelBasis_of_chartIntegralBasis (h0 : M0) (hB : ChartIntegralBasisExists) : M1 := integralModelBasis_of_criterion_of_basis (chartIntegralityCriterion_holds h0) hB

end PadicSections.G.LocalCurveModels
