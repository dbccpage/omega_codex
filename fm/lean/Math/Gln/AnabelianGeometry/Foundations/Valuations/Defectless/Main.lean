import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.CoefficientBound
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.IntegralGenerator
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.OrthogonalBasis
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.FundamentalInequality
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem noDefect_of_boundedness_of_dimensionBound (h0 : M0) (hb : SupNormIntegralityCriterion) (hd : RiemannRochSpaceCountBound) : NoDefect₂ :=
  noDefect_of_primitive_of_count_bound existsIntegralPrimitiveElement_holds (monomialSpan_orthonormalBasis_of_supremum h0 supremumNorm_attained_several_holds hb) hd (residueDegreeSumInequality_holds h0)

end PadicSections.G.LocalCurveModels
