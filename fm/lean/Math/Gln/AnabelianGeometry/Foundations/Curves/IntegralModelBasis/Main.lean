import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Conditional
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Basis
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem integralModelBasis_of_noDefect (h0 : M0) (hnd : NoDefect₂) : M1 := integralModelBasis_of_chartIntegralBasis h0 (chartIntegralBasisExists_of_noDefect h0 hnd)

end PadicSections.G.LocalCurveModels
