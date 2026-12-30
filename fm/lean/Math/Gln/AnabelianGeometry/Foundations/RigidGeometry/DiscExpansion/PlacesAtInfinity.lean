import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.GaloisFixedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.LocalParameter
namespace PadicSections.G.LocalCurveModels
theorem discsAtInfinityExist_holds (h0 : M0) (h3 : M3) (h9 : M9) : DiscsAtInfinityExist :=
  discsAtInfinityExist_isAwayFromConstantTerms h9 (specialFibrePolesFinite_holds h0) (existsIntegralPoleParameter_holds h3) (galoisFixesSpecialFibrePoles_holds h0)
end PadicSections.G.LocalCurveModels
