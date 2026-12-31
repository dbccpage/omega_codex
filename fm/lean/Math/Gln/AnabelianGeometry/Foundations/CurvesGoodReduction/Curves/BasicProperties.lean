import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesOfFiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.KahlerDifferentialsRank

namespace PadicSections
namespace V

theorem CBaseT_base : CurveBasicProperties.{0} := CPBase_main CPDeg1_main finrank_kaehler_funField_eq_one

end V
end PadicSections
