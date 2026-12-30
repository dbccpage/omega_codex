import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.KummerCoverFromParts
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.PlaceReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem kummer_step_of_hurwitz_sep (hT : KummerCoverHurwitzFormula) (hSep : KummerReductionSeparatesPlaces) (hRP : Api_RedPlace5G.{0})
    (hRU : Api_RedUnit5G.{0}) (hRPr : ReductionKeepsPrincipal.{0}) : KummerStepGoodReduction :=
  kummer_step_of_hurwitz_restrict_sep hT (kummer_reduction_restricts_of_place_reduction hRP) hSep hRP hRU hRPr

end G
end PadicSections
