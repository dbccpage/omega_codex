import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.KeyRelation
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.NetLemmas

namespace PadicSections
namespace G

theorem netReducedOfDenominator_holds : PadicSections.G.NetReducedOfDenominator := by
  intro k _ N s hs
  exact vectorNetData_red_of_eval_denominator_ne_zero N s hs

end G
end PadicSections
