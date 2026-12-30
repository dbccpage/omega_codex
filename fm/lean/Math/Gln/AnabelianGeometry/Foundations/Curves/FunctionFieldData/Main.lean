import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.IntegralClosureArgument
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.IntegralClosureFinite

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FunctionFieldCuspElement

theorem KSide_holds : AllIntegralClosureFacts := fun X hX =>
  cuspElement_of_integral_generators X hX (transcendental_red_coordinate₂ X hX) (reduction_eval_mem_adjoin_and_ne_zero X hX).1 (yD_ne_zero₂ X hX) (exists_finite_adjoin_integral_elements X hX)

end FunctionFieldCuspElement
end Hzk
end G
end PadicSections
