import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.ChoiceFromField
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldData.Main

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

theorem chEx_holds₂ : NilpotenceDefinitions.IntegralLiftChoiceExists := ChoiceFromFunctionField.choice_exists_of_allIntegralClosureFacts FunctionFieldCuspElement.KSide_holds

end Hzk
end G
end PadicSections
