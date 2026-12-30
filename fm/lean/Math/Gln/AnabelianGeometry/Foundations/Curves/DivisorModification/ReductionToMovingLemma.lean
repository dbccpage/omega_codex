import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.RemovingReducedPart
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PowerMultiplication
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.OrderGap

namespace PadicSections
namespace G

def ExactFormAllProperties (p l n : ℕ) : Prop :=
  ExactFormBasicProperties p l n ∧ GoodPairClassInvariance p l n ∧ ExactFormRemoveReducedPart p ∧ GoodPairDeleteCommonPart p l n ∧ DivisorMovingLemma p

theorem exact_form_all_properties_of_general_moving (p l n : ℕ) (h4 : GeneralReducedMember p) (h8 : DivisorMovingLemma p) : ExactFormAllProperties p l n :=
  ⟨exact_form_basic_properties_of_inputs p l n ⟨exactFormPthPowerInvariance_holds p, exact_form_valuation_gap_holds p, h4⟩, goodPairClassInvariance_of_pthPowerInvariance p l n (exactFormPthPowerInvariance_holds p),
    exactFormRemoveReducedPart_of_removePoint p (exactFormRemovePoint_of_valuationGap p (exact_form_valuation_gap_holds p)), goodPairDeleteCommonPart_of_removePoint p l n (exactFormRemovePoint_of_valuationGap p (exact_form_valuation_gap_holds p)), h8⟩

end G
end PadicSections
