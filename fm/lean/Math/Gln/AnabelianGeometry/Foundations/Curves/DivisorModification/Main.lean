import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.ReductionToMovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.GeneralReducedMember
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.MovingOffFiniteSet

namespace PadicSections
namespace G

theorem exact_form_all_properties_holds (p l n : ℕ) : ExactFormAllProperties p l n :=
  exact_form_all_properties_of_general_moving p l n (generalReducedMember_holds p) (divisorMovingLemma_holds p)

end G
end PadicSections
