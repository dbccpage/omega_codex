import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.VaryingFirstEntry
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.VaryingSecondEntry
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.LongReducedDivisors
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Main02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Main
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.GeneralReducedMember

namespace PadicSections
namespace G

theorem exactFormBihomogeneousLocus_of_isOddCharFunctionField (p : ℕ) :
    ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F → ExactFormBihomogeneousLocus k F p := by
  intro k F _ _ _ hS
  exact j0Full p hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.2

theorem good_pair_moving_holds (p l n : ℕ) : GoodPairMoving p l n :=
  good_pair_moving_of_slot_moves p l n (first_slot_move_of p l n (exactFormBihomogeneousLocus_of_isOddCharFunctionField p) (generalReducedMember_holds p))
    (second_slot_move_of p l n (exactFormBihomogeneousLocus_of_isOddCharFunctionField p) (generalReducedMember_holds p)) (exists_long_reduced_divisor_of p (generalReducedMember_holds p))
    (exact_form_all_properties_holds p l n).2.2.2.1

end G
end PadicSections
