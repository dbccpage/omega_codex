import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.Necessity
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.SufficiencyFromPullback
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.Pullback
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.ZeroSetDescription

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem no_good_pair_criterion_of_single_field (hW7 : ∀ p l n : ℕ, GoodPairDeleteCommonPart p l n) (hW8 : ∀ p : ℕ, DivisorMovingLemma p)
    (hGen : ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
      ∃ g : ℤ, IsGenus k F g)
    (hDeg : ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
      ∀ Y ∈ Prin k F, Y.deg = 0)
    (hM : ∀ p l n : ℕ, GoodPairMoving p l n) : NoGoodPairCriterion :=
  no_good_pair_criterion_of_both_directions (criterion_necessary_of_delete_common_part hW7) (criterion_sufficient_of_move_pullback_avoiding hM (good_pair_pullback_avoiding_of hW7 hW8 hGen hDeg))

theorem bihomogeneous_criterion_of_single_field (hW7 : ∀ p l n : ℕ, GoodPairDeleteCommonPart p l n) (hW8 : ∀ p : ℕ, DivisorMovingLemma p)
    (hGen : ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
      ∃ g : ℤ, IsGenus k F g)
    (hDeg : ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
      ∀ Y ∈ Prin k F, Y.deg = 0)
    (hM : ∀ p l n : ℕ, GoodPairMoving p l n) (hJ : OddCharBihomogeneousInput) : BihomogeneousCriterion :=
  bihomogeneousCriterion_of_noGoodPairCriterion (no_good_pair_criterion_of_single_field hW7 hW8 hGen hDeg hM) hJ

end G
end PadicSections
