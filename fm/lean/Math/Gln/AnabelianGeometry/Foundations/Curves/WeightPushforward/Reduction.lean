import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightB

open B HR

theorem u_add (PP : ValuationSubring Qb) (x y : UnitsGroupRing₂) : uMap PP (x + y) = uMap PP x + uMap PP y := by
  classical
  unfold uMap
  rw [MonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun z => ?_) (fun z n₁ n₂ => ?_)
  · split_ifs <;> simp
  · split_ifs <;> simp [MonoidAlgebra.single_add]

theorem u_zero (PP : ValuationSubring Qb) : uMap PP 0 = 0 := by
  unfold uMap; simp

theorem u_neg (PP : ValuationSubring Qb) (x : UnitsGroupRing₂) : uMap PP (-x) = -uMap PP x := by
  rw [eq_neg_iff_add_eq_zero, ← u_add, neg_add_cancel, u_zero]

theorem u_sub (PP : ValuationSubring Qb) (x y : UnitsGroupRing₂) : uMap PP (x - y) = uMap PP x - uMap PP y := by
  rw [sub_eq_add_neg, u_add, u_neg, ← sub_eq_add_neg]

theorem u_single_nonunit (PP : ValuationSubring Qb) (a : Qbˣ) (h : PP.valuation (a : Qb) ≠ 1) :
    uMap PP (MonoidAlgebra.single a (1 : ℤ)) = 0 := by
  unfold uMap
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · simp [h]
  · split_ifs <;> simp

theorem u_single_eff (PP : ValuationSubring Qb) (a : Qbˣ) :
    (∀ y, 0 ≤ (uMap PP (MonoidAlgebra.single a (1 : ℤ))).coeff y) ∧
    ((uMap PP (MonoidAlgebra.single a (1 : ℤ))).coeff.sum fun _ m => m) ≤ 1 := by
  classical
  unfold uMap
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · by_cases h : PP.valuation (a : Qb) = 1
    · simp only [h, dif_pos]
      refine ⟨fun y => ?_, ?_⟩
      · rw [MonoidAlgebra.coeff_single]
        by_cases hy : unitResidue₂ PP a h = y <;> simp [Finsupp.single_apply, hy]
      · rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
    · simp [h]
  · split_ifs <;> simp

def rk {M : Type} [Monoid M] (e : MonoidAlgebra ℤ M) : ℤ := e.coeff.sum fun _ m => m

theorem rk_add {M : Type} [Monoid M] (e f : MonoidAlgebra ℤ M) : rk (e + f) = rk e + rk f := by
  classical
  unfold rk
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem u_ofUnitsMultiset_eff (PP : ValuationSubring Qb) (A : Multiset Qbˣ) :
    (∀ y, 0 ≤ (uMap PP (ofUnitsMultiset A)).coeff y) ∧ rk (uMap PP (ofUnitsMultiset A)) ≤ A.card := by
  classical
  induction A using Multiset.induction_on with
  | empty =>
    simp only [ofUnitsMultiset, Multiset.map_zero, Multiset.sum_zero, u_zero]
    exact ⟨fun y => by simp, by simp [rk]⟩
  | cons a A ih =>
    have e1 : ofUnitsMultiset (a ::ₘ A) = MonoidAlgebra.single a (1 : ℤ) + ofUnitsMultiset A := by
      simp [ofUnitsMultiset]
    rw [e1, u_add]
    obtain ⟨h1, h2⟩ := u_single_eff PP a
    refine ⟨fun y => ?_, ?_⟩
    · rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact add_nonneg (h1 y) (ih.1 y)
    · rw [rk_add, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm ((A.card : ℕ) : ℤ)]
      exact add_le_add h2 ih.2

end CcGEightB
end G
end PadicSections

end
