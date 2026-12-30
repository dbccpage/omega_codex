import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.Valuations

noncomputable section

namespace PadicSections
namespace G
namespace RootProductValuationRatio

open B

theorem prod_ite {α M : Type*} [CommMonoid M] (Q : α → Prop) [DecidablePred Q] (c : M)
    (s : Multiset α) : (s.map fun a => if Q a then c else 1).prod = c ^ (s.filter Q).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.filter_cons]
    split_ifs with h
    · rw [Multiset.singleton_add, Multiset.card_cons, pow_succ, mul_comm]
    · rw [zero_add, one_mul]

theorem val_ratio (p : ℕ) (hp : p.Prime) (PP : ValuationSubring HR.Qb)
    (hv : PP.valuation (p : HR.Qb) < 1) (P : Polynomial ℤ) (hP : P.Monic) (j : ℕ) (hj : 1 ≤ j)
    (hroot : ∀ α ∈ (P.map (Int.castRingHom HR.Qb)).roots, PP.valuation α = 1 →
      PP.valuation (α ^ j - 1) < PP.valuation (p : HR.Qb)) :
    PP.valuation (((P.map (Int.castRingHom HR.Qb)).roots.map (fun α => 1 - α ^ (j * p))).prod) =
      PP.valuation (p : HR.Qb) ^
          (((P.map (Int.castRingHom HR.Qb)).roots.filter fun a => PP.valuation a = 1).card) *
        PP.valuation (((P.map (Int.castRingHom HR.Qb)).roots.map (fun α => 1 - α ^ j)).prod) := by
  rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  have key : ∀ α ∈ (P.map (Int.castRingHom HR.Qb)).roots,
      (PP.valuation ∘ fun α => 1 - α ^ (j * p)) α =
        (fun α => (if PP.valuation α = 1 then PP.valuation (p : HR.Qb) else 1) *
          (PP.valuation ∘ fun α => 1 - α ^ j) α) α := by
    intro α hα
    simp only [Function.comp]
    have hle : PP.valuation α ≤ 1 :=
      (PP.valuation_le_one_iff α).2 (ValuationOverRationalPrime.root_mem PP P hP α hα)
    split_ifs with hu
    · rw [Valuation.map_sub_swap, pow_mul, ValuationOverRationalPrime.pow_p_eq PP p hv _ (hroot α hα hu),
        Valuation.map_sub_swap]
    · have hlt : PP.valuation α < 1 := lt_of_le_of_ne hle hu
      rw [ValuationOverRationalPrime.one_sub_nonunit PP α hlt _ (Nat.mul_pos hj hp.pos).ne', ValuationOverRationalPrime.one_sub_nonunit PP α hlt _
        (by omega), one_mul]
  rw [Multiset.map_congr rfl key, Multiset.prod_map_mul, prod_ite]

end RootProductValuationRatio
end G
end PadicSections
