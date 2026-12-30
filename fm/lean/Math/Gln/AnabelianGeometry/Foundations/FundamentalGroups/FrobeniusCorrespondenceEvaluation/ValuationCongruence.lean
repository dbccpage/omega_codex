import Mathlib

noncomputable section

namespace PadicSections
namespace G

section
variable {F : Type} [Field F] (W : ValuationSubring F)

theorem valueGroup_eq_one_of_pow_eq_one {a : W.ValueGroup} {m : ℕ} (hm : m ≠ 0) (h : a ^ m = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one' h1 hm))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow' h1 hm))

theorem valuation_pow_sub_pow_lt_one_of_le_one {a b : F} (ha : W.valuation a ≤ 1) (hb : W.valuation b ≤ 1)
    (hab : W.valuation (a - b) < 1) : ∀ i : ℕ, W.valuation (a ^ i - b ^ i) < 1
  | 0 => by simp
  | i + 1 => by
    have e : a ^ (i + 1) - b ^ (i + 1) = a * (a ^ i - b ^ i) + (a - b) * b ^ i := by ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) (valuation_pow_sub_pow_lt_one_of_le_one ha hb hab i)
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' hb i)) hab

theorem valuation_eval_sub_eval_lt_one {a b : F} (ha : W.valuation a ≤ 1) (hb : W.valuation b ≤ 1)
    (hab : W.valuation (a - b) < 1) (P : Polynomial F) (hP : ∀ k, W.valuation (P.coeff k) ≤ 1) :
    W.valuation (P.eval a - P.eval b) < 1 := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero ?_
  intro i _
  rw [← mul_sub, Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hP i)) (valuation_pow_sub_pow_lt_one_of_le_one W ha hb hab i)

end

end G
end PadicSections
