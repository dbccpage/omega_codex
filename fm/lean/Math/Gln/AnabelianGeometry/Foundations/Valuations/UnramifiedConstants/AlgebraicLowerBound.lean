import Mathlib

namespace PadicSections
namespace G

open Polynomial

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem one_coeff (W : ValuationSubring A) {t : E} (ht0 : t ≠ 0)
    (hvt : W.valuation (algebraMap E A t) < 1)
    (hU : ∀ e : E, e ≠ 0 → ∃ k : ℤ, W.valuation (algebraMap E A e) = W.valuation (algebraMap E A t) ^ k)
    (a : E) : ∃ n : ℕ, ∀ n' : ℕ, n ≤ n' →
      W.valuation (algebraMap E A a) * W.valuation (algebraMap E A t) ^ n' < 1 := by
  set T := W.valuation (algebraMap E A t) with hT
  have hT0 : T ≠ 0 := by rw [hT]; simpa using ht0
  by_cases ha : a = 0
  · exact ⟨0, fun n' _ => by rw [ha, map_zero, map_zero, zero_mul]; exact zero_lt_one⟩
  obtain ⟨z, hz⟩ := hU a ha
  refine ⟨(1 - z).toNat, fun n' hn' => ?_⟩
  have hj : 1 ≤ z + (n' : ℤ) := by
    have := Int.self_le_toNat (1 - z)
    omega
  rw [hz, ← zpow_natCast, ← zpow_add₀ hT0]
  rw [show z + (n' : ℤ) = ((z + n').toNat : ℤ) by rw [Int.toNat_of_nonneg (by omega)], zpow_natCast]
  exact pow_lt_one₀ zero_le hvt (by omega)

theorem exists_forall_valuation_mul_pow_lt_one (W : ValuationSubring A) {t : E} (ht0 : t ≠ 0)
    (hvt : W.valuation (algebraMap E A t) < 1)
    (hU : ∀ e : E, e ≠ 0 → ∃ k : ℤ, W.valuation (algebraMap E A e) = W.valuation (algebraMap E A t) ^ k)
    (f : ℕ → E) : ∀ m : ℕ, ∃ n : ℕ, ∀ k < m,
      W.valuation (algebraMap E A (f k)) * W.valuation (algebraMap E A t) ^ n < 1 := by
  intro m
  induction m with
  | zero => exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨n1, h1⟩ := ih
    obtain ⟨n2, h2⟩ := one_coeff W ht0 hvt hU (f m)
    refine ⟨n1 + n2, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · refine lt_of_le_of_lt ?_ (h1 k hk)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one' hvt.le (by omega)) zero_le
    · exact h2 _ (by omega)

end G
end PadicSections
