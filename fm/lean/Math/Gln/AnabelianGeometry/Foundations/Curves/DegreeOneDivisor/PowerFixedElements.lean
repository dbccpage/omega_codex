import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem mem_valuationSubring_of_pow_fixed {E : Type} [Field E] (w : ValuationSubring E) {Q : ℕ} (hQ : 2 ≤ Q)
    {y : E} (hy : y ^ Q = y) : y ∈ w := by
  by_cases h0 : y = 0
  · rw [h0]; exact w.zero_mem
  rcases w.mem_or_inv_mem y with h | h
  · exact h
  · have h1 : y ^ (Q - 1) = 1 := by
      have : y ^ (Q - 1) * y = 1 * y := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hy, one_mul]
      exact mul_right_cancel₀ h0 this
    have h2 : y = y⁻¹ ^ (Q - 2) := by
      rw [inv_pow]
      have : y ^ (Q - 1) = y ^ (Q - 2) * y := by
        rw [← pow_succ]; congr 1; omega
      rw [this] at h1
      have hne : y ^ (Q - 2) ≠ 0 := pow_ne_zero _ h0
      field_simp
      rw [mul_comm]; exact h1
    rw [h2]; exact w.pow_mem h _

theorem eq_zero_of_pow_fixed_of_valuation_lt_one {E : Type} [Field E] (w : ValuationSubring E) {Q : ℕ} (hQ : 2 ≤ Q)
    {u : E} (hu : u ^ Q = u) (hlt : w.valuation u < 1) : u = 0 := by
  by_contra h0
  have h1 : u ^ (Q - 1) = 1 := by
    have : u ^ (Q - 1) * u = 1 * u := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hu, one_mul]
    exact mul_right_cancel₀ h0 this
  have h2 : w.valuation (u ^ (Q - 1)) = 1 := by rw [h1, map_one]
  rw [map_pow] at h2
  have h3 : w.valuation u ^ (Q - 1) < 1 := pow_lt_one₀ zero_le hlt (by omega)
  rw [h2] at h3
  exact lt_irrefl _ h3

end FunctionFieldLFunctionRoots
end G
end PadicSections
