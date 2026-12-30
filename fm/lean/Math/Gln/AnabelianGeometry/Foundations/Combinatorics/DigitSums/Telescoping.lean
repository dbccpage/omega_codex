import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.Defs

namespace PadicSections
namespace G
namespace DigitNearestInteger

open Finset

theorem digit_sum_telescope (Q : ℝ) (θ : ℕ → ℝ) (c : ℕ → ℤ)
    (hc : ∀ i, (c i : ℝ) = Q * θ i - θ (i + 1)) :
    ∀ m : ℕ, ∑ i ∈ range m, (c i : ℝ) * Q ^ (m - 1 - i) = θ 0 * Q ^ m - θ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h1 : ∑ i ∈ range m, (c i : ℝ) * Q ^ (m + 1 - 1 - i)
        = Q * ∑ i ∈ range m, (c i : ℝ) * Q ^ (m - 1 - i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i < m := mem_range.mp hi
      have : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [h1, ih, hc m]
    have : m + 1 - 1 - m = 0 := by omega
    rw [this, pow_zero, pow_succ]; ring

theorem d2_holds : D2 := by
  intro q n hq hn x θ c hper hθ hc
  obtain ⟨z, hz⟩ := hθ 0
  have hQ : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpow : (q : ℝ) ^ n ≥ (q : ℝ) := by
    calc (q : ℝ) ^ n ≥ (q : ℝ) ^ 1 := pow_le_pow_right₀ (by linarith) hn
      _ = q := pow_one _
  have hne : (q : ℝ) ^ n - 1 ≠ 0 := by linarith
  have ht := digit_sum_telescope (q : ℝ) θ c hc n
  have h0 : θ n = θ 0 := by simpa using hper 0
  rw [h0] at ht
  have hS : (∑ i ∈ range n, (c i : ℝ) * (q : ℝ) ^ (n - 1 - i))
      = (x : ℝ) + z * ((q : ℝ) ^ n - 1) := by
    rw [ht, hz, pow_zero, one_mul]
    field_simp
  refine ⟨-z, ?_⟩
  have : ((x - ∑ i ∈ range n, c i * (q : ℤ) ^ (n - 1 - i) : ℤ) : ℝ)
      = (((q : ℤ) ^ n - 1) * (-z) : ℤ) := by
    push_cast
    rw [hS]; ring
  exact_mod_cast this

end DigitNearestInteger
end G
end PadicSections
