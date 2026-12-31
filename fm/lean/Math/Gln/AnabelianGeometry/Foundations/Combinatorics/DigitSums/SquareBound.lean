import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.Defs

namespace PadicSections
namespace G
namespace DigitNearestInteger

open Finset

theorem abs_digit_le_add_one_div_two (q : ℕ) (θ : ℕ → ℝ) (c : ℕ → ℤ)
    (hθ : ∀ i, -1/2 ≤ θ i ∧ θ i < 1/2)
    (hc : ∀ i, (c i : ℝ) = q * θ i - θ (i + 1)) (i : ℕ) :
    |(c i : ℝ)| ≤ ((q : ℝ) + 1) / 2 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨h1, h2⟩ := hθ i
  obtain ⟨h3, h4⟩ := hθ (i + 1)
  have e1 := mul_nonneg hq (by linarith : (0:ℝ) ≤ θ i + 1/2)
  have e2 := mul_nonneg hq (by linarith : (0:ℝ) ≤ 1/2 - θ i)
  rw [hc i, abs_le]
  constructor <;> nlinarith

theorem one_le_four_mul_sq_mul_sq_of_digit_ne_zero (q : ℕ) (θ : ℕ → ℝ) (c : ℕ → ℤ)
    (hθ : ∀ i, -1/2 ≤ θ i ∧ θ i < 1/2)
    (hc : ∀ i, (c i : ℝ) = q * θ i - θ (i + 1)) (i : ℕ) (hi : c i ≠ 0) :
    1 ≤ 4 * (q : ℝ) ^ 2 * θ i ^ 2 := by
  have h1 : (1 : ℤ) ≤ |c i| := Int.one_le_abs hi
  have h1' : (1 : ℝ) ≤ |(c i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast h1
  rw [hc i] at h1'
  have hb : |θ (i + 1)| ≤ 1/2 := by
    obtain ⟨h3, h4⟩ := hθ (i + 1)
    rw [abs_le]; constructor <;> linarith
  have htri : |(q : ℝ) * θ i - θ (i + 1)| ≤ |(q : ℝ) * θ i| + |θ (i + 1)| := abs_sub _ _
  have ha : (1 : ℝ) / 2 ≤ |(q : ℝ) * θ i| := by linarith
  have hsq : ((1 : ℝ) / 2) ^ 2 ≤ |(q : ℝ) * θ i| ^ 2 := by
    have := abs_nonneg ((q : ℝ) * θ i)
    nlinarith
  rw [sq_abs, mul_pow] at hsq
  nlinarith

theorem d3_holds : D3 := by
  intro q n C hq θ c hθ hc hC
  refine ⟨fun i => ?_, ?_⟩
  · have h := abs_digit_le_add_one_div_two q θ c hθ hc i
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : |(c i : ℝ)| ≤ (q : ℝ) := by linarith
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  · set S := (range n).filter fun i => c i ≠ 0 with hS
    have hK : (0 : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by positivity
    calc (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, 4 * (q : ℝ) ^ 2 * θ i ^ 2 := by
          apply sum_le_sum
          intro i hi
          rw [hS, mem_filter] at hi
          exact one_le_four_mul_sq_mul_sq_of_digit_ne_zero q θ c hθ hc i hi.2
      _ ≤ ∑ i ∈ range n, 4 * (q : ℝ) ^ 2 * θ i ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro i _ _
          positivity
      _ = 4 * (q : ℝ) ^ 2 * ∑ i ∈ range n, θ i ^ 2 := by rw [mul_sum]
      _ ≤ 4 * (q : ℝ) ^ 2 * C := mul_le_mul_of_nonneg_left hC hK

end DigitNearestInteger
end G
end PadicSections
