import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.ArtinSchreierIteration

namespace PadicSections
namespace G

theorem sum_range_two_mul_pow_prime_pow_split {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p] (w : K) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), w ^ (p ^ j) =
      ∑ i ∈ Finset.range m, w ^ ((p ^ 2) ^ i) + (∑ i ∈ Finset.range m, w ^ ((p ^ 2) ^ i)) ^ p := by
  rw [sum_pow_char]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 : w ^ (p ^ 2) ^ k = w ^ p ^ (2 * k) := by rw [← pow_mul]
    have e2 : (w ^ (p ^ 2) ^ k) ^ p = w ^ p ^ (2 * k + 1) := by rw [← pow_mul, ← pow_mul, pow_succ]
    rw [e1, ← e2, e1]; ring

theorem pow_add_eq_self_iff_trace_eq_neg {K : Type} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p] (y w a : K)
    (hy : y ^ p - y = w) (m : ℕ) :
    (y ^ ((p ^ 2) ^ m) + a = y ↔
      ∑ i ∈ Finset.range m, w ^ ((p ^ 2) ^ i) + (∑ i ∈ Finset.range m, w ^ ((p ^ 2) ^ i)) ^ p = -a) := by
  have hy' : y ^ p = y + w := by rw [← hy]; ring
  rw [← pow_mul, pow_prime_pow_eq_add_sum_of_artinSchreier p y w hy' (2 * m), sum_range_two_mul_pow_prime_pow_split p w m]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

theorem mul_pow_eq_self_iff_norm_eq_inv {K : Type} [Field K] (N m : ℕ) (ζ z : K) (hz : z ≠ 0) (hζ : ζ ≠ 0) :
    (ζ * z ^ ((N + 1) ^ m) = z ↔ ∏ i ∈ Finset.range m, (z ^ N) ^ ((N + 1) ^ i) = ζ⁻¹) := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, ← mul_geom_sum_succ_add_one N m, pow_succ]
  constructor
  · intro h
    have h2 : (ζ * z ^ (N * ∑ i ∈ Finset.range m, (N + 1) ^ i)) * z = 1 * z := by
      rw [one_mul, mul_assoc]; exact h
    exact eq_inv_of_mul_eq_one_right (mul_right_cancel₀ hz h2)
  · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ hζ, one_mul]

theorem pow_pow_succ_pow_eq_self_of_prod_eq_inv {K : Type} [Field K] (N m : ℕ) (ζ z : K) (hζN : ζ ^ N = 1)
    (h : ∏ i ∈ Finset.range m, (z ^ N) ^ ((N + 1) ^ i) = ζ⁻¹) :
    (z ^ N) ^ ((N + 1) ^ m) = z ^ N := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul] at h
  rw [← mul_geom_sum_succ_add_one N m, pow_succ, ← pow_mul, mul_comm N, pow_mul, h, inv_pow, hζN, inv_one,
    one_mul]

end G
end PadicSections
