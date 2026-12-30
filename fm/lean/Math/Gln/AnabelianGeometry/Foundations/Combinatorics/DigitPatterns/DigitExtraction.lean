import Mathlib

namespace PadicSections
namespace G
namespace DigitExtraction

open Finset

theorem mod_two (a n : ℕ) (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem sum_le (q : ℕ) (hq : 1 ≤ q) (e : ℕ → ℕ) (he : ∀ i, e i < q) (n : ℕ) :
    ∑ i ∈ range n, e i * q ^ i ≤ q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : e n * q ^ n ≤ (q - 1) * q ^ n := Nat.mul_le_mul_right _ (by have := he n; omega)
    have h2 : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
    have h3 : (q - 1) * q ^ n + q ^ n = q ^ n * q := by
      rw [mul_comm (q ^ n) q]; rw [← Nat.succ_mul]; congr 1; omega
    omega

theorem div_shift (q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℕ) (hf : f 0 < q) (m : ℕ) :
    (∑ i ∈ range (m + 1), f i * q ^ i) / q = ∑ i ∈ range m, f (i + 1) * q ^ i := by
  rw [sum_range_succ']
  have : ∑ i ∈ range m, f (i + 1) * q ^ (i + 1) = q * ∑ i ∈ range m, f (i + 1) * q ^ i := by
    rw [mul_sum]; congr 1; ext i; ring
  rw [this, pow_zero, mul_one, add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hf, zero_add]

theorem mod_base (q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℕ) (hf : f 0 < q) (m : ℕ) :
    (∑ i ∈ range (m + 1), f i * q ^ i) % q = f 0 := by
  rw [sum_range_succ']
  have : ∑ i ∈ range m, f (i + 1) * q ^ (i + 1) = q * ∑ i ∈ range m, f (i + 1) * q ^ i := by
    rw [mul_sum]; congr 1; ext i; ring
  rw [this, pow_zero, mul_one, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]

theorem digit (q : ℕ) (hq : 1 ≤ q) (e : ℕ → ℕ) (he : ∀ i, e i < q) :
    ∀ (x n : ℕ), x < n → (∑ i ∈ range n, e i * q ^ i) / q ^ x % q = e x := by
  intro x
  induction x generalizing e with
  | zero =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_zero, Nat.div_one]; exact mod_base q hq e (he 0) m
  | succ x ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ', ← Nat.div_div_eq_div_mul, div_shift q hq e (he 0) m]
    exact ih (fun i => e (i + 1)) (fun i => he _) m (by omega)

end DigitExtraction
end G
end PadicSections
