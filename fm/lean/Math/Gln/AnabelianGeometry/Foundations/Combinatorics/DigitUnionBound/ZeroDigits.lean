import Mathlib

namespace PadicSections
namespace G
namespace DigitGeometricSum

open Finset

theorem digit_of_sum (q : ℕ) (hq : 0 < q) : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ i, i < n → d i < q) →
    ∀ k, k < n → (∑ i ∈ range n, d i * q ^ i) / q ^ k % q = d k := by
  intro n
  induction n with
  | zero => intro d _ k hk; omega
  | succ n ih =>
    intro d hd k hk
    have hS : ∑ i ∈ range (n + 1), d i * q ^ i =
        d 0 + q * ∑ i ∈ range n, d (i + 1) * q ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      rw [add_comm]; congr 1; apply Finset.sum_congr rfl; intro i _; ring
    rw [hS]
    have h0 : d 0 < q := hd 0 (by omega)
    rcases k with _ | k
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · rw [pow_succ, mul_comm (q ^ k) q, ← Nat.div_div_eq_div_mul]
      have : (d 0 + q * ∑ i ∈ range n, d (i + 1) * q ^ i) / q = ∑ i ∈ range n, d (i + 1) * q ^ i := by
        rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt h0, zero_add]
      rw [this]
      exact ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega)) k (by omega)

theorem geom_full (q : ℕ) (hq : 1 ≤ q) : ∀ n : ℕ, ∑ i ∈ range n, (q - 1) * q ^ i + 1 = q ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
    have : q - 1 + 1 = q := by omega
    calc q ^ n + (q - 1) * q ^ n = (q - 1 + 1) * q ^ n := by ring
      _ = q ^ n * q := by rw [this, mul_comm]

theorem zero_digits (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (hn : 1 ≤ n) (d : ℕ → ℕ)
    (hd : ∀ i, i < n → d i < q)
    (h0 : ((∑ i ∈ range n, d i * q ^ i : ℕ) : ZMod (q ^ n - 1)) = 0) :
    (∀ i, i < n → d i = 0) ∨ (∀ i, i < n → d i = q - 1) := by
  have hle : ∀ i ∈ range n, d i * q ^ i ≤ (q - 1) * q ^ i := by
    intro i hi
    exact Nat.mul_le_mul_right _ (by have := hd i (Finset.mem_range.mp hi); omega)
  have hsum : ∑ i ∈ range n, d i * q ^ i ≤ ∑ i ∈ range n, (q - 1) * q ^ i := Finset.sum_le_sum hle
  have hg := geom_full q (by omega) n
  rw [ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨c, hc⟩ := h0
  have hm : 1 ≤ q ^ n - 1 := by
    have : 2 ≤ q ^ n := le_trans hq (by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn)
    omega
  rcases c with _ | c
  · left
    intro i hi
    have hz : ∑ i ∈ range n, d i * q ^ i = 0 := by simpa using hc
    have := (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_range.mpr hi)
    rcases Nat.mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ (by omega))
  · right
    have hge : q ^ n - 1 ≤ ∑ i ∈ range n, d i * q ^ i := by
      rw [hc]; exact Nat.le_mul_of_pos_right _ (by omega)
    have heq : ∑ i ∈ range n, d i * q ^ i = ∑ i ∈ range n, (q - 1) * q ^ i := by omega
    have := (Finset.sum_eq_sum_iff_of_le hle).mp heq
    intro i hi
    have h1 := this i (Finset.mem_range.mpr hi)
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) _) h1

end DigitGeometricSum
end G
end PadicSections
