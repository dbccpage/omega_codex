import Mathlib

namespace PadicSections
namespace G
namespace Hzk

theorem abs_sum_mul_pow_le_mul_pow_sub_one (q B : ℤ) (hq : 0 ≤ q) (b : ℕ → ℤ) (hb : ∀ j, |b j| ≤ B * (q - 1)) :
    ∀ m : ℕ, |∑ j ∈ Finset.range m, b j * q ^ j| ≤ B * (q ^ m - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hp : 0 ≤ q ^ m := pow_nonneg hq m
    have h1 : |b m * q ^ m| ≤ B * (q - 1) * q ^ m := by
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (hb m) hp
    calc |∑ j ∈ Finset.range m, b j * q ^ j + b m * q ^ m|
        ≤ |∑ j ∈ Finset.range m, b j * q ^ j| + |b m * q ^ m| := abs_add_le _ _
      _ ≤ B * (q ^ m - 1) + B * (q - 1) * q ^ m := add_le_add ih h1
      _ = B * (q ^ (m + 1) - 1) := by ring

theorem isCoprime_pow_pow_sub_one (q : ℤ) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : IsCoprime (q ^ k) (q ^ n - 1) := by
  apply IsCoprime.pow_left
  refine ⟨q ^ (n - 1), -1, ?_⟩
  have : q ^ n = q ^ (n - 1) * q := by rw [← pow_succ]; congr 1; omega
  rw [this]; ring

theorem exists_bounded_carry_seq_of_dvd_digit_sum (q : ℤ) (hq : 2 ≤ q) (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ) (B : ℤ)
    (ha : ∀ j, |a j| ≤ B * (q - 1))
    (hdiv : q ^ n - 1 ∣ ∑ j ∈ Finset.range n, a j * q ^ j) :
    ∃ e : ℕ → ℤ, (∀ k, k ≤ n → |e k| ≤ B) ∧ ∀ k, k < n → q * e (k + 1) = e k + a k := by
  obtain ⟨c, hc⟩ := hdiv
  have hq0 : 0 < q := by omega
  set N := q ^ n - 1 with hN
  have hNpos : 0 < N := by
    have : q ^ 1 ≤ q ^ n := pow_le_pow_right₀ (by omega) hn
    simp at this; omega
  let T : ℕ → ℤ := fun k => ∑ j ∈ Finset.range k, a j * q ^ j
  have hsplit : ∀ k, k ≤ n → ∑ j ∈ Finset.range n, a j * q ^ j =
      T k + q ^ k * ∑ j ∈ Finset.range (n - k), a (k + j) * q ^ j := by
    intro k hk
    have h := Finset.sum_range_add (fun j => a j * q ^ j) k (n - k)
    rw [show k + (n - k) = n by omega] at h
    rw [h, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]; ring
  have hdvd : ∀ k, k ≤ n → q ^ k ∣ c + T k := by
    intro k hk
    have key : N * (c + T k) = q ^ k * (∑ j ∈ Finset.range (n - k), a (k + j) * q ^ j
        + q ^ (n - k) * T k) := by
      have e1 := hsplit k hk
      have e2 : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add]; congr 1; omega
      rw [hc] at e1
      linear_combination e1 + T k * hN - T k * e2
    have : q ^ k ∣ (c + T k) * N := by rw [mul_comm, key]; exact dvd_mul_right _ _
    exact (isCoprime_pow_pow_sub_one q n hn k).dvd_of_dvd_mul_right this
  refine ⟨fun k => (c + T k) / q ^ k, ?_, ?_⟩
  · intro k hk
    have hm : q ^ k * ((c + T k) / q ^ k) = c + T k := Int.mul_ediv_cancel' (hdvd k hk)
    have key : N * (c + T k) = q ^ k * (∑ j ∈ Finset.range (n - k), a (k + j) * q ^ j
        + q ^ (n - k) * T k) := by
      have e1 := hsplit k hk
      have e2 : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add]; congr 1; omega
      rw [hc] at e1
      linear_combination e1 + T k * hN - T k * e2
    have hpk : 0 < q ^ k := pow_pos hq0 k
    have hR : N * ((c + T k) / q ^ k) = ∑ j ∈ Finset.range (n - k), a (k + j) * q ^ j
        + q ^ (n - k) * T k := by
      apply mul_left_cancel₀ (ne_of_gt hpk)
      linear_combination key + N * hm
    have g1 := abs_sum_mul_pow_le_mul_pow_sub_one q B hq0.le (fun j => a (k + j)) (fun j => ha _) (n - k)
    have g2 := abs_sum_mul_pow_le_mul_pow_sub_one q B hq0.le a ha k
    have hpnk : 0 < q ^ (n - k) := pow_pos hq0 _
    have e2 : q ^ (n - k) * q ^ k = q ^ n := by rw [← pow_add]; congr 1; omega
    have hb : |N * ((c + T k) / q ^ k)| ≤ B * N := by
      rw [hR]
      calc _ ≤ |∑ j ∈ Finset.range (n - k), a (k + j) * q ^ j| + |q ^ (n - k) * T k| :=
            abs_add_le _ _
        _ ≤ B * (q ^ (n - k) - 1) + q ^ (n - k) * (B * (q ^ k - 1)) := by
            rw [abs_mul, abs_of_pos hpnk]
            exact add_le_add g1 (mul_le_mul_of_nonneg_left g2 hpnk.le)
        _ = B * N := by rw [hN]; linear_combination B * e2
    rw [abs_mul, abs_of_pos hNpos] at hb
    show |(c + T k) / q ^ k| ≤ B
    nlinarith
  · intro k hk
    have hm1 : q ^ k * ((c + T k) / q ^ k) = c + T k := Int.mul_ediv_cancel' (hdvd k hk.le)
    have hm2 : q ^ (k + 1) * ((c + T (k + 1)) / q ^ (k + 1)) = c + T (k + 1) :=
      Int.mul_ediv_cancel' (hdvd (k + 1) hk)
    have hT : T (k + 1) = T k + a k * q ^ k := Finset.sum_range_succ _ _
    have hpk : 0 < q ^ k := pow_pos hq0 k
    show q * ((c + T (k + 1)) / q ^ (k + 1)) = (c + T k) / q ^ k + a k
    apply mul_left_cancel₀ (ne_of_gt hpk)
    have hp : q ^ (k + 1) = q ^ k * q := pow_succ q k
    linear_combination hm2 - hm1 + hT - ((c + T (k + 1)) / q ^ (k + 1)) * hp

end Hzk
end G
end PadicSections
