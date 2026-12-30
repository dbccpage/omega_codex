import Mathlib

namespace PadicSections
namespace H

theorem card_filter_mul_le_eq_div_add_one (q n N : ℕ) (hq : 0 < q) (hN : N ≤ n) :
    ((Finset.range (n + 1)).filter (fun i => q * i ≤ N)).card = N / q + 1 := by
  have : (Finset.range (n + 1)).filter (fun i => q * i ≤ N) = Finset.range (N / q + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      have : i ≤ N / q := (Nat.le_div_iff_mul_le hq).2 (by rw [mul_comm]; exact h)
      omega
    · intro h
      have h1 : i ≤ N / q := by omega
      have h2 : i * q ≤ N := (Nat.le_div_iff_mul_le hq).1 h1
      have h3 : N / q ≤ N := Nat.div_le_self N q
      exact ⟨by omega, by rw [mul_comm]; exact h2⟩
  rw [this, Finset.card_range]

theorem card_pairs_weight_le (q h m n : ℕ) (hq : q = 2 * h + 1) (hn : n = 2 * q * (m + 1)) :
    ((Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin q))).filter
      (fun x => q * x.1 + 2 * (x.2 : ℕ) ≤ n)).card = n + 1 - h := by
  rw [Finset.card_filter, Finset.sum_product_right]
  have hin : ∀ j : Fin q, (∑ i ∈ Finset.range (n + 1),
      if q * i + 2 * (j : ℕ) ≤ n then 1 else 0) = (n - 2 * (j : ℕ)) / q + 1 := by
    intro j
    rw [← Finset.card_filter]
    have hj : 2 * (j : ℕ) ≤ n := by
      have := j.isLt
      rw [hn]
      nlinarith
    rw [← card_filter_mul_le_eq_div_add_one q n (n - 2 * j) (by omega) (by omega)]
    congr 1
    apply Finset.filter_congr
    intro i _
    generalize q * i = w
    omega
  rw [Finset.sum_congr rfl (fun j _ => hin j),
    Fin.sum_univ_eq_sum_range (fun j => (n - 2 * j) / q + 1) q]
  subst hq
  subst hn
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (h + 1))
    (by omega : h + 1 ≤ 2 * h + 1), ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1)
    (by omega : 1 ≤ h + 1)]
  have e0 : ∀ j ∈ Finset.Ico 0 1, (2 * (2 * h + 1) * (m + 1) - 2 * j) / (2 * h + 1) + 1 =
      2 * m + 3 := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hA : 2 * (2 * h + 1) * (m + 1) = (2 * m + 2) * (2 * h + 1) := by ring
    rw [Nat.mul_zero, Nat.sub_zero, hA, Nat.mul_div_cancel _ (by omega)]
  have e1 : ∀ j ∈ Finset.Ico 1 (h + 1), (2 * (2 * h + 1) * (m + 1) - 2 * j) / (2 * h + 1) + 1 =
      2 * m + 2 := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hA : 2 * (2 * h + 1) * (m + 1) = (2 * m + 1) * (2 * h + 1) + (2 * h + 1) := by ring
    have hB : (2 * m + 1 + 1) * (2 * h + 1) = (2 * m + 1) * (2 * h + 1) + (2 * h + 1) := by ring
    rw [Nat.div_eq_of_lt_le (k := 2 * m + 1)]
    · rw [hA]; generalize (2 * m + 1) * (2 * h + 1) = A; omega
    · rw [hA, hB]; generalize (2 * m + 1) * (2 * h + 1) = A; omega
  have e2 : ∀ j ∈ Finset.Ico (h + 1) (2 * h + 1),
      (2 * (2 * h + 1) * (m + 1) - 2 * j) / (2 * h + 1) + 1 = 2 * m + 1 := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hA : 2 * (2 * h + 1) * (m + 1) = (2 * m) * (2 * h + 1) + 2 * (2 * h + 1) := by ring
    have hB : (2 * m + 1) * (2 * h + 1) = (2 * m) * (2 * h + 1) + (2 * h + 1) := by ring
    rw [Nat.div_eq_of_lt_le (k := 2 * m)]
    · rw [hA]; generalize (2 * m) * (2 * h + 1) = A; omega
    · rw [hA, hB]; generalize (2 * m) * (2 * h + 1) = A; omega
  rw [Finset.sum_congr rfl e0, Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have key : (1 - 0) * (2 * m + 3) + (h + 1 - 1) * (2 * m + 2) + (2 * h + 1 - (h + 1)) * (2 * m + 1)
      + h = 2 * (2 * h + 1) * (m + 1) + 1 := by
    rw [show h + 1 - 1 = h by omega, show 2 * h + 1 - (h + 1) = h by omega]
    ring
  omega

end H
end PadicSections
