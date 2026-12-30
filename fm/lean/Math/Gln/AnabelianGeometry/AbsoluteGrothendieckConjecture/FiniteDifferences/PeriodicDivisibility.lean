import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements

open Finset

namespace AbsoluteGrothendieck

theorem iter_periodic {R : Type*} [CommRing R] (c : R) (g : R → R)
    (hg : ∀ x, g (x + c) = g x) (m : ℕ) (x : R) :
    (fwdDiff 1)^[m] g (x + c) = (fwdDiff 1)^[m] g x := by
  rw [← fwdDiff_iter_comp_add]
  have h : (fun r => g (r + c)) = g := funext hg
  rw [h]

theorem key_pow_div_dvd_fwdDiff_iterate_of_periodic {R : Type*} [CommRing R] (p : R) (q : ℕ) (hq : 0 < q)
    (hpq : ∀ i, 0 < i → i < q → p ∣ (q.choose i : R)) (g : R → R)
    (hg : ∀ x, g (x + q) = g x) :
    ∀ n x, p ^ (n / q) ∣ (fwdDiff 1)^[n] g x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x
  by_cases hn : n < q
  · rw [Nat.div_eq_of_lt hn, pow_zero]; exact one_dvd _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + q := ⟨n - q, by omega⟩
  have hG : ∀ y, (fwdDiff (1 : R))^[m] g (y + q) = (fwdDiff (1 : R))^[m] g y :=
    iter_periodic (q : R) g hg m
  have hN := shift_eq_sum_fwdDiff_iter (1 : R) ((fwdDiff (1 : R))^[m] g) q x
  have hiter : ∀ k, (fwdDiff (1 : R))^[k] ((fwdDiff (1 : R))^[m] g) x
      = (fwdDiff (1 : R))^[k + m] g x := by
    intro k; rw [← Function.iterate_add_apply]
  simp only [nsmul_eq_mul, mul_one] at hN
  rw [hG] at hN
  simp only [hiter] at hN
  rw [sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot hq] at hN
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add] at hN
  have key : (fwdDiff (1 : R))^[m + q] g x
      = -∑ k ∈ Ico 1 q, (q.choose k : R) * (fwdDiff (1 : R))^[k + m] g x := by
    rw [add_comm m q]
    linear_combination -hN
  have hd : (m + q) / q = m / q + 1 := Nat.add_div_right m hq
  rw [key, hd, pow_succ']
  apply dvd_neg.mpr
  apply dvd_sum
  intro k hk
  rw [mem_Ico] at hk
  apply mul_dvd_mul (hpq k (by omega) hk.2)
  exact (pow_dvd_pow p (Nat.div_le_div_right (by omega))).trans (ih (k + m) (by omega) x)

end AbsoluteGrothendieck
