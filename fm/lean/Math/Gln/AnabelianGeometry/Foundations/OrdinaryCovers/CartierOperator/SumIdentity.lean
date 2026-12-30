import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.SeriesAndLogarithmicForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem choose_succ_div_mul_succ_of_prime (n i : ℕ) (hi : i < n) (hp : (n + 1).Prime) :
    (n + 1).choose (i + 1) / (n + 1) * (i + 1) = n.choose i := by
  have hd : n + 1 ∣ (n + 1).choose (i + 1) := hp.dvd_choose_self (Nat.succ_ne_zero i) (by omega)
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
  have e := Nat.add_one_mul_choose_eq n i
  rw [hc] at e
  have : (n + 1) * (c * (i + 1)) = (n + 1) * n.choose i := by rw [e]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) this

theorem choose_succ_div_mul_sub_of_prime (n i : ℕ) (hi : i < n) (hp : (n + 1).Prime) :
    (n + 1).choose (i + 1) / (n + 1) * (n - i) = n.choose (i + 1) := by
  have hd : n + 1 ∣ (n + 1).choose (i + 1) := hp.dvd_choose_self (Nat.succ_ne_zero i) (by omega)
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
  have e := Nat.choose_mul_succ_eq n (i + 1)
  rw [hc, show n + 1 - (i + 1) = n - i by omega] at e
  have : (n + 1) * (c * (n - i)) = (n + 1) * n.choose (i + 1) := by rw [mul_comm _ (n + 1)] at e; rw [e]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) this

theorem add_pow_smul_differential_identity {k F : Type u} [Field k] [Field F] [Algebra k F] (n : ℕ) (hp : (n + 1).Prime)
    (x y : F) :
    (x + y) ^ n • dd (k := k) (x + y) = x ^ n • dd (k := k) x + y ^ n • dd (k := k) y +
      dd (k := k) (∑ i ∈ Finset.range n, ((n + 1).choose (i + 1) / (n + 1)) • (x ^ (i + 1) * y ^ (n - i))) := by
  have hX : ∑ i ∈ Finset.range n, (n.choose i : F) * (x ^ i * y ^ (n - i)) = (x + y) ^ n - x ^ n := by
    rw [eq_sub_iff_add_eq, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
      Nat.cast_one, mul_one, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hY : ∑ i ∈ Finset.range n, (n.choose (i + 1) : F) * (x ^ (i + 1) * y ^ (n - (i + 1))) =
      (x + y) ^ n - y ^ n := by
    rw [eq_sub_iff_add_eq, add_pow, Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero,
      pow_zero, Nat.cast_one, mul_one, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdP : dd (k := k) (∑ i ∈ Finset.range n, ((n + 1).choose (i + 1) / (n + 1)) • (x ^ (i + 1) * y ^ (n - i))) =
      (∑ i ∈ Finset.range n, (n.choose i : F) * (x ^ i * y ^ (n - i))) • dd (k := k) x +
      (∑ i ∈ Finset.range n, (n.choose (i + 1) : F) * (x ^ (i + 1) * y ^ (n - (i + 1)))) • dd (k := k) y := by
    show (KaehlerDifferential.D k F) _ = _
    rw [map_sum, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i < n := Finset.mem_range.1 hi
    have e1 : ((((n + 1).choose (i + 1) / (n + 1) : ℕ) : F)) * ((i + 1 : ℕ) : F) = (n.choose i : F) := by
      rw [← Nat.cast_mul, choose_succ_div_mul_succ_of_prime n i hin hp]
    have e2 : ((((n + 1).choose (i + 1) / (n + 1) : ℕ) : F)) * ((n - i : ℕ) : F) = (n.choose (i + 1) : F) := by
      rw [← Nat.cast_mul, choose_succ_div_mul_sub_of_prime n i hin hp]
    rw [map_nsmul, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
      Nat.add_sub_cancel, show n - i - 1 = n - (i + 1) by omega]
    simp only [← Nat.cast_smul_eq_nsmul F, smul_smul, smul_add]
    rw [add_comm]
    congr 1
    · congr 1
      linear_combination (y ^ (n - i) * x ^ i) * e1
    · congr 1
      linear_combination (x ^ (i + 1) * y ^ (n - (i + 1))) * e2
  rw [hdP, hX, hY, sub_smul, sub_smul]
  show (x + y) ^ n • (KaehlerDifferential.D k F) (x + y) = _
  rw [map_add, smul_add]
  abel

end Z
end PadicSections
