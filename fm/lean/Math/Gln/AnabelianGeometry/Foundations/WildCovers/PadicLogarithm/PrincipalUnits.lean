import Mathlib

namespace PadicSections
namespace Y

section PadicPrincipalUnitPowers
variable {q : ℕ} [Fact q.Prime]

theorem norm_prime_lt_one_padicComplex₂ : ‖(q : ℂ_[q])‖ < 1 := by
  have h := PadicComplex.norm_extends' (p := q) (q : ℚ_[q])
  rw [show (q : ℂ_[q]) = ((q : ℚ_[q]) : ℂ_[q]) from
    (map_natCast (algebraMap ℚ_[q] ℂ_[q]) q).symm, h]
  exact Padic.norm_p_lt_one

theorem norm_eq_one_of_principalUnit {x : ℂ_[q]} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖x - 1‖ ≠ ‖(1 : ℂ_[q])‖ := by rw [norm_one]; exact ne_of_lt hx
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
  rw [sub_add_cancel, norm_one, max_eq_right hx.le] at this
  exact this

theorem principalUnit_mul₇ {x y : ℂ_[q]} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  rw [norm_mul, norm_eq_one_of_principalUnit hx, one_mul]; exact hy

theorem principalUnit_inv₂ {x : ℂ_[q]} (hx : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ < 1 := by
  have hn := norm_eq_one_of_principalUnit hx
  have h0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, hn, inv_one, mul_one]; exact hx

theorem principalUnit_pow₄ {x : ℂ_[q]} (hx : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact principalUnit_mul₇ ih hx

theorem principalUnit_zpow₃ {x : ℂ_[q]} (hx : ‖x - 1‖ < 1) (n : ℤ) : ‖x ^ n - 1‖ < 1 := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact principalUnit_pow₄ hx n
  | negSucc n => rw [zpow_negSucc]; exact principalUnit_inv₂ (principalUnit_pow₄ hx _)

theorem add_one_pow_sub_eq_sum_choose (y : ℂ_[q]) (r : ℕ) : (y + 1) ^ (r + 2) - 1 - y ^ (r + 2) =
    ∑ k ∈ Finset.range (r + 1), y ^ (k + 1) * ((r + 2).choose (k + 1) : ℂ_[q]) := by
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right,
    Nat.sub_self]
  ring

theorem principalUnit_of_pow_prime {x : ℂ_[q]} (hx : ‖x ^ q - 1‖ < 1) : ‖x - 1‖ < 1 := by
  have hq := (Fact.out : q.Prime)
  have h1 : ‖x‖ ^ q = 1 := by rw [← norm_pow]; exact norm_eq_one_of_principalUnit hx
  have h2 : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne_zero).1 h1
  have hy1 : ‖x - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) ?_
    rw [h2, norm_neg, norm_one, max_self]
  by_contra hc
  have hy : ‖x - 1‖ = 1 := le_antisymm hy1 (not_lt.1 hc)
  obtain ⟨r, hr⟩ : ∃ r, q = r + 2 := ⟨q - 2, by have := hq.two_le; omega⟩
  have hexp := add_one_pow_sub_eq_sum_choose (x - 1) r
  rw [sub_add_cancel, ← hr] at hexp
  have hS : ‖∑ k ∈ Finset.range (r + 1), (x - 1) ^ (k + 1) * (q.choose (k + 1) : ℂ_[q])‖
      ≤ ‖(q : ℂ_[q])‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) ?_
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨t, ht⟩ := hq.dvd_choose_self (k := k + 1) (by omega) (by omega)
    rw [ht, Nat.cast_mul, norm_mul, norm_mul, norm_pow, hy, one_pow, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ t)
  have e2 : (x - 1) ^ q = (x ^ q - 1) + -(x ^ q - 1 - (x - 1) ^ q) := by ring
  have h3 : ‖(x - 1) ^ q‖ < 1 := by
    rw [e2]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx ?_)
    rw [norm_neg, hexp]
    exact lt_of_le_of_lt hS norm_prime_lt_one_padicComplex₂
  rw [norm_pow, hy, one_pow] at h3
  exact lt_irrefl _ h3

theorem principalUnit_of_pow_prime_pow {x : ℂ_[q]} (m : ℕ) (hx : ‖x ^ (q ^ m) - 1‖ < 1) : ‖x - 1‖ < 1 := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ, pow_mul] at hx
    exact ih (principalUnit_of_pow_prime hx)

end PadicPrincipalUnitPowers

end Y
end PadicSections
