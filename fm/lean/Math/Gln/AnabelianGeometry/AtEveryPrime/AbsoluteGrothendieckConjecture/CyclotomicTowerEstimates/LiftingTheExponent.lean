import Mathlib


namespace AbsoluteGrothendieck.Q2
variable {p : ℕ} [hp : Fact p.Prime]

theorem inv_prime_sq_le_inv_prime : ((p : ℝ) ^ 2)⁻¹ ≤ (p : ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast hp.out.pos) (le_self_pow₀ (by exact_mod_cast hp.out.one_le) two_ne_zero)

theorem prime_zpow_neg_le_inv_prime_sq {n : ℕ} (hn : 2 ≤ n) : (p : ℝ) ^ (-(n : ℤ)) ≤ ((p : ℝ) ^ 2)⁻¹ := by
  rw [zpow_neg, zpow_natCast]
  exact inv_anti₀ (pow_pos (by exact_mod_cast hp.out.pos) 2) (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) hn)

theorem inv_prime_sq_lt_inv_prime : ((p : ℝ) ^ 2)⁻¹ < (p : ℝ)⁻¹ := inv_strictAnti₀ (by exact_mod_cast hp.out.pos) (lt_self_pow₀ (by exact_mod_cast hp.out.one_lt) one_lt_two)

theorem lifting_the_exponent_norm_pow_prime_sub_one (a : ℤ_[p]) (ha : ‖a - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹) :
    ‖a ^ p - 1‖ = (p : ℝ)⁻¹ * ‖a - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  congr 1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbound : ‖(∑ i ∈ Finset.range p, a ^ i) - p‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
    rw [show (∑ i ∈ Finset.range p, a ^ i) - p = ∑ i ∈ Finset.range p, (a ^ i - 1) by simp [Finset.sum_sub_distrib]]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [← geom_sum_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ha
  have hlt : ((p : ℝ) ^ 2)⁻¹ < ‖(p : ℤ_[p])‖ := by
    rw [PadicInt.norm_p]
    apply inv_strictAnti₀ hp0
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    nlinarith
  have : ∑ i ∈ Finset.range p, a ^ i = (p : ℤ_[p]) + ((∑ i ∈ Finset.range p, a ^ i) - p) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (lt_of_le_of_lt hbound hlt).ne',
    max_eq_left (hbound.trans hlt.le), PadicInt.norm_p]

theorem lifting_the_exponent_norm_pow_prime_pow_sub_one₂ (a : ℤ_[p]) (ha : ‖a - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹) (v : ℕ) :
    ‖a ^ p ^ v - 1‖ = ‖((p : ℤ_[p]) ^ v)‖ * ‖a - 1‖ := by
  induction v with
  | zero => simp
  | succ v ih =>
    have hle : ‖a ^ p ^ v - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [ih]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ha
    rw [pow_succ, pow_mul, lifting_the_exponent_norm_pow_prime_sub_one _ hle, ih, pow_succ, norm_mul, PadicInt.norm_p]
    ring

end AbsoluteGrothendieck.Q2
