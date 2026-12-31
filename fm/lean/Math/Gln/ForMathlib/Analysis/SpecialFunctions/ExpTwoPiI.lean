import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open Complex
open scoped Real Classical

def expTwoPiI (z : ℂ) : ℂ := cexp (2 * π * I * z)

example : expTwoPiI (1 / 4) = I := by
  rw [expTwoPiI, show 2 * π * I * (1 / 4) = π / 2 * I by ring, exp_pi_div_two_mul_I]

lemma expTwoPiI_add (x y : ℂ) : expTwoPiI (x + y) = expTwoPiI x * expTwoPiI y := by
  rw [expTwoPiI, expTwoPiI, expTwoPiI, ← Complex.exp_add]; ring_nf

theorem expTwoPiI_intCast (n : ℤ) : expTwoPiI (n : ℂ) = 1 :=
  Complex.exp_eq_one_iff.2 ⟨n, by ring⟩

theorem expTwoPiI_ratCast_congr {p q : ℚ} {z : ℤ} (h : p = q + z) : expTwoPiI (p : ℂ) = expTwoPiI (q : ℂ) := by
  rw [h, Rat.cast_add, expTwoPiI_add, Rat.cast_intCast, expTwoPiI_intCast, mul_one]

lemma norm_expTwoPiI (x : ℂ) : ‖expTwoPiI x‖ = Real.exp (-(2 * π * x.im)) := by
  rw [expTwoPiI, Complex.norm_exp]; simp

lemma norm_expTwoPiI_ofReal (r : ℝ) : ‖expTwoPiI (r : ℂ)‖ = 1 := by
  simp [expTwoPiI, Complex.norm_exp]

theorem norm_expTwoPiI_add_neg_le (ε : ℕ) (r : ℝ) :
    ‖expTwoPiI (r : ℂ) + (-1) ^ ε * expTwoPiI ((-r : ℝ) : ℂ)‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_expTwoPiI_ofReal]
  norm_num

theorem continuous_expTwoPiI : Continuous expTwoPiI := by unfold expTwoPiI; fun_prop

theorem integral_expTwoPiI_eq_zero {N : ℕ} {q : ℝ} (hq : q ≠ 0) (z : ℤ) (hz : (N : ℝ) * q = z) (u : ℝ) :
    ∫ x in (0 : ℝ)..N, expTwoPiI (((x + u) * q : ℝ) : ℂ) = 0 := by
  have hc : 2 * (π : ℂ) * I * q ≠ 0 := by simp [Real.pi_ne_zero, hq]
  have e : ∀ x : ℝ, expTwoPiI (((x + u) * q : ℝ) : ℂ) = expTwoPiI ((u * q : ℝ) : ℂ) * cexp (2 * π * I * q * x) := by
    intro x; rw [expTwoPiI, expTwoPiI, ← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : cexp (2 * π * I * q * ((N : ℝ) : ℂ)) = 1 := by
    rw [show 2 * π * I * q * ((N : ℝ) : ℂ) = (((N : ℝ) * q : ℝ) : ℂ) * (2 * π * I) by push_cast; ring, hz]
    simp [Complex.exp_int_mul_two_pi_mul_I]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, h1]
  simp

lemma integral_exp_two_pi_I_intCast (k : ℤ) (N : ℕ) :
    ∫ x in (0 : ℝ)..N, cexp (2 * π * I * k * x) = if k = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · simpa [expTwoPiI, mul_comm, mul_left_comm, mul_assoc] using
      integral_expTwoPiI_eq_zero (N := N) (Int.cast_ne_zero.2 h) (N * k) (by push_cast; rfl) 0

end AnalyticNumberTheory
