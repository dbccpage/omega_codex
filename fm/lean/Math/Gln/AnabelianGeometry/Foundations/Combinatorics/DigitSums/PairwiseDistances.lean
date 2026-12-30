import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.Defs

namespace PadicSections
namespace G
namespace DigitNearestInteger

open Real in
lemma abs_sin (t : ℝ) : 2 * nd t ≤ |Real.sin (π * t)| := by
  have hr : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have h1 : |π * (t - round t)| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos]
  have h2 := Real.mul_abs_le_abs_sin h1
  have h3 : Real.sin (π * t) = (-1) ^ (round t) * Real.sin (π * (t - round t)) := by
    have := Real.sin_add_int_mul_pi (π * (t - round t)) (round t)
    rw [show π * (t - round t) + (round t : ℝ) * π = π * t by ring] at this
    rw [this]
  rw [h3, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  unfold nd
  rw [abs_mul, abs_of_pos pi_pos] at h2
  have : 2 / π * (π * |t - round t|) = 2 * |t - round t| := by field_simp
  linarith

lemma digitSums_norm_exp_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * ((x : ℝ) : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma digitSums_four_mul_dist_le_norm_exp_sub (x y : ℝ) :
    4 * nd (x - y) ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ))
      - Complex.exp (2 * Real.pi * Complex.I * ((y : ℝ) : ℂ))‖ := by
  have hsplit : Complex.exp (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ))
      - Complex.exp (2 * Real.pi * Complex.I * ((y : ℝ) : ℂ))
      = Complex.exp (2 * Real.pi * Complex.I * ((y : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hsplit, norm_mul, digitSums_norm_exp_two_pi_I_mul, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * (x - y) / 2 = Real.pi * (x - y) by ring, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  have := abs_sin (x - y)
  linarith

open Finset in
lemma digitSums_sum_norm_sub_sq_eq {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    ∑ a ∈ S, ∑ b ∈ S, ‖z a - z b‖ ^ 2
      = 2 * (S.card : ℝ) * ∑ a ∈ S, ‖z a‖ ^ 2 - 2 * ‖∑ a ∈ S, z a‖ ^ 2 := by
  have hin : ‖∑ a ∈ S, z a‖ ^ 2 = ∑ a ∈ S, ∑ b ∈ S, inner ℝ (z a) (z b) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  rw [hin]
  simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum]
  ring

end DigitNearestInteger
end G
end PadicSections
