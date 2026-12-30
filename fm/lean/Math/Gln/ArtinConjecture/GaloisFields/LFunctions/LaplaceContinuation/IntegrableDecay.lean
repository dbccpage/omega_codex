import Mathlib
set_option autoImplicit false
open MeasureTheory Complex Real
noncomputable section
namespace ArtinGaloisProofs.a12_s3

theorem gauss_inv {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ,
    Real.exp (-a * s ^ 2 + b * |s|) ≤ C * (1 + s ^ 2)⁻¹ := by
  set m := min 1 (a / 2) with hm
  have hm0 : 0 < m := lt_min one_pos (by linarith)
  refine ⟨Real.exp (b ^ 2 / (2 * a)) / m, by positivity, fun s => ?_⟩
  have key : -a * s ^ 2 + b * |s| ≤ -(a / 2) * s ^ 2 + b ^ 2 / (2 * a) := by
    have h : (-(a / 2) * s ^ 2 + b ^ 2 / (2 * a)) - (-a * s ^ 2 + b * |s|) = (a * |s| - b) ^ 2 / (2 * a) := by
      field_simp; rw [← sq_abs s]; ring
    have : 0 ≤ (a * |s| - b) ^ 2 / (2 * a) := by positivity
    linarith
  have h2 : m * (1 + s ^ 2) ≤ Real.exp ((a / 2) * s ^ 2) := by
    have e := Real.add_one_le_exp ((a / 2) * s ^ 2)
    have h1 : m ≤ 1 := min_le_left _ _
    have h3 : m ≤ a / 2 := min_le_right _ _
    nlinarith [sq_nonneg s]
  calc Real.exp (-a * s ^ 2 + b * |s|) ≤ Real.exp (-(a / 2) * s ^ 2 + b ^ 2 / (2 * a)) := Real.exp_le_exp.2 key
    _ = Real.exp (b ^ 2 / (2 * a)) / Real.exp ((a / 2) * s ^ 2) := by
        rw [← Real.exp_sub]; ring_nf
    _ ≤ Real.exp (b ^ 2 / (2 * a)) / (m * (1 + s ^ 2)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    _ = _ := by field_simp

theorem exp_abs_inv {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, Real.exp (-δ * |y|) ≤ C * (1 + y ^ 2)⁻¹ := by
  set m := min 1 (δ ^ 2 / 2) with hm
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  refine ⟨1 / m, by positivity, fun y => ?_⟩
  have h2 : m * (1 + y ^ 2) ≤ Real.exp (δ * |y|) := by
    have e := Real.quadratic_le_exp_of_nonneg (x := δ * |y|) (by positivity)
    have h1 : m ≤ 1 := min_le_left _ _
    have h3 : m ≤ δ ^ 2 / 2 := min_le_right _ _
    have : (δ * |y|) ^ 2 = δ ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg y, abs_nonneg y, mul_nonneg hδ.le (abs_nonneg y)]
  rw [show -δ * |y| = -(δ * |y|) by ring, Real.exp_neg]
  calc (Real.exp (δ * |y|))⁻¹ ≤ (m * (1 + y ^ 2))⁻¹ := inv_anti₀ (by positivity) h2
    _ = _ := by field_simp

theorem int_of_inv {f : ℝ → ℂ} {C : ℝ} (hf : AEStronglyMeasurable f) (hb : ∀ y, ‖f y‖ ≤ C * (1 + y ^ 2)⁻¹) :
    Integrable f ∧ ‖∫ y, f y‖ ≤ C * Real.pi := by
  have hi : Integrable fun y : ℝ => C * (1 + y ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul C
  refine ⟨hi.mono' hf (Filter.Eventually.of_forall hb), ?_⟩
  calc ‖∫ y, f y‖ ≤ ∫ y, C * (1 + y ^ 2)⁻¹ := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hb)
    _ = C * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

theorem poly_exp (a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, (1 + |v|) ^ a * Real.exp (-v ^ 2) ≤ C * (1 + v ^ 2)⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_ge a
  obtain ⟨C, hC, h⟩ := gauss_inv (a := 1) one_pos 1
  refine ⟨N.factorial * Real.exp 1 * C, by positivity, fun v => ?_⟩
  have hv : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
  have e1 : (1 + |v|) ^ a ≤ (1 + |v|) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hv hN
  rw [Real.rpow_natCast] at e1
  have e2 : (1 + |v|) ^ N ≤ N.factorial * Real.exp (1 + |v|) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + |v|) (by positivity) N
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have e3 : Real.exp (1 + |v|) * Real.exp (-v ^ 2) = Real.exp 1 * Real.exp (-1 * v ^ 2 + 1 * |v|) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc (1 + |v|) ^ a * Real.exp (-v ^ 2) ≤ (N.factorial * Real.exp (1 + |v|)) * Real.exp (-v ^ 2) := by
        gcongr; exact e1.trans e2
    _ = N.factorial * Real.exp 1 * Real.exp (-1 * v ^ 2 + 1 * |v|) := by rw [mul_assoc, e3]; ring
    _ ≤ N.factorial * Real.exp 1 * (C * (1 + v ^ 2)⁻¹) := by gcongr; exact h v
    _ = _ := by ring

end ArtinGaloisProofs.a12_s3
