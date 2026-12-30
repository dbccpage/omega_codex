import Gln.ForMathlib.Probability.Edgeworth.Proof.Defs

open MeasureTheory ProbabilityTheory Filter Topology

namespace Science.Edgeworth

lemma norm_expansionCharFun_le (a κ t : ℝ) :
    ‖expansionCharFun a κ t‖ ≤ Real.exp (-t ^ 2 / 2) * (1 + |a| * |t| + |κ| * |t| ^ 3 / 6) := by
  unfold expansionCharFun
  rw [norm_mul]
  have h1 : ‖Complex.exp (-(t : ℂ) ^ 2 / 2)‖ = Real.exp (-t ^ 2 / 2) := by
    rw [show (-(t : ℂ) ^ 2 / 2) = ((-t ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
  rw [h1]
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · simp
  · simp

lemma abs_pow_mul_exp_neg_sq_le (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ^ k * Real.exp (-b * t ^ 2) ≤ C := by
  refine ⟨1 + k.factorial / b ^ k, by positivity, fun t => ?_⟩
  have h1 : (b * t ^ 2) ^ k / k.factorial ≤ Real.exp (b * t ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have h2 : 1 ≤ Real.exp (b * t ^ 2) := Real.one_le_exp (by positivity)
  have h3 : |t| ^ k ≤ 1 + (t ^ 2) ^ k := by
    have : (t ^ 2) ^ k = (|t| ^ k) ^ 2 := by rw [← sq_abs, ← pow_mul, ← pow_mul, mul_comm]
    rw [this]; nlinarith [sq_nonneg (|t| ^ k - 1), pow_nonneg (abs_nonneg t) k]
  have h4 : (t ^ 2) ^ k ≤ k.factorial / b ^ k * Real.exp (b * t ^ 2) := by
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith

lemma norm_charFun_sub_one_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun y : ℝ => y) μ) (t : ℝ) :
    ‖charFun μ t - 1‖ ≤ (∫ y, |y| ∂μ) * |t| := by
  have hi : Integrable (fun y : ℝ => Complex.exp (t * y * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have e : charFun μ t - 1 = ∫ y, (Complex.exp (t * y * Complex.I) - 1) ∂μ := by
    rw [integral_sub hi (integrable_const _), charFun_apply_real]; simp
  rw [e, mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hμ.abs.const_mul _) (ae_of_all _ fun y => ?_)
  rw [← Complex.ofReal_mul, ← abs_mul, mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

end Science.Edgeworth
