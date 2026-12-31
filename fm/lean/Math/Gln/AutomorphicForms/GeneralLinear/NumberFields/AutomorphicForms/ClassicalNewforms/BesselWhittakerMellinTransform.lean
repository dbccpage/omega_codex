import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.BesselIntegrals

open Filter Complex MeasureTheory Set
open scoped Real Topology

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Bessel

lemma pw {x : ℝ} (hx : 0 < x) (a : ℂ) : (x : ℂ) ^ a = exp (Real.log x * a) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ofReal_log hx.le]

lemma beta (a b : ℂ) : betaIntegral a b = 2 * ∫ u : ℝ, exp ((a - b) * u) * ((2 * Real.cosh u : ℝ) : ℂ) ^ (-(a + b)) := by
  have im : (Real.sigmoid ∘ HMul.hMul 2) '' univ = Ioo 0 1 := by
    rw [← Real.range_sigmoid, image_univ]
    exact (mul_left_surjective₀ (two_ne_zero' ℝ)).range_comp Real.sigmoid
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← im,
    integral_image_eq_integral_abs_deriv_smul .univ (fun u _ => ((Real.hasDerivAt_sigmoid (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)).hasDerivWithinAt)
      (Real.sigmoid_injective.comp (mul_right_injective₀ two_ne_zero)).injOn, Measure.restrict_univ, ← integral_const_mul]
  congr 1; ext u
  have c : 0 < 2 * Real.cosh u := mul_pos two_pos (Real.cosh_pos u)
  have s (v : ℝ) : Real.sigmoid (2 * v) = Real.exp (v - Real.log (2 * Real.cosh v)) := by
    rw [Real.exp_sub, Real.exp_log (mul_pos two_pos (Real.cosh_pos v)), Real.sigmoid_def, Real.cosh_eq, show -(2 * v) = -v + -v by ring, Real.exp_add, Real.exp_neg]
    field_simp
  have s' : 1 - Real.sigmoid (2 * u) = Real.exp (-u - Real.log (2 * Real.cosh u)) := by
    rw [← Real.sigmoid_neg, ← mul_neg, s, Real.cosh_neg]
  rw [Function.comp, ← ofReal_one, ← ofReal_sub, s', s, abs_of_pos (by positivity), pw c, pw (Real.exp_pos _), pw (Real.exp_pos _), Real.log_exp, Real.log_exp, real_smul]
  generalize Real.log (2 * Real.cosh u) = L
  push_cast
  rw [mul_one, mul_comm _ 2, mul_assoc, ← exp_add, ← exp_add, ← exp_add, ← exp_add]; congr 2; ring

variable {s : ℂ}
lemma norm_cpow_mul_exp_neg {y : ℝ} (hy : 0 < y) (r : ℝ) : ‖(y : ℂ) ^ (s - 1) * exp (-(r * y))‖ = y ^ (s.re - 1) * Real.exp (-(r * y)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hy, norm_exp]; simp

lemma integrableOn_cpow_mul_exp_neg (hs : 0 < s.re) {r : ℝ} (hr : 0 < r) : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 1) * exp (-(r * y))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re - 1) (by linarith) one_pos hr).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y hy => ?_))
  rw [norm_cpow_mul_exp_neg hy]; simp

lemma integrable_exp_mul_two_cosh_cpow (hs : 1 ≤ s.re) (τ : ℝ) : Integrable fun u : ℝ => exp (τ * I * u) * ((2 * Real.cosh u : ℝ) : ℂ) ^ (-s) := by
  refine int_inv_cosh.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun u => ?_)
  have := Real.one_le_cosh u
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by positivity), norm_exp]
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, zero_mul, sub_zero, Real.exp_zero, one_mul, neg_re]
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)).trans ?_
  rw [Real.rpow_neg_one]; exact inv_anti₀ (by linarith) (by linarith)

lemma cos_int (hs : 1 ≤ s.re) (t : ℝ) : Gamma s * (2 * ∫ u : ℝ, ((2 * Real.cosh u : ℝ) : ℂ) ^ (-s) * Real.cos (t * u)) = Gamma ((s + t * I) / 2) * Gamma ((s - t * I) / 2) := by
  have one (τ : ℝ) : Gamma s * (2 * ∫ u : ℝ, exp (τ * I * u) * ((2 * Real.cosh u : ℝ) : ℂ) ^ (-s)) = Gamma ((s + τ * I) / 2) * Gamma ((s - τ * I) / 2) := by
    rw [Gamma_mul_Gamma_eq_betaIntegral (by simp; linarith) (by simp; linarith), beta, show (s + τ * I) / 2 + (s - τ * I) / 2 = s by ring, show (s + τ * I) / 2 - (s - τ * I) / 2 = τ * I by ring]
  have a := one t
  have b := one (-t)
  have : 2 * ∫ u : ℝ, ((2 * Real.cosh u : ℝ) : ℂ) ^ (-s) * Real.cos (t * u) = _ := Eq.trans (by
    rw [← integral_const_mul]
    congr 1; ext u
    rw [ofReal_cos, mul_left_comm, two_cos, ← add_mul, mul_comm]; push_cast; ring_nf) (integral_add (integrable_exp_mul_two_cosh_cpow hs t) (integrable_exp_mul_two_cosh_cpow hs (-t)))
  rw [this]
  rw [show (s + (-t : ℝ) * I) = s - t * I by push_cast; ring, show (s - (-t : ℝ) * I) = s + t * I by push_cast; ring] at b
  linear_combination (a + b) / 2

lemma mellin_K (hs : 1 ≤ s.re) (t : ℝ) : HasMellin (fun y : ℝ => 2 * K t 0 y) s (Gammaℝ (s + t * I) * Gammaℝ (s - t * I)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℂ, F = fun y u : ℝ => 2 * ((y : ℂ) ^ (s - 1) * exp (-((π * (2 * Real.cosh u) : ℝ) * y)) * Real.cos (t * u)) := ⟨_, rfl⟩
  have c (u : ℝ) : 0 < 2 * Real.cosh u := mul_pos two_pos (Real.cosh_pos u)
  have r (u : ℝ) : 0 < π * (2 * Real.cosh u) := mul_pos Real.pi_pos (c u)
  have s0 : 0 < s.re := by linarith
  have e (y : ℝ) : (y : ℂ) ^ (s - 1) • (2 * K t 0 y) = ∫ u, F y u := by
    simp only [K, smul_eq_mul, ← integral_const_mul, hF, E, ofReal_mul, pow_zero, one_mul, ofReal_ofNat]
    congr 1; ext u; ring_nf
  have m : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := Measurable.aestronglyMeasurable (by unfold Function.uncurry; simp only [hF]; fun_prop)
  have i : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    refine (integrable_prod_iff' m).2 ⟨.of_forall fun u => ?_, ?_⟩
    · simp only [Function.uncurry, hF]; exact (Integrable.mul_const (integrableOn_cpow_mul_exp_neg s0 (r u)) _).const_mul 2
    refine (int_inv_cosh.const_mul (2 * Real.Gamma s.re)).mono' m.norm.prod_swap.integral_prod_right' (.of_forall fun u => ?_)
    have : ∫ y in Ioi 0, ‖F y u‖ = 2 * ((∫ y in Ioi 0, y ^ (s.re - 1) * Real.exp (-(π * (2 * Real.cosh u) * y))) * |Real.cos (t * u)|) := by
      rw [← integral_mul_const, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      simp only [hF]; rw [norm_mul, norm_mul, norm_cpow_mul_exp_neg hy, norm_real]; simp
    have g := Real.Gamma_pos_of_pos s0
    have h1 := Real.one_le_cosh u
    have h2 : Real.cosh u ≤ π * (2 * Real.cosh u) := by nlinarith [Real.pi_gt_three]
    have := r u
    simp only [Function.uncurry]
    rw [‹∫ y in Ioi 0, ‖F y u‖ = _›, Real.integral_rpow_mul_exp_neg_mul_Ioi s0 (r u), Real.norm_of_nonneg (by positivity), mul_assoc 2, mul_comm (Real.Gamma _)]
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (mul_le_mul_of_nonneg_right ?_ g.le)) two_pos.le
    refine (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one this).2 (by linarith)) hs).trans ?_
    rw [Real.rpow_one, one_div]; exact inv_anti₀ (by linarith) h2
  refine ⟨?_, ?_⟩
  · simp only [MellinConvergent, e]; exact i.integral_prod_left
  · simp only [mellin, e]
    rw [integral_integral_swap i, Gammaℝ_def, Gammaℝ_def, mul_mul_mul_comm, ← cos_int hs, ← cpow_add _ _ (by exact_mod_cast Real.pi_ne_zero)]
    simp only [← integral_const_mul]
    congr 1; ext u
    simp only [hF]
    rw [integral_const_mul, integral_mul_const, integral_cpow_mul_exp_neg_mul_Ioi s0 (r u), ← ofReal_one, ← ofReal_div, pw (one_div_pos.2 (r u)), pw (c u), pw Real.pi_pos,
      one_div, Real.log_inv, Real.log_mul Real.pi_ne_zero (c u).ne']
    generalize Real.log (2 * Real.cosh u) = L
    generalize Real.log π = P
    rw [show ((-(P + L) : ℝ) : ℂ) * s = P * (-(s + t * I) / 2 + -(s - t * I) / 2) + L * -s by push_cast; ring, exp_add]; ring

lemma shift {f g : ℝ → ℂ} {s' m : ℂ} (h : HasMellin f s m) (e : ∀ y > (0 : ℝ), (y : ℂ) ^ (s - 1) * f y = y ^ (s' - 1) * g y) : HasMellin g s' m :=
  ⟨h.1.congr_fun e measurableSet_Ioi, (setIntegral_congr_fun measurableSet_Ioi e).symm.trans h.2⟩

lemma sqrt_eq_cpow_half {y : ℝ} (hy : 0 < y) : (√y : ℂ) = y ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hy.le]; norm_num

lemma mellin_W (κ : ArchimedeanType) (e : ℕ) (he : e ≤ 1) (hk : e = 1 → κ.k = 0) (hs : 1 < s.re) :
    HasMellin (fun y : ℝ => (2 * y ^ e * κ.W y : ℂ)) (s - 1 / 2) ((κ.shifts e 1).map fun m => Gammaℝ (s + m)).prod := by
  cases κ with
  | hol w =>
    obtain rfl : e = 0 := by by_contra h; have := hk (by omega); simp only [ArchimedeanType.k] at this; omega
    have s0 : 0 < (s + w / 2).re := by simp; positivity
    have : HasMellin (fun y : ℝ => 2 * exp (-((2 * π : ℝ) * y))) (s + w / 2) (Gammaℝ (s + w / 2) * Gammaℝ (s + w / 2 + 1)) := by
      simp only [HasMellin, MellinConvergent, mellin, smul_eq_mul, mul_left_comm _ (2 : ℂ)]
      refine ⟨(integrableOn_cpow_mul_exp_neg s0 Real.two_pi_pos).const_mul 2, ?_⟩
      rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi s0 Real.two_pi_pos, Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def, ← ofReal_one, ← ofReal_div, pw (by positivity),
        show (2 * π : ℂ) = (2 * π : ℝ) by simp, pw Real.two_pi_pos, one_div, Real.log_inv, ofReal_neg]
      ring_nf
    convert shift this fun y hy => ?_ using 1
    · simp [ArchimedeanType.shifts, add_assoc]
    · have y0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      rw [show s + w / 2 - 1 = s - 1 / 2 - 1 + (w + 1 : ℕ) * (1 / 2) by push_cast; ring, cpow_add _ _ y0, cpow_nat_mul, ← sqrt_eq_cpow_half hy]
      simp only [ArchimedeanType.W]; push_cast; ring_nf
  | maass t =>
    convert shift (mellin_K (s := s + e) (by simp; linarith [Nat.cast_nonneg (α := ℝ) e]) t) fun y hy => ?_ using 1
    · simp [ArchimedeanType.shifts, Multiset.range_succ, Nat.mod_eq_of_lt (Nat.lt_succ_of_le he)]
      ring_nf
    · have y0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      rw [show s + e - 1 = s - 1 / 2 - 1 + (e + 1 / 2) by ring, cpow_add _ _ y0, cpow_add _ _ y0, cpow_natCast, ← sqrt_eq_cpow_half hy, W_eq]
      ring

lemma W_bound (κ : ArchimedeanType) : ∃ C, ∀ y > 0, |κ.W y| ≤ C * Real.exp (-y) := by
  cases κ with
  | maass t => exact ⟨1, fun y hy => by rw [one_mul]; exact W_le t hy⟩
  | hol w =>
    refine ⟨(w + 1).factorial * Real.exp 1, fun y hy => ?_⟩
    have a := Real.pow_div_factorial_le_exp √y (by positivity) (w + 1)
    rw [div_le_iff₀' (by positivity)] at a
    rw [ArchimedeanType.W, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc _ (Real.exp 1), ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : √y ≤ 1 + y := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [Real.pi_gt_three]

end GeneralLinearForms.ClassicalNewforms.Bessel

open GeneralLinearForms.ClassicalNewforms.Bessel in
theorem GeneralLinearForms.ClassicalNewforms.s_bessel : ∀ κ, GeneralLinearForms.ClassicalNewforms.St_bessel κ := fun κ => by
  refine ⟨?_, W_bound κ, ?_, by rintro t rfl; exact whittaker t, fun e he hk s hs => mellin_W κ e he hk hs⟩
  · cases κ with
    | hol w => exact Continuous.continuousOn (by unfold ArchimedeanType.W; fun_prop)
    | maass t =>
      obtain ⟨v, h⟩ := whittaker t
      exact fun y hy => (continuous_re.continuousAt.comp (h y hy).1.continuousAt).continuousWithinAt
  · cases κ with
    | hol w => exact ⟨1, one_pos, by simp [ArchimedeanType.W]⟩
    | maass t =>
      by_contra! h
      have := (mellin_K (s := 1) (by simp) t).2
      rw [mellin, setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_] at this
      · exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by simp)) (Gammaℝ_ne_zero_of_re_pos (by simp)) this.symm
      · have a := W_eq t y
        rw [h y hy, ofReal_zero, zero_eq_mul] at a
        rw [a.resolve_left (by exact_mod_cast (Real.sqrt_pos.2 hy).ne')]; simp
