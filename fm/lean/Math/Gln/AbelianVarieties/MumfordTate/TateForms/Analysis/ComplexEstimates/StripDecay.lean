import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section lmC44
open scoped Real

noncomputable def stripKernelDenominator (z : ℂ) : ℂ := 1 - Complex.exp (-2 * π * I * z)

noncomputable def stripTwistedFunction (G : ℂ → ℂ) (b : ℝ) (z : ℂ) : ℂ := G z * Complex.exp (-2 * π * I * b * z)

noncomputable def stripAuxiliaryFunction (G : ℂ → ℂ) (b : ℝ) (z : ℂ) : ℂ :=
  dslope (stripTwistedFunction G b) 0 z / dslope stripKernelDenominator 0 z

lemma norm_exp_mul_I_mul_add_mul_I (k x t : ℝ) :
    ‖Complex.exp (k * I * (x + t * I))‖ = Real.exp (-(k * t)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

lemma norm_exp_neg_two_pi_I_mul (x t : ℝ) :
    ‖Complex.exp (-2 * π * I * (x + t * I))‖ = Real.exp (2 * π * t) := by
  rw [show (-2 * π * I * (x + t * I) : ℂ) = ((-2 * π : ℝ) : ℂ) * I * (x + t * I) by push_cast; ring,
    norm_exp_mul_I_mul_add_mul_I]
  congr 1; ring

lemma norm_exp_two_pi_I_mul_add_mul_I (x t : ℝ) :
    ‖Complex.exp (2 * π * I * (x + t * I))‖ = Real.exp (-(2 * π * t)) := by
  rw [show (2 * π * I * (x + t * I) : ℂ) = ((2 * π : ℝ) : ℂ) * I * (x + t * I) by push_cast; ring,
    norm_exp_mul_I_mul_add_mul_I]

lemma norm_exp_neg_two_pi_I_mul_add_mul_I (b x t : ℝ) :
    ‖Complex.exp (-2 * π * I * b * (x + t * I))‖ = Real.exp (2 * π * b * t) := by
  rw [show (-2 * π * I * b * (x + t * I) : ℂ) = ((-2 * π * b : ℝ) : ℂ) * I * (x + t * I) by
    push_cast; ring, norm_exp_mul_I_mul_add_mul_I]
  congr 1; ring

lemma one_sub_mem_slitPlane_of_norm_lt_one (q : ℂ) (hq : ‖q‖ < 1) : 1 - q ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm q]

lemma stripKernelDenominator_ne_zero_of_im_ne (x t : ℝ) (ht : t ≠ 0) : stripKernelDenominator (x + t * I) ≠ 0 := by
  unfold stripKernelDenominator; intro h
  have h1 : Complex.exp (-2 * π * I * (x + t * I)) = 1 := (sub_eq_zero.1 h).symm
  have h2 : ‖Complex.exp (-2 * π * I * (x + t * I))‖ = ‖(1 : ℂ)‖ := by rw [h1]
  rw [norm_exp_neg_two_pi_I_mul, norm_one, Real.exp_eq_one_iff] at h2
  exact ht ((mul_eq_zero.1 h2).resolve_left (by positivity))

lemma stripKernelDenominator_ne_zero_of_re_mem (z : ℂ) (h1 : -1/2 ≤ z.re) (h2 : z.re ≤ 1/2) (h0 : z ≠ 0) :
    stripKernelDenominator z ≠ 0 := by
  unfold stripKernelDenominator; intro h
  have he : Complex.exp (-2 * π * I * z) = 1 := (sub_eq_zero.1 h).symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
  have h2pi : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  have hz : z = -n := by
    have h3 : (2 * π * I) * (z + n) = 0 := by linear_combination -hn
    have h4 := (mul_eq_zero.1 h3).resolve_left h2pi
    linear_combination h4
  have hre : z.re = -n := by rw [hz]; simp
  have hn1 : (n : ℝ) < 1 := by linarith
  have hn2 : (-1 : ℝ) < n := by linarith
  have hn0 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast hn1
    have a2 : -1 < n := by exact_mod_cast hn2
    omega
  exact h0 (by rw [hz, hn0]; simp)

lemma differentiable_stripKernelDenominator : Differentiable ℂ stripKernelDenominator := by
  show Differentiable ℂ (fun z : ℂ => 1 - Complex.exp (-2 * π * I * z)); fun_prop

lemma continuous_line_stripKernelDenominator (t : ℝ) (ht : t ≠ 0) :
    Continuous (fun x : ℝ => 1 / stripKernelDenominator (x + t * I)) := by
  have hc : Continuous (fun x : ℝ => (x : ℂ) + t * I) :=
    Complex.continuous_ofReal.add continuous_const
  exact continuous_const.div (differentiable_stripKernelDenominator.continuous.comp hc) (fun x => stripKernelDenominator_ne_zero_of_im_ne x t ht)

lemma stripKernelDenominator_add_one (z : ℂ) : stripKernelDenominator (z + 1) = stripKernelDenominator z := by
  unfold stripKernelDenominator
  rw [show -2 * π * I * (z + 1) = -2 * π * I * z - 2 * π * I by ring, Complex.exp_periodic.sub_eq]

lemma hasDerivAt_ofReal_add_mul_I (t x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ) + t * I) 1 x := by
  simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((t : ℂ) * I)

lemma mul_div_one_sub_div_cancel (a e c : ℂ) (hc : c ≠ 0) : a * c / (1 - e) / c = a / (1 - e) := by
  rw [div_div, mul_comm (1 - e) c, ← div_div, mul_div_cancel_right₀ a hc]

lemma complex_two_pi_mul_I_ne_zero : (2 * π * I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero

lemma integral_inv_stripKernelDenominator_of_neg (t : ℝ) (ht : t < 0) :
    ∫ x in (-1/2 : ℝ)..(1/2), 1 / stripKernelDenominator (x + t * I) = 1 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hq : ∀ x : ℝ, ‖Complex.exp (-2 * π * I * (x + t * I))‖ < 1 := fun x => by
    rw [norm_exp_neg_two_pi_I_mul, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have hd : ∀ x ∈ Set.uIcc (-1/2 : ℝ) (1/2), HasDerivAt
      (fun y : ℝ => ((y : ℂ) + t * I) +
        Complex.log (1 - Complex.exp (-2 * π * I * ((y : ℂ) + t * I))) / (2 * π * I))
      (1 / stripKernelDenominator (x + t * I)) x := by
    intro x _
    have h4 := (hasDerivAt_ofReal_add_mul_I t x).add (((((hasDerivAt_ofReal_add_mul_I t x).const_mul (-2 * π * I : ℂ)).cexp.const_sub
      1).clog_real (one_sub_mem_slitPlane_of_norm_lt_one _ (hq x))).div_const (2 * π * I))
    refine h4.congr_deriv ?_
    have hne := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one _ (hq x))
    unfold stripKernelDenominator
    set e := Complex.exp (-2 * π * I * ((x : ℂ) + t * I)) with he
    rw [show -(e * (-2 * π * I * 1)) = e * (2 * π * I) by ring, mul_div_one_sub_div_cancel _ _ _ complex_two_pi_mul_I_ne_zero,
      eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_line_stripKernelDenominator t ht.ne).intervalIntegrable _ _)]
  have hp : Complex.exp (-2 * π * I * (((1/2 : ℝ) : ℂ) + t * I)) =
      Complex.exp (-2 * π * I * (((-1/2 : ℝ) : ℂ) + t * I)) := by
    rw [show -2 * π * I * (((1/2 : ℝ) : ℂ) + t * I) =
      -2 * π * I * (((-1/2 : ℝ) : ℂ) + t * I) - 2 * π * I by push_cast; ring]
    exact Complex.exp_periodic.sub_eq _
  rw [hp]; push_cast; ring

lemma integral_inv_stripKernelDenominator_of_pos (t : ℝ) (ht : 0 < t) :
    ∫ x in (-1/2 : ℝ)..(1/2), 1 / stripKernelDenominator (x + t * I) = 0 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hq : ∀ x : ℝ, ‖Complex.exp (2 * π * I * (x + t * I))‖ < 1 := fun x => by
    rw [norm_exp_two_pi_I_mul_add_mul_I, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have hd : ∀ x ∈ Set.uIcc (-1/2 : ℝ) (1/2), HasDerivAt
      (fun y : ℝ => Complex.log (1 - Complex.exp (2 * π * I * ((y : ℂ) + t * I))) / (2 * π * I))
      (1 / stripKernelDenominator (x + t * I)) x := by
    intro x _
    have h4 := ((((hasDerivAt_ofReal_add_mul_I t x).const_mul (2 * π * I : ℂ)).cexp.const_sub 1).clog_real
      (one_sub_mem_slitPlane_of_norm_lt_one _ (hq x))).div_const (2 * π * I)
    refine h4.congr_deriv ?_
    have hne := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one _ (hq x))
    have hp0 := Complex.exp_ne_zero (2 * π * I * ((x : ℂ) + t * I))
    have hne' : Complex.exp (2 * π * I * ((x : ℂ) + t * I)) - 1 ≠ 0 := fun h =>
      hne (by linear_combination -h)
    unfold stripKernelDenominator
    rw [show -2 * π * I * ((x : ℂ) + t * I) = -(2 * π * I * ((x : ℂ) + t * I)) by ring,
      Complex.exp_neg]
    set p := Complex.exp (2 * π * I * ((x : ℂ) + t * I)) with hpd
    have hne'' : 1 - p⁻¹ ≠ 0 := fun h => hne (by
      have h5 : p⁻¹ = 1 := by linear_combination -h
      rw [inv_eq_one.1 h5]; ring)
    rw [show -(p * (2 * π * I * 1)) = (-p) * (2 * π * I) by ring, mul_div_one_sub_div_cancel _ _ _ complex_two_pi_mul_I_ne_zero,
      div_eq_div_iff hne hne'']
    linear_combination (mul_inv_cancel₀ hp0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_line_stripKernelDenominator t ht.ne').intervalIntegrable _ _)]
  have hp : Complex.exp (2 * π * I * (((1/2 : ℝ) : ℂ) + t * I)) =
      Complex.exp (2 * π * I * (((-1/2 : ℝ) : ℂ) + t * I)) := by
    rw [show 2 * π * I * (((1/2 : ℝ) : ℂ) + t * I) =
      2 * π * I * (((-1/2 : ℝ) : ℂ) + t * I) + 2 * π * I by push_cast; ring]
    exact Complex.exp_periodic _
  rw [hp, sub_self]

lemma norm_zero_le_exp_neg_of_twisted_periodic (G : ℂ → ℂ) (b R M : ℝ) (hG : Differentiable ℂ G) (hR : 1 ≤ R)
    (hb1 : 1 / 6 ≤ b) (hb2 : b ≤ 5 / 6) (hper : ∀ z, stripTwistedFunction G b (z + 1) = stripTwistedFunction G b z)
    (hM : ∀ z : ℂ, |z.im| = R → ‖G z‖ ≤ M) : ‖G 0‖ ≤ 4 * M * Real.exp (-R) := by
  have hR0 : 0 < R := by linarith
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (R * I) (by simp [abs_of_pos hR0]))
  have hg : Differentiable ℂ (stripTwistedFunction G b) := by
    show Differentiable ℂ (fun z => G z * Complex.exp (-2 * π * I * b * z)); fun_prop
  have hu0 : stripKernelDenominator 0 = 0 := by simp [stripKernelDenominator]
  have hud : HasDerivAt stripKernelDenominator (2 * π * I) 0 := by
    have h0 := ((hasDerivAt_id' (0 : ℂ)).const_mul (-2 * π * I : ℂ)).cexp.const_sub (1 : ℂ)
    exact h0.congr_deriv (by simp <;> ring)
  have hdg : DifferentiableOn ℂ (dslope (stripTwistedFunction G b) 0) Set.univ :=
    (differentiableOn_dslope Filter.univ_mem).2 hg.differentiableOn
  have hdu : DifferentiableOn ℂ (dslope stripKernelDenominator 0) Set.univ :=
    (differentiableOn_dslope Filter.univ_mem).2 differentiable_stripKernelDenominator.differentiableOn
  have hFz : ∀ z : ℂ, z ≠ 0 →
      stripAuxiliaryFunction G b z = (stripTwistedFunction G b z - stripTwistedFunction G b 0) / stripKernelDenominator z := by
    intro z hz
    unfold stripAuxiliaryFunction
    rw [dslope_of_ne _ hz, dslope_of_ne _ hz, slope_def_module, slope_def_module, hu0]
    simp only [sub_zero, smul_eq_mul]
    rw [mul_div_mul_left _ _ (inv_ne_zero hz)]
  have hFper : ∀ z : ℂ, z ≠ 0 → z + 1 ≠ 0 → stripAuxiliaryFunction G b (z + 1) = stripAuxiliaryFunction G b z := by
    intro z h0 h1
    rw [hFz _ h1, hFz _ h0, hper, stripKernelDenominator_add_one]
  have key := integral_boundary_rect_eq_zero_of_differentiableOn (stripAuxiliaryFunction G b)
    ⟨-1/2, -R⟩ ⟨1/2, R⟩ (by
      show DifferentiableOn ℂ (fun z => dslope (stripTwistedFunction G b) 0 z / dslope stripKernelDenominator 0 z) _
      refine DifferentiableOn.div (hdg.mono (Set.subset_univ _)) (hdu.mono (Set.subset_univ _)) ?_
      intro z hz
      obtain ⟨hre, -⟩ := hz
      have hre' : z.re ∈ Set.uIcc (-1/2 : ℝ) (1/2) := hre
      rw [Set.uIcc_of_le (by norm_num)] at hre'
      by_cases h : z = 0
      · rw [h, dslope_same, hud.deriv]
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
          Complex.I_ne_zero
      · rw [dslope_of_ne _ h, slope_def_module, hu0]
        simp only [sub_zero, smul_eq_mul]
        exact mul_ne_zero (inv_ne_zero h) (stripKernelDenominator_ne_zero_of_re_mem z hre'.1 hre'.2 h))
  dsimp only at key
  have hV : (∫ y in -R..R, stripAuxiliaryFunction G b (((1/2 : ℝ) : ℂ) + y * I)) =
      ∫ y in -R..R, stripAuxiliaryFunction G b (((-1/2 : ℝ) : ℂ) + y * I) := by
    congr 1; funext y
    have hne : (((-1/2 : ℝ) : ℂ) + y * I) ≠ 0 := fun h => by
      have := congrArg Complex.re h; norm_num at this
    have hne1 : (((-1/2 : ℝ) : ℂ) + y * I) + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; norm_num at this
    rw [← hFper _ hne hne1]; congr 1; push_cast; ring
  rw [hV] at key
  simp only [smul_eq_mul] at key
  have hAB : (∫ x in (-1/2 : ℝ)..(1/2), stripAuxiliaryFunction G b (x + ((-R : ℝ) : ℂ) * I)) =
      ∫ x in (-1/2 : ℝ)..(1/2), stripAuxiliaryFunction G b (x + (R : ℂ) * I) := by linear_combination key
  have hline : ∀ t : ℝ, t ≠ 0 → (∫ x in (-1/2 : ℝ)..(1/2), stripAuxiliaryFunction G b (x + t * I)) =
      (∫ x in (-1/2 : ℝ)..(1/2), stripTwistedFunction G b (x + t * I) / stripKernelDenominator (x + t * I)) -
        stripTwistedFunction G b 0 * ∫ x in (-1/2 : ℝ)..(1/2), 1 / stripKernelDenominator (x + t * I) := by
    intro t ht
    have hc : Continuous (fun x : ℝ => (x : ℂ) + t * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hi1 : IntervalIntegrable (fun x : ℝ => stripTwistedFunction G b (x + t * I) / stripKernelDenominator (x + t * I))
        MeasureTheory.volume (-1/2) (1/2) :=
      ((hg.continuous.comp hc).div (differentiable_stripKernelDenominator.continuous.comp hc)
        (fun x => stripKernelDenominator_ne_zero_of_im_ne x t ht)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ => stripTwistedFunction G b 0 * (1 / stripKernelDenominator (x + t * I)))
        MeasureTheory.volume (-1/2) (1/2) :=
      (continuous_const.mul (continuous_line_stripKernelDenominator t ht)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
    congr 1; funext x
    have hx0 : (x : ℂ) + t * I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; exact ht this
    rw [hFz _ hx0, sub_div, mul_one_div]
  rw [hline (-R) (by linarith), hline R hR0.ne', integral_inv_stripKernelDenominator_of_neg (-R) (by linarith),
    integral_inv_stripKernelDenominator_of_pos R hR0] at hAB
  have hg0 : stripTwistedFunction G b 0 = G 0 := by simp [stripTwistedFunction]
  rw [hg0] at hAB
  have hG0 : G 0 = (∫ x in (-1/2 : ℝ)..(1/2),
        stripTwistedFunction G b (x + ((-R : ℝ) : ℂ) * I) / stripKernelDenominator (x + ((-R : ℝ) : ℂ) * I)) -
      ∫ x in (-1/2 : ℝ)..(1/2), stripTwistedFunction G b (x + (R : ℂ) * I) / stripKernelDenominator (x + (R : ℂ) * I) := by
    linear_combination -hAB
  have hE : 2 ≤ Real.exp (2 * π * R) := by
    have := Real.add_one_le_exp (2 * π * R); nlinarith [Real.pi_gt_three]
  have hEinv : Real.exp (2 * π * (-R)) * Real.exp (2 * π * R) = 1 := by
    rw [← Real.exp_add, show 2 * π * (-R) + 2 * π * R = 0 by ring, Real.exp_zero]
  have hbot : ∀ x : ℝ, ‖stripTwistedFunction G b (x + ((-R : ℝ) : ℂ) * I) /
      stripKernelDenominator (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 2 * M * Real.exp (-R) := by
    intro x
    have hGz : ‖G (x + ((-R : ℝ) : ℂ) * I)‖ ≤ M := hM _ (by simp [abs_of_pos hR0])
    have hgz : ‖stripTwistedFunction G b (x + ((-R : ℝ) : ℂ) * I)‖ ≤ M * Real.exp (-R) := by
      unfold stripTwistedFunction; rw [norm_mul, norm_exp_neg_two_pi_I_mul_add_mul_I]
      have h1 : 1 ≤ 2 * π * b := by nlinarith [Real.pi_gt_three]
      have h2 : 2 * π * b * (-R) ≤ -R := by nlinarith
      calc ‖G _‖ * Real.exp (2 * π * b * (-R)) ≤ M * Real.exp (2 * π * b * (-R)) :=
            mul_le_mul_of_nonneg_right hGz (Real.exp_pos _).le
        _ ≤ M * Real.exp (-R) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hM0
    have huz : 1 / 2 ≤ ‖stripKernelDenominator (x + ((-R : ℝ) : ℂ) * I)‖ := by
      unfold stripKernelDenominator
      have h1 := norm_sub_norm_le (1 : ℂ) (Complex.exp (-2 * π * I * (x + ((-R : ℝ) : ℂ) * I)))
      rw [norm_one, norm_exp_neg_two_pi_I_mul] at h1
      nlinarith [Real.exp_pos (2 * π * (-R)), Real.exp_pos (2 * π * R),
        mul_nonneg (Real.exp_pos (2 * π * (-R))).le (sub_nonneg.2 hE)]
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hM0 (Real.exp_pos (-R)).le) (sub_nonneg.2 huz)]
  have htop : ∀ x : ℝ, ‖stripTwistedFunction G b (x + (R : ℂ) * I) / stripKernelDenominator (x + (R : ℂ) * I)‖ ≤
      2 * M * Real.exp (-R) := by
    intro x
    have hGz : ‖G (x + (R : ℂ) * I)‖ ≤ M := hM _ (by simp [abs_of_pos hR0])
    have hgz : ‖stripTwistedFunction G b (x + (R : ℂ) * I)‖ ≤ M * (Real.exp (-R) * Real.exp (2 * π * R)) := by
      unfold stripTwistedFunction; rw [norm_mul, norm_exp_neg_two_pi_I_mul_add_mul_I, ← Real.exp_add]
      have h1 : 1 ≤ 2 * π * (1 - b) := by nlinarith [Real.pi_gt_three]
      have h2 : 2 * π * b * R ≤ -R + 2 * π * R := by nlinarith
      calc ‖G _‖ * Real.exp (2 * π * b * R) ≤ M * Real.exp (2 * π * b * R) :=
            mul_le_mul_of_nonneg_right hGz (Real.exp_pos _).le
        _ ≤ M * Real.exp (-R + 2 * π * R) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hM0
    have huz : Real.exp (2 * π * R) / 2 ≤ ‖stripKernelDenominator (x + (R : ℂ) * I)‖ := by
      unfold stripKernelDenominator
      have h1 := norm_sub_norm_le (Complex.exp (-2 * π * I * (x + (R : ℂ) * I))) (1 : ℂ)
      rw [norm_one, norm_exp_neg_two_pi_I_mul, norm_sub_rev] at h1
      linarith
    rw [norm_div, div_le_iff₀ (by linarith [Real.exp_pos (2 * π * R)])]
    nlinarith [mul_nonneg (mul_nonneg hM0 (Real.exp_pos (-R)).le) (sub_nonneg.2 huz)]
  have hIb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1/2 : ℝ)) (b := 1/2)
    (fun x _ => hbot x)
  have hIt := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1/2 : ℝ)) (b := 1/2)
    (fun x _ => htop x)
  rw [hG0]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * M * Real.exp (-R) * |1/2 - (-1/2 : ℝ)| + 2 * M * Real.exp (-R) * |1/2 - (-1/2 : ℝ)| :=
        add_le_add hIb hIt
    _ = 4 * M * Real.exp (-R) := by norm_num <;> ring

lemma norm_zero_le_exp_neg_of_quasiperiodic (G : ℂ → ℂ) (a R M : ℝ) (hG : Differentiable ℂ G) (hR : 1 ≤ R)
    (ha : ∀ m : ℤ, 1 / 6 ≤ |a - m|) (hper : ∀ z, G (z + 1) = ee a * G z)
    (hM : ∀ z : ℂ, |z.im| = R → ‖G z‖ ≤ M) : ‖G 0‖ ≤ 4 * M * Real.exp (-R) := by
  have hf1 := Int.floor_le a
  have hf2 := Int.lt_floor_add_one a
  have h1 := ha ⌊a⌋
  have h2 := ha (⌊a⌋ + 1)
  rw [abs_of_nonneg (show (0 : ℝ) ≤ a - ⌊a⌋ by linarith)] at h1
  push_cast at h2
  rw [abs_of_neg (show a - ((⌊a⌋ : ℝ) + 1) < 0 by linarith)] at h2
  refine norm_zero_le_exp_neg_of_twisted_periodic G (a - ⌊a⌋) R M hG hR (by linarith) (by linarith) ?_ hM
  intro z
  unfold stripTwistedFunction
  rw [hper z]
  unfold ee
  have hk : Complex.exp (2 * π * I * a) *
      Complex.exp (-2 * π * I * ((a - ⌊a⌋ : ℝ) : ℂ) * (z + 1)) =
      Complex.exp (-2 * π * I * ((a - ⌊a⌋ : ℝ) : ℂ) * z) := by
    rw [← Complex.exp_add, show 2 * π * I * (a : ℂ) + -2 * π * I * ((a - ⌊a⌋ : ℝ) : ℂ) * (z + 1) =
      -2 * π * I * ((a - ⌊a⌋ : ℝ) : ℂ) * z + (⌊a⌋ : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [← hk]; ring

end lmC44

theorem strip_decay : ∃ C : ℝ, ∀ (G : ℂ → ℂ) (a R M : ℝ), Differentiable ℂ G → 1 ≤ R →
    (∀ m : ℤ, 1 / 6 ≤ |a - m|) → (∀ z, G (z + 1) = ee a * G z) →
    (∀ z : ℂ, |z.im| = R → ‖G z‖ ≤ M) → ‖G 0‖ ≤ C * M * Real.exp (-R) :=
  ⟨4, fun G a R M hG hR ha hper hM => norm_zero_le_exp_neg_of_quasiperiodic G a R M hG hR ha hper hM⟩

end MumfordTateTateForms
