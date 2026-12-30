import Gln.ForMathlib.Analysis.Digamma.Proof.Defs

open Complex MeasureTheory Set

namespace Science.Digamma

private lemma norm_exp_sub_le_mul {s : ℂ} {δ u : ℝ} (hδ : δ ≤ 1) (hs : δ ≤ s.re) (hu : 0 ≤ u) :
    ‖cexp (-u) - cexp (-s * u)‖ ≤ ‖s - 1‖ * u * Real.exp (-δ * u) := by
  have hconv : Convex ℝ {z : ℂ | δ ≤ z.re} := convex_halfSpace_re_ge δ
  have key := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℂ => cexp (-z * u)) (f' := fun z => cexp (-z * u) * (-u))
    (C := u * Real.exp (-δ * u)) (x := s) (y := 1) ?_ ?_ hs (by simpa using hδ)
  · have e : cexp (-u) = cexp (-1 * u) := by simp
    rw [e]
    calc _ ≤ u * Real.exp (-δ * u) * ‖1 - s‖ := key
      _ = _ := by rw [norm_sub_rev]; ring
  · intro z _
    have : HasDerivAt (fun z : ℂ => -z * u) (-u) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (u : ℂ))
    exact this.cexp.hasDerivWithinAt
  · intro z hz
    rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hu, Complex.norm_exp, mul_comm]
    gcongr
    have hz' : δ ≤ z.re := hz
    simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    nlinarith

private lemma norm_exp_sub_le_two {s : ℂ} {δ u : ℝ} (hδ : δ ≤ 1) (hs : δ ≤ s.re) (hu : 0 ≤ u) :
    ‖cexp (-u) - cexp (-s * u)‖ ≤ 2 * Real.exp (-δ * u) := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp, two_mul]
  gcongr
  · simp only [neg_re, ofReal_re]; nlinarith
  · simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; nlinarith

private lemma norm_exp_sub_le_sqrt {s : ℂ} {δ u : ℝ} (hδ : δ ≤ 1) (hs : δ ≤ s.re) (hu : 0 ≤ u) :
    ‖cexp (-u) - cexp (-s * u)‖ ≤ √(2 * ‖s - 1‖) * √u * Real.exp (-δ * u) := by
  have h1 := norm_exp_sub_le_mul hδ hs hu
  have h2 := norm_exp_sub_le_two hδ hs hu
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hu, sq]
  calc _ ≤ (‖s - 1‖ * u * Real.exp (-δ * u)) * (2 * Real.exp (-δ * u)) := by gcongr
    _ = _ := by ring

private lemma inv_one_sub_exp_le {u : ℝ} (hu : 0 < u) : (1 - Real.exp (-u))⁻¹ ≤ 1 + u⁻¹ := by
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-u)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have : (1 + u⁻¹) * (1 - Real.exp (-u)) = (u + 1) * (1 - Real.exp (-u)) / u := by field_simp
  rw [this, le_div_iff₀ hu]
  nlinarith

lemma integrableOn_majorant {δ : ℝ} (hδ : 0 < δ) : IntegrableOn (majorant δ) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1 / 2) (p := 1) (b := δ)
    (by norm_num) one_pos hδ
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -1 / 2) (p := 1) (b := δ)
    (by norm_num) one_pos hδ
  refine (h1.add h2).congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu' : 0 < u := hu
  have : u ^ (-1 / 2 : ℝ) = u ^ (1 / 2 : ℝ) * u⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu']; norm_num
  simp only [Pi.add_apply, majorant, Real.rpow_one, Real.sqrt_eq_rpow, this]
  ring

private lemma norm_one_sub_exp {u : ℝ} (hu : 0 < u) : ‖1 - cexp (-u)‖ = 1 - Real.exp (-u) := by
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : (1 : ℂ) - cexp (-u) = ((1 - Real.exp (-u) : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_real, Real.norm_of_nonneg (by linarith)]

lemma norm_kernel_le {s : ℂ} {δ u : ℝ} (hδ : δ ≤ 1) (hs : δ ≤ s.re) (hu : 0 < u) :
    ‖(cexp (-u) - cexp (-s * u)) / (1 - cexp (-u))‖ ≤ √(2 * ‖s - 1‖) * majorant δ u := by
  rw [norm_div, norm_one_sub_exp hu, div_eq_mul_inv, majorant]
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc _ ≤ (√(2 * ‖s - 1‖) * √u * Real.exp (-δ * u)) * (1 + u⁻¹) := by
        gcongr
        · exact norm_exp_sub_le_sqrt hδ hs hu.le
        · exact inv_one_sub_exp_le hu
    _ = _ := by ring

end Science.Digamma
