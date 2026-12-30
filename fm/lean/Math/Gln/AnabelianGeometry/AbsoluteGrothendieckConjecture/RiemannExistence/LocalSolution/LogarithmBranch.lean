import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.Lo
open Complex
noncomputable section

def la (a : ℂ) (al : ℝ) (u : ℂ) : ℂ := log (-(I * (u - a))) - log (u - ((al - 1 : ℝ) : ℂ))

theorem lo_log_sub {x y δ d : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hy : δ ≤ y) (hd0 : 0 ≤ d) (hd : x - y ≤ d) :
    Real.log x - Real.log y ≤ d / δ := by
  have hy0 : 0 < y := hδ.trans_le hy
  rw [← Real.log_div hx.ne' hy0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy0)).trans ?_
  rw [div_sub_one hy0.ne']
  exact div_le_div₀ hd0 hd hδ hy

theorem lo_re (a : ℂ) (al : ℝ) (u : ℂ) :
    (la a al u).re = Real.log ‖u - a‖ - Real.log ‖u - ((al - 1 : ℝ) : ℂ)‖ := by
  unfold la
  rw [sub_re, log_re, log_re, norm_neg, norm_mul, norm_I, one_mul]

theorem lo_one_le {al : ℝ} {u : ℂ} (h : al < u.re) : 1 ≤ ‖u - ((al - 1 : ℝ) : ℂ)‖ := by
  have := re_le_norm (u - ((al - 1 : ℝ) : ℂ))
  rw [sub_re, ofReal_re] at this
  linarith

theorem lo_re_le {a : ℂ} {al : ℝ} {u : ℂ} (h : al < u.re) (hu : u ≠ a) :
    (la a al u).re ≤ ‖a - ((al - 1 : ℝ) : ℂ)‖ := by
  rw [lo_re, ← div_one ‖a - ((al - 1 : ℝ) : ℂ)‖]
  refine lo_log_sub (norm_pos_iff.2 (sub_ne_zero.2 hu)) one_pos (lo_one_le h) (norm_nonneg _) ?_
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← norm_neg]
  exact le_of_eq (by congr 1; ring)

theorem lo_norm_le {a : ℂ} {al δ : ℝ} {u : ℂ} (h : al < u.re) (hδ : 0 < δ) (hu : δ ≤ ‖u - a‖) :
    ‖la a al u‖ ≤ ‖a - ((al - 1 : ℝ) : ℂ)‖ + ‖a - ((al - 1 : ℝ) : ℂ)‖ / δ + 2 * Real.pi := by
  have h1 := lo_re_le (a := a) h (by rintro rfl; simp at hu; linarith)
  have h2 : -(la a al u).re ≤ ‖a - ((al - 1 : ℝ) : ℂ)‖ / δ := by
    rw [lo_re, neg_sub]
    refine lo_log_sub (one_pos.trans_le (lo_one_le h)) hδ hu (norm_nonneg _) ?_
    refine (norm_sub_norm_le _ _).trans ?_
    exact le_of_eq (by congr 1; ring)
  have h3 : |(la a al u).im| ≤ 2 * Real.pi := by
    unfold la
    rw [sub_im, log_im, log_im]
    have := abs_arg_le_pi (-(I * (u - a)))
    have := abs_arg_le_pi (u - ((al - 1 : ℝ) : ℂ))
    exact (abs_sub _ _).trans (by linarith)
  have h4 := norm_le_abs_re_add_abs_im (la a al u)
  have h5 := norm_nonneg (a - ((al - 1 : ℝ) : ℂ))
  have h6 : 0 ≤ ‖a - ((al - 1 : ℝ) : ℂ)‖ / δ := by positivity
  have h7 : |(la a al u).re| ≤ ‖a - ((al - 1 : ℝ) : ℂ)‖ + ‖a - ((al - 1 : ℝ) : ℂ)‖ / δ :=
    abs_le.2 ⟨by linarith, by linarith⟩
  linarith

theorem analyticAt_log_sub_ofReal {al : ℝ} {u : ℂ} (h : al < u.re) :
    AnalyticAt ℂ (fun z : ℂ => log (z - ((al - 1 : ℝ) : ℂ))) u := by
  refine AnalyticAt.clog (by fun_prop) (Or.inl ?_)
  rw [sub_re, ofReal_re]
  linarith

theorem analyticAt_logarithmBranch {a : ℂ} {al : ℝ} {u : ℂ} (h : al < u.re) (hu : u ≠ a) (hc : ¬ (u.re = a.re ∧ u.im < a.im)) :
    AnalyticAt ℂ (la a al) u := by
  refine AnalyticAt.sub (AnalyticAt.clog (by fun_prop) ?_) (analyticAt_log_sub_ofReal h)
  by_cases e : u.re = a.re
  · left
    have h1 : u.im ≠ a.im := fun e' => hu (Complex.ext e e')
    have h2 : a.im < u.im := lt_of_le_of_ne (not_lt.1 fun l => hc ⟨e, l⟩) h1.symm
    simpa using h2
  · right
    simpa [sub_eq_zero] using Ne.symm e

theorem lo_log_left {z : ℂ} (h : 0 < z.re) (hz : z.im ≤ 0) : log (-z) = log z + Real.pi * I := by
  have : arg (-z) = arg z + Real.pi :=
    arg_neg_eq_arg_add_pi_iff.2 (hz.lt_or_eq.imp id fun e => ⟨e, h⟩)
  rw [log, log, this, norm_neg]
  push_cast
  ring

theorem lo_log_right {z : ℂ} (hz : 0 < z.im) : log (-z) = log z - Real.pi * I := by
  rw [log, log, arg_neg_eq_arg_sub_pi_of_im_pos hz, norm_neg]
  push_cast
  ring

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.Lo
