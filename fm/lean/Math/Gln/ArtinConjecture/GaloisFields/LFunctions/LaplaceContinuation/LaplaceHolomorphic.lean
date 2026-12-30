import Gln.ArtinConjecture.GaloisFields.LFunctions.LaplaceContinuation.LaplaceInversion
set_option autoImplicit false
open MeasureTheory Complex Real Metric
noncomputable section
namespace ArtinGaloisProofs.a12_s3

theorem lap_term {f : ℝ → ℂ} {a b A B ε : ℝ} (hA : ∀ y, ‖f y‖ ≤ A * Real.exp (b * y))
    (hB : ∀ y, ‖f y‖ ≤ B * Real.exp (a * y)) {w : ℂ} (h1 : a + ε ≤ w.re) (h2 : w.re ≤ b - ε) (y : ℝ) :
    ‖f y * cexp (-w * y)‖ ≤ (|A| + |B|) * Real.exp (-ε * |y|) := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (-w * (y : ℂ)).re = -w.re * y := by simp
  rw [hre]
  rcases le_or_gt 0 y with hy | hy
  · calc ‖f y‖ * Real.exp (-w.re * y) ≤ B * Real.exp (a * y) * Real.exp (-w.re * y) := by gcongr; exact hB y
      _ = B * Real.exp ((a - w.re) * y) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ |B| * Real.exp (-ε * |y|) := by
        refine mul_le_mul (le_abs_self B) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
        rw [abs_of_nonneg hy]; nlinarith
      _ ≤ (|A| + |B|) * Real.exp (-ε * |y|) := by gcongr; linarith [abs_nonneg A]
  · calc ‖f y‖ * Real.exp (-w.re * y) ≤ A * Real.exp (b * y) * Real.exp (-w.re * y) := by gcongr; exact hA y
      _ = A * Real.exp ((b - w.re) * y) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ |A| * Real.exp (-ε * |y|) := by
        refine mul_le_mul (le_abs_self A) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
        rw [abs_of_neg hy]; nlinarith
      _ ≤ (|A| + |B|) * Real.exp (-ε * |y|) := by gcongr; linarith [abs_nonneg B]

theorem real_int {ε : ℝ} (hε : 0 < ε) (C : ℝ) : Integrable fun y : ℝ => C * Real.exp (-ε * |y|) := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := exp_abs_inv hε
  refine (integrable_inv_one_add_sq.const_mul (|C| * C₃)).mono' (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC₃ y) (abs_nonneg C)

theorem lap_diff {f : ℝ → ℂ} (hf : Continuous f) {a b A B : ℝ}
    (hA : ∀ y, ‖f y‖ ≤ A * Real.exp (b * y)) (hB : ∀ y, ‖f y‖ ≤ B * Real.exp (a * y)) :
    DifferentiableOn ℂ (fun w : ℂ => ∫ y : ℝ, f y * cexp (-w * y)) {w | a < w.re ∧ w.re < b} := by
  intro w₀ hw₀
  obtain ⟨ha, hb⟩ := hw₀
  set ε := min (w₀.re - a) (b - w₀.re) / 2 with hε
  have hε0 : 0 < ε := by have := lt_min (sub_pos.2 ha) (sub_pos.2 hb); linarith
  have hεa : ε ≤ (w₀.re - a) / 2 := by have := min_le_left (w₀.re - a) (b - w₀.re); linarith
  have hεb : ε ≤ (b - w₀.re) / 2 := by have := min_le_right (w₀.re - a) (b - w₀.re); linarith
  have hball : ∀ w ∈ ball w₀ ε, a + ε ≤ w.re ∧ w.re ≤ b - ε := by
    intro w hw
    have h := abs_re_le_norm (w - w₀)
    rw [mem_ball, dist_eq_norm] at hw
    rw [sub_re, abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hcont : ∀ w : ℂ, Continuous fun y : ℝ => f y * cexp (-w * y) := fun w =>
    hf.mul (Complex.continuous_exp.comp (by fun_prop))
  set bd : ℝ → ℝ := fun y => (|A| + |B|) * (2 / ε) * Real.exp (-(ε / 2) * |y|)
  have hbd : Integrable bd := real_int (by linarith) _
  have hF0 : Integrable fun y : ℝ => f y * cexp (-w₀ * y) := by
    refine (real_int hε0 (|A| + |B|)).mono' (hcont w₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    exact lap_term hA hB (hball w₀ (mem_ball_self hε0)).1 (hball w₀ (mem_ball_self hε0)).2 y
  have hder : ∀ (y : ℝ) (w : ℂ), HasDerivAt (fun w : ℂ => f y * cexp (-w * y))
      (f y * (cexp (-w * y) * (-1 * (y : ℂ)))) w := by
    intro y w
    exact (((hasDerivAt_id w).neg.mul_const (y : ℂ)).cexp).const_mul (f y)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := w₀)
    (F := fun w y => f y * cexp (-w * y)) (F' := fun w y => f y * (cexp (-w * y) * (-1 * (y : ℂ))))
    (bound := bd) (ball_mem_nhds w₀ hε0)
    (Filter.Eventually.of_forall fun w => (hcont w).aestronglyMeasurable) hF0
    (Continuous.aestronglyMeasurable (by
      exact hf.mul ((Complex.continuous_exp.comp (by fun_prop)).mul (by fun_prop))))
    (Filter.Eventually.of_forall fun y w hw => ?_) hbd (Filter.Eventually.of_forall fun y w _ => hder y w)
  · exact key.2.differentiableAt.differentiableWithinAt
  · have h1 := lap_term hA hB (hball w hw).1 (hball w hw).2 y
    have e : ‖f y * (cexp (-w * y) * (-1 * (y : ℂ)))‖ = ‖f y * cexp (-w * y)‖ * |y| := by
      rw [norm_mul, norm_mul, norm_mul]; simp; ring
    rw [e]
    have hy : |y| ≤ (2 / ε) * Real.exp ((ε / 2) * |y|) := by
      have := Real.add_one_le_exp ((ε / 2) * |y|)
      rw [div_mul_eq_mul_div, le_div_iff₀ hε0]; nlinarith [abs_nonneg y]
    calc ‖f y * cexp (-w * y)‖ * |y| ≤ ((|A| + |B|) * Real.exp (-ε * |y|)) * ((2 / ε) * Real.exp ((ε / 2) * |y|)) := by
          gcongr
      _ = bd y := by
        simp only [bd]; rw [show (|A| + |B|) * Real.exp (-ε * |y|) * (2 / ε * Real.exp (ε / 2 * |y|)) =
          (|A| + |B|) * (2 / ε) * (Real.exp (-ε * |y|) * Real.exp (ε / 2 * |y|)) by ring, ← Real.exp_add]
        ring_nf

end ArtinGaloisProofs.a12_s3
