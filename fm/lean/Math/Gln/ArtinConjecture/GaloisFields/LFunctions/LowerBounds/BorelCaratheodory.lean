import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.AbsMax
set_option autoImplicit false
open Complex Metric Set
noncomputable section
namespace ArtinGaloisProofs.LowerBoundNearExceptionalZero

theorem exists_log (F : ℂ → ℂ) (c : ℂ) (r : ℝ) (hF : DifferentiableOn ℂ F (ball c r))
    (hne : ∀ w ∈ ball c r, F w ≠ 0) (hr : 0 < r) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball c r) ∧ G c = 0 ∧ ∀ w ∈ ball c r, F w = F c * exp (G w) := by
  have hd : DifferentiableOn ℂ (fun w => deriv F w / F w) (ball c r) :=
    (hF.deriv isOpen_ball).div hF hne
  obtain ⟨P, hP0, hP⟩ := (hd.isExactOn_ball).with_val_at c 0
  have hH : ∀ w ∈ ball c r, HasDerivAt (fun w => F w * exp (-P w)) 0 w := by
    intro w hw
    have hFw : HasDerivAt F (deriv F w) w :=
      (hF.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hE : HasDerivAt (fun x => exp (-P x)) (exp (-P w) * -(deriv F w / F w)) w := (hP w hw).neg.cexp
    have h2 : HasDerivAt (fun x => F x * exp (-P x))
        (deriv F w * exp (-P w) + F w * (exp (-P w) * -(deriv F w / F w))) w := hFw.mul hE
    have hv : deriv F w * exp (-P w) + F w * (exp (-P w) * -(deriv F w / F w)) = 0 := by
      have h3 : F w * (deriv F w / F w) = deriv F w := mul_div_cancel₀ _ (hne w hw)
      calc _ = exp (-P w) * (deriv F w - F w * (deriv F w / F w)) := by ring
        _ = 0 := by rw [h3, sub_self, mul_zero]
    rw [hv] at h2
    exact h2
  have hconst : ∀ w ∈ ball c r, F w * exp (-P w) = F c * exp (-P c) := by
    intro w hw
    refine IsOpen.is_const_of_deriv_eq_zero isOpen_ball (convex_ball c r).isPreconnected
      (fun x hx => (hH x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hH x hx).deriv) hw
      (mem_ball_self hr)
  refine ⟨P, fun x hx => (hP x hx).differentiableAt.differentiableWithinAt, hP0, fun w hw => ?_⟩
  have h := hconst w hw
  rw [hP0, neg_zero, exp_zero, mul_one] at h
  calc F w = F w * exp (-P w) * exp (P w) := by rw [mul_assoc, ← exp_add]; simp
    _ = F c * exp (P w) := by rw [h]

theorem log_near (F : ℂ → ℂ) (c z : ℂ) (r U : ℝ) (hr : 0 < r) (hF : DifferentiableOn ℂ F (ball c r))
    (hne : ∀ w ∈ ball c r, F w ≠ 0) (hU : ∀ w ∈ ball c r, ‖F w‖ ≤ U) (hz : ‖z - c‖ ≤ r / 2) :
    |Real.log ‖F z‖ - Real.log ‖F c‖| ≤ 4 * (Real.log (U / ‖F c‖) + 1) * ‖z - c‖ / r := by
  obtain ⟨G, hG, hG0, hFG⟩ := exists_log F c r hF hne hr
  have hc : c ∈ ball c r := mem_ball_self hr
  have hFc : 0 < ‖F c‖ := norm_pos_iff.2 (hne c hc)
  have hUc : ‖F c‖ ≤ U := hU c hc
  have hre : ∀ w ∈ ball c r, (G w).re = Real.log ‖F w‖ - Real.log ‖F c‖ := by
    intro w hw
    rw [hFG w hw, norm_mul, norm_exp, Real.log_mul hFc.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  set M := Real.log (U / ‖F c‖) + 1 with hMdef
  have hlog0 : 0 ≤ Real.log (U / ‖F c‖) := Real.log_nonneg (by rw [le_div_iff₀ hFc]; linarith)
  have hM : 0 < M := by linarith
  let g : ℂ → ℂ := fun w => G (w + c)
  have hmaps : ∀ w ∈ ball (0 : ℂ) r, w + c ∈ ball c r := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    simpa using hw
  have hg : DifferentiableOn ℂ g (ball 0 r) :=
    hG.comp (differentiableOn_id.add_const c) (fun w hw => hmaps w hw)
  have hg1 : MapsTo g (ball 0 r) {z | z.re ≤ M} := by
    intro w hw
    have hw' := hmaps w hw
    show (G (w + c)).re ≤ M
    rw [hre _ hw']
    have hFw : 0 < ‖F (w + c)‖ := norm_pos_iff.2 (hne _ hw')
    have : Real.log ‖F (w + c)‖ ≤ Real.log U := Real.log_le_log hFw (hU _ hw')
    rw [hMdef, Real.log_div (by linarith) hFc.ne']
    linarith
  have hzr : ‖z - c‖ < r := by linarith
  have hzb : z - c ∈ ball (0 : ℂ) r := by rw [mem_ball, dist_zero_right]; exact hzr
  have hBC := Complex.borelCaratheodory_zero hM hg hg1 hr hzb (by simp [g, hG0])
  have hgz : g (z - c) = G z := by simp [g]
  rw [hgz] at hBC
  have hzb' : z ∈ ball c r := by rw [mem_ball, dist_eq_norm]; exact hzr
  rw [← hre z hzb']
  calc |(G z).re| ≤ ‖G z‖ := abs_re_le_norm _
    _ ≤ 2 * M * ‖z - c‖ / (r - ‖z - c‖) := hBC
    _ ≤ 4 * M * ‖z - c‖ / r := by
        rw [div_le_div_iff₀ (by linarith) hr]
        have h0 : 0 ≤ M * ‖z - c‖ := mul_nonneg hM.le (norm_nonneg _)
        nlinarith

end ArtinGaloisProofs.LowerBoundNearExceptionalZero
