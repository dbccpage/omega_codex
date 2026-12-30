import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.BorelCaratheodory
set_option autoImplicit false
open Complex Metric Set
noncomputable section
namespace ArtinGaloisProofs.LowerBoundNearExceptionalZero

theorem local_step (f : ℂ → ℂ) (c z : ℂ) (R U l : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (hf : DifferentiableOn ℂ f (ball c (2 * R))) (hU : ∀ w ∈ closedBall c R, ‖f w‖ ≤ U)
    (hl : 0 < l) (hlc : l ≤ ‖f c‖) (hz : ‖z - c‖ ≤ R / 8)
    (hzero : ∀ ζ₁ ∈ closedBall c R, ∀ ζ₂ ∈ closedBall c R, f ζ₁ = 0 → f ζ₂ = 0 → ζ₁ = ζ₂ ∧ deriv f ζ₁ ≠ 0) :
    let s := 8 * (Real.log (2 * U / (R * l)) + 1) * ‖z - c‖ / R
    (∃ ζ ∈ closedBall c (R / 2), f ζ = 0 ∧ ‖z - ζ‖ ≤ 1 ∧
      l * Real.exp (-s) * ‖z - ζ‖ ≤ ‖f z‖ ∧ ‖f z‖ ≤ 2 * U / R * Real.exp s * ‖z - ζ‖) ∨
    ((∀ ζ ∈ closedBall c (R / 2), f ζ ≠ 0) ∧ l * Real.exp (-s) ≤ ‖f z‖ ∧ ‖f z‖ ≤ U * Real.exp s) := by
  intro s
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hfc : 0 < ‖f c‖ := lt_of_lt_of_le hl hlc
  have hUc : ‖f c‖ ≤ U := hU c hcR
  have hU0 : 0 < U := lt_of_lt_of_le hfc hUc
  have hzc0 : 0 ≤ ‖z - c‖ := norm_nonneg _
  have hq : U / ‖f c‖ ≤ 2 * U / (R * l) := by
    rw [div_le_div_iff₀ hfc (by positivity)]
    have : R * l ≤ 2 * ‖f c‖ := by nlinarith
    nlinarith
  have hlogq : Real.log (U / ‖f c‖) ≤ Real.log (2 * U / (R * l)) :=
    Real.log_le_log (by positivity) hq
  by_cases hex : ∃ ζ ∈ closedBall c (R / 2), f ζ = 0
  · obtain ⟨ζ, hζ, hfζ⟩ := hex
    left
    have hζR : ζ ∈ closedBall c R := closedBall_subset_closedBall (by linarith) hζ
    have hζc : ‖ζ - c‖ ≤ R / 2 := by rw [← dist_eq_norm]; exact hζ
    have hdζ : deriv f ζ ≠ 0 := (hzero ζ hζR ζ hζR hfζ hfζ).2
    set F := dslope f ζ with hFdef
    have hball2 : ball c (2 * R) ∈ nhds ζ := by
      apply isOpen_ball.mem_nhds
      rw [mem_ball, dist_eq_norm]; linarith
    have hFd : DifferentiableOn ℂ F (ball c (2 * R)) := (Complex.differentiableOn_dslope hball2).2 hf
    have hfF : ∀ w, f w = (w - ζ) * F w := by
      intro w
      have := sub_smul_dslope f ζ w
      rw [hfζ, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hFne : ∀ w ∈ ball c R, F w ≠ 0 := by
      intro w hw
      by_cases hwζ : w = ζ
      · rw [hwζ, hFdef, dslope_same]; exact hdζ
      · intro h0
        have : f w = 0 := by rw [hfF w, h0, mul_zero]
        exact hwζ (hzero w (ball_subset_closedBall hw) ζ hζR this hfζ).1
    have hsub : closedBall c R ⊆ ball c (2 * R) := closedBall_subset_ball (by linarith)
    have hFU : ∀ w ∈ ball c R, ‖F w‖ ≤ 2 * U / R := by
      intro w hw
      have hdc : DiffContOnCl ℂ F (ball c R) := by
        refine (hFd.mono ?_).diffContOnCl
        rw [closure_ball c hR.ne']; exact hsub
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_ (subset_closure hw)
      intro v hv
      rw [frontier_ball c hR.ne', mem_sphere, dist_eq_norm] at hv
      have hvζ : R / 2 ≤ ‖v - ζ‖ := by
        have := norm_sub_le (v - ζ) (c - ζ)
        have h2 : ‖c - ζ‖ = ‖ζ - c‖ := norm_sub_rev _ _
        have h3 : v - ζ - (c - ζ) = v - c := by ring
        have h4 := norm_sub_norm_le (v - c) (ζ - c)
        have h5 : v - c - (ζ - c) = v - ζ := by ring
        rw [h5] at h4
        linarith
      have hv0 : 0 < ‖v - ζ‖ := by linarith
      have hfv : ‖f v‖ ≤ U := hU v (by rw [mem_closedBall, dist_eq_norm]; linarith)
      have : ‖f v‖ = ‖v - ζ‖ * ‖F v‖ := by rw [hfF v, norm_mul]
      rw [le_div_iff₀ hR]
      nlinarith [norm_nonneg (F v)]
    have hcζ : c ≠ ζ := by
      intro h; rw [h] at hfc; rw [hfζ, norm_zero] at hfc; exact lt_irrefl _ hfc
    have hcζ0 : 0 < ‖c - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hcζ)
    have hcζ1 : ‖c - ζ‖ ≤ 1 := by rw [norm_sub_rev]; linarith
    have hFc : ‖f c‖ ≤ ‖F c‖ := by
      have : ‖f c‖ = ‖c - ζ‖ * ‖F c‖ := by rw [hfF c, norm_mul]
      nlinarith [norm_nonneg (F c)]
    have hFc0 : 0 < ‖F c‖ := lt_of_lt_of_le hfc hFc
    have hFcU : ‖F c‖ ≤ 2 * U / R := hFU c (mem_ball_self hR)
    have hln := log_near F c z R (2 * U / R) hR (hFd.mono (ball_subset_ball (by linarith))) hFne hFU (by linarith)
    have hlogq' : Real.log (2 * U / R / ‖F c‖) ≤ Real.log (2 * U / (R * l)) := by
      apply Real.log_le_log (by positivity)
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : R * l ≤ R * ‖F c‖ := by nlinarith
      nlinarith
    have hs : |Real.log ‖F z‖ - Real.log ‖F c‖| ≤ s := by
      refine hln.trans ?_
      show 4 * (Real.log (2 * U / R / ‖F c‖) + 1) * ‖z - c‖ / R ≤ 8 * (Real.log (2 * U / (R * l)) + 1) * ‖z - c‖ / R
      have h0 : 0 ≤ Real.log (2 * U / R / ‖F c‖) := Real.log_nonneg (by rw [le_div_iff₀ hFc0]; linarith)
      apply div_le_div_of_nonneg_right _ hR.le
      apply mul_le_mul_of_nonneg_right _ hzc0
      linarith
    have hFz0 : F z ≠ 0 := hFne z (by rw [mem_ball, dist_eq_norm]; linarith)
    have hFzp : 0 < ‖F z‖ := norm_pos_iff.2 hFz0
    have hlow : ‖F c‖ * Real.exp (-s) ≤ ‖F z‖ := by
      have : Real.log ‖F c‖ - s ≤ Real.log ‖F z‖ := by linarith [neg_abs_le (Real.log ‖F z‖ - Real.log ‖F c‖)]
      calc ‖F c‖ * Real.exp (-s) = Real.exp (Real.log ‖F c‖ - s) := by
            rw [Real.exp_sub, Real.exp_log hFc0, div_eq_mul_inv, Real.exp_neg]
        _ ≤ Real.exp (Real.log ‖F z‖) := Real.exp_le_exp.2 this
        _ = ‖F z‖ := Real.exp_log hFzp
    have hupp : ‖F z‖ ≤ ‖F c‖ * Real.exp s := by
      have : Real.log ‖F z‖ ≤ Real.log ‖F c‖ + s := by linarith [le_abs_self (Real.log ‖F z‖ - Real.log ‖F c‖)]
      calc ‖F z‖ = Real.exp (Real.log ‖F z‖) := (Real.exp_log hFzp).symm
        _ ≤ Real.exp (Real.log ‖F c‖ + s) := Real.exp_le_exp.2 this
        _ = ‖F c‖ * Real.exp s := by rw [Real.exp_add, Real.exp_log hFc0]
    have hzζ : ‖z - ζ‖ ≤ 1 := by
      have := norm_sub_le (z - c) (ζ - c)
      have h5 : z - c - (ζ - c) = z - ζ := by ring
      rw [h5] at this; linarith
    refine ⟨ζ, hζ, hfζ, hzζ, ?_, ?_⟩
    · rw [hfF z, norm_mul]
      have : l * Real.exp (-s) ≤ ‖F z‖ := le_trans (mul_le_mul_of_nonneg_right (hlc.trans hFc) (Real.exp_pos _).le) hlow
      nlinarith [norm_nonneg (z - ζ)]
    · rw [hfF z, norm_mul]
      have : ‖F z‖ ≤ 2 * U / R * Real.exp s := le_trans hupp (mul_le_mul_of_nonneg_right hFcU (Real.exp_pos _).le)
      nlinarith [norm_nonneg (z - ζ)]
  · right
    push_neg at hex
    have hR2 : 0 < R / 2 := by linarith
    have hne : ∀ w ∈ ball c (R / 2), f w ≠ 0 := fun w hw => hex w (ball_subset_closedBall hw)
    have hU' : ∀ w ∈ ball c (R / 2), ‖f w‖ ≤ U := fun w hw =>
      hU w (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw))
    have hln := log_near f c z (R / 2) U hR2 (hf.mono (ball_subset_ball (by linarith))) hne hU' (by linarith)
    have hs : |Real.log ‖f z‖ - Real.log ‖f c‖| ≤ s := by
      refine hln.trans ?_
      show 4 * (Real.log (U / ‖f c‖) + 1) * ‖z - c‖ / (R / 2) ≤ 8 * (Real.log (2 * U / (R * l)) + 1) * ‖z - c‖ / R
      have h0 : 0 ≤ Real.log (U / ‖f c‖) := Real.log_nonneg (by rw [le_div_iff₀ hfc]; linarith)
      rw [div_div_eq_mul_div, div_le_div_iff₀ hR hR]
      have : 0 ≤ (Real.log (2 * U / (R * l)) - Real.log (U / ‖f c‖)) * ‖z - c‖ * R := by
        apply mul_nonneg (mul_nonneg (by linarith) hzc0) hR.le
      nlinarith
    have hfz0 : f z ≠ 0 := hex z (by rw [mem_closedBall, dist_eq_norm]; linarith)
    have hfzp : 0 < ‖f z‖ := norm_pos_iff.2 hfz0
    refine ⟨hex, ?_, ?_⟩
    · have : Real.log ‖f c‖ - s ≤ Real.log ‖f z‖ := by linarith [neg_abs_le (Real.log ‖f z‖ - Real.log ‖f c‖)]
      calc l * Real.exp (-s) ≤ ‖f c‖ * Real.exp (-s) := mul_le_mul_of_nonneg_right hlc (Real.exp_pos _).le
        _ = Real.exp (Real.log ‖f c‖ - s) := by rw [Real.exp_sub, Real.exp_log hfc, div_eq_mul_inv, Real.exp_neg]
        _ ≤ Real.exp (Real.log ‖f z‖) := Real.exp_le_exp.2 this
        _ = ‖f z‖ := Real.exp_log hfzp
    · have : Real.log ‖f z‖ ≤ Real.log ‖f c‖ + s := by linarith [le_abs_self (Real.log ‖f z‖ - Real.log ‖f c‖)]
      calc ‖f z‖ = Real.exp (Real.log ‖f z‖) := (Real.exp_log hfzp).symm
        _ ≤ Real.exp (Real.log ‖f c‖ + s) := Real.exp_le_exp.2 this
        _ = ‖f c‖ * Real.exp s := by rw [Real.exp_add, Real.exp_log hfc]
        _ ≤ U * Real.exp s := mul_le_mul_of_nonneg_right hUc (Real.exp_pos _).le

end ArtinGaloisProofs.LowerBoundNearExceptionalZero
