import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.StripSplitting.KernelIntegral

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
open MeasureTheory
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def gg (M : ℝ) (f : ℂ → E) (z w : ℂ) : E := ((M : ℂ) / (w - z + M)) • dslope f z w

theorem poleRemovedIntegrand_of_ne (M : ℝ) (f : ℂ → E) (z w : ℂ) (h : w ≠ z) : gg M f z w = kk M (w - z) • (f w - f z) := by
  rw [gg, dslope_of_ne f h, slope_def_module, smul_smul, kk, mul_comm (w - z), ← div_div, div_eq_mul_inv _ (w - z)]

theorem isOpen_strip₂ (s t : ℝ) : IsOpen (OpenVerticalStrip s t) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem differentiableOn_poleRemovedIntegrand (M s t : ℝ) (hM : t - s < M) (f : ℂ → E) (hf : DifferentiableOn ℂ f (OpenVerticalStrip s t)) (z : ℂ)
    (hz : z ∈ OpenVerticalStrip s t) : DifferentiableOn ℂ (gg M f z) (OpenVerticalStrip s t) := by
  have h1 := (Complex.differentiableOn_dslope ((isOpen_strip₂ s t).mem_nhds hz)).2 hf
  refine DifferentiableOn.smul (c := fun w : ℂ => (M : ℂ) / (w - z + M)) ?_ h1
  refine (differentiableOn_const _).div (by fun_prop) fun w hw h => ?_
  have := congrArg Complex.re h
  simp at this
  linarith [hw.1, hz.2]

theorem norm_poleRemovedIntegrand_le (M s t B : ℝ) (hM : t - s < M) (f : ℂ → E) (hf : DifferentiableOn ℂ f (OpenVerticalStrip s t))
    (hb : ∀ u ∈ OpenVerticalStrip s t, ‖f u‖ ≤ B) (z : ℂ) (hz : z ∈ OpenVerticalStrip s t) :
    ∃ C : ℝ, ∀ u ∈ OpenVerticalStrip s t, ‖gg M f z u‖ ≤ C / (1 + u.im ^ 2) := by
  obtain ⟨z1, z2⟩ := id hz
  obtain ⟨ρ, hρ, r1, r2, r3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < z.re - s ∧ ρ < t - z.re ∧ ρ < M - (t - s) := by
    obtain ⟨ρ, p1, p2⟩ := exists_between (lt_min (lt_min (sub_pos.2 z1) (sub_pos.2 z2)) (sub_pos.2 hM))
    rw [lt_min_iff, lt_min_iff] at p2
    exact ⟨ρ, p1, p2.1.1, p2.1.2, p2.2⟩
  have hsub : Metric.closedBall z ρ ⊆ OpenVerticalStrip s t := by
    intro w hw
    have d : ‖w - z‖ ≤ ρ := by simpa [dist_eq_norm] using hw
    have d1 : |w.re - z.re| ≤ ρ := le_trans (by simpa using Complex.abs_re_le_norm (w - z)) d
    exact ⟨by linarith [(abs_le.1 d1).1], by linarith [(abs_le.1 d1).2]⟩
  obtain ⟨D, hD⟩ := (isCompact_closedBall z ρ).exists_bound_of_continuousOn
    ((differentiableOn_poleRemovedIntegrand M s t hM f hf z hz).continuousOn.mono hsub)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD z (Metric.mem_closedBall_self hρ.le))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hb z hz)
  obtain ⟨C, hC, hk⟩ := norm_cauchyKernel_le M ρ (by linarith) hρ
  refine ⟨max (D * (1 + ρ ^ 2)) (C * (B + B)) * (2 + 2 * z.im ^ 2), fun u hu => ?_⟩
  have main : ‖gg M f z u‖ ≤ max (D * (1 + ρ ^ 2)) (C * (B + B)) * (1 + (u.im - z.im) ^ 2)⁻¹ := by
    rcases le_total ‖u - z‖ ρ with d | d
    · have d2 : |u.im - z.im| ≤ ρ := le_trans (by simpa using Complex.abs_im_le_norm (u - z)) d
      have q : (u.im - z.im) ^ 2 ≤ ρ ^ 2 := sq_le_sq' (abs_le.1 d2).1 (abs_le.1 d2).2
      refine (hD u (by simpa [dist_eq_norm] using d)).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hD0
    · have hne : u ≠ z := fun h => by
        rw [h, sub_self, norm_zero] at d
        linarith
      have a2 : u.re - z.re + M ≤ ‖u - z + M‖ := by simpa using Complex.re_le_norm (u - z + M)
      have k1 := hk (u - z) d (by linarith [hu.1])
      rw [Complex.sub_im] at k1
      have k2 : ‖f u - f z‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add (hb u hu) (hb z hz))
      rw [poleRemovedIntegrand_of_ne M f z u hne, norm_smul]
      refine (mul_le_mul k1 k2 (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [div_eq_mul_inv, mul_assoc]
  exact main.trans (mul_le_mul_of_nonneg_left (inv_one_add_sub_sq_le_peetre u.im z.im) (le_max_of_le_left (by positivity)))

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
