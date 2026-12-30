import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
noncomputable section
namespace ArtinGaloisProofs.A6High

theorem diffOn_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : Set ℂ} (hU : IsOpen U)
    {F : ℂ → α → ℂ} {bound : α → ℝ} (hb : Integrable bound μ)
    (hm : ∀ w ∈ U, AEStronglyMeasurable (F w) μ) (hle : ∀ w ∈ U, ∀ x, ‖F w x‖ ≤ bound x)
    (hd : ∀ x, DifferentiableOn ℂ (fun w => F w x) U) :
    DifferentiableOn ℂ (fun w => ∫ x, F w x ∂μ) U := by
  intro w₀ hw₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU w₀ hw₀
  have hq : 0 < ε / 4 := by positivity
  have hsub : ∀ w ∈ ball w₀ (ε / 2), closedBall w (ε / 4) ⊆ U := by
    intro w hw z hz
    apply hball
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hz
    calc dist z w₀ ≤ dist z w + dist w w₀ := dist_triangle _ _ _
      _ < ε := by linarith
  have hdiff : ∀ x, ∀ w ∈ ball w₀ (ε / 2), HasDerivAt (fun w => F w x) (deriv (fun w => F w x) w) w := by
    intro x w hw
    have hwU : w ∈ U := hsub w hw (mem_closedBall_self hq.le)
    exact ((hd x).differentiableAt (hU.mem_nhds hwU)).hasDerivAt
  have hbd : ∀ x, ∀ w ∈ ball w₀ (ε / 2), ‖deriv (fun w => F w x) w‖ ≤ bound x / (ε / 4) := by
    intro x w hw
    apply norm_deriv_le_of_forall_mem_sphere_norm_le hq
    · exact (hd x).mono (hsub w hw) |>.diffContOnCl_ball le_rfl |> fun h => by
        exact DifferentiableOn.diffContOnCl ((hd x).mono (by
          rw [closure_ball w hq.ne']; exact hsub w hw))
    · intro z hz
      exact hle z (hsub w hw (sphere_subset_closedBall hz)) x
  have hw0U : w₀ ∈ U := hw₀
  have hint0 : Integrable (F w₀) μ :=
    Integrable.mono' hb (hm w₀ hw0U) (Eventually.of_forall fun x => hle w₀ hw0U x)
  have hmeasD : AEStronglyMeasurable (fun x => deriv (fun w => F w x) w₀) μ := by
    let t : ℕ → ℂ := fun n => ((ε / 4 / (n + 2) : ℝ) : ℂ)
    have ht0 : ∀ n, t n ≠ 0 := fun n => by
      simp only [t, ne_eq, Complex.ofReal_eq_zero]; positivity
    have htn : ∀ n, ‖t n‖ < ε := fun n => by
      simp only [t, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hlim : Tendsto t atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun n : ℕ => (ε / 4 / (n + 2) : ℝ)) atTop (𝓝 0) := by
          apply Tendsto.div_atTop tendsto_const_nhds
          exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
        rw [Complex.ofReal_zero] at h2
        exact h2
      · exact Eventually.of_forall fun n => ht0 n
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => (t n)⁻¹ • (F (w₀ + t n) x - F w₀ x))
    · intro n
      have hmem : w₀ + t n ∈ U := hball (by rw [mem_ball, dist_eq_norm]; simpa using htn n)
      exact ((hm _ hmem).sub (hm w₀ hw0U)).const_smul (t n)⁻¹
    · refine Eventually.of_forall fun x => ?_
      have := (hdiff x w₀ (mem_ball_self (by positivity))).tendsto_slope_zero
      exact this.comp hlim
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun w x => F w x)
    (x₀ := w₀) (s := ball w₀ (ε / 2)) (bound := fun x => bound x / (ε / 4))
    (ball_mem_nhds w₀ (by positivity))
    (Eventually.mono (hU.mem_nhds hw0U) fun w hw => hm w hw) hint0 hmeasD
    (Eventually.of_forall fun x w hw => hbd x w hw) (hb.div_const _)
    (Eventually.of_forall fun x w hw => hdiff x w hw)
  exact key.2.differentiableAt.differentiableWithinAt

end ArtinGaloisProofs.A6High
