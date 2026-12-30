import Mathlib

open MeasureTheory Complex Metric Filter
open scoped Topology

namespace GeneralLinearForms.Proofs₂.HolomorphicFourierStep

theorem hol_int {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (U : Set ℂ) (hU : IsOpen U)
    (F : ℂ → X → ℂ) (M : ℝ) (hm : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (hb : ∀ᵐ x ∂μ, ∀ z ∈ U, ‖F z x‖ ≤ M) (hd : ∀ x, DifferentiableOn ℂ (fun z => F z x) U) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x ∂μ) U := by
  intro z0 hz0
  obtain ⟨ε', hε', hball'⟩ := Metric.isOpen_iff.1 hU z0 hz0
  set ε := ε' / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hsub : ∀ z ∈ ball z0 ε, closedBall z ε ⊆ U := by
    intro z hz y hy
    apply hball'
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hy
    calc dist y z0 ≤ dist y z + dist z z0 := dist_triangle _ _ _
      _ < ε + ε := by linarith
      _ = ε' := by rw [hε]; ring
  have hsU : ball z0 ε ⊆ U := fun z hz => hsub z hz (mem_closedBall_self hε0.le)
  have hder : ∀ x, ∀ z ∈ ball z0 ε, HasDerivAt (fun z => F z x) (deriv (fun z => F z x) z) z := by
    intro x z hz
    exact ((hd x).differentiableAt (hU.mem_nhds (hsU hz))).hasDerivAt
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun z => F z x) z0) μ := by
    obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto (𝓝[≠] z0)
    have hev : ∀ᶠ n in atTop, u n ∈ U := hu (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz0))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hu' : Tendsto (fun n => u (n + N)) atTop (𝓝[≠] z0) := (tendsto_add_atTop_iff_nat N).2 hu
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => (u (n + N) - z0)⁻¹ • (F (u (n + N)) x - F z0 x)) ?_ ?_
    · intro n
      exact ((hm _ (hN _ (Nat.le_add_left _ _))).sub (hm _ hz0)).const_smul ((u (n + N) - z0)⁻¹)
    · refine Eventually.of_forall fun x => ?_
      have := (hasDerivAt_iff_tendsto_slope.1 (hder x z0 (mem_ball_self hε0))).comp hu'
      exact this
  have hint : Integrable (F z0) μ :=
    Integrable.of_bound (hm z0 hz0) M (hb.mono fun x hx => hx z0 hz0)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (x₀ := z0)
    (s := ball z0 ε) (bound := fun _ => M / ε) (F' := fun z x => deriv (fun z => F z x) z)
    (ball_mem_nhds z0 hε0)
    (by filter_upwards [hU.mem_nhds hz0] with z hz using hm z hz) hint hmeas
    (by
      filter_upwards [hb] with x hx z hz
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε0
        ((hd x).diffContOnCl_ball (hsub z hz))
        (fun y hy => hx y (hsub z hz (sphere_subset_closedBall hy))))
    (integrable_const _)
    (Eventually.of_forall fun x z hz => hder x z hz)
  exact this.2.differentiableAt.differentiableWithinAt

end GeneralLinearForms.Proofs₂.HolomorphicFourierStep
