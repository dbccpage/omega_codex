import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.IntermediateStatements

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.HolomorphicLineIntegrals
open MeasureTheory Filter Topology Metric
noncomputable section

theorem holomorphic_parametric_integral : Par_Cut := by
  intro E _ _ _ U K hU hd hc hb z0 hz0
  obtain ⟨r, b, hr, hbi, hbd⟩ := hb z0 hz0
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU z0 hz0
  have hU0 : U ∈ 𝓝 z0 := hU.mem_nhds hz0
  set ρ : ℝ := min δ r / 2 with hρ
  have hρ0 : 0 < ρ := by have := lt_min hδ hr; positivity
  have hsub : ∀ z ∈ ball z0 ρ, closedBall z ρ ⊆ ball z0 (min δ r) := by
    intro z hz w hw
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    have := dist_triangle w z z0
    linarith
  have hU1 : ball z0 (min δ r) ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hδU
  have hB1 : ball z0 (min δ r) ⊆ ball z0 r := ball_subset_ball (min_le_right _ _)
  have hmeas : AEStronglyMeasurable (fun y : ℝ => deriv (fun z : ℂ => K z y) z0) volume := by
    have hm : ∀ z : ℂ, AEStronglyMeasurable
        (fun y : ℝ => (U.indicator (fun w : ℂ => slope (fun v : ℂ => K v y) z0 w) z)) volume := by
      intro z
      by_cases hz : z ∈ U
      · simp only [Set.indicator_of_mem hz, slope, vsub_eq_sub]
        exact (((hc z hz).sub (hc z0 hz0)).const_smul _).aestronglyMeasurable
      · simp only [Set.indicator_of_notMem hz]
        exact aestronglyMeasurable_const
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z0) hm (Eventually.of_forall fun y => ?_)
    have h1 := hasDerivAt_iff_tendsto_slope.1 ((hd y).differentiableAt hU0).hasDerivAt
    refine h1.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU0] with z hz
    rw [Set.indicator_of_mem hz]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ)) (F := K)
    (x₀ := z0) (s := ball z0 ρ) (bound := fun y : ℝ => b y / ρ)
    (F' := fun (z : ℂ) (y : ℝ) => deriv (fun v : ℂ => K v y) z) (ball_mem_nhds z0 hρ0)
    (by filter_upwards [hU0] with z hz using (hc z hz).aestronglyMeasurable)
    (hbi.mono' (hc z0 hz0).aestronglyMeasurable
      (Eventually.of_forall fun y => hbd z0 (mem_ball_self hr) y))
    hmeas
    (Eventually.of_forall fun y z hz => by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 ?_ ?_
      · exact ((hd y).mono ((closure_ball_subset_closedBall.trans (hsub z hz)).trans hU1)).diffContOnCl
      · exact fun w hw => hbd w (hB1 (hsub z hz (sphere_subset_closedBall hw))) y)
    (hbi.div_const ρ)
    (Eventually.of_forall fun y z hz =>
      ((hd y).differentiableAt (hU.mem_nhds (hU1 (hsub z hz (mem_closedBall_self hρ0.le))))).hasDerivAt)
  exact key.2.differentiableAt.differentiableWithinAt

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.HolomorphicLineIntegrals
