import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Domain

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric MeasureTheory
open scoped ENNReal Real

variable {d : ℕ}

theorem measurable_indicator_of_continuousOn {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {G : X → ℝ≥0∞} {U : Set X} (hU : IsOpen U) (h : ContinuousOn G U) :
    Measurable (U.indicator G) := by
  classical
  simpa using h.measurable_piecewise (g := 0) continuousOn_const hU.measurableSet

theorem enorm_mul_volume_le_lintegral_disc {g : ℂ → ℂ} {z : ℂ} {r : ℝ} (hg : DifferentiableOn ℂ g (ball z r)) :
    ‖g z‖ₑ * volume (ball z r) ≤ ∫⁻ w in ball z r, ‖g w‖ₑ := by
  let G := (ball z r).indicator fun w => ‖g w‖ₑ
  have hG : Measurable G := measurable_indicator_of_continuousOn isOpen_ball hg.continuousOn.enorm
  have key (w : ℂ) (hw : w ∈ ball 0 r) :
      ‖g z‖ₑ * volume (Ioc 0 (2 * π)) ≤ ∫⁻ θ in Ioc 0 (2 * π), G (z + circleMap 0 1 θ * w) := by
    have hm : MapsTo (z + · * w) (closedBall 0 |1|) (ball z r) := fun ζ hζ => by
      simp only [mem_ball_iff_norm, mem_closedBall_iff_norm, sub_zero, add_sub_cancel_left, norm_mul, abs_one] at *
      nlinarith [norm_nonneg w]
    have := ((hg.comp (by fun_prop) hm).diffContOnCl_ball le_rfl).circleAverage
    rw [Real.circleAverage, inv_smul_eq_iff₀ Real.two_pi_pos.ne',
      intervalIntegral.integral_of_le Real.two_pi_pos.le] at this
    simp only [Function.comp, zero_mul, add_zero] at this
    simp only [G, indicator_of_mem (hm (sphere_subset_closedBall (circleMap_mem_sphere' _ _ _)))]
    refine le_trans ?_ (enorm_integral_le_lintegral_enorm _)
    rw [this, enorm_smul, Real.volume_Ioc, sub_zero, Real.enorm_of_nonneg Real.two_pi_pos.le, mul_comm]
  have rot (θ : ℝ) : ∫⁻ w, G (z + circleMap 0 1 θ * w) = ∫⁻ w in ball z r, ‖g w‖ₑ := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self G z,
      ← (rotation (Circle.exp θ)).measurePreserving.lintegral_comp (f := fun w => G (z + w)) (by fun_prop)]
    simp [circleMap]
  have := (setLIntegral_mono' measurableSet_ball key).trans (setLIntegral_le_lintegral (μ := volume) _ _)
  rw [lintegral_lintegral_swap (f := fun w θ => G (z + circleMap 0 1 θ * w)) (Measurable.aemeasurable (by fun_prop))] at this
  simp only [rot, setLIntegral_const] at this
  rwa [mul_right_comm, ENNReal.mul_le_mul_iff_left (by simp [Real.pi_pos]) measure_Ioc_lt_top.ne,
    ← Measure.addHaar_ball_center volume z] at this

theorem sq_mul_volume_le_lintegral_disc {g : ℂ → ℂ} {z : ℂ} {r : ℝ} (hg : DifferentiableOn ℂ g (ball z r)) :
    ‖g z‖ₑ ^ 2 * volume (ball z r) ≤ ∫⁻ w in ball z r, ‖g w‖ₑ ^ 2 := by
  simpa only [enorm_pow] using enorm_mul_volume_le_lintegral_disc (hg.fun_pow 2)

theorem differentiableAt_limUnder {g : ℂ → ℂ} {z : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 z)
    (hg : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ g w) (hi : ∫⁻ w in U, ‖g w‖ₑ ^ 2 ≠ ∞) :
    DifferentiableAt ℂ (fun w => limUnder (𝓝[≠] w) g) z := by
  obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.1 ((eventually_nhdsWithin_iff.1 hg).and hU)
  have h0 : Tendsto (fun w => w - z) (𝓝 z) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
  have hv : Tendsto (fun w => volume (ball w ‖w - z‖)) (𝓝 z) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (b := NNReal.pi) (ENNReal.Tendsto.pow (n := 2) h0.enorm) (by simp)
  have hl := tendsto_setLIntegral_zero hi (s := fun w => ball w ‖w - z‖)
    (tendsto_nhds_bot_mono' hv fun _ => Measure.restrict_apply_le _ _)
  have h1 : Tendsto (fun w => ‖g w * (w - z)‖ₑ ^ 2) (𝓝 z) (𝓝 0) := by
    refine tendsto_nhds_bot_mono hl ?_
    filter_upwards [ball_mem_nhds z (half_pos hr)] with w hw
    have hs : ball w ‖w - z‖ ⊆ ball z r := ball_subset_ball' (by rw [← dist_eq_norm]; linarith [mem_ball.1 hw])
    rw [Measure.restrict_restrict_of_subset fun y hy => (h y (hs hy)).2]
    refine le_trans ?_ (sq_mul_volume_le_lintegral_disc fun y hy => ((h y (hs hy)).1 ?_).differentiableWithinAt)
    · rw [Complex.volume_ball, ofReal_norm, enorm_mul, mul_pow, ← mul_assoc]
      exact le_mul_of_one_le_right' (ENNReal.one_le_coe_iff.2 (one_le_two.trans Real.two_le_pi))
    · rintro rfl
      simp [dist_eq_norm'] at hy
  have h2 : Tendsto (fun w => g w * (w - z)) (𝓝 z) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [-norm_mul, -enorm_mul, -Complex.norm_mul] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).sqrt
  refine ((Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds z hr)
    (fun w hw => ((h w hw.1).1 hw.2).differentiableWithinAt) ?_).differentiableAt
      (ball_mem_nhds z hr)).congr_of_eventuallyEq ?_
  · refine Asymptotics.isLittleO_of_tendsto (by simp +contextual [sub_eq_zero]) ?_
    simpa [sub_mul] using (h2.sub (h0.const_mul (g z))).mono_left nhdsWithin_le_nhds
  · filter_upwards [ball_mem_nhds z hr] with w hw
    by_cases he : w = z
    · simp [he]
    · rw [Function.update_of_ne he]
      exact (((h w hw).1 he).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem sq_mul_volume_le_lintegral_off_zeros {g b : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : DifferentiableOn ℂ b (ball z r)) (hg : ∀ y ∈ ball z r, b y ≠ 0 → DifferentiableAt ℂ g y) (hz : b z ≠ 0)
    {G : ℂ → ℝ≥0∞} (hG : ∀ y ∈ ball z r, b y ≠ 0 → G y = ‖g y‖ₑ ^ 2) : G z * volume (ball z r) ≤ ∫⁻ y, G y := by
  have hm := mem_ball_self (x := z) hr
  have hc := (hb.analyticOnNhd isOpen_ball).preimage_zero_mem_codiscreteWithin hz hm (isConnected_ball hr)
  have hae : ∀ᵐ y ∂volume.restrict (ball z r), y ∈ ball z r ∧ b y ≠ 0 :=
    (ae_restrict_mem measurableSet_ball).and (ae_restrict_le_codiscreteWithin measurableSet_ball hc)
  refine le_trans ?_ (setLIntegral_le_lintegral (ball z r) _)
  rw [hG z hm hz, lintegral_congr_ae (hae.mono fun y hy => hG y hy.1 hy.2)]
  by_cases hi : ∫⁻ w in ball z r, ‖g w‖ₑ ^ 2 = ∞
  · simp [hi]
  have he y hy h0 : limUnder (𝓝[≠] y) g = g y :=
    ((hg y hy h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  rw [← he z hm hz]
  refine (sq_mul_volume_le_lintegral_disc fun w hw =>
    (differentiableAt_limUnder (isOpen_ball.mem_nhds hw) ?_ hi).differentiableWithinAt).trans_eq
      (lintegral_congr_ae (hae.mono fun y hy => by simp only [he y hy.1 hy.2]))
  filter_upwards [disjoint_principal_right.1 (mem_codiscreteWithin.1 hc w hw),
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)] with y h1 h2
  exact hg y h2 fun h => h1 ⟨h2, fun h' => h' h⟩

theorem sq_mul_volume_le_lintegral {g b : (Fin d → ℂ) → ℂ} {x : Fin d → ℂ} {r : ℝ}
    (hb : DifferentiableOn ℂ b (ball x r)) (hg : ∀ y ∈ ball x r, b y ≠ 0 → DifferentiableAt ℂ g y) (hx : b x ≠ 0) :
    ‖g x‖ₑ ^ 2 * volume (ball x r) ≤ ∫⁻ y in ball x r ∩ {y | b y ≠ 0}, ‖g y‖ₑ ^ 2 := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  set U := ball x r ∩ {y | b y ≠ 0}
  have hU : IsOpen U := hb.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
  let G := U.indicator fun y => ‖g y‖ₑ ^ 2
  have hG : Measurable G := measurable_indicator_of_continuousOn hU fun y hy =>
    ENNReal.Tendsto.pow (hg y hy.1 hy.2).continuousAt.enorm.continuousWithinAt
  have line y i (hi : y i = x i) : G y * volume (ball (x i) r) ≤ ∫⁻ z, G (Function.update y i z) := by
    by_cases hy : y ∈ U
    swap
    · simp [G, hy]
    have hd : Differentiable ℂ (Function.update y i) := fun z => (hasDerivAt_update y i z).differentiableAt
    have hm : MapsTo (Function.update y i) (ball (x i) r) (ball x r) := fun z hz =>
      (dist_pi_lt_iff hr).2 ((Function.forall_update_iff y fun j w => dist w (x j) < r).2
        ⟨hz, fun j _ => (dist_pi_lt_iff hr).1 hy.1 j⟩)
    have he : Function.update y i (x i) = y := by simp [hi]
    simpa only [he] using sq_mul_volume_le_lintegral_off_zeros (G := fun z => G (Function.update y i z)) hr
      (hb.comp hd.differentiableOn hm) (fun z hz h0 => (hg _ (hm hz) h0).comp z (hd z))
      (by simpa [he] using hy.2) fun z hz h0 => indicator_of_mem (s := U) ⟨hm hz, h0⟩ _
  have key (S : Finset (Fin d)) : ∀ y : Fin d → ℂ, (∀ i ∈ S, y i = x i) →
      G y * ∏ i ∈ S, volume (ball (x i) r) ≤ lmarginal (fun _ => volume) S G y := by
    induction S using Finset.induction with
    | empty => simp
    | insert i S hi ih =>
      intro y hy
      rw [lmarginal_insert _ hG hi, Finset.prod_insert hi, ← mul_assoc]
      grw [line y i (hy i (by simp)), lintegral_mul_const_le]
      exact lintegral_mono fun z => ih _ (by grind)
  have := key .univ x (by simp)
  rw [lmarginal_univ, ← volume_pi_ball _ hr] at this
  rw [← lintegral_indicator hU.measurableSet, ← indicator_of_mem (s := U) ⟨mem_ball_self hr, hx⟩ (‖g ·‖ₑ ^ 2)]
  exact this

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
