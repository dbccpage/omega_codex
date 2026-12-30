import Mathlib
open MeasureTheory Filter Topology Set
noncomputable section
namespace ArchimedeanWhittakerTheory
namespace HolomorphicParameterIntegrals
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace X] {ν : Measure X}

theorem aestronglyMeasurable_fderiv_param_apply {U : Set E} (hU : IsOpen U) {F : E → X → ℂ}
    (hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun μ => F μ x) U) (hm : ∀ μ ∈ U, AEStronglyMeasurable (F μ) ν)
    {μ₀ : E} (h0 : μ₀ ∈ U) (v : E) : AEStronglyMeasurable (fun x => fderiv ℂ (fun μ => F μ x) μ₀ v) ν := by
  have hc : Continuous fun t : ℂ => μ₀ + t • v := by fun_prop
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 (hU.preimage hc) 0 (by simpa using h0)
  let t : ℕ → ℂ := fun k => ((δ / 2 / (k + 1) : ℝ) : ℂ)
  have t0 : ∀ k, t k ≠ 0 := fun k => by
    simp only [t]; exact_mod_cast (by positivity : δ / 2 / ((k : ℝ) + 1) ≠ 0)
  have tm : ∀ k, μ₀ + t k • v ∈ U := fun k => by
    refine hδ (?_ : t k ∈ _)
    have e : (k : ℝ) + 1 ≥ 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have : δ / 2 / ((k : ℝ) + 1) ≤ δ / 2 := div_le_self (by positivity) e
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have tl : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall t0⟩
    have : Tendsto (fun k : ℕ => δ / 2 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto t atTop (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp this
    simpa using h2
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k x => (t k)⁻¹ • (F (μ₀ + t k • v) x - F μ₀ x)) (fun k => by
      have := ((hm _ (tm k)).sub (hm _ h0)).const_smul (t k)⁻¹
      exact this) ?_
  filter_upwards [hd] with x hx
  have hF : HasFDerivAt (fun μ => F μ x) (fderiv ℂ (fun μ => F μ x) μ₀) μ₀ :=
    ((hx μ₀ h0).differentiableAt (hU.mem_nhds h0)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => μ₀ + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add μ₀
  have hg : HasDerivAt (fun s : ℂ => F (μ₀ + s • v) x) (fderiv ℂ (fun μ => F μ x) μ₀ v) 0 := by
    have hF' : HasFDerivAt (fun μ => F μ x) (fderiv ℂ (fun μ => F μ x) μ₀) (μ₀ + (0 : ℂ) • v) := by simpa using hF
    exact hF'.comp_hasDerivAt (0 : ℂ) hl
  have := (hasDerivAt_iff_tendsto_slope_zero.1 hg).comp tl
  refine this.congr fun k => ?_
  simp

theorem aestronglyMeasurable_fderiv_param [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {F : E → X → ℂ}
    (hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun μ => F μ x) U) (hm : ∀ μ ∈ U, AEStronglyMeasurable (F μ) ν)
    {μ₀ : E} (h0 : μ₀ ∈ U) : AEStronglyMeasurable (fun x => fderiv ℂ (fun μ => F μ x) μ₀) ν := by
  let b := Module.finBasis ℂ E
  let c : Fin (Module.finrank ℂ E) → (E →L[ℂ] ℂ) := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have e : (fun x => fderiv ℂ (fun μ => F μ x) μ₀) =
      fun x => ∑ i, fderiv ℂ (fun μ => F μ x) μ₀ (b i) • c i := by
    funext x
    ext v
    have : fderiv ℂ (fun μ => F μ x) μ₀ v = fderiv ℂ (fun μ => F μ x) μ₀ (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
    rw [this, map_sum]
    simp [c, mul_comm]
  rw [e]
  have : ∀ i, AEStronglyMeasurable (fun x => fderiv ℂ (fun μ => F μ x) μ₀ (b i) • c i) ν :=
    fun i => (aestronglyMeasurable_fderiv_param_apply hU hd hm h0 (b i)).smul_const _
  simpa [Finset.sum_fn] using Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => this i

theorem norm_fderiv_le {U : Set E} {f : E → ℂ} (hf : DifferentiableOn ℂ f U) {μ : E} {ε C : ℝ} (ε0 : 0 < ε)
    (hs : Metric.closedBall μ ε ⊆ U) (hC : ∀ y ∈ Metric.closedBall μ ε, ‖f y‖ ≤ C) : ‖fderiv ℂ f μ‖ ≤ C / ε := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC μ (Metric.mem_closedBall_self ε0.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | v0
  · simp
  have vp : 0 < ‖v‖ := norm_pos_iff.2 v0
  set R := ε / ‖v‖ with hR
  have R0 : 0 < R := by positivity
  have hin : ∀ t ∈ Metric.closedBall (0 : ℂ) R, μ + t • v ∈ Metric.closedBall μ ε := fun t ht => by
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul]
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    calc ‖t‖ * ‖v‖ ≤ R * ‖v‖ := by gcongr
      _ = ε := by rw [hR]; field_simp
  have hg : DifferentiableOn ℂ (fun t : ℂ => f (μ + t • v)) (Metric.closedBall 0 R) :=
    hf.comp (by fun_prop) fun t ht => hs (hin t ht)
  have hF : HasFDerivAt f (fderiv ℂ f μ) (μ + (0 : ℂ) • v) := by
    have : DifferentiableAt ℂ f μ := by
      refine (hf μ (hs (Metric.mem_closedBall_self ε0.le))).differentiableAt (Filter.mem_of_superset ?_ hs)
      exact Metric.closedBall_mem_nhds _ ε0
    simpa using this.hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => μ + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add μ
  have hdv : deriv (fun t : ℂ => f (μ + t • v)) 0 = fderiv ℂ f μ v := (hF.comp_hasDerivAt (0 : ℂ) hl).deriv
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le R0
    (hg.diffContOnCl_ball (c := (0 : ℂ)) (R := R) subset_rfl)
    (C := C) fun z hz => hC _ (hin z (Metric.sphere_subset_closedBall hz))
  rw [hdv] at this
  refine this.trans (le_of_eq ?_)
  rw [hR]; field_simp
end HolomorphicParameterIntegrals

theorem holInt {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace X]
    {ν : Measure X} {U : Set E} (hU : IsOpen U) (F : E → X → ℂ)
    (hd : ∀ᵐ x ∂ν, DifferentiableOn ℂ (fun μ => F μ x) U) (hm : ∀ μ ∈ U, AEStronglyMeasurable (F μ) ν)
    (hb : ∀ μ₀ ∈ U, ∃ V ∈ 𝓝 μ₀, ∃ B : X → ℝ, Integrable B ν ∧ ∀ᵐ x ∂ν, ∀ μ ∈ V, ‖F μ x‖ ≤ B x) :
    DifferentiableOn ℂ (fun μ => ∫ x, F μ x ∂ν) U := by
  intro μ₀ h0
  obtain ⟨V, hV, B, Bi, hB⟩ := hb μ₀ h0
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (hU.mem_nhds h0))
  have hsub : ∀ μ ∈ Metric.ball μ₀ (ε / 2), Metric.closedBall μ (ε / 3) ⊆ V ∩ U := fun μ hμ y hy => by
    refine hε ?_
    rw [Metric.mem_ball] at hμ ⊢
    rw [Metric.mem_closedBall] at hy
    linarith [dist_triangle y μ μ₀]
  have hF : HasFDerivAt (fun μ => ∫ x, F μ x ∂ν) (∫ x, fderiv ℂ (fun μ => F μ x) μ₀ ∂ν) μ₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun μ x => fderiv ℂ (fun μ => F μ x) μ)
      (bound := fun x => B x / (ε / 3)) (s := Metric.ball μ₀ (ε / 2)) (Metric.ball_mem_nhds _ (by positivity))
      (by filter_upwards [hU.mem_nhds h0] with μ hμ using hm μ hμ) ?_ (HolomorphicParameterIntegrals.aestronglyMeasurable_fderiv_param hU hd hm h0) ?_ (Bi.div_const _) ?_
    · refine (Bi.mono' (hm _ h0) ?_)
      filter_upwards [hB] with x hx using hx μ₀ (mem_of_mem_nhds hV)
    · filter_upwards [hd, hB] with x hx hBx μ hμ
      exact HolomorphicParameterIntegrals.norm_fderiv_le hx (by positivity) (fun y hy => (hsub μ hμ hy).2) fun y hy => hBx y (hsub μ hμ hy).1
    · filter_upwards [hd] with x hx μ hμ
      have : μ ∈ U := (hsub μ hμ (Metric.mem_closedBall_self (by positivity))).2
      exact ((hx μ this).differentiableAt (hU.mem_nhds this)).hasFDerivAt
  exact hF.differentiableAt.differentiableWithinAt

theorem idThm {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {U V : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {F : E → Y} (hF : DifferentiableOn ℂ F U)
    (hV : IsOpen V) (hn : V.Nonempty) (hVU : V ⊆ U) (h0 : ∀ μ ∈ V, F μ = 0) : ∀ μ ∈ U, F μ = 0 := by
  obtain ⟨p, hp⟩ := hn
  intro q hq
  let φ : ℂ → E := fun t => p + t • (q - p)
  have φc : Continuous φ := by fun_prop
  have φ0 : φ 0 = p := by simp [φ]
  have φ1 : φ 1 = q := by simp [φ]
  let S : Set ℂ := φ ⁻¹' U
  have So : IsOpen S := hU.preimage φc
  have Sc : Convex ℝ S := by
    intro s hs t ht a b a0 b0 ab
    have : φ (a • s + b • t) = a • φ s + b • φ t := by
      have hb : b = 1 - a := by linarith
      subst hb
      simp only [φ, smul_add, Complex.real_smul, add_smul, mul_smul,
        sub_smul, one_smul, Complex.coe_smul]
      abel
    show φ _ ∈ U
    rw [this]
    exact hc hs ht a0 b0 ab
  have Gd : DifferentiableOn ℂ (F ∘ φ) S := hF.comp (by fun_prop) fun t ht => ht
  have Ga := Gd.analyticOnNhd So
  have hz : F ∘ φ =ᶠ[𝓝 0] 0 := by
    have : φ ⁻¹' V ∈ 𝓝 (0 : ℂ) := (hV.preimage φc).mem_nhds (by simpa [φ0] using hp)
    filter_upwards [this] with t ht using h0 _ ht
  have := Ga.eqOn_zero_of_preconnected_of_eventuallyEq_zero Sc.isPreconnected (show (0 : ℂ) ∈ S by
    show φ 0 ∈ U
    rw [φ0]; exact hVU hp) hz (show (1 : ℂ) ∈ S by show φ 1 ∈ U; rw [φ1]; exact hq)
  simpa [φ1] using this
end ArchimedeanWhittakerTheory
