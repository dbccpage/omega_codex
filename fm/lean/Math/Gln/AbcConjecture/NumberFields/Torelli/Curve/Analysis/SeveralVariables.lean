import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Topology Real

namespace SeveralVariableHolomorphy

private theorem continuousAt_deriv_fst {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ × E → F} {U : Set (ℂ × E)} (hU : IsOpen U) (hc : ContinuousOn f U)
    (h1 : ∀ x ∈ U, DifferentiableAt ℂ (fun t => f (t, x.2)) x.1) {p₀ : ℂ × E} (hp₀ : p₀ ∈ U) :
    ContinuousAt (fun p : ℂ × E => deriv (fun t => f (t, p.2)) p.1) p₀ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
  set ρ := ε / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hK : closedBall p₀ (ε / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall p₀ (ε / 2)).exists_bound_of_continuousOn (hc.mono hK)
  have hmem : ∀ p ∈ ball p₀ ρ, ∀ z ∈ closedBall p.1 ρ, (z, p.2) ∈ closedBall p₀ (ε / 2) := by
    intro p hp z hz
    rw [mem_ball, Prod.dist_eq] at hp
    rw [mem_closedBall] at hz
    rw [mem_closedBall, Prod.dist_eq]
    have h3 := dist_triangle z p.1 p₀.1
    have h4 := le_max_left (dist p.1 p₀.1) (dist p.2 p₀.2)
    have h5 := le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)
    exact max_le (by simp only; linarith) (by simp only; linarith)
  have hcirc : ∀ (p : ℂ × E) (θ : ℝ), p.1 + circleMap 0 ρ θ ∈ closedBall p.1 ρ := by
    intro p θ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hρ0]
  have hne : ∀ θ : ℝ, circleMap 0 ρ θ ≠ 0 := fun θ => circleMap_ne_center hρ0.ne'
  let G : ℂ × E → ℝ → F := fun p θ =>
    (circleMap 0 ρ θ * I) • (1 / circleMap 0 ρ θ ^ 2) • f (p.1 + circleMap 0 ρ θ, p.2)
  have heq : ∀ p ∈ ball p₀ ρ,
      deriv (fun t => f (t, p.2)) p.1 = (2 * π * I)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, G p θ := by
    intro p hp
    have hd : DifferentiableOn ℂ (fun t => f (t, p.2)) (closedBall p.1 ρ) := fun z hz =>
      (h1 (z, p.2) (hK (hmem p hp z hz))).differentiableWithinAt
    have key := hd.deriv_eq_smul_circleIntegral hρ0
    have hG : (∮ z in C(p.1, ρ), (1 / (z - p.1) ^ 2) • f (z, p.2)) =
        ∫ θ in (0 : ℝ)..2 * π, G p θ := by
      have hcm : ∀ θ : ℝ, circleMap p.1 ρ θ = p.1 + circleMap 0 ρ θ := fun θ => by
        simp [circleMap]
      simp only [circleIntegral, deriv_circleMap, G, hcm, add_sub_cancel_left]
    rw [← hG, key, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
  have hGc : ∀ p ∈ ball p₀ ρ, Continuous (G p) := by
    intro p hp
    have hf : Continuous fun θ : ℝ => f (p.1 + circleMap 0 ρ θ, p.2) :=
      hc.comp_continuous (by fun_prop) fun θ => hK (hmem p hp _ (hcirc p θ))
    have hinv : Continuous fun θ : ℝ => 1 / circleMap 0 ρ θ ^ 2 :=
      continuous_const.div (by fun_prop) fun θ => pow_ne_zero _ (hne θ)
    exact ((continuous_circleMap 0 ρ).mul continuous_const).smul (hinv.smul hf)
  have hint : ContinuousAt (fun p => ∫ θ in (0 : ℝ)..2 * π, G p θ) p₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => ρ * (1 / ρ ^ 2 * M)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [ball_mem_nhds p₀ hρ0] with p hp
      exact (hGc p hp).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds p₀ hρ0] with p hp
      refine Eventually.of_forall fun θ _ => ?_
      have hfM := hM _ (hmem p hp _ (hcirc p θ))
      simp only [G, norm_smul, norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hρ0,
        norm_div, norm_one, norm_pow]
      gcongr
    · refine Eventually.of_forall fun θ _ => ?_
      have hpt : (p₀.1 + circleMap 0 ρ θ, p₀.2) ∈ U :=
        hK (hmem p₀ (mem_ball_self hρ0) _ (hcirc p₀ θ))
      have hfc : ContinuousAt f (p₀.1 + circleMap 0 ρ θ, p₀.2) :=
        hc.continuousAt (hU.mem_nhds hpt)
      exact ((hfc.comp (f := fun p : ℂ × E => (p.1 + circleMap 0 ρ θ, p.2))
        (by fun_prop)).const_smul _).const_smul _
  refine (hint.const_smul ((2 * π * I)⁻¹)).congr ?_
  filter_upwards [ball_mem_nhds p₀ hρ0] with p hp
  exact (heq p hp).symm


private theorem countable_setOf_eq_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : g 0 ≠ 0) :
    {t | g t = 0}.Countable := by
  have ha : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact absurd (h (mem_univ 0)) h0
  · have hd : IsDiscrete ({t | g t = 0} ∩ univ) := isDiscrete_of_codiscreteWithin h
    have hcl : IsClosed {t | g t = 0} := isClosed_eq hg.continuous continuous_const
    exact hcl.isLindelof.countable_of_isDiscrete (by simpa using hd)

private theorem isPreconnected_setOf_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} (h : Differentiable ℂ f) : IsPreconnected {z | f z ≠ 0} := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  set L : ℂ → E := fun t => a + t • (b - a)
  have hL : Differentiable ℂ L := by fun_prop
  have h0 : f (L 0) ≠ 0 := by simpa [L] using ha
  have hp : IsPathConnected {t : ℂ | f (L t) = 0}ᶜ :=
    (countable_setOf_eq_zero (h.comp hL) h0).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  refine ⟨L '' {t : ℂ | f (L t) = 0}ᶜ, ?_, ⟨0, h0, by simp [L]⟩, ⟨1, ?_, by simp [L]⟩,
    (hp.image hL.continuous).isConnected.isPreconnected⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ht
  · simpa [L] using hb

variable [UptoOsgood]

private theorem analyticOnNhd_of_separately {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ × E → F} {U : Set (ℂ × E)} (hU : IsOpen U) (hc : ContinuousOn f U)
    (h1 : ∀ x ∈ U, DifferentiableAt ℂ (fun t => f (t, x.2)) x.1)
    (h2 : ∀ x ∈ U, DifferentiableAt ℂ (fun y => f (x.1, y)) x.2) :
    AnalyticOnNhd ℂ f U := by
  refine osgood hU fun p₀ hp₀ => DifferentiableAt.differentiableWithinAt ?_
  set A : ℂ × E → F := fun p => deriv (fun t => f (t, p.2)) p.1 with hA
  have hAc : ContinuousAt A p₀ := continuousAt_deriv_fst hU hc h1 hp₀
  set D := fderiv ℂ (fun y => f (p₀.1, y)) p₀.2
  have hD : HasFDerivAt (fun y => f (p₀.1, y)) D p₀.2 := (h2 p₀ hp₀).hasFDerivAt
  set φ : ℂ →L[ℂ] F := (ContinuousLinearMap.id ℂ ℂ).smulRight (A p₀)
  have hfirst : (fun χ : ℂ × E => f (χ.1, χ.2) - f (p₀.1, χ.2) - φ (χ.1 - p₀.1)) =o[𝓝 p₀]
      (fun χ : ℂ × E => χ.1 - p₀.1) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc0
    obtain ⟨δ₁, hδ₁, hA₁⟩ := Metric.continuousAt_iff.1 hAc c hc0
    obtain ⟨δ₂, hδ₂, hU₂⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
    filter_upwards [ball_mem_nhds p₀ (lt_min hδ₁ hδ₂)] with χ hχ
    have hin : ∀ t ∈ ball p₀.1 (min δ₁ δ₂), (t, χ.2) ∈ ball p₀ (min δ₁ δ₂) := by
      intro t ht
      simp only [mem_ball, Prod.dist_eq] at hχ ht ⊢
      exact max_lt ht (lt_of_le_of_lt (le_max_right _ _) hχ)
    have hχ1 : χ.1 ∈ ball p₀.1 (min δ₁ δ₂) := by
      simp only [mem_ball, Prod.dist_eq] at hχ ⊢
      exact lt_of_le_of_lt (le_max_left _ _) hχ
    have key := (convex_ball p₀.1 (min δ₁ δ₂)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => f (t, χ.2) - t • A p₀) (f' := fun t => A (t, χ.2) - (1 : ℂ) • A p₀)
      (C := c) (fun t ht => ((h1 (t, χ.2) (hU₂ (ball_subset_ball (min_le_right _ _)
        (hin t ht)))).hasDerivAt.sub ((hasDerivAt_id t).smul_const (A p₀))).hasDerivWithinAt)
      (fun t ht => by
        rw [one_smul, ← dist_eq_norm]
        exact (hA₁ (ball_subset_ball (min_le_left _ _) (hin t ht))).le)
      (mem_ball_self (lt_min hδ₁ hδ₂)) hχ1
    have he : f (χ.1, χ.2) - f (p₀.1, χ.2) - φ (χ.1 - p₀.1) =
        (f (χ.1, χ.2) - χ.1 • A p₀) - (f (p₀.1, χ.2) - p₀.1 • A p₀) := by
      simp only [φ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, sub_smul]
      abel
    rw [he]
    exact key
  have hsecond : (fun χ : ℂ × E => f (p₀.1, χ.2) - f (p₀.1, p₀.2) - D (χ.2 - p₀.2)) =o[𝓝 p₀]
      (fun χ : ℂ × E => χ.2 - p₀.2) :=
    hD.isLittleO.comp_tendsto (continuous_snd.tendsto p₀)
  have hO1 : (fun χ : ℂ × E => χ.1 - p₀.1) =O[𝓝 p₀] (fun χ => χ - p₀) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun χ => by
      rw [one_mul]; exact norm_fst_le (χ - p₀))
  have hO2 : (fun χ : ℂ × E => χ.2 - p₀.2) =O[𝓝 p₀] (fun χ => χ - p₀) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun χ => by
      rw [one_mul]; exact norm_snd_le (χ - p₀))
  refine ⟨φ.coprod D, ?_⟩
  rw [hasFDerivAt_iff_isLittleO]
  refine ((hfirst.trans_isBigO hO1).add (hsecond.trans_isBigO hO2)).congr_left fun χ => ?_
  simp only [ContinuousLinearMap.coprod_apply, Prod.fst_sub, Prod.snd_sub]
  abel

private theorem circleIntegral_param {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ × E → F} {c : ℂ} {r : ℝ} {e : E} (hr : 0 ≤ r)
    (h : ∀ z ∈ sphere c r, AnalyticAt ℂ f (z, e)) :
    AnalyticAt ℂ (fun y => ∮ z in C(c, r), f (z, y)) e ∧
      ∀ v, fderiv ℂ (fun y => ∮ z in C(c, r), f (z, y)) e v =
        ∮ z in C(c, r), fderiv ℂ f (z, e) (0, v) := by
  set V : Set (ℂ × E) := {p | AnalyticAt ℂ f p}
  have hVo : IsOpen V := isOpen_analyticAt ℂ f
  have hK : IsCompact (sphere c r ×ˢ ({e} : Set E)) := (isCompact_sphere c r).prod isCompact_singleton
  have hKV : sphere c r ×ˢ ({e} : Set E) ⊆ V := by
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    simp only [mem_singleton_iff] at hy
    subst hy
    exact h z hz
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hVo hKV
  have hsub : sphere c r ×ˢ closedBall e δ ⊆ V := by
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    apply hδV
    refine mem_cthickening_of_dist_le _ (z, e) δ _ ⟨hz, rfl⟩ ?_
    simpa [Prod.dist_eq, dist_comm] using hy
  have hcont : ContinuousOn f V := fun p hp => (hp : AnalyticAt ℂ f p).continuousAt.continuousWithinAt
  have hcontd : ContinuousOn (fderiv ℂ f) V :=
    fun p hp => (hp : AnalyticAt ℂ f p).fderiv.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_sphere c r).prod (isCompact_closedBall e δ)).exists_bound_of_continuousOn
    (hcontd.mono hsub)
  have hmem : ∀ θ : ℝ, ∀ y ∈ closedBall e δ, (circleMap c r θ, y) ∈ V := fun θ y hy =>
    hsub ⟨circleMap_mem_sphere c hr θ, hy⟩
  set Φ : E → ℝ → F := fun y θ => deriv (circleMap c r) θ • f (circleMap c r θ, y)
  set Φ' : E → ℝ → E →L[ℂ] F := fun y θ =>
    deriv (circleMap c r) θ • (fderiv ℂ f (circleMap c r θ, y)).comp (ContinuousLinearMap.inr ℂ ℂ E)
    with hF'
  have hD : Continuous fun θ : ℝ => deriv (circleMap c r) θ := by
    simp only [deriv_circleMap]; fun_prop
  have hFc : ∀ y ∈ closedBall e δ, Continuous (Φ y) := fun y hy =>
    hD.smul (hcont.comp_continuous ((continuous_circleMap c r).prodMk continuous_const)
      fun θ => hmem θ y hy)
  have hF'c : ∀ y ∈ closedBall e δ, Continuous (Φ' y) := fun y hy =>
    hD.smul ((hcontd.comp_continuous ((continuous_circleMap c r).prodMk continuous_const)
      fun θ => hmem θ y hy).clm_comp continuous_const)
  have hderiv : ∀ y₀ ∈ ball e (δ / 2), HasFDerivAt (fun y => ∫ θ in (0 : ℝ)..2 * π, Φ y θ)
      (∫ θ in (0 : ℝ)..2 * π, Φ' y₀ θ) y₀ := by
    intro y₀ hy₀
    have hball : ball y₀ (δ / 2) ⊆ closedBall e δ := by
      intro y hy
      rw [mem_ball] at hy hy₀
      rw [mem_closedBall]
      linarith [dist_triangle y y₀ e]
    have hy₀' : y₀ ∈ closedBall e δ := hball (mem_ball_self (by linarith))
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => |r| * C) (ball_mem_nhds y₀ (half_pos hδ)) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [ball_mem_nhds y₀ (half_pos hδ)] with y hy
      exact (hFc y (hball hy)).aestronglyMeasurable
    · exact (hFc y₀ hy₀').intervalIntegrable _ _
    · exact (hF'c y₀ hy₀').aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ y hy => ?_
      have h1 := hC (circleMap c r θ, y) ⟨circleMap_mem_sphere c hr θ, hball hy⟩
      simp only [hF', norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one]
      gcongr
      calc ‖(fderiv ℂ f (circleMap c r θ, y)).comp (ContinuousLinearMap.inr ℂ ℂ E)‖
          ≤ ‖fderiv ℂ f (circleMap c r θ, y)‖ * ‖ContinuousLinearMap.inr ℂ ℂ E‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C * 1 := by
            gcongr
            · exact (norm_nonneg _).trans h1
            · exact ContinuousLinearMap.norm_inr_le_one ℂ ℂ E
        _ = C := mul_one C
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ y hy => ?_
      have ha : AnalyticAt ℂ f (circleMap c r θ, y) := hmem θ y (hball hy)
      exact (ha.differentiableAt.hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right (circleMap c r θ) y)).const_smul _
  have hG : (fun y => ∮ z in C(c, r), f (z, y)) = fun y => ∫ θ in (0 : ℝ)..2 * π, Φ y θ := rfl
  have he : e ∈ ball e (δ / 2) := mem_ball_self (half_pos hδ)
  refine ⟨?_, fun v => ?_⟩
  · have hdiff : DifferentiableOn ℂ (fun y => ∮ z in C(c, r), f (z, y)) (ball e (δ / 2)) :=
      fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt
    exact osgood isOpen_ball hdiff e he
  · rw [hG, (hderiv e he).fderiv, ContinuousLinearMap.intervalIntegral_apply
      ((hF'c e (mem_closedBall_self hδ.le)).intervalIntegrable _ _)]
    rfl


end SeveralVariableHolomorphy

theorem parameterLemmas_holds : ParameterLemmasOf := by
  intro _
  exact ⟨fun hU hc h1 h2 => SeveralVariableHolomorphy.analyticOnNhd_of_separately hU hc h1 h2,
    fun hr h => SeveralVariableHolomorphy.circleIntegral_param hr h,
    fun h => SeveralVariableHolomorphy.isPreconnected_setOf_ne_zero h⟩

end AbcNumberFields.Torelli
