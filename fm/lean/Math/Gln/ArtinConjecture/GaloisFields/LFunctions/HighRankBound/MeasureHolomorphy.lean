import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.CompactBox
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {σ Kν : ℝ}

lemma cut_zero {cf : List (Ptc B)} (h : ¬ rkL cf ≤ c.R) (Ψ : List (Ptc B) → ℂ) : rankCutClamp W c i σ Ψ cf = 0 := by
  simp [rankCutClamp, h]

lemma rankCutClamp_lineConfiguration {k : ℕ} {π : Fin k → B.Form} (hr : ∑ a, B.rank (π a) ≤ c.R) {t : Fin k → ℝ}
    (ht : t ∈ box W c i k) (Ψ : List (Ptc B) → ℂ) : rankCutClamp W c i σ Ψ (lineConfiguration σ π t) = Ψ (lineConfiguration σ π t) := by
  simp only [rankCutClamp, rank_lineConfiguration, hr, if_true, clamp_lineConfiguration, clampHeight_eq_of_mem_box ht]

lemma cut_pos (X : MeasureLineHypotheses W c i σ Kν) {cf : List (Ptc B)} (h : rkL cf ≤ c.R) (hcf : ∀ ξ ∈ cf, W.Pool c i ξ.1) :
    ∃ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) ∧ k ≤ c.R ∧
      ∃ t ∈ box W c i k, ∀ Ψ' : List (Ptc B) → ℂ, rankCutClamp W c i σ Ψ' cf = Ψ' (lineConfiguration σ π t) := by
  refine ⟨cf.length, fun a => (cf.get a).1, fun a => hcf _ (List.get_mem _ _), ?_,
      fun a => clampHeight (W.H c i) (cf.get a).2.im, clampHeight_mem_box X.hH _, ?_⟩
  · exact (length_le_listRank fun ξ _ => X.rk1 ξ.1).trans h
  · intro Ψ'; simp only [rankCutClamp, h, if_true, cl_any]

theorem nu_cont (X : MeasureLineHypotheses W c i σ Kν) {Z : Type*} [TopologicalSpace Z] (S : Set Z)
    (Ψ : Z → List (Ptc B) → ℂ)
    (hc : ∀ k (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → k ≤ c.R →
      ContinuousOn (fun q : Z × (Fin k → ℝ) => Ψ q.1 (lineConfiguration σ π q.2)) (S ×ˢ box W c i k)) :
    ContinuousOn (fun z => W.nu c i σ (Ψ z)) S := by
  intro z₀ hz₀
  let PS := {π : B.Form // W.Pool c i π}
  haveI : Finite PS := X.poolFin.to_subtype
  let Sh := Σ k : Fin (c.R + 1), (Fin k.1 → PS)
  have hunif : ∀ δ > 0, ∀ s : Sh, ∀ᶠ z in 𝓝[S] z₀, ∀ t ∈ box W c i s.1.1,
      dist (Ψ z (lineConfiguration σ (fun a => (s.2 a).1) t)) (Ψ z₀ (lineConfiguration σ (fun a => (s.2 a).1) t)) < δ := by
    intro δ hδ s
    obtain ⟨v, hv, hvv⟩ := IsCompact.mem_uniformity_of_prod
      (f := fun z t => Ψ z (lineConfiguration σ (fun a => (s.2 a).1) t))
      (isCompact_box s.1.1) (hc s.1.1 _ (fun a => (s.2 a).2) (Nat.lt_succ_iff.mp s.1.2)) hz₀
      (Metric.dist_mem_uniformity hδ)
    exact Filter.mem_of_superset hv fun z hz t ht => hvv z hz t ht
  have hLC : ∀ z ∈ S, MeanValueSeriesProperties.ContinuousOnLine W c i σ (rankCutClamp W c i σ (Ψ z)) := fun z hz =>
    continuousOnLine_cut X _ fun k π hπ hk =>
      (hc k π hπ hk).comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hz, ht⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hK := X.Kn
  have hδ : 0 < ε / (2 * (Kν + 1)) := by positivity
  filter_upwards [Filter.eventually_all.2 (hunif _ hδ), self_mem_nhdsWithin] with z hz hzS
  rw [dist_eq_norm, nu_cut X.hH σ (Ψ z), nu_cut X.hH σ (Ψ z₀), ← nu_sub X _ _ (hLC z hzS) (hLC z₀ hz₀)]
  refine lt_of_le_of_lt (X.mass _ (ε / (2 * (Kν + 1))) ?_) ?_
  · intro cf hcf
    by_cases h : rkL cf ≤ c.R
    · obtain ⟨k, π, hπ, hk, t, ht, he⟩ := cut_pos X h fun ξ h => (hcf ξ h).1
      have := hz ⟨⟨k, Nat.lt_succ_of_le hk⟩, fun a => ⟨π a, hπ a⟩⟩ t ht
      rw [he, he, ← dist_eq_norm]
      exact this.le
    · rw [cut_zero h, cut_zero h, sub_zero, norm_zero]; positivity
  · have : Kν * (ε / (2 * (Kν + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith

theorem nu_diff (X : MeasureLineHypotheses W c i σ Kν) (U : Set ℂ) (hU : IsOpen U) (Ψ : ℂ → List (Ptc B) → ℂ)
    (hc : ∀ k (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → k ≤ c.R →
      ContinuousOn (fun q : ℂ × (Fin k → ℝ) => Ψ q.1 (lineConfiguration σ π q.2)) (U ×ˢ box W c i k))
    (hd : ∀ k (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → k ≤ c.R → ∀ t ∈ box W c i k,
      DifferentiableOn ℂ (fun w => Ψ w (lineConfiguration σ π t)) U)
    (hB : ∃ Bd, ∀ w ∈ U, ∀ k (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → k ≤ c.R →
      ∀ t ∈ box W c i k, ‖Ψ w (lineConfiguration σ π t)‖ ≤ Bd) :
    DifferentiableOn ℂ (fun w => W.nu c i σ (Ψ w)) U := by
  intro w₀ hw₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU w₀ hw₀
  set R₀ := ε / 2 with hR₀def
  have hR₀ : 0 < R₀ := by positivity
  have hsub : closedBall w₀ R₀ ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨Bd, hBd⟩ := hB
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans
    (hBd w₀ hw₀ 0 (fun a => Fin.elim0 a) (fun a => Fin.elim0 a) (Nat.zero_le _) (fun a => Fin.elim0 a)
      (fun a => Fin.elim0 a))
  have hcont : ContinuousOn (fun w => W.nu c i σ (Ψ w)) U := nu_cont X U Ψ hc
  set f := fun w => W.nu c i σ (Ψ w) with hf
  have hcm : ∀ θ, circleMap w₀ R₀ θ ∈ U := fun θ =>
    hsub (sphere_subset_closedBall (circleMap_mem_sphere w₀ hR₀.le θ))
  have hci : CircleIntegrable f w₀ R₀ :=
    (hcont.mono fun z hz => hsub (sphere_subset_closedBall hz)).circleIntegrable hR₀.le
  have hLCz : ∀ z ∈ U, MeanValueSeriesProperties.ContinuousOnLine W c i σ (rankCutClamp W c i σ (Ψ z)) := fun z hz =>
    continuousOnLine_cut X _ fun k π hπ hk =>
      (hc k π hπ hk).comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hz, ht⟩
  have key : ∀ w ∈ ball w₀ R₀, f w = (2 * Real.pi * I)⁻¹ • ∮ z in C(w₀, R₀), (z - w)⁻¹ • f z := by
    intro w hw
    let m : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    haveI : IsFiniteMeasure m := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    let cm := circleMap w₀ R₀
    have hne : ∀ θ, cm θ - w ≠ 0 := by
      intro θ h
      have h1 : cm θ ∈ sphere w₀ R₀ := circleMap_mem_sphere w₀ hR₀.le θ
      rw [sub_eq_zero] at h
      rw [h, mem_sphere] at h1
      rw [mem_ball] at hw; linarith
    have hder : ∀ θ, deriv cm θ = circleMap 0 R₀ θ * I := fun θ => deriv_circleMap w₀ R₀ θ
    let cθ : ℝ → ℂ := fun θ => (2 * Real.pi * I)⁻¹ * (deriv cm θ * (cm θ - w)⁻¹)
    have hcθ : Continuous cθ := by
      have : cθ = fun θ => (2 * Real.pi * I)⁻¹ * (circleMap 0 R₀ θ * I * (cm θ - w)⁻¹) := by
        funext θ; simp only [cθ, hder]
      rw [this]
      exact continuous_const.mul (((continuous_circleMap 0 R₀).mul continuous_const).mul
        (((continuous_circleMap w₀ R₀).sub continuous_const).inv₀ hne))
    have hcθb : ∀ θ, ‖cθ θ‖ ≤ ‖(2 * Real.pi * I)⁻¹‖ * (R₀ * (R₀ - dist w w₀)⁻¹) := by
      intro θ
      have hd : 0 < R₀ - dist w w₀ := by rw [mem_ball] at hw; linarith
      have h1 : R₀ - dist w w₀ ≤ ‖cm θ - w‖ := by
        have h2 : ‖cm θ - w₀‖ = R₀ := by
          have := circleMap_mem_sphere w₀ hR₀.le θ
          rw [mem_sphere, dist_eq_norm] at this; exact this
        have h3 := norm_sub_norm_le (cm θ - w₀) (w - w₀)
        rw [dist_eq_norm]
        have : cm θ - w₀ - (w - w₀) = cm θ - w := by ring
        rw [this] at h3; linarith
      simp only [cθ, norm_mul, norm_inv, hder]
      gcongr
      all_goals first | exact inv_anti₀ hd h1 | simp [abs_of_pos hR₀]
    set Cc := ‖(2 * Real.pi * I)⁻¹‖ * (R₀ * (R₀ - dist w w₀)⁻¹) with hCc
    let F : ℝ → List (Ptc B) → ℂ := fun θ cf => cθ θ * rankCutClamp W c i σ (Ψ (cm θ)) cf
    have hfub := X.fubini₄ ℝ m F (fun _ => Cc * Bd) (integrable_const _) (by
      intro k π hπ
      refine ⟨?_, ?_⟩
      · apply Continuous.measurable
        have e : (fun x : ℝ × (Fin k → ℝ) => F x.1 (List.ofFn fun a => (π a, (σ : ℂ) + x.2 a * I))) =
            fun x => cθ x.1 * (if ∑ a, B.rank (π a) ≤ c.R then
              Ψ (cm x.1) (lineConfiguration σ π fun a => clampHeight (W.H c i) (x.2 a)) else 0) := by
          funext x
          have := rank_lineConfiguration σ π x.2
          simp only [lineConfiguration] at this
          simp only [F, rankCutClamp, this]
          split_ifs
          all_goals first | rfl | exact congrArg _ (congrArg (Ψ (cm x.1)) (clamp_lineConfiguration σ π x.2))
        rw [e]
        refine (hcθ.comp continuous_fst).mul ?_
        split_ifs with hr
        · have hk := k_le X.rk1 hr
          exact (hc k π hπ hk).comp_continuous
            (((continuous_circleMap w₀ R₀).comp continuous_fst).prodMk
              (continuous_pi fun a => (continuous_clampHeight _).comp ((continuous_apply a).comp continuous_snd)))
            fun x => ⟨hcm x.1, clampHeight_mem_box X.hH _⟩
        · exact continuous_const
      · intro u t _ _
        simp only [F, norm_mul]
        refine mul_le_mul (hcθb u) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hcθb 0))
        by_cases hr : ∑ a, B.rank (π a) ≤ c.R
        · have := rank_lineConfiguration σ π t
          simp only [lineConfiguration] at this
          simp only [rankCutClamp, this, hr, if_true]
          have e2 := clamp_lineConfiguration (W := W) (c := c) (i := i) σ π t
          simp only [lineConfiguration] at e2
          rw [e2]
          exact hBd _ (hcm u) k π hπ (k_le X.rk1 hr) _ (clampHeight_mem_box X.hH t)
        · have := rank_lineConfiguration σ π t
          simp only [lineConfiguration] at this
          simp only [rankCutClamp, this, hr, if_false, norm_zero]; exact hBd0)
    have hR : (W.nu c i σ fun cf => ∫ θ, F θ cf ∂m) = f w := by
      show _ = W.nu c i σ (Ψ w)
      rw [nu_cut X.hH σ (Ψ w)]
      apply nu_congr
      intro k π hπ hr t ht
      rw [rankCutClamp_lineConfiguration hr ht]
      simp only [F, rankCutClamp_lineConfiguration hr ht]
      have hdc : DiffContOnCl ℂ (fun z => Ψ z (lineConfiguration σ π t)) (ball w₀ R₀) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball w₀ hR₀.ne']
        exact (hd k π hπ (k_le X.rk1 hr) t ht).mono hsub
      have hcauchy := hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
      rw [← hcauchy, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      simp only [cθ, smul_eq_mul, cm]; ring
    have hL : ∫ θ, W.nu c i σ (F θ) ∂m = (2 * Real.pi * I)⁻¹ • ∮ z in C(w₀, R₀), (z - w)⁻¹ • f z := by
      have e : ∀ θ, W.nu c i σ (F θ) = cθ θ * f (cm θ) := by
        intro θ
        rw [nu_smul X _ _ (hLCz _ (hcm θ)), hf, ← nu_cut X.hH σ]
      simp only [e]
      rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      simp only [cθ, smul_eq_mul, cm]; ring
    rw [← hR, ← hfub.2, hL]
  have hps := hasFPowerSeriesOn_cauchy_integral (R := ⟨R₀, hR₀.le⟩) hci (by exact_mod_cast hR₀)
  have hda := hps.analyticAt.differentiableAt
  have heq : f =ᶠ[𝓝 w₀] fun w => (2 * Real.pi * I)⁻¹ • ∮ z in C(w₀, (⟨R₀, hR₀.le⟩ : NNReal)), (z - w)⁻¹ • f z := by
    filter_upwards [ball_mem_nhds w₀ hR₀] with w hw using key w hw
  exact (hda.congr_of_eventuallyEq heq).differentiableWithinAt

end ArtinGaloisProofs.A6High
