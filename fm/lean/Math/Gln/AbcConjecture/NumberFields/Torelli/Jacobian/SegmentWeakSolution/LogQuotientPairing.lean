import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli.Abel.LogQuotientPairing

open AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

private theorem div_mem_slitPlane {c z w ζ : ℂ} {s : ℝ} (hz : ‖z - c‖ ≤ s) (hw : ‖w - c‖ ≤ s)
    (hζ : s < ‖ζ - c‖) : (ζ - w) / (ζ - z) ∈ slitPlane := by
  have hζz : ζ - z ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    subst h
    linarith
  by_contra hq
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hq
  obtain ⟨hre, him⟩ := hq
  set t : ℝ := -((ζ - w) / (ζ - z)).re with ht_def
  have ht : 0 ≤ t := by linarith
  have hq' : (ζ - w) / (ζ - z) = ((-t : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [t, him]
  have h1 : ζ - w = ((-t : ℝ) : ℂ) * (ζ - z) := by
    rw [← hq']
    field_simp
  have h2 : ((1 + t : ℝ) : ℂ) * (ζ - c) = (w - c) + (t : ℂ) * (z - c) := by
    push_cast at h1 ⊢
    linear_combination h1
  have h3 : (1 + t) * ‖ζ - c‖ ≤ s + t * s := by
    have e := congrArg norm h2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at e
    calc (1 + t) * ‖ζ - c‖ = ‖(w - c) + (t : ℂ) * (z - c)‖ := e
      _ ≤ ‖w - c‖ + ‖(t : ℂ) * (z - c)‖ := norm_add_le _ _
      _ ≤ s + t * s := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
          nlinarith
  nlinarith [mul_lt_mul_of_pos_left hζ (by linarith : (0 : ℝ) < 1 + t)]

private theorem hasDerivAt_log_div {c z w ζ : ℂ} {s : ℝ} (hz : ‖z - c‖ ≤ s) (hw : ‖w - c‖ ≤ s)
    (hζ : s < ‖ζ - c‖) :
    HasDerivAt (fun v => log ((v - w) / (v - z))) ((ζ - w)⁻¹ - (ζ - z)⁻¹) ζ := by
  have hζz : ζ - z ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; subst h; linarith
  have hζw : ζ - w ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; subst h; linarith
  have hq : HasDerivAt (fun v => (v - w) / (v - z))
      ((1 * (ζ - z) - (ζ - w) * 1) / (ζ - z) ^ 2) ζ :=
    ((hasDerivAt_id ζ).sub_const w).div ((hasDerivAt_id ζ).sub_const z) hζz
  have := hq.clog (div_mem_slitPlane hz hw hζ)
  convert this using 1
  field_simp

private theorem hasDerivAt_div_sub {z w ζ : ℂ} (hζz : ζ ≠ z) (hζw : ζ ≠ w) :
    HasDerivAt (fun v => (v - w) / (v - z)) ((ζ - w) / (ζ - z) * ((ζ - w)⁻¹ - (ζ - z)⁻¹)) ζ := by
  have h1 : ζ - z ≠ 0 := sub_ne_zero.mpr hζz
  have h2 : ζ - w ≠ 0 := sub_ne_zero.mpr hζw
  have hq : HasDerivAt (fun v => (v - w) / (v - z))
      ((1 * (ζ - z) - (ζ - w) * 1) / (ζ - z) ^ 2) ζ :=
    ((hasDerivAt_id ζ).sub_const w).div ((hasDerivAt_id ζ).sub_const z) h1
  convert hq using 1
  field_simp


private theorem integrable_inv_sub_mul {g : ℂ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) (w : ℂ) :
    Integrable (fun ζ => (ζ - w)⁻¹ * g ζ) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall w
  have hm : AEStronglyMeasurable (fun ζ : ℂ => (ζ - w)⁻¹ * g ζ) volume :=
    ((measurable_id.sub_const w).inv.mul hg.measurable).aestronglyMeasurable
  have hI : IntegrableOn (fun ζ : ℂ => (ζ - w)⁻¹ * g ζ) (ball w (R + 1)) := by
    refine ((integrableOn_inv_norm (c := w) (R + 1)).const_mul C).mono' hm.restrict ?_
    refine Eventually.of_forall fun ζ => ?_
    rw [norm_mul, norm_inv]
    calc ‖ζ - w‖⁻¹ * ‖g ζ‖ ≤ ‖ζ - w‖⁻¹ * C := by gcongr; exact hC ζ
      _ = C * ‖ζ - w‖⁻¹ := mul_comm _ _
  refine hI.integrable_of_forall_notMem_eq_zero fun ζ hζ => ?_
  have : ζ ∉ tsupport g := by
    intro h
    have := hR h
    rw [mem_closedBall] at this
    exact hζ (mem_ball.mpr (by linarith))
  rw [image_eq_zero_of_notMem_tsupport this, mul_zero]

private theorem integral_inv_sub_mul_dzBar {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (w : ℂ) :
    Integrable (fun ζ => (ζ - w)⁻¹ * dzBar φ ζ) ∧ ∫ ζ, (ζ - w)⁻¹ * dzBar φ ζ = -π * φ w := by
  have hd : Continuous (dzBar φ) := by
    refine continuous_iff_continuousAt.mpr fun ζ => ?_
    exact (contDiffAt_dzBar (n := 0) (hφ.contDiffAt)).continuousAt
  have hdc : HasCompactSupport (dzBar φ) := by
    refine hc.mono' fun ζ hζ => ?_
    by_contra h
    have e := (notMem_tsupport_iff_eventuallyEq.mp h)
    exact hζ (by rw [dzBar_congr e]; exact dzBar_const 0)
  have hi := integrable_inv_sub_mul hd hdc w
  refine ⟨hi, ?_⟩
  set g : ℂ → ℂ := fun ζ => φ ζ * (ζ - w)⁻¹ with hg_def
  have hae : ∀ᵐ ζ : ℂ, ζ ≠ w := by
    rw [ae_iff]
    simp [measure_singleton]
  have hdg : ∀ ζ, ζ ≠ w → dzBar g ζ = (ζ - w)⁻¹ * dzBar φ ζ := by
    intro ζ hζ
    have hinv : DifferentiableAt ℂ (fun v : ℂ => (v - w)⁻¹) ζ :=
      ((differentiableAt_id.sub_const w).inv (sub_ne_zero.mpr hζ))
    rw [hg_def, dzBar_mul (hφ.differentiable one_ne_zero ζ) (hinv.restrictScalars ℝ), dzBar_eq_zero_of_holomorphic hinv]
    ring
  have hge : dzBar g =ᵐ[volume] fun ζ => (ζ - w)⁻¹ * dzBar φ ζ := hae.mono hdg
  have hres : HasResC g w (φ w) := by
    refine hasResC_of_tendsto ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact (hφ.continuous.continuousAt).mul ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hζ))
    · have : Tendsto φ (𝓝[≠] w) (𝓝 (φ w)) := hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have : ζ - w ≠ 0 := sub_ne_zero.mpr hζ
      simp only [hg_def]
      field_simp
  have hgc : ∀ ζ, ζ ≠ w → ContDiffAt ℝ 1 g ζ := by
    intro ζ hζ
    exact hφ.contDiffAt.mul ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hζ))
  have hgs : HasCompactSupport g := hc.mul_right
  have := integral_dzBar_pole hgc hgs (hi.congr hge.symm) hres
  rw [← integral_congr_ae hge, this]

private theorem integrable_dz_and_dzBar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (dz f) ∧ Integrable (dzBar f) := by
  have hz : ∀ ζ, f =ᶠ[𝓝 ζ] (fun _ => 0) ∨ ζ ∈ tsupport f := by
    intro ζ
    by_cases h : ζ ∈ tsupport f
    · exact Or.inr h
    · exact Or.inl (notMem_tsupport_iff_eventuallyEq.mp h)
  constructor
  · refine Continuous.integrable_of_hasCompactSupport
      (continuous_iff_continuousAt.mpr fun ζ => (contDiffAt_wirtingerDz (n := 0) hf.contDiffAt).continuousAt) ?_
    refine hc.mono' fun ζ hζ => ?_
    rcases hz ζ with h | h
    · exact absurd (by rw [wirtingerDz_congr h]; exact wirtingerDz_const 0) hζ
    · exact h
  · refine Continuous.integrable_of_hasCompactSupport
      (continuous_iff_continuousAt.mpr fun ζ => (contDiffAt_dzBar (n := 0) hf.contDiffAt).continuousAt) ?_
    refine hc.mono' fun ζ hζ => ?_
    rcases hz ζ with h | h
    · exact absurd (by rw [dzBar_congr h]; exact dzBar_const 0) hζ
    · exact h

private theorem contDiff_of_local {f : ℂ → ℂ} {n : ℕ} {c : ℂ} {ρ₂ r : ℝ} (hρ : ρ₂ < r)
    (h3 : ∀ ζ, ρ₂ < ‖ζ - c‖ → f =ᶠ[𝓝 ζ] 0) (h4 : ∀ ζ ∈ ball c r, ContDiffAt ℝ n f ζ) :
    ContDiff ℝ n f ∧ HasCompactSupport f := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun ζ => ?_, HasCompactSupport.intro (isCompact_closedBall c ρ₂) ?_⟩
  · by_cases hζ : ζ ∈ ball c r
    · exact h4 ζ hζ
    · rw [mem_ball, dist_eq_norm, not_lt] at hζ
      exact contDiffAt_const.congr_of_eventuallyEq (h3 ζ (by linarith))
  · intro ζ hζ
    rw [mem_closedBall, dist_eq_norm, not_le] at hζ
    exact (h3 ζ hζ).eq_of_nhds

theorem integral_dzBar_mul_log_sub {c z w : ℂ} {s ρ₁ ρ₂ r : ℝ} {χ : ℂ → ℝ} {F : ℂ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ ζ ∈ ball c ρ₁, χ ζ = 1) (h0 : ∀ ζ, ρ₂ ≤ ‖ζ - c‖ → χ ζ = 0)
    (hz : ‖z - c‖ ≤ s) (hw : ‖w - c‖ ≤ s) (hs : s < ρ₁) (hρ : ρ₂ < r) (hzw : z ≠ w)
    (hF : ContDiffOn ℝ ∞ F (ball c r)) :
    (∫ ζ in ball c r, dzBar (fun v => (χ v : ℂ)) ζ * log ((ζ - w) / (ζ - z)) * dz F ζ) -
      (∫ ζ in ball c r, dz (fun v => exp ((χ v : ℂ) * log ((v - w) / (v - z)))) ζ /
        exp ((χ ζ : ℂ) * log ((ζ - w) / (ζ - z))) * dzBar F ζ) = π * (F w - F z) := by
  set χc : ℂ → ℂ := fun v => (χ v : ℂ) with hχc_def
  set L : ℂ → ℂ := fun v => log ((v - w) / (v - z)) with hL_def
  set Q : ℂ → ℂ := fun v => exp (χc v * L v) with hQ_def
  show (∫ ζ in ball c r, dzBar χc ζ * L ζ * dz F ζ) - (∫ ζ in ball c r, dz Q ζ / Q ζ * dzBar F ζ) =
    π * (F w - F z)
  have hχc : ContDiff ℝ ∞ χc := ofRealCLM.contDiff.comp hχ
  have hχ2 : ∀ ζ, ContDiffAt ℝ (1 + 1 : ℕ) χc ζ := fun ζ => hχc.contDiffAt.of_le (by simp)
  have e1 : ∀ ζ ∈ ball c ρ₁, χc =ᶠ[𝓝 ζ] fun _ => 1 := by
    intro ζ hζ
    filter_upwards [isOpen_ball.mem_nhds hζ] with v hv
    simp [hχc_def, h1 v hv]
  have e3 : ∀ ζ, ρ₂ < ‖ζ - c‖ → χc =ᶠ[𝓝 ζ] fun _ => 0 := by
    intro ζ hζ
    have ho : IsOpen {v : ℂ | ρ₂ < ‖v - c‖} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds hζ] with v hv
    simp [hχc_def, h0 v (le_of_lt hv)]
  have d1 : ∀ ζ ∈ ball c ρ₁, dz χc =ᶠ[𝓝 ζ] 0 ∧ dzBar χc =ᶠ[𝓝 ζ] 0 := by
    intro ζ hζ
    constructor <;> filter_upwards [isOpen_ball.mem_nhds hζ] with v hv
    · rw [wirtingerDz_congr (e1 v hv), wirtingerDz_const]; rfl
    · rw [dzBar_congr (e1 v hv), dzBar_const]; rfl
  have d3 : ∀ ζ, ρ₂ < ‖ζ - c‖ → dz χc =ᶠ[𝓝 ζ] 0 ∧ dzBar χc =ᶠ[𝓝 ζ] 0 := by
    intro ζ hζ
    have ho : IsOpen {v : ℂ | ρ₂ < ‖v - c‖} := isOpen_lt continuous_const (by fun_prop)
    constructor <;> filter_upwards [ho.mem_nhds hζ] with v hv
    · rw [wirtingerDz_congr (e3 v hv), wirtingerDz_const]; rfl
    · rw [dzBar_congr (e3 v hv), dzBar_const]; rfl
  have cover1 : ∀ ζ, ζ ∈ ball c ρ₁ ∨ s < ‖ζ - c‖ := by
    intro ζ
    by_cases h : ζ ∈ ball c ρ₁
    · exact Or.inl h
    · right; rw [mem_ball, dist_eq_norm, not_lt] at h; linarith
  have hL : ∀ ζ, s < ‖ζ - c‖ → HasDerivAt L ((ζ - w)⁻¹ - (ζ - z)⁻¹) ζ :=
    fun ζ hζ => hasDerivAt_log_div hz hw hζ
  have hLan : ∀ ζ, s < ‖ζ - c‖ → AnalyticAt ℂ L ζ := by
    intro ζ hζ
    have hζz : ζ - z ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; subst h; linarith
    exact ((analyticAt_id.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) hζz).clog
      (div_mem_slitPlane hz hw hζ)
  have hLc : ∀ ζ, s < ‖ζ - c‖ → ContDiffAt ℝ 1 L ζ := fun ζ hζ =>
    (hLan ζ hζ).contDiffAt.restrict_scalars ℝ
  have hdzL : ∀ ζ, s < ‖ζ - c‖ → dz L ζ = (ζ - w)⁻¹ - (ζ - z)⁻¹ ∧ dzBar L ζ = 0 := by
    intro ζ hζ
    have hd : DifferentiableAt ℂ L ζ := (hL ζ hζ).differentiableAt
    exact ⟨by rw [dz_eq_deriv_of_holomorphic hd, (hL ζ hζ).deriv], dzBar_eq_zero_of_holomorphic hd⟩
  have hFc : ∀ ζ ∈ ball c r, ContDiffAt ℝ (1 + 1 : ℕ) F ζ := fun ζ hζ =>
    (hF.contDiffAt (isOpen_ball.mem_nhds hζ)).of_le (by simp)
  have kern : ∀ ζ, ζ ≠ z → ζ ≠ w →
      dz Q ζ / Q ζ = χc ζ * ((ζ - w)⁻¹ - (ζ - z)⁻¹) + dz χc ζ * L ζ := by
    intro ζ hζz hζw
    rcases cover1 ζ with hζ | hζ
    · have hq : Q =ᶠ[𝓝 ζ] fun v => (v - w) / (v - z) := by
        filter_upwards [isOpen_ball.mem_nhds hζ, eventually_ne_nhds hζz, eventually_ne_nhds hζw]
          with v hv hvz hvw
        simp only [hQ_def, hχc_def, hL_def, h1 v hv, ofReal_one, one_mul]
        exact exp_log (div_ne_zero (sub_ne_zero.mpr hvw) (sub_ne_zero.mpr hvz))
      have hd := hasDerivAt_div_sub hζz hζw
      rw [wirtingerDz_congr hq, dz_eq_deriv_of_holomorphic hd.differentiableAt, hd.deriv, hq.eq_of_nhds,
        (d1 ζ hζ).1.eq_of_nhds, (e1 ζ hζ).eq_of_nhds]
      have : (ζ - w) / (ζ - z) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hζw) (sub_ne_zero.mpr hζz)
      field_simp
      simp
    · have hχd : DifferentiableAt ℝ χc ζ := (hχ2 ζ).differentiableAt (by simp)
      have hLd : DifferentiableAt ℝ L ζ := (hLc ζ hζ).differentiableAt one_ne_zero
      have hed : DifferentiableAt ℂ exp (χc ζ * L ζ) := differentiable_exp _
      have := wirtingerDz_comp (f := exp) (g := fun v => χc v * L v) (z := ζ) (hed.restrictScalars ℝ) (hχd.mul hLd)
      rw [hQ_def, this, dz_eq_deriv_of_holomorphic hed, dzBar_eq_zero_of_holomorphic hed, Complex.deriv_exp, dz_mul hχd hLd, (hdzL ζ hζ).1]
      have : exp (χc ζ * L ζ) ≠ 0 := exp_ne_zero _
      field_simp
      ring
  set A : ℂ → ℂ := fun v => L v * dzBar χc v * F v with hA_def
  set B : ℂ → ℂ := fun v => L v * dz χc v * F v with hB_def
  set φ : ℂ → ℂ := fun v => χc v * F v with hφ_def
  have o3 : ∀ ζ, ρ₂ < ‖ζ - c‖ → A =ᶠ[𝓝 ζ] (fun _ => 0) ∧ B =ᶠ[𝓝 ζ] (fun _ => 0) ∧
      φ =ᶠ[𝓝 ζ] (fun _ => 0) ∧ Q =ᶠ[𝓝 ζ] (fun _ => 1) := by
    intro ζ hζ
    obtain ⟨a, b⟩ := d3 ζ hζ
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [b] with v hv; simp [hA_def, hv]
    · filter_upwards [a] with v hv; simp [hB_def, hv]
    · filter_upwards [e3 ζ hζ] with v hv; simp [hφ_def, hv]
    · filter_upwards [e3 ζ hζ] with v hv; simp [hQ_def, hv]
  have o1 : ∀ ζ ∈ ball c ρ₁, A =ᶠ[𝓝 ζ] (fun _ => 0) ∧ B =ᶠ[𝓝 ζ] (fun _ => 0) ∧ φ =ᶠ[𝓝 ζ] F := by
    intro ζ hζ
    obtain ⟨a, b⟩ := d1 ζ hζ
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [b] with v hv; simp [hA_def, hv]
    · filter_upwards [a] with v hv; simp [hB_def, hv]
    · filter_upwards [e1 ζ hζ] with v hv; simp [hφ_def, hv]
  have cover3 : ∀ ζ, ζ ∉ ball c r → ρ₂ < ‖ζ - c‖ := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm, not_lt] at hζ
    linarith
  have hAs : ContDiff ℝ 1 A ∧ HasCompactSupport A := by
    refine contDiff_of_local hρ (fun ζ hζ => (o3 ζ hζ).1) fun ζ hζr => ?_
    rcases cover1 ζ with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (o1 ζ h).1
    · exact ((hLc ζ h).mul (contDiffAt_dzBar (hχ2 ζ))).mul ((hFc ζ hζr).of_le (by simp))
  have hBs : ContDiff ℝ 1 B ∧ HasCompactSupport B := by
    refine contDiff_of_local hρ (fun ζ hζ => (o3 ζ hζ).2.1) fun ζ hζr => ?_
    rcases cover1 ζ with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (o1 ζ h).2.1
    · exact ((hLc ζ h).mul (contDiffAt_wirtingerDz (hχ2 ζ))).mul ((hFc ζ hζr).of_le (by simp))
  have hφs : ContDiff ℝ 1 φ ∧ HasCompactSupport φ := by
    refine contDiff_of_local hρ (fun ζ hζ => (o3 ζ hζ).2.2.1) fun ζ hζr => ?_
    exact ((hχ2 ζ).of_le (by simp)).mul ((hFc ζ hζr).of_le (by simp))
  have hI1s : Continuous (fun ζ => dzBar χc ζ * L ζ * dz F ζ) ∧
      HasCompactSupport (fun ζ => dzBar χc ζ * L ζ * dz F ζ) := by
    have := contDiff_of_local (n := 0) (f := fun ζ => dzBar χc ζ * L ζ * dz F ζ) hρ
      (fun ζ hζ => by filter_upwards [(d3 ζ hζ).2] with v hv; simp [hv]) fun ζ hζr => ?_
    · exact ⟨this.1.continuous, this.2⟩
    rcases cover1 ζ with h | h
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (by filter_upwards [(d1 ζ h).2] with v hv; simp [hv])
    · exact (((contDiffAt_dzBar (n := 1) (hχ2 ζ)).of_le (by simp)).mul ((hLc ζ h).of_le (by simp))).mul
        ((contDiffAt_wirtingerDz (n := 1) (hFc ζ hζr)).of_le (by simp))
  have hHs : Continuous (fun ζ => dz χc ζ * L ζ * dzBar F ζ) ∧
      HasCompactSupport (fun ζ => dz χc ζ * L ζ * dzBar F ζ) := by
    have := contDiff_of_local (n := 0) (f := fun ζ => dz χc ζ * L ζ * dzBar F ζ) hρ
      (fun ζ hζ => by filter_upwards [(d3 ζ hζ).1] with v hv; simp [hv]) fun ζ hζr => ?_
    · exact ⟨this.1.continuous, this.2⟩
    rcases cover1 ζ with h | h
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (by filter_upwards [(d1 ζ h).1] with v hv; simp [hv])
    · exact (((contDiffAt_wirtingerDz (n := 1) (hχ2 ζ)).of_le (by simp)).mul ((hLc ζ h).of_le (by simp))).mul
        ((contDiffAt_dzBar (n := 1) (hFc ζ hζr)).of_le (by simp))
  have hGs : Continuous (fun ζ => χc ζ * dzBar F ζ) ∧ HasCompactSupport (fun ζ => χc ζ * dzBar F ζ) := by
    have := contDiff_of_local (n := 0) (f := fun ζ => χc ζ * dzBar F ζ) hρ
      (fun ζ hζ => by filter_upwards [e3 ζ hζ] with v hv; simp [hv]) fun ζ hζr =>
        ((hχ2 ζ).of_le (by simp)).mul ((contDiffAt_dzBar (n := 1) (hFc ζ hζr)).of_le (by simp))
    exact ⟨this.1.continuous, this.2⟩
  have hae : ∀ᵐ ζ : ℂ, ζ ≠ z ∧ ζ ≠ w := by
    have hz0 : ∀ᵐ ζ : ℂ, ζ ≠ z := by rw [ae_iff]; simp [measure_singleton]
    have hw0 : ∀ᵐ ζ : ℂ, ζ ≠ w := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hz0, hw0] with ζ h1 h2 using ⟨h1, h2⟩
  have hlogDerivAeEq : (fun ζ => dz Q ζ / Q ζ * dzBar F ζ) =ᵐ[volume]
      fun ζ => (ζ - w)⁻¹ * (χc ζ * dzBar F ζ) - (ζ - z)⁻¹ * (χc ζ * dzBar F ζ) + dz χc ζ * L ζ * dzBar F ζ := by
    filter_upwards [hae] with ζ hζ
    rw [kern ζ hζ.1 hζ.2]
    ring
  have hlogDerivIntegrable : Integrable (fun ζ => dz Q ζ / Q ζ * dzBar F ζ) := by
    refine Integrable.congr ?_ hlogDerivAeEq.symm
    exact ((integrable_inv_sub_mul hGs.1 hGs.2 w).sub (integrable_inv_sub_mul hGs.1 hGs.2 z)).add
      (hHs.1.integrable_of_hasCompactSupport hHs.2)
  have hcutoffLogIntegrable : Integrable (fun ζ => dzBar χc ζ * L ζ * dz F ζ) :=
    hI1s.1.integrable_of_hasCompactSupport hI1s.2
  have h1out : ∀ ζ ∉ ball c r, dzBar χc ζ * L ζ * dz F ζ = 0 := by
    intro ζ hζ
    rw [(d3 ζ (cover3 ζ hζ)).2.eq_of_nhds]
    simp
  have h2out : ∀ ζ ∉ ball c r, dz Q ζ / Q ζ * dzBar F ζ = 0 := by
    intro ζ hζ
    rw [wirtingerDz_congr (o3 ζ (cover3 ζ hζ)).2.2.2, wirtingerDz_const]
    simp
  have hpt : (fun ζ => dzBar χc ζ * L ζ * dz F ζ - dz Q ζ / Q ζ * dzBar F ζ) =ᵐ[volume]
      fun ζ => dz A ζ - dzBar B ζ - ((ζ - w)⁻¹ * dzBar φ ζ - (ζ - z)⁻¹ * dzBar φ ζ) := by
    filter_upwards [hae] with ζ hζ
    rw [kern ζ hζ.1 hζ.2]
    by_cases hζr : ζ ∈ ball c r
    · rcases cover1 ζ with h | h
      · rw [wirtingerDz_congr (o1 ζ h).1, dzBar_congr (o1 ζ h).2.1, dzBar_congr (o1 ζ h).2.2, wirtingerDz_const, dzBar_const,
          (d1 ζ h).1.eq_of_nhds, (d1 ζ h).2.eq_of_nhds, (e1 ζ h).eq_of_nhds]
        simp only [Pi.zero_apply]
        ring
      · have hχd : DifferentiableAt ℝ χc ζ := (hχ2 ζ).differentiableAt (by simp)
        have hLd : DifferentiableAt ℝ L ζ := (hLc ζ h).differentiableAt one_ne_zero
        have hFd : DifferentiableAt ℝ F ζ := (hFc ζ hζr).differentiableAt (by simp)
        have hbd : DifferentiableAt ℝ (dzBar χc) ζ :=
          (contDiffAt_dzBar (n := 1) (hχ2 ζ)).differentiableAt one_ne_zero
        have had : DifferentiableAt ℝ (dz χc) ζ :=
          (contDiffAt_wirtingerDz (n := 1) (hχ2 ζ)).differentiableAt one_ne_zero
        rw [hA_def, hB_def, hφ_def, dz_mul (f := fun v => L v * dzBar χc v) (g := F) (hLd.mul hbd) hFd,
          dz_mul hLd hbd, dzBar_mul (f := fun v => L v * dz χc v) (g := F) (hLd.mul had) hFd,
          dzBar_mul hLd had, dzBar_mul hχd hFd, (hdzL ζ h).1, (hdzL ζ h).2, dz_dzBar_comm (hχ2 ζ)]
        ring
    · have h3 := cover3 ζ hζr
      rw [wirtingerDz_congr (o3 ζ h3).1, dzBar_congr (o3 ζ h3).2.1, dzBar_congr (o3 ζ h3).2.2.1, wirtingerDz_const, dzBar_const,
        (d3 ζ h3).1.eq_of_nhds, (d3 ζ h3).2.eq_of_nhds, (e3 ζ h3).eq_of_nhds]
      simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1out,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2out, ← integral_sub hcutoffLogIntegrable hlogDerivIntegrable,
    integral_congr_ae hpt]
  obtain ⟨iw, jw⟩ := integral_inv_sub_mul_dzBar hφs.1 hφs.2 w
  obtain ⟨iz, jz⟩ := integral_inv_sub_mul_dzBar hφs.1 hφs.2 z
  have iA := (integrable_dz_and_dzBar hAs.1 hAs.2).1
  have iB := (integrable_dz_and_dzBar hBs.1 hBs.2).2
  rw [integral_sub (f := fun ζ => dz A ζ - dzBar B ζ)
      (g := fun ζ => (ζ - w)⁻¹ * dzBar φ ζ - (ζ - z)⁻¹ * dzBar φ ζ) (iA.sub iB) (iw.sub iz),
    integral_sub (f := fun ζ => dz A ζ) (g := fun ζ => dzBar B ζ) iA iB,
    integral_sub (f := fun ζ => (ζ - w)⁻¹ * dzBar φ ζ) (g := fun ζ => (ζ - z)⁻¹ * dzBar φ ζ) iw iz, jw, jz,
    integral_wirtingerDz_eq_zero hAs.1 hAs.2, integral_dzBar_eq_zero hBs.1 hBs.2]
  have hwφ : φ w = F w := by
    have : w ∈ ball c ρ₁ := mem_ball.mpr (by rw [dist_eq_norm]; linarith)
    simp [hφ_def, hχc_def, h1 w this]
  have hzφ : φ z = F z := by
    have : z ∈ ball c ρ₁ := mem_ball.mpr (by rw [dist_eq_norm]; linarith)
    simp [hφ_def, hχc_def, h1 z this]
  rw [hwφ, hzφ]
  ring

end AbcNumberFields.Torelli.Abel.LogQuotientPairing
