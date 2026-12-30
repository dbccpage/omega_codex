import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli.Abel.LogQuotient

open Complex Set Filter Metric
open scoped Topology ContDiff

private theorem contDiff_dzBar {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dzBar f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  unfold dzBar
  fun_prop

theorem div_sub_mem_slitPlane {c z w ζ : ℂ} {s : ℝ} (hz : ‖z - c‖ ≤ s) (hw : ‖w - c‖ ≤ s)
    (hζ : s < ‖ζ - c‖) : (ζ - w) / (ζ - z) ∈ slitPlane := by
  have hzζ : ζ - z ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hζ
    linarith
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  set q := (ζ - w) / (ζ - z) with hq
  have hqr : q = ((q.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
  have h1 : ζ - w = (q.re : ℂ) * (ζ - z) := by
    rw [← hqr, hq]
    field_simp
  set t : ℝ := -q.re with ht
  have ht0 : 0 ≤ t := by linarith
  have key : ((1 + t : ℝ) : ℂ) * (ζ - c) = (w - c) + (t : ℂ) * (z - c) := by
    rw [ht]
    push_cast
    linear_combination h1
  have hn := congrArg norm key
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hn
  have hle : ‖(w - c) + (t : ℂ) * (z - c)‖ ≤ s + t * s := by
    calc ‖(w - c) + (t : ℂ) * (z - c)‖ ≤ ‖w - c‖ + ‖(t : ℂ) * (z - c)‖ := norm_add_le _ _
      _ = ‖w - c‖ + t * ‖z - c‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      _ ≤ s + t * s := by gcongr
  have : (1 + t) * s < (1 + t) * ‖ζ - c‖ := mul_lt_mul_of_pos_left hζ (by linarith)
  linarith

private theorem dzBar_eq_zero_of_eq_one_on_ball {c : ℂ} {ρ : ℝ} {χ : ℂ → ℝ} (h1 : ∀ ζ ∈ ball c ρ, χ ζ = 1)
    {ζ : ℂ} (hζ : ζ ∈ ball c ρ) : dzBar (fun v => (χ v : ℂ)) ζ = 0 := by
  have e : (fun v => (χ v : ℂ)) =ᶠ[𝓝 ζ] fun _ => (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hζ] with v hv
    simp [h1 v hv]
  rw [dzBar_congr e, dzBar_const]

private theorem analyticAt_div_sub {z w ζ : ℂ} (hζ : ζ ≠ z) :
    AnalyticAt ℂ (fun v => (v - w) / (v - z)) ζ := by
  apply AnalyticAt.div (by fun_prop) (by fun_prop)
  exact sub_ne_zero.mpr hζ

private theorem analyticAt_log_div_sub {c z w ζ : ℂ} {s : ℝ} (hz : ‖z - c‖ ≤ s) (hw : ‖w - c‖ ≤ s)
    (hζ : s < ‖ζ - c‖) : AnalyticAt ℂ (fun v => log ((v - w) / (v - z))) ζ := by
  have hζz : ζ ≠ z := by
    rintro rfl
    linarith
  exact (analyticAt_div_sub hζz).clog (div_sub_mem_slitPlane hz hw hζ)

theorem contDiffAt_dzBar_mul_log {c z w : ℂ} {s ρ : ℝ} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ ζ ∈ ball c ρ, χ ζ = 1) (hz : ‖z - c‖ ≤ s) (hw : ‖w - c‖ ≤ s) (hs : s < ρ) (ζ₀ : ℂ) :
    ContDiffAt ℝ ∞ (fun ζ => dzBar (fun v => (χ v : ℂ)) ζ * log ((ζ - w) / (ζ - z))) ζ₀ := by
  by_cases hin : ‖ζ₀ - c‖ < ρ
  · have hm : ζ₀ ∈ ball c ρ := by rwa [mem_ball, dist_eq_norm]
    have e : (fun ζ => dzBar (fun v => (χ v : ℂ)) ζ * log ((ζ - w) / (ζ - z))) =ᶠ[𝓝 ζ₀] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hm] with v hv
      simp [dzBar_eq_zero_of_eq_one_on_ball h1 hv]
    exact contDiffAt_const.congr_of_eventuallyEq e
  · have hout : s < ‖ζ₀ - c‖ := by push Not at hin; linarith
    have hc : ContDiff ℝ ∞ (fun v => (χ v : ℂ)) := ofRealCLM.contDiff.comp hχ
    have hL := (analyticAt_log_div_sub hz hw hout).contDiffAt (n := ∞) |>.restrict_scalars ℝ
    exact ((contDiff_dzBar hc).contDiffAt).mul hL

theorem exists_unit_exp_mul_log {c z w : ℂ} {s ρ : ℝ} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ ζ ∈ ball c ρ, χ ζ = 1) (hz : ‖z - c‖ ≤ s) (hw : ‖w - c‖ ≤ s) (hs : s < ρ) (hzw : z ≠ w)
    (ζ₀ : ℂ) : ∃ u : ℂ → ℂ, u ζ₀ ≠ 0 ∧
      (∀ᶠ ζ in 𝓝 ζ₀, ContDiffAt ℝ ∞ u ζ ∧
        dzBar (fun v => (χ v : ℂ)) ζ * log ((ζ - w) / (ζ - z)) = dzBar u ζ / u ζ) ∧
      ∀ᶠ ζ in 𝓝 ζ₀, ζ ≠ ζ₀ ∨ (Finsupp.single w 1 - Finsupp.single z 1 : ℂ →₀ ℤ) ζ₀ = 0 →
        exp ((χ ζ : ℂ) * log ((ζ - w) / (ζ - z))) =
          (ζ - ζ₀) ^ (Finsupp.single w 1 - Finsupp.single z 1 : ℂ →₀ ℤ) ζ₀ * u ζ := by
  have hzb : z ∈ ball c ρ := by rw [mem_ball, dist_eq_norm]; linarith
  have hwb : w ∈ ball c ρ := by rw [mem_ball, dist_eq_norm]; linarith
  have hin : ∀ ζ ∈ ball c ρ, ζ ≠ z → ζ ≠ w →
      exp ((χ ζ : ℂ) * log ((ζ - w) / (ζ - z))) = (ζ - w) / (ζ - z) := by
    intro ζ hζ hζz hζw
    rw [h1 ζ hζ, ofReal_one, one_mul, exp_log]
    exact div_ne_zero (sub_ne_zero.mpr hζw) (sub_ne_zero.mpr hζz)
  by_cases hζ₀w : ζ₀ = w
  · subst hζ₀w
    have hd : (Finsupp.single ζ₀ 1 - Finsupp.single z 1 : ℂ →₀ ℤ) ζ₀ = 1 := by
      simp [hzw]
    refine ⟨fun ζ => (ζ - z)⁻¹, inv_ne_zero (sub_ne_zero.mpr (Ne.symm hzw)), ?_, ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds hwb, isOpen_ne.mem_nhds (Ne.symm hzw)] with ζ hζ hζz
      refine ⟨?_, ?_⟩
      · exact (AnalyticAt.inv (𝕜 := ℂ) (f := fun v : ℂ => v - z) (by fun_prop) (sub_ne_zero.mpr hζz)).contDiffAt.restrict_scalars ℝ
      · rw [dzBar_eq_zero_of_eq_one_on_ball h1 hζ, zero_mul, dzBar_eq_zero_of_holomorphic, zero_div]
        exact (AnalyticAt.inv (𝕜 := ℂ) (f := fun v : ℂ => v - z) (by fun_prop) (sub_ne_zero.mpr hζz)).differentiableAt
    · filter_upwards [isOpen_ball.mem_nhds hwb, isOpen_ne.mem_nhds (Ne.symm hzw)] with ζ hζ hζz hor
      rw [hd] at hor ⊢
      have hζw : ζ ≠ ζ₀ := hor.resolve_right one_ne_zero
      rw [hin ζ hζ hζz hζw, zpow_one, div_eq_mul_inv]
  by_cases hζ₀z : ζ₀ = z
  · subst hζ₀z
    have hd : (Finsupp.single w 1 - Finsupp.single ζ₀ 1 : ℂ →₀ ℤ) ζ₀ = -1 := by
      simp [Ne.symm hzw]
    refine ⟨fun ζ => ζ - w, sub_ne_zero.mpr hzw, ?_, ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds hzb] with ζ hζ
      refine ⟨?_, ?_⟩
      · exact (show AnalyticAt ℂ (fun v : ℂ => v - w) ζ by fun_prop).contDiffAt.restrict_scalars ℝ
      · rw [dzBar_eq_zero_of_eq_one_on_ball h1 hζ, zero_mul, dzBar_eq_zero_of_holomorphic, zero_div]
        exact (show AnalyticAt ℂ (fun v : ℂ => v - w) ζ by fun_prop).differentiableAt
    · filter_upwards [isOpen_ball.mem_nhds hzb, isOpen_ne.mem_nhds hzw] with ζ hζ hζw hor
      rw [hd] at hor ⊢
      have hζz : ζ ≠ ζ₀ := hor.resolve_right (by norm_num)
      rw [hin ζ hζ hζz hζw, zpow_neg_one, div_eq_mul_inv, mul_comm]
  · have hd : (Finsupp.single w 1 - Finsupp.single z 1 : ℂ →₀ ℤ) ζ₀ = 0 := by
      simp [Ne.symm hζ₀w, Ne.symm hζ₀z]
    refine ⟨fun ζ => exp ((χ ζ : ℂ) * log ((ζ - w) / (ζ - z))), exp_ne_zero _, ?_, ?_⟩
    · by_cases hb : ‖ζ₀ - c‖ < ρ
      · have hm : ζ₀ ∈ ball c ρ := by rwa [mem_ball, dist_eq_norm]
        filter_upwards [isOpen_ball.mem_nhds hm, isOpen_ne.mem_nhds hζ₀z, isOpen_ne.mem_nhds hζ₀w]
          with ζ hζ hζz hζw
        have e : (fun v => exp ((χ v : ℂ) * log ((v - w) / (v - z)))) =ᶠ[𝓝 ζ]
            fun v => (v - w) / (v - z) := by
          filter_upwards [isOpen_ball.mem_nhds hζ, isOpen_ne.mem_nhds hζz, isOpen_ne.mem_nhds hζw]
            with v hv hvz hvw
          exact hin v hv hvz hvw
        refine ⟨?_, ?_⟩
        · exact ((analyticAt_div_sub hζz).contDiffAt.restrict_scalars ℝ).congr_of_eventuallyEq e
        · rw [dzBar_eq_zero_of_eq_one_on_ball h1 hζ, zero_mul, dzBar_congr e, dzBar_eq_zero_of_holomorphic (analyticAt_div_sub hζz).differentiableAt,
            zero_div]
      · have hout : s < ‖ζ₀ - c‖ := by push Not at hb; linarith
        have ho : IsOpen {ζ : ℂ | s < ‖ζ - c‖} := isOpen_lt continuous_const (by fun_prop)
        filter_upwards [ho.mem_nhds hout] with ζ hζ
        have hζ' : s < ‖ζ - c‖ := hζ
        have hc : ContDiff ℝ ∞ (fun v => (χ v : ℂ)) := ofRealCLM.contDiff.comp hχ
        have hLa := analyticAt_log_div_sub hz hw hζ'
        have hL : ContDiffAt ℝ ∞ (fun v => log ((v - w) / (v - z))) ζ :=
          hLa.contDiffAt.restrict_scalars ℝ
        have hh : ContDiffAt ℝ ∞ (fun v => (χ v : ℂ) * log ((v - w) / (v - z))) ζ := hc.contDiffAt.mul hL
        refine ⟨hh.cexp, ?_⟩
        have hdh : DifferentiableAt ℝ (fun v => (χ v : ℂ) * log ((v - w) / (v - z))) ζ :=
          hh.differentiableAt (by simp)
        have e1 : dzBar (fun v => exp ((χ v : ℂ) * log ((v - w) / (v - z)))) ζ =
            dz exp ((χ ζ : ℂ) * log ((ζ - w) / (ζ - z))) *
                dzBar (fun v => (χ v : ℂ) * log ((v - w) / (v - z))) ζ +
              dzBar exp ((χ ζ : ℂ) * log ((ζ - w) / (ζ - z))) *
                (starRingEnd ℂ) (dz (fun v => (χ v : ℂ) * log ((v - w) / (v - z))) ζ) :=
          dzBar_comp (f := exp) (g := fun v => (χ v : ℂ) * log ((v - w) / (v - z)))
            ((Complex.differentiable_exp (𝕜 := ℂ) _).restrictScalars ℝ) hdh
        have e2 : dzBar (fun v => (χ v : ℂ) * log ((v - w) / (v - z))) ζ =
            dzBar (fun v => (χ v : ℂ)) ζ * log ((ζ - w) / (ζ - z)) +
              (χ ζ : ℂ) * dzBar (fun v => log ((v - w) / (v - z))) ζ :=
          dzBar_mul (hc.contDiffAt.differentiableAt (by simp)) (hL.differentiableAt (by simp))
        rw [e1, e2, dzBar_eq_zero_of_holomorphic hLa.differentiableAt, dz_eq_deriv_of_holomorphic (Complex.differentiable_exp (𝕜 := ℂ) _),
          dzBar_eq_zero_of_holomorphic (Complex.differentiable_exp (𝕜 := ℂ) _), Complex.deriv_exp]
        field_simp
        ring
    · exact Eventually.of_forall fun ζ _ => by rw [hd, zpow_zero, one_mul]

end AbcNumberFields.Torelli.Abel.LogQuotient
