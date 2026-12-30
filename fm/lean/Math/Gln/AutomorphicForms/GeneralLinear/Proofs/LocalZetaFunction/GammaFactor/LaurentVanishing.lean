import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.TruncatedCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaRationality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore

variable {k : Type} [Field k] [NumberField k]

theorem laurent_coeff_eq_zero_of_hasSum_zero₂ (v : Pl k) (hq : 1 < q v) (n : ℕ) (t : ℤ → ℂ) (e₀ : ℤ) (h0 : ∀ e < e₀, t e = 0) (σ : ℝ) (h : ∀ s : ℂ, σ < s.re → HasSum (fun e => qe v n s e * t e) 0) : t = 0 := by
  by_contra hne
  obtain ⟨e', he'⟩ : ∃ e, t e ≠ 0 := by
    by_contra hh; push Not at hh; exact hne (funext hh)
  obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd (P := fun e => t e ≠ 0) ⟨e₀, fun z hz => by by_contra hlt; exact hz (h0 z (by omega))⟩ ⟨e', he'⟩
  have hL : 0 < Real.log (q v) := Real.log_pos hq
  set s₁ : ℂ := ((σ + 1 : ℝ) : ℂ) with hs₁
  set F : ℤ → ℂ := fun e => qe v n s₁ e * t e with hF
  have hF1 : HasSum F 0 := h s₁ (by simp [hs₁])
  have hFs : Summable fun e => ‖F e‖ := hF1.summable.norm
  have hFm : F m ≠ 0 := mul_ne_zero (by unfold qe; exact Complex.exp_ne_zero _) hm
  have hFz : ∀ e < m, F e = 0 := by
    intro e he
    have : t e = 0 := by by_contra hh; have := hmin e hh; omega
    simp [hF, this]
  have key : ∀ δ : ℝ, 0 < δ → ‖F m‖ ≤ Real.exp (-δ * Real.log (q v)) * ∑' e, ‖F e‖ := by
    intro δ hδ
    set r : ℝ := Real.exp (-δ * Real.log (q v)) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; nlinarith
    have hqe : ∀ e : ℤ, qe v n (s₁ + δ) e = qe v n s₁ e * ((r : ℝ) : ℂ) ^ e := by
      intro e
      rw [hr, Complex.ofReal_exp, ← Complex.exp_int_mul]
      unfold qe; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : HasSum (fun e : ℤ => F e * ((r : ℝ) : ℂ) ^ e) 0 := by
      have := h (s₁ + δ) (by simp [hs₁]; linarith)
      have e1 : (fun e : ℤ => qe v n (s₁ + δ) e * t e) = fun e => F e * ((r : ℝ) : ℂ) ^ e := by
        funext e; rw [hqe, hF]; ring
      rwa [e1] at this
    have h3 := h2.update m 0
    have h4 : ‖F m * ((r : ℝ) : ℂ) ^ m‖ ≤ ∑' e, ‖F e‖ * r ^ (m + 1) := by
      have e2 : F m * ((r : ℝ) : ℂ) ^ m = -(∑' e, Function.update (fun e : ℤ => F e * ((r : ℝ) : ℂ) ^ e) m 0 e) := by
        rw [h3.tsum_eq]; ring
      rw [e2, norm_neg]
      refine (norm_tsum_le_tsum_norm h3.summable.norm).trans ?_
      refine Summable.tsum_le_tsum (fun e => ?_) h3.summable.norm (hFs.mul_right _)
      by_cases hem : e = m
      · subst hem; simp only [Function.update_self, norm_zero]; positivity
      · rw [Function.update_of_ne hem]
        by_cases hlt : e < m
        · rw [hFz e hlt]; simp
        · rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (by omega)
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr0.le, tsum_mul_right, zpow_add₀ hr0.ne', zpow_one] at h4
    have hp : 0 < r ^ m := zpow_pos hr0 m
    have : ‖F m‖ * r ^ m ≤ (r * ∑' e, ‖F e‖) * r ^ m := by linarith [h4, mul_comm (∑' e, ‖F e‖) (r ^ m * r)]
    exact le_of_mul_le_mul_right this hp
  have tend : Tendsto (fun δ : ℝ => Real.exp (-δ * Real.log (q v)) * ∑' e, ‖F e‖) atTop (𝓝 (0 * ∑' e, ‖F e‖)) := by
    refine Tendsto.mul_const _ ?_
    have : Tendsto (fun δ : ℝ => δ * Real.log (q v)) atTop atTop := tendsto_id.atTop_mul_const hL
    have h5 := Real.tendsto_exp_neg_atTop_nhds_zero.comp this
    refine h5.congr fun δ => ?_
    simp only [Function.comp]; congr 1; ring
  have := ge_of_tendsto tend ((eventually_gt_atTop (0 : ℝ)).mono fun δ hδ => key δ hδ)
  rw [zero_mul] at this
  exact hFm (norm_le_zero_iff.1 this)

end GeneralLinearForms.Proofs₂.LocalGammaRationality
