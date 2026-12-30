import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.WeightedDerivativeBound
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BruhatCellSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BumpNonzeroIntegral
open GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜]

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

lemma der_eq (β : 𝕜 → ℂ) (hβ : IsSmoothCompactlySupported β) (x e : 𝕜) : HasDerivAt (fun t : ℝ => β (x + t • e)) (fderiv ℝ β x e) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    simpa using this
  have h2 : HasFDerivAt β (fderiv ℝ β x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact (hβ.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

lemma ek_re_eq_cos (u : 𝕜) : (ek u).re = Real.cos (2 * Real.pi * dd 𝕜 * RCLike.re u) := by
  unfold ek
  have : (2 * Real.pi * I * dd 𝕜 * (RCLike.re u : ℝ) : ℂ) = ((2 * Real.pi * dd 𝕜 * RCLike.re u : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

theorem main : ExistsBumpNonzeroIntegral := by
  intro 𝕜 _ _ _ μ c hμ hc
  set D : ℝ := 2 * Real.pi * dd 𝕜 * ‖c‖ + 1 with hD
  have hD0 : 0 < D := by positivity
  let f : ContDiffBump (0 : 𝕜) := ⟨1 / D / 2, 1 / D, by positivity, by
    have : 0 < 1 / D := by positivity
    linarith⟩
  set β : 𝕜 → ℂ := fun τ => ((f τ : ℝ) : ℂ) with hβ
  have hB : IsSmoothCompactlySupported β := ⟨Complex.ofRealCLM.contDiff.comp f.contDiff, f.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero⟩
  have hfpos : 0 < ∫ τ, f τ ∂μ := f.integral_pos
  have hfi : Integrable (fun τ => f τ) μ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg : Continuous fun τ : 𝕜 => ek (-(c * τ)) := continuous_archimedeanAddChar.comp (continuous_const.mul continuous_id).neg
  have hi : Integrable (fun τ => β τ * ek (-(c * τ))) μ := (hB.1.continuous.mul hg).integrable_of_hasCompactSupport hB.2.mul_right
  have h2 : ∫ τ, β τ * ek (-(c * τ)) ∂μ ≠ 0 := by
    intro h0
    have hre : ∫ τ, (β τ * ek (-(c * τ))).re ∂μ = 0 := by
      have := integral_re hi
      simp only [RCLike.re_eq_complex_re] at this
      rw [this, h0]; simp
    have hle : ∫ τ, f τ / 2 ∂μ ≤ ∫ τ, (β τ * ek (-(c * τ))).re ∂μ := by
      refine integral_mono (hfi.div_const 2) hi.re fun τ => ?_
      simp only [hβ, Complex.re_ofReal_mul, ek_re_eq_cos]
      by_cases hτ : ‖τ‖ < 1 / D
      · have hx : |2 * Real.pi * dd 𝕜 * RCLike.re (-(c * τ))| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * dd 𝕜)]
          have h1 : |RCLike.re (-(c * τ))| ≤ ‖c‖ * ‖τ‖ := by
            refine (RCLike.abs_re_le_norm _).trans ?_
            rw [norm_neg, norm_mul]
          have h3 : ‖c‖ * ‖τ‖ ≤ ‖c‖ * (1 / D) := mul_le_mul_of_nonneg_left hτ.le (norm_nonneg _)
          have h4 : 2 * Real.pi * dd 𝕜 * (‖c‖ * (1 / D)) ≤ 1 := by
            rw [← mul_assoc, mul_one_div, div_le_one hD0, hD]; linarith
          calc 2 * Real.pi * dd 𝕜 * |RCLike.re (-(c * τ))| ≤ 2 * Real.pi * dd 𝕜 * (‖c‖ * (1 / D)) :=
                mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
            _ ≤ 1 := h4
        have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * dd 𝕜 * RCLike.re (-(c * τ)))
        have hsq : (2 * Real.pi * dd 𝕜 * RCLike.re (-(c * τ))) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
        have hf0 : 0 ≤ f τ := f.nonneg
        nlinarith
      · have : f τ = 0 := f.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hτ)
        rw [this]; simp
    rw [hre, integral_div] at hle
    linarith
  have hfd : ContDiff ℝ ω' (fderiv ℝ β) := hB.1.fderiv_right (m := ω') (by simp)
  have hde : (fun τ => deriv (fun r : ℝ => β (τ + (r : 𝕜) * star c)) 0) = fun τ => fderiv ℝ β τ (star c) := by
    funext τ
    have := (der_eq β hB τ (star c)).deriv
    simp only [RCLike.real_smul_eq_coe_mul] at this
    exact this
  have hB' : IsSmoothCompactlySupported fun τ => fderiv ℝ β τ (star c) := by
    refine ⟨hfd.clm_apply contDiff_const, (hB.2.fderiv ℝ).mono fun x hx h0 => hx ?_⟩
    show fderiv ℝ β x (star c) = 0
    rw [h0]; rfl
  set κ : ℂ := 2 * Real.pi * I * dd 𝕜 * (RCLike.re (-(c * star c)) : ℝ) with hκ
  have hκ0 : κ ≠ 0 := by
    have hd : (dd 𝕜 : ℂ) ≠ 0 := by
      have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
      exact_mod_cast this.ne'
    have hr : RCLike.re (-(c * star c)) ≠ 0 := by
      rw [RCLike.star_def, RCLike.mul_conj, map_neg, neg_ne_zero]
      have : RCLike.re (((‖c‖ : 𝕜)) ^ 2) = ‖c‖ ^ 2 := by rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
      rw [this]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hc)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) hd) (by exact_mod_cast hr)
  have hgd : ∀ τ : 𝕜, HasDerivAt (fun t : ℝ => ek (-(c * (τ + t • star c)))) (κ * ek (-(c * τ))) 0 := by
    intro τ
    simp only [ek_neg_mul_add_smul]
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * κ) κ 0 := by
      have := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const κ
      simpa using this
    have h3 := (h1.cexp).const_mul (ek (-(c * τ)))
    refine h3.congr_deriv ?_
    simp; ring
  have hi' : Integrable (fun τ => fderiv ℝ β τ (star c) * ek (-(c * τ))) μ := (hB'.1.continuous.mul hg).integrable_of_hasCompactSupport hB'.2.mul_right
  have hi3 : Integrable (fun τ => β τ * (κ * ek (-(c * τ)))) μ := by
    refine (hi.const_mul κ).congr (Eventually.of_forall fun x => ?_)
    simp only []; ring
  have hparts := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := β) (f' := fun τ => fderiv ℝ β τ (star c)) (g := fun τ => ek (-(c * τ))) (g' := fun τ => κ * ek (-(c * τ))) (v := star c) hi' hi3 hi
    (fun x _ => der_eq β hB x (star c)) (fun x _ => hgd x)
  simp only [ContinuousLinearMap.mul_apply'] at hparts
  have e : ∫ τ, β τ * (κ * ek (-(c * τ))) ∂μ = κ * ∫ τ, β τ * ek (-(c * τ)) ∂μ := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e] at hparts
  refine ⟨β, hB, ?_, h2, by rw [hde]; exact hB', ?_⟩
  · simp only [hβ]
    rw [integral_complex_ofReal]
    exact_mod_cast hfpos.ne'
  · have hde' : ∀ τ, deriv (fun r : ℝ => β (τ + (r : 𝕜) * star c)) 0 = fderiv ℝ β τ (star c) := fun τ => congrFun hde τ
    simp only [hde']
    intro h0
    rw [h0, neg_zero] at hparts
    exact (mul_ne_zero hκ0 h2) hparts

end GeneralLinearForms.Proofs₂.BumpNonzeroIntegral
