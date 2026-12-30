import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RieszSmoothing
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.HolomorphicSections.ExponentLists
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.WhittakerNonvanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.NormLeftMultiplication

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityWhittakerFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem key (F h : GL (Fin n) 𝕜 → ℂ) (X : Mx n 𝕜) :
    ex0 (fun x => F x * h x) X / md (of X).det ^ n = ex0 F X / md (of X).det ^ n * h (gm X) := by
  by_cases hu : IsUnit (of X)
  · simp only [ex0, gm, dif_pos hu]; ring
  · simp only [ex0, dif_neg hu]; simp

theorem ctk [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hl : ArchimedeanWhittaker.St_lam) (μ : Measure 𝕜) (hμ : IsSelfDualMeasure μ) (c : 𝕜) (hc : c ≠ 0) (L : List CharacterEntry) :
    Ctk (NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L) (lam μ c L) := by
  have lst := GeneralLinearForms.Proofs₂.JacquetExponentLists.main
  have H := hl 𝕜 μ n c hμ hc
  obtain ⟨N, C, h⟩ := H.cts L 0
  refine ⟨N, C, fun φ hφ B hB => ?_⟩
  have e : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (auxiliaryItem₄ L (0 : Fin n → ℂ)) = NormalisedPrincipalSeries L :=
    (lst n L 0 0 0 0).2.2.2.2.2.2 𝕜 (auxiliaryItem₄ L (0 : Fin n → ℂ)) (fun i hi => by
      have := (lst n L 0 0 0 0).2.1 ⟨i, hi⟩
      simpa using this)
  rw [H.nrm L]
  exact h 0 (by simp) φ (by rw [e]; exact hφ) B hB

theorem main : ArchimedeanWhittaker.St_lam → ArchimedeanRankinSelberg.St_lint → AnnihilatorKillsWhittakerFunctions := by
  intro hl hlint 𝕜 _ _ _ μ n c L F hμ hc hF h0 φ hφ a b
  have hf : (fun x => φ (x * b)) ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L := GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing.mul_right_mem_inducedSpace hφ b
  have gmm : Measurable (gm : Mx n 𝕜 → GL (Fin n) 𝕜) := GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_meas
  obtain ⟨M, hM, hb⟩ := GeneralLinearForms.Proofs₂.WhittakerCutoffKernel.bn_mul_left_le_const_mul a
  have I : ∀ r : ℕ, Integrable (fun X : Mx n 𝕜 => ex0 F X / md (of X).det ^ n * (sz (a * gm X) : ℂ) ^ r) (muM μ n n) := by
    intro r
    have h1 : IGc μ (fun x => F x * (sz (a * x) : ℂ) ^ r) := by
      refine GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.groupIntegrable_mono μ (M ^ r) ?_ (fun y => ?_) (hF.2 r)
      · have : Continuous fun x : GL (Fin n) 𝕜 => (ArchimedeanParameters.bn (a * x) : ℂ) ^ r :=
          (continuous_ofReal.comp (GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.groupNorm_continuous.comp (continuous_const.mul continuous_id))).pow r
        exact (hF.1.mul this).measurable
      · have p1 : (0 : ℝ) ≤ ArchimedeanParameters.bn (a * y) := le_trans zero_le_one (GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.groupNorm_ge_one _)
        have p2 : (0 : ℝ) ≤ ArchimedeanParameters.bn y := le_trans zero_le_one (GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.groupNorm_ge_one _)
        have e1 : ‖(sz (a * y) : ℂ) ^ r‖ = ArchimedeanParameters.bn (a * y) ^ r := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg]; · rfl
          exact p1
        have e2 : ‖((ArchimedeanParameters.bn y ^ r : ℝ) : ℂ)‖ = ArchimedeanParameters.bn y ^ r := by
          rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg p2 r)]
        rw [norm_mul, norm_mul, e1, e2]
        have : ArchimedeanParameters.bn (a * y) ^ r ≤ M ^ r * ArchimedeanParameters.bn y ^ r := by
          rw [← mul_pow]; exact pow_le_pow_left₀ p1 (hb y) r
        nlinarith [norm_nonneg (F y)]
    unfold IGc at h1
    exact h1.congr (Filter.Eventually.of_forall fun X => key F _ X)
  have mk : AEStronglyMeasurable (fun X : Mx n 𝕜 => ex0 F X / md (of X).det ^ n) (muM μ n n) := by
    have := (I 0).aestronglyMeasurable
    simpa using this
  have S := (hlint 𝕜 n L _ (ctk hl μ hμ c hc L) (Mx n 𝕜) (muM μ n n) (fun X => a * gm X) _ (gmm.const_mul a) mk I _ hf).2
  have z : (fun g => ∫ X : Mx n 𝕜, ex0 F X / md (of X).det ^ n * (fun x => φ (x * b)) (g * (a * gm X)) ∂muM μ n n) = 0 := by
    funext g
    have := h0 _ hf (g * a)
    unfold Rb GeneralLinearIntegral at this
    rw [Pi.zero_apply, ← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only [key, MonoidHom.id_apply, mul_assoc]
  rw [z, map_zero] at S
  unfold GeneralLinearIntegral
  rw [S]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [key, Wf, mul_assoc]

end GeneralLinearForms.Proofs₂.AdmissibilityWhittakerFunctional
