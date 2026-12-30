import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.FunctionalEquationKernels.TransferContinuousOrbit
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.GroupIntegralHolomorphic

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionVanishingTransfer
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (extendByZero_of_isUnit extendByZero_eq_zero_of_not_isUnit₂)

theorem tendsto_IG_mul {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) (hFc : Continuous F) (hF : IGc μ F)
    (u : ℕ → GL (Fin n) 𝕜 → ℂ) (u' : GL (Fin n) 𝕜 → ℂ) (hu : ∀ m, Continuous (u m)) (C : ℝ) (hb : ∀ m x, ‖u m x‖ ≤ C)
    (hl : ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (u' x))) :
    Tendsto (fun m => GeneralLinearIntegral μ fun x => F x * u m x) atTop (𝓝 (GeneralLinearIntegral μ fun x => F x * u' x)) := by
  unfold GeneralLinearIntegral
  unfold IGc at hF
  have hm : Measurable fun x : Mx n 𝕜 => (of x).det := by
    have : Continuous fun x : Mx n 𝕜 => (of x).det := Continuous.matrix_det (continuous_id)
    exact this.measurable
  have hmd : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  refine tendsto_integral_of_dominated_convergence (fun x => C * ‖ex0 F x / md (of x).det ^ n‖) (fun m => ?_) (hF.norm.const_mul C) (fun m => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · exact ((GeneralLinearForms.Proofs₂.HaarGroupIntegrability.measurable_extendByZero₂ _ (hFc.mul (hu m))).div ((Complex.measurable_ofReal.comp (hmd.comp hm)).pow_const n)).aestronglyMeasurable
  · rw [norm_div, norm_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hx : IsUnit (of x)
    · rw [extendByZero_of_isUnit _ hx, extendByZero_of_isUnit _ hx, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb m _) (norm_nonneg _)
    · rw [extendByZero_eq_zero_of_not_isUnit₂ _ hx, extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp
  · by_cases hx : IsUnit (of x)
    · simp only [extendByZero_of_isUnit _ hx]
      exact ((hl _).const_mul _).div_const _
    · simp only [extendByZero_eq_zero_of_not_isUnit₂ _ hx]
      exact tendsto_const_nhds

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.St_no → ClassAdmissibility.ClassInnerProductProperties → ClassAdmissibility.ClassRightTranslate → ClosedInvariantSpaceEqOfOrthogonal → LeastClosedInvariantSpaceExists → KernelOperatorPreservesInvariantSpace → BumpProductRieszRepresentation → ArchimedeanModels.KernelUniformApproximation → AnnihilatedVectorsClosedInvariant → AnnihilationOfSmoothedTranslates → BumpProductPreservesClass → BumpProductPointwiseApproximation → KernelAnnihilationTransfer := by
  intro hslz hno _ hclX hoc hcsV hcjU hrz hapx htrA htrB hclS hapP k _ _ _ _ 𝕜 _ _ _ μ ι _ A f hμ i F v₀ hKM hv₀ hkill v hv g
  obtain ⟨hcf, -, M, -, hLev⟩ := id hv
  obtain ⟨C, hC⟩ := hcf.bdd
  obtain ⟨β, hβ, hap⟩ := hapP k 𝕜 μ ι A f hμ
  obtain ⟨hbd, hlim⟩ := hap v hcf.cont C hC
  have hF : IGc μ F := by simpa using hKM.2 0
  have hj := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding (n := f.n) A i
  have hz : ∀ m, Continuous (archKernelOperatorProd μ A (β m) v) ∧ ∀ g, cJ μ A i F (archKernelOperatorProd μ A (β m) v) g = 0 := by
    intro m
    obtain ⟨v', e, h0, hL, hc⟩ := hclS k 𝕜 μ ι A f M (β m) hμ (hβ m) v hv hLev
    rw [← e]
    refine ⟨v'.continuous, fun g => ?_⟩
    rcases h0 with h0 | h0
    · subst h0; simp [cJ, GeneralLinearIntegral, ex0]
    · exact uc hslz hno hclX hoc hcsV hcjU hrz hapx htrA htrB μ hμ A i F hKM v₀ hv₀ hkill v' h0 hL hc g
  have ht := tendsto_IG_mul μ F hKM.1 hF (fun m x => archKernelOperatorProd μ A (β m) v (g * jA A i x)) (fun x => v (g * jA A i x))
    (fun m => (hz m).1.comp (continuous_const.mul hj)) C (fun m x => hbd m _) (fun x => hlim _)
  have h0 : (fun m => GeneralLinearIntegral μ fun x => F x * archKernelOperatorProd μ A (β m) v (g * jA A i x)) = fun _ => 0 := funext fun m => (hz m).2 g
  rw [h0] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end GeneralLinearForms.Proofs₂.ConvolutionVanishingTransfer
