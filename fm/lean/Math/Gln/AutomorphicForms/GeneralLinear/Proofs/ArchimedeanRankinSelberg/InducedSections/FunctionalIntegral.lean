import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.TranslateBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : JacquetFunctionals.St_k1 → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.St_k2 → JacquetFunctionals.SmoothNormPolynomialGrowth → JacquetFunctionals.SmoothNormTranslationLipschitz → LieDerivativeUnderIntegral → St_lint := by
  intro _ k1d k2 k3 k4 auxiliary_property_holds 𝕜 _ n L l ⟨N, C, hl⟩ X _ α ξ κ hξ hκ hint f hf
  have := gl_sc 𝕜 n
  have hnorm : ∀ (r : ℕ) x, ‖κ x * (sz (ξ x) : ℂ) ^ r‖ = ‖κ x‖ * sz (ξ x) ^ r := fun r x => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (one_sz _))]
  have hF : ∀ x, (fun g => κ x * f (g * ξ x)) = (κ x • Tr k1d L f hf (ξ x)).1 := fun x => rfl
  have hw : ∀ x w g, wordDerivative w (fun g => κ x * f (g * ξ x)) g = κ x * wordDerivative w (Tr k1d L f hf (ξ x)).1 g := fun x w g => by
    rw [hF]
    show wordDerivative w (κ x • (Tr k1d L f hf (ξ x)).1) g = _
    rw [JacquetTaylorDividedDifference.wordDeriv_smul]; rfl
  have H := auxiliary_property_holds 𝕜 n X α (fun x g => κ x * f (g * ξ x)) (fun x => by rw [hF]; exact (κ x • Tr k1d L f hf (ξ x)).2.1)
    (fun w g => by
      simp only [hw]
      exact hκ.mul ((pt_cont k1d k2 k3 k4 auxiliary_property_holds L f hf w g).measurable.comp hξ).aestronglyMeasurable)
    (fun w C => by
      obtain ⟨K, r, hK⟩ := pt_bd k1d k3 L f hf w C
      refine ⟨fun x => ‖κ x * (sz (ξ x) : ℂ) ^ r‖ * K, (hint r).norm.mul_const K, fun x g hg => ?_⟩
      show _ ≤ ‖κ x * (sz (ξ x) : ℂ) ^ r‖ * K
      rw [hw, norm_mul, hnorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK _ g hg) (norm_nonneg _))
  have hΦ : (fun g => ∫ x, κ x * f (g * ξ x) ∂α) ∈ NormalisedPrincipalSeries L := ⟨H.1, fun y t g hy => by
    simp only [mul_assoc (y * dg t), hf.2 y t _ hy, mul_left_comm (κ _)]
    rw [integral_const_mul]⟩
  refine ⟨hΦ, ?_⟩
  obtain ⟨K, r, hK⟩ := tr_bd k1d k3 L f hf N
  have hi : Integrable (fun x => κ x • io k1d k3 auxiliary_property_holds L N (Tr k1d L f hf (ξ x))) α := by
    refine Integrable.mono' ((hint r).norm.mul_const K) (hκ.smul (stronglyMeasurable_continuous_comp _ (J_cont k1d k3 k4 auxiliary_property_holds L f hf N) ξ hξ).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    show _ ≤ ‖κ x * (sz (ξ x) : ℂ) ^ r‖ * K
    rw [norm_smul, hnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_io_le k1d k3 auxiliary_property_holds L N _ _ (nonneg_of_seminormBound (hK _)) (hK _)) (norm_nonneg _)
  exact pass α (io k1d k3 auxiliary_property_holds L N) (l ∘ₗ (InducedSectionSubmodule k1d 𝕜 n L).subtype) C (fun v => hl v.1 v.2 _ (seminormBound_norm_io k1d k3 auxiliary_property_holds L N v))
    (fun x => Tr k1d L f hf (ξ x)) κ ⟨_, hΦ⟩ hi (by
      ext p
      rw [derivativeEmbedding_apply]
      have h1 := (BoundedContinuousFunction.evalCLM ℂ p).integral_comp_comm hi
      rw [BoundedContinuousFunction.evalCLM_apply] at h1
      rw [← h1]
      show wordDerivative p.1.1 (fun g => ∫ x, κ x * f (g * ξ x) ∂α) p.1.2 = _
      rw [H.2]
      simp only [hw]; rfl)

end GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral
