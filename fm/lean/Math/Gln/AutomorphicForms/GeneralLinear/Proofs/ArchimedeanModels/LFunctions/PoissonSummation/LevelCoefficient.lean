import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ArchimedeanFactors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.ZetaIntegral

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelMatrixCoefficient
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SpinorDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem matrix_coeff_eq_inner_translate [AdeleTopologyProperties k] (φ ψ : G k n → ℂ) (y : G k n) : TranslatedInnerProduct φ ψ y = GodementJacquet.ip (fun g => φ (g * y)) ψ := by
  unfold TranslatedInnerProduct per GodementJacquet.ip mu0
  simp

theorem matrix_coeff_eq_inner_infinite_part [TrivialFieldCondition k] [AdeleTopologyProperties k] (hpj : ElementAtInfinityEqProductOfParts) (C : AdelicAnalysis.AdelicGLComponentProperties k n) (A : UniformInfinitePlaces k 𝕜 ι) {M : (Ad k)ˣ} {φ : G k n → ℂ} (hL : Lev Set.univ M φ)
    {y : G k n} (hy : y ∈ LocalZetaFunction.AdelicPrincipalCongruenceSet n M) : TranslatedInnerProduct φ φ y = GodementJacquet.ip (fun g => φ (g * pj A fun i => gA A i y)) φ := by
  rw [matrix_coeff_eq_inner_translate]
  congr 1
  funext g
  have h1 : Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y) := by
    have := GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral.setOf_near_finitePart_eq C M
    rw [← this] at hy
    exact hy
  have h2 : (pj A fun i => gA A i y) = jE (glInfiniteComponent y) := (hpj k 𝕜 ι A n (glInfiniteComponent y)).symm
  rw [h2, ← hL _ (g * jE (glInfiniteComponent y)) h1, mul_assoc, mul_inv_cancel_left]

instance firstCountableTopology_generalLinear : FirstCountableTopology (GL (Fin n) 𝕜) := by
  have h1 : FirstCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := (inferInstance : FirstCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : FirstCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.firstCountableTopology

theorem continuous_inner_translate [AdeleTopologyProperties k] (hs : ConverseTheoremPreliminaries.SliceMeasureIntegration) (hn : 0 < n) (A : UniformInfinitePlaces k 𝕜 ι) (φ ψ : AdelicBoundedContinuous k n) :
    Continuous fun x : ι → GL (Fin n) 𝕜 => GodementJacquet.ip (fun g => φ (g * pj A x)) ψ := by
  have := (hs k n hn).1
  unfold GodementJacquet.ip
  refine continuous_of_dominated (bound := fun _ => ‖φ‖ * ‖ψ‖) (fun x => ?_) (fun x => ?_) (integrable_const _) ?_
  · have hc : Continuous fun g : G k n => φ (g * pj A x) * conj (ψ g) :=
      (φ.continuous.comp (continuous_mul_const _)).mul (continuous_star.comp ψ.continuous)
    exact hc.aestronglyMeasurable
  · refine Eventually.of_forall fun g => ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (φ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  · refine Eventually.of_forall fun g => ?_
    exact (φ.continuous.comp (continuous_const.mul (GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_prod_place_embedding A))).mul continuous_const

end GeneralLinearForms.Proofs₂.LevelMatrixCoefficient
