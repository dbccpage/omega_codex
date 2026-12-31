import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.WeightedMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.NeighbourhoodMeasure

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealClassPreservation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (vl measurableEmbedding_vl lam cw tr_int IGc_iff_integrable_cw continuous_weighted continuous_archPlaceEmbedding)

section pure
variable {H X : Type} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
  [TopologicalSpace X] (l : Measure H) {c : H → ℂ} (hc : Integrable c l)
include hc

theorem int_par {K : H → ℂ} (hK : Continuous K) {C : ℝ} (hC : ∀ h, ‖K h‖ ≤ C) : Integrable (fun h => c h * K h) l := by
  refine Integrable.mono' (hc.norm.mul_const C) (hc.aestronglyMeasurable.mul hK.aestronglyMeasurable) (Eventually.of_forall fun h => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC h) (norm_nonneg _)

theorem bd_par {K : H → ℂ} {C : ℝ} (hC : ∀ h, ‖K h‖ ≤ C) : ‖∫ h, c h * K h ∂l‖ ≤ (∫ h, ‖c h‖ ∂l) * C := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hc.norm.mul_const C) (Eventually.of_forall fun h => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC h) (norm_nonneg _)

theorem cont_par [FirstCountableTopology X] {K : X → H → ℂ} (hK : Continuous K.uncurry) {C : ℝ} (hC : ∀ x h, ‖K x h‖ ≤ C) :
    Continuous fun x => ∫ h, c h * K x h ∂l := by
  refine continuous_of_dominated (bound := fun h => ‖c h‖ * C) (fun x => ?_) (fun x => Eventually.of_forall fun h => ?_)
    (hc.norm.mul_const C) (Eventually.of_forall fun h => ?_)
  · exact hc.aestronglyMeasurable.mul (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x h) (norm_nonneg _)
  · exact continuous_const.mul (hK.comp (continuous_id.prodMk continuous_const))

theorem swap_par [SFinite l] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasure ν]
    {K : X → H → ℂ} (hK : Continuous K.uncurry) {C : ℝ} (hC : ∀ x h, ‖K x h‖ ≤ C) :
    ∫ x, ∫ h, c h * K x h ∂l ∂ν = ∫ h, c h * ∫ x, K x h ∂ν ∂l := by
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    exact integral_const_mul _ _
  · refine Integrable.mono' (g := fun p : X × H => ‖c p.2‖ * C) ((hc.norm.mul_const C).comp_snd ν) ?_ (Eventually.of_forall fun p => ?_)
    · exact hc.aestronglyMeasurable.comp_snd.mul hK.aestronglyMeasurable
    · show ‖c p.2 * K p.1 p.2‖ ≤ _
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)
end pure

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem sigmaFinite_groupMeasure₂ [μ.IsAddHaarMeasure] : SigmaFinite (lam μ : Measure (GL (Fin n) 𝕜)) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have s1 : SigmaFinite μ := inferInstance
  have s2 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have i1 : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  refine SigmaFinite.of_map _ (measurableEmbedding_vl (n := n) (𝕜 := 𝕜)).measurable.aemeasurable ?_
  rw [GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam, measurableEmbedding_vl.map_comap]; infer_instance

theorem placeConvolution_eq_integral_groupMeasure (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (F : GL (Fin n) 𝕜 → ℂ) (w : G k n → ℂ) (g : G k n) :
    cJ μ A i F w g = ∫ h, cw F h * w (g * jA A i h) ∂lam μ := by
  unfold cJ; rw [tr_int]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only [cw]; ring

theorem archEmbedding_continuous (hc : AdelicAnalysis.AdelicGLComponentProperties k n) (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (jA A i : GL (Fin n) 𝕜 → G k n) :=
  hc.cont.2.1.comp (continuous_archPlaceEmbedding A i)

end GeneralLinearForms.Proofs₂.RealClassPreservation
