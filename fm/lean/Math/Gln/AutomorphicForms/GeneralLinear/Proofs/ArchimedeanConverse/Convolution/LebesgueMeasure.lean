import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Decay.Convolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.TranslationStability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.WeightedMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.PlaceSplitting

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionAtOnePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (tr_int IGc_iff_integrable_cw continuous_weighted continuous_archPlaceEmbedding be_jI_le WeightBoundConstant vl measurableEmbedding_vl be)
open GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces (norm_apply_mul_archimedean_le lint intg)
open GeneralLinearForms.Proofs₂.WeightedL1Norm (matrixSize_continuous zero_le_matrixSize)

variable {k : Type} [Field k] [NumberField k] {n : ℕ} (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ)

def nuT : Measure (GL (Fin n) (EE k)) := (SmoothVectorIntegrals.lam (n := n) (volume : Measure ℝ)).map (A.infinitePlaceEmbedding₃ τ)
def ka (κ₁ : GL (Fin n) ℝ → ℂ) (x : GL (Fin n) (EE k)) : ℂ := SmoothVectorIntegrals.cw κ₁ (A.gI τ x)

theorem weighted_kernel_mul (f κ₁ : GL (Fin n) ℝ → ℂ) (h) : SmoothVectorIntegrals.cw (fun x => f x * κ₁ x) h = f h * SmoothVectorIntegrals.cw κ₁ h := by
  unfold SmoothVectorIntegrals.cw; rw [mul_div_assoc]

theorem measurable_cw {κ₁ : GL (Fin n) ℝ → ℂ} (hκ : Measurable κ₁) : Measurable (SmoothVectorIntegrals.cw κ₁) := by
  have : SmoothVectorIntegrals.cw κ₁ = fun h => κ₁ h * SmoothVectorIntegrals.cw (fun _ => 1) h := by funext h; rw [← weighted_kernel_mul]; simp
  rw [this]; exact hκ.mul (continuous_weighted continuous_const).measurable

theorem measurable_ka {κ₁ : GL (Fin n) ℝ → ℂ} (hκ : Measurable κ₁) : Measurable (ka A τ κ₁) :=
  (measurable_cw hκ).comp (GeneralLinearForms.Proofs₂.AdelicArchimedeanComparison.continuous_placeProjection₂ A τ).measurable

theorem gj (h : GL (Fin n) ℝ) : A.gI τ (A.infinitePlaceEmbedding₃ τ h) = h := by rw [GeneralLinearForms.Proofs₂.FactorizationKernelMean.realComponent_realEmbed]; simp

theorem ka_jI_eq_cw (κ₁ : GL (Fin n) ℝ → ℂ) (h) : ka A τ κ₁ (A.infinitePlaceEmbedding₃ τ h) = SmoothVectorIntegrals.cw κ₁ h := by unfold ka; rw [gj]

theorem archConvolution_eq_placeConvolution (hc : St_cmp) {κ₁ : GL (Fin n) ℝ → ℂ} (hκ : Measurable κ₁) {F : G k n → ℂ} (hF : Continuous F) :
    cvE (nuT A τ) (ka A τ κ₁) F = ArchimedeanConverse.cJ A τ κ₁ F := by
  funext g
  unfold cvE nuT ArchimedeanConverse.cJ
  have hm : Measurable fun x : GL (Fin n) (EE k) => F (g * jE x) * ka A τ κ₁ x :=
    (hF.comp (continuous_const.mul (hc k n).cont.2.1)).measurable.mul (measurable_ka A τ hκ)
  rw [tr_int, integral_map (continuous_archPlaceEmbedding A τ).aemeasurable hm.aestronglyMeasurable]
  congr 1; funext h
  rw [ka_jI_eq_cw, weighted_kernel_mul]; rfl

theorem norm_realEmbed_le (h : GL (Fin n) ℝ) : nm (A.infinitePlaceEmbedding₃ τ h) ≤ WeightBoundConstant (n := n) A * bn h := by
  refine le_trans ?_ (be_jI_le A τ h)
  unfold nm be
  have : (A.infinitePlaceEmbedding₃ τ h).inv = ((A.infinitePlaceEmbedding₃ τ h)⁻¹ : GL (Fin n) (EE k)).val := rfl
  rw [this]; linarith

theorem fin (r : ℕ) {κ₁ : GL (Fin n) ℝ → ℂ} (hκ : Measurable κ₁) (hI : IGc volume (fun x => κ₁ x * (bn x ^ r : ℝ))) :
    ∫⁻ x, ‖ka A τ κ₁ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂nuT A τ < ⊤ := by
  unfold nuT
  have hm : Measurable fun x : GL (Fin n) (EE k) => ‖ka A τ κ₁ x‖ₑ * ENNReal.ofReal (nm x ^ r) :=
    (measurable_ka A τ hκ).enorm.mul (ENNReal.measurable_ofReal.comp (matrixSize_continuous.pow r).measurable)
  rw [lintegral_map hm (continuous_archPlaceEmbedding A τ).measurable]
  have hI' := ((IGc_iff_integrable_cw volume _).1 hI).2
  have hb : ∀ h : GL (Fin n) ℝ, ‖ka A τ κ₁ (A.infinitePlaceEmbedding₃ τ h)‖ₑ * ENNReal.ofReal (nm (A.infinitePlaceEmbedding₃ τ h) ^ r) ≤
      ENNReal.ofReal (WeightBoundConstant (n := n) A ^ r) * ‖SmoothVectorIntegrals.cw (fun x => κ₁ x * (bn x ^ r : ℝ)) h‖ₑ := fun h => by
    have e : SmoothVectorIntegrals.cw (fun x => κ₁ x * (bn x ^ r : ℝ)) h = ((bn h ^ r : ℝ) : ℂ) * SmoothVectorIntegrals.cw κ₁ h := by
      rw [← weighted_kernel_mul (fun x => ((bn x ^ r : ℝ) : ℂ)) κ₁ h]; congr 1; funext x; ring
    have hbn : 0 ≤ bn h := le_trans zero_le_one (GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.groupNorm_ge_one h)
    have hC : 0 ≤ WeightBoundConstant (n := n) A ^ r := by
      have h1 := (zero_le_matrixSize (A.infinitePlaceEmbedding₃ τ (1 : GL (Fin n) ℝ))).trans (norm_realEmbed_le A τ 1)
      have h2 : 0 < bn (1 : GL (Fin n) ℝ) := lt_of_lt_of_le one_pos (GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.groupNorm_ge_one 1)
      exact pow_nonneg (nonneg_of_mul_nonneg_left h1 h2) r
    rw [ka_jI_eq_cw, e, enorm_mul, ← ofReal_norm ((bn h ^ r : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hbn r), ← mul_assoc,
      ← ENNReal.ofReal_mul hC, ← mul_pow, mul_comm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_matrixSize _) (norm_realEmbed_le A τ h) r)) _
  refine lt_of_le_of_lt (lintegral_mono hb) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI'

theorem sf : SigmaFinite (nuT (n := n) A τ) := by
  have : SigmaFinite (muM (volume : Measure ℝ) n n) := by unfold muM; infer_instance
  have hm : Measurable fun x : GL (Fin n) (EE k) => (vl (A.gI τ x) : Mx n ℝ) := measurableEmbedding_vl.measurable.comp (GeneralLinearForms.Proofs₂.AdelicArchimedeanComparison.continuous_placeProjection₂ A τ).measurable
  refine ⟨⟨{ set := fun i => (fun x => vl (A.gI τ x)) ⁻¹' spanningSets (muM (volume : Measure ℝ) n n) i, set_mem := fun _ => trivial, finite := fun i => ?_, spanning := ?_ }⟩⟩
  · unfold nuT
    rw [Measure.map_apply (continuous_archPlaceEmbedding A τ).measurable (hm (measurableSet_spanningSets _ i))]
    have e : (A.infinitePlaceEmbedding₃ τ : GL (Fin n) ℝ → _) ⁻¹' ((fun x => vl (A.gI τ x)) ⁻¹' spanningSets (muM (volume : Measure ℝ) n n) i) = vl ⁻¹' spanningSets (muM (volume : Measure ℝ) n n) i := by
      ext h; simp only [Set.mem_preimage, gj]
    rw [e, SmoothVectorIntegrals.lam, measurableEmbedding_vl.comap_apply]
    exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _)) (measure_spanningSets_lt_top _ i)
  · rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]

end GeneralLinearForms.Proofs₂.ConvolutionAtOnePlace
