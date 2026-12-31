import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformInfinitePlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CoefficientFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.GroupIntegralHolomorphic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpaceCutOutByKernels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ClassicalMaassForms

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} (μ : Measure 𝕜)

lemma integrable_group_mul_bounded_continuous {F u : GL (Fin n) 𝕜 → ℂ} (hF : Continuous F) (hI : IGc μ F) (hu : Continuous u) (C : ℝ) (hC : ∀ x, ‖u x‖ ≤ C) :
    IGc μ fun x => F x * u x := by
  refine GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.groupIntegrable_mono μ C (hF.mul hu).measurable (fun y => ?_) hI
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)

lemma glIntegral_add {a b : GL (Fin n) 𝕜 → ℂ} (ha : IGc μ a) (hb : IGc μ b) : GeneralLinearIntegral μ (fun x => a x + b x) = GeneralLinearIntegral μ a + GeneralLinearIntegral μ b := by
  unfold GeneralLinearIntegral
  unfold IGc at ha hb
  rw [← integral_add ha hb]
  refine integral_congr_ae (.of_forall fun X => ?_)
  beta_reduce
  by_cases h : IsUnit (of X)
  · simp only [ex0, dif_pos h]; ring
  · simp only [ex0, dif_neg h]; ring

lemma glIntegral_mul_left (c : ℂ) (a : GL (Fin n) 𝕜 → ℂ) : GeneralLinearIntegral μ (fun x => c * a x) = c * GeneralLinearIntegral μ a := by
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun X => ?_)
  beta_reduce
  by_cases h : IsUnit (of X)
  · simp only [ex0, dif_pos h]; ring
  · simp only [ex0, dif_neg h]; ring

lemma norm_IG_mul_le_of_bounded {F u : GL (Fin n) 𝕜 → ℂ} (hI : IGc μ F) (C : ℝ) (hC : ∀ x, ‖u x‖ ≤ C) :
    ‖GeneralLinearIntegral μ fun x => F x * u x‖ ≤ (∫ X : Mx n 𝕜, ‖ex0 F X / md (of X).det ^ n‖ ∂muM μ n n) * C := by
  unfold GeneralLinearIntegral
  unfold IGc at hI
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hI.norm.mul_const C) (.of_forall fun X => ?_)
  by_cases h : IsUnit (of X)
  · simp only [ex0, dif_pos h]
    rw [norm_div, norm_div, norm_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) (norm_nonneg _)
  · have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
    simp only [ex0, dif_neg h]; simpa using h0

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι]

lemma km0 {F : GL (Fin n) 𝕜 → ℂ} (hF : ArchimedeanModels.IsRapidlyIntegrableKernel μ F) : IGc μ F := by
  have := hF.2 0
  simpa only [pow_zero, Complex.ofReal_one, mul_one] using this

lemma cu (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (w : AdelicBoundedContinuous k n) (g' g : G k n) : Continuous fun x : GL (Fin n) 𝕜 => w (g * jA A i x * g') :=
  w.continuous.comp ((continuous_const.mul (GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i)).mul continuous_const)

def KernelFunctional (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {F : GL (Fin n) 𝕜 → ℂ} (hF : ArchimedeanModels.IsRapidlyIntegrableKernel μ F) (g' g : G k n) : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ where
  toFun w := ArchimedeanModels.cJ μ A i F (fun y => w (y * g')) g
  map_add' w v := by
    unfold ArchimedeanModels.cJ
    rw [← glIntegral_add μ (integrable_group_mul_bounded_continuous μ hF.1 (km0 μ hF) (cu A i w g' g) _ fun x => w.norm_coe_le_norm _)
      (integrable_group_mul_bounded_continuous μ hF.1 (km0 μ hF) (cu A i v g' g) _ fun x => v.norm_coe_le_norm _)]
    congr 1; funext x
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]; ring
  map_smul' c w := by
    unfold ArchimedeanModels.cJ
    rw [RingHom.id_apply, smul_eq_mul, ← glIntegral_mul_left]
    congr 1; funext x
    simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]; ring

lemma continuous_La (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {F : GL (Fin n) 𝕜 → ℂ} (hF : ArchimedeanModels.IsRapidlyIntegrableKernel μ F) (g' g : G k n) : Continuous (KernelFunctional μ A i hF g' g) :=
  AddMonoidHomClass.continuous_of_bound _ _ fun w => norm_IG_mul_le_of_bounded μ (km0 μ hF) _ fun x => w.norm_coe_le_norm _

lemma conv [SigmaFinite μ] (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {F : GL (Fin n) 𝕜 → ℂ} (hF : ArchimedeanModels.IsRapidlyIntegrableKernel μ F) (w w' : AdelicBoundedContinuous k n)
    (h : ∀ g' g, ArchimedeanModels.cJ μ A i F (fun y => w (y * g')) g = 0) (β : G k n → ℂ) (hβ : Continuous β) (hc : HasCompactSupport β)
    (hw : ∀ g, w' g = ∫ y, β y * w (g * y) ∂Measure.haar) (g' g : G k n) : ArchimedeanModels.cJ μ A i F (fun y => w' (y * g')) g = 0 := by
  set lam : Measure (G k n) := (Measure.haar : Measure (G k n)).restrict (tsupport β) with hl
  have : IsFiniteMeasure lam := ⟨by rw [hl, Measure.restrict_apply_univ]; exact hc.isCompact.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hβ.bounded_above_of_compact_support hc
  have e : ∀ x, w' x = ∫ y, β y * w (x * y) ∂lam := by
    intro x
    rw [hw, hl, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hV : Continuous fun p : G k n × GL (Fin n) 𝕜 => β p.1 * w (g * jA A i p.2 * g' * p.1) :=
    (hβ.comp continuous_fst).mul (w.continuous.comp ((((continuous_const.mul
      ((GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding A i).comp continuous_snd)).mul continuous_const)).mul continuous_fst))
  have := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.fubini_bounded_coefficient μ lam F hF.1 (km0 μ hF) _ hV (C * ‖w‖) fun p => by
    rw [norm_mul]
    exact mul_le_mul (hC _) (w.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hC 1))
  unfold ArchimedeanModels.cJ
  simp only [e]
  rw [this]
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
  beta_reduce
  have h1 := h (g' * y) g
  unfold ArchimedeanModels.cJ at h1
  have e2 : (fun x => F x * (β y * w (g * jA A i x * g' * y))) = fun x => β y * (F x * w (g * jA A i x * (g' * y))) := by
    funext x; rw [mul_assoc (g * jA A i x)]; ring
  rw [e2, glIntegral_mul_left, h1, mul_zero]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_vol → SmoothVectors₃.AllRightTranslationProperties → AnnihilatedVectorsGoodSpace := by
  intro _ _ _ _ _ k _ _ _ 𝕜 _ _ _ μ ι _ A n i 𝓕 hμ h𝓕
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : SigmaFinite μ := inferInstance
  have key : ∀ w : AdelicBoundedContinuous k n, KernelsAnnihilateTranslates μ A i 𝓕 w ↔ ∀ F (hF : F ∈ 𝓕) g' g, KernelFunctional μ A i (h𝓕 F hF) g' g w = 0 := fun w => Iff.rfl
  refine ⟨⨅ (F) (hF : F ∈ 𝓕) (g') (g), LinearMap.ker (KernelFunctional μ A i (h𝓕 F hF) g' g), ?_, fun w => ?_⟩
  swap
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, key]
  have mem : ∀ w : AdelicBoundedContinuous k n, w ∈ (⨅ (F) (hF : F ∈ 𝓕) (g') (g), LinearMap.ker (KernelFunctional μ A i (h𝓕 F hF) g' g)) ↔ KernelsAnnihilateTranslates μ A i 𝓕 w := fun w => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, key]
  refine ⟨?_, fun w hw y => ?_, fun w hw β hβ hc w' hw' => ?_⟩
  · simp only [Submodule.coe_iInf]
    refine isClosed_iInter fun F => isClosed_iInter fun hF => isClosed_iInter fun g' => isClosed_iInter fun g => ?_
    exact isClosed_eq (continuous_La μ A i (h𝓕 F hF) g' g) continuous_const
  · rw [mem] at hw ⊢
    intro F hF g' g
    have := hw F hF (g' * y) g
    have e : (fun z => (RankinSelbergDefinitions.RightTranslationOperator₂ y w) (z * g')) = fun z => w (z * (g' * y)) := by
      funext z; rw [← mul_assoc]; rfl
    rw [e]; exact this
  · rw [mem] at hw ⊢
    intro F hF g' g
    exact conv μ A i (h𝓕 F hF) w w' (hw F hF) β hβ hc hw' g' g

end GeneralLinearForms.Proofs₂.SpaceCutOutByKernels
