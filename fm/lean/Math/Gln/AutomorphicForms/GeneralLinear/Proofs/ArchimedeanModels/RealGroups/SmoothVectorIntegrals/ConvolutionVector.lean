import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.WeightedMeasure

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupIntegrable_mono extendByZero_of_isUnit extendByZero_eq_zero_of_not_isUnit₂ groupNorm_ge_one Bn_bn_self groupNorm_continuous)
open GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula (L L_apply)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (A : UniformInfinitePlaces k 𝕜 ι) (i : ι)

theorem cw_mul_bn_pow (F : GL (Fin n) 𝕜 → ℂ) (r : ℕ) (h : GL (Fin n) 𝕜) : cw (fun x => F x * (bn x ^ r : ℝ)) h = cw F h * (bn h ^ r : ℝ) := by
  unfold cw; ring

theorem int_y {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (y : GL (Fin n) 𝕜 → W) (hy : Continuous y) (K : ℝ) (r : ℕ)
    (hb : ∀ h, ‖y h‖ ≤ K * bn h ^ r) : Integrable (fun h => cw F h • y h) (lam μ) := by
  refine (((IGc_iff_integrable_cw μ _).1 (hF.2 r)).norm.const_mul K).mono' ((continuous_weighted hF.1).smul hy).aestronglyMeasurable (Eventually.of_forall fun h => ?_)
  have h0 : 0 ≤ bn h := by linarith [groupNorm_ge_one h]
  rw [cw_mul_bn_pow, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 r)]
  calc _ ≤ ‖cw F h‖ * (K * bn h ^ r) := mul_le_mul_of_nonneg_left (hb h) (norm_nonneg _)
    _ = _ := by ring

theorem Ri_eq_Rt_jE (h : GL (Fin n) 𝕜) (v : AdelicBoundedContinuous k n) : RepresentationAtInfinitePlace A i h v = RankinSelbergDefinitions.RightTranslationOperator₂ (jE (A.infinitePlaceEmbedding₃ i h)) v := rfl

theorem orb_u (v : AdelicBoundedContinuous k n) (u : GL (Fin n) (RankinSelbergDefinitions.EE k)) : RankinSelbergDefinitions.orb v u.val = RankinSelbergDefinitions.RightTranslationOperator₂ (jE u) v := by
  unfold RankinSelbergDefinitions.orb
  rw [dif_pos u.isUnit, IsUnit.unit_of_val_units]

theorem rightTranslate_mul₁₁ (y y' : G k n) (v : AdelicBoundedContinuous k n) : RankinSelbergDefinitions.RightTranslationOperator₂ (y * y') v = RankinSelbergDefinitions.RightTranslationOperator₂ y (RankinSelbergDefinitions.RightTranslationOperator₂ y' v) := by
  ext g; simp [RankinSelbergDefinitions.RightTranslationOperator₂, mul_assoc]

theorem norm_rightTranslate_le₃ (y : G k n) (v : AdelicBoundedContinuous k n) : ‖RankinSelbergDefinitions.RightTranslationOperator₂ y v‖ ≤ ‖v‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun g => ?_
  exact v.norm_coe_le_norm (g * y)

theorem orb_eqv (v : AdelicBoundedContinuous k n) (hv : IsSmoothVector₃ v) : Eqv (RankinSelbergDefinitions.orb v) := by
  refine ⟨hv, fun a => (RankinSelbergDefinitions.RightTranslationOperator₂ (jE a)).restrictScalars ℝ, 0, fun a => ?_, fun a b => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun φ => ?_
    simpa using norm_rightTranslate_le₃ (jE a) φ
  · rw [orb_u, orb_u, map_mul, rightTranslate_mul₁₁]; rfl

def TT (F : GL (Fin n) 𝕜 → ℂ) (h : GL (Fin n) 𝕜) : AdelicBoundedContinuous k n →L[ℝ] AdelicBoundedContinuous k n := cw F h • ContinuousLinearMap.id ℝ (AdelicBoundedContinuous k n)

theorem TT_cont {F : GL (Fin n) 𝕜 → ℂ} (hF : Continuous F) : Continuous (TT F : GL (Fin n) 𝕜 → AdelicBoundedContinuous k n →L[ℝ] AdelicBoundedContinuous k n) :=
  (continuous_weighted hF).smul continuous_const

theorem TT_norm (F : GL (Fin n) 𝕜 → ℂ) (h : GL (Fin n) 𝕜) : ‖(TT F h : AdelicBoundedContinuous k n →L[ℝ] AdelicBoundedContinuous k n)‖ ≤ ‖cw F h‖ * (WeightBoundConstant (n := n) A * bn h) ^ 0 := by
  unfold TT
  rw [norm_smul, pow_zero]
  exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)

def U0 (F : GL (Fin n) 𝕜 → ℂ) (v : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n := ∫ h, cw F h • RepresentationAtInfinitePlace A i h v ∂lam μ

theorem continuous_Ri_apply (v : AdelicBoundedContinuous k n) (hc : Continuous (fun x : GL (Fin n) (RankinSelbergDefinitions.EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v)) : Continuous fun h => RepresentationAtInfinitePlace A i h v :=
  hc.comp (continuous_archPlaceEmbedding A i)

theorem U0_int {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (v : AdelicBoundedContinuous k n) (hc : Continuous (fun x : GL (Fin n) (RankinSelbergDefinitions.EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v)) :
    Integrable (fun h => cw F h • RepresentationAtInfinitePlace A i h v) (lam μ) :=
  int_y μ hF _ (continuous_Ri_apply A i v hc) ‖v‖ 0 (fun h => by rw [pow_zero, mul_one]; exact norm_rightTranslate_le₃ _ v)

theorem smooth_convolutionVector {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (v : AdelicBoundedContinuous k n) (hc : Continuous (fun x : GL (Fin n) (RankinSelbergDefinitions.EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v)) (hv : IsSmoothVector₃ v) : IsSmoothVector₃ (U0 μ A i F v) := by
  have h1 := smooth (dat μ A i hF) (orb_eqv v hv) (TT_cont hF.1) (TT_norm A F)
  refine h1.congr ?_
  rintro _ ⟨u, rfl⟩
  rw [orb_u, U0, ← ContinuousLinearMap.integral_comp_comm _ (U0_int μ A i hF v hc)]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  show RankinSelbergDefinitions.RightTranslationOperator₂ (jE u) (cw F h • RepresentationAtInfinitePlace A i h v) = cw F h • RankinSelbergDefinitions.orb v (u.val * (A.infinitePlaceEmbedding₃ i h).val)
  rw [← Units.val_mul, orb_u, map_mul, rightTranslate_mul₁₁, map_smul, Ri_eq_Rt_jE]

theorem U0_apply {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (v : AdelicBoundedContinuous k n) (hc : Continuous (fun x : GL (Fin n) (RankinSelbergDefinitions.EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v)) :
    (U0 μ A i F v : G k n → ℂ) = cJ μ A i F v := by
  funext g
  have h1 := (BoundedContinuousFunction.evalCLM ℂ g).integral_comp_comm (U0_int μ A i hF v hc)
  unfold cJ
  rw [tr_int]
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · rfl
  · refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    show cw F h * v (g * jA A i h) = _
    unfold cw; ring

end GeneralLinearForms.Proofs₂.SmoothVectorIntegrals
