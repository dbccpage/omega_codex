import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.DifferentiationUnderIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_der
open GeneralLinearForms.RankinSelbergDefinitions hiding IsSmoothVector₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.ArchimedeanBounds_res GeneralLinearForms.Proofs₂.CapelliProducts GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

def ck (α : GL (Fin n) 𝕜 → ℂ) (x : GL (Fin n) 𝕜) : ℂ := α x⁻¹
theorem ck_ck_eq_self (α : GL (Fin n) 𝕜 → ℂ) : ck (ck α) = α := funext fun x => congrArg α (inv_inv x)
theorem compactSupportClass_transform {α : GL (Fin n) 𝕜 → ℂ} (h : IsContinuousCompactSupport₅ α) : IsContinuousCompactSupport₅ (ck α) := ⟨h.1.comp continuous_inv, h.2.comp_homeomorph (Homeomorph.inv _)⟩
theorem tst_ck_of_tst {α : GL (Fin n) 𝕜 → ℂ} (h : IsTestFunction₂ α) : IsTestFunction₂ (ck α) := ⟨compactSupportClass_transform h.1, smooth_comp_inv₂ h.2⟩
theorem compactSupport_rightTranslate {α : GL (Fin n) 𝕜 → ℂ} (h : IsContinuousCompactSupport₅ α) (x : GL (Fin n) 𝕜) : IsContinuousCompactSupport₅ fun y => α (y * x) :=
  ⟨h.1.comp (continuous_mul_const x), h.2.comp_homeomorph (Homeomorph.mulRight x)⟩
theorem tst_comp_mul_right {α : GL (Fin n) 𝕜 → ℂ} (h : IsTestFunction₂ α) (x : GL (Fin n) 𝕜) : IsTestFunction₂ fun y => α (y * x) := ⟨compactSupport_rightTranslate h.1 x, smoothGL_mul_right h.2 x⟩
theorem sm_const_mul_comp_mul_left {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (c : ℂ) (y : GL (Fin n) 𝕜) : Sm fun z => c * f (y * z) := smooth_mul₂ (CapelliDeterminantFormula.smoothGL_const c) (smoothGL_mul_left hf y)

variable {T : (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ} {ν : Measure (GL (Fin n) 𝕜)}

theorem IsWordDifferentialOperator.lt (h : IsWordDifferentialOperator T) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (c : ℂ) (y g : GL (Fin n) 𝕜) : T (fun z => c * f (y * z)) g = c * T f (y * g) := by
  obtain ⟨S, q, h⟩ := h
  rw [h _ (sm_const_mul_comp_mul_left hf c y), h _ hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [wdk_const_mul_comp_mul_left]; ring

theorem IsWordDifferentialOperator.off (h : IsWordDifferentialOperator T) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) {S : Set (GL (Fin n) 𝕜)} (hS : IsClosed S) (h0 : ∀ g ∉ S, f g = 0) : ∀ g ∉ S, T f g = 0 := by
  obtain ⟨s, q, h⟩ := h
  intro g hg
  rw [h _ hf]
  exact Finset.sum_eq_zero fun w _ => by rw [wdk_eq_zero_of_notMem_closed hS h0 w g hg, mul_zero]

theorem IsWordDifferentialOperator.sm (h : IsWordDifferentialOperator T) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) : Sm (T f) := by
  obtain ⟨s, q, h⟩ := h
  have : T f = ∑ w ∈ s, q w • wordDerivative w f := funext fun g => by rw [h _ hf, Finset.sum_apply]; rfl
  rw [this]
  exact (V 𝕜 n).sum_mem fun w _ => (V 𝕜 n).smul_mem _ (smooth_wordDerivative hf w)

theorem IsWordDifferentialOperator.testElement (h : IsWordDifferentialOperator T) {f : GL (Fin n) 𝕜 → ℂ} (hf : IsTestFunction₂ f) : IsTestFunction₂ (T f) :=
  ⟨⟨continuous_of_smoothGL (h.sm hf.2), HasCompactSupport.intro hf.1.2 (h.off hf.2 (isClosed_tsupport f) fun _ => image_eq_zero_of_notMem_tsupport)⟩, h.sm hf.2⟩

theorem IsWordDifferentialOperator.jc (h : IsWordDifferentialOperator T) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) : Continuous fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => T (fun y => f (y * p.1)) p.2 := by
  obtain ⟨s, q, h⟩ := h
  simp only [h _ (smoothGL_mul_right hf _)]
  exact continuous_finsetSum _ fun w _ => continuous_const.mul (ArchimedeanBounds_der.jc hf w)

theorem convolution_eq_integral_inv_mul (hν : IsBiInvariantHaarMeasure ν) (γ w : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) : cj ν (J 𝕜 n) (ck γ) w g = ∫ z, w z * γ (z⁻¹ * g) ∂ν := by
  have := borel₂ (𝕜 := 𝕜) (n := n)
  have := hν.1
  rw [← integral_mul_left_eq_self _ g]
  simp [AdaptedFunctions.cj, ck, mul_comm]

theorem smooth_convolution_and_operator_comm (hd : ArchimedeanRankinSelberg.LieDerivativeUnderIntegral) (hν : IsBiInvariantHaarMeasure ν) {γ w : GL (Fin n) 𝕜 → ℂ} (hγ : IsTestFunction₂ γ) (hw : Continuous w) :
    Sm (cj ν (J 𝕜 n) (ck γ) w) ∧ ∀ T, IsWordDifferentialOperator T → T (cj ν (J 𝕜 n) (ck γ) w) = cj ν (J 𝕜 n) (ck (T γ)) w := by
  have := hν.1
  obtain ⟨h1, h2⟩ := auxiliary_property_holds hd ν (fun z g => w z * γ (z⁻¹ * g)) (fun z => sm_const_mul_comp_mul_left hγ.2 _ _) (fun L => by
    simp only [wdk_const_mul_comp_mul_left]
    exact (hw.comp continuous_fst).mul ((continuous_of_smoothGL (smooth_wordDerivative hγ.2 L)).comp (continuous_fst.inv.mul continuous_snd))) (fun Ω hΩ =>
    ⟨_, (hΩ.prod hγ.1.2).image (continuous_fst.mul continuous_snd.inv), fun L g hg z hz => by
      rw [wdk_const_mul_comp_mul_left]
      exact mul_eq_zero_of_right _ (wdk_eq_zero_of_notMem_closed (isClosed_tsupport γ) (fun _ => image_eq_zero_of_notMem_tsupport) L _ fun hs =>
        hz ⟨(g, z⁻¹ * g), ⟨hg, hs⟩, by simp⟩)⟩)
  rw [funext (convolution_eq_integral_inv_mul hν γ w)]
  refine ⟨h1, fun T hT => funext fun g => ?_⟩
  rw [h2 T hT, convolution_eq_integral_inv_mul hν]
  simp only [hT.lt hγ.2]

theorem operator_convolution_eq_integral (hd : ArchimedeanRankinSelberg.LieDerivativeUnderIntegral) (hν : IsBiInvariantHaarMeasure ν) {α f : GL (Fin n) 𝕜 → ℂ} (hα : IsContinuousCompactSupport₅ α) (hf : Sm f) (hT : IsWordDifferentialOperator T) (g : GL (Fin n) 𝕜) :
    T (cj ν (J 𝕜 n) α f) g = ∫ z, α z * T (fun y => f (y * z)) g ∂ν := by
  have := hν.1
  have e : ∀ L z, wordDerivative L (fun g => α z * f (g * z)) = fun g => α z * wordDerivative L (fun y => f (y * z)) g := fun L z => by
    simpa using wdk_const_mul_comp_mul_left L (α z) (fun y => f (y * z)) 1
  have e2 : ∀ z, T (fun g => α z * f (g * z)) g = α z * T (fun y => f (y * z)) g := fun z => by
    simpa using hT.lt (smoothGL_mul_right hf z) (α z) 1 g
  have := (auxiliary_property_holds hd ν (fun z g => α z * f (g * z)) (fun z => smooth_mul₂ (CapelliDeterminantFormula.smoothGL_const _) (smoothGL_mul_right hf z)) (fun L => by
    simp only [e]
    exact (hα.1.comp continuous_fst).mul (jc hf L)) (fun Ω _ => ⟨_, hα.2, fun L g _ z hz => by
      rw [e, image_eq_zero_of_notMem_tsupport hz]; exact zero_mul _⟩)).2 T hT g
  simp only [e2] at this
  exact this

theorem main : ArchimedeanRankinSelberg.LieDerivativeUnderIntegral → ArchimedeanBounds.St_der := by
  intro hd 𝕜 _ n ν α hν hα
  have := hν.1
  have := borel₂ (𝕜 := 𝕜) (n := n)
  have hγ := tst_ck_of_tst hα
  refine ⟨fun w hw => by simpa only [ck_ck_eq_self] using (smooth_convolution_and_operator_comm hd hν hγ hw).1, fun L Ω hΩ => ?_⟩
  have hT := dop_wd_list (𝕜 := 𝕜) L
  set K := (fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => p.1 * p.2⁻¹) '' Ω ×ˢ tsupport (ck α)
  have hK : IsCompact K := (hΩ.prod hγ.1.2).image (continuous_fst.mul continuous_snd.inv)
  obtain ⟨M, hM⟩ := (hΩ.prod hK).exists_bound_of_continuousOn ((hT.jc hγ.2).comp (continuous_fst.prodMk continuous_snd.inv)).continuousOn
  refine ⟨ν.real K * M, K, hK, fun w g B hw hB x hx => ?_⟩
  have e : (fun y => cj ν (J 𝕜 n) α w (y * x)) = cj ν (J 𝕜 n) (ck fun y => ck α (y * x)) w := by
    funext y
    rw [convolution_eq_integral_inv_mul hν, ← ck_ck_eq_self α, convolution_eq_integral_inv_mul hν, ck_ck_eq_self]
    simp only [mul_assoc]
  rw [e, (smooth_convolution_and_operator_comm hd hν (tst_comp_mul_right hγ x) hw).2 _ hT]
  refine (norm_integral_le_of_norm_le (g := K.indicator fun _ => M * B)
    ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne enorm_ne_top)) (Eventually.of_forall fun z => ?_)).trans ?_
  · by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, norm_mul]
      have := hM (x, z) ⟨hx, hz⟩
      exact mul_le_mul this (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans this)
    · rw [indicator_of_notMem hz, ck, hT.off (smoothGL_mul_right hγ.2 x) ((isClosed_tsupport (ck α)).preimage (continuous_mul_const x))
        (fun _ h => image_eq_zero_of_notMem_tsupport h) _ fun hs => hz ⟨(x, z⁻¹ * x), ⟨hx, hs⟩, by simp⟩, zero_mul, norm_zero]
  · rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_assoc]

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_der
