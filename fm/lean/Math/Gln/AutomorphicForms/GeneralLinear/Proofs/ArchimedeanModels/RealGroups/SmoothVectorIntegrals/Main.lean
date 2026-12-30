import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.OneParameterDerivative

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupIntegrable_mono extendByZero_of_isUnit extendByZero_eq_zero_of_not_isUnit₂ groupNorm_ge_one Bn_bn_self groupNorm_continuous)
open GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula (L L_apply)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)
variable {A : UniformInfinitePlaces k 𝕜 ι} {𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)}

theorem int_b {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (K : ℝ) (r : ℕ) : Integrable (fun h => ‖cw F h‖ * (K * bn h ^ r)) (lam μ) := by
  refine (((IGc_iff_integrable_cw μ _).1 (hF.2 r)).norm.const_mul K).congr (Eventually.of_forall fun h => ?_)
  have h0 : 0 ≤ bn h := by linarith [groupNorm_ge_one h]
  simp only []
  rw [cw_mul_bn_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 r)]
  ring

theorem norm_Ri_le (j : ι) (g : GL (Fin n) 𝕜) (z : AdelicBoundedContinuous k n) : ‖RepresentationAtInfinitePlace A j g z‖ ≤ ‖z‖ := norm_rightTranslate_le₃ _ z

theorem Hy.wi (H : Hy A 𝒱) {F : GL (Fin n) 𝕜 → ℂ} (hF : IsRapidlyIntegrableKernel μ F) (i : ι) (v : AdelicBoundedContinuous k n) (hv : v ∈ 𝒱) (w : PlaceWord ι n) :
    archVectorDerivWord A w (U0 μ A i F v) = ∫ h, cw F h • archVectorDerivWord A w (RepresentationAtInfinitePlace A i h v) ∂lam μ := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w (U0 μ A i F v)) = _
    rw [ih]
    obtain ⟨K, r, hK⟩ := H.yb i v hv (w.length + 1)
    have hi : Integrable (fun h => cw F h • archVectorDerivWord A w (RepresentationAtInfinitePlace A i h v)) (lam μ) := int_y μ hF _ (H.yc i v hv w) K r (hK w (Nat.le_succ _))
    have e : ∀ t : ℝ, RepresentationAtInfinitePlace A p.1 (eu p.2 t) (∫ h, cw F h • archVectorDerivWord A w (RepresentationAtInfinitePlace A i h v) ∂lam μ) = ∫ h, cw F h • RepresentationAtInfinitePlace A p.1 (eu p.2 t) (archVectorDerivWord A w (RepresentationAtInfinitePlace A i h v)) ∂lam μ := fun t => by
      rw [← ContinuousLinearMap.integral_comp_comm _ hi]; simp only [map_smul]
    have hd : HasDerivAt (fun t : ℝ => ∫ h, cw F h • RepresentationAtInfinitePlace A p.1 (eu p.2 t) (archVectorDerivWord A w (RepresentationAtInfinitePlace A i h v)) ∂lam μ)
        (∫ h, cw F h • RepresentationAtInfinitePlace A p.1 (eu p.2 0) (archVectorDerivWord A (p :: w) (RepresentationAtInfinitePlace A i h v)) ∂lam μ) 0 := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := lam μ) (s := Set.univ) (x₀ := (0 : ℝ))
        (F := fun t h => cw F h • RepresentationAtInfinitePlace A p.1 (eu p.2 t) (archVectorDerivWord A w (RepresentationAtInfinitePlace A i h v)))
        (F' := fun t h => cw F h • RepresentationAtInfinitePlace A p.1 (eu p.2 t) (archVectorDerivWord A (p :: w) (RepresentationAtInfinitePlace A i h v)))
        (bound := fun h => ‖cw F h‖ * (K * bn h ^ r)) Filter.univ_mem ?_ ?_ ?_ ?_ (int_b μ hF K r) ?_).2
      · exact Eventually.of_forall fun t => ((continuous_weighted hF.1).smul ((RepresentationAtInfinitePlace A p.1 (eu p.2 t)).continuous.comp (H.yc i v hv w))).aestronglyMeasurable
      · exact int_y μ hF _ ((RepresentationAtInfinitePlace A p.1 (eu p.2 0)).continuous.comp (H.yc i v hv w)) K r (fun h => (norm_Ri_le _ _ _).trans (hK w (Nat.le_succ _) h))
      · exact ((continuous_weighted hF.1).smul ((RepresentationAtInfinitePlace A p.1 (eu p.2 0)).continuous.comp (H.yc i v hv (p :: w)))).aestronglyMeasurable
      · refine Eventually.of_forall fun h t _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((norm_Ri_le _ _ _).trans (hK (p :: w) (by simp) h)) (norm_nonneg _)
      · refine Eventually.of_forall fun h t _ => ?_
        exact (H.dt p.1 p.2 _ (H.wm w _ (H.rm i h v hv)) t).const_smul (cw F h)
    show deriv (fun t : ℝ => RepresentationAtInfinitePlace A p.1 (eu p.2 t) (∫ h, cw F h • archVectorDerivWord A w (RepresentationAtInfinitePlace A i h v) ∂lam μ)) 0 = _
    simp only [e]
    rw [hd.deriv]
    simp only [oneParameter_zero, map_one, ContinuousLinearMap.one_apply]

theorem main : SmoothVectors₃.AllRightTranslationProperties → KernelOperatorPreservesInvariantSpace → SmoothVectorsStableUnderDerivatives → SmoothVectorTranslationBound → ContinuousFunctionalOfDerivatives → TranslateDerivativesSmooth → St_int := by
  intro _ hU hA hB hH hD k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 τ hμ hCS hV hτ i F hF v hv
  have hA' := hA k 𝕜 μ ι A f M 𝒰 𝒱 hCS hV
  have H : Hy A 𝒱 := ⟨fun v hv => (hA' v hv).1, fun v hv => (hA' v hv).2.1, fun v hv i p => ((hA' v hv).2.2 i p).1, fun v hv i p => ((hA' v hv).2.2 i p).2.1,
    fun v hv i p => ((hA' v hv).2.2 i p).2.2.1, hB k 𝕜 μ ι A f M 𝒰 𝒱 hCS hV, fun i w v hv => (hD k 𝕜 μ ι A f M 𝒰 𝒱 hCS hV i w v hv).1⟩
  have hv𝒰 := ((hV v).1 hv).1
  have hc := (hCS.2 v hv𝒰).2.2.1
  obtain ⟨v', hv', e'⟩ := (hU k 𝕜 μ ι A f M 𝒰 hμ hCS i F hF v hv𝒰).1
  have eU : U0 μ A i F v = v' := DFunLike.coe_injective (by rw [U0_apply μ A i hF v hc, e'])
  have hUV : U0 μ A i F v ∈ 𝒱 := (hV _).2 ⟨eU ▸ hv', smooth_convolutionVector μ A i hF v hc ((hV v).1 hv).2⟩
  obtain ⟨S, Λ, hΛ⟩ := hH k 𝕜 μ ι A f M 𝒰 𝒱 τ hCS hV hτ
  obtain ⟨K, r, hK⟩ := H.yb i v hv (S.sup List.length)
  have hYc : Continuous (fun (h : GL (Fin f.n) 𝕜) (w : S) => archVectorDerivWord A w.1 (RepresentationAtInfinitePlace A i h v)) := continuous_pi fun w => H.yc i v hv w.1
  have hYb : ∀ h : GL (Fin f.n) 𝕜, ‖(fun w : S => archVectorDerivWord A w.1 (RepresentationAtInfinitePlace A i h v))‖ ≤ |K| * bn h ^ r := fun h => by
    have h0 : 0 ≤ bn h := by linarith [groupNorm_ge_one h]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
    refine (hK w.1 (Finset.le_sup (f := List.length) w.2) h).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg h0 r)
  have hYi := int_y μ hF _ hYc |K| r hYb
  have e1 : (fun w : S => archVectorDerivWord A w.1 (U0 μ A i F v)) = ∫ h, cw F h • (fun w : S => archVectorDerivWord A w.1 (RepresentationAtInfinitePlace A i h v)) ∂lam μ := by
    funext w
    rw [H.wi μ hF i v hv w.1]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : S => AdelicBoundedContinuous k f.n) w).integral_comp_comm hYi
  have e2 : cw (fun x => F x * τ (RepresentationAtInfinitePlace A i x v)) = fun h => Λ (cw F h • (fun w : S => archVectorDerivWord A w.1 (RepresentationAtInfinitePlace A i h v))) := by
    funext h
    rw [map_smul, ← hΛ _ (H.rm i h v hv), smul_eq_mul]
    unfold cw; ring
  refine ⟨U0 μ A i F v, hUV, U0_apply μ A i hF v hc, ?_, ?_⟩
  · rw [IGc_iff_integrable_cw, e2]
    exact Λ.integrable_comp hYi
  · rw [hΛ _ hUV, e1, tr_int, e2, ContinuousLinearMap.integral_comp_comm _ hYi]

end GeneralLinearForms.Proofs₂.SmoothVectorIntegrals
