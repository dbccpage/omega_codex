import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.GroupAction
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.ThetaIntegralHolomorphy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m : ℕ}

def bE : Module.Basis X.ι ℝ X.H := Module.Basis.ofEquivFun (ArtinGaloisProofs.z6quo.entryCoordinatesEquiv X)

theorem equivarianceBasis_apply (i : X.ι) : bE X i = X.e i := by
  apply (ArtinGaloisProofs.z6quo.entryCoordinatesEquiv X).injective
  funext j
  obtain ⟨a, b, c⟩ := j
  simp [bE, ArtinGaloisProofs.z6quo.entryCoordinatesEquiv, Setup.e, Pi.single_apply]

theorem alt_top (f : X.H [⋀^X.ι]→ₗ[ℝ] (X.δ → ℂ)) (T : X.H →ₗ[ℝ] X.H) :
    f (fun i => T (X.e i)) = LinearMap.det T • f (fun i => X.e i) := by
  simp only [← equivarianceBasis_apply X]
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun φ => ?_
  let f' := φ.compAlternatingMap f
  have h := congrArg (fun F : X.H [⋀^X.ι]→ₗ[ℝ] ℝ => F (T ∘ bE X)) (f'.eq_smul_basis_det (bE X))
  simp only [AlternatingMap.smul_apply, Module.Basis.det_comp, Module.Basis.det_self, smul_eq_mul, mul_one] at h
  rw [map_sub, map_smul, smul_eq_mul]
  change f' (T ∘ bE X) - _ * f' (bE X) = 0
  rw [h]; ring

theorem kint_equivariant (s : ℂ) {Ω : TwoVariableForm X m} (hΩ : IsEqv2 X Ω) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin m → X.H) (g : GL (Fin N) K) :
    coneKernelIntegral X s (raw X Ω) (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) =
      X.ρ false g *ᵥ coneKernelIntegral X s (raw X Ω) x a v := by
  simp only [kernelIntegral_eq_integral_alternation]
  set f : X.H → X.δ → ℂ := fun x' => c0 X s m (X.act g x) x' • FibreIntegrandAlternation X (X.act g x) x' (X.Q (X.act g x) x' 1)
    (Ω (iK K N g * a) (X.act g x, x')) (FibreArgumentVectors X fun i => X.act g (v i)) with hf
  set h : X.H → X.δ → ℂ := fun x' => c0 X s m x x' • FibreIntegrandAlternation X x x' (X.Q x x' 1) (Ω a (x, x')) (FibreArgumentVectors X v) with hh
  have hc := ArtinGaloisProofs.z6quo.cone_meas X
  have hfh : ∀ y ∈ X.cone, f (X.act g y) = (ArtinGaloisProofs.z6quo.cc g)⁻¹ • (X.ρ false g *ᵥ h y) := by
    intro y hy
    have hW : FibreArgumentVectors X (fun i => X.act g (v i)) = fun k => diagonalActionOnPair X g (Sum.elim (fun i => ((0 : X.H), X.act g⁻¹ (X.e i)))
        (fun i => (v i, (0 : X.H))) k) := by
      funext k
      rcases k with k | k
      · simp only [FibreArgumentVectors, Sum.elim_inl, diagonalActionOnPair, ← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one]
        rw [← ArtinGaloisProofs.z6quo.coneActionLinear_apply, map_zero]
      · simp only [FibreArgumentVectors, Sum.elim_inr, diagonalActionOnPair]
        rw [← ArtinGaloisProofs.z6quo.coneActionLinear_apply X g 0, map_zero]
    have htop : FibreIntegrandAlternation X x y (X.Q x y 1) (Ω a (x, y)) (Sum.elim (fun i => ((0 : X.H), X.act g⁻¹ (X.e i)))
        fun i => (v i, (0 : X.H))) = (ArtinGaloisProofs.z6quo.cc g)⁻¹ • FibreIntegrandAlternation X x y (X.Q x y 1) (Ω a (x, y)) (FibreArgumentVectors X v) := by
      have := alt_top X (fixRightPullback (FibreIntegrandAlternation X x y (X.Q x y 1) (Ω a (x, y))) (fun i => (v i, (0 : X.H)))
        (LinearMap.inr ℝ X.H X.H)) (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g⁻¹)
      simp only [fixRightPullback_apply, LinearMap.inr_apply, ArtinGaloisProofs.z6quo.det_coneActionLinear, ArtinGaloisProofs.z6quo.cc_inv, ArtinGaloisProofs.z6quo.coneActionLinear_apply] at this
      exact this
    simp only [hf, hh]
    rw [c0_act X g s hx y, hW, Am_act X g hx hy hΩ a, htop]
    simp only [Matrix.mulVec_smul]
    exact smul_comm _ _ _
  have hmeq : (volume : Measure X.H).map (X.act g) = ENNReal.ofReal (ArtinGaloisProofs.z6quo.cc g⁻¹) • volume := by
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure X.H) (f := ArtinGaloisProofs.z6quo.coneActionLinear₂ X g)
      (by rw [ArtinGaloisProofs.z6quo.det_coneActionLinear]; exact (ArtinGaloisProofs.z6quo.cc_pos g).ne')
    rw [ArtinGaloisProofs.z6quo.det_coneActionLinear, ← ArtinGaloisProofs.z6quo.cc_inv, abs_of_pos (ArtinGaloisProofs.z6quo.cc_pos _)] at this
    exact this
  let me : X.H ≃ᵐ X.H :=
    { toFun := X.act g, invFun := X.act g⁻¹,
      left_inv := fun y => by rw [← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel, ArtinGaloisProofs.z6quo.act_one],
      right_inv := fun y => by rw [← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one],
      measurable_toFun := (ArtinGaloisProofs.z6quo.continuous_setup_act X g).measurable,
      measurable_invFun := (ArtinGaloisProofs.z6quo.continuous_setup_act X g⁻¹).measurable }
  have step1 : ∫ y in X.cone, f (X.act g y) = ArtinGaloisProofs.z6quo.cc g⁻¹ • ∫ x' in X.cone, f x' := by
    have e1 : (fun y => X.cone.indicator f (X.act g y)) = X.cone.indicator (fun y => f (X.act g y)) := by
      funext y
      by_cases hy : y ∈ X.cone
      · rw [Set.indicator_of_mem ((ArtinGaloisProofs.z6quo.act_cone_iff X g).mpr hy), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (mt (ArtinGaloisProofs.z6quo.act_cone_iff X g).mp hy), Set.indicator_of_notMem hy]
    rw [← integral_indicator hc, ← integral_indicator hc, ← e1]
    have := integral_map_equiv me (X.cone.indicator f) (μ := volume)
    change ∫ y, X.cone.indicator f (me y) = _
    rw [← this]
    change ∫ y, X.cone.indicator f y ∂(Measure.map (X.act g) volume) = _
    rw [hmeq, integral_smul_measure, ENNReal.toReal_ofReal (ArtinGaloisProofs.z6quo.cc_pos _).le]
  have step2 : ∫ y in X.cone, X.ρ false g *ᵥ h y = X.ρ false g *ᵥ ∫ y in X.cone, h y := by
    let L : (X.δ → ℂ) →L[ℂ] (X.δ → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (X.ρ false g))
    let L' : (X.δ → ℂ) →L[ℂ] (X.δ → ℂ) :=
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (X.tensorRepMatrix fun σ => (g⁻¹).val.map σ))
    by_cases hi : Integrable h (volume.restrict X.cone)
    · exact L.integral_comp_comm hi
    · rw [integral_undef hi, Matrix.mulVec_zero, integral_undef]
      intro hi2
      apply hi
      refine (L'.integrable_comp hi2).congr (Filter.Eventually.of_forall fun y => ?_)
      show X.tensorRepMatrix (fun σ => (g⁻¹).val.map σ) *ᵥ (X.ρ false g *ᵥ h y) = h y
      rw [Matrix.mulVec_mulVec, show X.ρ false g = X.tensorRepMatrix (fun σ => g.val.map σ) by simp [Setup.ρ], ten_map_inv_mul_ten_map,
        Matrix.one_mulVec]
  have hcc : ArtinGaloisProofs.z6quo.cc g * ArtinGaloisProofs.z6quo.cc g⁻¹ = 1 := by
    rw [ArtinGaloisProofs.z6quo.cc_inv, mul_inv_cancel₀ (ArtinGaloisProofs.z6quo.cc_pos g).ne']
  have e2 : ∫ x' in X.cone, f x' = ArtinGaloisProofs.z6quo.cc g • ∫ y in X.cone, f (X.act g y) := by
    rw [step1, smul_smul, hcc, one_smul]
  rw [e2, setIntegral_congr_fun hc hfh, integral_smul, step2, smul_smul, mul_inv_cancel₀ (ArtinGaloisProofs.z6quo.cc_pos g).ne',
    one_smul]
end ArtinGaloisProofs.FiberIntegralSmoothness

theorem ArtinGaloisProofs.FiberIntegralSmoothness.kernelIntegralEquivariant_aux : ArtinGalois.ConeSegmentHomotopy.KernelIntegralEquivariant := by
  unfold ArtinGalois.ConeSegmentHomotopy.KernelIntegralEquivariant ArtinGalois.Z.ForallSetups
  intro K _ _ N X s m Ω hΩ x hx a v
  exact ⟨fun g => ArtinGaloisProofs.FiberIntegralSmoothness.kint_equivariant X s hΩ hx a v g, fun u hu => ArtinGaloisProofs.FiberIntegralSmoothness.kint_mul_level X s hΩ hx a v u hu,
    fun r hr => ArtinGaloisProofs.FiberIntegralSmoothness.kint_smul_invariant X s hΩ hx a v hr, fun i hi => ArtinGaloisProofs.FiberIntegralSmoothness.kint_eq_zero_of_radial X s hΩ hx a v i hi⟩
