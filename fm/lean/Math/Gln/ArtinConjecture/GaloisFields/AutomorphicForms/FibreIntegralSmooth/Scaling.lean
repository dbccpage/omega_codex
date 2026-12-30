import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.KernelIntegrand
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m : ℕ}

theorem kernelIntegral_eq_integral_alternation (s : ℂ) (Ω : TwoVariableForm X m) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin m → X.H) :
    coneKernelIntegral X s (raw X Ω) x a v =
      ∫ x' in X.cone, c0 X s m x x' • FibreIntegrandAlternation X x x' (X.Q x x' 1) (Ω a (x, x')) (FibreArgumentVectors X v) := by
  simp only [← kernelIntegrand_eq_smul_alternation]; rfl

theorem e_sum (y : X.H) : y = ∑ j : X.ι, y j.1 j.2.1 j.2.2 • X.e j := by
  funext σ a b
  simp only [Finset.sum_apply, Pi.smul_apply, Setup.e, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

theorem duLinear_self_eq_zero {x x' : X.H} (hx : x ∈ X.cone) : duL X x x' (x, x') = 0 := by
  funext j
  have hu : IsUnit (hm (x j.1)).det := (ArtinGaloisProofs.ThetaIntegralHolomorphy.det_hm_ne_zero X hx j.1).isUnit
  simp only [duLinear_apply, Setup.du, Setup.u, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, sub_self,
    Matrix.zero_apply, Pi.zero_apply]

theorem Am_basic {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) {Ω : TwoVariableForm X m} (hΩ : IsEqv2 X Ω) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin m → X.H) (i : Fin m) (hi : v i = x) :
    FibreIntegrandAlternation X x x' (X.Q x x' 1) (Ω a (x, x')) (FibreArgumentVectors X v) = 0 := by
  set A := FibreIntegrandAlternation X x x' (X.Q x x' 1) (Ω a (x, x'))
  set W := FibreArgumentVectors X v
  have h1 : A (Function.update W (.inr i) (x, x')) = 0 := by
    simp only [A, FibreIntegrandAlternation, MultilinearMap.alternatization_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [MultilinearMap.domDomCongr_apply, fibreIntegrandMultilinear_apply]
    rcases hk : τ.symm (Sum.inr i) with j | j
    · have hτ : τ (.inl j) = .inr i := by rw [← hk, Equiv.apply_symm_apply]
      have : (Matrix.of fun i' j' : X.ι =>
          X.du x x' 1 (Function.update W (.inr i) (x, x') (τ (.inl i'))) j'.1 j'.2.1 j'.2.2).det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero j fun j' => ?_
        simp only [Matrix.of_apply, hτ, Function.update_self]
        exact congrFun (duLinear_self_eq_zero X (x' := x') hx) j'
      rw [this, zero_smul, smul_zero]
    · have hτ : τ (.inr j) = .inr i := by rw [← hk, Equiv.apply_symm_apply]
      rw [hΩ.basic (x, x') ⟨hx, hx'⟩ a _ j (by simp only [hτ, Function.update_self]), Matrix.mulVec_zero, smul_zero,
        smul_zero]
  have hW : W (.inr i) = (x, x') - ∑ j : X.ι, x' j.1 j.2.1 j.2.2 • W (.inl j) := by
    have e2 := (e_sum X x').symm
    simp only [W, FibreArgumentVectors, Sum.elim_inr, Sum.elim_inl, hi]
    ext1
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, e2, sub_self]
  let L := A.toMultilinearMap.toLinearMap W (.inr i)
  have hL : ∀ y, L y = A (Function.update W (.inr i) y) := fun y => rfl
  have h2 : ∀ j, A (Function.update W (.inr i) (W (.inl j))) = 0 := fun j =>
    A.map_eq_zero_of_eq _ (i := .inr i) (j := .inl j) (by simp) (by simp)
  calc A W = L (W (.inr i)) := by rw [hL, Function.update_eq_self]
    _ = 0 := by
      rw [hW, map_sub, map_sum, Finset.sum_eq_zero (fun j _ => by rw [map_smul, hL, h2, smul_zero]), sub_zero, hL]
      exact h1

theorem kint_eq_zero_of_radial (s : ℂ) {Ω : TwoVariableForm X m} (hΩ : IsEqv2 X Ω) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin m → X.H) (i : Fin m) (hi : v i = x) : coneKernelIntegral X s (raw X Ω) x a v = 0 := by
  rw [kernelIntegral_eq_integral_alternation]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x' hx' => ?_
  rw [Am_basic X hx hx' hΩ a v i hi, smul_zero]

theorem kint_mul_level (s : ℂ) {Ω : TwoVariableForm X m} (hΩ : IsEqv2 X Ω) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin m → X.H) (u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) : coneKernelIntegral X s (raw X Ω) x (a * u) v = coneKernelIntegral X s (raw X Ω) x a v := by
  simp only [kernelIntegral_eq_integral_alternation]
  refine setIntegral_congr_fun (ArtinGaloisProofs.z6quo.cone_meas X) fun x' hx' => ?_
  simp only [hΩ.lev u hu (x, x') ⟨hx, hx'⟩ a]

section scale
variable {r : ℝ}

theorem hermitianMatrix_smul_apply (r : ℝ) (y : X.H) (σ : X.Φ) : hm ((r • y) σ) = (r : ℂ) • hm (y σ) := by
  rw [Pi.smul_apply, ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅]

theorem hm_smul_inv (hr : r ≠ 0) {y : X.H} (hy : y ∈ X.cone) (σ : X.Φ) :
    (hm ((r • y) σ))⁻¹ = (r : ℂ)⁻¹ • (hm (y σ))⁻¹ := by
  rw [hermitianMatrix_smul_apply]
  refine Matrix.inv_eq_left_inv ?_
  have hu : IsUnit (hm (y σ)).det := (ArtinGaloisProofs.ThetaIntegralHolomorphy.det_hm_ne_zero X hy σ).isUnit
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.mpr hr), one_smul,
    Matrix.nonsing_inv_mul _ hu]

theorem u_smul_smul (hr : r ≠ 0) {x : X.H} (hx : x ∈ X.cone) (y : X.H) (σ : X.Φ) :
    X.u (r • x) (r • y) 1 σ = X.u x y 1 σ := by
  simp only [Setup.u]
  rw [hm_smul_inv X hr hx, hermitianMatrix_smul_apply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [inv_mul_cancel₀ (ofReal_ne_zero.mpr hr), one_smul]

theorem Q_smul_smul (hr : r ≠ 0) {x : X.H} (hx : x ∈ X.cone) (y : X.H) : X.Q (r • x) (r • y) 1 = X.Q x y 1 := by
  have := fun σ => u_smul_smul X hr hx y σ
  simp only [Setup.Q, this]

theorem du_smul_smul (hr : r ≠ 0) {x : X.H} (hx : x ∈ X.cone) (y : X.H) (w : X.H × X.H) (σ : X.Φ) :
    X.du (r • x) (r • y) 1 w σ = X.du x y 1 (r⁻¹ • w) σ := by
  simp only [Setup.du, u_smul_smul X hr hx]
  rw [hm_smul_inv X hr hx]
  simp only [Prod.smul_fst, Prod.smul_snd, hermitianMatrix_smul_apply, Matrix.smul_mul, Matrix.mul_smul, ofReal_inv]

theorem c0_smul_smul₂ (s : ℂ) (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) (y : X.H) :
    c0 X s m (r • x) (r • y) = c0 X s m x y := by
  have hd : X.detProduct₂ (r • y) / X.detProduct₂ (r • x) = X.detProduct₂ y / X.detProduct₂ x := by
    rw [ArtinGaloisProofs.z6quo.coneDeterminant_smul, ArtinGaloisProofs.z6quo.coneDeterminant_smul, mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]
  simp only [c0, hd, u_smul_smul X hr.ne' hx]

theorem Fm_smul_smul (hr : 0 < r) {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) {Ω : TwoVariableForm X m} (hΩ : IsEqv2 X Ω)
    (a : FiniteAdelicGeneralLinear₂ K N) (W : X.ι ⊕ Fin m → X.H × X.H) :
    FibreIntegrandMultilinear X (r • x) (r • y) (X.Q (r • x) (r • y) 1) (Ω a (r • x, r • y)) W =
      FibreIntegrandMultilinear X x y (X.Q x y 1) (Ω a (x, y)) (fun k => r⁻¹ • W k) := by
  rw [fibreIntegrandMultilinear_apply, fibreIntegrandMultilinear_apply, Q_smul_smul X hr.ne' hx]
  have hΩs : Ω a (r • x, r • y) (fun i => W (.inr i)) = Ω a (x, y) (fun i => r⁻¹ • W (.inr i)) := by
    have := hΩ.scale r hr (x, y) ⟨hx, hy⟩ a (fun i => r⁻¹ • W (.inr i))
    rw [← this, Prod.smul_mk]
    congr 1; funext i; rw [Pi.smul_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hΩs]
  simp only [du_smul_smul X hr.ne' hx]

theorem fibreIntegrandAlternation_smul (hr : 0 < r) {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) {Ω : TwoVariableForm X m} (hΩ : IsEqv2 X Ω)
    (a : FiniteAdelicGeneralLinear₂ K N) (W : X.ι ⊕ Fin m → X.H × X.H) :
    FibreIntegrandAlternation X (r • x) (r • y) (X.Q (r • x) (r • y) 1) (Ω a (r • x, r • y)) W =
      FibreIntegrandAlternation X x y (X.Q x y 1) (Ω a (x, y)) (fun k => r⁻¹ • W k) := by
  simp only [FibreIntegrandAlternation, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply, Fm_smul_smul X hr hx hy hΩ]

theorem finrank_H : Module.finrank ℝ X.H = Fintype.card X.ι := by
  simp [Module.finrank_pi_fintype, Fintype.card_prod]

theorem kint_smul_invariant (s : ℂ) {Ω : TwoVariableForm X m} (hΩ : IsEqv2 X Ω) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin m → X.H) (hr : 0 < r) : coneKernelIntegral X s (raw X Ω) (r • x) a (r • v) = coneKernelIntegral X s (raw X Ω) x a v := by
  simp only [kernelIntegral_eq_integral_alternation]
  set f : X.H → X.δ → ℂ := fun x' => c0 X s m (r • x) x' • FibreIntegrandAlternation X (r • x) x' (X.Q (r • x) x' 1) (Ω a (r • x, x'))
    (FibreArgumentVectors X (r • v))
  set g : X.H → X.δ → ℂ := fun x' => c0 X s m x x' • FibreIntegrandAlternation X x x' (X.Q x x' 1) (Ω a (x, x')) (FibreArgumentVectors X v)
  have hc := ArtinGaloisProofs.z6quo.cone_meas X
  have hmem : ∀ y, r • y ∈ X.cone ↔ y ∈ X.cone := fun y => ⟨fun h => by
    simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using ArtinGaloisProofs.z6quo.smul_cone X (inv_pos.mpr hr) h,
    fun h => ArtinGaloisProofs.z6quo.smul_cone X hr h⟩
  have hfg : ∀ y ∈ X.cone, f (r • y) = ((r⁻¹) ^ Fintype.card X.ι : ℝ) • g y := by
    intro y hy
    simp only [f, g]
    rw [c0_smul_smul₂ X s hr hx y, fibreIntegrandAlternation_smul X hr hx hy hΩ]
    have hW : (fun k => r⁻¹ • FibreArgumentVectors X (r • v) k) = fun k => (Sum.elim (fun _ => r⁻¹) (fun _ => (1 : ℝ)) k) • FibreArgumentVectors X v k := by
      funext k
      rcases k with k | k
      · rfl
      · simp only [FibreArgumentVectors, Sum.elim_inr, Prod.smul_mk, smul_zero, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [hW]
    erw [MultilinearMap.map_smul_univ]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.card_univ]
    exact smul_comm _ _ _
  have step1 : ∫ x' in X.cone, f x' = (r ^ Fintype.card X.ι) • ∫ y, X.cone.indicator f (r • y) := by
    rw [← integral_indicator hc, Measure.integral_comp_smul, finrank_H, smul_smul,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
  have step2 : (fun y => X.cone.indicator f (r • y)) = X.cone.indicator fun y => f (r • y) := by
    funext y
    by_cases hy : y ∈ X.cone
    · rw [Set.indicator_of_mem ((hmem y).mpr hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt (hmem y).mp hy), Set.indicator_of_notMem hy]
  rw [step1, step2, integral_indicator hc, setIntegral_congr_fun hc hfg, integral_smul, smul_smul, ← mul_pow,
    mul_inv_cancel₀ hr.ne', one_pow, one_smul]
end scale
end ArtinGaloisProofs.FiberIntegralSmoothness
