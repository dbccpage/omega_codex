import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormEquivariance.Density
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.AlternatingMapIntegrals
open ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma inv_smul_hm_of_mem_cone {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r) (σ : X.Φ) :
    ((r : ℂ) • hm (x σ))⁻¹ = (r : ℂ)⁻¹ • (hm (x σ))⁻¹ := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr0, one_smul,
    Matrix.nonsing_inv_mul _ (isUnit_det_hm X hx σ)]

lemma u_sc {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r) (y : X.H) (l : GL (Fin N) K) (σ : X.Φ) :
    X.u (r • x) (r • y) l σ = X.u x y l σ := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [Setup.u, inv_smul_hm_of_mem_cone X hx hr, Pi.smul_apply, ArtinGaloisProofs.ThetaIntegralHolomorphy.hermitianMatrix_map_smul₃, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hr0, mul_inv_cancel₀ hr0, one_smul]

lemma du_smul_smul_base {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r) (y : X.H) (l : GL (Fin N) K) (w : X.H × X.H)
    (σ : X.Φ) : X.du (r • x) (r • y) l w σ = X.du x y l (r⁻¹ • w) σ := by
  simp only [Setup.du, u_sc X hx hr, inv_smul_hm_of_mem_cone X hx hr, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    ArtinGaloisProofs.ThetaIntegralHolomorphy.hermitianMatrix_map_smul₃, Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_inv]

lemma Q_sc {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r) (y : X.H) (l : GL (Fin N) K) :
    X.Q (r • x) (r • y) l = X.Q x y l := by
  simp only [Setup.Q, u_sc X hx hr]

lemma sc_sc (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r)
    (y : X.H) (l : GL (Fin N) K) : sc X φ a a' (r • x) (r • y) l = sc X φ a a' x y l := by
  simp only [sc, u_sc X hx hr]

lemma Al_smul_smul_base {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r) (y : X.H) (l : GL (Fin N) K)
    {β β' : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)} (hβ : ∀ u : Fin X.q → X.H, β' u = β fun i => r⁻¹ • u i)
    (w : X.ι ⊕ Fin X.q → X.H × X.H) : ThetaTermAlternation X (r • x) (r • y) l β' w = ThetaTermAlternation X x y l β (fun j => r⁻¹ • w j) := by
  rw [Al_eq_sum_sign_smul_Fl, Al_eq_sum_sign_smul_Fl]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fl_eq_det_smul_mulVec, Fl_eq_det_smul_mulVec]
  simp only [du_smul_smul_base X hx hr, Q_sc X hx hr, hβ, Prod.smul_snd]

lemma inv_smul_gv_smul {r : ℝ} (hr : 0 < r) (v : Fin X.q → X.H) :
    (fun j => r⁻¹ • gv X (r • v) j) = fun j => (Sum.elim (fun _ => r⁻¹) (fun _ => (1 : ℝ)) j) • gv X v j := by
  funext j
  cases j with
  | inl i => simp [gv]
  | inr i => simp [gv, smul_smul, inv_mul_cancel₀ hr.ne']

lemma Al_smul_eq_prod_smul (x y : X.H) (l : GL (Fin N) K) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (c : X.ι ⊕ Fin X.q → ℝ)
    (w : X.ι ⊕ Fin X.q → X.H × X.H) : ThetaTermAlternation X x y l β (fun j => c j • w j) = (∏ j, c j) • ThetaTermAlternation X x y l β w :=
  (ThetaTermAlternation X x y l β).toMultilinearMap.map_smul_univ c w

lemma omI_sc {φ : Setup.Test (K := K) (N := N)} {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) {x : X.H}
    (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) {y : X.H} (hy : y ∈ X.cone)
    (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    omI X φ η (r • x) a (r • v) (r • y, q) = (r⁻¹ ^ Fintype.card X.ι) • omI X φ η x a v (y, q) := by
  have hβ : ∀ u : Fin X.q → X.H, η (r • y) q.out u = η y q.out fun i => r⁻¹ • u i := fun u => by
    rw [← hη.scale r hr y hy q.out]
    congr 1
    funext i
    simp [smul_smul, mul_inv_cancel₀ hr.ne']
  have hp : (∏ j : X.ι ⊕ Fin X.q, Sum.elim (fun _ => r⁻¹) (fun _ => (1 : ℝ)) j) = r⁻¹ ^ Fintype.card X.ι := by
    rw [Fintype.prod_sum_type]
    simp
  rw [omI_eq, omI_eq]
  simp only [sc_sc X φ _ _ hx hr, Al_smul_smul_base X hx hr _ _ hβ, inv_smul_gv_smul X hr, Al_smul_eq_prod_smul, hp]
  simp only [smul_comm (sc X φ a q.out x y _) (r⁻¹ ^ Fintype.card X.ι)]
  rw [tsum_const_smul'', smul_comm]

def Psi {r : ℝ} (hr : r ≠ 0) : X.Z ≃ᵐ X.Z := (MeasurableEquiv.smul₀ r hr).prodCongr (MeasurableEquiv.refl _)

lemma Psi_apply {r : ℝ} (hr : r ≠ 0) (z : X.Z) : Psi X hr z = (r • z.1, z.2) := rfl

lemma finrank_H : Module.finrank ℝ X.H = Fintype.card X.ι :=
  (eqH X).finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℝ)

lemma map_Psi {r : ℝ} (hr : r ≠ 0) :
    Measure.map (Psi X hr) X.μ = ENNReal.ofReal |(r ^ Fintype.card X.ι)⁻¹| • X.μ := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have e : (⇑(Psi X hr)) = Prod.map (fun y : X.H => r • y) id := rfl
  rw [e, Setup.μ, ← Measure.map_prod_map _ _ (measurable_const_smul r) measurable_id, Measure.map_id,
    Measure.map_addHaar_smul _ hr, finrank_H, Measure.prod_smul_left]

lemma fd_Psi {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) {r : ℝ} (hr : 0 < r) : X.IsStrictFundamentalDomain (Psi X hr.ne' ⁻¹' D) := by
  have hsm : ∀ (g : GL (Fin N) K) (y : X.H), X.act g (r • y) = r • X.act g y := fun g y =>
    (ArtinGaloisProofs.ThetaIntegralHolomorphy.actLinearMap₃ X g).map_smul r y
  refine ⟨(Psi X hr.ne').measurable hD.1, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := ArtinGaloisProofs.z6quo.smul_cone X (inv_pos.2 hr) (hD.2.1 _ hz)
    rwa [Psi_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h1
  · have h := hD.2.2 (r • z.1, z.2) (ArtinGaloisProofs.z6quo.smul_cone X hr hz)
    simp only [hsm] at h
    exact h

lemma cov (φ : Setup.Test (K := K) (N := N)) {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D)
    {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) :
    ∫ z in D, omI X φ η (r • x) a (r • v) z ∂X.μ = ∫ z in Psi X hr.ne' ⁻¹' D, omI X φ η x a v z ∂X.μ := by
  have h1 := setIntegral_map_equiv (μ := X.μ) (Psi X hr.ne') (fun z => omI X φ η (r • x) a (r • v) z) D
  rw [map_Psi, Measure.restrict_smul, integral_smul_measure] at h1
  have hD' := fd_Psi X hD hr
  have h2 : ∫ z in Psi X hr.ne' ⁻¹' D, omI X φ η (r • x) a (r • v) (Psi X hr.ne' z) ∂X.μ =
      ∫ z in Psi X hr.ne' ⁻¹' D, (r⁻¹ ^ Fintype.card X.ι) • omI X φ η x a v z ∂X.μ :=
    setIntegral_congr_fun hD'.1 fun z hz => omI_sc X hη hx hr a v (hD'.2.1 z hz) z.2
  rw [h2, integral_smul] at h1
  have hc : (ENNReal.ofReal |(r ^ Fintype.card X.ι)⁻¹|).toReal = r⁻¹ ^ Fintype.card X.ι := by
    rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), inv_pow]
  rw [hc] at h1
  exact smul_right_injective _ (pow_ne_zero _ (inv_ne_zero hr.ne')) h1

theorem omEq' : KernelIntegralEquivariant₂ := by
  intro H K _ _ N X D φ η hD hη hφ
  have hP : PullbackHasSum := H.2.2.2.2.1
  refine ⟨fun g x hx a v => omegaIntegral_equivariant X D hD φ η g hx a v, fun r hr x hx a v => ?_⟩
  rw [cov X φ hη hD hx hr a v]
  exact setIntegral_eq_of_isFD X H.1.2.2.2.2 (fd_Psi X hD hr) hD _ (omI_meas X H hφ hη hx a v)
    fun g z hz s => omI_inv X hP hφ hη hx a v g hz s

end ArtinGaloisProofs.AlternatingMapIntegrals
