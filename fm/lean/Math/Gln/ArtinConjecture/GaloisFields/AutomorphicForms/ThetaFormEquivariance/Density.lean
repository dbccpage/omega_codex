import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormEquivariance.RationalEquivariance
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.ExtensionByZero
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.AlternatingMapIntegrals
open ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma Fl_act_right {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) (g l : GL (Fin N) K)
    {β β' : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)} (hβ : ∀ u : Fin X.q → X.H, β' (fun i => X.act g (u i)) = X.ρ false g *ᵥ β u)
    (w : X.ι ⊕ Fin X.q → X.H × X.H) :
    ThetaTermMultilinear X x (X.act g y) (l * g⁻¹) β' (fun j => ((w j).1, X.act g (w j).2)) = ThetaTermMultilinear X x y l β w := by
  have hdet := det_left X (fun i σ => X.du x y l (w (.inl i)) σ) (fun σ => g.val.map σ.1)
  have hps : (∏ σ : X.Φ, (g.val.map σ.1).det ^ N) * ∏ σ : X.Φ, (g.val.map σ.1).det ^ (-(N : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (det_map_ne g σ.1))]
  rw [Fl_eq_det_smul_mulVec, Fl_eq_det_smul_mulVec]
  simp only [du_act_right, hdet, Q_mv2 X hx hy, hβ, rho_false_eq_ten]
  rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ten_map_inv_mul_ten_map, Matrix.mul_one, smul_smul, mul_assoc,
    hps, mul_one]

lemma Al_act_right {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) (g l : GL (Fin N) K)
    {β β' : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)} (hβ : ∀ u : Fin X.q → X.H, β' (fun i => X.act g (u i)) = X.ρ false g *ᵥ β u)
    (w : X.ι ⊕ Fin X.q → X.H × X.H) :
    ThetaTermAlternation X x (X.act g y) (l * g⁻¹) β' (fun j => ((w j).1, X.act g (w j).2)) = ThetaTermAlternation X x y l β w := by
  rw [Al_eq_sum_sign_smul_Fl, Al_eq_sum_sign_smul_Fl]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Fl_act_right X hx hy g l hβ]

lemma sc_mv2 {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (x y : X.H) (g l : GL (Fin N) K)
    {u0 : FiniteAdelicGeneralLinear₂ K N} (hu0 : u0 ∈ X.U) :
    sc X φ a (iK K N g * a' * u0) x (X.act g y) (l * g⁻¹) = sc X φ a a' x y l := by
  have hφ' : φ (a⁻¹ * iK K N (l * g⁻¹) * (iK K N g * a' * u0)).val = φ (a⁻¹ * iK K N l * a').val := by
    have e : a⁻¹ * iK K N (l * g⁻¹) * (iK K N g * a' * u0) = (a⁻¹ * iK K N l * a') * u0 := by
      simp only [map_mul, map_inv]; group
    rw [e, Units.val_mul]; exact (hφ.2.2 u0 hu0 _).1
  have htr : ∀ σ : X.Φ, (X.u x (X.act g y) (l * g⁻¹) σ * (l * g⁻¹).val.map σ.1).trace =
      (X.u x y l σ * l.val.map σ.1).trace := fun σ => by
    rw [u_mv2, map_mul', Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, map_inv_mul_map_eq_one₂,
      Matrix.mul_one]
  simp only [sc, hφ', htr]

def ThetaSumTopForm (hP : PullbackHasSum) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x y : X.H}
    (hx : x ∈ X.cone) (hy : y ∈ X.cone) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (v : Fin X.q → X.H) :
    X.H [⋀^X.ι]→ₗ[ℝ] (X.δ → ℂ) :=
  insertLeft (alternatingTsum (fun l => sc X φ a a' x y l • ThetaTermAlternation X x y l β) fun w => summable_A X hP hφ a a' hx hy β w)
    (fun k => (v k, (0 : X.H))) (LinearMap.inr ℝ X.H X.H)

lemma alternating_map_comp_eq_det_smul (Ω : X.H [⋀^X.ι]→ₗ[ℝ] (X.δ → ℂ)) (L : X.H →ₗ[ℝ] X.H) :
    Ω (fun j => L (HermitianSpaceBasis X j)) = (LinearMap.det L) • Ω (HermitianSpaceBasis X) := by
  funext s
  have := alt_det ((LinearMap.proj s : (X.δ → ℂ) →ₗ[ℝ] ℂ).compAlternatingMap Ω) (HermitianSpaceBasis X) L
  simpa [LinearMap.compAlternatingMap_apply, Complex.real_smul] using this

lemma out_smul (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ∃ u0 ∈ X.U, (iK K N g • q).out = iK K N g * q.out * u0 := by
  obtain ⟨u0, hu0⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * q.out)
  have e : iK K N g • q = ((iK K N g * q.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
    rw [show ((iK K N g * q.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = ((iK K N g • q.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) from rfl,
      ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
  exact ⟨u0, u0.2, by rw [e]; exact hu0⟩

lemma omI_dens (hP : PullbackHasSum) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (g : GL (Fin N) K)
    {z : X.Z} (hz : z.1 ∈ X.cone) :
    omI X φ η x a v (X.act g z.1, iK K N g • z.2) = (LinearMap.det (actLinearMap₃ X g⁻¹)) • omI X φ η x a v z := by
  obtain ⟨u0, hu0, hq⟩ := out_smul X g z.2
  have hgz := ArtinGaloisProofs.z6quo.act_cone X g hz
  have hβ : ∀ u : Fin X.q → X.H, η (X.act g z.1) (iK K N g * z.2.out * u0) (fun i => X.act g (u i)) =
      X.ρ false g *ᵥ η z.1 z.2.out u := fun u => by
    rw [hη.lev u0 hu0 _ hgz, hη.eqv g z.1 hz z.2.out u]
  have hgv : gv X v = fun j => ((Sum.elim (fun i => ((0 : X.H), X.act g⁻¹ (X.e i))) (fun k => (v k, (0 : X.H))) j).1,
      X.act g (Sum.elim (fun i => ((0 : X.H), X.act g⁻¹ (X.e i))) (fun k => (v k, (0 : X.H))) j).2) := by
    funext j
    cases j with
    | inl i => simp [gv, ← ArtinGaloisProofs.z6quo.act_mul, ArtinGaloisProofs.z6quo.act_one]
    | inr i => simp [gv, act_zero]
  rw [omI_eq, omI_eq]
  simp only [hq]
  rw [← (Equiv.mulRight g⁻¹).tsum_eq]
  simp only [Equiv.coe_mulRight]
  conv_lhs => rw [hgv]
  simp only [sc_mv2 X hφ a z.2.out x z.1 g _ hu0, Al_act_right X hx hz g _ hβ]
  have e1 := alternating_map_comp_eq_det_smul X (ThetaSumTopForm X hP hφ a z.2.out hx hz (η z.1 z.2.out) v) (actLinearMap₃ X g⁻¹)
  simp only [BH_apply_eq_e, actLinearMap_apply] at e1
  change cO X • ThetaSumTopForm X hP hφ a z.2.out hx hz (η z.1 z.2.out) v (fun i => X.act g⁻¹ (X.e i)) = _
  have hB : (⇑(HermitianSpaceBasis X)) = X.e := funext (BH_apply_eq_e X)
  rw [e1, hB, smul_comm]
  rfl

lemma omI_inv (hP : PullbackHasSum) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (g : GL (Fin N) K)
    {z : X.Z} (hz : z.1 ∈ X.cone) (s : X.δ) :
    ((|(Algebra.norm ℚ g.val.det : ℚ)| ^ N : ℚ) : ℂ) * omI X φ η x a v (X.act g z.1, iK K N g • z.2) s =
      omI X φ η x a v z s := by
  have hc : ((|(Algebra.norm ℚ g.val.det : ℚ)| ^ N : ℚ) : ℂ) = ((LinearMap.det (actLinearMap₃ X g) : ℝ) : ℂ) := by
    rw [show actLinearMap₃ X g = ArtinGaloisProofs.z6quo.coneActionLinear₂ X g from LinearMap.ext fun _ => rfl, ArtinGaloisProofs.z6quo.det_coneActionLinear, ArtinGaloisProofs.z6quo.cc]
    simp only [Rat.cast_pow, Complex.ofReal_pow, Complex.ofReal_ratCast]
  rw [omI_dens X hP hφ hη hx a v g hz, hc, Pi.smul_apply, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_comm (LinearMap.det (actLinearMap₃ X g)), det_actLinearMap_inv_mul, Complex.ofReal_one, one_mul]

lemma Vt_continuity_of_isPol (h1 : T1a) (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x : X.H}
    (hx : x ∈ X.cone) {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) (w : X.ι ⊕ Fin X.q → X.H × X.H) (s : X.δ) :
    ContinuousOn (fun y => ThetaSumValue X P φ a a' x y (η y a') w s) X.cone := by
  unfold ThetaSumValue
  refine continuousOn_finsetSum _ fun t _ => ContinuousOn.mul ?_ (continuousOn_const.mul ?_)
  · exact (continuous_apply t).comp_continuousOn
      ((continuous_eval_const _).comp_continuousOn (hη.smooth a').continuousOn)
  · have hT := ThC X h1 hP hPol hφ a a' s t (fun i => w (.inl i))
    have hc : ContinuousOn (fun y : X.H => (x, y)) X.cone := continuousOn_const.prodMk continuousOn_id
    have h2 := hT.comp hc fun y hy => ⟨hx, hy⟩
    exact h2

lemma omI_cont (H : Hyp) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)
    (s : X.δ) : ContinuousOn (fun y => omI X φ η x a v (y, q) s) X.cone := by
  have hP : PullbackHasSum := H.2.2.2.2.1
  obtain ⟨P, hPol⟩ := (hP K N X).1
  have e : ∀ y ∈ X.cone, (cO X • AlternatedThetaSumValue X P φ a q.out x y (η y q.out) (gv X v)) s = omI X φ η x a v (y, q) s :=
    fun y hy => by rw [omI_eq, (hasSum_A X hP hPol hφ a q.out hx hy _ _).tsum_eq]
  refine ContinuousOn.congr ?_ fun y hy => (e y hy).symm
  simp only [AlternatedThetaSumValue, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun τ _ =>
    continuousOn_const.mul (Vt_continuity_of_isPol X H.2.1 hP hPol hφ a q.out hx hη _ s))

lemma omI_meas (H : Hyp) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (s : X.δ) :
    AEStronglyMeasurable (fun z => omI X φ η x a v z s) (X.μ.restrict {z | z.1 ∈ X.cone}) := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have hs : MeasurableSet X.cone := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).measurableSet
  have hG : Measurable fun z : X.Z => X.cone.piecewise (fun y => omI X φ η x a v (y, z.2) s) 0 z.1 :=
    measurable_from_prod_countable_left fun q => (omI_cont X H hφ hη hx a v q s).measurable_piecewise
      continuousOn_const hs
  refine hG.aestronglyMeasurable.congr ?_
  refine ae_restrict_of_forall_mem (measurable_fst hs) fun z hz => ?_
  have hz' : z.1 ∈ X.cone := hz
  simp [Set.piecewise, hz']

lemma setIntegral_eq_of_isFD (hF : FDc) {D D' : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (hD' : X.IsStrictFundamentalDomain D') (G : X.Z → X.δ → ℂ)
    (hm : ∀ s, AEStronglyMeasurable (fun z => G z s) (X.μ.restrict {z | z.1 ∈ X.cone}))
    (hinv : ∀ g, ∀ z : X.Z, z.1 ∈ X.cone → ∀ s,
      ((|(Algebra.norm ℚ g.val.det : ℚ)| ^ N : ℚ) : ℂ) * G (X.act g z.1, iK K N g • z.2) s = G z s) :
    ∫ z in D, G z ∂X.μ = ∫ z in D', G z ∂X.μ := by
  have h1 := fun s => (hF K N X).2 D D' (fun z => G z s) hD hD' (hm s) (fun g z hz => hinv g z hz s)
  have h2 := fun s => (hF K N X).2 D' D (fun z => G z s) hD' hD (hm s) (fun g z hz => hinv g z hz s)
  by_cases hi : IntegrableOn G D X.μ
  · have hi' : IntegrableOn G D' X.μ := integrable_pi_iff.2 fun s => (h1 s).1 (integrable_pi_iff.1 hi s)
    funext s
    rw [eval_integral (integrable_pi_iff.1 hi) s, eval_integral (integrable_pi_iff.1 hi') s]
    exact (h1 s).2
  · have hi' : ¬ IntegrableOn G D' X.μ := fun h => hi (integrable_pi_iff.2 fun s => (h2 s).1 (integrable_pi_iff.1 h s))
    rw [integral_undef hi, integral_undef hi']

end ArtinGaloisProofs.AlternatingMapIntegrals
