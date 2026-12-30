import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormEquivariance.IntegrandAlternation
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.AlternatingMapIntegrals
open ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma single_dotProduct_mulVec_single₃ (Q : Matrix X.δ X.δ ℂ) (s t : X.δ) : Pi.single s 1 ⬝ᵥ Q *ᵥ Pi.single t 1 = Q s t := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

def ThetaSumValue (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (a a' : FiniteAdelicGeneralLinear₂ K N) (x y : X.H) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (w : X.ι ⊕ Fin X.q → X.H × X.H) : X.δ → ℂ :=
  fun s => ∑ t, (β fun i => (w (.inr i)).2) t * ((-1) ^ (X.Φ.card * (N * (N - 1) / 2)) *
    theta (X.frac P φ a a' (Pi.single s 1) (Pi.single t 1)) (X.form x y) fun i => X.formDerivative x y (w (.inl i)))

lemma hasSum_F (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x y : X.H}
    (hx : x ∈ X.cone) (hy : y ∈ X.cone) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (w : X.ι ⊕ Fin X.q → X.H × X.H) :
    HasSum (fun l => sc X φ a a' x y l • ThetaTermMultilinear X x y l β w) (ThetaSumValue X P φ a a' x y β w) := by
  refine Pi.hasSum.2 fun s => ?_
  have h := fun t : X.δ => ((((hP K N X).2 P φ a a' (Pi.single s 1) (Pi.single t 1) hPol hφ).2 x hx y hy).2
    fun i => w (.inl i)).mul_left ((β fun i => (w (.inr i)).2) t)
  refine (hasSum_sum (s := Finset.univ) fun t _ => h t).congr_fun fun l => ?_
  simp only [Pi.smul_apply, Fl_eq_det_smul_mulVec, smul_eq_mul, sc, single_dotProduct_mulVec_single₃]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

def AlternatedThetaSumValue (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (a a' : FiniteAdelicGeneralLinear₂ K N) (x y : X.H) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (w : X.ι ⊕ Fin X.q → X.H × X.H) : X.δ → ℂ :=
  ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) • ThetaSumValue X P φ a a' x y β (fun j => w (τ j))

lemma hasSum_A (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x y : X.H}
    (hx : x ∈ X.cone) (hy : y ∈ X.cone) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (w : X.ι ⊕ Fin X.q → X.H × X.H) :
    HasSum (fun l => sc X φ a a' x y l • ThetaTermAlternation X x y l β w) (AlternatedThetaSumValue X P φ a a' x y β w) := by
  simp only [Al_eq_sum_sign_smul_Fl, Finset.smul_sum, AlternatedThetaSumValue]
  refine hasSum_sum fun τ _ => ?_
  simp only [smul_comm (sc X φ a a' x y _) ((Equiv.Perm.sign τ : ℤ) : ℂ)]
  exact (hasSum_F X hP hPol hφ a a' hx hy β _).const_smul _

lemma summable_A (hP : PullbackHasSum) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x y : X.H}
    (hx : x ∈ X.cone) (hy : y ∈ X.cone) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (w : X.ι ⊕ Fin X.q → X.H × X.H) :
    Summable (fun l => sc X φ a a' x y l • ThetaTermAlternation X x y l β w) :=
  (hasSum_A X hP (hP K N X).1.choose_spec hφ a a' hx hy β w).summable

lemma isUnit_det_hm {x : X.H} (hx : x ∈ X.cone) (σ : X.Φ) : IsUnit (hm (x σ)).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (hx σ).isUnit

lemma du_radial_eq_zero {x : X.H} (hx : x ∈ X.cone) (y : X.H) (l : GL (Fin N) K) (σ : X.Φ) : X.du x y l (x, y) σ = 0 := by
  simp only [Setup.du, Setup.u]
  rw [Matrix.mul_assoc (hm (y σ) * _) (hm (x σ))⁻¹ (hm (x σ)), Matrix.nonsing_inv_mul _ (isUnit_det_hm X hx σ),
    Matrix.mul_one, sub_self]

lemma Fl_eq_zero_of_radial {x y : X.H} (hx : x ∈ X.cone) (l : GL (Fin N) K) {β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)}
    (hβ : ∀ u : Fin X.q → X.H, ∀ k, u k = y → β u = 0) (w : X.ι ⊕ Fin X.q → X.H × X.H) (j : X.ι ⊕ Fin X.q)
    (hj : w j = (x, y)) : ThetaTermMultilinear X x y l β w = 0 := by
  rw [Fl_eq_det_smul_mulVec]
  cases j with
  | inl i =>
    rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j' => by simp [hj, du_radial_eq_zero X hx]), zero_smul]
  | inr k =>
    rw [hβ _ k (by simp [hj]), Matrix.mulVec_zero, smul_zero]

lemma e_sum (y : X.H) : ∑ k, (HermitianSpaceBasis X).repr y k • X.e k = y := by
  conv_rhs => rw [← (HermitianSpaceBasis X).sum_repr y]
  simp only [BH_apply_eq_e]

lemma Al_gv_eq_zero_of_radial {x y : X.H} (hx : x ∈ X.cone) (l : GL (Fin N) K) {β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)}
    (hβ : ∀ u : Fin X.q → X.H, ∀ k, u k = y → β u = 0) (v : Fin X.q → X.H) (i : Fin X.q) (hv : v i = x) :
    ThetaTermAlternation X x y l β (gv X v) = 0 := by
  let L := (ThetaTermAlternation X x y l β).toMultilinearMap.toLinearMap (gv X v) (.inr i)
  have hL : ∀ m, L m = ThetaTermAlternation X x y l β (Function.update (gv X v) (.inr i) m) := fun m => rfl
  have hg : Function.update (gv X v) (.inr i) (x, 0) = gv X v := by
    rw [Function.update_eq_self_iff]; simp [gv, hv]
  have hdec : ((x, 0) : X.H × X.H) = (x, y) - ∑ k, (HermitianSpaceBasis X).repr y k • ((0 : X.H), X.e k) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, e_sum, sub_self]
  have h1 : L (x, y) = 0 := by
    rw [hL]
    exact alt_zero _ (x, y) (fun w j hj => Fl_eq_zero_of_radial X hx l hβ w j hj) _ (.inr i) (by simp)
  have h2 : ∀ k, L ((0 : X.H), X.e k) = 0 := fun k => by
    rw [hL]
    refine (ThetaTermAlternation X x y l β).map_eq_zero_of_eq _ (i := .inl k) (j := .inr i) ?_ (by simp)
    simp [gv]
  rw [← hg, ← hL, hdec, map_sub, map_sum, h1]
  simp only [map_smul, h2, smul_zero, Finset.sum_const_zero, sub_zero]

def omA (hP : PullbackHasSum) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (x : X.H) (hx : x ∈ X.cone)
    (a : FiniteAdelicGeneralLinear₂ K N) (z : X.Z) (hz : z.1 ∈ X.cone) : X.H [⋀^Fin X.q]→ₗ[ℝ] (X.δ → ℂ) :=
  cO X • insertRight (alternatingTsum (fun l => sc X φ a z.2.out x z.1 l • ThetaTermAlternation X x z.1 l (η z.1 z.2.out))
    fun w => summable_A X hP hφ a z.2.out hx hz _ w) (fun i => ((0 : X.H), X.e i)) (LinearMap.inl ℝ X.H X.H)

lemma omA_apply (hP : PullbackHasSum) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (x : X.H)
    (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (z : X.Z) (hz : z.1 ∈ X.cone) (v : Fin X.q → X.H) :
    omA X hP hφ η x hx a z hz v = omI X φ η x a v z := by
  rw [omI_eq]
  rfl

theorem omegaIntegrandAlternating' : OmegaIntegrandAlternating := by
  intro H K _ _ N X φ η hη hφ x hx z hz a
  have hP : PullbackHasSum := H.2.2.2.2.1
  refine ⟨⟨⟨⟨(omA X hP hφ η x hx a z hz).toMultilinearMap, cont_alt _⟩,
    (omA X hP hφ η x hx a z hz).map_eq_zero_of_eq'⟩, fun v => omA_apply X hP hφ η x hx a z hz v⟩, fun v i hv => ?_⟩
  rw [omI_eq]
  have h0 : ∀ l, sc X φ a z.2.out x z.1 l • ThetaTermAlternation X x z.1 l (η z.1 z.2.out) (gv X v) = 0 := fun l => by
    rw [Al_gv_eq_zero_of_radial X hx l (fun u k hk => hη.basic z.1 hz z.2.out u k hk) v i hv, smul_zero]
  simp only [h0, tsum_zero, smul_zero]

end ArtinGaloisProofs.AlternatingMapIntegrals
