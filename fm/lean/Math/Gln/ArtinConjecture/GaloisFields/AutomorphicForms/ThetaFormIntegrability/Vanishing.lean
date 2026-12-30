import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.FiniteThetaSum
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma good_of (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) (s t : X.δ) :
    Good (αf X P φ a a' s t) :=
  ((hP K N X).2 P φ a a' (Pi.single s 1) (Pi.single t 1) hPol hφ).1

lemma dom_of (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a : FiniteAdelicGeneralLinear₂ K N) :
    ∀ x ∈ X.cone, ∀ y ∈ X.cone, (fun i j => X.form x y i j) ∈ Dom X.ι := fun x hx y hy =>
  (((hP K N X).2 P φ a a 0 0 hPol hφ).2 x hx y hy).1

theorem gz_contDiff_of_isPol (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin X.q → X.H) (z : X.Z) (hz : z.1 ∈ X.cone) : ContDiffOn ℝ ∞ (gz X P φ η a v z) X.cone := by
  unfold gz
  exact ContDiffOn.sum fun p _ => (Lcd X _ _).contDiff.comp_contDiffOn
    (contDiffOn_thetaFun X hD (good_of X hP hPol hφ a _ _ _) (dom_of X hP hPol hφ a) _ hz)

theorem contDiffOn_omI (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin X.q → X.H) (z : X.Z) (hz : z.1 ∈ X.cone) :
    ContDiffOn ℝ ∞ (fun x => omI X φ η x a v z) X.cone :=
  (gz_contDiff_of_isPol X hD hP hPol hφ η a v z hz).congr fun x hx => thetaFormIntegrand_finite_sum X hP hPol hφ η a v hx z hz

theorem omI_iter (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin X.q → X.H) (z : X.Z) (hz : z.1 ∈ X.cone) {x : X.H} (hx : x ∈ X.cone) (k : ℕ) :
    iteratedFDeriv ℝ k (fun x => omI X φ η x a v z) x = iteratedFDeriv ℝ k (gz X P φ η a v z) x := by
  have h : (fun x => omI X φ η x a v z) =ᶠ[nhds x] gz X P φ η a v z := by
    filter_upwards [(cone_open X).mem_nhds hx] with y hy
    exact thetaFormIntegrand_finite_sum X hP hPol hφ η a v hy z hz
  exact (h.iteratedFDeriv ℝ k).eq_of_nhds

theorem gz_iterated_bound_of_isPol (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin X.q → X.H) (z : X.Z) (hz : z.1 ∈ X.cone) {x : X.H} (hx : x ∈ X.cone) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (gz X P φ η a v z) x‖ ≤ ∑ p : ThetaSumIndex X, ‖cf X η v p.2.1 p.1 p.2.2.1 p.2.2.2 z‖ *
      ‖iteratedFDeriv ℝ k (Θf X (αf X P φ a z.2.out p.2.2.1 p.2.2.2) (wτ X v p.2.1) z.1) x‖ := by
  have hcd : ∀ p : ThetaSumIndex X, ContDiffAt ℝ ∞ (Θf X (αf X P φ a z.2.out p.2.2.1 p.2.2.2) (wτ X v p.2.1) z.1) x :=
    fun p => (contDiffOn_thetaFun X hD (good_of X hP hPol hφ a _ _ _) (dom_of X hP hPol hφ a) _ hz).contDiffAt
      ((cone_open X).mem_nhds hx)
  unfold gz
  rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ) (f := fun (p : ThetaSumIndex X) x =>
    Lcd X (cf X η v p.2.1 p.1 p.2.2.1 p.2.2.2 z) p.1 (Θf X (αf X P φ a z.2.out p.2.2.1 p.2.2.2) (wτ X v p.2.1) z.1 x))
    fun p _ => ((Lcd X _ _).contDiff.contDiffAt.comp x (hcd p)).of_le (by exact_mod_cast le_top)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine ((Lcd X _ _).norm_iteratedFDeriv_comp_left (hcd p) (by exact_mod_cast le_top)).trans ?_
  gcongr
  exact Lcd_norm X _ _

theorem omI_zero (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin X.q → X.H) (z : X.Z) (hz : z.1 ∈ X.cone) (h0 : η z.1 z.2.out = 0) {x : X.H} (hx : x ∈ X.cone) :
    omI X φ η x a v z = 0 := by
  rw [thetaFormIntegrand_finite_sum X hP hPol hφ η a v hx z hz]
  unfold gz
  refine Finset.sum_eq_zero fun p _ => ?_
  simp [cf, ηv, h0, Lcd_apply]

end ArtinGaloisProofs.OmegaIntegrability
