import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.ThetaDerivativeBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def wτ (v : Fin X.q → X.H) (τ : Equiv.Perm (X.ι ⊕ Fin X.q)) : X.ι → X.H × X.H := fun i => ThetaFormArgumentVectors X v (τ (.inl i))

def ηv (η : X.ValuedDifferentialForm X.q) (v : Fin X.q → X.H) (τ : Equiv.Perm (X.ι ⊕ Fin X.q)) (z : X.Z) : X.δ → ℂ :=
  η z.1 z.2.out (fun i => (ThetaFormArgumentVectors X v (τ (.inr i))).2)

def αf (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (s t : X.δ) : Frac X.ι :=
  X.frac P φ a a' (Pi.single s 1) (Pi.single t 1)

def sg : ℂ := (-1 : ℂ) ^ (X.Φ.card * (N * (N - 1) / 2))

def cf (η : X.ValuedDifferentialForm X.q) (v : Fin X.q → X.H) (τ : Equiv.Perm (X.ι ⊕ Fin X.q)) (d s t : X.δ) (z : X.Z) : ℂ :=
  (cst X)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ) * sg X * (Pi.single d 1 : X.δ → ℂ) s * ηv X η v τ z t

theorem rep (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin X.q → X.H) {x : X.H} (hx : x ∈ X.cone) (z : X.Z) (hz : z.1 ∈ X.cone) (d : X.δ) :
    omI X φ η x a v z d = ∑ τ, ∑ s, ∑ t, cf X η v τ d s t z * Θf X (αf X P φ a z.2.out s t) (wτ X v τ) z.1 x := by
  rw [omI_eq X hP hPol hφ η a v hx z hz d, omA_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h := (((hP K N X).2 P φ a z.2.out (Pi.single d 1) (ηv X η v τ z) hPol hφ).2 x hx z.1 hz).2 (wτ X v τ)
  have e : ∑' l, thetaFormPairedTerm X φ a z.2.out x z.1 (Pi.single d 1) (η z.1 z.2.out) l (fun j => ThetaFormArgumentVectors X v (τ j)) =
      sg X * theta (X.frac P φ a z.2.out (Pi.single d 1) (ηv X η v τ z)) (X.form x z.1)
        (fun i => X.formDerivative x z.1 (wτ X v τ i)) := h.tsum_eq
  rw [e, theta_bil X hP hPol hφ a z.2.out hx hz (Pi.single d 1) (ηv X η v τ z) (wτ X v τ)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [cf, Θf, αf]
  ring

def Lcd (c : ℂ) (d : X.δ) : ℂ →L[ℝ] (X.δ → ℂ) := (ContinuousLinearMap.mul ℝ ℂ c).smulRight (Pi.single d 1)

lemma Lcd_apply (c : ℂ) (d : X.δ) (u : ℂ) : Lcd X c d u = (c * u) • Pi.single d 1 := rfl

lemma Lcd_norm (c : ℂ) (d : X.δ) : ‖Lcd X c d‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  rw [Lcd_apply, norm_smul, norm_mul]
  have h1 : ‖(Pi.single d (1 : ℂ) : X.δ → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun d' => by
      by_cases h : d' = d
      · subst h; simp
      · simp [Pi.single_apply, h]
  calc ‖c‖ * ‖u‖ * ‖(Pi.single d (1 : ℂ) : X.δ → ℂ)‖ ≤ ‖c‖ * ‖u‖ * 1 := by gcongr
    _ = ‖c‖ * ‖u‖ := mul_one _

abbrev ThetaSumIndex : Type := X.δ × Equiv.Perm (X.ι ⊕ Fin X.q) × X.δ × X.δ

def gz (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (z : X.Z) (x : X.H) :
    X.δ → ℂ :=
  ∑ p : ThetaSumIndex X, Lcd X (cf X η v p.2.1 p.1 p.2.2.1 p.2.2.2 z) p.1
    (Θf X (αf X P φ a z.2.out p.2.2.1 p.2.2.2) (wτ X v p.2.1) z.1 x)

theorem thetaFormIntegrand_finite_sum (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin X.q → X.H) {x : X.H} (hx : x ∈ X.cone) (z : X.Z) (hz : z.1 ∈ X.cone) :
    omI X φ η x a v z = gz X P φ η a v z x := by
  funext d
  rw [rep X hP hPol hφ η a v hx z hz d, gz, Finset.sum_apply]
  simp only [Lcd_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb, Ne.symm hb]) (fun h => absurd (Finset.mem_univ d) h)]
  simp

end ArtinGaloisProofs.OmegaIntegrability
