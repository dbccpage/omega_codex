import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.IntegrabilityReduction
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def thv (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (a a' : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) : ℂ :=
  ((X.q'.factorial * (Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
  ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q),
    let v : _ → X.H × X.H := fun j => Sum.elim (fun i => (X.e i, 0)) (fun i => (0, X.e i)) (X.b₂ (τ j))
    ((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog x (v (.inl ())).1 *
      ((-1) ^ (X.Φ.card * (N * (N - 1) / 2)) * theta (X.frac P φ a a' (α fun i => (v (.inr (.inl i))).1)
        (β fun i => (v (.inr (.inr (.inr i)))).2)) (X.form x x') fun i => X.formDerivative x x' (v (.inr (.inr (.inl i)))))

theorem hasSum_ker (hP : PullbackHasSum) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hPol : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    HasSum (fun l : GL (Fin N) K => φ (a⁻¹ * iK K N l * a').val * X.ker x x' l α β) (thv X P φ a a' x x' α β) := by
  have hτ := fun τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ X.ι ⊕ Fin X.q) =>
    let v : _ → X.H × X.H := fun j => Sum.elim (fun i => (X.e i, 0)) (fun i => (0, X.e i)) (X.b₂ (τ j))
    ((((hP K N X).2 P φ a a' (α fun i => (v (.inr (.inl i))).1) (β fun i => (v (.inr (.inr (.inr i)))).2)
      hPol hφ).2 x hx x' hx').2 fun i => v (.inr (.inr (.inl i)))).mul_left
      (((X.q'.factorial * (Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog x (v (.inl ())).1)
  convert hasSum_sum (s := Finset.univ) (fun τ _ => hτ τ) using 1
  · funext l
    simp only [Setup.ker, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  · simp only [thv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring

def ThInt : Prop := T1a → ThetaDecayAtZero → PullbackHasSum → Quo → QuotientUnfoldingLintegral → ForallSetupsDomainsForms fun _ _ _ _ X D η' η => ∀ φ, X.IsTest φ → ∀ P, X.IsPol P →
  ∀ s : ℂ, IntegrableOn (fun z : X.Z × X.Z => ((X.m z.2 / X.m z.1 : ℝ) : ℂ) ^ s *
    thv X P φ z.1.2.out z.2.2.out z.1.1 z.2.1 (η' z.1.1 z.1.2.out) (η z.2.1 z.2.2.out)) (X.slab D ×ˢ D) (X.μ.prod X.μ)

theorem zetaIntegrandIntegrableOn_of_thInt (h : ThInt) : ZetaIntegrandIntegrableOn := by
  intro h1 h2 h3 h4 h5 K _ _ N X D η' η hD h' hη φ hφ s
  obtain ⟨P, hPol⟩ := (h3 K N X).1
  refine (h h1 h2 h3 h4 h5 K N X D η' η hD h' hη φ hφ P hPol s).congr_fun (fun z hz => ?_)
    ((measurableSet_slab_of_isFD X hD).prod hD.1)
  simp only [Setup.itg]
  congr 1
  exact ((hasSum_ker X h3 P hPol φ hφ _ _ (hD.2.1 _ hz.1.1) (hD.2.1 _ hz.2) _ _).tsum_eq).symm

theorem s1M_of_thInt (h : ThInt) : S1M := s1M_of_zetaIntegrandIntegrableOn (zetaIntegrandIntegrableOn_of_thInt h)

end ArtinGaloisProofs.ThetaIntegralHolomorphy
