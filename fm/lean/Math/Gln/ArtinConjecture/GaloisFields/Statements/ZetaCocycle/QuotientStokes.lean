import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.QuotientStokesForms

def omI {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (φ : Setup.Test (K := K) (N := N))
    (η : X.ValuedDifferentialForm X.q) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) (z : X.Z) : X.δ → ℂ :=
  (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ • ∑' l : GL (Fin N) K,
    (φ (a⁻¹ * iK K N l * z.2.out).val * cexp (-∑ σ : X.Φ, (X.u x z.1 l σ * l.val.map σ.1).trace)) •
    ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q),
      let w : _ → X.H × X.H := fun j => Sum.elim (fun i => (0, X.e i)) (fun i => (v i, 0)) (τ j)
      (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du x z.1 l (w (.inl i)) j.1 j.2.1 j.2.2).det) •
        X.Q x z.1 l *ᵥ η z.1 z.2.out fun i => (w (.inr i)).2


def QuotientStokesVanishing : Prop := ForallSetups fun K _ _ N X => ∀ D n (o : Fin (n + 1) ≃ X.ι) (β : X.H → FiniteAdelicGeneralLinear₂ K N → X.H [⋀^Fin n]→L[ℝ] ℂ), X.IsStrictFundamentalDomain D →
  (∀ a, ContDiffOn ℝ ∞ (β · a) X.cone) →
  (∀ g, ∀ x ∈ X.cone, ∀ a v, β (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = β x a v) →
  (∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, β x (a * u) = β x a) →
  (∃ (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)), IsCompact C ∧ C ⊆ X.cone ∧ ∀ x ∈ X.cone, ∀ a, β x a ≠ 0 →
    ∃ g, ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, ∃ a₀ ∈ A, ∃ u ∈ X.U, x = r • X.act g x₀ ∧ a = iK K N g * a₀ * u) →
  (∀ C ⊆ X.cone, IsCompact C → ∀ a, ∃ c : ℝ, ∀ x ∈ C, ∀ r : ℝ, 0 < r → ‖β (r • x) a‖ * r ^ n ≤ c * min r r⁻¹ ∧
    ‖fderiv ℝ (β · a) (r • x)‖ * r ^ (n + 1) ≤ c * min r r⁻¹) →
  IntegrableOn (fun z : X.Z => extDeriv (β · z.2.out) z.1 fun i => X.e (o i)) D X.μ ∧
    ∫ z in D, extDeriv (β · z.2.out) z.1 (fun i => X.e (o i)) ∂X.μ = 0
def DivergenceOfQuotient : Prop := S0 → Quo → QuotientUnfoldingLintegral → QuotientStokesVanishing
def QuotientStokesOfDivergence : Prop := QuotientStokesVanishing → StY
def Hyp : Prop := DifferentialFormLemmas ∧ T1a ∧ ThetaDecayAtZero ∧ T2 ∧ PullbackHasSum ∧ Quo ∧ QuotientUnfoldingLintegral ∧ StY ∧ S1

def OmegaIntegrandAlternating : Prop := Hyp → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) φ (η : X.ValuedDifferentialForm X.q),
  X.Closed false η → X.IsTest φ → ∀ x ∈ X.cone, ∀ z : X.Z, z.1 ∈ X.cone → ∀ a,
    (∃ f : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ), ∀ v, f v = omI X φ η x a v z) ∧
    ∀ v i, v i = x → omI X φ η x a v z = 0

def OmegaIntegrableSmooth : Prop := Hyp → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) D φ (η : X.ValuedDifferentialForm X.q),
  X.IsStrictFundamentalDomain D → X.Closed false η → X.IsTest φ → ∀ a v,
    (∀ x ∈ X.cone, IntegrableOn (omI X φ η x a v) D X.μ) ∧
    ContDiffOn ℝ ∞ (fun x => ∫ z in D, omI X φ η x a v z ∂X.μ) X.cone

def KernelIntegralEquivariant₂ : Prop := Hyp → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) D φ (η : X.ValuedDifferentialForm X.q),
  X.IsStrictFundamentalDomain D → X.Closed false η → X.IsTest φ →
    (∀ g, ∀ x ∈ X.cone, ∀ a v, ∫ z in D, omI X φ η (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) z ∂X.μ =
      X.ρ false g *ᵥ ∫ z in D, omI X φ η x a v z ∂X.μ) ∧
    ∀ r : ℝ, 0 < r → ∀ x ∈ X.cone, ∀ a v, ∫ z in D, omI X φ η (r • x) a (r • v) z ∂X.μ = ∫ z in D, omI X φ η x a v z ∂X.μ

def OmegaClosed : Prop := Hyp → QuotientStokesVanishing → OmegaIntegrandAlternating → OmegaIntegrableSmooth → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) D φ (η om : X.ValuedDifferentialForm X.q),
  X.IsStrictFundamentalDomain D → X.Closed false η → X.IsTest φ → IsKernelIntegralForm X D φ η om → X.Eqv false om →
    ∀ a, ∀ x ∈ X.cone, extDeriv (om · a) x = 0

def OmegaFubiniIdentity : Prop := Hyp → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N), ∃ ε : ℤˣ,
  ∀ X : Setup K N, Fix X X₀ → ∀ D η' η φ (om : X.ValuedDifferentialForm X.q), X.IsStrictFundamentalDomain D → X.Closed true η' → X.Closed false η →
    X.IsTest φ → IsKernelIntegralForm X D φ η om → X.ZetaIntegral D φ η' η 0 = ((ε : ℤ) : ℂ) * X.pair D η' om

def OmJ : Prop := QuotientStokesVanishing → OmegaIntegrandAlternating → OmegaIntegrableSmooth → KernelIntegralEquivariant₂ → OmegaClosed → OmegaFubiniIdentity → OmN
def BeM : Prop := QuotientStokesVanishing → OmegaIntegrandAlternating → OmegaIntegrableSmooth → BeN
end ArtinGalois.QuotientStokesForms
