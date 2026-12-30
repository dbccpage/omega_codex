import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.HolomorphicSmooth
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.OmegaClosedThetaDecay

def IsDivergenceAdmissible {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (n : ℕ)
    (β : X.H → FiniteAdelicGeneralLinear₂ K N → X.H [⋀^Fin n]→L[ℝ] ℂ) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (β · a) X.cone) ∧
  (∀ g, ∀ x ∈ X.cone, ∀ a v, β (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = β x a v) ∧
  (∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, β x (a * u) = β x a) ∧
  (∃ (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)), IsCompact C ∧ C ⊆ X.cone ∧ ∀ x ∈ X.cone, ∀ a, β x a ≠ 0 →
    ∃ g, ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, ∃ a₀ ∈ A, ∃ u ∈ X.U, x = r • X.act g x₀ ∧ a = iK K N g * a₀ * u) ∧
  (∀ C ⊆ X.cone, IsCompact C → ∀ a, ∃ c : ℝ, ∀ x ∈ C, ∀ r : ℝ, 0 < r → ‖β (r • x) a‖ * r ^ n ≤ c * min r r⁻¹ ∧
    ‖fderiv ℝ (β · a) (r • x)‖ * r ^ (n + 1) ≤ c * min r r⁻¹)

def OmegaDerivUnderIntegral : Prop := Hyp → OmegaIntegrableSmooth → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) D φ (η : X.ValuedDifferentialForm X.q),
  X.IsStrictFundamentalDomain D → X.Closed false η → X.IsTest φ → ∀ a v, ∀ x ∈ X.cone, ∀ w : X.H,
    IntegrableOn (fun z => fderiv ℝ (fun y => omI X φ η y a v z) x w) D X.μ ∧
    fderiv ℝ (fun y => ∫ z in D, omI X φ η y a v z ∂X.μ) x w =
      ∫ z in D, fderiv ℝ (fun y => omI X φ η y a v z) x w ∂X.μ

def OmegaLeibniz : Prop := Hyp → OmegaIntegrandAlternating → OmegaIntegrableSmooth → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) D φ
  (η : X.ValuedDifferentialForm X.q), X.IsStrictFundamentalDomain D → X.Closed false η → X.IsTest φ → ∀ a, ∀ x ∈ X.cone, ∀ (v : Fin (X.q + 1) → X.H) (k : X.δ),
  ∃ n, ∃ (o : Fin (n + 1) ≃ X.ι) (β : X.H → FiniteAdelicGeneralLinear₂ K N → X.H [⋀^Fin n]→L[ℝ] ℂ), IsDivergenceAdmissible X n β ∧
    ∀ z : X.Z, z.1 ∈ X.cone → (∑ i : Fin (X.q + 1), (-1 : ℤ) ^ i.val •
      fderiv ℝ (fun y => omI X φ η y a (i.removeNth v) z) x (v i)) k =
        extDeriv (β · z.2.out) z.1 fun i => X.e (o i)

def ThD : Prop := AllJ fun J _ _ α => ContDiffOn ℝ ∞ (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2)
    (Dom J ×ˢ Set.univ) ∧ ∀ C ⊆ Dom J, IsCompact C → ∀ (k M : ℕ) (b : ℝ), ∃ c : ℝ, ∀ H ∈ C, ∀ A, ‖A‖ ≤ b → ∀ r : ℝ, 0 < r →
  ‖iteratedFDeriv ℝ k (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2) (r • H, A)‖ ≤ c * min r r⁻¹ ^ M
def ThetaDecayOfHolomorphic : Prop := T1a → ThetaDecayAtZero → HolomorphicImpliesSmooth → ThD
def OmegaDerivOfThetaDecay : Prop := ThD → OmegaDerivUnderIntegral
def OmegaIntegrableOfThetaDecay : Prop := ThD → OmegaIntegrableSmooth
def OmegaLeibnizOfThetaDecay : Prop := ThD → OmegaLeibniz
def OmegaClosedOfLeibniz : Prop := OmegaDerivUnderIntegral → OmegaLeibniz → OmegaClosed
def BeT : Prop := ThD → BeH
end ArtinGalois.OmegaClosedThetaDecay
