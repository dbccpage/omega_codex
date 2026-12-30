import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeveralPlaceOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def St_bas : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S T u₀ δ ϖ₀ M (a : Sys k) (l : ℝ) (Θ Θβ : G k (J + 1 + 1) → ℂ) aw (v u₁ : Pl k) ϖ (α : ℂ) (μ : G k (J + 1 + 1) →₀ ℂ), 1 ≤ J → PrescribedWeightTypedVector c S T u₀ δ ϖ₀ M a Θ Θβ aw → (∀ u ∉ S, (0 : ℂ) ∉ a u ∧ ∀ z ∈ a u, ‖z‖ ≤ q u ^ l) →
  u₁ ∉ S → v ∈ T → Unif v ϖ → α ≠ 0 → IsSupportedOnEmbeddedSubgroup (insert u₁ T) μ → IsSmallerCompactInvariant v (act μ Θ) → (∀ g, (∃ h, gv u₁ g = up (J + 1).le_succ h) → mU (act μ Θ) g = 0) →
  ∃ M₁, IsModulus₂ (insert u₁ S) M₁ ∧ ∀ M₂, IsModulus₂ (insert u₁ S) M₂ → (∀ u, ‖pv u M₂.val‖ ≤ ‖pv u M₁.val‖) → ∀ X : Dat k (J + 1), X = ⟨v, ϖ, insert u₁ S, M₂, α, act μ Θ⟩ →
    X.Bas ∧ X.Dec ∧ X.Van ∧ X.HasTypeAtAuxiliaryPlace u₀ δ ϖ₀ ∧ (∀ u ∉ X.S, Sat u X.Φ (a u)) ∧ ColumnMeansVanishOn c (CentreMirabolicLocus X.S) X.Φ
def PairingVanishingFromProducts : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) c S T u₀ δ ϖ₀ M (a : Sys k) (l E : ℝ) (α : ℂ) (Θ Θβ : G k (J + 1 + 1) → ℂ) aw v u₁ u₂ u₃ p p' f₂ f₃ P₁ d₁ P₂ d₂ ϖ ϖ₁ ϖ₂ ϖ₃ (Q : ℂ[X]) (X : Dat k (J + 1)) M₂,
  (∀ S : Finset (Pl k), LevelPlaces S → ProductsExactOff S) → PrescribedWeightTypedVector c S T u₀ δ ϖ₀ M a Θ Θβ aw → PlacePolynomialChoice v S T u₁ u₂ u₃ p p' f₂ f₃ P₁ d₁ P₂ d₂ → (∀ u ∉ S, (0 : ℂ) ∉ a u ∧ ∀ z ∈ a u, ‖z‖ ≤ q u ^ l) → Unif v ϖ → Unif u₁ ϖ₁ → Unif u₂ ϖ₂ → Unif u₃ ϖ₃ →
  0 ≤ l → 0 ≤ E → Rb k E → l + E < ht v α → Nzr v a (J + 1) α → X = ⟨v, ϖ, insert u₁ S, M₂, α, op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ))⟩ → X.Bas → X.Dec → X.Van →
  (∀ g ∈ Y1 (insert u₁ S), IsAutomorphicBoundedAlongSubgroup g (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) ∧ IsAutomorphicBoundedAlongSubgroup g (op1 v ϖ P₁ (opQ u₁ ϖ₁ Q Θ))) → X.PairingVanishingAlternative T
def ExistsLocalZetaIntegralData : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (J : ℕ) (v : Pl k), (∀ S : Finset (Pl k), LevelPlaces S → ProductsExactOff S) → 1 < Module.finrank ℚ k → ∀ (a : Sys k) (S : Finset (Pl k)) (l E : ℝ) (α : ℂ), 1 ≤ J →
  (∀ S' ⊇ S, ∀ c, IsUnramifiedCharacterOff c S' → ∃ Φ : G k (J + 1 + 1) → ℂ, AA c S' a Φ) → (∀ u ∉ S, ∀ z ∈ a u, ‖z‖ ≤ q u ^ l) → 0 ≤ l → 0 ≤ E → Rb k E → l + E < ht v α → Nzr v a (J + 1) α →
  ∃ (X : Dat k (J + 1)) (T : Finset (Pl k)) (u₀ : Pl k) (δ ϖ₀ : (u₀.adicCompletion k)ˣ) (c : k) (P : MvPolynomial (Fin (J + 1)) ℂ) (Φ₀ : G k (J + 1 + 1) → ℂ), X.v = v ∧ X.α = α ∧ X.Bas ∧ X.Dec ∧ X.Van ∧ X.HasTypeAtAuxiliaryPlace u₀ δ ϖ₀ ∧
    X.v ∈ T ∧ T ⊆ X.S ∧ (∀ u ∈ T, IsSmallerCompactInvariant u X.Φ) ∧ X.PairingVanishingAlternative T ∧ (∀ u ∉ X.S, Sat u X.Φ (a u)) ∧ X.HeckePolynomialWhittakerData c P Φ₀ ∧
    ∀ β : Fin (J + 1) → ℂ, Function.Injective β → MvPolynomial.eval (fun i : Fin (J + 1) => (Finset.univ.val.map β).esymm (i.val + 1)) P ≠ 0

end GeneralLinearForms.EigenvectorFromZeros
