import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.NumberFields.JacobiSums.Valuations

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

def IsOddPlace (u : ValuationSubring (HE.Cl ℚ)) : Prop := u ≠ ⊤ ∧ u.valuation (2 : HE.Cl ℚ) = 1

def IsConjugationAndFrobeniusAtFive (c φ : HE.GK ℚ) : Prop :=
  c * c = 1 ∧ (∀ (ζ : HE.Cl ℚ) (n : ℕ), ζ ^ 2 ^ n = 1 → c ζ * ζ = 1) ∧
    ∃ u : ValuationSubring (HE.Cl ℚ), u ≠ ⊤ ∧ HE.Fr 5 φ u 1

def Q0 : Prop :=
  (∃ c φ : HE.GK ℚ, IsConjugationAndFrobeniusAtFive c φ) ∧
  (∃ (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), u ≠ ⊤ ∧ HE.Fr 17 g u 1) ∧
  ∀ (p : ℕ) (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → u ≠ ⊤ → HE.Fr p g u 1 →
    u.valuation (p : HE.Cl ℚ) < 1 ∧
    ∀ h : HE.GK ℚ, ∃ u' : ValuationSubring (HE.Cl ℚ), u' ≠ ⊤ ∧ HE.Fr p (h * g * h⁻¹) u' 1

def QuadraticCharacterTrivial : Prop :=
  ∀ (c φ : HE.GK ℚ) (ψ : HE.GK ℚ →* ℤˣ), IsConjugationAndFrobeniusAtFive c φ → IsOpen (ψ.ker : Set (HE.GK ℚ)) →
    (∀ (i : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), IsOddPlace u → HE.InertAt i u → ψ i = 1) →
    ψ c = 1 → ψ φ = 1 → ψ = 1

def TwoPowerCocycleStatement : Prop :=
  ∀ (c φ : HE.GK ℚ) (i₀ : HE.Cl ℚ) (n : ℕ) (D : HE.GK ℚ → ZMod (2 ^ n)) (U : Set (HE.GK ℚ)),
    IsConjugationAndFrobeniusAtFive c φ → i₀ ^ 2 = -1 →
    (∀ g h : HE.GK ℚ, g i₀ = i₀ → h i₀ = i₀ → D (g * h) = D g + D h) → IsOpen U → 1 ∈ U →
    (∀ g ∈ U, D g = 0) →
    (∀ (i : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), IsOddPlace u → HE.InertAt i u → D i = 0) →
    D φ = 0 → D (c * φ * c) = 0 → ∀ g : HE.GK ℚ, g i₀ = i₀ → D g = 0

section

variable {M : Type} [Field M] (κ : HE.Cl ℚ →+* M) (σ : HE.GK ℚ →* RingAut M)

def Kv (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (g : HE.GK ℚ) : Prop :=
  (∀ a, κ a ∈ V ↔ a ∈ u) ∧ ∀ y, σ g y ∈ V ↔ y ∈ V

def IsSquareResidueAtPlace (w : M) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (g : HE.GK ℚ)
    (γ : HE.Cl ℚ) : Prop :=
  Kv κ σ u V g ∧ V.valuation (w ^ 2 - κ γ) < 1 ∧ u.valuation γ = 1 ∧ u.valuation (1 - γ) = 1

def TowerAtTwoHypotheses (c φ : HE.GK ℚ) (w : M) : Prop :=
  IsConjugationAndFrobeniusAtFive c φ ∧ (∀ g a, σ g (κ a) = κ (g a)) ∧ (∀ y, IsOpen {g | σ g y = y}) ∧
  (∀ g, σ g (w ^ 2) = w ^ 2) ∧ σ c w = -w ∧
  (∀ (n : ℕ) (τ : M), τ ^ 2 ^ n = (1 - w) / (1 + w) →
    (∃ y, y ^ 2 = τ) ∧ ∀ m : ℕ, ∃ y, y ^ 2 ^ m = 1 - τ) ∧
  (∀ (i : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), IsOddPlace u → HE.InertAt i u →
    (∃ V : ValuationSubring M, Kv κ σ ⊤ V i ∧ V.valuation (w ^ 2 - 1) < 1) ∧
    ∃ V : ValuationSubring M, Kv κ σ ⊤ V i ∧ w ∉ V) ∧
  ∀ (p : ℕ) (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → p % 4 = 1 → u ≠ ⊤ →
    HE.Fr p g u 1 → ∃ (V : ValuationSubring M) (γ : HE.Cl ℚ), IsSquareResidueAtPlace κ σ w u V g γ

def IsSquareRootTower (w : M) (a : HE.Cl ℚ) (θ : ℕ → M) : Prop :=
  θ 0 * κ a = (1 - w) / (1 + w) ∧ ∀ n, θ (n + 1) ^ 2 = θ n

end

def A0 : Prop :=
  (∀ (u : ValuationSubring (HE.Cl ℚ)) (ζ : HE.Cl ℚ) (n : ℕ), u.valuation (2 : HE.Cl ℚ) = 1 →
    ζ ^ 2 ^ n = 1 → ζ ≠ 1 → u.valuation (1 - ζ) = 1) ∧
  ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M),
    (∀ a, κ a ∈ V ↔ a ∈ u) →
    (∀ a, V.valuation (κ a) < 1 ↔ u.valuation a < 1) ∧
    ∀ (y : M) (m : ℕ), 1 ≤ m → ∀ a ∈ u, V.valuation (y ^ m - κ a) < 1 →
      ∃ γ ∈ u, γ ^ m = a ∧ V.valuation (y - κ γ) < 1

def TowerSignCharacterExists : Prop :=
  ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : HE.GK ℚ →* RingAut M) (c φ : HE.GK ℚ) (w : M),
    TowerAtTwoHypotheses κ σ c φ w →
  ∃ ε : HE.GK ℚ →* ℤˣ, (∀ g, σ g w = ((ε g : ℤ) : M) * w) ∧
    (∀ d : HE.Cl ℚ, d ^ 2 = -1 ∧ ε φ = 1 ∨ d ^ 2 = -2 ∧ ε φ = -1 →
      ∀ g : HE.GK ℚ, g d = ((ε g : ℤ) : HE.Cl ℚ) * d) ∧
    ∀ (a : HE.Cl ℚ) (θ : ℕ → M), a ^ 4 = 1 → (∀ g : HE.GK ℚ, g a = a ^ (ε g : ℤ)) → IsSquareRootTower κ w a θ →
      (∀ n, σ φ (θ n) = θ n ^ (ε φ : ℤ)) → ∀ g n, σ g (θ n) = θ n ^ (ε g : ℤ)

def A1 : Prop :=
  ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : HE.GK ℚ →* RingAut M) (c φ : HE.GK ℚ) (w : M),
    TowerAtTwoHypotheses κ σ c φ w →
  ∃ (i₀ : HE.Cl ℚ) (θ : ℕ → M),
    i₀ ^ 2 = -1 ∧ IsSquareRootTower κ w i₀ θ ∧ ∀ g : HE.GK ℚ, g i₀ = i₀ → ∀ n, σ g (θ n) = θ n

def A2 : Prop :=
  ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : HE.GK ℚ →* RingAut M) (c φ : HE.GK ℚ) (w : M),
    TowerAtTwoHypotheses κ σ c φ w →
  ∀ (i₀ : HE.Cl ℚ) (θ : ℕ → M),
    (i₀ ^ 2 = -1 ∧ IsSquareRootTower κ w i₀ θ ∧ ∀ g : HE.GK ℚ, g i₀ = i₀ → ∀ n, σ g (θ n) = θ n) →
    ∀ n : ℕ, ∃ f : HE.Cl ℚ → M,
      (∀ ζ, ζ ^ 2 ^ n = i₀ → f ζ ^ 2 ^ (n + 2) * (1 - κ ζ) = 1 - κ ζ * θ n) ∧
      ∀ g : HE.GK ℚ, g i₀ = i₀ → ∃ r : HE.Cl ℚ → ℕ,
        (∀ ζ, ζ ^ 2 ^ n = i₀ → σ g (f ζ) = κ (g ζ) ^ r ζ * f (g ζ)) ∧
        2 ^ (n + 2) ∣ ∑ᶠ ζ ∈ {ζ : HE.Cl ℚ | ζ ^ 2 ^ n = i₀}, r ζ

def A3 : Prop :=
  ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : HE.GK ℚ →* RingAut M) (c φ : HE.GK ℚ) (w : M),
    TowerAtTwoHypotheses κ σ c φ w →
  ∀ (p : ℕ) (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (γ : HE.Cl ℚ),
    p.Prime → p % 4 = 1 → u ≠ ⊤ → HE.Fr p g u 1 → IsSquareResidueAtPlace κ σ w u V g γ → u.valuation (γ + 1) < 1

def QuadraticCharacterAtTwoImplication : Prop := A0 → Q0 → QuadraticCharacterTrivial → TwoPowerCocycleStatement
def TowerSignCharacterOfQuadratic : Prop := A0 → Q0 → QuadraticCharacterTrivial → TowerSignCharacterExists
def ArithmeticAtTwoFirstImplication : Prop := A0 → Q0 → TowerSignCharacterExists → A1
def ArithmeticAtTwoSecondImplication : Prop := A0 → Q0 → TwoPowerCocycleStatement → A2
def ArithmeticAtTwoThirdImplication : Prop := A0 → Q0 → BrumerPadicLogarithms.Sep → A1 → A2 → A3

end TwoAdicTowerPoints
end G
end PadicSections
