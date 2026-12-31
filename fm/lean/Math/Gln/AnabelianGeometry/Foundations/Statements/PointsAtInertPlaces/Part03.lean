import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.UniformiserRootInertia
import Gln.AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.CayleyMap

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def InertPlaceElementCondition (n : ℕ) (A : Set (HE.Cl ℚ)) (τ : HE.Cl ℚ) (h : HE.GK ℚ) (R : ℕ) : Prop :=
  ∃ (f : HE.Cl ℚ → HE.Cl ℚ) (r : HE.Cl ℚ → ℕ),
    (∀ ζ ∈ A, f ζ ^ 2 ^ (n + 1) * (1 - ζ) = 1 - ζ * τ ∧ h (f ζ) = h ζ ^ r ζ * f (h ζ)) ∧
      R = ∑ᶠ ζ ∈ A, r ζ

def TwoPowerResidueClass (n : ℕ) (A : Set (HE.Cl ℚ)) (τ : HE.Cl ℚ) (h : HE.GK ℚ) : ZMod (2 ^ (n + 1)) :=
  Classical.epsilon fun d => ∃ R, InertPlaceElementCondition n A τ h R ∧ d = (R : ZMod (2 ^ (n + 1)))

def IsStableRootsOfNegOne (n : ℕ) (A : Set (HE.Cl ℚ)) (τ : HE.Cl ℚ) (h : HE.GK ℚ) : Prop :=
  (∀ ζ ∈ A, ζ ^ 2 ^ n = -1 ∧ h ζ ∈ A) ∧ h τ = τ ∧ τ ^ 2 ^ n ≠ -1

def HS (X : ℕ → Set (HE.Cl ℚ) → HE.Cl ℚ → HE.GK ℚ → Prop) : Prop :=
  ∀ n A τ h, IsStableRootsOfNegOne n A τ h → X n A τ h

def E1 : Prop := HS fun n A τ h => (∃ R, InertPlaceElementCondition n A τ h R) ∧
  ∀ R, InertPlaceElementCondition n A τ h R → TwoPowerResidueClass n A τ h = (R : ZMod (2 ^ (n + 1)))

def E2 : Prop := HS fun n A τ h => TwoPowerResidueClass n A 1 h = 0 ∧ TwoPowerResidueClass n A τ (h * h) = 2 * TwoPowerResidueClass n A τ h ∧
  ∀ γ : HE.GK ℚ, (∀ ζ ∈ A, γ ζ = ζ) → TwoPowerResidueClass n A (γ τ) (γ * h * γ⁻¹) = TwoPowerResidueClass n A τ h

def E3 : Prop := HS fun n A τ h => 1 ≤ n → τ ≠ 0 → (∀ ζ ∈ A, ζ⁻¹ ∈ A) →
  TwoPowerResidueClass n A τ h + TwoPowerResidueClass n A τ⁻¹ h = 0

def E4 : Prop := HS fun n A τ h => 1 ≤ n → ∀ δ : HE.Cl ℚ, h δ = -δ →
  ((∀ ζ ∈ A, -ζ ∈ A) → δ ^ 2 = ∏ᶠ ζ ∈ A, (1 - ζ * τ) → TwoPowerResidueClass n A (-τ) h ≠ TwoPowerResidueClass n A τ h) ∧
  (δ ^ 2 * ∏ᶠ ζ ∈ A, (1 - ζ) = ∏ᶠ ζ ∈ A, (1 - ζ * τ) → 2 * TwoPowerResidueClass n A τ h ≠ 0)

def SmallPrimesPlaceCondition {M : Type} [Field M] (κ : HE.Cl ℚ →+* M) {W : Subgroup (HE.GK ℚ)} (σ : W →* RingAut M) (T : M) :
    Prop :=
  ∀ p ∈ ({3, 5, 7} : Set ℕ), ∀ u : ValuationSubring (HE.Cl ℚ), u.valuation (p : HE.Cl ℚ) < 1 →
    ∃ φ, HE.Fr p φ u 1 ∧ ∀ h : HE.GK ℚ, ∃ (V : ValuationSubring M) (a : HE.Cl ℚ),
      u.valuation a = 1 ∧ u.valuation (1 - a) = 1 ∧
      ∀ g : W, g.1 = h * φ * h⁻¹ ∨ g.1 = h * (φ * φ) * h⁻¹ → Kx κ σ (HE.act h u) V g T (h a)

def IsFixedIntegralUnitPoint (u : ValuationSubring (HE.Cl ℚ)) (n : ℕ) (h : HE.GK ℚ) (τ : HE.Cl ℚ) : Prop :=
  τ ∈ u ∧ h τ = τ ∧ u.valuation (1 + τ ^ 2 ^ n) = 1

def HoldsForIndexTwoData (X : ∀ (W : Subgroup (HE.GK ℚ)), HE.GK ℚ → HE.GK ℚ → ∀ (M : Type) [Field M],
    (HE.Cl ℚ →+* M) → (W →* RingAut M) → M → Prop) : Prop :=
  ∀ (W : Subgroup (HE.GK ℚ)) (γ c : HE.GK ℚ), IsIndexTwoSubgroupData W γ c →
    ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : W →* RingAut M) (T : M), IsCompatibleSmoothAction S₂ κ σ T → SmallPrimesPlaceCondition κ σ T →
      X W γ c M κ σ T

def U0 : Prop := HoldsForIndexTwoData fun _ _ _ M _ κ σ T => ∀ (k j l : ℕ) (y θ : M), y = T ∨ y = 1 - T →
  IsFixedRootOfQuotient κ σ (2 ^ k) ((-1) ^ j * 2 ^ l) y θ →
    ∀ n : ℕ, ∃ (j' m : ℕ) (θ' : M), IsFixedRootOfQuotient κ σ (2 ^ n) ((-1) ^ j' * 2 ^ m) θ θ'

def U1 : Prop := HoldsForIndexTwoData fun W _ _ M _ κ σ _ => ∀ (p f m : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ))
  (V : ValuationSubring M) (y : M) (a : HE.Cl ℚ), HE.Fr p g.1 u f → 1 ≤ p → 1 ≤ m →
    Kx κ σ u V g (y ^ m) a → u.valuation a = 1 → σ g y = y → V.valuation (y ^ (p ^ f - 1) - 1) < 1

def U3 : Prop := HoldsForIndexTwoData fun _ _ _ M _ κ σ T =>
  (∃ y θ : M, (y = T ∨ y = 1 - T ∨ y * T = T - 1) ∧ IsFixedRootOfQuotient κ σ 2 (-1) y θ) ∧
    ∀ θ : M, IsFixedRootOfQuotient κ σ 2 (-1) T θ → ∃ θ' : M, IsFixedRootOfQuotient κ σ 4 (-1) T θ'

def U4 : Prop := HoldsForIndexTwoData fun W _ _ M _ κ σ T => ∀ (H : Subgroup (HE.GK ℚ)) (n : ℕ) (A : Set (HE.Cl ℚ)) (θ : M),
  IsOpen (H : Set (HE.GK ℚ)) → H ≤ W → θ ^ 2 ^ n = -T → (∀ g : W, g.1 ∈ H → σ g θ = θ) →
  (∀ ζ ∈ A, ζ ^ 2 ^ n = -1 ∧ ∀ h ∈ H, h ζ ∈ A) →
    ∃ D : HE.GK ℚ → ZMod (2 ^ (n + 1)), IsOpenKernelAdditiveCharacter H D ∧
      ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (τ : HE.Cl ℚ), g.1 ∈ H → IsOddPlace u →
        IsFixedIntegralUnitPoint u n g.1 τ → Kx κ σ u V g θ τ → D g.1 = TwoPowerResidueClass n A τ g.1

def U5 : Prop := HoldsForIndexTwoData fun W γ _ M _ κ σ T => ∀ (H : Subgroup (HE.GK ℚ)) (n : ℕ) (A : Set (HE.Cl ℚ)) (θ : M),
  IsOpen (H : Set (HE.GK ℚ)) → γ ∈ H → θ ^ 2 ^ n = -T → (∀ g : W, g.1 ∈ H → σ g θ = θ) →
  (∀ ζ ∈ A, ζ ^ 2 ^ n = -1 ∧ ∀ h ∈ H, h ζ ∈ A) →
    ∃ Ψ : HE.GK ℚ → ZMod (2 ^ (n + 1)), IsOpenKernelAdditiveCharacter H Ψ ∧ (∀ x ∈ H, x ∉ W → x * x = 1 → Ψ x = 0) ∧
      ∀ h ∈ H, ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (τ : HE.Cl ℚ),
        IsOddPlace u → IsFixedIntegralUnitPoint u n h τ → Kx κ σ u V g θ τ →
        (h ∉ W → g.1 = h * h → Ψ h = 2 * TwoPowerResidueClass n A τ h) ∧
        ∀ (g' : W) (V' : ValuationSubring M) (τ' : HE.Cl ℚ), g.1 = h → g'.1 = γ * h * γ⁻¹ → IsFixedIntegralUnitPoint u n h τ' →
          Kx κ σ (HE.act γ u) V' g' θ (γ τ') → Ψ h = TwoPowerResidueClass n A τ h + TwoPowerResidueClass n A τ' h

def U6 : Prop := HoldsForIndexTwoData fun _ _ _ M _ κ σ T => ∀ (n : ℕ) (θ : M), 2 ≤ n → IsFixedRootOfQuotient κ σ (2 ^ n) (-1) T θ →
  ∃ θ' : M, IsFixedRootOfQuotient κ σ (2 ^ (n + 1)) (-1) T θ'

def U7 : Prop := HoldsForIndexTwoData fun W _ _ M _ κ σ T => ∀ θ : M, IsFixedRootOfQuotient κ σ 4 (-1) T θ →
  ∀ (p : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → p % 8 = 1 → u ≠ ⊤ → HE.Fr p g.1 u 1 →
    ∃ a₀ : HE.Cl ℚ, a₀ ^ 3 = -1 ∧ ∀ (V : ValuationSubring M) (a : HE.Cl ℚ), Kx κ σ u V g T a →
      u.valuation a = 1 → u.valuation (a - a₀) < 1

def InertPointImplicationOne : Prop := E1 → E2
def InertPointImplicationTwo : Prop := E1 → E3
def InertPointImplicationThree : Prop := E1 → E4
def InertPointImplicationFour : Prop := CyclotomicUnitValuationFacts → Q1 → U0
def InertPointImplicationFive : Prop := CyclotomicUnitValuationFacts → Q1 → U1
def InertPointImplicationSix : Prop := CyclotomicUnitValuationFacts → Q1 → U0 → U1 → U3
def InertPointImplicationSeven : Prop := CyclotomicUnitValuationFacts → Q1 → E1 → U4
def InertPointReductionFour : Prop := Tr → E2 → U4 → U5
def InertPointReductionFive : Prop := CyclotomicUnitValuationFacts → Q1 → P3 → E2 → E3 → E4 → U0 → U1 → U5 → U6
def InertPointImplicationEight : Prop := CyclotomicUnitValuationFacts → Q1 → P3 → BrumerPadicLogarithms.Sep2 → V1 → E1 → E2 → U1 → U5 → U6 → U7

end UnramifiedTowerFamily
end G
end PadicSections
