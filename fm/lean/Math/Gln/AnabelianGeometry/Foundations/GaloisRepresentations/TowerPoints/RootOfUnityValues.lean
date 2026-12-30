import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerPoints.ArithmeticAtTwo
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TowerPoints.FrobeniusFixedPoints

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTowerPoints

open B HR GenusZeroSpecialisation Fin0

section

variable {M : Type} [Field M] (κ : HE.Cl ℚ →+* M) {W : Subgroup (HE.GK ℚ)} (σ : W →* RingAut M)

def Kw (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (g : W) (y : M) (γ : HE.Cl ℚ) :
    Prop :=
  (∀ a, κ a ∈ V ↔ a ∈ u) ∧ (∀ z, σ g z ∈ V ↔ z ∈ V) ∧ V.valuation (y - κ γ) < 1

def Fx (N : ℕ) (a : HE.Cl ℚ) (y θ : M) : Prop := θ ^ N * κ a = y ∧ ∀ g, σ g θ = θ

def IsSemilinearTowerAction (T : M) : Prop :=
  (∀ (g : W) a, σ g (κ a) = κ (g.1 a)) ∧ (∀ y, IsOpen {g : W | σ g y = y}) ∧ (∀ g, σ g T = T) ∧
  (∀ (n : ℕ) (τ : M), τ ^ 2 ^ n = T → (∃ y, y ^ 2 = τ) ∧ ∀ m : ℕ, ∃ y, y ^ 2 ^ m = 1 - τ) ∧
  ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsOddPlace u →
    (HE.InertAt g.1 u → (∃ V : ValuationSubring M, Kw κ σ ⊤ V g T 0) ∧
      ∃ V : ValuationSubring M, Kw κ σ ⊤ V g (T ^ 2) 1) ∧
    ∀ p : ℕ, p.Prime → HE.Fr p g.1 u 1 → ∃ (V : ValuationSubring M) (γ : HE.Cl ℚ),
      Kw κ σ u V g T γ ∧ u.valuation γ = 1 ∧ u.valuation (1 - γ) = 1

def IsRootOfUnityKummerFamily (n : ℕ) (i : HE.Cl ℚ) (θ : M) (f : HE.Cl ℚ → M) : Prop :=
  ∀ ζ : HE.Cl ℚ, ζ ^ 2 ^ n = i → f ζ ^ 2 ^ (n + 2) * (1 - κ ζ) = 1 - κ ζ * θ

def IsKummerExponentSum (n : ℕ) (i : HE.Cl ℚ) (f : HE.Cl ℚ → M) (g : W) (R : ℕ) : Prop :=
  ∃ r : HE.Cl ℚ → ℕ, (∀ ζ : HE.Cl ℚ, ζ ^ 2 ^ n = i → σ g (f ζ) = κ (g.1 ζ) ^ r ζ * f (g.1 ζ)) ∧
    R = ∑ᶠ ζ ∈ {ζ : HE.Cl ℚ | ζ ^ 2 ^ n = i}, r ζ

end

def Z0 : Prop := HoldsOverGaussianField fun i W => ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : W →* RingAut M) (T : M),
    IsSemilinearTowerAction κ σ T → ∀ (n j m : ℕ) (y θ : M), y = T ∨ y = 1 - T →
      Fx κ σ (2 ^ n) (i ^ j * (1 + i) ^ m) y θ →
      ∃ (j' m' : ℕ) (θ' : M), j' < 2 ∧ m' < 2 ∧ Fx κ σ 2 (i ^ j' * (1 + i) ^ m') θ θ'

def Z2 : Prop := ∀ j < 4, ∀ a < 16, ∀ k < 4, ∀ b < 16,
  (∀ q ∈ [(5, 2), (5, 3), (17, 4), (17, 13)],
    (q.2 ^ j * (1 + q.2) ^ a + q.2 ^ k * (1 + q.2) ^ b) % q.1 = 1) →
  (a = 0 ∧ j ≠ 0 ∨ b = 0 ∧ k ≠ 0 ∨ a = b ∧ (k + 2) % 4 ≠ j) ∧
    ((4 ^ j * 5 ^ a) ^ 2 % 17 = 16 → a = 0 ∧ j % 2 = 1)

def Z3 : Prop := HoldsOverGaussianField fun i W => ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : W →* RingAut M) (T : M),
    IsSemilinearTowerAction κ σ T → (∃ (y : M) (a : HE.Cl ℚ) (θ : M), (y = T ∨ y = 1 - T ∨ y * T = T - 1) ∧ a ^ 4 = 1 ∧
                             a ≠ 1 ∧ Fx κ σ 16 a y θ) ∧
      ∀ θ₀ : M, Fx κ σ 8 i T θ₀ → ∃ (a : HE.Cl ℚ) (θ : M), a ^ 2 = -1 ∧ Fx κ σ 16 a T θ

def Z4 : Prop := HoldsOverGaussianField fun i W => ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : W →* RingAut M) (T : M),
    IsSemilinearTowerAction κ σ T → ∀ (n : ℕ) (θ : M), Fx κ σ (2 ^ n) i T θ →
      ∃ f : HE.Cl ℚ → M, IsRootOfUnityKummerFamily κ n i θ f ∧ (∀ g, ∃ R, IsKummerExponentSum κ σ n i f g R) ∧
        ∀ k ≤ n + 2, (∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)) (R : ℕ), u ≠ ⊤ → HE.Fr 5 g.1 u 1 →
          IsKummerExponentSum κ σ n i f g R → 2 ^ k ∣ R) → ∀ g R, IsKummerExponentSum κ σ n i f g R → 2 ^ k ∣ R

def Z5 : Prop := HoldsOverGaussianField fun i W => ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : W →* RingAut M) (T : M),
    IsSemilinearTowerAction κ σ T → ∀ (n m k : ℕ) (θ : M) (f : HE.Cl ℚ → M) (g : W) (R : ℕ)
      (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (ξ : HE.Cl ℚ),
      IsRootOfUnityKummerFamily κ n i θ f → IsKummerExponentSum κ σ n i f g R → IsOddPlace u → Kw κ σ u V g θ ξ → g.1 ξ = ξ → ξ ^ 2 ^ m = 1 →
      m ≤ n → m + k = n + 2 →
      2 ^ k ∣ R ∧ ∀ (m' : ℕ) (δ : HE.Cl ℚ), m = m' + 1 → ξ ^ 2 ^ m' = -1 → δ ^ 2 = 1 - i →
        g.1 δ = -δ → ¬ 2 ^ (k + 1) ∣ R

def Z6 : Prop := HoldsOverGaussianField fun i W => ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : W →* RingAut M) (T : M),
    IsSemilinearTowerAction κ σ T → ∀ (n : ℕ) (θ : M), 4 ≤ n → Fx κ σ (2 ^ n) i T θ →
      ∃ θ' : M, Fx κ σ (2 ^ (n + 1)) i T θ'

def Z7 : Prop := HoldsOverGaussianField fun i W => ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : W →* RingAut M) (T : M),
    IsSemilinearTowerAction κ σ T → ∀ θ : M, Fx κ σ 16 i T θ → ∀ (p : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ))
      (V : ValuationSubring M) (γ : HE.Cl ℚ), p.Prime → IsOddPlace u → HE.Fr p g.1 u 1 →
      Kw κ σ u V g T γ → u.valuation γ = 1 → u.valuation (γ - i) < 1

def RootOfUnityValuesReductionFirst : Prop := A0 → Q0 → TwoPowerCocycleStatement → Z0
def RootOfUnityValuesReductionSecond : Prop := A0 → Q0 → Z0 → Z2 → Z3
def RootOfUnityValuesReductionThird : Prop := A0 → Q0 → TwoPowerCocycleStatement → Z4
def RootOfUnityValuesImplication : Prop := A0 → Z5
def RootOfUnityValuesReductionFourth : Prop := A0 → Q0 → Z0 → Z4 → Z5 → Z6
def RootOfUnityValuesReductionFifth : Prop := A0 → Q0 → BrumerPadicLogarithms.Sep → Z4 → Z5 → Z6 → Z7

end TwoAdicTowerPoints
end G
end PadicSections
