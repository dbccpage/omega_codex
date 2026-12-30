import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.UnramifiedTwists

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def L0 : Prop := ForallOpenSubgroupPlaceData fun K _ _ S W => ∀ (W' : Subgroup (HE.GK K)) (δ : HE.Cl K)
  (u₀ : ValuationSubring (HE.Cl K)) (ψ : W' →* ℤˣ), One S W W' δ u₀ → IsUnramifiedQuadraticCharacter S W' ψ →
    ∃ χ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S W χ ∧ (∀ τ : W, FixesElementAndPlace δ u₀ τ.1 → χ τ = 1) ∧
      (∀ (p : ℕ) (g : W), (∀ h : W', IsDegreeOneFrobeniusOffS₂ S p h.1 → ψ h = 1) → IsDegreeOneFrobeniusOffS₂ S p g.1 → g.1 δ = δ → χ g = 1) ∧
      (χ = 1 → ∃ ψ' : W →* ℤˣ, IsUnramifiedQuadraticCharacter S W ψ' ∧ ∀ (g : W) (h : W'), g.1 = h.1 → ψ' g = ψ h)

def UnramifiedTowerFirstImplication : Prop := L0 → LocalSubgroupStatement

def M0 : Prop := ∀ ψ : (⊤ : Subgroup (HE.GK ℚ)) →* ℤˣ, IsUnramifiedQuadraticCharacter S₂ ⊤ ψ →
  ∃ j < 2, ∃ m < 2, IsSquareRootCharacter ⊤ ((-1) ^ j * 2 ^ m) ψ

def Q1 : Prop := S₂.Finite ∧ ContainsPlacesOverPrime 2 S₂ ∧ (∀ u, Off S₂ u ↔ IsOddPlace u) ∧
  ∀ p : ℕ, p.Prime → (∃ u : ValuationSubring (HE.Cl ℚ), u.valuation (p : HE.Cl ℚ) < 1) ∧
    ∀ u : ValuationSubring (HE.Cl ℚ), u.valuation (p : HE.Cl ℚ) < 1 →
      (∃ g, HE.Fr p g u 1) ∧
      (∀ u' : ValuationSubring (HE.Cl ℚ), u'.valuation (p : HE.Cl ℚ) < 1 → ∃ h, u' = HE.act h u) ∧
      ∀ (d : ℤ) (δ : HE.Cl ℚ), (p : ℤ) ∣ d → ¬ (p : ℤ) ^ 2 ∣ d → δ ^ 2 = (d : HE.Cl ℚ) →
        ∃ i : HE.GK ℚ, HE.InertAt i u ∧ i δ = -δ

def Q2 : Prop := Nonempty (HE.Cl ℚ →+* ℂ) ∧ ∀ φ : HE.Cl ℚ →+* ℂ, ∃ c : HE.GK ℚ,
  (∀ a, φ (c a) = (starRingEnd ℂ) (φ a)) ∧ c * c = 1 ∧ ∀ W : Subgroup (HE.GK ℚ), c ∈ W → NegOneNotSumTwoSquaresInFixedField W

def R7 : Prop := ∀ (q : ℕ) (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), q % 8 = 7 →
  δ ^ 2 = -(q : HE.Cl ℚ) → (∀ g, g ∈ W ↔ g δ = δ) → NegOneNotSumTwoSquaresInFixedField W

def TwQOf2 : Prop := Q1 → TwK → TwQ
def UnramifiedTowerFirstImplication₂ : Prop := Q0 → QuadraticCharacterTrivial → Q1 → N2 → M0
def UnramifiedTowerSecondImplication : Prop := Q1 → Q2 → N2 → M0 → M1
def UnramifiedTowerThirdImplication : Prop := CyclotomicUnitValuationFacts → Q1 → Q2 → R7 → N2 → LocalSubgroupStatement → M1 → M2
def UnramifiedTowerFourthImplication : Prop := CyclotomicUnitValuationFacts → Q1 → Q2 → N2 → L0 → LocalSubgroupStatement → M0 → M1 → M3
def UnramifiedTowerFifthImplication : Prop := CyclotomicUnitValuationFacts → Q1 → Q2 → LocalSubgroupStatement → M2 → M4
def UnramifiedTowerFinalImplication : Prop := Q1 → SmallPrimeHypothesesImplication → M1 → M2 → M3 → M4 → RationalAndQuadraticFieldCases

end UnramifiedTowerFamily
end G
end PadicSections
