import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.FinitelyManySections

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def H2 (X : HE.Cl ℚ → Subgroup (HE.GK ℚ) → Prop) : Prop :=
  ∀ (π : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), π ^ 2 = -2 → (∀ g, g ∈ W ↔ g π = π) → X π W

def ForallSemilinearFieldData (X : HE.Cl ℚ → ∀ (W : Subgroup (HE.GK ℚ)) (M : Type) [Field M],
    (HE.Cl ℚ →+* M) → (W →* RingAut M) → M → Prop) : Prop :=
  H2 fun π W => ∀ (M : Type) [Field M] (κ : HE.Cl ℚ →+* M) (σ : W →* RingAut M) (T : M), IsCompatibleSmoothAction S₂ κ σ T →
    X π W M κ σ T

def Q2d : Prop := H2 fun _ W => R3 S₂ W

def ImaginaryQuadraticTwoNonsplitCase : Prop := ∀ (d : ℕ) (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), Squarefree d → d % 8 ≠ 7 →
  δ ^ 2 = -(d : HE.Cl ℚ) → (∀ g, g ∈ W ↔ g δ = δ) →
    ∀ s : W →* TripodPairGroup ℚ 2, IsSectionInertiaCommuting 2 W S₂ s → PtI W s → ∃ x : HE.Cl ℚ, (∀ g ∈ W, g x = x) ∧
      ∃ V : ValuationSubring (TM ℚ 2), LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V

def B1 : Prop := H2 fun _ W => IsOpen (W : Set (HE.GK ℚ)) ∧ (∃ g ∈ W, IsDegreeOneFrobeniusOffS₂ S₂ 3 g) ∧
  (∀ (n k : ℕ) (D : W → ZMod (2 ^ n)), IsContinuousAdditiveCharacterOffS S₂ W D → k ≤ n → (∀ g : W, IsDegreeOneFrobeniusOffS₂ S₂ 3 g.1 → 2 ^ k ∣ (D g).val) →
    ∀ g, 2 ^ k ∣ (D g).val) ∧
  (∀ ψ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S₂ W ψ → (∀ g : W, IsDegreeOneFrobeniusOffS₂ S₂ 3 g.1 → ψ g = 1) → ψ = 1) ∧
  ∃ g : W, IsDegreeOneFrobeniusOffS₂ S₂ 17 g.1 ∧ ∀ ψ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S₂ W ψ → ψ g = 1 → ψ = 1 ∨ IsSquareRootCharacter W (-1) ψ

def B3 : Prop := ForallSemilinearFieldData fun _ _ M _ κ σ T => (∃ θ : M, IsFixedRootOfQuotient κ σ 2 (-1) (1 - T) θ) ∧
  ∃ y θ : M, (y = T ∨ y = 1 - T ∨ y * T = T - 1) ∧ IsFixedRootOfQuotient κ σ 4 (-1) y θ

def B6 : Prop := ForallSemilinearFieldData fun _ _ M _ κ σ T => ∀ (n : ℕ) (θ : M), 2 ≤ n → IsFixedRootOfQuotient κ σ (2 ^ n) (-1) T θ →
  ∃ θ' : M, IsFixedRootOfQuotient κ σ (2 ^ (n + 1)) (-1) T θ'

def B7 : Prop := ForallSemilinearFieldData fun _ W M _ κ σ T => ∀ θ : M, IsFixedRootOfQuotient κ σ 4 (-1) T θ →
  ∀ (p : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring M) (γ : HE.Cl ℚ),
    p.Prime → p % 4 = 1 → Off S₂ u → HE.Fr p g.1 u 1 → Kx κ σ u V g T γ → u.valuation γ = 1 →
      u.valuation (γ + 1) < 1

def InertPointReductionOne : Prop := CyclotomicUnitValuationFacts → Q0 → Q1 → N2 → P3 → B1
def InertPointReductionThree : Prop := CyclotomicUnitValuationFacts → Q1 → N2 → V0 → V1 → B1 → B3
def InertPointReductionSix : Prop := CyclotomicUnitValuationFacts → Q1 → V0 → V1 → V4 → V5 → B1 → B3 → B6
def InertPointSeparationReduction : Prop := CyclotomicUnitValuationFacts → Q1 → BrumerPadicLogarithms.PrimeFieldSqrtSequenceStartsAtOne → V1 → V4 → V5 → B1 → B6 → B7
def QuadraticFieldInertReduction : Prop := CyclotomicUnitValuationFacts → Q1 → N2 → TwK → B1 → B3 → B7 → PointLiftsConjugate → P0W → P1 → WfW → Q2d
def ImaginaryQuadraticNonsplitReduction : Prop := Q1 → GaussianSectionsFixTowerPoint → Q2d → ImaginaryQuadraticStatement → ImaginaryQuadraticTwoNonsplitCase

end UnramifiedTowerFamily
end G
end PadicSections
