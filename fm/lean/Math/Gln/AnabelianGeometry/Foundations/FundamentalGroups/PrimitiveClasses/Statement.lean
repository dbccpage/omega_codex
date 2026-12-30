import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OuterAction.OuterAutomorphisms

noncomputable section

namespace PadicSections
namespace G
namespace PrimitiveClassesOddPrime

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0

def IsNatUnitOutsidePlaces (S : Set (ValuationSubring ℚ)) (a : ℕ) : Prop :=
  a ≠ 0 ∧ ∀ v : ValuationSubring ℚ, v ∉ S → v.valuation (a : ℚ) = 1

def Sv (l : ℕ) (S : Set (ValuationSubring ℚ)) : Prop :=
  ∀ a b : ℕ, IsNatUnitOutsidePlaces S a → IsNatUnitOutsidePlaces S b →
    (∀ p : ℕ, p.Prime → ¬ IsNatUnitOutsidePlaces S p → ∃ y z : ZMod p, y ≠ 0 ∧ z ≠ 0 ∧ (a : ZMod p) * y ^ l + (b : ZMod p) * z ^ l = 1) →
      ∃ c : ℚ, c ^ l = (a : ℚ) ∨ c ^ l = (b : ℚ) ∨ c ^ l * (a : ℚ) = (b : ℚ)

def Lw (l : ℕ) (S : Set (ValuationSubring ℚ)) : Prop :=
  (∀ s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ l, IsSectionInertiaCommuting l ⊤ S s → KeepsResiduePointAtDegreeOne l ⊤ S s →
    ∃ (x : ℚ) (V : ValuationSubring (TM ℚ l)), LiesOverResiduePoint l ⊤ V (x : HE.Cl ℚ) ∧ ∀ g, PreservesValuationSubring (s g) V) ∧
  PuncturedLineOuterAction.GeO l ℚ S Set.univ

def OddPrimePrimitiveClassCriterion : Prop :=
  ∀ l : ℕ, l.Prime → l ≠ 2 → ∀ S : Set (ValuationSubring ℚ), S.Finite → ContainsPlacesOverPrime l S → Sv l S → Lw l S

def RationalPlacesDividingTwoMul (l : ℕ) : Set (ValuationSubring ℚ) := {v | v.valuation (2 * l : ℚ) < 1}

def PrimitiveClassSectionAt131 : Prop :=
  Lw 131 (RationalPlacesDividingTwoMul 131) ∧ ∃ (s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ 131) (V : ValuationSubring (TM ℚ 131)),
    IsSectionInertiaCommuting 131 ⊤ (RationalPlacesDividingTwoMul 131) s ∧ KeepsResiduePointAtDegreeOne 131 ⊤ (RationalPlacesDividingTwoMul 131) s ∧ LiesOverResiduePoint 131 ⊤ V (-1) ∧ ∀ g, PreservesValuationSubring (s g) V

end PrimitiveClassesOddPrime
end G
end PadicSections
