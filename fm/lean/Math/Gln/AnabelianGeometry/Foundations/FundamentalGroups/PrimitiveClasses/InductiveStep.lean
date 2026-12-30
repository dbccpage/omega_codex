import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PrimitiveClasses.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OuterAction.Extension
import Gln.AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.FinitelyManySections
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.SectionStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.LocallyCuspidal

noncomputable section

namespace PadicSections
namespace G
namespace PrimitiveClassesOddPrime

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0

def mv {F : Type} [Field F] (k : Fin 3) (x : F) : F := ![x, 1 - x, 1 - x⁻¹] k

def Tm : Prop := ∀ (l q : ℕ) (u : ValuationSubring (HE.Cl ℚ)) (β : HE.Cl ℚ) (e : ℚ), l.Prime → q.Prime → q ≠ l →
  u.valuation (q : HE.Cl ℚ) < 1 → e ≠ 0 → β ^ l = (e : HE.Cl ℚ) → (∀ i, HE.InertAt i u → i β = β) →
    (l : ℤ) ∣ padicValRat q e

def PrimitiveClassKummerProperty : Prop := ∀ l : ℕ, l.Prime → l ≠ 2 → ∀ (S : Set (ValuationSubring ℚ)) (s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ l),
  S.Finite → ContainsPlacesOverPrime l S → IsSectionInertiaCommuting l ⊤ S s → KeepsResiduePointAtDegreeOne l ⊤ S s →
    ∀ y ∈ ({tM l (GenusZeroFrobeniusCriterion.a3 ℚ), 1 - tM l (GenusZeroFrobeniusCriterion.a3 ℚ)} : Set (TM ℚ l)), ∃ (a : ℕ) (θ : TM ℚ l),
      IsNatUnitOutsidePlaces S a ∧ θ ^ l * (a : TM ℚ l) = y ∧ ∀ g, (s g).1.2 θ = θ

def PrimitiveClassSectionProperty : Prop := ∀ l : ℕ, l.Prime → l ≠ 2 → ∀ (S : Set (ValuationSubring ℚ)) (s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ l),
  S.Finite → ContainsPlacesOverPrime l S → IsSectionInertiaCommuting l ⊤ S s → KeepsResiduePointAtDegreeOne l ⊤ S s →
    Sv l S → ∃ (k : Fin 3) (z : TM ℚ l), z ^ l = mv k (tM l (GenusZeroFrobeniusCriterion.a3 ℚ)) ∧ ∀ g, (s g).1.2 z = z

def SectionPointsLieOverStep : Prop := ∀ l : ℕ, l.Prime → l ≠ 2 → ∀ (S : Set (ValuationSubring ℚ)) (s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ l),
  S.Finite → ContainsPlacesOverPrime l S → IsSectionInertiaCommuting l ⊤ S s → KeepsResiduePointAtDegreeOne l ⊤ S s →
    ∀ (k : Fin 3) (z : TM ℚ l), z ^ l = mv k (tM l (GenusZeroFrobeniusCriterion.a3 ℚ)) → (∀ g, (s g).1.2 z = z) →
      ∃ s₁ : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ l, IsSectionInertiaCommuting l ⊤ S s₁ ∧ KeepsResiduePointAtDegreeOne l ⊤ S s₁ ∧
        ∀ g (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring (TM ℚ l)) (x : HE.Cl ℚ),
          Off S u → IsOverResiduePoint l u V x → PreservesValuationSubring (s g) V →
            ∃ (V₁ : ValuationSubring (TM ℚ l)) (y : HE.Cl ℚ), IsOverResiduePoint l u V₁ y ∧ PreservesValuationSubring (s₁ g) V₁ ∧
              u.valuation (y ^ l - mv k x) < 1

def InductiveStepFiniteSetExists : Prop := ∀ (l i j : ℕ) (k : ℕ → Fin 3), l.Prime → l ≠ 2 → i < j →
  ∃ (X : Set (HE.Cl ℚ)) (N : ℕ), X.Finite ∧ N ≠ 0 ∧
    ∀ (u : ValuationSubring (HE.Cl ℚ)) (y : ℕ → HE.Cl ℚ), u.valuation (N : HE.Cl ℚ) = 1 →
      (∀ n, u.valuation (y n) = 1 ∧ u.valuation (1 - y n) = 1 ∧
        u.valuation (y (n + 1) ^ l - mv (k n) (y n)) < 1) →
      u.valuation (y i - y j) < 1 → ∃ x ∈ X, u.valuation (y 0 - x) < 1

def EPl : Prop := ∀ l : ℕ, l.Prime → l ≠ 2 → ∀ (S : Set (ValuationSubring ℚ)) (s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ l),
  S.Finite → ContainsPlacesOverPrime l S → IsSectionInertiaCommuting l ⊤ S s → KeepsResiduePointAtDegreeOne l ⊤ S s →
    ∀ (X : Set (HE.Cl ℚ)) (N : ℕ), X.Finite → N ≠ 0 →
      (∀ (p : ℕ) (g : (⊤ : Subgroup (HE.GK ℚ))) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → Off S u →
        u.valuation (N : HE.Cl ℚ) = 1 → HE.Fr p g.1 u 1 →
          ∃ x ∈ X, ∃ V : ValuationSubring (TM ℚ l), LiesOverResiduePoint l u V x ∧ PreservesValuationSubring (s g) V) →
      ∃ (x : ℚ) (V : ValuationSubring (TM ℚ l)), LiesOverResiduePoint l ⊤ V (x : HE.Cl ℚ) ∧ ∀ g, PreservesValuationSubring (s g) V

def NoPrimitiveClassEverywhereLocalAt131 : Prop := Sv 131 (RationalPlacesDividingTwoMul 131)

def PrimitiveClassKummerReduction : Prop := Q1 → CuspPlaceStabilisers → Tm → PrimitiveClassKummerProperty
def PrimitiveClassRootReduction : Prop := Q1 → P1 → PrimitiveClassKummerProperty → PrimitiveClassSectionProperty
def SectionPointsLieOverStepReduction : Prop := StepEmbeddingExistsAllPrimes → StepResiduePointsAllPrimes → StepFinitenessAllPrimes → SectionPointsLieOverStep
def PrimitiveClassReductionFirst : Prop := PointLiftsConjugate → P0W → P1 → WfW → WfF → PuncturedLineOuterAction.PlaceElementDescentStatement → ResiduePointUniqueAllPrimes → EPl
def PrimitiveClassReductionSecond : Prop := GenusZeroSectionInputAllPrimes → ResiduePointUniqueAllPrimes → P1 → PuncturedLineOuterAction.FinitePlaceSetSectionsStatement → PuncturedLineOuterAction.OuterGeometricOfGeometric → PrimitiveClassSectionProperty → SectionPointsLieOverStep → InductiveStepFiniteSetExists → EPl → OddPrimePrimitiveClassCriterion
def PrimitiveClassSectionAt131Reduction : Prop := Q1 → C1 → PointLiftsConjugate → P0 → P1 → PuncturedLineOuterAction.PlaceElementDescentStatement → OddPrimePrimitiveClassCriterion → NoPrimitiveClassEverywhereLocalAt131 → PrimitiveClassSectionAt131

end PrimitiveClassesOddPrime
end G
end PadicSections
