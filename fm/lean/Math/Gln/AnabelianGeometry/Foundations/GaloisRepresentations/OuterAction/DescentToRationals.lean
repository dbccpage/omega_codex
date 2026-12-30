import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OuterAction.GeneralBase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.OuterRepresentationStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.FrobeniusLiftReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.SpecialisationDatum
import Gln.AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.Part06
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Statement
import Gln.AnabelianGeometry.Foundations.Curves.TowerPoints.Chains

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineOuterAction

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0

def G1 : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → (l : ClosureResidueField u) ≠ 0 →
    Function.Injective (abar u a) → ∃ p f : ℕ, Good p l u a ∧ 1 ≤ f ∧ GenusZeroNumberField.nrm u = p ^ f

def I1 : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (n : ℕ) (hn : 3 ≤ n) (S : Set (ValuationSubring K)) (a : Fin n → Option (HE.Cl K)) (ze : ℕ → HE.Cl K)
    (c : Fin n → (towerPairProj l a).ker), ContainsPlacesOverPrime l S → PtNorm a → Fixed a → IsCompatiblePrimitiveRootsOfUnity l ze →
    CuspsGenerateInertia l a c → Canon0 l hn a ze c →
    (∀ u : ValuationSubring (HE.Cl K), Off S u → Function.Injective (abar u a)) →
  InertiaInnerOutside (towerPairProj l a) S ∧
    ∀ u : ValuationSubring (HE.Cl K), Off S u → GenusZeroFrobeniusCriterion.FrO l hn (towerPairProj l a) c ze u (abar u a)

def PnA : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ S : Set (ValuationSubring K), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ c : Fin 3 → (Fin0.Tpi K l).ker, CuspsGenerateInertia l (GenusZeroFrobeniusCriterion.a3 K) c → GenusZeroNumberField.Keeps (Fin0.Tpi K l) c →
  ∀ sec : HE.GK K →* Fin0.TripodPairGroup K l, Continuous sec → (∀ g, Fin0.Tpi K l (sec g) = g) →
    SecGH.UnrSec (Fin0.Tpi K l) S sec →
  ∀ (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ → HE.below u ∉ S → Fin0.PtAt l (Fin0.Tpi K l) c sec u →
  ∀ g : HE.GK K, HE.FrobAt g u →
    ∃ V x, Fin0.IsOverResiduePoint l u V x ∧ Fin0.PreservesValuationSubring (sec g) V

def PlaceElementDescentStatement : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (p : ℕ) (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (x : HE.Cl K), p.Prime → u ≠ ⊤ →
    (l : ClosureResidueField u) ≠ 0 → HE.Fr p g u 1 → g x = x → u.valuation x = 1 → u.valuation (1 - x) = 1 →
    ∃ (V : ValuationSubring (TM K l)) (e : TripodPairGroup K l), IsOverResiduePoint l u V x ∧ Tpi K l e = g ∧ PreservesValuationSubring e V

def PointSectionHasPoint : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (c0 : Fin 3 → (Tpi K l).ker) (s : HE.GK K →* TripodPairGroup K l) (V : ValuationSubring (TM K l)) (x : HE.Cl K),
    CuspsGenerateInertia l (GenusZeroFrobeniusCriterion.a3 K) c0 → (∀ g, Tpi K l (s g) = g) → LiesOverResiduePoint l ⊤ V x → (∀ g, PreservesValuationSubring (s g) V) →
  (∀ g : HE.GK K, g x = x) ∧
    ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → (l : ClosureResidueField u) ≠ 0 → (GenusZeroNumberField.nrm u).Prime →
      u.valuation x = 1 → u.valuation (1 - x) = 1 →
        HasNormalisedPointAtPlace l (Tpi K l) c0 s u (abar u (GenusZeroFrobeniusCriterion.a3 K)) (redPt u (some x))

def PuncturedLineExtensionStatement : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ n : ℕ, 3 ≤ n → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* HE.GK K) (c : Fin n → π.ker) (a a' : Fin n → Option (HE.Cl K)),
    IsPuncturedLineGroup₂ l π c a → IsPuncturedLineGroup₂ l π c a' → a' = a

def DescentToRationalsStatement : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∃ (ι : HE.Cl K ≃+* HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)) (φ : W ≃ₜ* HE.GK K) (Θ : TM K l ≃+* TM ℚ l),
    (∀ g : HE.GK ℚ, g ∈ W ↔
      ∀ y : K, g (ι (algebraMap K (HE.Cl K) y)) = ι (algebraMap K (HE.Cl K) y)) ∧
    (∀ (g : W) (x : HE.Cl K), ι (φ g x) = g.1 (ι x)) ∧
    Θ (tM l (GenusZeroFrobeniusCriterion.a3 K)) = tM l (GenusZeroFrobeniusCriterion.a3 ℚ) ∧ ∀ x : HE.Cl K, Θ (cM l (GenusZeroFrobeniusCriterion.a3 K) x) = cM l (GenusZeroFrobeniusCriterion.a3 ℚ) (ι x)

def ClosureIsoSubgroupExists : Prop := ∀ (K : Type) [Field K] [NumberField K],
  ∃ (ι : HE.Cl K ≃+* HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)),
    (∀ g : HE.GK ℚ, g ∈ W ↔
      ∀ y : K, g (ι (algebraMap K (HE.Cl K) y)) = ι (algebraMap K (HE.Cl K) y)) ∧
    ∀ X : Set (HE.Cl ℚ),
      (∀ s : W →* TripodPairGroup ℚ 2, IsSectionInertiaCommuting 2 W S₂ s → PtI W s →
        ∃ x ∈ X, ∃ V : ValuationSubring (TM ℚ 2), LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V) →
      SectionsConditionForPoints 2 K (PlacesOverTwo K) (ι ⁻¹' X)

def SpecialisationIsoImplication : Prop := ExistsSpecialisationIsomorphism → G1 → I1
def DescentOfInnerFormTower : Prop := CurveSolutionUniqueness.InnerFormTowerIsomorphism → MatchMovesNoncuspidalPlace → ResidueOfTripodPoint → TripodSpecialisationDatum → G1 → PnA
def PointSectionHasPointOfParts : Prop := ResiduePointUniqueAllPrimes → SpecialisationInverseMarking → TripodSpecialisationDatum → PointLiftsConjugate → P1 → G1 → PlaceElementDescentStatement → PointSectionHasPoint
def DescentOfGenusZeroGrothendieck : Prop := GenusZeroProLWeakGrothendieckConjecture → PuncturedLineExtensionStatement
def DescentOfOrientedCusps : Prop := OrientedCuspsExist → ExtraCuspGivesSection → ConjugateSectionsSamePoint → IsoOfEqualPointsPrimeNorm → HermiteFrobeniusOpenSubgroup → Fr0Inst → G1 → I1 →
  PnA → PointSectionHasPoint → PuncturedLineExtensionStatement → FinitePlaceSetSectionsStatement
def OuterActionDescentFirstImplication : Prop := I1 → GoodLinesAreMembers
def DnOf : Prop := P1 → G1 → DescentToRationalsStatement → ClosureIsoSubgroupExists
def OuterActionDescentSecondImplication : Prop := Q1 → S2 → FinitePlaceSetSectionsStatement → GeometricOverRationals
def OuterActionDescentThirdImplication : Prop := SmallPrimeHypothesesImplication → FinitePlaceSetSectionsStatement → GeometricOverNumberFields
def OuterActionDescentFourthImplication : Prop := ImaginaryQuadraticTwoNonsplitCase → ClosureIsoSubgroupExists → GoodLinesAreMembers → FinitePlaceSetSectionsStatement → GeometricOverImaginaryQuadratic
def OuterActionDescentFifthImplication : Prop := RationalAndQuadraticFieldCases → ClosureIsoSubgroupExists → GoodLinesAreMembers → FinitePlaceSetSectionsStatement → GeometricOverQuadraticTower

end PuncturedLineOuterAction
end G
end PadicSections
