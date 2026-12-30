import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Orientation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineOuterAction

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0

def PlacesOverTwo (K : Type) [Field K] : Set (ValuationSubring K) := {v | v.valuation 2 < 1}

def IsOuterActionDatum (l : ℕ) {K : Type} [Field K] (S : Set (ValuationSubring K)) {n : ℕ} {E : Type} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ GenusZeroNumberField.Keeps π c ∧ InertiaInnerOutside π S ∧
    ∀ u : ValuationSubring (HE.Cl K), Off S u → FrAt l π c u

def IsPuncturedLineGroup₂ (l : ℕ) {K : Type} [Field K] {n : ℕ} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (a : Fin n → Option (HE.Cl K)) :
    Prop :=
  PtNorm a ∧ Fixed a ∧ ∃ c0 : Fin n → (towerPairProj l a).ker, CuspsGenerateInertia l a c0 ∧
    ∃ Ps : E ≃ₜ* TowerAutPairGroup l a, (∀ e, towerPairProj l a (Ps e) = π e) ∧
      ∀ i, ∃ f : (towerPairProj l a).ker,
        (fun x : π.ker => Ps (x : E)) '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) =
          (fun x : (towerPairProj l a).ker => (f : TowerAutPairGroup l a) * x * (f : TowerAutPairGroup l a)⁻¹) ''
            (GenusZeroNumberField.KernelMarkedClosure (towerPairProj l a).ker c0 i : Set (towerPairProj l a).ker)

def Geo (l : ℕ) (K : Type) [Field K] (S : Set (ValuationSubring K)) (X : Set (HE.Cl K)) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker), IsOuterActionDatum l S π c →
  ∃ a : Fin n → Option (HE.Cl K), IsPuncturedLineGroup₂ l π c a ∧ (∀ i : Fin n, 3 ≤ i.1 → ∃ x ∈ X, a i = some x) ∧
    ∀ a' : Fin n → Option (HE.Cl K), IsPuncturedLineGroup₂ l π c a' → a' = a

def GeometricOverRationals : Prop := Geo 2 ℚ S₂ {-1, 2, 2⁻¹}

def GeometricOverNumberFields : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ContainsPlacesOverPrime 2 S → SmallPrimeHypotheses S ⊤ → Geo 2 K S {-1, 2, 2⁻¹}

def GeometricOverImaginaryQuadratic : Prop := ∀ (K : Type) [Field K] [NumberField K] (d : ℕ) (δ : K), Squarefree d → d % 8 ≠ 7 →
  δ ^ 2 = -(d : K) → IntermediateField.adjoin ℚ {δ} = ⊤ → Geo 2 K (PlacesOverTwo K) Set.univ

def GeometricOverQuadraticTower : Prop := ∀ (K : Type) [Field K] [NumberField K] (d a b : ℤ) (δ η : K), δ ^ 2 = (d : K) →
  IntermediateField.adjoin ℚ {η} = ⊤ →
    (D2 d ∨ D3 d) ∧ η = δ ∨ D4 d a b ∧ η ^ 2 = (a : K) + (b : K) * δ → Geo 2 K (PlacesOverTwo K) {-1, 2, 2⁻¹}

def GoodLinesAreMembers : Prop :=
  (∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K))
    (a : Fin n → Option (HE.Cl K)), ContainsPlacesOverPrime l S → PtNorm a → Fixed a →
    (∀ u : ValuationSubring (HE.Cl K), Off S u → Function.Injective (abar u a)) →
    CompactSpace (TowerAutPairGroup l a) ∧ T2Space (TowerAutPairGroup l a) ∧ TotallyDisconnectedSpace (TowerAutPairGroup l a) ∧
      ∃ c : Fin n → (towerPairProj l a).ker, IsOuterActionDatum l S (towerPairProj l a) c ∧ IsPuncturedLineGroup₂ l (towerPairProj l a) c a) ∧
  ∀ (K : Type) [Field K] [NumberField K], (PlacesOverTwo K).Finite ∧ ContainsPlacesOverPrime 2 (PlacesOverTwo K) ∧
    ∀ a : Fin 4 → Option (HE.Cl K), a = ![some 0, some 1, none, some (-1)] →
      PtNorm a ∧ Fixed a ∧ ∀ u : ValuationSubring (HE.Cl K), Off (PlacesOverTwo K) u → Function.Injective (abar u a)

def SectionFrobeniusPointCondition (l : ℕ) {K : Type} [Field K] (S : Set (ValuationSubring K))
    (s : (⊤ : Subgroup (HE.GK K)) →* TripodPairGroup K l) : Prop :=
  ∀ (g : (⊤ : Subgroup (HE.GK K))) (u : ValuationSubring (HE.Cl K)), Off S u → HE.FrobAt g.1 u →
    ∃ (V : ValuationSubring (TM K l)) (x : HE.Cl K), IsOverResiduePoint l u V x ∧ PreservesValuationSubring (s g) V

def SectionsConditionForPoints (l : ℕ) (K : Type) [Field K] (S : Set (ValuationSubring K)) (X : Set (HE.Cl K)) : Prop :=
  ∀ s : (⊤ : Subgroup (HE.GK K)) →* TripodPairGroup K l, IsSectionInertiaCommuting l ⊤ S s → KeepsResiduePointAtDegreeOne l ⊤ S s → SectionFrobeniusPointCondition l S s →
    ∃ x ∈ X, ∃ V : ValuationSubring (TM K l), LiesOverResiduePoint l ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V

def FinitePlaceSetSectionsStatement : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K))
  (X : Set (HE.Cl K)), S.Finite → ContainsPlacesOverPrime l S → SectionsConditionForPoints l K S X → Geo l K S X

end PuncturedLineOuterAction
end G
end PadicSections
