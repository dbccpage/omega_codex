import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.NonconstantTripod
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.Defs

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

def LiftGroupProfinite : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → Fxa a → ∃ _ : IsTopologicalGroup (TowerAutPairGroup l a), CompactSpace (TowerAutPairGroup l a) ∧ T2Space (TowerAutPairGroup l a) ∧
  TotallyDisconnectedSpace (TowerAutPairGroup l a) ∧ Continuous (towerPairProj l a) ∧ Function.Surjective (towerPairProj l a) ∧
  (∀ (g : HE.GK K) (θ : RingAut (MarkedLineTower l a)), (g, θ) ∈ TowerAutPairSubgroup l a ↔ LiesOverConstantAutomorphism l a θ g) ∧ (∀ y : MarkedLineTower l a, IsOpen {e : TowerAutPairGroup l a | e.1.2 y = y}) ∧
  ∃ j : MarkedLineGaloisGroup l a ≃ₜ* (towerPairProj l a).ker, ∀ (σ : MarkedLineGaloisGroup l a) (y : MarkedLineTower l a), (j σ : TowerAutPairGroup l a).1.2 y = σ y
def AuxiliaryStatementSeventeen : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → (∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → PointsDistinctAtPlace a u) ∧
  (∃ u : ValuationSubring (HE.Cl K), PointsDistinctAtPlace a u) ∧ (∀ σ : MarkedLineGaloisGroup l a, (∀ τ : MarkedLineGaloisGroup l a, σ * τ = τ * σ) → σ = 1) ∧ (∀ x : Option (HE.Cl K), ∃ P : TowerPlaceOfMarkedLine l a, TowerPlaceLiesOverPoint l a x P) ∧
  ∀ P : TowerPlaceOfMarkedLine l a, (∃! x : Option (HE.Cl K), TowerPlaceLiesOverPoint l a x P) ∧ ∀ x : Option (HE.Cl K), TowerPlaceLiesOverPoint l a x P → (x ∉ Set.range a → twStab P = ⊥) ∧
    (∀ P' : TowerPlaceOfMarkedLine l a, TowerPlaceLiesOverPoint l a x P' → ∃ σ : MarkedLineGaloisGroup l a, ∀ y : MarkedLineTower l a, σ y ∈ P'.1 ↔ y ∈ P.1) ∧
    (x ∈ Set.range a → (∃ c : MarkedLineGaloisGroup l a, twStab P = (Subgroup.zpowers c).topologicalClosure) ∧ ∀ P' : TowerPlaceOfMarkedLine l a, P' = P ↔ twStab P ⊓ twStab P' ≠ ⊥)
def PlaceGroupsOverClosureReduction : Prop := AuxiliaryStatementNine → AuxiliaryStatementSeventeen

def SpecialisationOfLiftGroup : Prop := LiftGroupProfinite → AuxiliaryStatementSeventeen → PuncturedLineSections.SpecialisationOfTowerGoodReduction
def FrOfJ : Prop := LiftGroupProfinite → AuxiliaryStatementSeventeen → PuncturedLineSections.FrOf
def EqualClassesModuloCuspsOfLiftGroup : Prop := LiftGroupProfinite → AuxiliaryStatementSeventeen → PuncturedLineSections.EqualClassesModuloCuspsReduction
def StOfJ : Prop := LiftGroupProfinite → AuxiliaryStatementSeventeen → PuncturedLineSections.StOf
def NonconstantTripodOfLiftGroup : Prop := LiftGroupProfinite → AuxiliaryStatementSeventeen → PuncturedLineSections.NonconstantTripodReduction
def PointAtOnePlaceOfLiftGroup : Prop := LiftGroupProfinite → AuxiliaryStatementSeventeen → PuncturedLineSections.PointAtOnePlaceOfFixedPlace

end PuncturedLineSections
end G
end PadicSections
