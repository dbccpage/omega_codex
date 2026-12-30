import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Statement

noncomputable section

namespace PadicSections
namespace G
namespace ChainInvariant

open MoebiusChainField GenusZeroSpecialisation HR

variable {k : Type} [Field k]

def GeneratesRationalCoordinate (z : AlgebraicClosure (RatFunc k)) : Prop :=
  algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X ∈
    Subfield.closure (Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {z})

def PlacesOverPointsIffValueMem (l : ℕ) {n : ℕ} (a : Fin n → Option k) (z : AlgebraicClosure (RatFunc k))
    (hz : z ∈ (MarkedLineTower l a : IntermediateField _ _)) (S : Set (Option k)) : Prop :=
  ∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a),
    ((∃ i, Over l a (a i) W) ↔ ∃ c ∈ S, TowerPlaceHasValue W ⟨z, hz⟩ c)

def Inv (l : ℕ) {n : ℕ} (a : Fin n → Option k) (z : AlgebraicClosure (RatFunc k)) (S : Set (Option k)) : Prop :=
  ∃ hz : z ∈ (MarkedLineTower l a : IntermediateField _ _),
    S.Finite ∧ none ∈ S ∧ 3 ≤ S.ncard ∧ GeneratesRationalCoordinate z ∧ PlacesOverPointsIffValueMem l a z hz S

end ChainInvariant

open ChainInvariant MoebiusChainField GenusZeroSpecialisation HR

def PlacesOverPointsByValue : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a →
    ∀ ht : algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X ∈ (MarkedLineTower l a : IntermediateField _ _),
      PlacesOverPointsIffValueMem l a _ ht (Set.range a)

def ChainStepPointsFinite : Prop :=
  ∀ (k : Type) [Field k] (l : ℕ) (S : Set (Option k)) (al be : Option k), IsAlgClosed k → l.Prime →
    (l : k) ≠ 0 → S.Finite → none ∈ S → 3 ≤ S.ncard → al ∈ S → be ∈ S → al ≠ be →
    (ovr l al be S).Finite ∧ none ∈ ovr l al be S ∧ 3 ≤ (ovr l al be S).ncard

def ChainStepRationalCoordinate : Prop :=
  ∀ (k : Type) [Field k] (l : ℕ) (y z : AlgebraicClosure (RatFunc k)) (al be : Option k),
    IsAlgClosed k → GeneratesRationalCoordinate y → al ≠ be → z ^ l = moebiusCoordinate al be y → GeneratesRationalCoordinate z

def ChainStepMemTower : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ (y : AlgebraicClosure (RatFunc k)) (S : Set (Option k)), Inv l a y S →
    ∀ (al be : Option k), al ∈ S → be ∈ S → al ≠ be → ∀ z, z ^ l = moebiusCoordinate al be y →
      z ∈ (MarkedLineTower l a : IntermediateField _ _)

def ChainStepPlaces : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ (y : AlgebraicClosure (RatFunc k)) (S : Set (Option k)), Inv l a y S →
    ∀ (al be : Option k), al ∈ S → be ∈ S → al ≠ be → ∀ z, z ^ l = moebiusCoordinate al be y →
      ∀ hz : z ∈ (MarkedLineTower l a : IntermediateField _ _), PlacesOverPointsIffValueMem l a z hz (ovr l al be S)

end G
end PadicSections
