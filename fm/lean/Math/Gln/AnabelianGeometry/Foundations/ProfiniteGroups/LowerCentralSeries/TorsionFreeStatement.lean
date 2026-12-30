import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.TameFrobeniusAction
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.Statements

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open NrLE

def standardCommutatorAux {G : Type} [Group G] {X : Type} [LinearOrder X] (x : X → G) : ℕ → List X → G
  | 0, _ => 1
  | _ + 1, [] => 1
  | _ + 1, [a] => x a
  | n + 1, w@(_ :: _ :: _) =>
      standardCommutatorAux x n (w.take (LyndonWordBrackets.split w)) * standardCommutatorAux x n (w.drop (LyndonWordBrackets.split w)) *
        (standardCommutatorAux x n (w.take (LyndonWordBrackets.split w)))⁻¹ * (standardCommutatorAux x n (w.drop (LyndonWordBrackets.split w)))⁻¹

def standardCommutator {G : Type} [Group G] {X : Type} [LinearOrder X] (x : X → G) (w : List X) : G :=
  standardCommutatorAux x w.length w

open Classical in
def lyndonWordsList (d j : ℕ) : List (List (Fin d)) :=
  ((Finset.univ.image fun f : Fin j → Fin d => List.ofFn f).filter fun w => LyndonWordBrackets.IsLyndon w).toList

def IsProLGroupByIndex (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : Subgroup G, IsOpen (U : Set G) → U.Normal → ∃ m : ℕ, U.index = l ^ m

def StandardCommutatorMemLowerCentral : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Type) [LinearOrder X]
    (x : X → G) (w : List X), w ≠ [] → standardCommutator x w ∈ ClosedLowerCentralTerm G w.length

def StandardCommutatorsSpanGraded : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (d : ℕ) (x : Fin d → G),
    CgFreeOn l x → IsProLGroupByIndex l G → ∀ j, 1 ≤ j → ∀ y ∈ ClosedLowerCentralTerm G j, ∀ U : Subgroup G,
      IsOpen (U : Set G) → U.Normal → ∃ a : List (Fin d) → ℤ, ∃ r ∈ ClosedLowerCentralTerm G (j + 1), ∃ u ∈ U,
        y = ((lyndonWordsList d j).map fun w => standardCommutator x w ^ a w).prod * r * u

def MagnusMapOnLowerCentral : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (d : ℕ) (x : Fin d → G),
    CgFreeOn l x → IsProLGroupByIndex l G → ∀ j, 1 ≤ j → ∀ c : ℕ,
      ∃ μ : G → FreeAlgebra (ZMod (l ^ c)) (Fin d), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ U.Normal ∧
        (∀ g ∈ ClosedLowerCentralTerm G j, ∀ h ∈ ClosedLowerCentralTerm G j, μ (g * h) = μ g + μ h) ∧ (∀ g ∈ ClosedLowerCentralTerm G (j + 1), μ g = 0) ∧
        (∀ g ∈ U, μ g = 0) ∧
        ∀ w, LyndonWordBrackets.IsLyndon w → w.length = j → μ (standardCommutator x w) = LyndonWordBrackets.std (FreeAlgebra.ι (ZMod (l ^ c))) w

def FreeProLGradedTorsionFree : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (d : ℕ) (x : Fin d → G),
    CgFreeOn l x → IsProLGroupByIndex l G → ∀ j, 1 ≤ j → ∀ y ∈ ClosedLowerCentralTerm G j, ∀ N : ℕ, N ≠ 0 →
      y ^ N ∈ ClosedLowerCentralTerm G (j + 1) → y ∈ ClosedLowerCentralTerm G (j + 1)

def TowerGaloisGroupFreeProL : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be →
      ∃ (d : ℕ) (x : Fin d → HR.MarkedLineGaloisGroup l a), CgFreeOn l x

end GenusZeroPrimeToP
end G
end PadicSections
