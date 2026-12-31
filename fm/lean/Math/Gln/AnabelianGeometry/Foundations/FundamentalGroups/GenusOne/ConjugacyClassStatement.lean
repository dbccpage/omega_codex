import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.CofinitePlaces

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

open HR B

def GenusOneLawHypotheses (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)) :
    Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ 1 ≤ n ∧ B.IsFunField ka K ∧ Continuous π ∧ Function.Surjective π ∧
  S₀.Finite ∧ InertiaInnerOutside π S₀ ∧
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L A)
      (S : Fin n → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A 1 S ∧
    ∃ al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S al ∧
    ∃ ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S),
      twFrob (p ^ d) ph ∧ KeepsS l S ph ∧ ∃ e : E, HE.Fr p (π e) u d ∧ MarkingIntertwinesConj π.ker l S ph al e

def CuspGroupClosure {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {Q : Type} [Group Q] {π : E →* Q} {n : ℕ}
    (c : Fin n → π.ker) (i : Fin n) : Subgroup E :=
  ((Subgroup.zpowers (c i)).topologicalClosure).map π.ker.subtype

def CuspGroupClassInvariant : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)),
    GenusOneLawHypotheses p l n ka K E π c S₀ →
    ∀ (e : E) (i : Fin n), ∃ f ∈ π.ker, MulAut.conj e • CuspGroupClosure c i = MulAut.conj f • CuspGroupClosure c i

end GenusOneFreeBasis
end G
end PadicSections
