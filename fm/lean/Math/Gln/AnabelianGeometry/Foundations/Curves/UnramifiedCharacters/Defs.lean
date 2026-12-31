import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.OpenSubgroupIndex

noncomputable section

namespace PadicSections
namespace G

open B

def powerCommutatorClosureWith {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ)
    (H : Subgroup G) (X : Set G) : Subgroup G :=
  (Subgroup.closure ({x | ∃ h ∈ H, x = h ^ l} ∪
      {x | ∃ a ∈ H, ∃ b ∈ H, x = a * b * a⁻¹ * b⁻¹} ∪ X)).topologicalClosure

def grdOneA0Chr {G : Type} [Group G] [TopologicalSpace G] (l : ℕ) (H : Subgroup G) (X : Set G) :
    Type :=
  {f : H →* Multiplicative (ZMod l) | IsOpen (f.ker : Set H) ∧ ∀ x : H, (x : G) ∈ X → f x = 1}

def PowerCommutatorQuotientCharacterCount : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (l m : ℕ), l.Prime →
  ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ X : Set G, X ⊆ H →
    Nat.card (grdOneA0Chr l H X) = l ^ m →
    IsOpen (powerCommutatorClosureWith l H X : Set G) ∧ (powerCommutatorClosureWith l H X).relIndex H = l ^ m

def UnramifiedCharacterCount : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ,
    grdOneGen (k₁ := k₁) N gN →
    Nat.card (grdOneA0Chr l (grdOneH N)
      {x | x ∈ grdOneH N ∧ ∃ W : towerPlace k₁ L A l (Set.range S), x ∈ twStab W}) = l ^ (2 * gN.toNat)

end G
end PadicSections
