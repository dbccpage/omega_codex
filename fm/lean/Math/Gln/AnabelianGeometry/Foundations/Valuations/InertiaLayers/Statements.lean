import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups

noncomputable section

namespace PadicSections
namespace G

open B

def ProfiniteImageBoundFromOpenQuotients : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (H K X : Subgroup G) (b : ℕ), IsOpen (H : Set G) →
    IsClosed (K : Set G) → K ≤ H → (∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K) → X ≤ H →
    (∀ U : Subgroup G, IsOpen (U : Set G) → K ≤ U → U ≤ H → (∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U) →
      U.relIndex (X ⊔ U) ≤ b) →
    K.relIndex (X ⊔ K) ≤ b

def DecompositionImageBoundFiniteLayer : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gW : ℤ,
    grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW →
  ∀ U : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)), IsOpen (U : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) →
    grdOneH0 (l := l) N ≤ U → U ≤ grdOneH N → (∀ h ∈ grdOneH N, ∀ u ∈ U, h * u * h⁻¹ ∈ U) →
    U.relIndex ((grdOneD W ⊓ grdOneH N) ⊔ U) ≤ l ^ (2 * gW.toNat)

end G
end PadicSections
