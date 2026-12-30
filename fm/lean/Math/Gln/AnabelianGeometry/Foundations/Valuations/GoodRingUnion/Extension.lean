import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GoodRingUnion.Restriction
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Exhaustion
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.CofinalLayers

noncomputable section

namespace PadicSections
namespace G

open B

def RingOverGoodRingIsGood : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N N' : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → grdOneLayer N' →
  ∀ h : N ≤ N', ∀ gN : ℤ, 1 ≤ gN → grdOneGen (k₁ := k₁) N gN →
  ∀ w : ValuationSubring N, grdOneGood (grdOneIota (k₁ := k₁) N) O w gN →
  ∀ u : ValuationSubring N', u.comap (IntermediateField.inclusion h).toRingHom = w →
    ∃ gu : ℤ, 1 ≤ gu ∧ grdOneGood (grdOneIota (k₁ := k₁) N') O u gu

theorem grdOne2UnionExt_of (hUp : RingOverGoodRingIsGood) : GoodRingExtendsToLargerLayer := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N N' hN hN' h gN hg hgen w hw
  obtain ⟨u, hu⟩ := exists_valuationSubring_comap_eq₆ (IntermediateField.inclusion h).toRingHom w
  exact ⟨u, hu, hUp hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N N' hN hN' h gN hg hgen w hw u hu⟩

theorem grdOne2Union_of_up (hR5 : GaloisLayerUniqueGoodReduction) (hD2 : GoodReductionGenusSumLe) (hUp : RingOverGoodRingIsGood) :
    ExistsRingGoodOnPositiveGenusLayers :=
  grdOne2Union_of towerExhaustedByFiniteLayers_holds grdOne2Cof_holds hR5 (grdOne2UnionRes_of hR5 hD2 (grdOne2UnionExt_of hUp))

end G
end PadicSections
