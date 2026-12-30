import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerDefs

noncomputable section

namespace PadicSections
namespace G

open B

def grdOneLayer {L M : Type} [Field L] [Field M] [Algebra L M] (N : IntermediateField L M) : Prop :=
  FiniteDimensional L N ∧ IsGalois L N

def grdOneIota {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M] [Algebra L M]
    (N : IntermediateField L M) : k₁ →+* N :=
  (algebraMap L N).comp (algebraMap k₁ L)

def grdOneGen {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M] [Algebra L M]
    (N : IntermediateField L M) (g : ℤ) : Prop :=
  letI := (grdOneIota (k₁ := k₁) N).toAlgebra
  IsGenus k₁ N g

def TowerExhaustedByFiniteLayers : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (x : twT k L A l S),
    ∃ N : IntermediateField L (twT k L A l S), grdOneLayer N ∧ x ∈ N

def PositiveGenusLayersCofinal : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N →
    ∃ N' : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N' ∧ N ≤ N' ∧
      ∃ g' : ℤ, 1 ≤ g' ∧ grdOneGen (k₁ := k₁) N' g'

def GaloisLayerUniqueGoodReduction : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → ∀ gN : ℤ, 1 ≤ gN → grdOneGen (k₁ := k₁) N gN →
    ∃! w : ValuationSubring N, grdOneGood (grdOneIota (k₁ := k₁) N) O w gN

def StableRingRestrictsToGoodReduction : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W → IsGaloisStableTowerValuation W →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → ∀ gN : ℤ, 1 ≤ gN → grdOneGen (k₁ := k₁) N gN →
    grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gN

def ExistsRingGoodOnPositiveGenusLayers : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∃ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W ∧
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → ∀ gN : ℤ, 1 ≤ gN → grdOneGen (k₁ := k₁) N gN →
    grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gN

def GoodReductionConjugateRing : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W → ∀ σ : towerGaloisGroup₂ k₁ L A l (Set.range S),
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → ∀ gN : ℤ, 1 ≤ gN → grdOneGen (k₁ := k₁) N gN →
    grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gN →
    grdOneGood (grdOneIota (k₁ := k₁) N) O ((W.comap σ.toRingEquiv.toRingHom).comap N.val.toRingHom) gN

end G
end PadicSections
