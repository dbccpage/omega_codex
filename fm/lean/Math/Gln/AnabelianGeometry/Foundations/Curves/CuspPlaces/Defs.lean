import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.CuspPlaceDefs

noncomputable section

namespace PadicSections
namespace G

open B

def stabilizesResidueValuationSubring {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {l n : ℕ} {S : Fin n → HPlace k₁ L} {W : ValuationSubring (twT k₁ L A l (Set.range S))}
    (hSt : IsGaloisStableTowerValuation W) (σ : towerGaloisGroup₂ k₁ L A l (Set.range S))
    (Y : ValuationSubring (IsLocalRing.ResidueField W)) : Prop :=
  ∀ a : W, IsLocalRing.residue W a ∈ Y ↔ IsLocalRing.residue W ⟨σ a, (hSt σ a).2 a.2⟩ ∈ Y

def CuspGroupStabilizesResidueFieldPlace : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, ∀ hSt : IsGaloisStableTowerValuation W,
    ∀ i : Fin n, ∃ Y : ValuationSubring (IsLocalRing.ResidueField W),
      Y.comap (grdOneLM W) ≠ ⊤ ∧ (∀ c : IsLocalRing.ResidueField O, grdOneLM W (constantResidueToBaseResidue hW c) ∈ Y) ∧
      ∃ Wp : towerPlace k₁ L A l (Set.range S), twOverSet k₁ L {S i} _ Wp.1 ∧
        ∀ σ ∈ twStab Wp, stabilizesResidueValuationSubring hSt σ Y

end G
end PadicSections
