import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.Defs

noncomputable section

namespace PadicSections
namespace G

open B

section Voc

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}

def layerResidueSet (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) : Set (IsLocalRing.ResidueField W) :=
  {z | ∃ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N ∧ IsLocalRing.residue W a = z}

def layerResidueStablePlaces {W : ValuationSubring (twT k₁ L A l (Set.range S))} (hW : TowerValuationLiesOver O W)
    (hSt : IsGaloisStableTowerValuation W) (Z : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) : Set (Set (IsLocalRing.ResidueField W)) :=
  {P | P ⊆ layerResidueSet W N ∧ (0 : IsLocalRing.ResidueField W) ∈ P ∧ (1 : IsLocalRing.ResidueField W) ∈ P ∧
    (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P ∧ x * y ∈ P) ∧ (∀ x ∈ P, -x ∈ P) ∧
    (∀ x ∈ layerResidueSet W N, x ∈ P ∨ x⁻¹ ∈ P) ∧
    (∃ b : towerRingComapBase W, grdOneLM W (IsLocalRing.residue (towerRingComapBase W) b) ∉ P) ∧
    (∀ c : IsLocalRing.ResidueField O, grdOneLM W (constantResidueToBaseResidue hW c) ∈ P) ∧
    ∀ σ ∈ Z, ∀ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N →
      (IsLocalRing.residue W a ∈ P ↔ IsLocalRing.residue W ⟨σ a, (hSt σ a).2 a.2⟩ ∈ P)}

end Voc

def CuspGroupLayerStablePlacesFinite : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, ∀ hSt : IsGaloisStableTowerValuation W,
    ∀ i : Fin n, ∀ Wp : towerPlace k₁ L A l (Set.range S), twOverSet k₁ L {S i} _ Wp.1 →
    ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N →
      (∃ σ ∈ twStab Wp, ∃ x ∈ N, σ x ≠ x) →
      (layerResidueStablePlaces hW hSt (twStab Wp) N).Finite ∧ (layerResidueStablePlaces hW hSt (twStab Wp) N).Nonempty

end G
end PadicSections
