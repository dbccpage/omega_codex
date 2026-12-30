import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Reduction

noncomputable section

namespace PadicSections
namespace G

open B

section Eq

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}

theorem grdOne2T1_eq
    (hExh : ∀ x : twT k₁ L A l (Set.range S), ∃ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N ∧ x ∈ N)
    (hCof : ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N →
      ∃ N' : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N' ∧ N ≤ N' ∧
        ∃ g' : ℤ, 1 ≤ g' ∧ grdOneGen (k₁ := k₁) N' g')
    (hR5 : ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → ∀ gN : ℤ, 1 ≤ gN →
      grdOneGen (k₁ := k₁) N gN → ∃! w : ValuationSubring N, grdOneGood (grdOneIota (k₁ := k₁) N) O w gN)
    (W W' : ValuationSubring (twT k₁ L A l (Set.range S)))
    (hW : ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → ∀ gN : ℤ, 1 ≤ gN →
      grdOneGen (k₁ := k₁) N gN → grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gN)
    (hW' : ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N → ∀ gN : ℤ, 1 ≤ gN →
      grdOneGen (k₁ := k₁) N gN → grdOneGood (grdOneIota (k₁ := k₁) N) O (W'.comap N.val.toRingHom) gN) :
    W = W' := by
  ext x
  obtain ⟨N, hN, hx⟩ := hExh x
  obtain ⟨N', hN', hle, g', hg', hgen⟩ := hCof N hN
  have e : W.comap N'.val.toRingHom = W'.comap N'.val.toRingHom :=
    (hR5 N' hN' g' hg' hgen).unique (hW N' hN' g' hg' hgen) (hW' N' hN' g' hg' hgen)
  have hx' : x ∈ N' := hle hx
  have h1 : x ∈ W ↔ (⟨x, hx'⟩ : N') ∈ W.comap N'.val.toRingHom := by
    rw [ValuationSubring.mem_comap]; rfl
  have h2 : x ∈ W' ↔ (⟨x, hx'⟩ : N') ∈ W'.comap N'.val.toRingHom := by
    rw [ValuationSubring.mem_comap]; rfl
  rw [h1, h2, e]

end Eq

theorem grdOne2Uniq_of (hExh : TowerExhaustedByFiniteLayers) (hCof : PositiveGenusLayersCofinal) (hR5 : GaloisLayerUniqueGoodReduction)
    (hSt : StableRingRestrictsToGoodReduction) : StableValuationUnique := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W W' hW hS hW' hS'
  exact grdOne2T1_eq (hExh k₁ L A l (Set.range S)) (hCof hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn) (hR5 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn) W W'
    (hSt hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS) (hSt hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W' hW' hS')

theorem grdOne2Ex_of (hExh : TowerExhaustedByFiniteLayers) (hCof : PositiveGenusLayersCofinal) (hR5 : GaloisLayerUniqueGoodReduction)
    (hUn : ExistsRingGoodOnPositiveGenusLayers) (hCj : GoodReductionConjugateRing) : StableValuationExists := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn
  obtain ⟨W, hW, hgood⟩ := hUn hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn
  refine ⟨W, hW, fun σ y => ?_⟩
  have hW2 : TowerValuationLiesOver O (W.comap σ.toRingEquiv.toRingHom) := by
    intro c
    rw [ValuationSubring.mem_comap]
    change σ _ ∈ W ↔ _
    rw [AlgEquiv.commutes]
    exact hW c
  have e : W.comap σ.toRingEquiv.toRingHom = W :=
    grdOne2T1_eq (hExh k₁ L A l (Set.range S)) (hCof hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn) (hR5 hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn) _ W
      (fun N hN gN h1 h2 => hCj hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW σ N hN gN h1 h2 (hgood N hN gN h1 h2)) hgood
  have h3 : σ y ∈ W ↔ y ∈ W.comap σ.toRingEquiv.toRingHom := by
    rw [ValuationSubring.mem_comap]; rfl
  rw [h3, e]

theorem rankOneGoodReductionOfPicTorsion_of_reducedTower (hTr : CyclicQuotientCountsTransfer) (hExh : TowerExhaustedByFiniteLayers) (hCof : PositiveGenusLayersCofinal)
    (hR5 : GaloisLayerUniqueGoodReduction) (hSt : StableRingRestrictsToGoodReduction) (hUn : ExistsRingGoodOnPositiveGenusLayers) (hCj : GoodReductionConjugateRing)
    (hT : StableValuationHasReducedTower) : RankOneGoodReductionOfPicTorsion :=
  rankOneGoodReductionOfPicTorsion_of_stable_valuation hTr (grdOne2Ex_of hExh hCof hR5 hUn hCj) (grdOne2Uniq_of hExh hCof hR5 hSt) hT

end G
end PadicSections
