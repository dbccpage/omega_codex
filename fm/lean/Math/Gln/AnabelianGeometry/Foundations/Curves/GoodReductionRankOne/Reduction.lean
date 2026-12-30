import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Defs

noncomputable section

namespace PadicSections
namespace G

open B

section Glue

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

private theorem towerValuationLiesOver_comap {O : ValuationSubring k₁}
    {W : ValuationSubring (twT k₁ L A l (Set.range S))}
    {φ : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S)}
    (hW : TowerValuationLiesOver O W) (h1 : GrdKeeps O φ) : TowerValuationLiesOver O (W.comap φ.toRingHom) := by
  intro c
  obtain ⟨c', hc', hO⟩ := h1.2 c
  rw [ValuationSubring.mem_comap]
  change φ _ ∈ W ↔ _
  rw [hc', hW c', hO]

private theorem isGaloisStableTowerValuation_comap {O : ValuationSubring k₁}
    {W : ValuationSubring (twT k₁ L A l (Set.range S))}
    {φ : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S)}
    (hS : IsGaloisStableTowerValuation W) (_h1 : GrdKeeps O φ) (h2 : GrdKeeps O φ.symm) :
    IsGaloisStableTowerValuation (W.comap φ.toRingHom) := by
  intro σ y
  have hf : ∀ x : L, (φ.symm.trans (σ.toRingEquiv.trans φ)) (algebraMap L _ x) = algebraMap L _ x := by
    intro x
    obtain ⟨y', hy'⟩ := h2.1 x
    change φ (σ (φ.symm (algebraMap L _ x))) = _
    rw [hy', AlgEquiv.commutes, ← hy', RingEquiv.apply_symm_apply]
  let τ : towerGaloisGroup₂ k₁ L A l (Set.range S) := AlgEquiv.ofRingEquiv (f := φ.symm.trans (σ.toRingEquiv.trans φ)) hf
  have hτ : τ (φ y) = φ (σ y) := by
    change φ (σ (φ.symm (φ y))) = _
    rw [RingEquiv.symm_apply_apply]
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  change φ (σ y) ∈ W ↔ φ y ∈ W
  rw [← hτ]
  exact hS τ (φ y)

end Glue

theorem rankOneGoodReductionOfPicTorsion_of_stable_valuation (hD : CyclicQuotientCountsTransfer) (hE : StableValuationExists) (hU : StableValuationUnique)
    (hT : StableValuationHasReducedTower) : RankOneGoodReductionOfPicTorsion := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn
  obtain ⟨W, hW, hS⟩ := hE hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn
  refine ⟨W, hW, ?_, hT hD hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS⟩
  intro φ h1 h2
  exact hU hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn _ W (towerValuationLiesOver_comap hW h1)
    (isGaloisStableTowerValuation_comap hS h1 h2) hW hS

end G
end PadicSections
