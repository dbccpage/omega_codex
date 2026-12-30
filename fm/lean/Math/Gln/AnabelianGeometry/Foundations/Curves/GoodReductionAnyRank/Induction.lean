import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.CompositionStatement

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerGoodReductionOfRankOne_of_coarsening (hT : GoodReductionTrivialValuation) (hC : ExistsRankOneCoarsening) (hR : ResidueFieldClosedSmallerTrdeg)
    (hU : InertiaConditionCoarsening) (hS : GoodReductionCompositionWithCounts) : TowerGoodReductionOfRankOne := by
  intro hOne p l n g hp hl hpl
  suffices key : ∀ d : ℕ, ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L]
      [Algebra k₁ L] [Field A] [Algebra L A] (s : Finset k₁), s.card ≤ d →
      Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁ →
      ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
      ∀ O : ValuationSubring k₁, HR.InO k₁ L A l S O → TowerHasGoodReductionAt l n g k₁ L A S O by
    intro k₁ L A _ _ _ _ _ _ _ ⟨s, hs⟩ S hCu hG O hIn
    exact key s.card k₁ L A s le_rfl hs S hCu hG O hIn
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro k₁ L A _ _ _ _ _ _ _ s hsd hs S hCu hG O hIn
  by_cases hO : O = ⊤
  · subst hO; exact hT l n g k₁ L A S hCu
  obtain ⟨O₁, hle, h1, hkeep⟩ := hC p hp k₁ ⟨s, hs⟩ O hO
  have hIn1 := hU l n k₁ L A S O O₁ hle hIn
  have hGR1 := hOne p l n g hp hl hpl k₁ L A ⟨s, hs⟩ S hCu hG O₁ h1 hIn1
  obtain ⟨hac, hch, s', hs'c, hs'⟩ := hR p hp k₁ O₁ h1.1 s hs
  refine hS l n g k₁ L A S hCu hG O O₁ hle hkeep hIn hGR1 ?_
  intro Lb Ab _ _ _ _ Sb hCb hGb hInb
  have := hac; have := hch
  exact ih s'.card (lt_of_lt_of_le hs'c hsd) (IsLocalRing.ResidueField O₁) Lb Ab s' le_rfl hs' Sb hCb hGb _ hInb

end G
end PadicSections
