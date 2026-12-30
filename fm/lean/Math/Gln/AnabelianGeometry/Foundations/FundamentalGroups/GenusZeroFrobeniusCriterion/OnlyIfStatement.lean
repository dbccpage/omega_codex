import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.CorollaryStatements

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

def Fr0OnlyIf : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n), ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
  (π : E →* HE.GK K) (π' : E' →* HE.GK K), Continuous π → Function.Surjective π → Continuous π' →
    Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker), GenusZeroNumberField.Keeps π c → GenusZeroNumberField.Keeps π' c' →
  ∀ (ze : ℕ → HE.Cl K), IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ S : Set (ValuationSubring K), S.Finite → InertiaInnerOutside π S → InertiaInnerOutside π' S →
  GenusZeroFrobeniusCriterion.Out hn π π' c c' →
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ((l : ClosureResidueField u) ≠ 0) →
  ∀ b b' : Fin n → Option (ClosureResidueField u), GenusZeroFrobeniusCriterion.FrO l hn π c ze u b → GenusZeroFrobeniusCriterion.FrO l hn π' c' ze u b' →
    ∃ σ : ClosureResidueField u ≃+* ClosureResidueField u, (∀ m, σ (resOr u (ze m)) = resOr u (ze m)) ∧ ∀ i, b' i = Option.map σ (b i)

end G
end PadicSections
