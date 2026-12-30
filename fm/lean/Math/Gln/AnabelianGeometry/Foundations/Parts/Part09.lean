import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.MatchedActionsStatement

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

def TowerAuxiliaryStatement₂ : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]), (∃ i, i ≠ i0) → IsMarkedProLGroup l D x ch →
  ∀ j, 1 ≤ j → ∀ (de be : D ≃ₜ* D) (Q : ℕ) (g : I → D), 2 ≤ Q →
    (∀ i, be (x i) = g i * x i ^ Q * (g i)⁻¹) → ExistsConjugatorAtDepth x i0 j de →
    ExistsConjugatorAtDepth x i0 (j + 1) ((be.symm.trans (de.trans be)).trans de.symm) → ExistsConjugatorAtDepth x i0 (j + 1) de

end AutFiltrationInduction
end G
end PadicSections
