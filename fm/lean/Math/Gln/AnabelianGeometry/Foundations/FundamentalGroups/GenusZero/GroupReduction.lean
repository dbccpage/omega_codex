import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.MatchedActionsStatement

noncomputable section

namespace PadicSections
namespace G

def TypeZeroMarkedProperties : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n : ℕ), 3 ≤ n →
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (F : Subgroup E'), IsClosed (F : Set E') →
  ∀ c' : Fin n → F, GenusZeroNumberField.IsMarkedKernelTypeZero l F c' →
    ∃ ch : Fin (n - 1) → F →* Multiplicative ℤ_[l],
      GenusZeroNumberField.IsMarkedProLGroup l F (fun i : Fin (n - 1) => c' (Fin.castLE (Nat.sub_le n 1) i)) ch

def MatchExtensionOfRigidity : Prop := MarkedProLActionRigidity → TypeZeroMarkedProperties → GenusZeroMatchExtension

theorem genusZeroMatchExtension_of (h : MatchExtensionOfRigidity) (hw : MarkedProLActionRigidity) (ht : TypeZeroMarkedProperties) : GenusZeroMatchExtension := h hw ht

end G
end PadicSections
