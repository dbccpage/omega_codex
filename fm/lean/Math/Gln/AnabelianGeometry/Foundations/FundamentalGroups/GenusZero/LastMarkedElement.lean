import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.GroupReduction

noncomputable section

namespace PadicSections
namespace G

def LastMarkedUnitValue : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : 3 ≤ n),
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (F : Subgroup E'), IsClosed (F : Set E') →
  ∀ c' : Fin n → F, GenusZeroNumberField.IsMarkedKernelTypeZero l F c' →
  ∀ ch : Fin (n - 1) → F →* Multiplicative ℤ_[l],
    GenusZeroNumberField.IsMarkedProLGroup l F (fun i : Fin (n - 1) => c' (Fin.castLE (Nat.sub_le n 1) i)) ch →
    ∀ i, IsUnit (Multiplicative.toAdd (ch i (c' ⟨n - 1, by omega⟩)))

def MatchExtensionOfRigidityUnit : Prop := MarkedProLActionRigidity → TypeZeroMarkedProperties → LastMarkedUnitValue → GenusZeroMatchExtension

end G
end PadicSections
