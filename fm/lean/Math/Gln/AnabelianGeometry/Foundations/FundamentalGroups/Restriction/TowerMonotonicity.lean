import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedOutsideMonotone

open B

theorem overSet_mono (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {S₀ S₁ : Set (HPlace k L)} (h : S₀ ⊆ S₁) (E : IntermediateField L A)
    (W : ValuationSubring E) (hW : twOverSet k L S₀ E W) : twOverSet k L S₁ E W := by
  obtain ⟨V, hV, he⟩ := hW
  exact ⟨V, h hV, he⟩

theorem unramOff_anti (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {S₀ S₁ : Set (HPlace k L)} (h : S₀ ⊆ S₁) (E : IntermediateField L A)
    (hE : twUnramOff k L A S₀ E) : twUnramOff k L A S₁ E := by
  intro W hW hk hn
  exact hE W hW hk (fun ho => hn (overSet_mono k L A h E W ho))

theorem unramifiedTower_mono (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (h : S₀ ⊆ S₁) : twT k L A l S₀ ≤ twT k L A l S₁ := by
  unfold twT
  refine iSup_le fun E => ?_
  exact le_iSup_of_le (⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, unramOff_anti k L A h E.1 E.2.2.2.2⟩ :
    {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S₁ E}) le_rfl

end UnramifiedOutsideMonotone
end G
end PadicSections
