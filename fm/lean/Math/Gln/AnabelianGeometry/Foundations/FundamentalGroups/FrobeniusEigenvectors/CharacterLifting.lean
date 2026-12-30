import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TorsionFree

noncomputable section

namespace PadicSections
namespace G

open B

theorem character_lift_of_group_lift
    (h : ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
      (S : Set (HPlace k L)), twTowHyp k L A l S → CgLift l (towerGaloisGroup₂ k L A l S)) :
    ContinuousCharacterLiftsPrimePower := by
  intro k L A _ _ _ _ _ l S hT H hH c χ
  obtain ⟨ψ, hψ, he⟩ := h k L A l S hT H hH χ (c + 1) (Nat.succ_pos c)
  exact ⟨ψ, hψ, fun g => by rw [he g]; rfl⟩

end G
end PadicSections

end
