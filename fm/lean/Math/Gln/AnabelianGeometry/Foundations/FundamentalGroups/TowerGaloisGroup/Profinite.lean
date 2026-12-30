import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

theorem isGalois_proLTower (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) : IsGalois L (twT k L A l S) := by
  have : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, IsGalois L E.1 :=
    fun E => E.2.2.1
  unfold twT
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

theorem compact_totallyDisconnected_towerGroup (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) :
    CompactSpace (towerGaloisGroup₂ k L A l S) ∧ TotallyDisconnectedSpace (towerGaloisGroup₂ k L A l S) := by
  have := isGalois_proLTower k L A l S
  exact ⟨inferInstance, inferInstance⟩

end G
end PadicSections

end
