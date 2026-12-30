import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement

namespace PadicSections
namespace G
open B
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem tower_isGalois₂ (S : Set (HPlace k L)) : IsGalois L (twT k L A l S) := by
  unfold twT
  have hn : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Normal L E.1 :=
    fun E => E.2.2.1.to_normal
  have hs : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Algebra.IsSeparable L E.1 :=
    fun E => E.2.2.1.to_isSeparable
  exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

theorem finiteDimensional_towerLayerField_of_isOpen {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) : FiniteDimensional L (towerLayerField H) := by
  have := tower_isGalois₂ (k := k) (A := A) (l := l) S
  refine (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).1 ?_
  exact Subgroup.isOpen_mono ((IntermediateField.le_iff_le H _).1 le_rfl) hH

end G
end PadicSections
