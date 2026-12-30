import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

theorem tower_isGalois (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) : IsGalois L (twT k L A l S) := by
  have hN : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Normal L E.1 :=
    fun E => E.2.2.1.to_normal
  have hS : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E},
      Algebra.IsSeparable L E.1 :=
    fun E => E.2.2.1.to_isSeparable
  unfold twT
  exact { to_isSeparable := IntermediateField.isSeparable_iSup L A (t := Subtype.val) (h := hS),
          to_normal := IntermediateField.normal_iSup L A (t := Subtype.val) (h := hN) }

theorem proLTower_mono_places (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S S' : Set (HPlace k L)) (h : S ⊆ S') : twT k L A l S ≤ twT k L A l S' := by
  refine iSup_le fun E => ?_
  refine le_iSup_of_le ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, ?_⟩ le_rfl
  intro W hW hk hS
  exact E.2.2.2.2 W hW hk fun ⟨V, hV, hc⟩ => hS ⟨V, h hV, hc⟩

end G
end PadicSections

end
