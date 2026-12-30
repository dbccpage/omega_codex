import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem twT_isGalois (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] (l : ℕ) (S : Set (HPlace k L)) : IsGalois L (twT k L A l S) := by
  unfold twT
  haveI : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Normal L E.1 :=
    fun E => E.2.2.1.to_normal
  haveI : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Algebra.IsSeparable L E.1 :=
    fun E => E.2.2.1.to_isSeparable
  exact IsGalois.mk

end G
end PadicSections
