import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.OneSide
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Divisible
import Gln.AnabelianGeometry.Foundations.Curves.PRank.LevelTorsion
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.PlaceEquivalence
import Gln.AnabelianGeometry.Foundations.Curves.PRank.OpenStabiliser

noncomputable section

set_option linter.style.haveILetI false

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem charP_of_ringChar_eq {ka k : Type} [Field ka] [Field k] (p : ℕ) [CharP ka p] (h : ringChar k = ringChar ka) :
    CharP k p := by
  rw [ringChar.eq ka p] at h
  exact ringChar.of_eq h

theorem natCast_pow_ne_zero_of_charP {ka k : Type} [Field ka] [Field k] (p l j : ℕ) [CharP ka p] [CharP k p]
    (hl : (l : ka) ≠ 0) : ((l ^ j : ℕ) : k) ≠ 0 := by
  rw [Nat.cast_pow]
  refine pow_ne_zero _ ?_
  intro h
  exact hl ((CharP.cast_eq_zero_iff ka p l).2 ((CharP.cast_eq_zero_iff k p l).1 h))

theorem isOpenSub_stabIn {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l))
    (hH : IsOpenSub H) (y : M ka K l) : IsOpenSub (stabIn H y) := by
  show IsOpen ((H ⊓ MulAction.stabilizer (Gal ka K l) y : Subgroup _) : Set (Gal ka K l))
  rw [Subgroup.coe_inf]
  exact IsOpen.inter hH (isOpen_stabilizer_gal y)

theorem mem_fixedField_stabIn {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l))
    (y : M ka K l) : y ∈ FixedFieldInfDelta (stabIn H y) :=
  (IntermediateField.mem_fixedField_iff _ _).2 (fun _ hg => hg.1.2)

end G
end PadicSections

end
