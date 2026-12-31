import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

noncomputable section

namespace PadicSections
namespace G
namespace PicZeroInPic

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def iota (k F : Type) [Field k] [Field F] [Algebra k F] : PicardZero k F →+ Pic k F :=
  QuotientAddGroup.map _ _ (DegreeZeroDivisors k F).subtype (by
    intro D hD
    rw [AddSubgroup.mem_addSubgroupOf] at hD
    exact hD)

theorem iota_mk (D : DegreeZeroDivisors k F) :
    iota k F (QuotientAddGroup.mk D) = QuotientAddGroup.mk (D : HDiv k F) := rfl

theorem iota_inj : Function.Injective (iota k F) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro z hz
  induction z using QuotientAddGroup.induction_on with
  | H D =>
    rw [AddMonoidHom.mem_ker, iota_mk, QuotientAddGroup.eq_zero_iff] at hz
    rw [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact hz

theorem iota_range (y : Pic k F) : y ∈ HR.pic0Set k F ↔ ∃ z, iota k F z = y := by
  constructor
  · rintro ⟨D, rfl⟩; exact ⟨QuotientAddGroup.mk D, rfl⟩
  · rintro ⟨z, rfl⟩
    induction z using QuotientAddGroup.induction_on with
    | H D => exact ⟨D, rfl⟩

theorem iota_push (hd : PlaceDegreeAutInvariant.{0}) (s : ConstantPreservingAut₃ k F) (z : PicardZero k F) :
    iota k F (PicardZero.push hd s z) = Pic.push s (iota k F z) := by
  induction z using QuotientAddGroup.induction_on with
  | H D => rfl

end PicZeroInPic
end G
end PadicSections
