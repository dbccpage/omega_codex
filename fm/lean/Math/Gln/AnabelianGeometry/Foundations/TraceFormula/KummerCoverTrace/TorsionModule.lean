import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ConormPrincipal
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections
namespace G
namespace PicZeroTorsionModule

open PadicSections.B

variable {Om F : Type} [Field Om] [Field F] [Algebra Om F]

theorem div0_push_comp (hd : PlaceDegreeAutInvariant.{0}) (s t u : ConstantPreservingAut₃ Om F) (h : ∀ z, u.σ z = s.σ (t.σ z))
    (D : DegreeZeroDivisors Om F) : DegreeZeroDivisors.push hd u D = DegreeZeroDivisors.push hd s (DegreeZeroDivisors.push hd t D) :=
  Subtype.ext (ConstantDivisorClasses.div_push_comp s t u h D)

theorem pic0_push_comp₂ (hd : PlaceDegreeAutInvariant.{0}) (s t u : ConstantPreservingAut₃ Om F) (h : ∀ z, u.σ z = s.σ (t.σ z))
    (x : PicardZero Om F) : PicardZero.push hd u x = PicardZero.push hd s (PicardZero.push hd t x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    change QuotientAddGroup.mk (DegreeZeroDivisors.push hd u D) = QuotientAddGroup.mk (DegreeZeroDivisors.push hd s (DegreeZeroDivisors.push hd t D))
    rw [div0_push_comp hd s t u h]

theorem pic0Tors_push_comp (hd : PlaceDegreeAutInvariant.{0}) (s t u : ConstantPreservingAut₃ Om F) (h : ∀ z, u.σ z = s.σ (t.σ z))
    (n : ℕ) (x : Pic0Tors Om F n) :
    Pic0Tors.push hd u n x = Pic0Tors.push hd s n (Pic0Tors.push hd t n x) :=
  Subtype.ext (pic0_push_comp₂ hd s t u h x.1)

theorem div0_id (hd : PlaceDegreeAutInvariant.{0}) (s : ConstantPreservingAut₃ Om F) (h : ∀ z, s.σ z = z)
    (D : DegreeZeroDivisors Om F) : DegreeZeroDivisors.push hd s D = D := by
  apply Subtype.ext
  have e : ∀ V : HPlace Om F, HPlace.push s V = V := by
    intro V
    apply Subtype.ext
    ext x
    change s.σ.symm x ∈ V.1 ↔ x ∈ V.1
    have : s.σ.symm x = x := by
      apply s.σ.injective; rw [RingEquiv.apply_symm_apply, h]
    rw [this]
  change Finsupp.mapDomain (HPlace.push s) (D : HDiv Om F) = D
  have : HPlace.push s = id := funext e
  rw [this, Finsupp.mapDomain_id]

theorem tors_id (hd : PlaceDegreeAutInvariant.{0}) (s : ConstantPreservingAut₃ Om F) (h : ∀ z, s.σ z = z)
    (n : ℕ) (x : Pic0Tors Om F n) : Pic0Tors.push hd s n x = x := by
  apply Subtype.ext
  change PicardZero.push hd s x.1 = x.1
  induction x.1 using QuotientAddGroup.induction_on with
  | H D =>
    change QuotientAddGroup.mk (DegreeZeroDivisors.push hd s D) = (QuotientAddGroup.mk D : PicardZero Om F)
    rw [div0_id hd s h]

@[reducible] def PicZeroTorsionZModModule (n : ℕ) [NeZero n] : Module (ZMod n) (Pic0Tors Om F n) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext (by
    rw [AddSubgroup.coe_nsmul]; exact x.2))

end PicZeroTorsionModule
end G
end PadicSections
