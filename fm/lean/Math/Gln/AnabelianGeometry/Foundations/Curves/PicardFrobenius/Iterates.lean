import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.PeriodicityStatements
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Powers

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem pic0_push_comp {k F : Type} [Field k] [Field F] [Algebra k F] (s t u : ConstantPreservingAut₃ k F)
    (h : ∀ y, u.σ y = s.σ (t.σ y)) (x : PicardZero k F) :
    PicardZero.push placeDegreeAutInvariant_holds u x =
      PicardZero.push placeDegreeAutInvariant_holds s (PicardZero.push placeDegreeAutInvariant_holds t x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact divisor_push_comp s t u h D.1

theorem pic0_push_eq_self_of_forall_eq {k F : Type} [Field k] [Field F] [Algebra k F] (u : ConstantPreservingAut₃ k F)
    (h : ∀ y, u.σ y = y) (x : PicardZero k F) : PicardZero.push placeDegreeAutInvariant_holds u x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact divisor_push_id u h D.1

theorem picardActionIterate_holds : PicardActionIterate := by
  intro k F _ _ _ s M D
  induction M with
  | zero =>
      rw [Function.iterate_zero_apply]
      exact (pic0_push_eq_self_of_forall_eq _ (fun y => PadicSections.O.ConstantPreservingAutPowers.pow_zero_apply s y) D).symm
  | succ M ih =>
      rw [Function.iterate_succ_apply', ih]
      exact (pic0_push_comp s (PadicSections.O.ConstantPreservingAutPowers.pow s M) (PadicSections.O.ConstantPreservingAutPowers.pow s (M + 1))
        (fun y => PadicSections.O.ConstantPreservingAutPowers.pow_succ_apply s M y) D).symm

end G
end PadicSections

end
