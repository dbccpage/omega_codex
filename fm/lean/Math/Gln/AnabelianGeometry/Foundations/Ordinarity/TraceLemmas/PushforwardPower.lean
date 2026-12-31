import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem place_push_pow_eq_iterate {k F : Type u} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (V : HPlace k F) (n : ℕ) : HPlace.push (ConstantPreservingAutPowers.pow s n) V = (HPlace.push s)^[n] V := by
  induction n with
  | zero => exact ConstantPreservingAutPowers.push_one V
  | succ n ih =>
    change HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s n)) V = _
    rw [ConstantPreservingAutPowers.push_mul, ih, Function.iterate_succ_apply']

theorem placeActionPow_holds (q : ℕ) : PlaceActionPow.{u} q := by
  intro k F _ _ _ _ _ _ _ _ _ _ _ _ m i hi V
  exact place_push_pow_eq_iterate m.pi V i

end O
end PadicSections
