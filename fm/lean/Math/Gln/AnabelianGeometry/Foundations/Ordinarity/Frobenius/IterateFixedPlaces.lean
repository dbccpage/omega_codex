import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.FixedPlacesFinite
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem place_push_pow_eq_iterate₄ (s : ConstantPreservingAut₃ k F) (n : ℕ) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.pow s n) V = (HPlace.push s)^[n] V := by
  induction n with
  | zero => exact ConstantPreservingAutPowers.push_one V
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact ConstantPreservingAutPowers.push_mul s (ConstantPreservingAutPowers.pow s n) V

theorem frobeniusPowFixedPlacesFinite_of_base (q : ℕ) (hB : PadicSections.V.CurveBasicProperties.{u}) : FrobeniusPowFixedPlacesFinite.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m i hi
  have h := frobeniusFixedPlacesFinite_of_curveFacts q hB k F hq hk hF m i hi
  simpa only [place_push_pow_eq_iterate₄] using h

end O
end PadicSections
