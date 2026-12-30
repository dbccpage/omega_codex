import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.Constants

noncomputable section

namespace PadicSections
namespace G
namespace IntegralRationalFunctionResidue

open HE ConstantsValuationRigidity Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

abbrev iota (p : ℕ) [Fact p.Prime] : (ZMod p)[X] →+* RatFuncZModClosure p :=
  (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).comp (algebraMap (ZMod p)[X] (RatFunc (ZMod p)))

theorem iota_X : iota p X = cX p := by
  simp [iota, cX, RatFunc.algebraMap_X]

theorem iota_mem (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p}
    (hc : c ∈ kSet (K := RatFunc (ZMod p)) p) (hW : W.valuation (cX p - c) < 1) (f : (ZMod p)[X]) :
    iota p f ∈ W := by
  have hXW : cX p ∈ W := by
    have h1 : cX p - c ∈ W := (W.valuation_le_one_iff _).mp hW.le
    have h2 : c ∈ W := cs_mem W (p := p) hc
    have := add_mem h1 h2
    simpa using this
  induction f using Polynomial.induction_on with
  | C a =>
    have : iota p (C a) = ((a.val : ℕ) : RatFuncZModClosure p) := by
      rw [← map_natCast (iota p), ← map_natCast C, ZMod.natCast_zmod_val]
    rw [this]
    exact natCast_mem W _
  | add f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  | monomial k a h =>
    rw [pow_succ, ← mul_assoc, map_mul, iota_X]
    exact mul_mem h hXW

end IntegralRationalFunctionResidue
end G
end PadicSections

end
