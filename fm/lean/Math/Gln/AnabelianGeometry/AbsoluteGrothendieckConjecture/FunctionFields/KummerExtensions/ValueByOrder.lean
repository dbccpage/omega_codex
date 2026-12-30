import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ValuesAtPlaces

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_place_over_point_of_line (a : Option (Qb p)) : ∃ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O a := exists_valuationSubring_over_point p a

theorem valuation_algebraMap_eq_uniformizer_pow {O : ValuationSubring (RatFuncAlgClosure p)} {a : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O a) {f : RatFunc (Qb p)}
    (hf : f ≠ 0) :
    O.valuation (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f) = O.valuation (un p a) ^ lineOrd p a f := valuation_eq_pow_lineOrd p hO hf

theorem lineOrd_mul_eq_add (a : Option (Qb p)) {f g : RatFunc (Qb p)} (hf : f ≠ 0) (hg : g ≠ 0) :
    lineOrd p a (f * g) = lineOrd p a f + lineOrd p a g := lineOrd_mul p a hf hg

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
