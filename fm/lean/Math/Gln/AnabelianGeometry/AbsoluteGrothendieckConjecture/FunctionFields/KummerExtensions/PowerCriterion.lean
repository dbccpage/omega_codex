import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.PrincipalDivisorDegree

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem finsum_lineOrd_eq_zero {f : RatFunc (Qb p)} (hf : f ≠ 0) :
    (Function.support fun a : Option (Qb p) => lineOrd p a f).Finite ∧ ∑ᶠ a, lineOrd p a f = 0 := support_finite_and_finsum_lineOrd_eq_zero p hf

theorem exists_C_mul_pow_of_dvd_lineOrd {f : RatFunc (Qb p)} (hf : f ≠ 0) (h : ∀ a : Qb p, (p : ℤ) ∣ lineOrd p (some a) f) :
    ∃ c : Qb p, ∃ g : RatFunc (Qb p), f = RatFunc.C c * g ^ p := eq_C_mul_pow_of_forall_dvd_lineOrd p hf h

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
