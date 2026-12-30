import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Defs

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def lineOrd : Option (Qb p) → RatFunc (Qb p) → ℤ
  | some a, f => (f.num.rootMultiplicity a : ℤ) - f.denom.rootMultiplicity a
  | none, f => (f.denom.natDegree : ℤ) - f.num.natDegree

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
