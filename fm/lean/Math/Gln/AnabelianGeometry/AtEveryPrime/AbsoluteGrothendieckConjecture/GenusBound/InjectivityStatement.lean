import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.InjectivityStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.W83
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
variable (p : ℕ) [Fact p.Prime]

def DifferentialInjectiveAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n) (T : PreAtEveryPrime A), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → T.Full → ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A ⊤, T.IsFormOfHomomorphism ⊤ w 0 → ∀ v : X.F, w v = 0

end AbsoluteGrothendieck.W83
