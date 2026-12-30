import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.W83
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
variable (p : ℕ) [Fact p.Prime]

def DifferentialInjective : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n) (T : Pre A), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    2 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x → T.Full → ∀ w ∈ WeightOneHomomorphisms A ⊤, T.IsFormOfHomomorphism ⊤ w 0 → ∀ v : X.F, w v = 0

end AbsoluteGrothendieck.W83
