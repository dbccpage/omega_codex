import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingDefs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic

open AnabelianReciprocityLaw

def PuncturedCurveOfCurveFillings (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), IsProHyperbolic p X →
    (∀ (Y : X.Level) (X' : Extension Y.L) (g : ℕ), Y.Filling X' → 2 ≤ g → IsProSurfaceGroup p g X'.Δ → IsCurve p X') →
    IsPuncturedCurve p X

end MainClauses.AnabelianReciprocity.ProP.Dyadic
