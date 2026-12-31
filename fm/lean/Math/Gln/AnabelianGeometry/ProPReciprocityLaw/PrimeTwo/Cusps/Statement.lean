import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP
open AnabelianReciprocityLaw

def ProPLawWithCuspsAtEveryPrime : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), p.Prime →
    IsProHyperbolic p X → IsGeometricWithCusps p X → IsPuncturedCurve p X

end MainClauses.AnabelianReciprocity.ProP
