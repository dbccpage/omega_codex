import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP
open AnabelianReciprocityLaw

def ProPReciprocityWithCusps : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K), p ≠ 2 → IsProHyperbolic p X →
    (IsPuncturedCurve p X ↔ HasWeilLayers p X) ∧ (IsPuncturedCurve p X ↔ HasAutomorphicLayers p X)

end MainClauses.AnabelianReciprocity.ProP
