import Gln.AnabelianGeometry.ProPReciprocityLaw.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP
open SectionsAndComplements AnabelianReciprocityLaw

def ProPLawAtEveryPrime : Prop :=
  ∀ (p g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), p.Prime → 2 ≤ g →
    IsProSurfaceGroup p g X.Δ → IsGeometric p X → IsCurve p X

end MainClauses.AnabelianReciprocity.ProP
