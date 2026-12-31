import Gln.AnabelianGeometry.ReciprocityLaw.Complements.AbelJacobi
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.AlbaneseDescent
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.EffectiveDescent
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Rigidity
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.TateModule

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements

variable (jacobian : Jacobians.JacobianExists)
  (curves : ∀ (k : Type) [Field k] [CharZero k], CurvesOver k)
include jacobian curves

theorem jacobianOfCurve_of : JacobianOfCurve :=
  jacobianOfCurve_of_abelJacobi
    (abelJacobi_of jacobian rigidity (albaneseDescent_of effectiveDescent) curves)

theorem homologyIsTate_of (kummer : Reduction.Kummer) (weil : WeilPairingExists) : HomologyIsTate :=
  homologyIsTate_of_abelJacobi
    (abelJacobi_of jacobian rigidity (albaneseDescent_of effectiveDescent) curves) kummer weil

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
