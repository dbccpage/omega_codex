import Gln.AnabelianGeometry.ReciprocityLaw.Local.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem localLaw : LocalLaw :=
  Local.localLaw_of fun L _ _ Y => (curveIffCurveOver L Y).trans (curveOverIffModel L L Y)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
