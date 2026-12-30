import Gln.AnabelianGeometry.ReciprocityLaw.Local.TowerGaloisGroup
import Gln.AnabelianGeometry.ReciprocityLaw.Local.Cusps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local

theorem curveAscends (p : ℕ) [Fact p.Prime] : CurveAscends p :=
  Ascent.curveAscends_of (cuspsOfPresentation p)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
