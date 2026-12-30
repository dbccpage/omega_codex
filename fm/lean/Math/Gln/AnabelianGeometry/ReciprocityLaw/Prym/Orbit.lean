import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitBall
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitJoin
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitTame
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitTwist

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym

theorem oneOrbit : OneOrbit := Orbit.oneOrbit_of Orbit.ballOfCircle Orbit.goodForms Orbit.twisting

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
