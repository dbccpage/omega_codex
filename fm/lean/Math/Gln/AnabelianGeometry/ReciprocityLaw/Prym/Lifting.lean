import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingDimensions
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingKummer
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingLattices
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingScalars
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingTate

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open Lifting

theorem cyclicRigidity : CyclicRigidity :=
  cyclicRigidity_of_cohomology (cohomologyRigidity (tateRigidity dimensionCount latticesExist))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
