import Gln.AnabelianGeometry.PadicSection.RationalPoint.Configuration
import Gln.AnabelianGeometry.PadicSection.RationalPoint.Constants
import Gln.AnabelianGeometry.PadicSection.RationalPoint.CuspImage
import Gln.AnabelianGeometry.PadicSection.RationalPoint.Injectivity
import Gln.AnabelianGeometry.PadicSection.RationalPoint.ExistenceUniqueness
import Gln.AnabelianGeometry.PadicSection.RationalPoint.NoNode
import Gln.AnabelianGeometry.PadicSection.RationalPoint.TameLimit
import Gln.AnabelianGeometry.PadicSection.RationalPoint.Tower

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection
open Point

theorem pointStep : PointStep :=
  pointStep_of
    (proPExistence_of (fun _ _ => nonempty_constants) configurationStep tameLimitStep noNodeStep
      cuspImageStep)
    (proPUniqueness_of (fun _ _ => nonempty_constants) configurationStep injectivityStep)

end MainClauses.AnabelianReciprocity.PadicSection
