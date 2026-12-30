import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Cut.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Specialize
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Rank.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Readings.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Bound

theorem periodBound : PeriodBound :=
  periodBound_of existsCut (nearbyConjugatesAgree existsPresentation sameImagesOfPresentation)
    readingsAgree rankLE

end MainClauses.AnabelianReciprocity.ProP.Bound
