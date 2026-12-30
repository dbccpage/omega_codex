import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Boundary.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Deformation.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Disc
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Projection.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Tangent.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Universal.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Family

theorem discExists_holds : DiscExists :=
  discExists (chartExists (projectionExists tangentBound (deformationBound tangentBound)
    nullDimension (boundaryDimension nullDimension))) familyOfChart

end MainClauses.AnabelianReciprocity.ProP.Family
