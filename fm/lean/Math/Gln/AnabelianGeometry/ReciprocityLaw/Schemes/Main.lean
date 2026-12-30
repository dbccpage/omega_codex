import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Comparison
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.CurveOfField
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.CuspidalInertia

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open Schemes

theorem curveOverIffModel : Step.CurveOverIffModel :=
  curveOverIffModel_of fieldOfCurve curveOfField comparisonExists cuspidalInertiaEq

theorem curveIffCurveOver : Step.CurveIffCurveOver :=
  curveIffCurveOver_of fieldOfCurve comparisonExists

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
