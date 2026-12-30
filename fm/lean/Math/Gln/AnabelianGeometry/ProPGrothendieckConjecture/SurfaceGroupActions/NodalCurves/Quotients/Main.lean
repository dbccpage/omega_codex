import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.Existence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.DescendedAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.Components

namespace ProPGrothendieck.NodalCurveReduction
theorem quo_of_loc : ComponentQuotient → QuotientStatement := fun h => quo_join (quo_one (quo_three h)) quo_two
end ProPGrothendieck.NodalCurveReduction
