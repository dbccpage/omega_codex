import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.FromFiniteness
import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.FinitePoints
import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.FinitePlaces
import Gln.AnabelianGeometry.Foundations.Curves.AffinePoints.Main
import Gln.AnabelianGeometry.Foundations.Assembly.Correspondences.Part01

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

theorem PtSplit_holds : PtSplit :=
  pointSplit_of_finiteness (rationalPointsOffExceptionalFinite_of (IntegralPointsResidue.pointsAsAlgebraHoms_holds CorrespondencesPart01.correspondence_holds)) exceptionalPlacesFinite_holds

end Hzk
end G
end PadicSections
