import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.FromTwoHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.IndexPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Main02

namespace PadicSections
namespace G

theorem core_of_V (p l n : ℕ) (hVB : VBlockOut) : FibreDifferenceConclusion p l n :=
  fibreDifferenceConclusion_of_movingPointsCommonClass p l n hVB o2OutFull indexBihomPolynomials_holds

end G
end PadicSections
