import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.IdempotentAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Division
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.ConstantFunctions

namespace PadicSections
namespace G

theorem GrdNineC_of_leaves (hInt : IntegralOverPolynomialRing) (hInt' : IntegralOverInversePolynomialRing)
    (hSh : IntegralMulInvPowIntegral) (hL : GaussLatticeCommonDenominator) : ReductionGraphConnected :=
  GrdNineC_of (GrdNineCIdem_of hInt) (GrdNineCIdem'_of hInt' hSh) GrdNineCDiv_holds hL
    GrdNineCConst_holds

end G
end PadicSections
