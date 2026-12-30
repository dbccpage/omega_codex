import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.OfIntegrality
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.LatticeDenominator
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.LatticePivots
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.LatticeScaling
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.LatticeDecomposition
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.GaussInversion
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionExists
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.IntegralAtInfinity

namespace PadicSections
namespace G

theorem GrdNineC_of_cut (hB : IntegralClosurePolynomialBasis) (hC : IntegralBasisBoundedCoordinates) : ReductionGraphConnected :=
  GrdNineC_of_leaves (GrdNineBIntD_int GrdGaussEx_holds) (GrdNineBIntD_int' GrdGaussEx_holds)
    GrdNineCShift_holds
    (GrdNineCLat_of (GrdNineCLatCut_of hB hC GrdNineCShift_holds) GrdNineCLatMid_holds
      GrdNineCLatScale_holds)

end G
end PadicSections
