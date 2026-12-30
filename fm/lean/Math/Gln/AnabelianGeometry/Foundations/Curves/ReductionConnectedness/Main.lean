import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.OfBoundedCoordinates
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.IntegralBasis
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.TraceMatrixInvertible
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.CramerRule
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.GaussLemma
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.IntegralTrace
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.PolynomialCriterion
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.GaussInversion
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionExists

namespace PadicSections
namespace G

theorem GrdNineC_holds : ReductionGraphConnected :=
  GrdNineC_of_cut GrdNineCCutBasis_holds
    (GrdNineCCutT_coord GrdNineCCutTFin_holds
      (GrdNineCCutTTr_of (GrdNineBIntD_int GrdGaussEx_holds) (grdNineAFormsPoly_of GrdGaussEx_holds))
      GrdNineCCutTDet_holds GrdNineCCutTGauss_holds)

end G
end PadicSections
