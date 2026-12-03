import Geometry.CylinderCovering.Angular.Admissibility
import Geometry.CylinderCovering.Angular.Aperture
import Geometry.CylinderCovering.Angular.Cubic
import Geometry.CylinderCovering.Angular.CubicEstimates
import Geometry.CylinderCovering.Angular.EqualPartition
import Geometry.CylinderCovering.Angular.GeneralArea
import Geometry.CylinderCovering.Angular.GeneralCap
import Geometry.CylinderCovering.Beams.FullStatement
import Geometry.CylinderCovering.Beams.PositivePart
import Geometry.CylinderCovering.Beams.RectangleCylinder
import Geometry.CylinderCovering.Caps.CoverageBounds
import Geometry.CylinderCovering.Caps.FiniteCylinders
import Geometry.CylinderCovering.Convexity.CanonicalRegularSimilarity
import Geometry.CylinderCovering.Convexity.CompactParallelogramCover
import Geometry.CylinderCovering.Convexity.ConvexPerturbationInverse
import Geometry.CylinderCovering.Convexity.FiniteCauchyVariation
import Geometry.CylinderCovering.Convexity.FinitePlaneMeasure
import Geometry.CylinderCovering.Convexity.GeneralCapFamily
import Geometry.CylinderCovering.Convexity.GeneralCapScalarHelpers
import Geometry.CylinderCovering.Convexity.InverseSqrtBounds
import Geometry.CylinderCovering.Convexity.OpenThickening
import Geometry.CylinderCovering.Convexity.RegularSimilarityBasis
import Geometry.CylinderCovering.Convexity.SpectralNormComparison
import Geometry.CylinderCovering.Convexity.ThresholdInverse
import Geometry.CylinderCovering.Cubic.ScalarEstimates
import Geometry.CylinderCovering.Footprints.Limits
import Geometry.CylinderCovering.Nilpotent.ExplicitCorollaries
import Geometry.CylinderCovering.Nilpotent.ZeroProfile
import Geometry.CylinderCovering.Physical.HalfTilt
import Geometry.CylinderCovering.Physical.MinimumExamples
import Geometry.CylinderCovering.Radial.Alignment
import Geometry.CylinderCovering.Rational.Bundle
import Geometry.CylinderCovering.Rational.NormalizedCost
import Geometry.CylinderCovering.Rational.PotentialExamples
import Geometry.CylinderCovering.Rational.StrictInverse
import Geometry.CylinderCovering.Rational.UncenteredCoefficients
import Geometry.CylinderCovering.Results
import Geometry.CylinderCovering.Simplex.ZeroShift

namespace OAI

namespace CylinderCovering

theorem fourPaperMain :
    AngularExplicitStatement ∧
    RuledApproximation.HyperbolicStatement ∧
    RuledApproximation.NilpotentC1Statement ∧
    RegularParallelogramCounterexampleStatement ∧
    RegularOpenCounterexampleStatement ∧
    RadialSweep.AlignedStatement ∧
    RadialSweep.ActualSweepStatement := by
  exact ⟨angularExplicit, ruledHistorical.1, nilpotentC1,
    regularParallelogramCounterexample, regularOpenCounterexample,
    radialAligned, radialActualSweep⟩

end CylinderCovering

end OAI
