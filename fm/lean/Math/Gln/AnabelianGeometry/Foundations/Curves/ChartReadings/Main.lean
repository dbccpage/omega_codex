import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.IntegerMultiple
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DualBases
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.Difference
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.Algebraicity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem chartsReadGeneratorsInto_of_finitelyManyPoints (hM3 : M3) (hD1 : D1) (hC1 : C1) (h3 : G3) (hy : Y0) (h0 : M0) (hB1 : B1) (hT1 : T1) (hX2 : X2)
    (hU0 : U0) (hW1 : W1) (hN1 : N1) (hc : ReadingForFinitelyManyPoints) : ChartsReadGeneratorsInto :=
  chartsReadGeneratorsInto_of₂ hM3 hD1 hC1 h3 hy (partsHaveDualBases_of h0 hB1) (readingQuaternionReduction_of hT1 hX2 hU0 hW1 hN1) (stableUnderQuaternions_of hT1 hU0 hW1 hN1) hc
end PadicSections.G.LocalCurveModels
