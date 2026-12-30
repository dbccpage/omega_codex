import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.Main
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.FiniteSaturation
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.SameResidue
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.TermwiseTraces
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.CommonPower
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.NormOne
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
theorem px_of_tracesToReadingsSummed (hSR : SR) (h0 : M0) (h1 : M1) (h2 : M2) (h3 : M3) (h5 : M5) (h6 : M6) (h7 : M7) (h8 : M8) (hU3 : U3)
    (hD1 : D1) (hC1 : C1) (hG0 : G0) (hG1 : G1) (hG3 : G3) (hY0 : Y0) (hB1 : B1) (hT1 : T1) (hX2 : X2) (hU0 : U0)
    (hW1 : W1) (hN1 : N1) (hL0 : L0) (hL2 : L2) (hTC : TraceAlongCurveMapStatement) (hAP : SumsOfMapsOnDiscsStatement) (hs : TracesToReadingsSummed) : GoodChartStatement :=
  px_of_chartsReadGeneratorsInto hSR h5 h0 h2 h8 hU3 h6
    (chartsReadGeneratorsInto_of_finitelyManyPoints h3 hD1 hC1 hG3 hY0 h0 hB1 hT1 hX2 hU0 hW1 hN1
      (readingForFinitelyManyPoints_of_lifts_traces (translateLiftsOnParts_holds h0 h1 h2 h3 h5 h6 h7)
        (tracesUniformPrimePower_of (tracesTermwisePrimePower_holds h0 h2 h7 hTC) (termMulPrimePower_holds hAP hG0 hL0 hL2 hG1)) hs))
end PadicSections.G.LocalCurveModels
