import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.ComparisonChartExistence
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.Main
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.FiniteValues
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.FiniteFibres
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.Part01
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.Part02

namespace PadicSections.G.LocalCurveModels

theorem goodChart_of_statements (hSR : SR) (h0 : M0) (h1 : M1) (h2 : M2) (h3 : M3) (h5 : M5) (h6 : M6)
    (h7 : M7) (h8 : M8) (hCn : ModelConstantsStatement) (hU3 : U3) (hD1 : D1) (hC1 : C1) (hG0 : G0) (hG1 : G1)
    (hG3 : G3) (hY0 : Y0) (hB1 : B1) (hT1 : T1) (hX2 : X2) (hU0 : U0) (hW1 : W1) (hN1 : N1)
    (hN2 : N2) (hL0 : L0) (hL1 : L1) (hL2 : L2) (hTC : TraceAlongCurveMapStatement) (hAP : SumsOfMapsOnDiscsStatement) (hCH : ChartEnlargementStatement) (hP4 : P4) :
    GoodChartStatement :=
  px_of_tracesToReadingsSummed hSR h0 h1 h2 h3 h5 h6 h7 h8 hU3 hD1 hC1 hG0 hG1 hG3 hY0 hB1 hT1 hX2 hU0 hW1 hN1 hL0 hL2
    hTC hAP
    (tracesToReadingsSummed_of_comparisonLevelExists hCH hG3 hY0 hU0 h2 hL1 hG0 hL0 hL2 hG1 hN2
      (comparisonLevelExists_of_almostAllPlaces hD1 hC1 hG3 hP4 h2 h3 h6 (badAndPoleValuesFinite_holds h2 h3) (matchingPlaceForAlmostAll_holds h2 h3 h7)
        (pullbackImagesOverFinitePlaces_holds h0 h2 h3 h7) (pullbacksEqualDegree_holds h0 h1 h2 h3 h7 hCn)))

end PadicSections.G.LocalCurveModels
