import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.ComparisonLevel
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem tracesToReadingsSummed_of_comparisonLevelExists (hCH : ChartEnlargementStatement) (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hM2 : M2) (hL1 : L1) (hG0 : G0) (hL0 : L0) (hL2 : L2)
    (hG1 : G1) (hN2 : N2) (hW : ComparisonLevelExists) : TracesToReadingsSummed :=
  tracesToReadingsSummed_of_comparisonLevel hCH (traceReadingsEqualAtComparison_holds hM2 hL1 hG0 hL0 hL2 hG1 hN2) hW hG3 hY0 hU0
end PadicSections.G.LocalCurveModels
