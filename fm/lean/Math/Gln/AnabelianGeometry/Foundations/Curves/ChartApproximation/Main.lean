import Gln.AnabelianGeometry.Foundations.Curves.ChartApproximation.Conditional
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.TransferMain

namespace PadicSections.G.LocalCurveModels

theorem chartApproximation_of_noDefect (h0 : M0) (hND : NoDefect₂) (h1 : M1) (h2 : M2) : M3x :=
  chartApproximation_of_chart_independence hND h1 h2 (chartChangeTransfer_holds h0)

end PadicSections.G.LocalCurveModels
