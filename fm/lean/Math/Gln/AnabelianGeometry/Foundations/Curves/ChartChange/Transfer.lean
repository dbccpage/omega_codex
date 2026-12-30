import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.CoordinateRegularity
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.Main
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.LocalRing
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem regularFunctionIsChartQuotient_holds (hM1 : M1) : RegularFunctionIsChartQuotient := by
  intro l _ Ω κ F _ _ _ _ b M w x
  exact exists_chart_fraction_of_regular hM1 M w x

theorem chartChangeTransfer_of_noDefect (hM1 : M1) (hM3 : M3) (hCn : ModelConstantsStatement) (hND : NoDefect₂) : ChartChangeTransfer :=
  chartChangeTransfer_of_regularity_of_localization hM1 (specialFibre_of_integralModelBasis hM1) (ReductionValueUniqueness.rp (specialFibre_of_integralModelBasis hM1) hM3 hCn hND) (regularFunctionIsChartQuotient_holds hM1)

end PadicSections.G.LocalCurveModels
