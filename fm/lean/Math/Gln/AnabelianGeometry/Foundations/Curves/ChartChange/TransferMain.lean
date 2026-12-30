import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.Transfer
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.Main
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.Main
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Main
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.Main
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.IntegralityCriterion
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.PoleBound
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem chartChangeTransfer_holds (h0 : M0) : ChartChangeTransfer := by
  have hND : NoDefect₂ := noDefect_of_boundedness_of_dimensionBound h0 (supNormIntegralityCriterion_holds h0) (monomialSpan_dimensionBound_holds h0)
  have hM1 : M1 := integralModelBasis_of_noDefect h0 hND
  have hM3 : M3 := specialFibreConductor_of_noDefect hND hM1
  exact chartChangeTransfer_of_noDefect hM1 hM3 (residueDiscCount_of_parts h0 hM1 (specialFibre_of_integralModelBasis hM1) hM3 hND) hND

end PadicSections.G.LocalCurveModels
