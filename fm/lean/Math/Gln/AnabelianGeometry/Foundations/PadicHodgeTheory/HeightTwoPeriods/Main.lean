import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HeightTwoPeriods.PeriodEigenvalue
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HeightTwoPeriods.PeriodInjective
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HeightTwoPeriods.Reduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem C3_holds (hN1 : N1) (hN3 : N3) (hL2 : L2) (hL3 : L3) (hW2 : W2) : C3 :=
  C3_of hN1 hW2 (periodFrobeniusEigenvalue_holds hN1 hN3 hL2 hL3 hW2) (originPeriodInjective_holds hN1 hN3 hL2 hL3 hW2)

end PadicSections.G.LocalCurveModels
