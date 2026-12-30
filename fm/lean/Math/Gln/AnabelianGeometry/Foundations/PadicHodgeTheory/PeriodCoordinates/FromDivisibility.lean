import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.FromVanishing
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.Vanishing
import Gln.AnabelianGeometry.Foundations.LocalFields.InertiaFixedNorms.Main
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem period_coordinates_of_picDivisible (hBd : Bd) (hKz : PeriodRangeStatement) (hN1 : N1) (hN2 : N2) (hN3 : N3) (hL3 : L3) (hM9 : M9) (hW1 : W1)
    (hDiv : PadicSections.V.Pic0DivisibleCharZeroOrAlgOverFinite) (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) : H1 :=
  period_coordinates_of_periodRelationTransfer hBd (periodRelationTransfer_of_inertia hKz hN1 hN2 hN3 hL3 hM9 hW1 hDiv (existsInertiaMovingSecondOrder_holds (inertiaFixedNormMemBase_of hAx)))
end PadicSections.G.LocalCurveModels
