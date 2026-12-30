import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.FromDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover

namespace PadicSections.G.LocalCurveModels

theorem period_coordinates_holds (hBd : Bd) (hKz : PeriodRangeStatement) (hN1 : N1) (hN2 : N2) (hN3 : N3) (hL3 : L3)
    (hM9 : M9) (hW1 : W1) (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) : H1 :=
  period_coordinates_of_picDivisible hBd hKz hN1 hN2 hN3 hL3 hM9 hW1 PadicSections.K.ClTorDivP_main hAx

end PadicSections.G.LocalCurveModels
