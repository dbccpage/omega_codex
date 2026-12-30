import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunction.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HeightTwoPeriods.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.WeightBound.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.FiniteExtensions.Compositum
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_D_of
    (hSR : PadicSections.G.LocalCurveModels.SR)
    (hM0 : PadicSections.G.LocalCurveModels.M0)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM2 : PadicSections.G.LocalCurveModels.M2)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hM5 : PadicSections.G.LocalCurveModels.M5)
    (hM6 : PadicSections.G.LocalCurveModels.M6)
    (hM7 : PadicSections.G.LocalCurveModels.M7)
    (hM8 : PadicSections.G.LocalCurveModels.M8)
    (hCn : PadicSections.G.LocalCurveModels.ModelConstantsStatement)
    (hU3 : PadicSections.G.LocalCurveModels.U3)
    (hD1 : PadicSections.G.LocalCurveModels.D1)
    (hC1 : PadicSections.G.LocalCurveModels.C1)
    (hG0 : PadicSections.G.LocalCurveModels.G0)
    (hG1 : PadicSections.G.LocalCurveModels.G1)
    (hG3 : PadicSections.G.LocalCurveModels.G3)
    (hY0 : PadicSections.G.LocalCurveModels.Y0)
    (hB1 : PadicSections.G.LocalCurveModels.B1)
    (hT1 : PadicSections.G.LocalCurveModels.T1)
    (hX2 : PadicSections.G.LocalCurveModels.X2)
    (hU0 : PadicSections.G.LocalCurveModels.U0)
    (hW1 : PadicSections.G.LocalCurveModels.W1)
    (hN1 : PadicSections.G.LocalCurveModels.N1)
    (hN2 : PadicSections.G.LocalCurveModels.N2)
    (hL0 : PadicSections.G.LocalCurveModels.L0)
    (hL1 : PadicSections.G.LocalCurveModels.L1)
    (hL2 : PadicSections.G.LocalCurveModels.L2)
    (hTC : PadicSections.G.LocalCurveModels.TraceAlongCurveMapStatement)
    (hAP : PadicSections.G.LocalCurveModels.SumsOfMapsOnDiscsStatement)
    (hCH : PadicSections.G.LocalCurveModels.ChartEnlargementStatement)
    (hP4 : PadicSections.G.LocalCurveModels.P4)
    (hN3 : PadicSections.G.LocalCurveModels.N3)
    (hL3 : PadicSections.G.LocalCurveModels.L3)
    (hW2 : PadicSections.G.LocalCurveModels.W2)
    (hSd_Ax : PadicSections.G.SectionDatumSenTheory.AxLemma₄)
    (hSd_AxV : PadicSections.G.SectionDatumSenTheory.AxV)
    (hM9 : PadicSections.G.LocalCurveModels.M9)
    (hSd_Tate : PadicSections.G.SectionDatumSenTheory.Tate) :
    PadicSections.G.LocalCurveModels.GoodChartStatement ∧
    PadicSections.G.LocalCurveModels.U8 ∧
    PadicSections.G.LocalCurveModels.D2 ∧
    PadicSections.G.LocalCurveModels.C2 ∧
    PadicSections.G.LocalCurveModels.K1 ∧
    PadicSections.G.LocalCurveModels.C3 ∧
    PadicSections.G.LocalCurveModels.Bd ∧
    PadicSections.G.LocalCurveModels.PeriodRangeStatement ∧
    PadicSections.G.LocalCurveModels.H1 ∧
    PadicSections.G.LocalCurveModels.ModelPatchingStatement := by
  have hPX : PadicSections.G.LocalCurveModels.GoodChartStatement := PadicSections.G.LocalCurveModels.goodChart_of_statements hSR hM0 hM1 hM2 hM3 hM5 hM6 hM7 hM8 hCn hU3 hD1 hC1 hG0 hG1 hG3 hY0 hB1 hT1 hX2 hU0 hW1 hN1 hN2 hL0 hL1 hL2 hTC hAP hCH hP4
  have hU8 : PadicSections.G.LocalCurveModels.U8 := PadicSections.G.LocalCurveModels.U8_of hG1 hL1 hN1
  have hD2 : PadicSections.G.LocalCurveModels.D2 := PadicSections.G.LocalCurveModels.torsionClasses_of_weilBound hN1 hW1 hM1 hM2 hCn
  have hC2 : PadicSections.G.LocalCurveModels.C2 := PadicSections.G.LocalCurveModels.C2_of hN1 hN2 hN3 hL2 hL3 hW2 hSd_Ax hSd_AxV
  have hK1 : PadicSections.G.LocalCurveModels.K1 := PadicSections.G.LocalCurveModels.picardGaloisEquivariance_of_weilBoundSetting hC2 hN1 hN2 hM9 hW1
  have hC3 : PadicSections.G.LocalCurveModels.C3 := PadicSections.G.LocalCurveModels.C3_holds hN1 hN3 hL2 hL3 hW2
  have hBd : PadicSections.G.LocalCurveModels.Bd := PadicSections.G.LocalCurveModels.Bd_holds hSd_Ax hSd_Tate
  have hKz : PadicSections.G.LocalCurveModels.PeriodRangeStatement := PadicSections.G.LocalCurveModels.Kz_of_Ax_Tate hSd_Ax hSd_Tate
  have hH1 : PadicSections.G.LocalCurveModels.H1 := PadicSections.G.LocalCurveModels.period_coordinates_holds hBd hKz hN1 hN2 hN3 hL3 hM9 hW1 hSd_Ax
  have hPA : PadicSections.G.LocalCurveModels.ModelPatchingStatement := PadicSections.G.LocalCurveModels.affinoid_algebra_properties hM1 hM2 hL1
  exact ⟨hPX, hU8, hD2, hC2, hK1, hC3, hBd, hKz, hH1, hPA⟩
end PadicSections.G.LocalCurveModels
