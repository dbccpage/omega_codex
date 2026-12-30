import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Main
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_C_of
    (hX0 : PadicSections.G.LocalCurveModels.X0)
    (hM0 : PadicSections.G.LocalCurveModels.M0)
    (hL0 : PadicSections.G.LocalCurveModels.L0)
    (hL2 : PadicSections.G.LocalCurveModels.L2)
    (hW1 : PadicSections.G.LocalCurveModels.W1)
    (hW2 : PadicSections.G.LocalCurveModels.W2)
    (hN1 : PadicSections.G.LocalCurveModels.N1)
    (hX1 : PadicSections.G.LocalCurveModels.X1)
    (hM2 : PadicSections.G.LocalCurveModels.M2)
    (hM7 : PadicSections.G.LocalCurveModels.M7)
    (hND : PadicSections.G.LocalCurveModels.NoDefect₂)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hG0 : PadicSections.G.LocalCurveModels.G0)
    (hG1 : PadicSections.G.LocalCurveModels.G1)
    (hM4 : PadicSections.G.LocalCurveModels.M4)
    (hM9 : PadicSections.G.LocalCurveModels.M9)
    (hCn : PadicSections.G.LocalCurveModels.ModelConstantsStatement)
    (hSd_Ax : PadicSections.G.SectionDatumSenTheory.AxLemma₄) :
    PadicSections.G.LocalCurveModels.Y0 ∧
    PadicSections.G.LocalCurveModels.TCr ∧
    PadicSections.G.LocalCurveModels.TraceAlongCurveMapStatement ∧
    PadicSections.G.LocalCurveModels.SumsOfMapsOnDiscsStatement ∧
    PadicSections.G.LocalCurveModels.D1 := by
  have hY0 : PadicSections.G.LocalCurveModels.Y0 := PadicSections.G.LocalCurveModels.LtL_Y0_Top_holds hX0 hM0 hL0 hL2 hW1 hW2 hN1 hX1 hM2
  have hTCr : PadicSections.G.LocalCurveModels.TCr := PadicSections.G.LocalCurveModels.tcr_of_m0_of_m7 hM0 hM7
  have hTC : PadicSections.G.LocalCurveModels.TraceAlongCurveMapStatement := PadicSections.G.LocalCurveModels.trace_along_cover_of_split hND hM7 hTCr hM0 hM1 hM2 hM3 hG0 hL0 hL2 hG1
  have hAP : PadicSections.G.LocalCurveModels.SumsOfMapsOnDiscsStatement := PadicSections.G.LocalCurveModels.approximate_addition_of_model_facts hND hM1 hM2 hM3
  have hD1 : PadicSections.G.LocalCurveModels.D1 := PadicSections.G.LocalCurveModels.D1_holds hM0 hM1 hM2 hM3 hM4 hM9 hCn hL0 hN1 hW1 hND hSd_Ax
  exact ⟨hY0, hTCr, hTC, hAP, hD1⟩
end PadicSections.G.LocalCurveModels
