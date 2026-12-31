import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_L_of
    (hSd_Ax : PadicSections.G.SectionDatumSenTheory.AxLemma₄)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM2 : PadicSections.G.LocalCurveModels.M2)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hN1 : PadicSections.G.LocalCurveModels.N1)
    (hN2 : PadicSections.G.LocalCurveModels.N2)
    (hN4 : PadicSections.G.LocalCurveModels.N4)
    (hW1 : PadicSections.G.LocalCurveModels.W1)
    (hW2 : PadicSections.G.LocalCurveModels.W2)
    (hG0 : PadicSections.G.LocalCurveModels.G0)
    (hG1 : PadicSections.G.LocalCurveModels.G1)
    (hL0 : PadicSections.G.LocalCurveModels.L0)
    (hL2 : PadicSections.G.LocalCurveModels.L2)
    (hL3 : PadicSections.G.LocalCurveModels.L3)
    (hE1 : PadicSections.G.LocalCurveModels.E1)
    (hE3 : PadicSections.G.LocalCurveModels.E3)
    (hX1 : PadicSections.G.LocalCurveModels.X1) :
    PadicSections.G.LocalCurveModels.U2 ∧
    PadicSections.G.LocalCurveModels.Y1 := by
  have hU2 : PadicSections.G.LocalCurveModels.U2 := PadicSections.G.LocalCurveModels.legendreLift_pullback_of_hypotheses hM2 hSd_Ax hN1 hN2 hN4 hW1 hG0 hG1 hL0 hL2 hE1 hE3 hX1
  have hY1 : PadicSections.G.LocalCurveModels.Y1 := PadicSections.G.LocalCurveModels.LtL_Y1_Top_holds hX1 hW1 hW2 hN1 hL3 hM1 hM2 hM3
  exact ⟨hU2, hY1⟩
end PadicSections.G.LocalCurveModels
