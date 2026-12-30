import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_V_of
    (hE1 : PadicSections.G.LocalCurveModels.E1)
    (hE2 : PadicSections.G.LocalCurveModels.E2)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hL0 : PadicSections.G.LocalCurveModels.L0)
    (hL1 : PadicSections.G.LocalCurveModels.L1)
    (hL2 : PadicSections.G.LocalCurveModels.L2)
    (hN1 : PadicSections.G.LocalCurveModels.N1)
    (hN2 : PadicSections.G.LocalCurveModels.N2)
    (hN4 : PadicSections.G.LocalCurveModels.N4)
    (hW1 : PadicSections.G.LocalCurveModels.W1)
    (hG1 : PadicSections.G.LocalCurveModels.G1) :
    PadicSections.G.LocalCurveModels.U0 := by
  exact PadicSections.G.LocalCurveModels.U0_of hE1 hM1 hM3 hL1 hN1 hN2 hN4 hW1 hE2 hG1 hL0 hL2
end PadicSections.G.LocalCurveModels
