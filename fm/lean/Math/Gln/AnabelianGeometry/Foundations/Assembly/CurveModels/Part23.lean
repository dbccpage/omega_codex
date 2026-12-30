import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_U7_of
    (hSd_Ax : PadicSections.G.SectionDatumSenTheory.AxLemma₄)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM2 : PadicSections.G.LocalCurveModels.M2)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hN1 : PadicSections.G.LocalCurveModels.N1)
    (hL1 : PadicSections.G.LocalCurveModels.L1) :
    PadicSections.G.LocalCurveModels.U7 := by
  exact PadicSections.G.LocalCurveModels.U7_of hM1 hM2 hM3 hSd_Ax hN1 hL1
end PadicSections.G.LocalCurveModels
