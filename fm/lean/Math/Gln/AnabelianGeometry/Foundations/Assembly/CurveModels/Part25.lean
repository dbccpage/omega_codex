import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChangeOfModel.Main
namespace PadicSections.G.LocalCurveModels
theorem changeOfModel_of_hypotheses
    (hN2 : PadicSections.G.LocalCurveModels.N2)
    (hN4 : PadicSections.G.LocalCurveModels.N4)
    (hG1 : PadicSections.G.LocalCurveModels.G1)
    (hE1 : PadicSections.G.LocalCurveModels.E1)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hL1 : PadicSections.G.LocalCurveModels.L1) :
    PadicSections.G.LocalCurveModels.ChartEnlargementStatement := by
  exact PadicSections.G.LocalCurveModels.changeOfModel_of_parts hN2 hN4 hG1 hE1 hM1 hM3 hL1
end PadicSections.G.LocalCurveModels
