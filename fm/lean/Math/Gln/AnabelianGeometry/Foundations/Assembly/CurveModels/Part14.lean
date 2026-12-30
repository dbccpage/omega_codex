import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsOnDiscs.Main
namespace PadicSections.G.LocalCurveModels
theorem curveModels_onA_of_statements
    (hND : PadicSections.G.LocalCurveModels.NoDefect₂)
    (hM2 : PadicSections.G.LocalCurveModels.M2)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hM4 : PadicSections.G.LocalCurveModels.M4)
    (hCn : PadicSections.G.LocalCurveModels.ModelConstantsStatement)
    (hFL : PadicSections.G.LocalCurveModels.GraphFlowStatement) :
    PadicSections.G.LocalCurveModels.X.OnA := by
  exact PadicSections.G.LocalCurveModels.X.OnA_of hND hM2 hM3 hM4 hCn hFL
end PadicSections.G.LocalCurveModels
