import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_G4_of
    (hM0 : PadicSections.G.LocalCurveModels.M0)
    (hN1 : PadicSections.G.LocalCurveModels.N1)
    (hN4 : PadicSections.G.LocalCurveModels.N4)
    (hW2 : PadicSections.G.LocalCurveModels.W2)
    (hT0 : PadicSections.G.LocalCurveModels.T0)
    (hG0 : PadicSections.G.LocalCurveModels.G0)
    (hL0 : PadicSections.G.LocalCurveModels.L0)
    (hL2 : PadicSections.G.LocalCurveModels.L2) :
    PadicSections.G.LocalCurveModels.G4 := by
  exact PadicSections.G.LocalCurveModels.quaternion_action_on_cover_holds hM0 hN1 hN4 hW2 hT0 hG0 hL0 hL2
end PadicSections.G.LocalCurveModels
