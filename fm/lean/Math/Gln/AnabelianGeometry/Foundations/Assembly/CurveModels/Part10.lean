import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFields.FiniteExtensionForm
namespace PadicSections.G.LocalCurveModels
theorem LtJ_I_of
    (fb_holds₂ : PadicSections.G.ArtinSchreierPicard.FrobeniusLiftExists₂)
    (hND : PadicSections.G.LocalCurveModels.NoDefect₂)
    (hM2 : PadicSections.G.LocalCurveModels.M2)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hM4 : PadicSections.G.LocalCurveModels.M4)
    (hM6 : PadicSections.G.LocalCurveModels.M6)
    (hCn : PadicSections.G.LocalCurveModels.ModelConstantsStatement)
    (hD1 : PadicSections.G.LocalCurveModels.D1)
    (hL0 : PadicSections.G.LocalCurveModels.L0)
    (hL2 : PadicSections.G.LocalCurveModels.L2)
    (hN1 : PadicSections.G.LocalCurveModels.N1)
    (hW1 : PadicSections.G.LocalCurveModels.W1)
    (hU5 : PadicSections.G.LocalCurveModels.U5)
    (hG3 : PadicSections.G.LocalCurveModels.G3)
    (hY0 : PadicSections.G.LocalCurveModels.Y0)
    (hU0 : PadicSections.G.LocalCurveModels.U0)
    (hE2 : PadicSections.G.LocalCurveModels.E2)
    (hD2 : PadicSections.G.LocalCurveModels.D2)
    (hK1 : PadicSections.G.LocalCurveModels.K1)
    (hU4 : PadicSections.G.LocalCurveModels.U4)
    (hU2 : PadicSections.G.LocalCurveModels.U2)
    (hX2 : PadicSections.G.LocalCurveModels.X2)
    (hT0 : PadicSections.G.LocalCurveModels.T0)
    (hT1 : PadicSections.G.LocalCurveModels.T1)
    (auxiliaryLemma_Iz : PadicSections.G.LocalCurveModels.H.PointMapFibreStatement)
    (hG4 : PadicSections.G.LocalCurveModels.G4)
    (hB1 : PadicSections.G.LocalCurveModels.B1)
    (hB3 : PadicSections.G.LocalCurveModels.B3) :
    PadicSections.G.LocalCurveModels.A0 ∧
    PadicSections.G.LocalCurveModels.ReductionOfClasses ∧
    PadicSections.G.LocalCurveModels.D3 ∧
    PadicSections.G.LocalCurveModels.CoverLatticeStatement := by
  have hA0 : PadicSections.G.LocalCurveModels.A0 := PadicSections.G.LocalCurveModels.finite_extension_form_holds
  have hRD : PadicSections.G.LocalCurveModels.ReductionOfClasses := PadicSections.G.LocalCurveModels.reductionOfClasses_of_noDefect hND hM2 hM3 hM4 hM6 hCn
  have hD3 : PadicSections.G.LocalCurveModels.D3 := PadicSections.G.LocalCurveModels.coprimeDivisible_of_weilBound hA0 hM3 hM6 hD1 hL0 hL2 hN1 hW1
  have hIL : PadicSections.G.LocalCurveModels.CoverLatticeStatement := PadicSections.G.LocalCurveModels.IL_of_hypotheses hU5 hG3 hY0 hU0 hE2 hD2 hK1 hU4 hN1 hU2 hX2 hT0 hT1 auxiliaryLemma_Iz hG4 hRD hD3 hB1 hB3 fb_holds₂
  exact ⟨hA0, hRD, hD3, hIL⟩
end PadicSections.G.LocalCurveModels
