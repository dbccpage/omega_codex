import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GaloisEquivariance.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_U_of
    (hSd_G0 : PadicSections.G.SectionDatumSenTheory.G0)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hX2 : PadicSections.G.LocalCurveModels.X2)
    (hU0 : PadicSections.G.LocalCurveModels.U0)
    (hU2 : PadicSections.G.LocalCurveModels.U2)
    (hY0 : PadicSections.G.LocalCurveModels.Y0)
    (hY1 : PadicSections.G.LocalCurveModels.Y1)
    (hB3 : PadicSections.G.LocalCurveModels.B3)
    (hC3 : PadicSections.G.LocalCurveModels.C3)
    (hG4 : PadicSections.G.LocalCurveModels.G4)
    (hT1 : PadicSections.G.LocalCurveModels.T1)
    (hW1 : PadicSections.G.LocalCurveModels.W1)
    (hN1 : PadicSections.G.LocalCurveModels.N1) :
    PadicSections.G.LocalCurveModels.RationalPointMapEquivariant ∧
    PadicSections.G.LocalCurveModels.U4 := by
  have hLtL_U4_EQs : PadicSections.G.LocalCurveModels.RationalPointMapEquivariant := PadicSections.G.LocalCurveModels.galois_equivariance_of hM1 hM3
  have hU4 : PadicSections.G.LocalCurveModels.U4 := PadicSections.G.LocalCurveModels.U4_of_eq hX2 hU0 hU2 hY0 hY1 hB3 hC3 hG4 hT1 hW1 hN1 hSd_G0 hLtL_U4_EQs
  exact ⟨hLtL_U4_EQs, hU4⟩
end PadicSections.G.LocalCurveModels
