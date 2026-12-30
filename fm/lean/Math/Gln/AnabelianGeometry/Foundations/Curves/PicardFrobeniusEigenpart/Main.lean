import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.Vanishing
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem IL_of_hypotheses (hU5 : U5) (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (hD2 : D2) (hK1 : K1) (hU4 : U4)
    (hN1 : N1) (hU2 : U2) (hX2 : X2) (hT0 : T0) (hT1 : T1) (hIz : H.PointMapFibreStatement) (hG4 : G4) (hRD : ReductionOfClasses) (hD3 : D3) (hB1 : B1)
    (hB3 : B3) (hFB : ArtinSchreierPicard.FrobeniusLiftExists₂) : CoverLatticeStatement :=
  IL_of_Kc_RD_PY_FB (picardFrobeniusEigenpartVanishing_of hU5 hG3 hY0 hU0 hE2 hD2 hK1 hU4 hN1 hU2 hX2 hT0 hT1 hIz hG4) hRD
    (py_of_d3_of_b1_of_b3_of_rd_of_fb hD3 hB1 hB3 hRD hFB) hFB
end PadicSections.G.LocalCurveModels
