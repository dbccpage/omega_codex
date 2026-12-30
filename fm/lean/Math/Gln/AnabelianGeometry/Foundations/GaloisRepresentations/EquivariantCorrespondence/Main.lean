import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Conditional
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.Part02
namespace PadicSections.G.LocalCurveModels
theorem HL_of_hypotheses (hTM : ArtinSchreierPicard.TM) (hCJ : CorrespondenceStatementC) (hLA : LA) (hM0 : M0) (hMC : SourceDataMember) (hE4 : E4) (hPX : GoodChartStatement) (hG3 : G3)
    (hP4 : P4) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (hU6 : U6) (hM6 : M6) (hM1 : M1) (hM3 : M3) (hN1 : N1) (hG1 : G1)
    (hCH : ChartEnlargementStatement) (hU4 : U4) (hU7 : U7) (hU8 : U8) (hO6 : O6) (hOP : TorsionMapIsCorrespondence) (hD2 : D2) (hK1 : K1) (hN3 : N3) (hL3 : L3)
    (hD1 : D1) (hC1 : C1) (hCN : EquivariantMapCountStatement₂) : CoverMainStatement :=
  coverMainStatement_of_existsLevelAbove hTM hCJ hLA hM0 hMC hE4 hPX hG3 hP4 hY0 hU0 hE2 hU6 hM6 hM1 hM3 hN1 hG1 hCH hU4 hU7 hU8 hO6 hOP
    hD2 hK1 hN3 hL3 (existsLevelAbove_holds hD1 hP4 hG3 hC1 hCN hLA)
end PadicSections.G.LocalCurveModels
