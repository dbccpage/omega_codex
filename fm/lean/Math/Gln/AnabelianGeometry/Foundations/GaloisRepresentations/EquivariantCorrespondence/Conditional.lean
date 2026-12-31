import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.FromFactorization
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Gluing
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Independence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.SpanEquivariance
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.LogarithmTorsion
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.Part01
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.Part03
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.Part04
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.Main
namespace PadicSections.G.LocalCurveModels
theorem coverMainStatement_of_existsLevelAbove (hTM : ArtinSchreierPicard.TM) (hCJ : CorrespondenceStatementC) (hLA : LA) (hM0 : M0) (hMC : SourceDataMember) (hE4 : E4) (hPX : GoodChartStatement) (hG3 : G3)
    (hP4 : P4) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (hU6 : U6) (hM6 : M6) (hM1 : M1) (hM3 : M3) (hN1 : N1) (hG1 : G1)
    (hCH : ChartEnlargementStatement) (hU4 : U4) (hU7 : U7) (hU8 : U8) (hO6 : O6) (hOP : TorsionMapIsCorrespondence) (hD2 : D2) (hK1 : K1) (hN3 : N3) (hL3 : L3)
    (hH1 : ExistsLevelAbove) : CoverMainStatement :=
  HL_of_existsCorrespondenceForAutomorphism hTM hCJ hLA hM0 hMC
    (correspondenceFromLevelSteps_holds hM0 hE4 hPX (existsLevelField_holds hG3 hP4) hH1 (LtL_existsEquivariantCorrespondence_H2_holds hG3 hY0 hU0 hE2)
      (existsChartChange_holds hU6 hM6 hM1 hM3 hM0) (LtL_existsEquivariantCorrespondence_H4_holds hN1 hG1 hG3 hY0 hU0 hCH)
      (levelConclusion_of_span_of_logarithm hTM hG3 hY0 hU0 hE2 hU4 hU7 hU8 hO6 hOP (levelDifferenceSpanStatement_holds hTM hD2 hK1) (levelLogarithmVanishing_holds hN1 hN3 hL3)))
end PadicSections.G.LocalCurveModels
