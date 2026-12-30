import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LimitDifferential.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ResidueFormula.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.Main
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodVanishing.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_E_of
    (hN1 : PadicSections.G.LocalCurveModels.N1)
    (hN3 : PadicSections.G.LocalCurveModels.N3)
    (hL1 : PadicSections.G.LocalCurveModels.L1)
    (hL3 : PadicSections.G.LocalCurveModels.L3)
    (hPA : PadicSections.G.LocalCurveModels.ModelPatchingStatement)
    (hW1 : PadicSections.G.LocalCurveModels.W1)
    (hL0 : PadicSections.G.LocalCurveModels.L0)
    (hL2 : PadicSections.G.LocalCurveModels.L2)
    (hR1 : PadicSections.G.LocalCurveModels.R1)
    (hBS : PadicSections.G.LocalCurveModels.CorrespondenceStatementB)
    (hD2 : PadicSections.G.LocalCurveModels.D2)
    (hN2 : PadicSections.G.LocalCurveModels.N2)
    (hC3 : PadicSections.G.LocalCurveModels.C3)
    (hG3 : PadicSections.G.LocalCurveModels.G3)
    (hG4 : PadicSections.G.LocalCurveModels.G4)
    (hBd : PadicSections.G.LocalCurveModels.Bd)
    (hO6 : PadicSections.G.LocalCurveModels.O6)
    (hH1 : PadicSections.G.LocalCurveModels.H1)
    (hSd_G0 : PadicSections.G.SectionDatumSenTheory.G0)
    (hW2 : PadicSections.G.LocalCurveModels.W2)
    (hU4 : PadicSections.G.LocalCurveModels.U4)
    (hU5 : PadicSections.G.LocalCurveModels.U5)
    (hK1 : PadicSections.G.LocalCurveModels.K1)
    (hIL : PadicSections.G.LocalCurveModels.CoverLatticeStatement)
    (hY0 : PadicSections.G.LocalCurveModels.Y0)
    (hU0 : PadicSections.G.LocalCurveModels.U0)
    (hCT : PadicSections.G.LocalCurveModels.DimensionCount₃)
    (hAI : PadicSections.G.LocalCurveModels.IrreducibleMatrixSetStatement)
    (hC2 : PadicSections.G.LocalCurveModels.C2)
    (hM9 : PadicSections.G.LocalCurveModels.M9)
    (tm_holds₂ : PadicSections.G.ArtinSchreierPicard.TM)
    (hCJ : PadicSections.G.LocalCurveModels.CorrespondenceStatementC)
    (hLA : PadicSections.G.LocalCurveModels.LA)
    (hM0 : PadicSections.G.LocalCurveModels.M0)
    (hMC : PadicSections.G.LocalCurveModels.SourceDataMember)
    (hE4 : PadicSections.G.LocalCurveModels.E4)
    (hPX : PadicSections.G.LocalCurveModels.GoodChartStatement)
    (hP4 : PadicSections.G.LocalCurveModels.P4)
    (hE2 : PadicSections.G.LocalCurveModels.E2)
    (hU6 : PadicSections.G.LocalCurveModels.U6)
    (hM6 : PadicSections.G.LocalCurveModels.M6)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hG1 : PadicSections.G.LocalCurveModels.G1)
    (hCH : PadicSections.G.LocalCurveModels.ChartEnlargementStatement)
    (hU7 : PadicSections.G.LocalCurveModels.U7)
    (hU8 : PadicSections.G.LocalCurveModels.U8)
    (hD1 : PadicSections.G.LocalCurveModels.D1)
    (hC1 : PadicSections.G.LocalCurveModels.C1) :
    PadicSections.G.LocalCurveModels.Patching₃ ∧
    PadicSections.G.LocalCurveModels.O1 ∧
    PadicSections.G.LocalCurveModels.FormalLogarithmConverges ∧
    PadicSections.G.LocalCurveModels.O2 ∧
    PadicSections.G.LocalCurveModels.O3 ∧
    PadicSections.G.LocalCurveModels.O4 ∧
    PadicSections.G.LocalCurveModels.O5 ∧
    PadicSections.G.LocalCurveModels.TorsionMapIsCorrespondence ∧
    PadicSections.G.LocalCurveModels.EquivariantMapCountStatement₂ ∧
    PadicSections.G.LocalCurveModels.CoverMainStatement := by
  have hPT : PadicSections.G.LocalCurveModels.Patching₃ := PadicSections.G.LocalCurveModels.Q.patching_of_localCurveModel_hypotheses hN1 hN3 hL1 hL3 hPA hW1
  have hO1 : PadicSections.G.LocalCurveModels.O1 := PadicSections.G.LocalCurveModels.O1_of hL0 hL1 hL2 hL3
  have hO2_PdL : PadicSections.G.LocalCurveModels.FormalLogarithmConverges := PadicSections.G.LocalCurveModels.formalLogarithmConverges_holds
  have hO2 : PadicSections.G.LocalCurveModels.O2 := PadicSections.G.LocalCurveModels.logDerivative_of_formalLogarithmConverges hO2_PdL hL1 hL3 hN3 hR1
  have hO3 : PadicSections.G.LocalCurveModels.O3 := PadicSections.G.LocalCurveModels.limit_differential_theorem hN1 hL1 hL3
  have hO4 : PadicSections.G.LocalCurveModels.O4 := PadicSections.G.LocalCurveModels.residue_formula hN1 hN3 hW1 hL1 hL3 hR1 hO2
  have hO5 : PadicSections.G.LocalCurveModels.O5 := PadicSections.G.LocalCurveModels.logarithm_cancellation hN3 hL0 hL1 hL2 hL3
  have hOP : PadicSections.G.LocalCurveModels.TorsionMapIsCorrespondence := PadicSections.G.LocalCurveModels.torsionMapIsCorrespondence_of hPT hBS hD2 hN1 hN2 hN3 hL3 hC3 hG3 hG4 hBd hO1 hO3 hO4 hO5 hO6 hH1
  have hCN : PadicSections.G.LocalCurveModels.EquivariantMapCountStatement₂ := PadicSections.G.LocalCurveModels.equivariantMapCount_of_statements hSd_G0 hG4 hN1 hW2 hU4 hU5 hK1 hIL hC3 hBd hD2 hY0 hU0 hCT hAI hC2 hM9 tm_holds₂
  have hHL : PadicSections.G.LocalCurveModels.CoverMainStatement := PadicSections.G.LocalCurveModels.HL_of_hypotheses tm_holds₂ hCJ hLA hM0 hMC hE4 hPX hG3 hP4 hY0 hU0 hE2 hU6 hM6 hM1 hM3 hN1 hG1 hCH hU4 hU7 hU8 hO6 hOP hD2 hK1 hN3 hL3 hD1 hC1 hCN
  exact ⟨hPT, hO1, hO2_PdL, hO2, hO3, hO4, hO5, hOP, hCN, hHL⟩
end PadicSections.G.LocalCurveModels
