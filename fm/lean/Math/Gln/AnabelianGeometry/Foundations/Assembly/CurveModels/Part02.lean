import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ExistenceMain
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PropertiesMain
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.Independence.RowIndependence
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.FibreOfPlace.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Specialization
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Negation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ParallelogramLaw.PolarForm
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.Main02
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ParallelogramLaw.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.EndomorphismBaseChange.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.DualBases
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.FiniteFieldReduction
import Gln.AnabelianGeometry.Foundations.EllipticCurves.QuaternionEndomorphisms.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.PrimaryTorsion
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualSystems.DualBasis
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.Part01
import Gln.AnabelianGeometry.Foundations.Curves.IntegralFunctions.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_B_of
    (cyclotomicCharacter_first_auxiliary : PadicSections.G.ZarhinThetaJacobians.ZarhinJacobianStatement)
    (tb_holds₂ : PadicSections.G.ArtinSchreierPicard.PicardTorsionBasisExists)
    (principalDivisorDegreeZero_holds₂ : PadicSections.V.PrincipalDivisorDegreeZero₄.{0})
    (picTorsionCardCharZeroOrFinite_holds : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite)
    (curveLemma_CI1_Base : PadicSections.V.CurveBasicProperties.{0})
    (hM0 : PadicSections.G.LocalCurveModels.M0)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hM3x : PadicSections.G.LocalCurveModels.M3x)
    (hG0 : PadicSections.G.LocalCurveModels.G0)
    (hL0 : PadicSections.G.LocalCurveModels.L0)
    (hL2 : PadicSections.G.LocalCurveModels.L2)
    (hW2 : PadicSections.G.LocalCurveModels.W2)
    (hN1 : PadicSections.G.LocalCurveModels.N1)
    (hN4 : PadicSections.G.LocalCurveModels.N4) :
    PadicSections.G.LocalCurveModels.G1 ∧
    PadicSections.G.LocalCurveModels.G2 ∧
    PadicSections.G.LocalCurveModels.C1 ∧
    PadicSections.G.LocalCurveModels.X0 ∧
    PadicSections.G.LocalCurveModels.X1 ∧
    PadicSections.G.LocalCurveModels.IrreducibleMatrixSetStatement ∧
    PadicSections.G.LocalCurveModels.DimensionCount₃ ∧
    PadicSections.G.LocalCurveModels.E1 ∧
    PadicSections.G.LocalCurveModels.H.FibreEqSumConjugates ∧
    PadicSections.G.LocalCurveModels.H.PointMapFibreStatement ∧
    PadicSections.G.LocalCurveModels.H.CollinearPoints ∧
    PadicSections.G.LocalCurveModels.H.GenericPointStatement₄ ∧
    PadicSections.G.LocalCurveModels.H.QuadraticDegreeAlgebra ∧
    PadicSections.G.LocalCurveModels.E2 ∧
    PadicSections.G.LocalCurveModels.E3 ∧
    PadicSections.G.LocalCurveModels.H.SupersingularPointTraceStatement ∧
    PadicSections.G.LocalCurveModels.H.DegreeParallelogramLaw ∧
    PadicSections.G.LocalCurveModels.T0 ∧
    PadicSections.G.LocalCurveModels.T1 ∧
    PadicSections.G.LocalCurveModels.X2 ∧
    PadicSections.G.LocalCurveModels.H.FrobeniusPointsStatement ∧
    PadicSections.G.LocalCurveModels.T2 ∧
    PadicSections.G.JacobianPrimaryTorsionStatement.PrimaryTorsionContainsPrufer ∧
    PadicSections.G.LocalCurveModels.B1 ∧
    PadicSections.G.LocalCurveModels.U3 ∧
    PadicSections.G.LocalCurveModels.U6 ∧
    PadicSections.G.LocalCurveModels.G3 := by
  have hG1 : PadicSections.G.LocalCurveModels.G1 := PadicSections.G.LocalCurveModels.pointsNearOrigin_holds
  have hG2 : PadicSections.G.LocalCurveModels.G2 := PadicSections.G.LocalCurveModels.G2_holds
  have hC1 : PadicSections.G.LocalCurveModels.C1 := PadicSections.G.LocalCurveModels.C1_holds
  have hX0 : PadicSections.G.LocalCurveModels.X0 := PadicSections.G.LocalCurveModels.X0_holds
  have hX1 : PadicSections.G.LocalCurveModels.X1 := PadicSections.G.LocalCurveModels.X1_holds
  have hAI : PadicSections.G.LocalCurveModels.IrreducibleMatrixSetStatement := PadicSections.G.LocalCurveModels.rowIndependence_holds
  have hCT : PadicSections.G.LocalCurveModels.DimensionCount₃ := PadicSections.G.LocalCurveModels.dimensionCount_holds
  have hE1 : PadicSections.G.LocalCurveModels.E1 := PadicSections.G.LocalCurveModels.E1_holds
  have auxiliaryLemma_Fi : PadicSections.G.LocalCurveModels.H.FibreEqSumConjugates := PadicSections.G.LocalCurveModels.fibreOfPlace_holds
  have auxiliaryLemma_Iz : PadicSections.G.LocalCurveModels.H.PointMapFibreStatement := PadicSections.G.LocalCurveModels.H.pointMapFibreStatement_holds
  have auxiliaryLemma_sameCuspClass : PadicSections.G.LocalCurveModels.H.CollinearPoints := PadicSections.G.LocalCurveModels.H.Cl_holds
  have auxiliaryLemma_KE : PadicSections.G.LocalCurveModels.H.GenericPointStatement₄ := PadicSections.G.LocalCurveModels.H.genericPointStatement₄_holds
  have auxiliaryLemma_QA : PadicSections.G.LocalCurveModels.H.QuadraticDegreeAlgebra := PadicSections.G.LocalCurveModels.qa_holds
  have hE2 : PadicSections.G.LocalCurveModels.E2 := PadicSections.G.LocalCurveModels.E2_of hE1 auxiliaryLemma_Fi auxiliaryLemma_Iz
  have hE3 : PadicSections.G.LocalCurveModels.E3 := PadicSections.G.LocalCurveModels.divisorPullback_holds auxiliaryLemma_sameCuspClass hE1 hE2
  have auxiliaryLemma_TR : PadicSections.G.LocalCurveModels.H.SupersingularPointTraceStatement := PadicSections.G.LocalCurveModels.TR_of auxiliaryLemma_Fi auxiliaryLemma_Iz hE2
  have auxiliaryLemma_PG : PadicSections.G.LocalCurveModels.H.DegreeParallelogramLaw := PadicSections.G.LocalCurveModels.degree_parallelogram_law_of auxiliaryLemma_sameCuspClass hE1
  have hT0 : PadicSections.G.LocalCurveModels.T0 := PadicSections.G.LocalCurveModels.T0_of auxiliaryLemma_KE auxiliaryLemma_Iz hE2 hE3
  have hT1 : PadicSections.G.LocalCurveModels.T1 := PadicSections.G.LocalCurveModels.T1_of auxiliaryLemma_TR auxiliaryLemma_KE auxiliaryLemma_Iz hX1 hT0 hE2 hE3
  have hX2 : PadicSections.G.LocalCurveModels.X2 := PadicSections.G.LocalCurveModels.X2_of hT0 hT1 hX1 hE2 hE3
  have auxiliaryLemma_puncturedLineExample : PadicSections.G.LocalCurveModels.H.FrobeniusPointsStatement := PadicSections.G.LocalCurveModels.ze_of_zk_ke_tr_e2_e3_iz cyclotomicCharacter_first_auxiliary auxiliaryLemma_KE auxiliaryLemma_TR hE2 hE3 auxiliaryLemma_Iz
  have hT2 : PadicSections.G.LocalCurveModels.T2 := PadicSections.G.LocalCurveModels.T2_of auxiliaryLemma_QA auxiliaryLemma_PG hT0 hT1 auxiliaryLemma_KE auxiliaryLemma_Iz hE1 hE2 hE3 hX0 hX1 auxiliaryLemma_puncturedLineExample tb_holds₂ principalDivisorDegreeZero_holds₂
  have cyclotomicCharacter_second_auxiliary : PadicSections.G.JacobianPrimaryTorsionStatement.PrimaryTorsionContainsPrufer := PadicSections.G.LocalCurveModels.EQ_of auxiliaryLemma_KE hE2 hE3 tb_holds₂ picTorsionCardCharZeroOrFinite_holds curveLemma_CI1_Base principalDivisorDegreeZero_holds₂
  have hB1 : PadicSections.G.LocalCurveModels.B1 := PadicSections.G.LocalCurveModels.B1_of hT0 hT1 hE2 hE3 tb_holds₂ hX2 cyclotomicCharacter_second_auxiliary
  have hU3 : PadicSections.G.LocalCurveModels.U3 := PadicSections.G.LocalCurveModels.U3_of hM0 hM3 hB1 hE2 hM3x
  have hU6 : PadicSections.G.LocalCurveModels.U6 := PadicSections.G.LocalCurveModels.U6_of hM0 hM3 hE2 hM3x
  have hG3 : PadicSections.G.LocalCurveModels.G3 := PadicSections.G.LocalCurveModels.cover_over_tilt_holds hG0 hG1 hC1 hM0 hL0 hL2 hW2 hN1 hN4 hG2 hT2
  exact ⟨hG1, hG2, hC1, hX0, hX1, hAI, hCT, hE1, auxiliaryLemma_Fi, auxiliaryLemma_Iz, auxiliaryLemma_sameCuspClass, auxiliaryLemma_KE, auxiliaryLemma_QA, hE2, hE3, auxiliaryLemma_TR, auxiliaryLemma_PG, hT0, hT1, hX2, auxiliaryLemma_puncturedLineExample, hT2, cyclotomicCharacter_second_auxiliary, hB1, hU3, hU6, hG3⟩
end PadicSections.G.LocalCurveModels
