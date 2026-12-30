import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.MultiplicityDrop
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.NoPersistentClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.PlaneForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.BoundedBasis.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.InvariantFrame.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.FormalSolutions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Line.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.LagrangianKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane hiding ConstantClassDimensionBoundAtEveryPrime

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

theorem constantClassHypotheses_holds_atEveryPrime : constantClassHypothesesAtEveryPrime p :=
  ⟨W71.leafExists_holds₂ p, Up.up_Ex_atEveryPrime p, W71.gaussFieldIsometricEmbeddings_holds₂ p, W71.leafBaseOverGaussField_holds₂_atEveryPrime p, W71.etaEmbeddingNaturality_holds p, W71.discFunctionProperties_holds₃ p, W71.functionsDirectSumDecomposition_holds p,
    W71.thetaEigenvalueOnJets_holds_atEveryPrime p, W71.eigenbasisBaseChange_holds p, Up.markedGroups_classesOfPoint_atEveryPrime p, Up.dualityThetaCompatibility_holds_atEveryPrime p⟩

theorem kernelHalfDimension_holds_atEveryPrime : kernelHalfDimensionAtEveryPrime p :=
  m_eq_two_mul_finrank_KY_atEveryPrime (invariantFrame_of_formalSolutionCocycleTrivial_atEveryPrime p Orth.or_main AlmostOrthonormalBasisLattice.tateModuleAlmostOrthonormalBasis_holds BoundedCocycles.cc_main BoundedCocycles.cc_lam (formalSolutionCocycleTrivial_holds_atEveryPrime p) (oneCuspVector_freeness_holds_atEveryPrime p))
    (boundedBasis_of_orth_of_rr_atEveryPrime p Orth.or_main (AlmostInvariantSmall₂.almostInvariantSmall_holds_atEveryPrime p)) (lineBoundsAtOrigin_of_almostOrthonormalBasis_atEveryPrime p GaussPointExistence₂.gaussPoint_exists AlmostOrthonormalBasisLattice.tateModuleAlmostOrthonormalBasis_holds)

theorem constantClassDimensionBound_of_transport_atEveryPrime (hX : ClosedGroupDataExistAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hDu : ClassDualityAtEveryPrime p) (hO : OneCaseStatementAtEveryPrime p)
    (hPr : TransportsAndPairsExistAtEveryPrime p) (hT : TransportPreservesMultiplicityAtEveryPrime p) (hK : TransportMatrixModCuspsAtEveryPrime p) : ConstantClassDimensionBoundAtEveryPrime p :=
  constantClassDimensionBound_of_hyps_atEveryPrime (constantClassHypotheses_holds_atEveryPrime p) hX hC hCu hDu hO hPr hT hK (Du.plane_duality_one_cusp_atEveryPrime p) (kernelHalfDimension_holds_atEveryPrime p)

theorem multiplicityDrops_of_transport_atEveryPrime (hX : ClosedGroupDataExistAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hDu : ClassDualityAtEveryPrime p) (hO : OneCaseStatementAtEveryPrime p)
    (hPr : TransportsAndPairsExistAtEveryPrime p) (hT : TransportPreservesMultiplicityAtEveryPrime p) (hK : TransportMatrixModCuspsAtEveryPrime p) (hS : StepPropertiesAtEveryPrime p) : MultiplicityDropsAtEveryPrime p :=
  multiplicityDrops_of_dimensionBound₂_atEveryPrime hX hPr hK hC hS (constantClassDimensionBound_of_transport_atEveryPrime p hX hC hCu hDu hO hPr hT hK)

theorem familyContainsLevel_of_stepProperties_atEveryPrime (hX : ClosedGroupDataExistAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hDu : ClassDualityAtEveryPrime p) (hO : OneCaseStatementAtEveryPrime p)
    (hPr : TransportsAndPairsExistAtEveryPrime p) (hT : TransportPreservesMultiplicityAtEveryPrime p) (hK : TransportMatrixModCuspsAtEveryPrime p) (hS : StepPropertiesAtEveryPrime p) : FamilyContainsLevelAtEveryPrime p :=
  familyContainsLevel_of_multiplicityDrops₂_atEveryPrime hC (multiplicityDrops_of_transport_atEveryPrime p hX hC hCu hDu hO hPr hT hK hS)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
