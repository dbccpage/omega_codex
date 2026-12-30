import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.NoPersistentClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.PlaneForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane hiding ConstantClassDimensionBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p)

theorem constantClassHypotheses_holds : constantClassHypotheses p :=
  ⟨W71.leafExists_holds₂ p, Up.up_Ex p, W71.gaussFieldIsometricEmbeddings_holds₂ p, W71.leafBaseOverGaussField_holds₂ p, W71.etaEmbeddingNaturality_holds p, W71.discFunctionProperties_holds₃ p, W71.functionsDirectSumDecomposition_holds p,
    W71.thetaEigenvalueOnJets_holds p, W71.eigenbasisBaseChange_holds p, Up.markedGroups_classesOfPoint p, Up.dualityThetaCompatibility_holds p⟩

theorem kernelHalfDimension_holds : kernelHalfDimension p :=
  m_eq_two_mul_finrank_KY (invariantFrame_of_formalSolutionCocycleTrivial p Orth.or_main AlmostOrthonormalBasisLattice.tateModuleAlmostOrthonormalBasis_holds BoundedCocycles.cc_main BoundedCocycles.cc_lam (formalSolutionCocycleTrivial_holds p) (oneCuspVector_freeness_holds p))
    (boundedBasis_of_orth_of_rr p Orth.or_main (AlmostInvariantSmall₂.almostInvariantSmall_holds p)) (lineBoundsAtOrigin_of_almostOrthonormalBasis p GaussPointExistence₂.gaussPoint_exists AlmostOrthonormalBasisLattice.tateModuleAlmostOrthonormalBasis_holds)

theorem constantClassDimensionBound_of_transport (hX : ClosedGroupDataExist p) (hC : ClassesOfPoint p) (hCu : CuspStatement p) (hDu : ClassDuality p) (hO : OneCaseStatement p)
    (hPr : TransportsAndPairsExist p) (hT : TransportPreservesMultiplicity p) (hK : TransportMatrixModCusps p) : ConstantClassDimensionBound p :=
  constantClassDimensionBound_of_hyps (constantClassHypotheses_holds p) hX hC hCu hDu hO hPr hT hK (Du.plane_duality_one_cusp p) (kernelHalfDimension_holds p)

theorem multiplicityDrops_of_transport (hX : ClosedGroupDataExist p) (hC : ClassesOfPoint p) (hCu : CuspStatement p) (hDu : ClassDuality p) (hO : OneCaseStatement p)
    (hPr : TransportsAndPairsExist p) (hT : TransportPreservesMultiplicity p) (hK : TransportMatrixModCusps p) (hS : StepProperties p) : MultiplicityDrops p :=
  multiplicityDrops_of_dimensionBound₂ hX hPr hK hC hS (constantClassDimensionBound_of_transport p hX hC hCu hDu hO hPr hT hK)

theorem familyContainsLevel_of_stepProperties (hX : ClosedGroupDataExist p) (hC : ClassesOfPoint p) (hCu : CuspStatement p) (hDu : ClassDuality p) (hO : OneCaseStatement p)
    (hPr : TransportsAndPairsExist p) (hT : TransportPreservesMultiplicity p) (hK : TransportMatrixModCusps p) (hS : StepProperties p) : FamilyContainsLevel p :=
  familyContainsLevel_of_multiplicityDrops₂ hC (multiplicityDrops_of_transport p hX hC hCu hDu hO hPr hT hK hS)

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
