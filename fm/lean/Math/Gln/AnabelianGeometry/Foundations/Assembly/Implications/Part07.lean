import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.Part04
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.Main
import Gln.AnabelianGeometry.Foundations.Curves.ThetaCharacteristic.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Main
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Main
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.HeightOnProducts
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.ParallelogramLaw
import Gln.AnabelianGeometry.Foundations.Lattices.PositiveDefinite.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AdjointMaps.Homomorphism
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AdjointMaps.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AdjointMaps.DoubleAdjoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.Adjunction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.JacobianCurveModel
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.GaloisOrbit
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.AbelJacobi
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AdjointMaps.HomAfterMorphism
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.Existence
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.DivisorClasses
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pullback
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pushforward
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PushforwardPrincipal
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PushforwardPullback
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.GaloisPullbackPushforward
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismRestriction.Main
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.BasedMorphism
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.TranslatedMorphism
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.DivisorDegree
import Gln.AnabelianGeometry.Foundations.Assembly.Implications.Part03
import Gln.AnabelianGeometry.Foundations.Assembly.Hypotheses.Conjunction
import Gln.AnabelianGeometry.Foundations.Assembly.Implications.Part05
import Gln.AnabelianGeometry.Foundations.Assembly.Implications.Part01
import Gln.AnabelianGeometry.Foundations.Assembly.Implications.Part02
import Gln.AnabelianGeometry.Foundations.Assembly.Implications.Part04
import Gln.AnabelianGeometry.Foundations.Assembly.Implications.Part06
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PushforwardExistence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianHomomorphisms.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Main03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.HeightMain
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.GaloisBehaviour
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Rigidity.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleSimilitude.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MaximalIsotropicSubspaces.Main
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.MatrixExists
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTrick.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismSemisimplicity.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismIdempotent.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisConjugation.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.QuadraticMultiplier
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SeparableThetaValues.Main
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionRationality.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisCommutant.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionCosetCover.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.Main
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.NegativeMorphism
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.Main
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusAscent
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.GenusComparison
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.GeneratingCurves
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.Main
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Main
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.RiemannRochBound
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Main
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.LocalEquations
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusLocalRing.Main
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.PointsOfForm
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.FamilyReduction
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.Main
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.JacobianFamily
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.PolesAtOnePoint
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.FromPoints
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.EvaluationBasis
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.RiemannRochSpaceRational
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.Properties
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.Main
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.BaseIndependence
import Gln.AnabelianGeometry.Foundations.Curves.Forms.Existence
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.AscentMain
import Gln.AnabelianGeometry.Foundations.Curves.TowerLevels.Part01
import Gln.AnabelianGeometry.Foundations.FieldTheory.PurelyInseparable.SeparablePowerMembership
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.Main
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.InclusionIsTwist
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.MorphismDescent
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.GenericInjectivity
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.ActionCondition
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.LevelCondition
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.ThetaDivisorMultiples
import Gln.AnabelianGeometry.Foundations.Curves.Forms.FrobeniusTwist
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.TraceFunctionalUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.Main
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.Main
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.Main
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.JacobianCase
import Gln.AnabelianGeometry.Foundations.Curves.TruncatedTaylorMap.Main
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.ExistenceFromParts
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.TwistedModel02
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.ExistenceForModels
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.Compatibility
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoverDifferentials.CoverDerivation
import Gln.AnabelianGeometry.Foundations.Curves.CoverDifferentials.Main
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.FormsHalf
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.Main
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.Part02
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Main03
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.Main
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.Main
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.Main
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.TwoHalves
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.RegularLift
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.SecondHalf
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.RationalDivisorDifference
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.PrincipalReduction
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.ReductionAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.IdentitySpecialization
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.SameReducedDivisor
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.DimensionDrop
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.ConjugatePoints
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Main
import Gln.AnabelianGeometry.Foundations.PadicGroups.TransversalSums.Main
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.TensorFractionField
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.CharacterPartsFiniteGroup
import Gln.AnabelianGeometry.Foundations.Curves.NonHyperelliptic.Main
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.Main
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.GenericInjectivity
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.ActionCondition
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.LevelCondition
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.ThetaDivisorExistence
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.FrobeniusRelation
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.PullbackTwist
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.KummerClassTwist
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.Main
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Main02
import Gln.AnabelianGeometry.Foundations.Curves.LinearDescent.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Main
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LinearLemmas.ThreeTermLinearity
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.Unconditional
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Corollary
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.Main
import Gln.AnabelianGeometry.Foundations.Assembly.Hypotheses.Bundle

namespace PadicSections.G.ImplicationsPart07

theorem functionFieldBaseChange_holds₂ : PadicSections.G.FunctionFieldLFunctionRoots₂.FunctionFieldBaseChange₂ :=
  PadicSections.G.FunctionFieldLFunctionRoots₂.functionFieldBaseChange_holds
theorem lFunctionRoots_aux_one : PadicSections.G.FunctionFieldLFunctionRoots₂.ReductionLevelClassProperty :=
  PadicSections.G.FunctionFieldLFunctionRoots₂.divisorClassLevel_lifting_holds
theorem lFunctionRoots_aux_two : PadicSections.G.FunctionFieldLFunctionRoots₂.PicardDivisibilityPointCriterion :=
  PadicSections.G.FunctionFieldLFunctionRoots₂.divisorClassLevelImplication_holds lFunctionRoots_aux_one
theorem lFunctionRoots_aux_of_norm (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) : PadicSections.G.FunctionFieldLFunctionRoots₂.PDv :=
  PadicSections.G.FunctionFieldLFunctionRoots₂.picZeroDivisibleReduction_holds functionFieldBaseChange_holds₂ hnormReduction hnormGeneral lFunctionRoots_aux_two
theorem thetaVarieties_aux_of_norm (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) : PadicSections.G.ThetaVarieties.PlaceDivisorFunctionFieldClause :=
  PadicSections.G.ThetaVarieties.exists_thetaCharacteristic_of_divisible (lFunctionRoots_aux_of_norm hnormReduction hnormGeneral)
theorem t_Mv_Ex2 : PadicSections.G.Mv.CurveMapExistence :=
  PadicSections.G.ConstantFieldExtensionMain.ex2_holds
theorem t_Mv_TwT (h_Mv_MdE : PadicSections.G.Mv.MdE) (h_Mv_GnB : PadicSections.G.Mv.GnB) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_TwA : PadicSections.G.Mv.FrobeniusTwistComposition₂) : PadicSections.G.Mv.TwT :=
  PadicSections.G.Mv.twistedTowers_of_frobeniusTwistComposition h_Mv_MdE h_Mv_GnB h_Mv_De h_Mv_De2 h_Mv_Ca0 t_Mv_Ex2 h_Mv_TwA
theorem zarhinThetaJacobians_aux_1 (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) : PadicSections.G.ZarhinThetaJacobians.ExistsTorsionBasisWithWeilPairing :=
  PadicSections.G.ZarhinThetaJacobians.existsTorsionBasisWithWeilPairing_of h_Th_Dv h_Th_Cn h_Th_S2
theorem zarhinThetaJacobians_aux_2 (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) : PadicSections.G.ZarhinThetaJacobians.HeightAdditiveOnProducts :=
  PadicSections.G.ZarhinThetaJacobians.heightAdditiveOnProducts_of h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5
theorem zarhinThetaJacobians_aux_3 (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) : PadicSections.G.ZarhinThetaJacobians.AdjointClosedUnderOperations :=
  PadicSections.G.HomAdjointConclusion.heightPairing_of_height_properties h_Th_Xs h_Zk_Ht (zarhinThetaJacobians_aux_2 h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5)
theorem primeExponentGaloisCohomology_holds : PadicSections.G.ZarhinThetaJacobians.ParallelogramBiadditivity :=
  PadicSections.G.ZarhinThetaJacobians.quadratic_of_parallelogram_law_holds
theorem t_Th_Rk2 : PadicSections.G.ThetaVarieties.PosDefQuadraticPadicRankStatement :=
  PadicSections.G.ThetaVarieties.posDefQuadraticPadicRankStatement_holds
theorem zarhinThetaJacobians_aux_4 (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) : PadicSections.G.ZarhinThetaJacobians.HomFinitelyGeneratedIntegral :=
  PadicSections.G.ZarhinThetaJacobians.rk_of h_Zk_H0 h_Zk_Ht (zarhinThetaJacobians_aux_3 h_Th_Xs h_Zk_Ht h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5) primeExponentGaloisCohomology_holds h_Zk_Mx1 t_Th_Rk2
theorem t_Mv_SwH (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Ktg : PadicSections.G.Mv.Ktg) : PadicSections.G.Mv.SwH :=
  PadicSections.G.Mv.swH_of h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Ktg
theorem t_Mv_MdJ (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) : PadicSections.G.Mv.MdJ :=
  PadicSections.G.Mv.jacobianCurveModel_of_derivation h_Th_Jh h_Mv_De
theorem fixedAdjoinField_zm_holds : PadicSections.G.Mv.FixedAdjoinField.AbelJacobiIsMorphism :=
  PadicSections.G.Mv.abelJacobi_is_morphism
theorem zeroLocusGaloisAction_zo_of_hypotheses (h_Mv_Km : PadicSections.G.Mv.CurvePairFourthProperty) (h_Mv_Ktj : PadicSections.G.Mv.Ktj) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) : PadicSections.G.Mv.ZeroLocusGaloisAction.TorsionSingleGaloisOrbit :=
  PadicSections.G.Mv.galoisOrbit_of fixedAdjoinField_zm_holds h_Mv_Km h_Mv_Ktj h_Th_S2 h_Th_Dv
theorem t_Mv_AdE (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Zk_JG : PadicSections.G.ZarhinThetaJacobians.JacobianPointsPassToProducts) (h_Mv_Km : PadicSections.G.Mv.CurvePairFourthProperty) (h_Mv_Ktj : PadicSections.G.Mv.Ktj) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Kti : PadicSections.G.Mv.Kti) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) : PadicSections.G.Mv.AdE :=
  PadicSections.G.Mv.adE_of (t_Mv_MdJ h_Th_Jh h_Mv_De) h_Th_Gv h_Zk_JG (zeroLocusGaloisAction_zo_of_hypotheses h_Mv_Km h_Mv_Ktj h_Th_S2 h_Th_Dv) fixedAdjoinField_zm_holds h_Mv_Km h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Kti h_Mv_Ktj h_Th_S2 h_Th_Dv h_Th_Prd
theorem t_Mv_returnMapEqPowerMultiple (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Zk_JG : PadicSections.G.ZarhinThetaJacobians.JacobianPointsPassToProducts) (h_Mv_Km : PadicSections.G.Mv.CurvePairFourthProperty) (h_Mv_Ktj : PadicSections.G.Mv.Ktj) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Kti : PadicSections.G.Mv.Kti) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) : PadicSections.G.Mv.ReturnMapEqPowerMultiple :=
  PadicSections.G.Mv.returnMapEqPowerMultiple_of (t_Mv_AdE h_Th_Jh h_Mv_De h_Th_Gv h_Zk_JG h_Mv_Km h_Mv_Ktj h_Th_S2 h_Th_Dv h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Kti h_Th_Prd) h_Th_S2 (zarhinThetaJacobians_aux_1 h_Th_Dv h_Th_Cn h_Th_S2) (zarhinThetaJacobians_aux_4 h_Zk_H0 h_Zk_Ht h_Th_Xs h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5 h_Zk_Mx1) h_Zk_JG h_Th_Gv h_Th_C0
theorem t_Mv_mapWithGenericValue (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) : PadicSections.G.Mv.MapWithGenericValue :=
  PadicSections.G.Mv.mapWithGenericValue_of_hypotheses h_Th_Ps h_Th_Gv h_Th_Pv h_Th_Ac h_Th_Xt h_Th_J8L h_Th_JR h_Th_S0a h_Th_S0b h_Th_C0
theorem t_Mv_HomMor1 (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) : PadicSections.G.Mv.HomMor1 :=
  PadicSections.G.Mv.homMor1_of (t_Mv_mapWithGenericValue h_Th_Ps h_Th_Gv h_Th_Pv h_Th_Ac h_Th_Xt h_Th_J8L h_Th_JR h_Th_S0a h_Th_S0b h_Th_C0) h_Th_Xt h_Th_JR
theorem curvesInThetaJacobian_aux_1 (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Zk_JG : PadicSections.G.ZarhinThetaJacobians.JacobianPointsPassToProducts) (h_Mv_Km : PadicSections.G.Mv.CurvePairFourthProperty) (h_Mv_Ktj : PadicSections.G.Mv.Ktj) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Kti : PadicSections.G.Mv.Kti) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktg : PadicSections.G.Mv.Ktg) : PadicSections.G.Mv.JacobianGaloisAuxiliaryE :=
  PadicSections.G.Mv.jacobianGaloisAuxiliaryE_of_adjointHomomorphism (t_Mv_returnMapEqPowerMultiple h_Th_Jh h_Mv_De h_Th_Gv h_Zk_JG h_Mv_Km h_Mv_Ktj h_Th_S2 h_Th_Dv h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Kti h_Th_Prd h_Th_Cn h_Zk_H0 h_Zk_Ht h_Th_Xs h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Zk_Pj h_Zk_S5 h_Zk_Mx1) (t_Mv_HomMor1 h_Th_Ps h_Th_Gv h_Th_Pv h_Th_Ac h_Th_Xt h_Th_J8L h_Th_JR h_Th_S0a h_Th_S0b h_Th_C0) fixedAdjoinField_zm_holds (t_Mv_SwH h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Ktg) h_Zk_JG h_Zk_H0 h_Th_Gv h_Th_C0
theorem t_Mv_divisorPullbackUnique : PadicSections.G.Mv.DivisorPullbackUnique :=
  PadicSections.G.Mv.divisorPullbackUnique_holds
theorem t_Mv_divisorPullbackAdditive : PadicSections.G.Mv.DivisorPullbackAdditive :=
  PadicSections.G.Mv.divisorPullbackAdditive_holds
theorem t_Mv_divisorPullbackOfPrincipal : PadicSections.G.Mv.DivisorPullbackOfPrincipal :=
  PadicSections.G.Mv.divisorPullbackOfPrincipal_holds
theorem t_Mv_divisorPushforwardAdditive : PadicSections.G.Mv.DivisorPushforwardAdditive :=
  PadicSections.G.Mv.divisorPushforwardAdditive_holds
theorem t_Mv_divisorPushforwardPrincipal : PadicSections.G.Mv.DivisorPushforwardPrincipal :=
  PadicSections.G.Mv.divisorPushforwardPrincipal_holds
theorem t_Mv_pushforwardPullbackDegree : PadicSections.G.Mv.PushforwardPullbackDegree :=
  PadicSections.G.Mv.pushforwardPullbackDegree_holds
theorem t_Mv_pullbackPushforwardGaloisSum : PadicSections.G.Mv.PullbackPushforwardGaloisSum :=
  PadicSections.G.Mv.pullbackPushforwardGaloisSum_holds
theorem t_Mv_divisorPullbackComp : PadicSections.G.Mv.DivisorPullbackComp :=
  PadicSections.G.Mv.divisorPullbackComp_holds
theorem t_Mv_divisorPushforwardComp : PadicSections.G.Mv.DivisorPushforwardComp :=
  PadicSections.G.Mv.divisorPushforwardComp_holds
theorem t_Mv_pullbackPushforwardEquivariant : PadicSections.G.Mv.PullbackPushforwardEquivariant :=
  PadicSections.G.Mv.pullbackPushforwardEquivariant_holds
theorem t_Mv_PuP (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) : PadicSections.G.Mv.PuP :=
  PadicSections.G.Mv.divisorClass_pullback_pushforward_functorial h_Zk_PuE t_Mv_divisorPullbackUnique t_Mv_divisorPullbackAdditive t_Mv_divisorPullbackOfPrincipal t_Mv_divisorPushforwardAdditive t_Mv_divisorPushforwardPrincipal t_Mv_pushforwardPullbackDegree t_Mv_pullbackPushforwardGaloisSum t_Mv_divisorPullbackComp t_Mv_divisorPushforwardComp t_Mv_pullbackPushforwardEquivariant
theorem t_Mv_Mp0 (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) : PadicSections.G.Mv.FunctionFieldMapProperties :=
  PadicSections.G.CurveMapOnPlacesProof.mp0_holds h_Th_J8 h_Th_JR
theorem t_Mv_towerPairFourthStep : PadicSections.G.Mv.TowerPairFourthStep :=
  PadicSections.G.Mv.towerPairFourthStep_of
theorem curvesInThetaJacobian_aux_2 : PadicSections.G.Mv.FunctionFieldRiemannHurwitz :=
  PadicSections.G.Mv.functionFieldRiemannHurwitz_holds
theorem t_Mv_MorD (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) : PadicSections.G.Mv.BasedTranslateIsMorphism :=
  PadicSections.G.Mv.basedTranslateIsMorphism_of_thetaVarieties h_Th_Pv h_Th_C0
theorem t_Mv_constantShiftInvariance (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) : PadicSections.G.Mv.ConstantShiftInvariance :=
  PadicSections.G.Mv.constantShiftInvariance_of h_Mv_Ktf h_Mv_Ktd
theorem curvesInThetaJacobian_aux_3 (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Zk_JG : PadicSections.G.ZarhinThetaJacobians.JacobianPointsPassToProducts) (h_Mv_Km : PadicSections.G.Mv.CurvePairFourthProperty) (h_Mv_Ktj : PadicSections.G.Mv.Ktj) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Kti : PadicSections.G.Mv.Kti) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Mv_Mk : PadicSections.G.Mv.AlgebraicBaseChangeAuxiliaryB) (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktg : PadicSections.G.Mv.Ktg) (h_Mv_Kth : PadicSections.G.Mv.Kth) : PadicSections.G.Mv.JacobianGaloisActionStatementB :=
  PadicSections.G.Mv.weilPairingAdjunction_of_adjointHomomorphism (t_Mv_AdE h_Th_Jh h_Mv_De h_Th_Gv h_Zk_JG h_Mv_Km h_Mv_Ktj h_Th_S2 h_Th_Dv h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Kti h_Th_Prd) (t_Mv_MdJ h_Th_Jh h_Mv_De) (t_Mv_MorD h_Th_Pv h_Th_C0) (t_Mv_constantShiftInvariance h_Mv_Ktf h_Mv_Ktd) fixedAdjoinField_zm_holds (t_Mv_Mp0 h_Th_J8 h_Th_JR) h_Mv_Mk (t_Mv_SwH h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Ktg) h_Mv_Ktj h_Mv_Kth h_Th_S2
theorem latticeNeighbourCongruence_holds : PadicSections.G.ZarhinThetaJacobians.CorrespondenceKeepsDegreeZero :=
  PadicSections.G.ZarhinThetaJacobians.cg_of
theorem zarhinThetaJacobians_aux_5 : PadicSections.G.ZarhinThetaJacobians.JacobianMapsAreCorrespondences :=
  PadicSections.G.AssembledImplicationsThird.holds
theorem t_hypothesisConjunction_PHt : PadicSections.G.HypothesisConjunction.PHt :=
  PadicSections.G.AssembledImplicationsFifth.holds
theorem conjunction_pb_holds : PadicSections.G.HypothesisConjunction.TheoremConjunctionSecond :=
  PadicSections.G.AssembledImplicationsFirst.holds
theorem conjunction_pc_holds : PadicSections.G.HypothesisConjunction.TheoremConjunctionThird :=
  PadicSections.G.AssembledImplicationsSecond.holds
theorem conjunction_pd_holds : PadicSections.G.HypothesisConjunction.TheoremConjunctionFourth :=
  PadicSections.G.AssembledImplicationsFourth.holds
theorem conjunctImplication_holds : PadicSections.G.HypothesisConjunction.ConjunctImplication :=
  PadicSections.G.AssembledImplicationsSixth.holds
theorem zarhinThetaJacobians_aux_6 : PadicSections.G.ZarhinThetaJacobians.ZarhinJacobianStatement :=
  PadicSections.G.HypothesisConjunction.join t_hypothesisConjunction_PHt conjunction_pb_holds conjunction_pc_holds conjunction_pd_holds conjunctImplication_holds zarhinThetaJacobians_aux_5
theorem zarhinThetaJacobians_aux_7 : PadicSections.G.ZarhinThetaJacobians.PhE :=
  PadicSections.G.ZarhinThetaJacobians.exists_divisor_pushforward
theorem zkh_of_hypotheses (h_V_CurveBasicProperties : PadicSections.V.CurveBasicProperties.{0}) (h_Mv_GnB : PadicSections.G.Mv.GnB) (h_Mv_MdE : PadicSections.G.Mv.MdE) (h_Th_Jac : PadicSections.G.ThetaVarieties.Jac) (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Zk_JG : PadicSections.G.ZarhinThetaJacobians.JacobianPointsPassToProducts) (h_Mv_Km : PadicSections.G.Mv.CurvePairFourthProperty) (h_Mv_Ktj : PadicSections.G.Mv.Ktj) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Kti : PadicSections.G.Mv.Kti) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Mv_Mk : PadicSections.G.Mv.AlgebraicBaseChangeAuxiliaryB) (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktg : PadicSections.G.Mv.Ktg) (h_Mv_Kth : PadicSections.G.Mv.Kth) (h_Mv_BI : PadicSections.G.Mv.TateMapOnPicard) (h_Mv_MX : PadicSections.G.Mv.MX) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) (h_Mv_B1 : PadicSections.G.Mv.B1) : PadicSections.G.Mv.JacobianHomomorphismExistence :=
  PadicSections.G.Mv.jacobianHomomorphismExistence_of_parts h_V_CurveBasicProperties curvesInThetaJacobian_aux_2 h_Mv_GnB h_Mv_MdE h_Th_Jac t_Mv_Ex2 (curvesInThetaJacobian_aux_3 h_Th_Jh h_Mv_De h_Th_Gv h_Zk_JG h_Mv_Km h_Mv_Ktj h_Th_S2 h_Th_Dv h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Kti h_Th_Prd h_Th_Pv h_Th_C0 h_Mv_Ktd h_Th_J8 h_Th_JR h_Mv_Mk h_Mv_Kta h_Mv_Ktg h_Mv_Kth) latticeNeighbourCongruence_holds h_Mv_BI h_Mv_MX (zarhinThetaJacobians_aux_1 h_Th_Dv h_Th_Cn h_Th_S2) h_Zk_Mx1 zarhinThetaJacobians_aux_6 h_Zk_PuE zarhinThetaJacobians_aux_7 h_Mv_B1
theorem t_constantFieldDescentStatement_GxD (h_Th_Bx : PadicSections.G.ThetaVarieties.FunctionFieldBaseExtension) (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) : PadicSections.G.ConstantFieldDescentStatement.GxD :=
  PadicSections.G.Assembly₄.constant_field_descent_of h_Th_Bx (thetaVarieties_aux_of_norm hnormReduction hnormGeneral)
theorem zarhinThetaJacobians_aux_8 (h_Th_Bx : PadicSections.G.ThetaVarieties.FunctionFieldBaseExtension) (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) : PadicSections.G.ZarhinThetaJacobians.FunctionFieldBecomesCurve :=
  PadicSections.G.ZarhinThetaJacobians.functionFieldBecomesCurve_of_descent (t_constantFieldDescentStatement_GxD h_Th_Bx hnormReduction hnormGeneral)
theorem t_Mv_UpJ (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) (h_Th_Fl0 : PadicSections.G.ThetaVarieties.CurveWithFormSixthStatement) : PadicSections.G.Mv.UpJ :=
  PadicSections.G.JacobianBaseChange.jacobianConstantExtension_of h_Th_Pv h_Th_LD h_Th_Fl0
theorem t_Mv_BcK (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) : PadicSections.G.Mv.BcK :=
  PadicSections.G.AlgebraicBaseChangeMain.bcK_of h_Th_C0
theorem t_Mv_algebraicBaseChangeProperty : PadicSections.G.Mv.AlgebraicBaseChangeProperty :=
  PadicSections.G.HeightMain.algebraicBaseChangeProperty_of
theorem zarhinThetaJacobians_aux_9 (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) : PadicSections.G.ZarhinThetaJacobians.S4 :=
  PadicSections.G.ZarhinThetaJacobians.s4_of h_Th_C0 h_Th_S0c h_Th_S0d h_Th_S3 h_Th_Dv
theorem zarhinThetaJacobians_aux_10 (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) : PadicSections.G.ZarhinThetaJacobians.F2 :=
  PadicSections.G.ZarhinThetaJacobians.f2_of h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 (zarhinThetaJacobians_aux_9 h_Th_C0 h_Th_S0c h_Th_S0d h_Th_S3 h_Th_Dv) h_Th_Dv h_Th_Cn
theorem degreeBound_dg_of_hypotheses (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) : PadicSections.G.DegreeBoundStatements.RatioMovedByRootOfUnity :=
  PadicSections.G.GaloisBehaviour.dG_of (zarhinThetaJacobians_aux_10 h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn)
theorem zarhinThetaJacobians_aux_11 (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) : PadicSections.G.ZarhinThetaJacobians.LevelImagesFinitelyManyEquations :=
  PadicSections.G.ZarhinThetaJacobians.finite_equations_cut_out_level_images (degreeBound_dg_of_hypotheses h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn)
theorem equivariantPointedMapAdditive_of_thetaVarieties (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) : PadicSections.G.ZarhinThetaJacobians.EquivariantPointedMapAdditive :=
  PadicSections.G.ZarhinThetaJacobians.equivariantPointedMapAdditive_of h_Th_Ps h_Th_Sp0
theorem zarhinThetaJacobians_aux_12 (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) : PadicSections.G.ZarhinThetaJacobians.InfinitelyManyLevelsIsomorphic :=
  PadicSections.G.ZarhinThetaJacobians.infinitelyManyLevelsIsomorphic_of (zarhinThetaJacobians_aux_11 h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn) (equivariantPointedMapAdditive_of_thetaVarieties h_Th_Ps h_Th_Sp0) h_Zk_Ht h_Th_Xs h_Th_S2 h_Th_Dv h_Th_S0a h_Th_S0c h_Zk_Pj
theorem hilbertFormsSmallSlope_of_hypotheses (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) : PadicSections.G.ZarhinThetaJacobians.AutomorphismMatrixIsSimilitude :=
  PadicSections.G.ZarhinThetaJacobians.automorphismMatrixIsSimilitude_of h_Zk_Mx1 h_Th_S2
theorem zarhinThetaJacobians_aux_13 (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) : PadicSections.G.ZarhinThetaJacobians.ZKm :=
  PadicSections.G.ZarhinThetaJacobians.zKm_of (zarhinThetaJacobians_aux_12 h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn h_Th_Ps h_Th_Sp0 h_Zk_Ht h_Th_Xs h_Th_S0a h_Zk_Pj) h_Zk_Mx1 (hilbertFormsSmallSlope_of_hypotheses h_Zk_Mx1 h_Th_S2)
theorem thetaVarieties_aux_one : PadicSections.G.ThetaVarieties.ExistsTransposeMulEqNegOne :=
  PadicSections.G.ThetaVarieties.zarhinTrick_Tk_holds
theorem t_Th_Tk2 : PadicSections.G.ThetaVarieties.ZarhinTrickStatement :=
  PadicSections.G.ThetaVarieties.tk2_holds
theorem zarhinThetaJacobians_aux_14 (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) : PadicSections.G.ZarhinThetaJacobians.ZKa :=
  PadicSections.G.ZarhinTrickAssembly.zKa_of (zarhinThetaJacobians_aux_13 h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn h_Th_Ps h_Th_Sp0 h_Zk_Ht h_Th_Xs h_Th_S0a h_Zk_Pj h_Zk_Mx1) (zarhinThetaJacobians_aux_1 h_Th_Dv h_Th_Cn h_Th_S2) (hilbertFormsSmallSlope_of_hypotheses h_Zk_Mx1 h_Th_S2) (zarhinThetaJacobians_aux_3 h_Th_Xs h_Zk_Ht h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5) thetaVarieties_aux_one t_Th_Tk2 h_Th_Prd
theorem zarhinThetaJacobians_aux_15 (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Zk_Hm : PadicSections.G.ZarhinThetaJacobians.HomClosedUnderOperations) : PadicSections.G.ZarhinThetaJacobians.AdjointMatrixSpanSemisimple :=
  PadicSections.G.ZarhinThetaJacobians.endomorphism_semisimplicity_of (zarhinThetaJacobians_aux_4 h_Zk_H0 h_Zk_Ht h_Th_Xs h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5 h_Zk_Mx1) (zarhinThetaJacobians_aux_3 h_Th_Xs h_Zk_Ht h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5) h_Zk_Ht h_Zk_H0 primeExponentGaloisCohomology_holds h_Zk_Mx1 h_Zk_Hm
theorem t_Mv_Id0 (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) (h_Zk_Hm : PadicSections.G.ZarhinThetaJacobians.HomClosedUnderOperations) (h_Mv_Bc : PadicSections.G.Mv.JacobianBaseChange₂) : PadicSections.G.Mv.EndomorphismIdempotentProperty :=
  PadicSections.G.Mv.endomorphismIdempotentProperty_of_baseChange (zarhinThetaJacobians_aux_14 h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn h_Th_Ps h_Th_Sp0 h_Zk_Ht h_Th_Xs h_Th_S0a h_Zk_Pj h_Zk_Mx1 h_Th_S0b h_Th_Prd h_Zk_S5) (zarhinThetaJacobians_aux_15 h_Zk_H0 h_Zk_Ht h_Th_Xs h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5 h_Zk_Mx1 h_Zk_Hm) h_Mv_Bc t_Mv_algebraicBaseChangeProperty
theorem curvesInThetaJacobian_aux_4 (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_Qz : PadicSections.G.ThetaVarieties.QuadraticProductRelation) : PadicSections.G.Mv.JacobianGaloisActionStatementA :=
  PadicSections.G.Mv.thetaPullback_of h_Th_S3 h_Th_Ps h_Th_S0d h_Th_S0b h_Th_Dv h_Th_C0 h_Th_Qz
theorem curvesInThetaJacobian_aux_5 (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_Qz : PadicSections.G.ThetaVarieties.QuadraticProductRelation) (h_Zk_Hm : PadicSections.G.ZarhinThetaJacobians.HomClosedUnderOperations) (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) : PadicSections.G.Mv.JacobianGaloisAuxiliaryA :=
  PadicSections.G.Mv.jacobianGaloisAuxiliaryA_of (curvesInThetaJacobian_aux_4 h_Th_S3 h_Th_Ps h_Th_S0d h_Th_S0b h_Th_Dv h_Th_C0 h_Th_Qz) h_Zk_Hm h_Zk_H0
theorem zarhinThetaJacobians_aux_16 : PadicSections.G.ZarhinThetaJacobians.Qq :=
  PadicSections.G.ZarhinThetaJacobians.thetaMultiplier_quadratic_and_normalisingRoot_affine
theorem zarhinThetaJacobians_aux_17 (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) : PadicSections.G.ZarhinThetaJacobians.NormalisedThetaValuesBounded :=
  PadicSections.G.ZarhinThetaJacobians.lFunctionRoots_of_theta_inputs zarhinThetaJacobians_aux_16 h_Th_C0 h_Th_S0a h_Th_S3 h_Th_Dv
theorem zarhinThetaJacobians_aux_18 : PadicSections.G.ZarhinThetaJacobians.Sv :=
  PadicSections.G.ZarhinThetaJacobians.thetaRatiosSeparable_of zarhinThetaJacobians_aux_16
theorem compatibleSystemConstruction_holds : PadicSections.G.ThetaVarieties.BoundedElementsStatement₂ :=
  PadicSections.G.NorthcottFunctionField.compatibleSystemConstruction_holds₂
theorem curvesInThetaJacobian_aux_6 (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_Qz : PadicSections.G.ThetaVarieties.QuadraticProductRelation) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) : PadicSections.G.Mv.JacobianGaloisAuxiliaryB :=
  PadicSections.G.Mv.jacobianGaloisAuxiliaryB_of_compatibleSystem h_Th_S3 h_Th_Ps h_Th_S0d h_Th_S0b h_Th_Dv h_Th_C0 h_Th_Qz (zarhinThetaJacobians_aux_17 h_Th_C0 h_Th_S0a h_Th_S3 h_Th_Dv) zarhinThetaJacobians_aux_18 zarhinThetaJacobians_aux_16 compatibleSystemConstruction_holds
theorem t_Mv_Fx0 (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) (h_Zk_Hm : PadicSections.G.ZarhinThetaJacobians.HomClosedUnderOperations) (h_Mv_Bc : PadicSections.G.Mv.JacobianBaseChange₂) (h_Th_Qz : PadicSections.G.ThetaVarieties.QuadraticProductRelation) : PadicSections.G.Mv.JacobianGaloisAuxiliaryC :=
  PadicSections.G.Mv.jacobianGaloisAuxiliaryC_of_endomorphismIdempotent (t_Mv_Id0 h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn h_Th_Ps h_Th_Sp0 h_Zk_Ht h_Th_Xs h_Th_S0a h_Zk_Pj h_Zk_Mx1 h_Th_S0b h_Th_Prd h_Zk_S5 h_Zk_H0 h_Zk_Hm h_Mv_Bc) (curvesInThetaJacobian_aux_5 h_Th_S3 h_Th_Ps h_Th_S0d h_Th_S0b h_Th_Dv h_Th_C0 h_Th_Qz h_Zk_Hm h_Zk_H0) (curvesInThetaJacobian_aux_6 h_Th_S3 h_Th_Ps h_Th_S0d h_Th_S0b h_Th_Dv h_Th_C0 h_Th_Qz h_Th_S0a) h_Zk_Mx1 (hilbertFormsSmallSlope_of_hypotheses h_Zk_Mx1 h_Th_S2) h_Th_Dv
theorem curvesInThetaJacobian_aux_7 (h_Mv_No : PadicSections.G.Mv.JacobianGaloisConjunction) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) (h_Zk_Hm : PadicSections.G.ZarhinThetaJacobians.HomClosedUnderOperations) (h_Mv_Bc : PadicSections.G.Mv.JacobianBaseChange₂) (h_Th_Qz : PadicSections.G.ThetaVarieties.QuadraticProductRelation) : PadicSections.G.Mv.TorsionCosetCoverProperty :=
  PadicSections.G.Mv.torsionCosetCoverProperty_of h_Mv_No (t_Mv_Fx0 h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn h_Th_Ps h_Th_Sp0 h_Zk_Ht h_Th_Xs h_Th_S0a h_Zk_Pj h_Zk_Mx1 h_Th_S0b h_Th_Prd h_Zk_S5 h_Zk_H0 h_Zk_Hm h_Mv_Bc h_Th_Qz) (t_Mv_Id0 h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn h_Th_Ps h_Th_Sp0 h_Zk_Ht h_Th_Xs h_Th_S0a h_Zk_Pj h_Zk_Mx1 h_Th_S0b h_Th_Prd h_Zk_S5 h_Zk_H0 h_Zk_Hm h_Mv_Bc)
theorem curvesInThetaJacobian_aux_8 (h_Mv_No : PadicSections.G.Mv.JacobianGaloisConjunction) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) (h_Zk_Hm : PadicSections.G.ZarhinThetaJacobians.HomClosedUnderOperations) (h_Mv_Bc : PadicSections.G.Mv.JacobianBaseChange₂) (h_Mv_Dl : PadicSections.G.Mv.CurveBaseChangeStatement) : PadicSections.G.Mv.AnnihilatorProperty :=
  PadicSections.G.Mv.annihilatorProperty_of h_Mv_No (t_Mv_Id0 h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn h_Th_Ps h_Th_Sp0 h_Zk_Ht h_Th_Xs h_Th_S0a h_Zk_Pj h_Zk_Mx1 h_Th_S0b h_Th_Prd h_Zk_S5 h_Zk_H0 h_Zk_Hm h_Mv_Bc) h_Mv_Dl h_Mv_Bc (zarhinThetaJacobians_aux_4 h_Zk_H0 h_Zk_Ht h_Th_Xs h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5 h_Zk_Mx1) h_Zk_Mx1 (zarhinThetaJacobians_aux_3 h_Th_Xs h_Zk_Ht h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5) h_Zk_Ht primeExponentGaloisCohomology_holds h_Th_Dv
theorem t_Mv_Gdn (h_Mv_No : PadicSections.G.Mv.JacobianGaloisConjunction) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) (h_Zk_Hm : PadicSections.G.ZarhinThetaJacobians.HomClosedUnderOperations) (h_Mv_Bc : PadicSections.G.Mv.JacobianBaseChange₂) (h_Th_Qz : PadicSections.G.ThetaVarieties.QuadraticProductRelation) (h_Mv_Dl : PadicSections.G.Mv.CurveBaseChangeStatement) : PadicSections.G.Mv.Gdn :=
  PadicSections.G.Mv.torsionDensity_of_premises (curvesInThetaJacobian_aux_7 h_Mv_No h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn h_Th_Ps h_Th_Sp0 h_Zk_Ht h_Th_Xs h_Th_S0a h_Zk_Pj h_Zk_Mx1 h_Th_S0b h_Th_Prd h_Zk_S5 h_Zk_H0 h_Zk_Hm h_Mv_Bc h_Th_Qz) (curvesInThetaJacobian_aux_8 h_Mv_No h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn h_Th_Ps h_Th_Sp0 h_Zk_Ht h_Th_Xs h_Th_S0a h_Zk_Pj h_Zk_Mx1 h_Th_S0b h_Th_Prd h_Zk_S5 h_Zk_H0 h_Zk_Hm h_Mv_Bc h_Mv_Dl) h_Mv_No (zarhinThetaJacobians_aux_4 h_Zk_H0 h_Zk_Ht h_Th_Xs h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5 h_Zk_Mx1) (zarhinThetaJacobians_aux_1 h_Th_Dv h_Th_Cn h_Th_S2) h_Zk_Mx1
theorem t_Mv_thetaPullbackAlongNeg (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) : PadicSections.G.Mv.ThetaPullbackAlongNeg :=
  PadicSections.G.Mv.thetaPullbackAlongNeg_of_hypotheses h_Mv_Kta h_Mv_Ktb h_Mv_Ktd h_Mv_Ktf
theorem t_Mv_nonHyperellipticDiagonalPair_GenEx : PadicSections.G.Mv.NonHyperellipticDiagonalPair.GenEx :=
  PadicSections.G.Mv.TowerPairGenusExists.genEx
theorem t_Mv_nonHyperellipticDiagonalPair_HGenUp : PadicSections.G.Mv.NonHyperellipticDiagonalPair.HGenUp :=
  PadicSections.G.Mv.GenusAscent.hGenUp curvesInThetaJacobian_aux_2 t_Mv_nonHyperellipticDiagonalPair_GenEx
theorem t_Mv_GC : PadicSections.G.Mv.GenusBoundOfPicardInjection :=
  PadicSections.G.Mv.genusComparison_holds
theorem jacobianHasGeneratingPoints_of_gv_jg (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Zk_JG : PadicSections.G.ZarhinThetaJacobians.JacobianPointsPassToProducts) : PadicSections.G.ZarhinThetaJacobians.JacobianHasGeneratingPoints :=
  PadicSections.G.JacobianGeneratorsExistence.zKOfGc_of h_Th_Gv h_Zk_JG
theorem t_Mv_FrE (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Zk_JG : PadicSections.G.ZarhinThetaJacobians.JacobianPointsPassToProducts) (h_Mv_Km : PadicSections.G.Mv.CurvePairFourthProperty) (h_Mv_Ktj : PadicSections.G.Mv.Ktj) (h_Th_S2 : PadicSections.G.ThetaVarieties.S2) (h_Th_Dv : PadicSections.G.ThetaVarieties.Dv) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Kti : PadicSections.G.Mv.Kti) (h_Th_Prd : PadicSections.G.ThetaVarieties.ThetaProductStatement) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Zk_H0 : PadicSections.G.ZarhinThetaJacobians.H0) (h_Zk_Ht : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Zk_Pj : PadicSections.G.ZarhinThetaJacobians.PolarDivisorStatement) (h_Zk_S5 : PadicSections.G.ZarhinThetaJacobians.S5) (h_Zk_Mx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktg : PadicSections.G.Mv.Ktg) (h_Mv_Au0 : PadicSections.G.Mv.CurveAutomorphismProperties) (h_Mv_Kth : PadicSections.G.Mv.Kth) (h_Mv_InducedJacobianMapProperty : PadicSections.G.Mv.InducedJacobianMapProperty) (h_Mv_Sw0 : PadicSections.G.Mv.JacobianGaloisAuxiliaryD) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Mv_Zf : PadicSections.G.Mv.JacobianGaloisAuxiliaryF) (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Mv_TowerPairFirstStep : PadicSections.G.Mv.TowerPairFirstStep) (h_Mv_TowerPairSecondStep : PadicSections.G.Mv.TowerPairSecondStep) (h_V_CurveBasicProperties : PadicSections.V.CurveBasicProperties.{0}) (h_Mv_GnB : PadicSections.G.Mv.GnB) (h_Mv_MdE : PadicSections.G.Mv.MdE) (h_Th_Jac : PadicSections.G.ThetaVarieties.Jac) (h_Mv_Mk : PadicSections.G.Mv.AlgebraicBaseChangeAuxiliaryB) (h_Mv_BI : PadicSections.G.Mv.TateMapOnPicard) (h_Mv_MX : PadicSections.G.Mv.MX) (h_Mv_B1 : PadicSections.G.Mv.B1) (h_Mv_Lv0 : PadicSections.G.Mv.TowerLevelProperty) (h_Mv_B3q : PadicSections.G.Mv.B3') (h_Zk_Hm : PadicSections.G.ZarhinThetaJacobians.HomClosedUnderOperations) (h_Th_Bx : PadicSections.G.ThetaVarieties.FunctionFieldBaseExtension) (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) (h_Th_Fl0 : PadicSections.G.ThetaVarieties.CurveWithFormSixthStatement) (h_Mv_PwE : PadicSections.G.Mv.PwE) (h_Mv_No : PadicSections.G.Mv.JacobianGaloisConjunction) (h_Th_S1 : PadicSections.G.ThetaVarieties.S1) (h_Th_S3 : PadicSections.G.ThetaVarieties.S3) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Mv_Bc : PadicSections.G.Mv.JacobianBaseChange₂) (h_Th_Qz : PadicSections.G.ThetaVarieties.QuadraticProductRelation) (h_Mv_Dl : PadicSections.G.Mv.CurveBaseChangeStatement) (h_Mv_T8J : PadicSections.G.Mv.T8J) (h_Mv_CzJ : PadicSections.G.Mv.CzJ) : PadicSections.G.Mv.FrE :=
  PadicSections.G.Mv.frameExistence_of_hypotheses (curvesInThetaJacobian_aux_1 h_Th_Jh h_Mv_De h_Th_Gv h_Zk_JG h_Mv_Km h_Mv_Ktj h_Th_S2 h_Th_Dv h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Kti h_Th_Prd h_Th_Cn h_Zk_H0 h_Zk_Ht h_Th_Xs h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Zk_Pj h_Zk_S5 h_Zk_Mx1 h_Th_Ps h_Th_Pv h_Th_Ac h_Th_Xt h_Th_J8L h_Th_JR h_Mv_Kta h_Mv_Ktg) h_Mv_Au0 h_Mv_De h_Mv_Kth h_Mv_InducedJacobianMapProperty h_Mv_Sw0 h_Mv_Ktd h_Mv_Ktb h_Mv_Ktf h_Mv_Kta h_Mv_Ktc (t_Mv_thetaPullbackAlongNeg h_Mv_Kta h_Mv_Ktb h_Mv_Ktd h_Mv_Ktf) h_Mv_Zf h_Zk_PuE (t_Mv_PuP h_Zk_PuE) t_Mv_Ex2 (t_Mv_Mp0 h_Th_J8 h_Th_JR) h_Th_Gv h_Mv_TowerPairFirstStep h_Mv_TowerPairSecondStep t_Mv_towerPairFourthStep (zkh_of_hypotheses h_V_CurveBasicProperties h_Mv_GnB h_Mv_MdE h_Th_Jac h_Th_Jh h_Mv_De h_Th_Gv h_Zk_JG h_Mv_Km h_Mv_Ktj h_Th_S2 h_Th_Dv h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Kti h_Th_Prd h_Th_Pv h_Th_C0 h_Mv_Ktd h_Th_J8 h_Th_JR h_Mv_Mk h_Mv_Kta h_Mv_Ktg h_Mv_Kth h_Mv_BI h_Mv_MX h_Th_Cn h_Zk_Mx1 h_Zk_PuE h_Mv_B1) h_Mv_MdE h_Th_Jac h_Mv_Lv0 t_Mv_nonHyperellipticDiagonalPair_GenEx t_Mv_nonHyperellipticDiagonalPair_HGenUp t_Mv_GC h_Mv_BI h_Mv_GnB h_Mv_B3q h_Zk_Hm h_Zk_Mx1 (zarhinThetaJacobians_aux_1 h_Th_Dv h_Th_Cn h_Th_S2) (zarhinThetaJacobians_aux_4 h_Zk_H0 h_Zk_Ht h_Th_Xs h_Th_C0 h_Th_S0a h_Th_S0b h_Th_S0c h_Th_Sp0 h_Th_Dv h_Th_Prd h_Zk_Pj h_Zk_S5 h_Zk_Mx1) h_Zk_JG (zarhinThetaJacobians_aux_8 h_Th_Bx hnormReduction hnormGeneral) (t_Mv_UpJ h_Th_Pv h_Th_LD h_Th_Fl0) (t_Mv_BcK h_Th_C0) t_Mv_algebraicBaseChangeProperty h_Mv_PwE (t_Mv_Gdn h_Mv_No h_Th_S0c h_Th_S1 h_Th_S2 h_Th_S3 h_Th_C0 h_Th_S0d h_Th_Dv h_Th_Cn h_Th_Ps h_Th_Sp0 h_Zk_Ht h_Th_Xs h_Th_S0a h_Zk_Pj h_Zk_Mx1 h_Th_S0b h_Th_Prd h_Zk_S5 h_Zk_H0 h_Zk_Hm h_Mv_Bc h_Th_Qz h_Mv_Dl) h_Mv_T8J h_Mv_CzJ (jacobianHasGeneratingPoints_of_gv_jg h_Th_Gv h_Zk_JG)
theorem t_Mv_NIc (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) (h_Mv_Lv0 : PadicSections.G.Mv.TowerLevelProperty) (h_Mv_TowerPairFirstStep : PadicSections.G.Mv.TowerPairFirstStep) (h_Mv_TowerPairThirdStep : PadicSections.G.Mv.TowerPairThirdStep) : PadicSections.G.Mv.NIc :=
  PadicSections.G.Mv.nIc_of (t_Mv_PuP h_Zk_PuE) h_Mv_Lv0 h_Mv_TowerPairFirstStep h_Mv_TowerPairThirdStep curvesInThetaJacobian_aux_2
theorem t_Mv_castelnuovoDegreeLemmas_MCa (h_V_RiemannRochAlgClosed : PadicSections.V.RiemannRochAlgClosed.{0}) : PadicSections.G.Mv.CastelnuovoDegreeLemmas.MCa :=
  PadicSections.G.Mv.mCa_holds h_V_RiemannRochAlgClosed
theorem t_Mv_curveModelFirstProperty (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) (h_Mv_Lv0 : PadicSections.G.Mv.TowerLevelProperty) (h_Mv_TowerPairFirstStep : PadicSections.G.Mv.TowerPairFirstStep) (h_Mv_TowerPairThirdStep : PadicSections.G.Mv.TowerPairThirdStep) (h_V_RiemannRochAlgClosed : PadicSections.V.RiemannRochAlgClosed.{0}) : PadicSections.G.Mv.CurveModelFirstProperty :=
  PadicSections.G.Mv.curveModelFirstProperty_of_castelnuovo (t_Mv_NIc h_Zk_PuE h_Mv_Lv0 h_Mv_TowerPairFirstStep h_Mv_TowerPairThirdStep) h_Mv_Lv0 h_Mv_TowerPairFirstStep (t_Mv_PuP h_Zk_PuE) curvesInThetaJacobian_aux_2 (t_Mv_castelnuovoDegreeLemmas_MCa h_V_RiemannRochAlgClosed)
theorem t_Mv_Dn0 (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Cf : PadicSections.G.ThetaVarieties.CurveWithFormSecondClause) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) : PadicSections.G.Mv.CurveFormAuxiliaryA :=
  PadicSections.G.Mv.curveFormAuxiliaryA_of_derivation h_Th_Ra h_Th_Pv h_Th_Cf h_Mv_De h_Mv_De2
theorem t_Mv_Ka0 (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) : PadicSections.G.Mv.KodairaSpencerStatement :=
  PadicSections.G.Mv.kodairaSpencerStatement_of_residue_of_cartier h_Mv_De2 h_Mv_Rs h_Mv_Ca0
theorem t_Mv_localEquationExistence₂ : PadicSections.G.Mv.LocalEquationExistence₂ :=
  PadicSections.G.Mv.localEquationExistence₂_of
theorem t_Mv_Rd0 (h_Th_Gn : PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause) : PadicSections.G.Mv.LocalEquationAuxiliaryD :=
  PadicSections.G.Mv.rd0_of h_Th_Gn
theorem t_familyStatements_FamT (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_Jac : PadicSections.G.ThetaVarieties.Jac) (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Mv_Dl : PadicSections.G.Mv.CurveBaseChangeStatement) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Th_J5 : PadicSections.G.ThetaVarieties.J5) (h_Th_J12 : PadicSections.G.ThetaVarieties.JacobianTwelfthClause) (h_Th_Pc : PadicSections.G.ThetaVarieties.GaloisActionFirstClause) : PadicSections.G.FamilyStatements.ExistsEffectiveDivisorFamily :=
  PadicSections.G.PointFamilyExistence.torsionFamily_holds (thetaVarieties_aux_of_norm hnormReduction hnormGeneral) h_Th_Sp0 h_Th_JR h_Th_J8 h_Th_J8L h_Th_Jac h_Th_Jh h_Th_S0a h_Mv_Dl h_Th_Ac h_Th_Pv h_Mv_De h_Mv_Rs h_Th_J5 h_Th_J12 h_Th_Pc
theorem t_familyStatements_FamJ (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) : PadicSections.G.FamilyStatements.CanonicalMultipleRationalOnForm :=
  PadicSections.G.CanonicalClassOverForm.jacobianFamily_of h_Th_Ra h_Mv_De h_Mv_De2 h_Th_Pv
theorem family_rp_of_hypotheses (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Mv_Cd : PadicSections.G.Mv.CurveDerivationStatementB) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) : PadicSections.G.FamilyStatements.PDivisionFieldPowerBound :=
  PadicSections.G.PointFamilyExistence.pDivisionFieldPowerBound_holds h_Mv_De h_Th_Ra h_Mv_Cd h_Th_LD h_Th_Pv h_Mv_De2 h_Mv_Ca0 h_Mv_Rs
theorem t_rationalPointsOfForm_Pts (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Cf : PadicSections.G.ThetaVarieties.CurveWithFormSecondClause) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_Jac : PadicSections.G.ThetaVarieties.Jac) (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Mv_Dl : PadicSections.G.Mv.CurveBaseChangeStatement) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Th_J5 : PadicSections.G.ThetaVarieties.J5) (h_Th_J12 : PadicSections.G.ThetaVarieties.JacobianTwelfthClause) (h_Th_Pc : PadicSections.G.ThetaVarieties.GaloisActionFirstClause) (h_Mv_Cd : PadicSections.G.Mv.CurveDerivationStatementB) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Th_Gn : PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause) : PadicSections.G.RationalPointsOfForm.Pts :=
  PadicSections.G.PointsFromFamily.pts_of (t_Mv_Dn0 h_Th_Ra h_Th_Pv h_Th_Cf h_Mv_De h_Mv_De2) (t_familyStatements_FamT hnormReduction hnormGeneral h_Th_Sp0 h_Th_JR h_Th_J8 h_Th_J8L h_Th_Jac h_Th_Jh h_Th_S0a h_Mv_Dl h_Th_Ac h_Th_Pv h_Mv_De h_Mv_Rs h_Th_J5 h_Th_J12 h_Th_Pc) (t_familyStatements_FamJ h_Th_Ra h_Mv_De h_Mv_De2 h_Th_Pv) (family_rp_of_hypotheses h_Mv_De h_Th_Ra h_Mv_Cd h_Th_LD h_Th_Pv h_Mv_De2 h_Mv_Ca0 h_Mv_Rs) h_Th_J5 h_Th_Ac h_Th_Ra h_Th_Pv h_Th_Gn t_Mv_localEquationExistence₂ (t_Mv_Rd0 h_Th_Gn)
theorem generatorsFromValues_ga_of_jp_gv_pv (h_Th_Jp : PadicSections.G.ThetaVarieties.RationalSpanStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) : PadicSections.G.GeneratorsFromValues.OnePointPoleFunctionsGenerate :=
  PadicSections.G.GeneratorsFromPoints.ga h_Th_Jp h_Th_Gv h_Th_Pv
theorem generatorsFromValues_gb_holds : PadicSections.G.GeneratorsFromValues.OnePointPoleStatement :=
  PadicSections.G.EvaluationBasis.gb
theorem t_generatorsFromValues_GC (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Cf : PadicSections.G.ThetaVarieties.CurveWithFormSecondClause) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Th_Jp : PadicSections.G.ThetaVarieties.RationalSpanStatement) : PadicSections.G.GeneratorsFromValues.RiemannRochSpaceSpannedBySubfield :=
  PadicSections.G.RiemannRochSpaceRational.gc_of (t_Mv_Dn0 h_Th_Ra h_Th_Pv h_Th_Cf h_Mv_De h_Mv_De2) h_Th_Jp h_Th_Pv h_Th_Cf
theorem t_rationalPointsOfForm_Gens (h_Th_Jp : PadicSections.G.ThetaVarieties.RationalSpanStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_Cf : PadicSections.G.ThetaVarieties.CurveWithFormSecondClause) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) : PadicSections.G.RationalPointsOfForm.Gens :=
  PadicSections.G.GeneratorsFromValues.gens_of (generatorsFromValues_ga_of_jp_gv_pv h_Th_Jp h_Th_Gv h_Th_Pv) generatorsFromValues_gb_holds (t_generatorsFromValues_GC h_Th_Ra h_Th_Pv h_Th_Cf h_Mv_De h_Mv_De2 h_Th_Jp)
theorem curvesInThetaJacobian_aux_9 (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Cf : PadicSections.G.ThetaVarieties.CurveWithFormSecondClause) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_Jac : PadicSections.G.ThetaVarieties.Jac) (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Mv_Dl : PadicSections.G.Mv.CurveBaseChangeStatement) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Th_J5 : PadicSections.G.ThetaVarieties.J5) (h_Th_J12 : PadicSections.G.ThetaVarieties.JacobianTwelfthClause) (h_Th_Pc : PadicSections.G.ThetaVarieties.GaloisActionFirstClause) (h_Mv_Cd : PadicSections.G.Mv.CurveDerivationStatementB) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Th_Gn : PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause) (h_Th_Jp : PadicSections.G.ThetaVarieties.RationalSpanStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) : PadicSections.G.Mv.CurveFormAuxiliaryB :=
  PadicSections.G.RationalPointsOfForm.ue_of_pts_gens (t_rationalPointsOfForm_Pts h_Th_Ra h_Th_Pv h_Th_Cf h_Mv_De h_Mv_De2 hnormReduction hnormGeneral h_Th_Sp0 h_Th_JR h_Th_J8 h_Th_J8L h_Th_Jac h_Th_Jh h_Th_S0a h_Mv_Dl h_Th_Ac h_Mv_Rs h_Th_J5 h_Th_J12 h_Th_Pc h_Mv_Cd h_Th_LD h_Mv_Ca0 h_Th_Gn) (t_rationalPointsOfForm_Gens h_Th_Jp h_Th_Gv h_Th_Pv h_Th_Ra h_Th_Cf h_Mv_De h_Mv_De2)
theorem t_Mv_TwP : PadicSections.G.Mv.TwP :=
  PadicSections.G.Properties₂.frobeniusTwistProperties_holds
theorem t_Mv_Unt (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Cf : PadicSections.G.ThetaVarieties.CurveWithFormSecondClause) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_KsE : PadicSections.G.Mv.KsE) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_Jac : PadicSections.G.ThetaVarieties.Jac) (h_Th_Jh : PadicSections.G.ThetaVarieties.PlaceDivisorSeventhStatement) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Mv_Dl : PadicSections.G.Mv.CurveBaseChangeStatement) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Th_J5 : PadicSections.G.ThetaVarieties.J5) (h_Th_J12 : PadicSections.G.ThetaVarieties.JacobianTwelfthClause) (h_Th_Pc : PadicSections.G.ThetaVarieties.GaloisActionFirstClause) (h_Mv_Cd : PadicSections.G.Mv.CurveDerivationStatementB) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Th_Gn : PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause) (h_Th_Jp : PadicSections.G.ThetaVarieties.RationalSpanStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) : PadicSections.G.Mv.Unt :=
  PadicSections.G.Mv.frobeniusUntwist_of (t_Mv_Dn0 h_Th_Ra h_Th_Pv h_Th_Cf h_Mv_De h_Mv_De2) h_Mv_KsE h_Mv_Rs (curvesInThetaJacobian_aux_9 h_Th_Ra h_Th_Pv h_Th_Cf h_Mv_De h_Mv_De2 hnormReduction hnormGeneral h_Th_Sp0 h_Th_JR h_Th_J8 h_Th_J8L h_Th_Jac h_Th_Jh h_Th_S0a h_Mv_Dl h_Th_Ac h_Mv_Rs h_Th_J5 h_Th_J12 h_Th_Pc h_Mv_Cd h_Th_LD h_Mv_Ca0 h_Th_Gn h_Th_Jp h_Th_Gv) t_Mv_TwP h_Mv_De h_Mv_De2 (t_Mv_Ka0 h_Mv_De2 h_Mv_Rs h_Mv_Ca0) h_Th_Gn h_Th_LD
theorem t_Mv_MoB : PadicSections.G.Mv.MoB :=
  PadicSections.G.Mv.moB_holds
theorem t_Mv_FmE (h_Th_Bx : PadicSections.G.ThetaVarieties.FunctionFieldBaseExtension) (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) (h_Th_Fl0 : PadicSections.G.ThetaVarieties.CurveWithFormSixthStatement) (h_Mv_GnB : PadicSections.G.Mv.GnB) : PadicSections.G.Mv.FmE :=
  PadicSections.G.Mv.FormExistence.curveForm_existence_of_curveMapExistence (zarhinThetaJacobians_aux_8 h_Th_Bx hnormReduction hnormGeneral) t_Mv_Ex2 (t_Mv_UpJ h_Th_Pv h_Th_LD h_Th_Fl0) h_Mv_GnB
theorem t_Mv_universalDomainExists : PadicSections.G.Mv.UniversalDomainExists :=
  PadicSections.G.Mv.universalDomainExists_holds
theorem t_Mv_MoU (h_V_CurveBasicProperties : PadicSections.V.CurveBasicProperties.{0}) (h_Mv_AuF : PadicSections.G.Mv.AuF) (h_Mv_MdE : PadicSections.G.Mv.MdE) (h_Mv_GnB : PadicSections.G.Mv.GnB) (h_Th_Jac : PadicSections.G.ThetaVarieties.Jac) : PadicSections.G.Mv.MoU :=
  PadicSections.G.Mv.nonIsotrivial_ascent_of_riemannHurwitz curvesInThetaJacobian_aux_2 h_V_CurveBasicProperties h_Mv_AuF t_Mv_universalDomainExists h_Mv_MdE h_Mv_GnB h_Th_Jac t_Mv_Ex2
theorem t_Mv_LpE : PadicSections.G.Mv.LpE :=
  PadicSections.G.Mv.lpE_of
theorem t_frobeniusPowerStatements_TwQ : PadicSections.G.FrobeniusPowerStatements.TwQ :=
  PadicSections.G.FrobeniusTwistModel.inclusion_isTwist_of_curveMapExistence t_Mv_Ex2
theorem t_frobeniusExponentFrame_MorQ2 (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) : PadicSections.G.FrobeniusExponentFrame.FrobeniusPowerModelMapUpToPowExists :=
  PadicSections.G.PointFieldPower.frobeniusPowerModelMapUpToPowExists_of_hypotheses (t_Mv_Mp0 h_Th_J8 h_Th_JR) t_Mv_TwP h_Th_JR h_Th_Xt h_Th_Gv h_Th_Pv h_Th_Ac h_Th_C0
theorem frobeniusExponentFrame_of_j8_jr (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) : PadicSections.G.FrobeniusExponentFrame.PowerFrameMapProperty :=
  PadicSections.G.GenericPointUnderFrobenius.i1Q2_of_twP_mp0 t_Mv_TwP (t_Mv_Mp0 h_Th_J8 h_Th_JR)
theorem t_frobeniusExponentFrame_AcD2 (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) : PadicSections.G.FrobeniusExponentFrame.FrobeniusPowerFrameAutomorphismClause :=
  PadicSections.G.RestrictionBijective₂.frobeniusPowerFrameAutomorphismClause_of_hypotheses t_Mv_Ex2 (t_Mv_Mp0 h_Th_J8 h_Th_JR) t_Mv_TwP
theorem t_pullbackClassMultiple_KcN (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) : PadicSections.G.PullbackClassMultiple.KcN :=
  PadicSections.G.PullbackClassMultiple.thetaPullback_multiples_of_hypotheses h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktd h_Mv_Ktf
theorem t_frobeniusExponentFrame_LcD2 (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Kth : PadicSections.G.Mv.Kth) (h_Mv_B2 : PadicSections.G.Mv.B2) (h_Mv_B3q : PadicSections.G.Mv.B3') (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) (h_Mv_Lv0 : PadicSections.G.Mv.TowerLevelProperty) : PadicSections.G.FrobeniusExponentFrame.FrobeniusPowerFrameLevelClause :=
  PadicSections.G.PullbackClassExistence.frobeniusPowerFrameLevelClause_of_hypotheses h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Kth h_Mv_B2 h_Mv_B3q (t_pullbackClassMultiple_KcN h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktd h_Mv_Ktf) (t_Mv_Mp0 h_Th_J8 h_Th_JR) h_Zk_PuE (t_Mv_PuP h_Zk_PuE) h_Mv_Lv0
theorem t_Mv_FrD (h_Mv_MdE : PadicSections.G.Mv.MdE) (h_Mv_GnB : PadicSections.G.Mv.GnB) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Kth : PadicSections.G.Mv.Kth) (h_Mv_B2 : PadicSections.G.Mv.B2) (h_Mv_B3q : PadicSections.G.Mv.B3') (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) (h_Mv_Lv0 : PadicSections.G.Mv.TowerLevelProperty) : PadicSections.G.Mv.LevelFrameSecondProperty :=
  PadicSections.G.Mv.levelFrameSecondProperty_of_clauses h_Mv_MdE t_Mv_Ex2 h_Mv_GnB t_frobeniusPowerStatements_TwQ (t_frobeniusExponentFrame_MorQ2 h_Th_J8 h_Th_JR h_Th_Xt h_Th_Gv h_Th_Pv h_Th_Ac h_Th_C0) (frobeniusExponentFrame_of_j8_jr h_Th_J8 h_Th_JR) (t_frobeniusExponentFrame_AcD2 h_Th_J8 h_Th_JR) (t_frobeniusExponentFrame_LcD2 h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_Kth h_Mv_B2 h_Mv_B3q h_Mv_Ktd h_Th_J8 h_Th_JR h_Zk_PuE h_Mv_Lv0)
theorem t_Mv_FmD : PadicSections.G.Mv.CurveFormOfPairProperty :=
  PadicSections.G.Mv.InverseFrobeniusTwist.curveFormOfPairProperty_holds
theorem t_Mv_KsU (h_Mv_KsE : PadicSections.G.Mv.KsE) : PadicSections.G.Mv.KodairaSpencerUniqueness :=
  PadicSections.G.Mv.kodairaSpencerUniqueness_of_hypothesis h_Mv_KsE
theorem curvesInThetaJacobian_aux_10 : PadicSections.G.Mv.InfiniteFibreProperty :=
  PadicSections.G.Mv.infiniteFibreProperty_holds
theorem t_Mv_Y1 (h_Mv_Pp : PadicSections.G.Mv.MultiplicationByIntegerProperty) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) : PadicSections.G.Mv.Y1 :=
  PadicSections.G.Mv.y1_of curvesInThetaJacobian_aux_10 h_Mv_Pp h_Mv_De
theorem t_jacobianSpecializationKillsParameters (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_Cr : PadicSections.G.ThetaVarieties.PlaceDivisorNinthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Mv_Pp : PadicSections.G.Mv.MultiplicationByIntegerProperty) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) : PadicSections.G.JacobianSpecializationKillsParameters :=
  PadicSections.G.jacobianSpecializationKillsParameters_of_premises h_Th_JR h_Th_J8 h_Th_J8L h_Th_Cr h_Th_Sp0 h_Mv_Pp h_Th_Gv
theorem t_tensorTaylorMap (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) : PadicSections.G.TensorTaylorMap :=
  PadicSections.G.exists_taylorMap_genericValueRing h_Th_Gv h_Th_LD
theorem curvesInThetaJacobian_aux_11 (h_Th_Av : PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_J6 : PadicSections.G.ThetaVarieties.J6) (h_Th_J5 : PadicSections.G.ThetaVarieties.J5) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_Cr : PadicSections.G.ThetaVarieties.PlaceDivisorNinthStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Mv_Pp : PadicSections.G.Mv.MultiplicationByIntegerProperty) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) : PadicSections.G.Mv.NoExactFormProperty :=
  PadicSections.G.ry_of_jacobianSpecialization_of_tensorTaylorMap h_Th_Av h_Th_Ra h_Th_J6 h_Th_J5 h_Th_Pv h_Mv_Rs h_Th_JR h_Th_Cr h_Th_Gv h_Th_J8 h_Th_Sp0 (t_jacobianSpecializationKillsParameters h_Th_JR h_Th_J8 h_Th_J8L h_Th_Cr h_Th_Sp0 h_Mv_Pp h_Th_Gv) (t_tensorTaylorMap h_Th_Gv h_Th_LD)
theorem existsModelCopy_of_hypotheses (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) : PadicSections.G.ModelCopyAndTwist.ExistsModelCopy :=
  PadicSections.G.ModelCopyExistence.modelOfIrreducibleSub_of (thetaVarieties_aux_of_norm hnormReduction hnormGeneral) h_Th_Sp0 h_Th_JR h_Th_J8 h_Th_J8L
theorem t_modelCopyAndTwist_TwM : PadicSections.G.ModelCopyAndTwist.TwM :=
  PadicSections.G.TwistModelExistence.frobeniusTwistModel_holds
theorem t_Mv_TwE (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) : PadicSections.G.Mv.FrobeniusTwistExistence :=
  PadicSections.G.ExistenceFromParts.frobenius_twist_existence_of_parts (existsModelCopy_of_hypotheses hnormReduction hnormGeneral h_Th_Sp0 h_Th_JR h_Th_J8 h_Th_J8L) t_modelCopyAndTwist_TwM
theorem t_Mv_TwC (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) : PadicSections.G.Mv.TwistedCurveStatement :=
  PadicSections.G.Compatibility₃.frobenius_twist_compatibility (thetaVarieties_aux_of_norm hnormReduction hnormGeneral) h_Th_Sp0 h_Th_JR h_Th_J8 h_Th_J8L
theorem t_Mv_Cst (h_Mv_KsE : PadicSections.G.Mv.KsE) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) : PadicSections.G.Mv.Cst :=
  PadicSections.G.ConstantModelAssembly.cst_of h_Mv_KsE (t_Mv_Ka0 h_Mv_De2 h_Mv_Rs h_Mv_Ca0)
theorem t_Mv_Kd0 (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) : PadicSections.G.Mv.CoverDifferentialsFirstProperty :=
  PadicSections.G.Mv.coverDifferentialsFirstProperty_of_derivation h_Mv_De h_Mv_De2 (t_Mv_Mp0 h_Th_J8 h_Th_JR)
theorem t_Mv_Kd1 (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) : PadicSections.G.Mv.CoverDifferentialsSecondProperty :=
  PadicSections.G.Mv.coverDifferentialsSecondProperty_of_cartier h_Mv_De2 h_Mv_Ca0 (t_Mv_Mp0 h_Th_J8 h_Th_JR)
theorem t_Mv_LeR : PadicSections.G.Mv.LocalEquationAuxiliaryC :=
  PadicSections.G.RiemannRochReduction.riemannRochReduction_holds
theorem t_Mv_formMapCommutesWithCartier (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) : PadicSections.G.Mv.FormMapCommutesWithCartier :=
  PadicSections.G.Mv.formMapCommutesWithCartier_of (t_Mv_Ka0 h_Mv_De2 h_Mv_Rs h_Mv_Ca0) t_Mv_localEquationExistence₂ h_Mv_Rs
theorem t_Mv_cartierCompatibilityAdeles (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) : PadicSections.G.Mv.CartierCompatibilityAdeles :=
  PadicSections.G.Mv.pairingAdjoint_cartier_compatible_of_premises t_Mv_LeR h_Mv_De2 h_Mv_Ca0
theorem t_Mv_SrE (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) : PadicSections.G.Mv.SrE :=
  PadicSections.G.Mv.cartierCompatibility_of_forms_of_adeles (t_Mv_formMapCommutesWithCartier h_Mv_De2 h_Mv_Rs h_Mv_Ca0) (t_Mv_cartierCompatibilityAdeles h_Mv_De2 h_Mv_Ca0)
theorem t_Mv_Av0 (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) : PadicSections.G.Mv.LocalEquationProperties :=
  PadicSections.G.Mv.localEquationProperties_of h_Mv_De2 h_Mv_Ca0 h_Mv_Rs
theorem t_Mv_SrA (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_R2 : PadicSections.G.Mv.R2) : PadicSections.G.Mv.SrA :=
  PadicSections.G.Mv.differentialsAlongCorrespondence_of_localEquations (t_Mv_Ka0 h_Mv_De2 h_Mv_Rs h_Mv_Ca0) (t_Mv_Av0 h_Mv_De2 h_Mv_Ca0 h_Mv_Rs) h_Mv_De2 t_Mv_LeR h_Mv_R2
theorem curvesInThetaJacobian_aux_12 (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) : PadicSections.G.Mv.LocalEquationAuxiliaryA :=
  PadicSections.G.Mv.vx_of_de2_ca0_rs_ra h_Mv_De2 h_Mv_Ca0 h_Mv_Rs h_Th_Ra
theorem t_Mv_SrB (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) : PadicSections.G.Mv.SrB :=
  PadicSections.G.Mv.adeleCorrespondence_of_localEquations t_Mv_LeR h_Mv_Rs (curvesInThetaJacobian_aux_12 h_Mv_De2 h_Mv_Ca0 h_Mv_Rs h_Th_Ra)
theorem t_Mv_SrD (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) : PadicSections.G.Mv.SrD :=
  PadicSections.G.Mv.correspondenceAdditivity_of_localEquations (t_Mv_Ka0 h_Mv_De2 h_Mv_Rs h_Mv_Ca0) (t_Mv_Av0 h_Mv_De2 h_Mv_Ca0 h_Mv_Rs) t_Mv_LeR h_Mv_Rs
theorem t_Mv_SrG (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_R2 : PadicSections.G.Mv.R2) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) : PadicSections.G.Mv.SrG :=
  PadicSections.G.Mv.correspondenceEquivariance_of_existence (t_Mv_SrA h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2) (t_Mv_SrB h_Mv_Rs h_Mv_De2 h_Mv_Ca0 h_Th_Ra)
theorem t_Mv_localEquationTermAdditivity : PadicSections.G.Mv.LocalEquationTermAdditivity :=
  PadicSections.G.Mv.localEquationTermAdditivity_of
theorem curvesInThetaJacobian_aux_13 (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) : PadicSections.G.Mv.LocalEquationAuxiliaryB :=
  PadicSections.G.DerivationDescentMain.derivation_extension_of_parts (t_Mv_Ka0 h_Mv_De2 h_Mv_Rs h_Mv_Ca0) h_Mv_Rs
theorem t_Mv_regularLiftValueMem (h_Mv_R2 : PadicSections.G.Mv.R2) : PadicSections.G.Mv.RegularLiftValueMem :=
  PadicSections.G.Mv.averageOfRegularLift_of_additivity_leR_r2 t_Mv_localEquationTermAdditivity t_Mv_LeR h_Mv_R2
theorem t_Mv_integralGenericValues (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) : PadicSections.G.Mv.IntegralGenericValues :=
  PadicSections.G.Mv.integralGenericValues_of_xt_jr_j8L h_Th_Xt h_Th_JR h_Th_J8L
theorem curvesInThetaJacobian_aux_14 (h_Mv_R2 : PadicSections.G.Mv.R2) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) : PadicSections.G.Mv.DerivationReductionStep :=
  PadicSections.G.Mv.ar_of_averageOfRegularLift_integralGenericValues (t_Mv_regularLiftValueMem h_Mv_R2) (t_Mv_integralGenericValues h_Th_Xt h_Th_JR h_Th_J8L)
theorem t_Mv_Chw (h_Mv_R2 : PadicSections.G.Mv.R2) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) : PadicSections.G.Mv.Chw :=
  PadicSections.G.Mv.chow_rigidity_of_derivation_reduction (curvesInThetaJacobian_aux_14 h_Mv_R2 h_Th_Xt h_Th_JR h_Th_J8L) (t_Mv_Av0 h_Mv_De2 h_Mv_Ca0 h_Mv_Rs) (t_Mv_Ka0 h_Mv_De2 h_Mv_Rs h_Mv_Ca0) (curvesInThetaJacobian_aux_13 h_Mv_De2 h_Mv_Rs h_Mv_Ca0) t_Mv_LeR h_Mv_R2 h_Mv_De2 h_Mv_Rs h_Mv_De
theorem t_Mv_SrP (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) : PadicSections.G.Mv.SrP :=
  PadicSections.G.Mv.residuePairingSpecialization_of_localEquation t_Mv_LeR h_Mv_De2 h_Mv_Ca0
theorem curvesInThetaJacobian_aux_15 (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_R2 : PadicSections.G.Mv.R2) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) : PadicSections.G.Mv.RepartitionIdentity :=
  PadicSections.G.Mv.hz_of_ka0_srP_ar_av0_leR_r2_rs_de2 (t_Mv_Ka0 h_Mv_De2 h_Mv_Rs h_Mv_Ca0) (t_Mv_SrP h_Mv_De2 h_Mv_Ca0) (curvesInThetaJacobian_aux_14 h_Mv_R2 h_Th_Xt h_Th_JR h_Th_J8L) (t_Mv_Av0 h_Mv_De2 h_Mv_Ca0 h_Mv_Rs) t_Mv_LeR h_Mv_R2 h_Mv_Rs h_Mv_De2
theorem t_Mv_correspondenceFormsEquivariance (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_R2 : PadicSections.G.Mv.R2) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Mv_Au0 : PadicSections.G.Mv.CurveAutomorphismProperties) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) : PadicSections.G.Mv.CorrespondenceFormsEquivariance :=
  PadicSections.G.Mv.correspondenceForms_equivariance (t_Mv_SrA h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2) (t_Mv_SrB h_Mv_Rs h_Mv_De2 h_Mv_Ca0 h_Th_Ra) (t_Mv_SrD h_Mv_De2 h_Mv_Rs h_Mv_Ca0) (t_Mv_SrG h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2 h_Th_Ra) h_Mv_Au0 h_Th_Xt h_Th_Ra
theorem t_Mv_correspondenceFormsCharacterPart (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_R2 : PadicSections.G.Mv.R2) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Mv_Au0 : PadicSections.G.Mv.CurveAutomorphismProperties) : PadicSections.G.Mv.CorrespondenceFormsCharacterPart :=
  PadicSections.G.Mv.correspondenceForms_characterPart (t_Mv_SrA h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2) (t_Mv_SrB h_Mv_Rs h_Mv_De2 h_Mv_Ca0 h_Th_Ra) (t_Mv_SrD h_Mv_De2 h_Mv_Rs h_Mv_Ca0) (t_Mv_SrG h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2 h_Th_Ra) h_Mv_Au0 h_Th_Ra
theorem t_Mv_existsReductionToInfinity (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) : PadicSections.G.Mv.ExistsReductionToInfinity :=
  PadicSections.G.Mv.exists_reduction_to_infinity h_Th_Xt h_Th_JR h_Th_J8 h_Th_J8L h_Th_Sp0 h_Th_Pv
theorem t_Mv_reductionsAgreeOnDivisors (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) : PadicSections.G.Mv.ReductionsAgreeOnDivisors :=
  PadicSections.G.Mv.reductionsAgreeOnDivisors_of_reducedBasis h_Th_J8L h_Th_Pv
theorem t_Mv_divisorDifferenceReducesPrincipal (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) : PadicSections.G.Mv.DivisorDifferenceReducesPrincipal :=
  PadicSections.G.Mv.divisorDifferenceReducesPrincipal_of_agree h_Th_J8 h_Th_Ra (t_Mv_existsReductionToInfinity h_Th_Xt h_Th_JR h_Th_J8 h_Th_J8L h_Th_Sp0 h_Th_Pv) (t_Mv_reductionsAgreeOnDivisors h_Th_J8L h_Th_Pv)
theorem t_Mv_correspondenceFormsPairing (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_R2 : PadicSections.G.Mv.R2) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) : PadicSections.G.Mv.CorrespondenceFormsPairing :=
  PadicSections.G.Mv.correspondenceForms_pairing_of_reduction (t_Mv_SrA h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2) (t_Mv_SrB h_Mv_Rs h_Mv_De2 h_Mv_Ca0 h_Th_Ra) (t_Mv_SrD h_Mv_De2 h_Mv_Rs h_Mv_Ca0) h_Th_Ra (t_Mv_Chw h_Mv_R2 h_Th_Xt h_Th_JR h_Th_J8L h_Mv_De2 h_Mv_Ca0 h_Mv_Rs h_Mv_De) (curvesInThetaJacobian_aux_15 h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2 h_Th_Xt h_Th_JR h_Th_J8L) (t_Mv_divisorDifferenceReducesPrincipal h_Th_J8 h_Th_Ra h_Th_Xt h_Th_JR h_Th_J8L h_Th_Sp0 h_Th_Pv)
theorem curvesInThetaJacobian_aux_16 (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_R2 : PadicSections.G.Mv.R2) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Mv_Au0 : PadicSections.G.Mv.CurveAutomorphismProperties) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) : PadicSections.G.Mv.PP :=
  PadicSections.G.Mv.divisorSpecialization_of_forms_pairing (t_Mv_SrE h_Mv_De2 h_Mv_Rs h_Mv_Ca0) (t_Mv_correspondenceFormsEquivariance h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2 h_Th_Ra h_Mv_Au0 h_Th_Xt) (t_Mv_correspondenceFormsCharacterPart h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2 h_Th_Ra h_Mv_Au0) (t_Mv_correspondenceFormsPairing h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2 h_Th_Ra h_Th_Xt h_Th_JR h_Th_J8L h_Mv_De h_Th_J8 h_Th_Sp0 h_Th_Pv)
theorem t_Mv_Noc (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) : PadicSections.G.Mv.Noc :=
  PadicSections.G.LocusTranscendenceDegree.locus_trdeg_of_hypotheses h_Th_S0a h_Th_S0b h_Th_S0c h_Th_S0d h_Th_Ps h_Th_Sp0 h_Th_C0
theorem t_Mv_Nod (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) : PadicSections.G.Mv.Nod :=
  PadicSections.G.ConjugatePoints.conjugate_points_statement_of_parts h_Th_S0a h_Th_S0b h_Th_S0c h_Th_S0d h_Th_Ps h_Th_Sp0 h_Th_Xs
theorem t_Mv_FMo (h_Mv_Sp4 : PadicSections.G.Mv.BicanonicalAuxiliaryB) (h_Mv_Pp : PadicSections.G.Mv.MultiplicationByIntegerProperty) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_OrY : PadicSections.G.Mv.OrY) (h_Th_Av : PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_J6 : PadicSections.G.ThetaVarieties.J6) (h_Th_J5 : PadicSections.G.ThetaVarieties.J5) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_Cr : PadicSections.G.ThetaVarieties.PlaceDivisorNinthStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) (h_Mv_Rd1 : PadicSections.G.Mv.CurvePairFirstProperty) (h_Mv_Pair0 : PadicSections.G.Mv.Pair0) (hnormReduction : PadicSections.G.FunctionFieldLFunctionRoots₂.ConstantReductionExists₂) (hnormGeneral : PadicSections.G.FunctionFieldLFunctionRoots₂.GenericConstantReduction) (h_Mv_KsE : PadicSections.G.Mv.KsE) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_Kd2 : PadicSections.G.Mv.CoverDifferentialsThirdProperty) (h_Mv_CurveDifferentialProperty : PadicSections.G.Mv.CurveDifferentialProperty) (h_Mv_R2 : PadicSections.G.Mv.R2) (h_Mv_Au0 : PadicSections.G.Mv.CurveAutomorphismProperties) (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Ktj : PadicSections.G.Mv.Ktj) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) : PadicSections.G.Mv.FMo :=
  PadicSections.G.Mv.fMo_of h_Mv_Sp4 (t_Mv_Y1 h_Mv_Pp h_Mv_De) h_Mv_OrY (curvesInThetaJacobian_aux_11 h_Th_Av h_Th_Ra h_Th_J6 h_Th_J5 h_Th_Pv h_Mv_Rs h_Th_JR h_Th_Cr h_Th_Gv h_Th_J8 h_Th_Sp0 h_Th_J8L h_Mv_Pp h_Th_LD) h_Mv_Rd1 h_Mv_Pair0 (t_Mv_TwE hnormReduction hnormGeneral h_Th_Sp0 h_Th_JR h_Th_J8 h_Th_J8L) (t_Mv_TwC hnormReduction hnormGeneral h_Th_Sp0 h_Th_JR h_Th_J8 h_Th_J8L) t_Mv_TwP (t_Mv_Cst h_Mv_KsE h_Mv_De2 h_Mv_Rs h_Mv_Ca0) (t_Mv_Kd0 h_Mv_De h_Mv_De2 h_Th_J8 h_Th_JR) (t_Mv_Kd1 h_Mv_De2 h_Mv_Ca0 h_Th_J8 h_Th_JR) h_Mv_Kd2 h_Mv_KsE h_Mv_CurveDifferentialProperty (t_Mv_SrA h_Mv_De2 h_Mv_Rs h_Mv_Ca0 h_Mv_R2) (t_Mv_SrB h_Mv_Rs h_Mv_De2 h_Mv_Ca0 h_Th_Ra) (t_Mv_Mp0 h_Th_J8 h_Th_JR) h_Mv_De h_Mv_Au0 h_Mv_Ca0 h_Mv_Kta h_Mv_Ktb h_Mv_Ktd h_Mv_Ktf h_Mv_Ktj (t_Mv_Noc h_Th_S0a h_Th_S0b h_Th_S0c h_Th_S0d h_Th_Ps h_Th_Sp0 h_Th_C0) (t_Mv_Nod h_Th_S0a h_Th_S0b h_Th_S0c h_Th_S0d h_Th_Ps h_Th_Sp0 h_Th_Xs) h_Th_Ra h_Th_J5
theorem curvesInThetaJacobian_aux_17 : PadicSections.G.Mv.PadicModuleTowerStatement :=
  PadicSections.G.TransversalSumsMain.transversal_sum_statement_holds
theorem valuation_extension_holds : PadicSections.G.FieldMapExtensionStatement.Ext :=
  PadicSections.G.FractionFieldExtension.ext_holds
theorem t_Mv_curveModelSecondProperty (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) (h_Mv_Lv0 : PadicSections.G.Mv.TowerLevelProperty) (h_Mv_TowerPairFirstStep : PadicSections.G.Mv.TowerPairFirstStep) (h_Mv_TowerPairThirdStep : PadicSections.G.Mv.TowerPairThirdStep) (h_Mv_BI : PadicSections.G.Mv.TateMapOnPicard) (h_Mv_B2 : PadicSections.G.Mv.B2) (h_Mv_B3q : PadicSections.G.Mv.B3') (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Kth : PadicSections.G.Mv.Kth) (h_Mv_TowerPairSecondStep : PadicSections.G.Mv.TowerPairSecondStep) (h_Mv_Eq1 : PadicSections.G.Mv.TowerPairAuxiliary) (h_V_RiemannRochAlgClosed : PadicSections.V.RiemannRochAlgClosed.{0}) (h_Mv_Au0 : PadicSections.G.Mv.CurveAutomorphismProperties) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_Gn : PadicSections.G.ThetaVarieties.PlaceDivisorTowerClause) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Pc : PadicSections.G.ThetaVarieties.GaloisActionFirstClause) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_Cf : PadicSections.G.ThetaVarieties.CurveWithFormSecondClause) (h_Th_Ac : PadicSections.G.ThetaVarieties.PlaceDivisorThirdStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) : PadicSections.G.Mv.CurveModelSecondProperty :=
  PadicSections.G.Mv.NoInvolutionMain.curveModelSecondProperty_of (t_Mv_NIc h_Zk_PuE h_Mv_Lv0 h_Mv_TowerPairFirstStep h_Mv_TowerPairThirdStep) h_Mv_BI h_Mv_B2 h_Mv_B3q h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktd h_Mv_Ktf h_Mv_Kth h_Mv_TowerPairFirstStep h_Mv_TowerPairSecondStep (t_Mv_PuP h_Zk_PuE) h_Mv_Eq1 (t_Mv_curveModelFirstProperty h_Zk_PuE h_Mv_Lv0 h_Mv_TowerPairFirstStep h_Mv_TowerPairThirdStep h_V_RiemannRochAlgClosed) h_Mv_Lv0 h_Mv_Au0 h_Mv_De h_Th_Gv h_Th_C0 h_Th_Gn h_Th_Pv h_Th_Pc h_Th_Xt h_Th_JR h_Th_Cf valuation_extension_holds h_Th_Ac h_Mv_De2
theorem t_Mv_ramanujanPartCartierDecomposition (h_Mv_Au0 : PadicSections.G.Mv.CurveAutomorphismProperties) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) : PadicSections.G.Mv.RamanujanPartCartierDecomposition :=
  PadicSections.G.Mv.ramanujanPartCartierDecomposition_of h_Mv_Au0 h_Mv_Ca0
theorem t_Mv_FR4 (h_Mv_Lv0 : PadicSections.G.Mv.TowerLevelProperty) (h_Mv_Au0 : PadicSections.G.Mv.CurveAutomorphismProperties) (h_Mv_InducedJacobianMapProperty : PadicSections.G.Mv.InducedJacobianMapProperty) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Kth : PadicSections.G.Mv.Kth) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_Xt : PadicSections.G.ThetaVarieties.PlaceDivisorEleventhStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Mv_Op : PadicSections.G.Mv.AlgebraicBaseChangeAuxiliaryA) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_MdE : PadicSections.G.Mv.MdE) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Mv_B1 : PadicSections.G.Mv.B1) (h_Mv_BI : PadicSections.G.Mv.TateMapOnPicard) (h_Mv_MX : PadicSections.G.Mv.MX) (h_Mv_TowerPairFirstStep : PadicSections.G.Mv.TowerPairFirstStep) (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) : PadicSections.G.Mv.LevelFrameFirstProperty :=
  PadicSections.G.Mv.levelFrameFirstProperty_of h_Mv_Lv0 h_Mv_Au0 h_Mv_InducedJacobianMapProperty h_Mv_De h_Mv_De2 h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktd h_Mv_Ktf h_Mv_Kth (t_Mv_thetaPullbackAlongNeg h_Mv_Kta h_Mv_Ktb h_Mv_Ktd h_Mv_Ktf) h_Th_Pv h_Th_Gv h_Th_Xt h_Th_JR h_Mv_Op (t_Mv_ramanujanPartCartierDecomposition h_Mv_Au0 h_Mv_Ca0) h_Mv_MdE (t_Mv_Kd0 h_Mv_De h_Mv_De2 h_Th_J8 h_Th_JR) (t_Mv_Kd1 h_Mv_De2 h_Mv_Ca0 h_Th_J8 h_Th_JR) h_Mv_Ca0 h_Mv_B1 t_Mv_Ex2 (t_Mv_Mp0 h_Th_J8 h_Th_JR) h_Mv_BI h_Mv_MX h_Mv_TowerPairFirstStep (t_Mv_PuP h_Zk_PuE) curvesInThetaJacobian_aux_2
theorem t_Mv_NHz (h_Mv_Lg : PadicSections.G.Mv.CurveDerivationStatementA) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Mv_Mk : PadicSections.G.Mv.AlgebraicBaseChangeAuxiliaryB) : PadicSections.G.Mv.NHz :=
  PadicSections.G.Mv.nHz_of h_Mv_Lg h_Mv_Rs h_Mv_Mk
theorem t_twistFrameStatements_I1T (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) : PadicSections.G.TwistFrameStatements.I1T :=
  PadicSections.G.ValuationLtOneComap.twist_genericInjectivity_of_hypotheses t_Mv_TwP (t_Mv_Mp0 h_Th_J8 h_Th_JR)
theorem t_twistFrameStatements_AcU (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) : PadicSections.G.TwistFrameStatements.AcU :=
  PadicSections.G.ActionCondition.twist_actionCondition_of_hypotheses t_Mv_Ex2 (t_Mv_Mp0 h_Th_J8 h_Th_JR)
theorem pullbackDivisorExists_of_hypotheses (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_B3q : PadicSections.G.Mv.B3') : PadicSections.G.KummerTwistStatements.PullbackDivisorExists :=
  PadicSections.G.PullbackDivisorExistence.pullbackDivisorExists_of h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_B3q
theorem kummer_twist_frobenius_relation (h_Mv_Kth : PadicSections.G.Mv.Kth) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_B2 : PadicSections.G.Mv.B2) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) : PadicSections.G.KummerTwistStatements.FrobRel :=
  PadicSections.G.FrobeniusPullbackRelation.frobRel_of h_Mv_Kth h_Mv_Ktb h_Mv_B2 (t_Mv_Mp0 h_Th_J8 h_Th_JR)
theorem t_kummerTwistStatements_PuT (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) : PadicSections.G.KummerTwistStatements.PuT :=
  PadicSections.G.PullbackTransport.pullback_twist_of_hypotheses h_Zk_PuE (t_Mv_PuP h_Zk_PuE)
theorem t_kummerTwistStatements_KuT : PadicSections.G.KummerTwistStatements.KuT :=
  PadicSections.G.KummerTwistTransport.kummerClass_twist_holds
theorem t_kummerTwistStatements_KuP : PadicSections.G.KummerTwistStatements.KuP :=
  PadicSections.G.KummerTwistTransport.kuP_of
theorem t_twistFrameStatements_LcU (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_B3q : PadicSections.G.Mv.B3') (h_Mv_Kth : PadicSections.G.Mv.Kth) (h_Mv_B2 : PadicSections.G.Mv.B2) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) (h_Mv_Lv0 : PadicSections.G.Mv.TowerLevelProperty) : PadicSections.G.TwistFrameStatements.LcU :=
  PadicSections.G.TwistLevelCondition.twist_levelCondition_of_hypotheses (pullbackDivisorExists_of_hypotheses h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_B3q) (kummer_twist_frobenius_relation h_Mv_Kth h_Mv_Ktb h_Mv_B2 h_Th_J8 h_Th_JR) (t_kummerTwistStatements_PuT h_Zk_PuE) t_kummerTwistStatements_KuT t_kummerTwistStatements_KuP h_Mv_Lv0
theorem t_Mv_FrU (h_Mv_MdE : PadicSections.G.Mv.MdE) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Mv_GnB : PadicSections.G.Mv.GnB) (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktc : PadicSections.G.Mv.Ktc) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_B3q : PadicSections.G.Mv.B3') (h_Mv_Kth : PadicSections.G.Mv.Kth) (h_Mv_B2 : PadicSections.G.Mv.B2) (h_Zk_PuE : PadicSections.G.ZarhinThetaJacobians.PuE) (h_Mv_Lv0 : PadicSections.G.Mv.TowerLevelProperty) : PadicSections.G.Mv.FrU :=
  PadicSections.G.Mv.frameFrobeniusTwist_of_clauses h_Mv_MdE t_Mv_Ex2 (t_Mv_Mp0 h_Th_J8 h_Th_JR) h_Mv_GnB (t_twistFrameStatements_I1T h_Th_J8 h_Th_JR) (t_twistFrameStatements_AcU h_Th_J8 h_Th_JR) (t_twistFrameStatements_LcU h_Mv_Kta h_Mv_Ktb h_Mv_Ktc h_Mv_Ktf h_Mv_B3q h_Mv_Kth h_Mv_B2 h_Th_J8 h_Th_JR h_Zk_PuE h_Mv_Lv0)
theorem t_Mv_Tri : PadicSections.G.Mv.Tri :=
  PadicSections.G.TrisecantLemmaMain.tri_of
theorem curvesInThetaJacobian_aux_18 (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) : PadicSections.G.Mv.LinearDescentOfScalar :=
  PadicSections.G.Mv.linearDescentOfScalar_of_linear_descent h_Th_LD
theorem curvesInThetaJacobian_aux_19 (h_Mv_Cd : PadicSections.G.Mv.CurveDerivationStatementB) (h_Mv_Au0 : PadicSections.G.Mv.CurveAutomorphismProperties) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Mv_Ft : PadicSections.G.Mv.FiniteDimensionalCharPStatement) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Th_Av : PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement) : PadicSections.G.Mv.CurveAutomorphismStatement :=
  PadicSections.G.Mv.dlog_rational_of_cartier h_Mv_Cd h_Mv_Au0 (t_Mv_SrP h_Mv_De2 h_Mv_Ca0) h_Mv_Rs (curvesInThetaJacobian_aux_12 h_Mv_De2 h_Mv_Ca0 h_Mv_Rs h_Th_Ra) h_Mv_Ft (curvesInThetaJacobian_aux_18 h_Th_LD) h_Th_Pv h_Mv_Ca0 h_Mv_De2 h_Th_LD h_Th_Av
theorem t_Mv_FPr (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_Kd2 : PadicSections.G.Mv.CoverDifferentialsThirdProperty) (h_Mv_KsE : PadicSections.G.Mv.KsE) (h_Mv_PPk : PadicSections.G.Mv.PPk) (h_Mv_Kta : PadicSections.G.Mv.Kta) (h_Mv_Ktb : PadicSections.G.Mv.Ktb) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Mv_Ktf : PadicSections.G.Mv.Ktf) (h_Mv_Ktj : PadicSections.G.Mv.Ktj) (h_Th_S0a : PadicSections.G.ThetaVarieties.S0a) (h_Th_S0b : PadicSections.G.ThetaVarieties.S0b) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_S0d : PadicSections.G.ThetaVarieties.S0d) (h_Th_Ps : PadicSections.G.ThetaVarieties.ThetaFunctionFourthStatement) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) (h_Th_Xs : PadicSections.G.ThetaVarieties.PlaceDivisorTenthStatement) (h_Mv_Au0 : PadicSections.G.Mv.CurveAutomorphismProperties) (h_Mv_Rd1 : PadicSections.G.Mv.CurvePairFirstProperty) (h_Th_Av : PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_J6 : PadicSections.G.ThetaVarieties.J6) (h_Th_J5 : PadicSections.G.ThetaVarieties.J5) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Th_Cr : PadicSections.G.ThetaVarieties.PlaceDivisorNinthStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Mv_Pp : PadicSections.G.Mv.MultiplicationByIntegerProperty) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) : PadicSections.G.Mv.FPr :=
  PadicSections.G.Mv.fPr_of (t_Mv_Kd0 h_Mv_De h_Mv_De2 h_Th_J8 h_Th_JR) (t_Mv_Kd1 h_Mv_De2 h_Mv_Ca0 h_Th_J8 h_Th_JR) h_Mv_Kd2 h_Mv_KsE h_Mv_PPk h_Mv_Kta h_Mv_Ktb h_Mv_Ktd h_Mv_Ktf h_Mv_Ktj (t_Mv_Noc h_Th_S0a h_Th_S0b h_Th_S0c h_Th_S0d h_Th_Ps h_Th_Sp0 h_Th_C0) (t_Mv_Nod h_Th_S0a h_Th_S0b h_Th_S0c h_Th_S0d h_Th_Ps h_Th_Sp0 h_Th_Xs) h_Mv_Au0 h_Mv_Ca0 h_Mv_Rd1 (curvesInThetaJacobian_aux_11 h_Th_Av h_Th_Ra h_Th_J6 h_Th_J5 h_Th_Pv h_Mv_Rs h_Th_JR h_Th_Cr h_Th_Gv h_Th_J8 h_Th_Sp0 h_Th_J8L h_Mv_Pp h_Th_LD)
theorem t_Mv_Lin3 : PadicSections.G.Mv.Lin3 :=
  PadicSections.G.Mv.lin3_of
theorem t_Mv_E6 (h_Mv_Fr2 : PadicSections.G.Mv.AlgebraicBaseChangeAuxiliaryC) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) : PadicSections.G.Mv.E6 :=
  PadicSections.G.Mv.sumMapFibres_of_premises h_Mv_Fr2 h_Mv_De
theorem t_Mv_ThE (h_Mv_St5 : PadicSections.G.Mv.BicanonicalAuxiliaryD) (h_Mv_Fr2 : PadicSections.G.Mv.AlgebraicBaseChangeAuxiliaryC) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) : PadicSections.G.Mv.ThE :=
  PadicSections.G.Mv.thE_of h_Mv_St5 (t_Mv_E6 h_Mv_Fr2 h_Mv_De)
theorem t_Mv_DpE (h_Th_Av : PadicSections.G.ThetaVarieties.PlaceDivisorSixthStatement) (h_Th_Ra : PadicSections.G.ThetaVarieties.PlaceDivisorFifthStatement) (h_Th_J6 : PadicSections.G.ThetaVarieties.J6) (h_Th_J5 : PadicSections.G.ThetaVarieties.J5) (h_Th_Pv : PadicSections.G.ThetaVarieties.PlaceDivisorSecondStatement) (h_Mv_Rs : PadicSections.G.Mv.ResidueStatement) (h_Th_JR : PadicSections.G.ThetaVarieties.CurveWithFormFifthStatement) (h_Th_Cr : PadicSections.G.ThetaVarieties.PlaceDivisorNinthStatement) (h_Th_Gv : PadicSections.G.ThetaVarieties.GenericValuesStatement) (h_Th_J8 : PadicSections.G.ThetaVarieties.J8) (h_Th_Sp0 : PadicSections.G.ThetaVarieties.RingHomExtendsToSpecialization) (h_Th_J8L : PadicSections.G.ThetaVarieties.J8L) (h_Mv_Pp : PadicSections.G.Mv.MultiplicationByIntegerProperty) (h_Th_LD : PadicSections.G.ThetaVarieties.PlaceDivisorFirstStatement) (h_Mv_Rd1 : PadicSections.G.Mv.CurvePairFirstProperty) (h_Mv_CzJ : PadicSections.G.Mv.CzJ) (h_Mv_Lv0 : PadicSections.G.Mv.TowerLevelProperty) (h_Mv_De2 : PadicSections.G.Mv.DerivationStatementTwo) (h_Mv_Ca0 : PadicSections.G.Mv.CartierOperatorStatement) (h_Mv_B1 : PadicSections.G.Mv.B1) (h_Mv_B2 : PadicSections.G.Mv.B2) (h_Mv_B3 : PadicSections.G.Mv.B3) (h_Mv_MdE : PadicSections.G.Mv.MdE) (h_Mv_De : PadicSections.G.Mv.DerivationStatement) (h_Th_Jac : PadicSections.G.ThetaVarieties.Jac) (h_Mv_Ktd : PadicSections.G.Mv.Ktd) (h_Mv_Ktj : PadicSections.G.Mv.Ktj) (h_Th_Cn : PadicSections.G.ThetaVarieties.ThetaFunctionFifthStatement) (h_Th_S0c : PadicSections.G.ThetaVarieties.S0c) (h_Th_C0 : PadicSections.G.ThetaVarieties.C0) : PadicSections.G.Mv.DpE :=
  PadicSections.G.Mv.dpE_of (curvesInThetaJacobian_aux_11 h_Th_Av h_Th_Ra h_Th_J6 h_Th_J5 h_Th_Pv h_Mv_Rs h_Th_JR h_Th_Cr h_Th_Gv h_Th_J8 h_Th_Sp0 h_Th_J8L h_Mv_Pp h_Th_LD) h_Mv_Rd1 h_Mv_CzJ h_Mv_Lv0 t_Mv_Ex2 h_Mv_De2 h_Mv_Ca0 h_Mv_B1 h_Mv_B2 h_Mv_B3 h_Mv_MdE h_Mv_De h_Th_Jac h_Mv_Ktd h_Mv_Ktj h_Th_Cn h_Th_S0c h_Th_C0

theorem holds : PadicSections.G.AssembledHypothesisBundle.P where
  functionFieldHypothesisA := functionFieldBaseChange_holds₂
  functionFieldHypothesisB := lFunctionRoots_aux_one
  functionFieldHypothesisC := lFunctionRoots_aux_two
  functionFieldHypothesisD := lFunctionRoots_aux_of_norm
  thetaVarietyHypothesisA := thetaVarieties_aux_of_norm
  f_Mv_Ex2 := t_Mv_Ex2
  f_Mv_TwT := t_Mv_TwT
  zarhinThetaHypothesisA := zarhinThetaJacobians_aux_1
  zarhinThetaHypothesisB := zarhinThetaJacobians_aux_2
  zarhinThetaHypothesisC := zarhinThetaJacobians_aux_3
  zarhinThetaHypothesisD := primeExponentGaloisCohomology_holds
  f_Th_Rk2 := t_Th_Rk2
  zarhinThetaHypothesisE := zarhinThetaJacobians_aux_4
  f_Mv_SwH := t_Mv_SwH
  curveInJacobianHypothesisA := curvesInThetaJacobian_aux_1
  f_Mv_PuP := t_Mv_PuP
  f_Mv_Mp0 := t_Mv_Mp0
  bundledHypothesisOne := t_Mv_towerPairFourthStep
  curveInJacobianHypothesisB := curvesInThetaJacobian_aux_2
  curveInJacobianHypothesisC := curvesInThetaJacobian_aux_3
  zarhinThetaHypothesisF := latticeNeighbourCongruence_holds
  zarhinThetaHypothesisG := zarhinThetaJacobians_aux_5
  zarhinThetaHypothesisH := zarhinThetaJacobians_aux_6
  zarhinThetaHypothesisI := zarhinThetaJacobians_aux_7
  bundledImplicationOne := zkh_of_hypotheses
  zarhinThetaHypothesisJ := zarhinThetaJacobians_aux_8
  f_Mv_UpJ := t_Mv_UpJ
  f_Mv_BcK := t_Mv_BcK
  bundledHypothesisTwo := t_Mv_algebraicBaseChangeProperty
  zarhinThetaHypothesisK := zarhinThetaJacobians_aux_9
  zarhinThetaHypothesisL := zarhinThetaJacobians_aux_10
  zarhinThetaHypothesisM := zarhinThetaJacobians_aux_11
  equivariantPointedMapAdditive₂ := equivariantPointedMapAdditive_of_thetaVarieties
  zarhinThetaHypothesisN := zarhinThetaJacobians_aux_12
  zarhinThetaHypothesisO := hilbertFormsSmallSlope_of_hypotheses
  zarhinThetaHypothesisP := zarhinThetaJacobians_aux_13
  thetaVarietyHypothesisB := thetaVarieties_aux_one
  f_Th_Tk2 := t_Th_Tk2
  zarhinThetaHypothesisQ := zarhinThetaJacobians_aux_14
  zarhinThetaHypothesisR := zarhinThetaJacobians_aux_15
  f_Mv_Id0 := t_Mv_Id0
  curveInJacobianHypothesisD := curvesInThetaJacobian_aux_4
  curveInJacobianHypothesisE := curvesInThetaJacobian_aux_5
  zarhinThetaHypothesisS := zarhinThetaJacobians_aux_16
  zarhinThetaHypothesisT := zarhinThetaJacobians_aux_17
  zarhinThetaHypothesisU := zarhinThetaJacobians_aux_18
  thetaVarietyHypothesisC := compatibleSystemConstruction_holds
  curveInJacobianHypothesisF := curvesInThetaJacobian_aux_6
  f_Mv_Fx0 := t_Mv_Fx0
  curveInJacobianHypothesisG := curvesInThetaJacobian_aux_7
  curveInJacobianHypothesisH := curvesInThetaJacobian_aux_8
  f_Mv_Gdn := t_Mv_Gdn
  f_Mv_FrE := t_Mv_FrE
  bundledImplicationTwo := t_Mv_curveModelFirstProperty
  f_Mv_Dn0 := t_Mv_Dn0
  f_Mv_Ka0 := t_Mv_Ka0
  bundledHypothesisThree := t_Mv_localEquationExistence₂
  f_Mv_Rd0 := t_Mv_Rd0
  curveInJacobianHypothesisI := curvesInThetaJacobian_aux_9
  f_Mv_TwP := t_Mv_TwP
  f_Mv_Unt := t_Mv_Unt
  f_Mv_MoB := t_Mv_MoB
  f_Mv_FmE := t_Mv_FmE
  f_Mv_MoU := t_Mv_MoU
  f_Mv_LpE := t_Mv_LpE
  f_Mv_FrD := t_Mv_FrD
  f_Mv_FmD := t_Mv_FmD
  f_Mv_KsU := t_Mv_KsU
  curveInJacobianHypothesisJ := curvesInThetaJacobian_aux_10
  f_Mv_Y1 := t_Mv_Y1
  curveInJacobianHypothesisK := curvesInThetaJacobian_aux_11
  f_Mv_TwE := t_Mv_TwE
  f_Mv_TwC := t_Mv_TwC
  f_Mv_Cst := t_Mv_Cst
  f_Mv_Kd0 := t_Mv_Kd0
  f_Mv_Kd1 := t_Mv_Kd1
  f_Mv_LeR := t_Mv_LeR
  f_Mv_SrE := t_Mv_SrE
  f_Mv_Av0 := t_Mv_Av0
  f_Mv_SrA := t_Mv_SrA
  curveInJacobianHypothesisL := curvesInThetaJacobian_aux_12
  f_Mv_SrB := t_Mv_SrB
  f_Mv_SrD := t_Mv_SrD
  f_Mv_SrG := t_Mv_SrG
  bundledHypothesisFour := t_Mv_localEquationTermAdditivity
  curveInJacobianHypothesisM := curvesInThetaJacobian_aux_13
  f_Mv_Chw := t_Mv_Chw
  f_Mv_SrP := t_Mv_SrP
  curveInJacobianHypothesisN := curvesInThetaJacobian_aux_15
  curveInJacobianHypothesisO := curvesInThetaJacobian_aux_16
  f_Mv_Noc := t_Mv_Noc
  f_Mv_Nod := t_Mv_Nod
  f_Mv_FMo := t_Mv_FMo
  curveInJacobianHypothesisP := curvesInThetaJacobian_aux_17
  bundledImplicationThree := t_Mv_curveModelSecondProperty
  f_Mv_FR4 := t_Mv_FR4
  f_Mv_NHz := t_Mv_NHz
  f_Mv_FrU := t_Mv_FrU
  f_Mv_Tri := t_Mv_Tri
  curveInJacobianHypothesisQ := curvesInThetaJacobian_aux_19
  f_Mv_FPr := t_Mv_FPr
  f_Mv_Lin3 := t_Mv_Lin3
  f_Mv_E6 := t_Mv_E6
  f_Mv_ThE := t_Mv_ThE
  f_Mv_DpE := t_Mv_DpE

end PadicSections.G.ImplicationsPart07
