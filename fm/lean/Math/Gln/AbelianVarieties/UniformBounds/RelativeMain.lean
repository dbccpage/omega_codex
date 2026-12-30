import Gln.AbelianVarieties.UniformBounds.Part02
import Gln.ZilberPink.SiegelEffective.Assembly.UniformBound
import Gln.ZilberPink.Siegel.ThetaHeightExplicit.JacobiReduction
import Gln.AbelianVarieties.UniformBounds.Endomorphisms.Adjoint
import Gln.AbelianVarieties.UniformBounds.MumfordTate.SmallAdmissibleAlgebra
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.IntegerMatrixBox
import Gln.AbelianVarieties.UniformBounds.Isogenies.Basic
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.ReducedBasisGenerators
import Gln.AbelianVarieties.UniformBounds.MumfordTate.Algebra
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.NumericalBounds
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Projection
import Gln.AbelianVarieties.UniformBounds.MumfordTate.TraceRelations
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Smallness
import Gln.AbelianVarieties.UniformBounds.Periods.CoherentResidues
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.BlockSumDegree
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.OrbitDensity
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.CountLevelChange
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Part01
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Part03
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Part04
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.RationalElementDensity
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.ConjugatesBoundDegree
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Degrees
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Dimension
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.SliceEmbedding
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Defect
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.LevelBound
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Fibres
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.DensityFromUniform
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.OptimalDefectZero
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.OptimalOrbitPoints
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.NonOptimalPoint
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.GaloisOptimalPoints
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.GeneralPoint
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Isf
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Isg
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.IsolatedPoints
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.LeastSpecialSubvariety
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.MovingFibres
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.NumericalBounds.Part01
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.NumericalBounds.Part02
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.OptimalInProduct
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.IsogeniesHeckeOrbits
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.SliceClosedSets
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.QuotientOverPoint
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.RealSpans
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.BlockSumLieAlgebras
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.SmallMatrixSpan
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.CongruenceGroup
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.SpecialPointFibres
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.BoundedOptimalSubvarieties
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.Lemmas
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.WeaklySpecialFibres

set_option autoImplicit false
namespace AndrePinkZannierTheory
section
open SiegelZilberPink SiegelEffective SiegelZilberPinkAssembly SiegelEffective.EffectiveBoundCorollaries
private theorem uB : U.FibrePowerBlockStatement := U.FibrePowerBlockStatement.blk (rational_symplectic_action_properties_of_open ⟨⟩)
private theorem uG : U.GenericTupleIndependence := U.GenericTupleIndependence.gen_of fx uB
private theorem levelStatement_holds : U.LevelChangeOfLocus := U.LevelChangeOfLocus.of fx (size_lemma_7 ⟨⟩) (siegelSpace_lemma_12 ⟨⟩) (siegelSpace_lemma_15 ⟨⟩) (norm_of_open ⟨⟩) U.LevelRatioIntegrality.holds
private theorem cutStatement_holds : U.FibrePowerCutStatement := U.FibrePowerCutStatement.cut_of (commutativeAlgebra_lemma_1 ⟨⟩) (commutativeAlgebra_lemma_2 ⟨⟩) (commutativeAlgebra_lemma_4 ⟨⟩) (mod_of_open ⟨⟩)
private theorem uKEY : U.KEY := U.KEY.key_of fx (weaklySpecialAlgebraicity_of_open ⟨⟩) uB (U.FibrePowerLieAlgebraProjection.up_of (lieAlgebra_lemma_4 ⟨⟩) (lieAlgebra_lemma_7 ⟨⟩) (lieAlgebra_lemma_9 ⟨⟩) (specialDomainsAdmissible_of_open ⟨⟩) uB)
  (U.SingleFactorSupport.low_of fx (lieAlgebra_lemma_4 ⟨⟩) (weaklySpecialAlgebraicity_of_open ⟨⟩) uB) uG cutStatement_holds
private theorem relative_first_ingredient : U.GenericTupleParameters := U.GenericTupleParameters.par_of fx uB uG U.FibrePowerGrowthStatement.gr U.LevelRatioIntegrality.holds
private theorem descentStatement_holds : U.FibrePowerRelationDescent := U.FibrePowerRelationDescent.of fx (size_lemma_7 ⟨⟩) (siegelSpace_lemma_12 ⟨⟩) (siegelSpace_lemma_15 ⟨⟩) (norm_of_open ⟨⟩) U.FibrePowerGrowthStatement.gr U.LevelRatioIntegrality.holds levelStatement_holds
private theorem relative_second_ingredient : U.ConeIdealTreeStatement := U.ConeIdealTreeStatement.coneIdealTreeStatement_holds J.mem_iff_quarterCondition fx
private theorem frameAndPassageToGroup_holds : U.FrameAndPassageToGroup := U.theta_level_count_of fx J.mem_iff_quarterCondition good_holds effectiveProjectorSizeBound_holds pkg thetaConstantsClass_holds rest.cnt (MumfordTateComplexityBound.effectiveEstimate_of J.frame3 lemNn)
  (rest.eqn (thetaRelationsFinitelyGenerated_of_open ⟨⟩) rest.cut) J.htn (MumfordTateComplexityBound.effective_complexity_bound_of_frame J.frame3)
end
private theorem numericalBounds_holds₂ : AbelianUniformBounds.NumericalBounds₂ := AbelianUniformBounds.P.num
private theorem adjointStatement_holds : AbelianUniformBounds.AdjointClosureOfEndomorphisms := AbelianUniformBounds.P.adj AbelianUniformBounds.P.zh
private theorem complexityDegreeBound_holds₂ : AbelianUniformBounds.ComplexityDegreeBound₂ := AbelianUniformBounds.P.auxiliaryClaim numericalBounds_holds₂
private theorem mumfordTateSmallSpan_holds : AbelianUniformBounds.MumfordTateSmallSpan := AbelianUniformBounds.P.mumfordTateSpan AbelianUniformBounds.P.rel numericalBounds_holds₂
private theorem homProjectionBound_holds : AbelianUniformBounds.HomProjectionBound := AbelianUniformBounds.P.prj adjointStatement_holds numericalBounds_holds₂
private theorem smallness_holds : AbelianUniformBounds.SmallHomomorphismSpan := AbelianUniformBounds.P.sml (AbelianUniformBounds.P.is1 AbelianUniformBounds.P.zh) adjointStatement_holds AbelianUniformBounds.P.small_generators_reduced_basis
private theorem genericity_holds : AbelianUniformBounds.InjectiveElementOfSpan := AbelianUniformBounds.P.gen
theorem xRS : RealSpanCharacterisation := P.rs
theorem orbitStatement_holds : IsogenyOrbitPairs := P.orb xRS (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩)
theorem moving_fibres_holds : FibreSymplecticTranslation := P.fibreSymplecticTranslation_holds (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩)
theorem lie_algebra_block_sum_holds : BlockSumLieSlices := P.slc xRS (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩)
theorem fibreStatement_holds : FibreLieAlgebra := P.fib xRS (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩)
theorem secondProjectionDimension_holds : SecondProjectionDimension := P.dmn (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_5 ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_7 ⟨⟩) (SiegelZilberPinkAssembly.specialDomainsAdmissible_of_open ⟨⟩)
theorem leastSpecialSubvariety_holds : LeastSpecialSubvariety := P.leastSpecialSubvariety_of_weaklySpecialAlgebraicity moving_fibres_holds lie_algebra_block_sum_holds fibreStatement_holds secondProjectionDimension_holds (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) (SiegelZilberPinkAssembly.weaklySpecialAlgebraicity_of_open ⟨⟩)
theorem fullSymplecticSummand_holds : FullSymplecticSummand := P.fullSymplecticSummand_holds₂ (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩)
theorem embeddingStatement_holds : BlockSumEmbedding := P.emb fullSymplecticSummand_holds (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.theta_properties_at_good_level ⟨⟩) (SiegelZilberPinkAssembly.weaklySpecialAlgebraicity_of_open ⟨⟩)
theorem genericPointSpecialClosure_holds : GenericPointSpecialClosure := P.genericPointSpecialClosure_holds₂ xRS leastSpecialSubvariety_holds embeddingStatement_holds SiegelEffective.fx
theorem passageToQuotient_holds : QuotientPassage := P.quotientPassage_holds moving_fibres_holds leastSpecialSubvariety_holds genericPointSpecialClosure_holds SiegelEffective.fx (SiegelZilberPinkAssembly.finiteOrbitQuotient_of_open ⟨⟩) (SiegelZilberPinkAssembly.weaklySpecialAlgebraicity_of_open ⟨⟩)
theorem fewOptimalAtLevel_holds : FewOptimalAtLevel := P.few uKEY levelStatement_holds relative_first_ingredient descentStatement_holds relative_second_ingredient frameAndPassageToGroup_holds
theorem density_holds : WeaklySpecialDensity := P.den
theorem fibreOrbitDensity_holds : FibreOrbitDensity := P.clo xRS fibreStatement_holds density_holds (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩)
theorem weaklySpecialFibre_holds : WeaklySpecialFibre := P.weaklySpecialFibre_holds₂ xRS fibreStatement_holds (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_5 ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_9 ⟨⟩)
theorem fibreOverSpecialPoint_holds : FibreOverSpecialPoint := P.fibreOverSpecialPoint_holds₂ xRS fibreStatement_holds (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_9 ⟨⟩) (SiegelZilberPinkAssembly.specialDomainsAdmissible_of_open ⟨⟩)
theorem congruenceSubgroupFrame_holds : CongruenceSubgroupFrame := P.snd passageToQuotient_holds fewOptimalAtLevel_holds orbitStatement_holds moving_fibres_holds fibreStatement_holds fibreOrbitDensity_holds weaklySpecialFibre_holds fibreOverSpecialPoint_holds (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_9 ⟨⟩) (SiegelZilberPinkAssembly.specialDomainsAdmissible_of_open ⟨⟩)
theorem degreeScaling_holds : DegreeScaling := P.degreeScaling_holds₂ (SiegelZilberPinkAssembly.theta_properties_at_good_level ⟨⟩)
theorem order_property_holds : SliceOrderCorrespondence := P.ord embeddingStatement_holds
theorem existsOptimalSubvariety_holds : ExistsOptimalSubvariety := P.exo (SiegelZilberPinkAssembly.abstractSpace_lemma_7 ⟨⟩)
theorem optimality_holds : OptimalityTransfer := P.opt leastSpecialSubvariety_holds order_property_holds genericPointSpecialClosure_holds existsOptimalSubvariety_holds SiegelEffective.fx
theorem fewOptimalOfBoundedDegree_holds : FewOptimalOfBoundedDegree := P.fewOptimalOfBoundedDegree_holds₂ fewOptimalAtLevel_holds cutStatement_holds embeddingStatement_holds degreeScaling_holds order_property_holds optimality_holds SiegelEffective.fx
theorem cutChangeOfLevel_holds : LevelChangeOfCuts := P.levelChangeOfCuts_holds passageToQuotient_holds SiegelEffective.U.LevelRatioIntegrality.holds SiegelEffective.fx
theorem ackermannInequalities_holds : AckermannInequalities := P.ackermannInequalities_holds₂
theorem optimal_defect_zero_holds : OptimalDefectZeroBound := P.fr1 existsOptimalSubvariety_holds (SiegelZilberPinkAssembly.abstractSpace_lemma_7 ⟨⟩)
theorem isolatedPointOptimal_holds : IsolatedPointOptimal := P.isl existsOptimalSubvariety_holds
theorem isolatedPointsBound_holds : IsolatedPointsBound := P.fr2 isolatedPointOptimal_holds (SiegelZilberPinkAssembly.abstractSpace_lemma_7 ⟨⟩)
theorem pinkAtFrames_holds : PinkAtFrames := P.fr3 existsOptimalSubvariety_holds (SiegelZilberPinkAssembly.abstractSpace_lemma_7 ⟨⟩)
theorem andrePinkZannierOfUniform_holds : AndrePinkZannierOfUniform := P.fin fewOptimalAtLevel_holds congruenceSubgroupFrame_holds SiegelEffective.fx
theorem optimalGaloisInvariance_holds : OptimalGaloisInvariance := P.gal leastSpecialSubvariety_holds genericPointSpecialClosure_holds existsOptimalSubvariety_holds SiegelEffective.fx (SiegelZilberPinkAssembly.zeroSetTransport_holds ⟨⟩)
theorem optimalPointDegreeBound_holds : OptimalPointDegreeBound := P.dgp optimalGaloisInvariance_holds SiegelEffective.fx
theorem xCX0 : CX0 := P.cx0 complexityDegreeBound_holds₂ mumfordTateSmallSpan_holds numericalBounds_holds₂ (SiegelZilberPink.MumfordTateComplexityBound.g6n SiegelZilberPink.L5_holds SiegelZilberPink.effectiveProjectorSizeBound_holds) (SiegelZilberPinkAssembly.modularForm_lemma_0 ⟨⟩) (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) (SiegelZilberPinkAssembly.specialDomainsAdmissible_of_open ⟨⟩) (SiegelZilberPinkAssembly.transportOfStructure_of_open ⟨⟩)
theorem fibreComplexity_holds : CXF := P.cxf SiegelEffective.fx (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) xCX0
theorem boundedDegree_holds : BDG := P.blockSum_degree_bound
theorem complexityBound_holds : CPX := P.cpx moving_fibres_holds SiegelZilberPink.N.jacobi_reduction_holds (SiegelZilberPink.MumfordTateComplexityBound.g6n SiegelZilberPink.L5_holds SiegelZilberPink.effectiveProjectorSizeBound_holds) (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) (SiegelZilberPinkAssembly.specialDomainsAdmissible_of_open ⟨⟩) (SiegelZilberPinkAssembly.transportOfStructure_of_open ⟨⟩)
theorem numericalInequalities_holds : UniformBoundsDef1 := P.num8
theorem relativeAuxiliaryStatement_holds : SMP := P.small_matrix_span_of_pair lie_algebra_block_sum_holds (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩)
theorem isogenyFiniteness_holds : ISF := P.isf homProjectionBound_holds smallness_holds genericity_holds numericalBounds_holds₂
theorem isogenyBound_holds₂ : ISG := P.isg

theorem words : Words := words_of orbitStatement_holds congruenceSubgroupFrame_holds
theorem uniform : Uniform := uniform_of fewOptimalAtLevel_holds fewOptimalOfBoundedDegree_holds congruenceSubgroupFrame_holds cutChangeOfLevel_holds ackermannInequalities_holds optimal_defect_zero_holds isolatedPointsBound_holds pinkAtFrames_holds
theorem andrePinkZannier : AndrePinkZannier := andrePinkZannierOfUniform_holds uniform
theorem degree : Degree := degree_of fewOptimalAtLevel_holds fewOptimalOfBoundedDegree_holds congruenceSubgroupFrame_holds passageToQuotient_holds isolatedPointOptimal_holds optimalPointDegreeBound_holds ackermannInequalities_holds
theorem complexity : Complexity := complexity_of fewOptimalAtLevel_holds fibreComplexity_holds boundedDegree_holds complexityBound_holds numericalBounds_holds₂ numericalInequalities_holds relativeAuxiliaryStatement_holds
theorem isogeny : Isogeny := isogeny_of fewOptimalAtLevel_holds fibreComplexity_holds boundedDegree_holds complexityBound_holds numericalBounds_holds₂ numericalInequalities_holds isogenyFiniteness_holds isogenyBound_holds₂

end AndrePinkZannierTheory
