import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.DegreeClasses
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.EigenspaceTrace
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LocalGroups
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.Twist
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.Relation
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.HoweTypes
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.SupportPart01
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Basic
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LocalCharacters
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.SupportPart02
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.SupportPart04
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Degrees
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.Eigenvalues
import Gln.AnabelianGeometry.Foundations.Combinatorics.SubmoduleMobius.SubspaceSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.SupportPart05
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.Points
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.NilpotentCase
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.CharacterOfNorm
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.LinearFormExtension
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.PolynomialEvaluation
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.ArtinHasse
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.Homomorphism
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.Rationality
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.AffineRingBasis
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.PoleBound
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.KernelAsModuleSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwoLegs
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.AdelesAndModules
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.KernelSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.ColengthOne
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.CongruenceGroup
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.PolynomialFamilies
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.ExtensionCoordinates
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.Index
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.Products
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.ConstantTermRelation
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.WeightedSumRelation
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.RiemannRoch
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.HoweIntertwining
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.Orthogonality
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.WeightData
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.FiniteFieldCriterion
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Closure
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.RestrictionOfSystems
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.Part01
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Lifting
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics

theorem baseChangeImplications_five_of_twist : B2.FiniteCuspDataOfLevel → B2.CuspFormTwistsAndAdjoints → Lo.ZMu → B2.G1 → B2.LocalZetaHeckeIdentity → SpectralSideImplications := fun c t z g y =>
  ⟨fun s a r e f h => spectralDegreeClasses_of_premises (kb_of_e0_he e h) s a r e f h,
    fun s d e h => ⟨spectralEigenspaceTrace_of_premises (localGroups_of_constantExtension e) (kb_of_e0_he e h) c t s d e h, spectralTwist_of_premises (kb_of_e0_he e h) t s d e h⟩, heckeRelation_of_constantTerm_of_weightedSum, howeTypes_of_howe,
    fun s i => cuspidalTypes_of_premises (spectralSupport_first_of_premises s constant_extension_holds (localGroups_of_constantExtension constant_extension_holds) (localWeightCharacters_of_premises constant_extension_holds (localGroups_of_constantExtension constant_extension_holds))) (spectralSupport_second_of_howe i)
      (selfTwistCoprimeDegree_of_premises t i constantExtension_degrees_holds (hecke_properties_of_premises z subspace_moebius_sum_holds g y) (spectralSupport_second_of_howe i)) (eigenformTypeRealization_of_howe i)⟩
theorem baseChange_statement_of_premise : FunctionFieldLFunctionRoots.WeilDifferentialExists → FreeVariableSumImplications := fun w =>
  ⟨constantExtensionPoints_of_premises, fun a k e p => localWeightNilpotent_of_characterOfNorm e (localGroups_of_constantExtension e) (localWeightCharacterOfNorm_of_premises k (linearFormExtension_of_premises k e p) p localWeightPolynomialEvaluation_holds (localWeight_of_artinHasse a) localWeightHomomorphism_holds), localWeightRationality_of_premises, affineRingBasis_of_constantExtension, pole_bound_of_constantExtension,
    fun g r e f b h p n => kernelAsModuleSum_of_premises e w f b h (spectralTwoLegs_of_premises e b h) n (adelesAndModules_of_constantExtension e)
      (kernelSum_of_colengthOne e b h (spectralTwoLegs_of_premises e b h) p (adelesAndModules_of_constantExtension e) (moduleHeckeComparison_of_adelesAndModules e (adelesAndModules_of_constantExtension e))) (moduleCountFormula_of_riemannRochDualLattice e g r (adelesAndModules_of_constantExtension e)),
    fun h k e f p a r => polynomialFamilies_of_premises e f p k (linearFormExtension_of_premises k e p) (extensionCoordinates_of_hermiteNormalForm h e a (linearFormExtension_of_premises k e p)) (moduleIndexDegree_of_constantExtension e f) r, changeOfValueField_of_premises⟩
theorem baseChange_conclusion_holds : PadicSections.G.FunctionFieldLanglands.B2.HeckeRelationImplications :=
  ⟨hecke_properties_of_premises, heckeConstantTermRelation_of_premises, heckeWeightedSumRelation_of_premises, riemannRochDualLattice_of_riemannRoch, howe_intertwining_of_premises, orthogonality_of_rankinSelberg_of_premises, exists_weightData_of_premises⟩
theorem sumClosureImplications_holds : SumClosureImplications :=
  ⟨finiteFieldCriterion_of_premises, rationalPointSumClosure_of_premise, fun a b c => ⟨restrictionOfSystems_of_reciprocity a b c, spectralSide_lemma_of_reciprocity a b c⟩, base_change_of_components⟩
theorem normCharacterImplications_of_twist : B2.CuspFormTwistsAndAdjoints → NormCharacterImplications := fun t =>
  ⟨localWeight_of_artinHasse, localWeightCharacterOfNorm_of_premises, localWeightNilpotent_of_characterOfNorm, spectralSupport_first_of_premises, fun i => ⟨spectralSupport_second_of_howe i, eigenformTypeRealization_of_howe i, selfTwistCoprimeDegree_of_premises t i⟩, cuspidalTypes_of_premises,
    fun e => ⟨adelesAndModules_of_constantExtension e, moduleHeckeComparison_of_adelesAndModules e, kernelSum_of_colengthOne e, moduleCountFormula_of_riemannRochDualLattice e, kernelAsModuleSum_of_premises e⟩⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
