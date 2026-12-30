import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Part04
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Part05
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.ConditionalLifting
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.CountAtPoints
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.CountOfTypes
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TrivialCharacter
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.RestrictionOfSystems
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Lifting
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Basic
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwistedFrobenius
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.KernelTrace
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Part04
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Part03
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Irreducibility
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.Part03
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.NormUpToConstant
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.HasseNormPrinciple
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.DefectRelation
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.RationalSums
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.CountAtPoints
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics

theorem baseChangeImplications_seven_of_reciprocity : ProductFormulaTraceTheory.Rec → CuspidalCountImplications := fun rc =>
  ⟨countAtPoints_of_span, countOfTypes_of_cuspidalTypes, spectralSide_trivialCharacter_of_multiplicityOne, restrictionOfSystems_of_reciprocity, fun r p a b => base_change_of_components r p a b (spectralSide_lemma_of_reciprocity constant_extension_holds p (constantExtension_reciprocity_of_productFormula rc))⟩
theorem auxiliaryBaseChangeImplications_holds : AuxiliaryBaseChangeImplications := fun e =>
  ⟨spectralTwistedFrobenius_of_premises e, heckeKernelTrace_of_traceFormula e, fun b w t => ⟨liftedWeights_one_of_traceFormula e b w t, liftedWeights_four_of_traceFormula e b w t⟩, liftedWeights_three_of_traceFormula e, charpoly_irreducible_of_liftedWeights e, normMap_third_lemma_of_premises e, normUpToConstant_of_premises e, hasseNormPrinciple_of_premises e, baseChangeNormThirdClaim_of_hasseNormPrinciple e, localGlobalNormPrinciple_of_premises e,
    untwistedSideTraceAsSum_of_premises e, constantExtensionRationalSums_of_premises e, UrCpCntP_main e⟩
theorem baseChangeImplications_all_holds : FunctionFieldLFunctionRoots.WeilDifferentialExists → LocalSystemEquidistribution.Lan → Lo.Nrm → Lo.ZMu → ProductFormulaTraceTheory.Rec → B2.G1 → B2.LocalZetaHeckeIdentity → B2.FiniteCuspDataOfLevel → B2.CuspFormTwistsAndAdjoints →
    TwistedNormImplications ∧ LocalMatchingImplications ∧ TraceComparisonImplications ∧ LegCountImplications ∧ SpectralSideImplications ∧ FreeVariableSumImplications ∧ CuspidalCountImplications ∧ PadicSections.G.FunctionFieldLanglands.B2.HeckeRelationImplications ∧ DescentImplications ∧ SumClosureImplications ∧ NormCharacterImplications ∧ GeometricSideImplications ∧ AuxiliaryBaseChangeImplications ∧ ExtensionIndependenceImplications :=
  fun w la l z rc g y c t =>
    ⟨baseChangeImplications_one_of_norm la l, baseChangeImplications_two_holds, baseChangeImplications_three_holds, baseChangeImplications_four_holds, baseChangeImplications_five_of_twist c t z g y, baseChange_statement_of_premise w,
      baseChangeImplications_seven_of_reciprocity rc, baseChange_conclusion_holds, baseChangeImplications_nine_holds, sumClosureImplications_holds, normCharacterImplications_of_twist t, geometricSideImplications_holds,
      auxiliaryBaseChangeImplications_holds, extensionIndependenceImplications_holds⟩
theorem baseChangeImplications_conjunction : FunctionFieldLFunctionRoots.WeilDifferentialExists → LocalSystemEquidistribution.Lan → Lo.Nrm → Lo.ZMu → ProductFormulaTraceTheory.Rec → B2.G1 → B2.LocalZetaHeckeIdentity → B2.FiniteCuspDataOfLevel → B2.CuspFormTwistsAndAdjoints →
    TwistedNormImplications ∧ LocalMatchingImplications ∧ TraceComparisonImplications ∧ LegCountImplications ∧ SpectralSideImplications ∧ FreeVariableSumImplications ∧ CuspidalCountImplications ∧ PadicSections.G.FunctionFieldLanglands.B2.HeckeRelationImplications ∧ DescentImplications ∧ SumClosureImplications ∧ NormCharacterImplications ∧ GeometricSideImplications ∧ AuxiliaryBaseChangeImplications ∧ ExtensionIndependenceImplications :=
  baseChangeImplications_all_holds
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
