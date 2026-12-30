import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.Conjunctions
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.Part02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.VirtualRepresentations.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRootPart.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.Integrality
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Closure
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.FiniteFieldCriterion
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.SumClosureProperties
namespace PadicSections.G.FunctionFieldLanglands
theorem dworkConjunction_of (a : DworkTheory.D2) (b : DworkTheory.D3) (c : DworkTheory.D4) : DworkConjunction :=
  ⟨a, b, c, j8a_holds, j8b_holds, j8c_holds, j8d_holds, PadicSections.G.fieldOfCoverExists_holds, rationalPointSumClosure_of_premise (ConstantExtensionBaseChange.finiteFieldCriterion_of_premises ConstantExtensionBaseChange.character_sum_closure_holds)⟩
end PadicSections.G.FunctionFieldLanglands
