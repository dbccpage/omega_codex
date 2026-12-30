import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.FirstReduction
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.SecondReduction
namespace PadicSections.G
theorem brauerInductionImplication_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.BrauerInductionImplication := fun a b c d =>
  ⟨FunctionFieldLanglands.ProductFormulaTraceTheory.FirstReduction.rw a b c d, FunctionFieldLanglands.ProductFormulaTraceTheory.SecondReduction.rt a b c d, FunctionFieldLanglands.ProductFormulaTraceTheory.SecondReduction.rs a b c d⟩
end PadicSections.G
