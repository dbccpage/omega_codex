import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Part03
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Part04
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
theorem traceFormulaImplication_holds : TraceFormulaImplication := fun a b c d => traceFormulaOfCocycleTrace_holds c duality_three_holds f0_holds₂ f1_holds₂ (FrobeniusOnCocyclesPart03.f3 a (FrobeniusOnCocyclesPart04.f4 a b d))
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
