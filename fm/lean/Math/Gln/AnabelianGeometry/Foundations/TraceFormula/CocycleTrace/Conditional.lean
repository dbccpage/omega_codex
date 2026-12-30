import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.Part06
import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Reduction
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.Part03
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.Part05
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.Invariants
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Part06
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed 
theorem towerTrace_of_invariantCharacters (h1 : E1) (hC : CuspInertiaGeneratorsBasis) : T6 := towerTraceImplicationOfTrace_holds (frobeniusTrace_two_of_fundamentalIdentity h1) f6_holds h1 hC
theorem cocycleTrace_of_invariantCharacters (h1 : E1) (hL : RepresentationOffPlacesProperty) (hC : CuspInertiaGeneratorsBasis) : TM :=
  cocycleTrace_implication_holds productFormula_invariants_holds h1 hL frobeniusTrace_one_holds (frobeniusTrace_two_of_fundamentalIdentity h1) (frobeniusTrace_three_of_fundamentalIdentity h1) frobeniusTrace_five_holds (towerTrace_of_invariantCharacters h1 hC)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
