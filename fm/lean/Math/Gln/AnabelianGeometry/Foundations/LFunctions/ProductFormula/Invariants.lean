import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Invariants
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed 
theorem productFormula_invariants_holds : FunctionFieldValuationSubringFact := by
  intro l p _ ka K _ _ _ hB
  have := hB.2.2.1
  have := FunctionFieldLFunctionRoots.infPl_holds ka K hB.2.2.2.2
  exact Set.infinite_of_injective_forall_mem (f := fun x : B.HPlace ka K => x.1) Subtype.val_injective
    fun x => ⟨x.2.2, RankOneTwistsMain.up1 _⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
