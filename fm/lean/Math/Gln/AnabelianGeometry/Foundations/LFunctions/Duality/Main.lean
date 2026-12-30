import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Reduction

namespace PadicSections.G

theorem dualClassImplication_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DualClassImplication := dualClassImplicationOfDuality_holds duality_three_holds

theorem du_of_e1_of_d1 (hE : FunctionFieldLanglands.ProductFormulaTraceTheory.E1) (h1 : FunctionFieldLanglands.ProductFormulaTraceTheory.D1) : FunctionFieldLanglands.ProductFormulaTraceTheory.LFunctionDuality := du_of_e1_of_d1_of_d2 hE h1 tameInertia_lemma_holds

end PadicSections.G
