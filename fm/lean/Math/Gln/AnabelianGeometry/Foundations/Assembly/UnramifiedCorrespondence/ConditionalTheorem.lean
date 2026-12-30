import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.ConditionalUnramified
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.Main
namespace PadicSections.G.FunctionFieldLanglands
namespace UnramifiedCorrespondenceAssembly
open PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution (higherDimensionalFacts_holds)
theorem conditional_langlands : CuspFormHypothesesConjunction → RankinSelbergForAll → HOrth2 → CuspidalClosureForAll → CharacterFacts → UniformProductFormulaForAll → ProductFormulaTraceTheory.B1 → ProductFormulaTraceTheory.DualityForAllSystems → LanglandsCorrespondenceForAll := fun kf rs o2 cl kc pf br du =>
    langlands_of_conjunctions higherDimensionalFacts_holds j_holds d_holds j6a_holds (j9c_of xExt_holds) ks_holds₂ hProd_holds (hBig_of du) kf rs o2 cl (c_of kf rs o2 kc).1 (c_of kf rs o2 kc).2.1 (c_of kf rs o2 kc).2.2.1 (c_of kf rs o2 kc).2.2.2 kc pf br
end UnramifiedCorrespondenceAssembly
end PadicSections.G.FunctionFieldLanglands
