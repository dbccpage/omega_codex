import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.Part05
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.Conjunctions
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.DworkStatements
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.CountingStatements
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.Dwork
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.Part02
import Gln.AnabelianGeometry.Foundations.LFunctions.LocalFactorComparison.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.LocalFactorComparison.Part06
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.Part03
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Extension
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part14
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part02
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
namespace PadicSections.G.FunctionFieldLanglands
namespace UnramifiedCorrespondenceAssembly
open PadicSections.G.FunctionFieldLanglands.DworkTheory (d2_holds d3_full d4_holds)
open PadicSections.G.FunctionFieldLFunctionRoots (weilDifferentialExists_holds base_holds)
open PadicSections.G.FunctionFieldLanglands.B2 (cuspForm_auxiliary_holds adelicFourier_mean_variant_holds)
theorem j_holds : FunctionalEquationConjunction := ⟨functionalEquationFrameImplication_holds, j6e_holds, boundedDegreeExtensionImplication_holds, xExt_holds⟩
theorem d_holds : DworkConjunction := dworkConjunction_of d2_holds d3_full d4_holds
theorem c_of : CuspFormHypothesesConjunction → RankinSelbergForAll → HOrth2 → CharacterFacts → B2.CSup ∧ CuspidalPointCountForAll ∧ SupercuspidalPointCountForAll ∧ BaseChangeForAll := counting_and_baseChange_of (weilDifferentialExists_holds base_holds) cuspForm_auxiliary_holds adelicFourier_mean_variant_holds
theorem conditional_unramified_correspondence : CuspFormHypothesesConjunction → RankinSelbergForAll → HOrth2 → CuspidalClosureForAll → CharacterFacts → UniformProductFormulaForAll → ProductFormulaTraceTheory.B1 → ProductFormulaTraceTheory.DualityForAllSystems → URv := fun kf rs o2 cl kc pf br du =>
    (unramified_conjunction_of j_holds d_holds j6a_holds ks_holds₂ hProd_holds (hBig_of du) kf rs o2 cl (c_of kf rs o2 kc).1 (c_of kf rs o2 kc).2.1 (c_of kf rs o2 kc).2.2.1 (c_of kf rs o2 kc).2.2.2 kc pf br).1
end UnramifiedCorrespondenceAssembly
end PadicSections.G.FunctionFieldLanglands
