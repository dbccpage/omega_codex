import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.ConditionalUnramified
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.ConditionalTheorem
import Gln.AnabelianGeometry.Foundations.Assembly.CuspFormsGLn.Part10
import Gln.AnabelianGeometry.Foundations.Assembly.CuspFormsGLn.Part09
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.Assembly

namespace PadicSections.G.FunctionFieldLanglands
namespace UnramifiedCorrespondenceAssembly

theorem unramifiedCorrespondence_holds : URv :=
  let j := ProductFormulaTraceTheory.join5d
  conditional_unramified_correspondence B2.U2H_KF B2.hrs_holds B2.orthogonality_property_holds B2.hClo_holds ⟨j.2.1, j.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2.2.1⟩ j.1 j.2.2.2.2.2.2.2.2.2.1 j.2.2.2.2.2.1

theorem hLang_holds : LanglandsCorrespondenceForAll :=
  let j := ProductFormulaTraceTheory.join5d
  conditional_langlands B2.U2H_KF B2.hrs_holds B2.orthogonality_property_holds B2.hClo_holds ⟨j.2.1, j.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2.2.1⟩ j.1 j.2.2.2.2.2.2.2.2.2.1 j.2.2.2.2.2.1

end UnramifiedCorrespondenceAssembly
end PadicSections.G.FunctionFieldLanglands
