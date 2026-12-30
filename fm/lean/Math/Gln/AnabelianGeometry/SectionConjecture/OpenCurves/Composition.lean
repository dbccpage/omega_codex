import Gln.AnabelianGeometry.SectionConjecture.Statement.Composition
import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.HyperbolicCover
import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.Limit
import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.DecompositionGroupSplits
import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.FunctionFieldForm
import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.SchemeForms

set_option autoImplicit false

namespace SectionsAndComplements

theorem FunctionField₂.openForm_of_fieldForm (hRR : FunctionField₂.RiemannRochStatement) (hCa : FunctionField₂.Canon) (hRE : FunctionField₂.RiemannExistenceStatement) (h : FunctionField₂.FieldForm) : FunctionField₂.OpenForm ∧ FunctionField₂.BirationalForm :=
  have hBa := FunctionField₂.basics hRR
  have hc := FunctionField₂.bigCover hRR (FunctionField₂.hurwitz_of_canon hRR hBa hCa) hBa hRE
  ⟨FunctionField₂.openForm hc (FunctionField₂.limit h), FunctionField₂.birationalForm hc (FunctionField₂.limit h) hBa⟩

theorem openConjecture_of (hRR : FunctionField₂.RiemannRochStatement) (hCa : FunctionField₂.Canon) (hRE : FunctionField₂.RiemannExistenceStatement) (hH : FunctionField₂.MochizukiHomTheorem) (hP : FunctionField₂.P) (hL : FunctionField₂.LocalToGlobalReciprocityLaw) : OpenConjecture :=
  SchemesToFields.openConjecture_of_openForm (FunctionField₂.openForm_of_fieldForm hRR hCa hRE (FunctionField₂.fieldForm_of hRR hCa hRE hH hP hL)).1 FunctionField₂.split

theorem birationalConjecture_of (hRR : FunctionField₂.RiemannRochStatement) (hCa : FunctionField₂.Canon) (hRE : FunctionField₂.RiemannExistenceStatement) (hH : FunctionField₂.MochizukiHomTheorem) (hP : FunctionField₂.P) (hL : FunctionField₂.LocalToGlobalReciprocityLaw) :
    BirationalConjecture :=
  SchemesToFields.birationalConjecture_of_birationalForm (FunctionField₂.openForm_of_fieldForm hRR hCa hRE (FunctionField₂.fieldForm_of hRR hCa hRE hH hP hL)).2 FunctionField₂.split

end SectionsAndComplements
