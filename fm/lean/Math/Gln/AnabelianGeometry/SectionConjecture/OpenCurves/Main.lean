import Gln.AnabelianGeometry.SectionConjecture.Statement.Main
import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.Composition

set_option autoImplicit false

theorem SectionsAndComplements.FunctionField₂.openForm_and_birationalForm : OpenForm ∧ BirationalForm :=
  have hRR := RiemannRochCurve.rr RiemannRochCurve.lib
  have hCa := RiemannRochCurve.canon RiemannRochCurve.lib
  openForm_of_fieldForm hRR hCa MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.section_riemannExistence
    (fieldForm_of_ae hRR hCa MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.section_riemannExistence MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.section_hom
      (pAe_of_goodReductionForm hRR MainClauses.AnabelianReciprocity.PadicSection.goodReductionForm)
      (lawAe_of_localToGlobal MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.localToGlobal completion_decomposition_inertia))

theorem SectionsAndComplements.openConjecture : SectionsAndComplements.OpenConjecture :=
  SchemesToFields.openConjecture_of_openForm FunctionField₂.openForm_and_birationalForm.1 FunctionField₂.split

theorem SectionsAndComplements.birationalConjecture : SectionsAndComplements.BirationalConjecture :=
  SchemesToFields.birationalConjecture_of_birationalForm FunctionField₂.openForm_and_birationalForm.2 FunctionField₂.split
