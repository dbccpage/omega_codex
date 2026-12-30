import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.BaseChange
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Examples
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Converse
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Unique

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem Cusps.profiniteBaseChange : Cusps.ProfiniteBaseChange := fun _ _ _ _ M => M.curvePlaces_eq_univ

theorem puncturedCurvesAreGeometric : PuncturedCurvesAreGeometric :=
  Cusps.puncturedCurvesAreGeometric_of Cusps.profiniteBaseChange

theorem puncturedCurveIsUnique : PuncturedCurveIsUnique :=
  haveI := Forms.Rigidity.riemannExistence
  Cusps.puncturedCurveIsUnique_of_riemann

theorem bothCasesOccurWithCusps : BothCasesOccurWithCusps :=
  haveI := Forms.Rigidity.riemannExistence
  Cusps.bothCasesOccurWithCusps_of Cusps.profiniteBaseChange fun _ _ => AnabelianReciprocityLaw.exists_model_of_type

end MainClauses.AnabelianReciprocity.ProP
