import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part12

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
theorem orderComparison_t (st : ST) (e2 : E2) : crT := by intro p _ X ζ v D W s; exact @exists_curve_classes_leafData_on_circles p _ X ζ v D W s st e2
theorem circleStatement_of_lemmas (st : ST) (sm : H.InertiaFieldSmooth) (rj : RimOfRamifiedLayer) (e2 : E2) (gp : TowerGroupStatement₂) : CircleStatement := cr_of_st_sm_rj_gp st sm rj (orderComparison_t st e2) gp
theorem orderComparison_of' (st : ST) (sm : H.InertiaFieldSmooth) (rj : RimOfRamifiedLayer) (e2 : E2) (gp : TowerGroupStatement₂) : CR' := orderComparison_mc st sm rj (orderComparison_t st e2) gp
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
