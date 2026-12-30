import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.DegreePStep
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.InseparableTower

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem chow_rigidity_of_lift_value (hAvP : RegularLiftDerivationValue) (hDr : LocalEquationAuxiliaryB) (hAv0 : LocalEquationProperties) (hKa0 : KodairaSpencerStatement) : Chw :=
  chow_rigidity_of_step_of_tower (class_descent_degree_p_step_of_lift_value hAvP hDr hAv0 hKa0) classOverInseparableTower_holds

end PadicSections.G.Mv
