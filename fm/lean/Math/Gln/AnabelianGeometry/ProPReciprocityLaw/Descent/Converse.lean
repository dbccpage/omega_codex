import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Converse.BaseChange
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Converse.Specialization

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP
open Descent Descent.Converse

theorem curvesAreGeometric [Forms.Rigidity.RiemannExistence] : CurvesAreGeometric := by
  intro p g K _ _ X hp _ hΔ h
  have := Fact.mk hp
  obtain ⟨M⟩ := nonempty_proModel h
  exact ⟨eventually_isUnramifiedAt M hΔ, fun v _ =>
    ⟨IsAlgClosed.lift, (curveAlongIffModel p K _ X _).2 (nonempty_baseChange _ M hΔ.1)⟩⟩

end MainClauses.AnabelianReciprocity.ProP
