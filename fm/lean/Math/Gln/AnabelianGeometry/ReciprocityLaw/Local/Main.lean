import Gln.AnabelianGeometry.ReciprocityLaw.Local.RationalCusps
import Gln.AnabelianGeometry.ReciprocityLaw.Local.BothWeights
import Gln.AnabelianGeometry.ReciprocityLaw.Local.Descent
import Gln.AnabelianGeometry.ReciprocityLaw.Local.GraphOfNodal
import Gln.AnabelianGeometry.ReciprocityLaw.Local.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.Local.NodalOfGraph
import Gln.AnabelianGeometry.ReciprocityLaw.Local.Weights

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local

theorem graphsAgree (model : CurveIffModel) (p : ℕ) [Fact p.Prime] : GraphsAgree p :=
  fun hp _ _ _ _ c _ => ⟨nodal_of_isGraphOfCurves model (curveAscends p) hp c,
    fun ⟨_, _, h⟩ => isGraphOfCurves_of_nodal model (curveDescends p) c h⟩

theorem localLaw_of (model : CurveIffModel) : LocalLaw := fun p _ _ _ _ _ _ =>
  localLawOver_of model (weightsAgree p) (weightsOfCurves p) (curveDescends p) (curveAscends p)
    (graphsAgree model p)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
