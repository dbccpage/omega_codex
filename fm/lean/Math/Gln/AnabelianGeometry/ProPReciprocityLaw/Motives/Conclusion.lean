import Gln.AbelianVarieties.UniformBounds.Main
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Approximation
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.AxSenTate
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.HypothesesProved
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives
open AnabelianReciprocityLaw.DeRham

theorem faltings_holds (p : ℕ) [Fact p.Prime] : Faltings p :=
  faltings_of_lattices p (AbelianUniformBounds.lat_of AbelianUniformBounds.leaves)

theorem globalMembersAreParts_holds {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : GlobalMembersAreParts p :=
  globalMembersAreParts hp (axSenTate p) approximation homologyIsSum_holds (deRhamRing_holds p)
    AnabelianReciprocityLaw.Jacobians.quotientOfJacobian_holds (AbelianUniformBounds.lat_of AbelianUniformBounds.leaves)

end MainClauses.AnabelianReciprocity.ProP.Motives
