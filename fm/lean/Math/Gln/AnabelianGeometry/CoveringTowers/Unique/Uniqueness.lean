import Gln.AnabelianGeometry.CoveringTowers.Steps
import Gln.AnabelianGeometry.CoveringTowers.Unique.Alexander
import Gln.AnabelianGeometry.CoveringTowers.Unique.Approximation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem uniquenessStep (h : Standing ρ X) : UniquenessStep X := fun L L' _ _ hS hS' similar =>
  L.isomorphic_of_approximations h L' fun N _ => Unique.exists_approximation h.depth hS hS' (similar N)

end MainClauses.AnabelianReciprocity.Tower
