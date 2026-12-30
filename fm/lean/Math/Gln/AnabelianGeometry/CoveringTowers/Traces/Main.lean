import Gln.AnabelianGeometry.CoveringTowers.Traces.Interpolant

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem interpolationStep (_ : Standing ρ X) : InterpolationStep ρ X := fun _ hV U =>
  hV.interpolates U.isOpenIn

end MainClauses.AnabelianReciprocity.Tower
