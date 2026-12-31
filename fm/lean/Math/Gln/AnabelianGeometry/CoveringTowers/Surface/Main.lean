import Gln.AnabelianGeometry.CoveringTowers.Surface.Alexander

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem layerStep (h : Standing ρ X) : LayerStep X := X.layerStep (one_le_two.trans h.genus) h.depth

theorem alexanderStep (h : Standing ρ X) : AlexanderStep X := fun L =>
  L.exists_isAlexander h.genus h.depth

end MainClauses.AnabelianReciprocity.Tower
