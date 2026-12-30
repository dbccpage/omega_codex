import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Congruence
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Member

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem lefschetzStep (h : Standing ρ X) : LefschetzStep ρ X := fun L =>
  { character := L.family_character
    invariants := L.family_invariants
    deck := L.family_deck
    base := L.family_base h.liesOver
    abelian := L.family_abelian
    congruence N _ hN := L.family_congruence N hN h }

theorem memberStep (h : Standing ρ X) : MemberStep X := fun _ _ hS =>
  ⟨hS.hasTraces h, hS.hasFibreTrace h.depth⟩

end MainClauses.AnabelianReciprocity.Tower
