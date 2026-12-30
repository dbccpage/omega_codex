import Gln.AnabelianGeometry.CoveringTowers.Generic.Main
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Descent
import Gln.AnabelianGeometry.CoveringTowers.Unique.Rigidity

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem rigidityStep (h : Standing ρ X) : RigidityStep ρ X := fun hk V hV _ _ hS hS' U =>
  U.exists_frattini_le.elim fun i =>
    (Unique.similarAt_frattini h hk (fun U => ((realizationStep h hk V hV).1 U).some) hS hS' i).of_le h

end MainClauses.AnabelianReciprocity.Tower
