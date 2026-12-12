import Aleph.«0.4.1.5.0.ProjectionVisibility»

/-!
# Quotient distance on the two-edge diagonal

Source: PO-000 H9 and the distinction between the raw tally and the quotient
obstruction. On the scalar coupled diagram the coboundary is the diagonal
`(-α, -α)`. For `ω = (1, -1)` every repair has absolute mass at least 2, and
`α = 0` attains 2. That common value is the quotient distance `Φ([ω])`.

AuthorityEffect: None.

Terms: the repair coordinate `α` is supplied.
-/

namespace Aleph.QuotientDistance

open Aleph.ProjectionVisibility

def phi : Nat :=
  repairMass 0

theorem phi_lower (alpha : Int) : phi ≤ repairMass alpha :=
  repair_mass_ge_two alpha

theorem phi_attained : repairMass 0 = phi :=
  repair_mass_attained

theorem phi_eq_two : phi = 2 :=
  repair_mass_attained

#print axioms phi_lower
#print axioms phi_eq_two

end Aleph.QuotientDistance
