
/-!
# ANA-001 S(n): shared apartness interface

Adapted from the supplied SnArithmetic.lean; source provenance is in provenance.json.
The host is Lean 4.33.0 with Init. See ANA-001_Sn.md for assumptions and scope.
-/

namespace Anomalon.ANA001

/-- Apartness interface. Later modules prove its fields for their constructed carriers. -/
structure IsApart {X : Type} (r : X → X → Prop) : Prop where
  irrefl  : ∀ x, ¬ r x x
  symm    : ∀ x y, r x y → r y x
  cotrans : ∀ x y, r x y → ∀ z, r x z ∨ r z y

end Anomalon.ANA001
