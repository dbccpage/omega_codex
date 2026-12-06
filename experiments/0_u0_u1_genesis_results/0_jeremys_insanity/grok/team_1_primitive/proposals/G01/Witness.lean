/-!
G01. `Difference X R` is `X → X → R`. `ZeroRelation R` is `R → Prop`.
-/

set_option autoImplicit false

namespace GrokCosmos

abbrev Difference (X : Type) (R : Type) := X → X → R

abbrev ZeroRelation (R : Type) := R → Prop

theorem g01_difference_and_zero_relation (X R : Type) :
    (Difference X R = (X → X → R)) ∧ (ZeroRelation R = (R → Prop)) :=
  ⟨rfl, rfl⟩

end GrokCosmos
