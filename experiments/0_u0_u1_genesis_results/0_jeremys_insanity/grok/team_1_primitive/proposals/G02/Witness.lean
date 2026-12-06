/-!
G02. Sameness is `Z (D x y)`.
-/

set_option autoImplicit false

namespace GrokCosmos

abbrev Difference (X : Type) (R : Type) := X → X → R

abbrev ZeroRelation (R : Type) := R → Prop

def Sameness {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  Z (D x y)

theorem g02_sameness_is_zero {X R : Type}
    (D : Difference X R) (Z : ZeroRelation R) (x y : X) :
    Sameness D Z x y = Z (D x y) := rfl

end GrokCosmos
