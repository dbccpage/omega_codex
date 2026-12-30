import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F]

def PeriodMap.FibreDivision (A : PeriodMap p F) : Prop :=
  ∀ᶠ j in Filter.atTop, ∀ (z : Point F) s, z.InChart A.t s → ∀ f ∈ sections A.tower (A.t ^ (j + 1)),
    (∀ z' : Point F, z'.InChart A.t s → (∀ y, z' (A.θ y / s) = z (A.θ y / s)) →
      z' (f / s ^ (j + 1)) = 0) →
    f ∈ Submodule.span Qbar (Set.range fun y => A.θ y - z (A.θ y / s) • s) * sections A.tower (A.t ^ j)

end MainClauses.AnabelianReciprocity.Forms.Transfer
