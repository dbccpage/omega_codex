import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open Filter Topology

variable (p : ℕ) (H : Type*) [Group H] [TopologicalSpace H]

class IsProP : Prop where
  tendsto_pow : ∀ x : H, Tendsto (fun n => x ^ p ^ n) atTop (𝓝 1)

variable {H} in
def TopologicallyGenerates (S : Set H) : Prop := Dense (Subgroup.closure S : Set H)

class IsTopologicallyFG : Prop where
  exists_finite : ∃ S : Set H, S.Finite ∧ TopologicallyGenerates S

variable {H} in
def proPFrattini [IsTopologicalGroup H] (U : Subgroup H) : Subgroup H :=
  (Subgroup.closure ((· ^ p) '' (U : Set H)) ⊔ ⁅U, U⁆).topologicalClosure

end MainClauses.AnabelianReciprocity.Tower
