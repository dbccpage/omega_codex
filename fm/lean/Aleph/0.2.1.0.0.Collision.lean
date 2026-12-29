import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Collision: the witnessed irreflexive difference between report and need

`Collision` is `Aleph.Obstruction.O`. This file does not give a second equation.
It gives the decision procedure for that
relation, its irreflexivity, its symmetry, the distinctness of the two ends of a
witness, the failure of every decoder from reports to answers once a collision
is present, the survival of a collision under any re-reading of the report, the
need-apartness relation `NeedApart`, the image `Push` of a relation along a map,
and the equivalence between irreflexivity of the pushed need-apartness and the
absence of collisions.

Terms: the results hold on arbitrary types `H`, `R`, `A`, an arbitrary report
map `report : H → R`, and an arbitrary need map `need : H → A`. No finiteness
and no choice are used. The decision instance holds on the added terms
`DecidableEq R` and `DecidableEq A`.

Restates AnomalonCosmos/TheAleph/aleph.lean, section 2, "The witnessed
irreflexive difference" (lines 335-399). The lemmas that the source section
takes from other modules are restated inline here and shown directly.

AuthorityEffect: None.
-/

set_option autoImplicit false

open Aleph.Relation

namespace Aleph

universe u v w z

variable {H : Type u} {R : Type v} {A : Type w}

/-- `Aleph.Obstruction.O` under the collision name. -/
abbrev Collision (report : H → R) (need : H → A) (a b : H) : Prop :=
  Aleph.Obstruction.O report need a b

/-- Collision can be decided when reports and answers have decidable equality. -/
instance instDecidableCollision [DecidableEq R] [DecidableEq A]
    (report : H → R) (need : H → A) (a b : H) :
    Decidable (Collision report need a b) :=
  inferInstanceAs (Decidable (report a = report b ∧ ¬ (need a = need b)))

/-- No occasion collides with itself. -/
theorem collision_irrefl (report : H → R) (need : H → A) :
    Irrefl (Collision report need) :=
  Aleph.Obstruction.O_irrefl report need

/-- A collision read in the other order is again a collision. -/
theorem collision_symm {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) : Collision report need b a :=
  Aleph.Obstruction.O_symm h

/-- The two ends of a witnessed collision are different occasions. -/
theorem collision_ends_distinct {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) : a ≠ b :=
  irrefl_witness_ne (collision_irrefl report need) h

/-- A collision rules out `Factors` for that report and demand. -/
theorem collision_blocks_decoder {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) :
    ¬ Aleph.Obstruction.Factors report need :=
  Aleph.Obstruction.O_blocks_factors report need h

/-- Re-reading the old report through any further map keeps the collision. -/
theorem removal_needs_structure {R' : Type z} (g : R → R')
    {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) :
    Collision (fun x => g (report x)) need a b :=
  Aleph.Obstruction.O_postprocess g h

/-- Need-apartness: the two occasions call for different answers. -/
def NeedApart (need : H → A) (x y : H) : Prop := need x ≠ need y

/-- No occasion is need-apart from itself. -/
theorem needApart_irrefl (need : H → A) : Irrefl (NeedApart need) :=
  fun _ h => h rfl

/-- Need-apartness pushed along the report stays irreflexive exactly when the report has no collision. -/
theorem push_irrefl_iff_no_collision (report : H → R) (need : H → A) :
    Irrefl (Push (NeedApart need) report) ↔ ∀ a b, ¬ Collision report need a b :=
  ⟨fun hi a b hc => hi (report a) ⟨a, b, hc.2, rfl, hc.1.symm⟩,
   fun hno _ h =>
     match h with
     | ⟨a, b, hab, ha, hb⟩ => hno a b ⟨ha.trans hb.symm, hab⟩⟩

end Aleph

/-! ## Public theorem axiom census -/

#print axioms Aleph.collision_blocks_decoder
#print axioms Aleph.collision_ends_distinct
#print axioms Aleph.collision_irrefl
#print axioms Aleph.collision_symm
#print axioms Aleph.needApart_irrefl
#print axioms Aleph.push_irrefl_iff_no_collision
#print axioms Aleph.removal_needs_structure
