import Aleph.ANA000.«001.Mark»

/-!
# Collision: the witnessed irreflexive difference between report and need

This file defines `Collision report need a b`: two occasions that send the same
report yet call for different answers. It gives the decision procedure for that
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

namespace Aleph

variable {H R A : Type}

/-- Two occasions with the same report and different needed answers. -/
def Collision (report : H → R) (need : H → A) (a b : H) : Prop :=
  report a = report b ∧ need a ≠ need b

/-- Collision can be decided when reports and answers have decidable equality. -/
instance instDecidableCollision [DecidableEq R] [DecidableEq A]
    (report : H → R) (need : H → A) (a b : H) :
    Decidable (Collision report need a b) :=
  inferInstanceAs (Decidable (report a = report b ∧ ¬ (need a = need b)))

/-- No occasion collides with itself. -/
theorem collision_irrefl (report : H → R) (need : H → A) :
    Irrefl (Collision report need) :=
  fun _ h => h.2 rfl

/-- A collision read in the other order is again a collision. -/
theorem collision_symm {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) : Collision report need b a :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

/-- The two ends of a witnessed collision are different occasions. -/
theorem collision_ends_distinct {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) : a ≠ b :=
  irrefl_witness_ne (collision_irrefl report need) h

/-- A collision rules out every map from reports that returns the needed answer each time. -/
theorem collision_blocks_decoder {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) :
    ¬ ∃ decode : R → A, ∀ x, decode (report x) = need x :=
  fun ⟨decode, hd⟩ =>
    h.2 (((hd a).symm.trans (congrArg decode h.1)).trans (hd b))

/-- Re-reading the old report through any further map keeps the collision. -/
theorem removal_needs_structure {R' : Type} (g : R → R')
    {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) :
    Collision (fun x => g (report x)) need a b :=
  ⟨congrArg g h.1, h.2⟩

/-- Need-apartness: the two occasions call for different answers. -/
def NeedApart (need : H → A) (x y : H) : Prop := need x ≠ need y

/-- No occasion is need-apart from itself. -/
theorem needApart_irrefl (need : H → A) : Irrefl (NeedApart need) :=
  fun _ h => h rfl

/-- The image of a relation along a map: two points are related when some related pair maps to them. -/
def Push {H R : Type} (r : H → H → Prop) (f : H → R) (u v : R) : Prop :=
  ∃ a b, r a b ∧ f a = u ∧ f b = v

/-- Need-apartness pushed along the report stays irreflexive exactly when the report has no collision. -/
theorem push_irrefl_iff_no_collision (report : H → R) (need : H → A) :
    Irrefl (Push (NeedApart need) report) ↔ ∀ a b, ¬ Collision report need a b :=
  ⟨fun hi a b hc => hi (report a) ⟨a, b, hc.2, rfl, hc.1.symm⟩,
   fun hno _ h =>
     match h with
     | ⟨a, b, hab, ha, hb⟩ => hno a b ⟨ha.trans hb.symm, hab⟩⟩

end Aleph
