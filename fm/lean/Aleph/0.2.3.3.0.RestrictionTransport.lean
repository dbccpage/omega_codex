import Aleph.«0.0.0.0.5.Refinement»

/-!
# Restriction and report obstruction

A map between two carriers transports a particular obstruction when both
report and demand commute with it. This is a statement about a supplied pair,
not a sheaf, a cochain, an exhaustive search, or a claim that every lower
obstruction lifts. The Bool/Unit fixture shows the last inference fails.
Adding the demand itself as a joint coordinate always makes it recoverable;
therefore repeatedly adding that same demand cannot represent a persistent
graded residual.

Terms: supplied carriers, maps and the two compatibility equations.
AuthorityEffect: None.
-/

set_option autoImplicit false

namespace Aleph.RestrictionTransport

open Aleph.Obstruction Aleph.Refinement

universe u v w z

variable {X : Type u} {Y : Type v} {R : Type w} {Q : Type z}

theorem obstruction_iff_on_image (restrict : Y → X)
    (smallReport : X → R) (largeReport : Y → R)
    (smallNeed : X → Q) (largeNeed : Y → Q)
    (reportCommutes : ∀ y, smallReport (restrict y) = largeReport y)
    (needCommutes : ∀ y, smallNeed (restrict y) = largeNeed y)
    (a b : Y) :
    O smallReport smallNeed (restrict a) (restrict b) ↔
      O largeReport largeNeed a b := by
  simp only [O, Aleph.MinusOne.KernelO, reportCommutes, needCommutes]

/-- Supplying the demand as a coordinate rules out its own obstruction. -/
theorem joint_has_no_own_obstruction (report : X → R) (need : X → Q) (a b : X) :
    ¬ O (Joint report need) need a b :=
  fun h => O_blocks_factors _ _ h (joint_adequate report need).2

/-- Restriction to one point can miss an obstruction in the larger carrier. -/
theorem lower_obstruction_need_not_lift :
    let smallReport : Bool → Unit := fun _ => ()
    let smallNeed : Bool → Bool := id
    let largeReport : Unit → Unit := fun _ => ()
    let largeNeed : Unit → Bool := fun _ => false
    let restrict : Unit → Bool := fun _ => false
    (∀ y, smallReport (restrict y) = largeReport y) ∧
    (∀ y, smallNeed (restrict y) = largeNeed y) ∧
    O smallReport smallNeed false true ∧
    (∀ a b, ¬ O largeReport largeNeed a b) := by
  dsimp [O]
  exact ⟨fun _ => rfl, fun _ => rfl, ⟨rfl, Bool.false_ne_true⟩,
    fun _ _ h => h.2 rfl⟩

#print axioms obstruction_iff_on_image
#print axioms joint_has_no_own_obstruction
#print axioms lower_obstruction_need_not_lift

end Aleph.RestrictionTransport
