import Computation.SATGraphGadgets

namespace ComputationReview.ColouringWitnesses

open OmegaCodex.Computation.SATGraphGadgets

def ports : Triple Bool := ((false, true), (false, true), (true, true))

/-- The base and all signed literal pins are fixed. Only two auxiliary colors change. -/
def completion (swap : Bool) : Vertex Bool → Fin 3
  | .base => 2
  | .pin l => pinColour (val id l)
  | .aux _ i =>
    if i = 2 then 0 else if (i == 0) == swap then 2 else 1

theorem both_proper (swap : Bool) : Proper (completion swap) (colourBlock ports) := by
  cases swap <;> simp [Proper, colourBlock, ports, pinEdges, opp, completion, pinColour, val]

theorem same_pins (l : Lit Bool) : completion true (.pin l) = completion false (.pin l) := rfl

theorem distinct_witnesses : completion true ≠ completion false := by
  intro eq
  have contradiction := congrFun eq (.aux ports 0)
  change (2 : Fin 3) = 1 at contradiction
  exact (by decide : (2 : Fin 3) ≠ 1) contradiction

def extensionCount (x y z : Bool) : Nat := Id.run do
  let mut count := 0
  for u in List.finRange 3 do
    for v in List.finRange 3 do
      for w in List.finRange 3 do
        if u != v && v != w && w != u &&
           u != pinColour x && v != pinColour y && w != pinColour z then
          count := count + 1
  return count

theorem count_per_pin_assignment (x y z : Bool) :
    extensionCount x y z = (if nae x y z then 2 else 0) := by
  cases x <;> cases y <;> cases z <;> decide

theorem repeated_edges {α : Type} (color : α → Fin 3) (edges : List (α × α)) :
    Proper color (edges ++ edges) ↔ Proper color edges := by
  constructor
  · intro all e member
    exact all e (List.mem_append_left _ member)
  · intro all e member
    exact (List.mem_append.mp member).elim (all e) (all e)

end ComputationReview.ColouringWitnesses
