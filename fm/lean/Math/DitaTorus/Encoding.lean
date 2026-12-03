import Lean
import DitaTorus.Boxes

namespace DitaTorus
open Lean

/-- Expand a preorder string into ordinary proof data. A–L name a column and
    a–e name a phase to split. The kernel checks the expanded plan. -/
syntax "coverPlan% " str : term
macro_rules
  | `(coverPlan% $s:str) => do
    let mut stack : List (TSyntax `term) := []
    for c in s.getString.toList.reverse do
      if 'A' ≤ c && c ≤ 'L' then
        let j := quote (c.toNat - 'A'.toNat)
        stack := (← `(DitaTorus.Plan.hit $j)) :: stack
      else
        let slot ← match c with
          | 'a' => `(DitaTorus.Slot.a) | 'b' => `(DitaTorus.Slot.b)
          | 'c' => `(DitaTorus.Slot.c) | 'd' => `(DitaTorus.Slot.d)
          | 'e' => `(DitaTorus.Slot.e) | _ => Macro.throwError "invalid cover instruction"
        match stack with
        | l :: r :: rest => stack := (← `(DitaTorus.Plan.split $slot $l $r)) :: rest
        | _ => Macro.throwError "incomplete split"
    match stack with
    | [p] => pure p
    | _ => Macro.throwError "expected one complete plan"
end DitaTorus
