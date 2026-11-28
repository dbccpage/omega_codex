/- Fin 2 specialization of GenesisComputation.decodeFuel at 25f6b6b2db89bb77b968e6746528e0d95a805cb0. -/
import Lean
namespace TwoIndices
local notation "ℕ" => Nat
abbrev α := Fin 2
def dec1 (c : List Bool) : Option α :=
  (List.finRange 2).find? (fun i => List.ofFn (fun j : Fin 2 => i.val.testBit j.val) == c)
def decodeFuel (k : ℕ) : ℕ → List Bool → List α
  | 0, _ => []
  | n + 1, l =>
      if l.isEmpty then []
      else match dec1 (l.take k) with
        | some a => a :: decodeFuel k n (l.drop k)
        | none => []
theorem prefix_collision :
    decodeFuel 2 4 [false,false,false,true] = [(0 : Fin 2)] ∧
    decodeFuel 2 2 [false,false] = [(0 : Fin 2)] := by decide
#print axioms prefix_collision
end TwoIndices
