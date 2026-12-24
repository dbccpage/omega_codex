/- Finite comparison with eth/proof/machines/StepMachines/Prog at 11b6c7e3c927df2658f513b6b68ea7f8929c62c5. Width uses width_eq. -/
import Lean
namespace FrozenSat
local notation "ℕ" => Nat
abbrev NCNF := List (List (Nat × Bool))
def width (n : Nat) := Nat.log2 (2 * n) + 1
def toWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | ℓ + 1, y => decide (y % 2 = 1) :: toWord ℓ (y / 2)
def ofWord : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + 2 * ofWord w
def block (ℓ j : ℕ) (w : List Bool) : List Bool := (w.drop (j * ℓ)).take ℓ
def slotDec (v : ℕ) : Option (ℕ × Bool) :=
  if v = 0 then none else some ((v - 1) / 2, decide ((v - 1) % 2 = 1))
def clauseDec (w : ℕ) (b : List Bool) : List (ℕ × Bool) :=
  [0, 1, 2].filterMap fun j => slotDec (ofWord (block w j b))
def dec (x : List Bool) : ℕ × NCNF :=
  let n := (x.takeWhile id).length
  let body := (x.dropWhile id).tail
  let w := width n
  (n, ((List.range body.length).take (body.length / (3 * w))).map fun c => clauseDec w (block (3 * w) c body))

def bits (s : String) := s.toList.map (· == '1')
theorem wire_examples :
    dec (bits "10010000") = (1, [[(0, true)]]) ∧
    dec (bits "100001001") = dec (bits "10010000") ∧
    dec (bits "10110000") = (1, [[(1, false)]]) ∧
    dec (bits "1") = dec (bits "10") := by decide
#print axioms wire_examples
def targets : List (Nat × NCNF) := [(1, [[(0, true)]]), (1, []), (1, [[]])]
def withOneVariable : List (List Bool) := [true] :: (List.range 12).flatMap fun len =>
  (List.range (2 ^ len)).map fun y => [true, false] ++ toWord len y
#guard (targets.map fun f => withOneVariable.countP (fun x => dec x == f)) == [189, 64, 63]
end FrozenSat
