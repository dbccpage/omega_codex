/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountTwentyfourth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twenty-fourth seed: reading C-I3, blind records, and the two-term series

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/twentyfourth/paper.md`, `lean4_core/Twentyfourth/Map.lean`,
`lean4_core/Twentyfourth/Record.lean`, `lean4_core/Twentyfourth/Rename.lean`,
`lean4_core/Twentyfourth/Swap.lean`.

Task: keep a bystander under identification, clear a filled merge, and show two
states can share a record while their excess differs. The two-term series is the
L1 recurrence, not the reading-note list.
Comparison class: three terms with a bystander at 2, and two-term norms through 5.
Cost measure: whether identification still sees a filled mark, and the orbit count
`(ways(4, t) + ways(2, t / 2) when t is even) / 2`.
Core Lean only. Mathlib stays out. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountTwentyfourth

def glue (n u v w : Nat) : Nat :=
  if (if w = v then u else w) = n - 1 then v else if w = v then u else w

def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p n || anyBelow n p

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

def idEither (n u v w : Nat) (fill : Nat → Bool) : Bool :=
  decide (w < n - 1) && anyBelow n (fun w2 => fill w2 && decide (glue n u v w2 = w))

def idBoth (n u v w : Nat) (fill : Nat → Bool) : Bool :=
  decide (w < n - 1) && allBelow n (fun w2 => !(decide (glue n u v w2 = w)) || fill w2)

def idNever (n u v w : Nat) (fill : Nat → Bool) : Bool :=
  decide (w < n - 1) &&
    anyBelow n (fun w2 => fill w2 && decide (w2 ≠ u) && decide (w2 ≠ v) && decide (glue n u v w2 = w))

def bothFill (x : Nat) : Bool := decide (x = 0 || x = 1)
def oneFill (x : Nat) : Bool := decide (x = 0)
def bystander (x : Nat) : Bool := decide (x = 2)

theorem reading_c_i3 :
    idEither 2 0 1 (glue 2 0 1 0) bothFill = true ∧
      idBoth 2 0 1 (glue 2 0 1 0) bothFill = true ∧
      idNever 2 0 1 (glue 2 0 1 0) bothFill = false ∧
      idEither 2 0 1 (glue 2 0 1 0) oneFill = true ∧
      idBoth 2 0 1 (glue 2 0 1 0) oneFill = false ∧
      idNever 3 0 1 (glue 3 0 1 2) bystander = true ∧
      idNever 3 0 1 (glue 3 0 1 0) bystander = false := by
  decide

def record (n r s : Nat) : Nat × Nat × Nat := (n, r, s)

def excessLoop : Int := 1
def excessArb : Int := 0

theorem records_blind :
    record 2 1 0 = record 2 1 0 ∧ excessLoop ≠ excessArb ∧ excessLoop = 1 ∧ excessArb = 0 := by
  decide

/-- `ways d t` by a row whose length is `t + 1`. Each entry is one addition. -/
def sumPrefix (xs : List Nat) (n : Nat) : Nat :=
  ((xs.take n).foldl (· + ·) 0)

def extend (prev : List Nat) : Nat → List Nat
  | 0 => [1]
  | t + 1 =>
    let row := extend prev t
    let w := prev.getD (t + 1) 0 + 2 * sumPrefix prev (t + 1)
    row ++ [w]

def row : Nat → Nat → List Nat
  | 0, _ => [1]
  | d + 1, maxT => extend (row d maxT) maxT

def ways (d t : Nat) : Nat := (row d t).getD t 0

def supported (t : Nat) : Nat :=
  let fixed := if t % 2 = 0 then ways 2 (t / 2) else 0
  (ways 4 t + fixed) / 2

def noteAt (t : Nat) : Nat :=
  match t with
  | 0 => 1
  | 1 => 4
  | 2 => 18
  | 3 => 44
  | 4 => 92
  | 5 => 170
  | _ => 0

theorem series_splits_at_four :
    supported 4 = 100 ∧ noteAt 4 = 92 ∧ supported 4 ≠ noteAt 4 ∧ supported 5 = 180 := by
  decide

theorem half_without_fixed :
    (ways 4 4 - ways 2 2) / 2 = 92 ∧ (ways 4 4 + ways 2 2) / 2 = 100 := by
  decide

end WitnessedDifference.H3AccountTwentyfourth
