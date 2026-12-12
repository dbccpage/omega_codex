/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeSixth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Sixth discharge: one change to the merged loop

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/sixth/claim_ledger.md` (D8, R14), `lean4/Sixth/Cost.lean`
(`lostA6`, `costA6`, `costA5`, `fifth_potential_fails`), `code/sixth/cost.py`
(`lost`, `cost` with `bra` false).

No imports. The carrier stores `n`, the four pair counts on terms `0` and `1`,
and the names. `m00` is the loop count on term `0`. `loopFlag` is the one-term
state whose names sit on `0` and whose loop count is at least one.
`cost5` and `cost6` are computed, not stored.

`bra` is not a parameter of the walk. One finite witness below records the
sum reading and the larger reading of one identification. Which paper owns
that row is not decided here. The witness is not a formula for the unchosen
cost in general.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeSixth

set_option autoImplicit false

structure Quad where
  m00 : Nat
  m01 : Nat
  m10 : Nat
  m11 : Nat

def Quad.add (q : Quad) (x y k : Nat) : Quad :=
  match x, y with
  | 0, 0 => { q with m00 := q.m00 + k }
  | 0, 1 => { q with m01 := q.m01 + k }
  | 1, 0 => { q with m10 := q.m10 + k }
  | 1, 1 => { q with m11 := q.m11 + k }
  | _, _ => q

/-- `n` terms, pair counts on `{0, 1}`, names `a` and `b`. -/
structure St where
  n : Nat
  m00 : Nat
  m01 : Nat
  m10 : Nat
  m11 : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

def loopCount (s : St) : Nat := s.m00

def loopFlag (s : St) : Bool :=
  (s.n == 1) && (s.a == s.b) && (s.a == 0) && (s.m01 == 0) && (s.m10 == 0) &&
    (s.m11 == 0) && !(loopCount s == 0)

def count (s : St) (x y : Nat) : Nat :=
  match x, y with
  | 0, 0 => s.m00
  | 0, 1 => s.m01
  | 1, 0 => s.m10
  | 1, 1 => s.m11
  | _, _ => 0

def size (s : St) : Nat := s.n + s.m00 + s.m01 + s.m10 + s.m11

/-- Fifth destroyed-givens, `bra` not given: `2` once the names are one term. -/
def lost5 (s : St) : Nat :=
  if s.a = s.b then 2 else if count s s.a s.b = 0 then 1 else 0

/-- Sixth destroyed-givens, `bra` not given: `2 - min(M(c,c), 1)` on one term `c`. -/
def lost6 (s : St) : Nat :=
  if s.a = s.b then
    if count s s.a s.a = 0 then 2 else 1
  else if count s s.a s.b = 0 then 1 else 0

def cost5 (s : St) : Nat := size s + 2 * lost5 s

def cost6 (s : St) : Nat := size s + 2 * lost6 s

def givenA : St where
  n := 2
  m00 := 0
  m01 := 1
  m10 := 0
  m11 := 0
  a := 0
  b := 1

def loopState (k : Nat) : St where
  n := 1
  m00 := k
  m01 := 0
  m10 := 0
  m11 := 0
  a := 0
  b := 0

def merge (u v t : Nat) : Nat :=
  if t = v then u else if v < t then t - 1 else t

def mapQuad (f : Nat → Nat) (s : St) : Quad :=
  let z0 : Quad := { m00 := 0, m01 := 0, m10 := 0, m11 := 0 }
  let z1 := Quad.add z0 (f 0) (f 0) s.m00
  let z2 := Quad.add z1 (f 0) (f 1) s.m01
  let z3 := Quad.add z2 (f 1) (f 0) s.m10
  Quad.add z3 (f 1) (f 1) s.m11

def identify (s : St) (u v : Nat) : St :=
  let q := mapQuad (merge u v) s
  { n := s.n - 1
    m00 := q.m00
    m01 := q.m01
    m10 := q.m10
    m11 := q.m11
    a := merge u v s.a
    b := merge u v s.b }

def addAssertion (s : St) (x y : Nat) : St :=
  match x, y with
  | 0, 0 => { s with m00 := s.m00 + 1 }
  | 0, 1 => { s with m01 := s.m01 + 1 }
  | 1, 0 => { s with m10 := s.m10 + 1 }
  | 1, 1 => { s with m11 := s.m11 + 1 }
  | _, _ => s

def remove1 (s : St) (x y : Nat) : St :=
  match x, y with
  | 0, 0 => { s with m00 := s.m00 - 1 }
  | 0, 1 => { s with m01 := s.m01 - 1 }
  | 1, 0 => { s with m10 := s.m10 - 1 }
  | 1, 1 => { s with m11 := s.m11 - 1 }
  | _, _ => s

inductive Kind where
  | addTerm
  | addAssertion (x y : Nat)
  | remove (x y : Nat)
  | identify (u v : Nat)
  deriving DecidableEq

def perform (s : St) : Kind → St
  | .addTerm => { s with n := s.n + 1 }
  | .addAssertion x y => addAssertion s x y
  | .remove x y => remove1 s x y
  | .identify u v => identify s u v

def isStep6 (s : St) : Kind → Prop
  | .addTerm => True
  | .addAssertion x y => x < s.n ∧ y < s.n
  | .remove x y => count s x y ≠ 0
  | .identify u v => u < v ∧ v < s.n

inductive Reach : St → St → Nat → Prop where
  | refl (s : St) : Reach s s 0
  | step {s u : St} {n : Nat} (k : Kind) (hk : isStep6 u k) (h : Reach s u n) :
      Reach s (perform u k) (n + 1)

def swapAt (p q t : Nat) : Nat :=
  if t = p then q else if t = q then p else t

def swapState (p q : Nat) (s : St) : St :=
  let f := swapAt p q
  let r := mapQuad f s
  { n := s.n
    m00 := r.m00
    m01 := r.m01
    m10 := r.m10
    m11 := r.m11
    a := f s.a
    b := f s.b }

theorem one_le_succ : (m : Nat) → 1 ≤ m + 1
  | 0 => Nat.le.refl
  | m + 1 => Nat.le.step (one_le_succ m)

theorem Reach.zero_eq {s t : St} (h : Reach s t 0) : s = t := by
  cases h with
  | refl => rfl

theorem reach_one : Reach givenA (loopState 1) 1 := by
  have hk : isStep6 givenA (Kind.identify 0 1) := by
    unfold isStep6
    decide
  have hp : perform givenA (Kind.identify 0 1) = loopState 1 := by
    decide
  have h : Reach givenA (perform givenA (Kind.identify 0 1)) 1 :=
    Reach.step (Kind.identify 0 1) hk (Reach.refl givenA)
  rw [hp] at h
  exact h

theorem not_reach_zero : ¬ Reach givenA (loopState 1) 0 := by
  intro h
  exact False.elim ((by decide : givenA ≠ loopState 1) (Reach.zero_eq h))

/-- Task: reach `loopState 1` (one term, both names on it, loop count `1`) from `givenA`
    (two terms, pair `(0, 1)` once, names apart).
    Comparison class: `Reach givenA (loopState 1) n` by the four sixth changes
    (add a term, add an assertion, remove an asserted pair, identify `u < v`).
    Cost measure: the number of changes `n`.
    Lower bound: `1`. One change attains it. Zero changes do not.
    Layer: operational specification. -/
theorem one_change_reaches_loopState :
    isStep6 givenA (Kind.identify 0 1) ∧
      perform givenA (Kind.identify 0 1) = loopState 1 ∧
      loopFlag (loopState 1) = true ∧
      loopFlag givenA = false ∧
      loopCount (loopState 1) = 1 ∧
      Reach givenA (loopState 1) 1 ∧
      ¬ Reach givenA (loopState 1) 0 ∧
      ∀ n, Reach givenA (loopState 1) n → 1 ≤ n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, reach_one, not_reach_zero, ?_⟩
  · unfold isStep6
    decide
  · decide
  · decide
  · decide
  · rfl
  · intro n h
    cases n with
    | zero =>
        exact False.elim ((by decide : givenA ≠ loopState 1) (Reach.zero_eq h))
    | succ m =>
        exact one_le_succ m

/-- On `loopState 1`, `lost5 = 2` and `size = 2`, so the fifth potential
    `cost5 = size + 2 * lost5` is `6`. `lost6 = 1`, so the sixth cost
    `cost6 = size + 2 * lost6` is `4`. The one-change bound is `1`.
    `6` is not `1`, and `6` is not `4` (`cost5 = cost6 + 2` on this state).
    The fifth-potential inequality fails on this same state at length `1`:
    `cost5 (loopState 1) ≤ cost5 givenA + 1` does not hold.
    Layer: structural obstruction. -/
theorem fifth_potential_differs_on_loop :
    lost5 (loopState 1) = 2 ∧
      size (loopState 1) = 2 ∧
      cost5 (loopState 1) = 6 ∧
      lost6 (loopState 1) = 1 ∧
      cost6 (loopState 1) = 4 ∧
      cost5 givenA = 3 ∧
      cost6 givenA = 3 ∧
      cost5 (loopState 1) ≠ cost6 (loopState 1) ∧
      cost5 (loopState 1) ≠ 1 ∧
      cost5 (loopState 1) = cost6 (loopState 1) + 2 ∧
      Reach givenA (loopState 1) 1 ∧
      ¬ (cost5 (loopState 1) ≤ cost5 givenA + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, reach_one, ?_⟩
  · decide
  · rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Swapping the concrete names `0` and `1` on `givenA` moves the pair to `(1, 0)`
    and keeps `cost6`.
    Layer: formal distinction. -/
theorem swap_names_preserves_cost6 :
    (swapState 0 1 givenA).a = 1 ∧
      (swapState 0 1 givenA).b = 0 ∧
      (swapState 0 1 givenA).m10 = 1 ∧
      (swapState 0 1 givenA).m01 = 0 ∧
      cost6 (swapState 0 1 givenA) = cost6 givenA := by
  decide

/-!
One finite witness: names `a` and `b`, with `arb` and `bra` identified.
The sum reading writes loop multiplicity `1 + 1`.
The larger reading writes loop multiplicity `max 1 1`, which is `1`.
Without `bra`, the parts are `1` and `0`, and both readings write `1`.
`costOf` adds one to the loop multiplicity on this witness only.
Open item O6 stays open: this is not a formula for the unchosen cost in general.
Which paper owns the row is not decided here.
Both readings record one name. The loop multiplicities on that name differ.
`one_change_reaches_loopState` stays as stated.
Layer: performed witnessing.
-/

def sumWithBra : Nat := 1 + 1

def largerWithBra : Nat := max 1 1

theorem with_bra_costs_differ : sumWithBra ≠ largerWithBra := by
  decide

def sumBare : Nat := 1 + 0

def largerBare : Nat := max 1 0

theorem without_bra_costs_agree : sumBare = largerBare := by
  decide

/-- One plus the loop multiplicity, applied here only to the two with-bra readings. -/
def costOf (m : Nat) : Nat := 1 + m

theorem with_bra_cost_numbers : costOf sumWithBra = 3 ∧ costOf largerWithBra = 2 := by
  decide

/-- Name count and loop multiplicity after the one identification. -/
structure NameLoop where
  names : Nat
  loop : Nat
  deriving DecidableEq

def sumResult : NameLoop := { names := 1, loop := 2 }

def largerResult : NameLoop := { names := 1, loop := 1 }

theorem same_name_count : sumResult.names = largerResult.names ∧ sumResult.names = 1 := by
  decide

theorem loops_differ : sumResult.loop ≠ largerResult.loop := by
  decide

end WitnessedDifference.H3DischargeSixth
