/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeNinth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Ninth discharge

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/ninth/paper.md`, `paper/ninth/claim_ledger.md` (D4, D13),
`lean4/Ninth/Compare.lean` (`eighth_cost_fails`), `lean4/Ninth/Rename.lean` (`size_rename9`).
The orbit census in `code/rust/checks/checks_g06/src/two_relation_counts.rs` stops at total 6.

Task: evaluate the two-term closed form at totals 7 and 8, past that bound.
Comparison class: two-term orbits of total `t`, with the swap-fixed term present.
Cost measure: `(C(t + 7, 7) + (C(t / 2 + 3, 3) when t is even, else 0)) / 2`.
This count is not a minimum. It is not the L1 four-tuple reversal.
At total 8 the fixed term changes the count: 3217 without it, 3235 with it.

On one state, the number of changes to the one-term state equals its size.
`Compare.lean` records that the eighth potential on the named form of that state is 5,
so that earlier formula fails there.
One permutation of `{0, 1, 2}` keeps the size of one two-relation state.

Core Lean only.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeNinth

def comb (n k : Nat) : Nat :=
  match k with
  | 0 => 1
  | k + 1 =>
    match n with
    | 0 => 0
    | n + 1 => comb n k + comb n (k + 1)

def twoTermCount (t : Nat) : Nat :=
  let fixed := if t % 2 = 0 then comb (t / 2 + 3) 3 else 0
  (comb (t + 7) 7 + fixed) / 2

theorem past_total_bound :
    twoTermCount 7 = 1716 ∧ twoTermCount 8 = 3235 ∧ comb 15 7 / 2 = 3217 ∧
      comb 15 7 / 2 ≠ twoTermCount 8 := by
  decide

theorem fixed_term_at_eight : twoTermCount 8 = (comb 15 7 + comb 7 3) / 2 := by
  decide

/-- The closed form through total 5.
The list on the right is the L1 four-tuple reversal series through total 5.
That series is not evaluated again here. -/
def ninthThroughFive : List Nat :=
  [twoTermCount 0, twoTermCount 1, twoTermCount 2, twoTermCount 3, twoTermCount 4, twoTermCount 5]

theorem series_through_five_not_the_other :
    ninthThroughFive = [1, 4, 20, 60, 170, 396] ∧
      ninthThroughFive ≠ [1, 4, 18, 44, 100, 180] := by
  decide

/-! ## One state: fewest changes equals size -/

inductive Rel
  | r
  | s
  deriving DecidableEq, Repr

structure Atom where
  q : Rel
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

structure St where
  n : Nat
  A : List Atom
  deriving DecidableEq, Repr

def St.size (G : St) : Nat := G.n + G.A.length

def empty : St := ⟨0, []⟩

def oneTerm : St := ⟨1, []⟩

inductive Step : St → St → Prop
  | addTerm (G : St) : Step G ⟨G.n + 1, G.A⟩

inductive Reach : St → St → Nat → Prop
  | refl (G : St) : Reach G G 0
  | step {G H K : St} {n : Nat} : Reach G H n → Step H K → Reach G K (n + 1)

theorem Reach.zero_eq {G H : St} (h : Reach G H 0) : G = H := by
  cases h with
  | refl => rfl

theorem one_term_reached : Reach empty oneTerm 1 :=
  Reach.step (Reach.refl empty) (Step.addTerm empty)

theorem one_term_not_zero (h : Reach empty oneTerm 0) : False := by
  exact False.elim ((by decide : (0 : Nat) ≠ 1) (congrArg St.n (Reach.zero_eq h)))

/-- Lower bound.
Task: reach the one-term state with an empty assertion list from the empty state.
Comparison class: the one change `Step.addTerm`.
Cost measure: the number of changes.
The minimum on this state is 1, and that number is the size. -/
theorem one_term_fewest_is_size :
    Reach empty oneTerm oneTerm.size ∧
      oneTerm.size = 1 ∧
      (∀ k, Reach empty oneTerm k → oneTerm.size ≤ k) := by
  refine ⟨one_term_reached, rfl, ?_⟩
  intro k h
  cases k with
  | zero => exact False.elim (one_term_not_zero h)
  | succ m => exact Nat.succ_le_succ (Nat.zero_le m)

/-! ## Compare: the eighth potential fails on that state -/

/-- Lost clause used when the names are one term and `loop` is the multiplicity at that term. -/
def lostNamesMeet (loop : Nat) : Nat := 2 - min loop 1

/-- Eighth potential: size, plus the `s` total, plus twice the lost clause. -/
def eighthNamed (size sTotal loop : Nat) : Nat :=
  size + sTotal + 2 * lostNamesMeet loop

/-- `Compare.lean` (`eighth_cost_fails`) on the one-term state:
one change here, and the named eighth potential is 5. -/
theorem eighth_formula_fails_on_one_term :
    Reach empty oneTerm 1 ∧
      oneTerm.size = 1 ∧
      lostNamesMeet 0 = 2 ∧
      eighthNamed oneTerm.size 0 0 = 5 ∧
      oneTerm.size ≠ eighthNamed oneTerm.size 0 0 := by
  exact ⟨one_term_reached, rfl, by decide, by decide, by decide⟩

/-! ## One permutation of {0, 1, 2} -/

def cycle3 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | n => n

def Atom.mapT (f : Nat → Nat) (a : Atom) : Atom := ⟨a.q, f a.x, f a.y⟩

def St.rename (f : Nat → Nat) (G : St) : St := ⟨G.n, G.A.map (Atom.mapT f)⟩

/-- Terms `{0, 1, 2}`, one `r` pair and one `s` loop. -/
def twoRel : St := ⟨3, [⟨.r, 0, 1⟩, ⟨.s, 2, 2⟩]⟩

theorem rename_preserves_size :
    cycle3 0 = 1 ∧ cycle3 1 = 2 ∧ cycle3 2 = 0 ∧
      cycle3 (cycle3 (cycle3 0)) = 0 ∧
      cycle3 (cycle3 (cycle3 1)) = 1 ∧
      cycle3 (cycle3 (cycle3 2)) = 2 ∧
      cycle3 0 ≠ cycle3 1 ∧ cycle3 0 ≠ cycle3 2 ∧ cycle3 1 ≠ cycle3 2 ∧
      twoRel.rename cycle3 = ⟨3, [⟨.r, 1, 2⟩, ⟨.s, 0, 0⟩]⟩ ∧
      (twoRel.rename cycle3).size = twoRel.size ∧
      twoRel.size = 5 := by
  decide

end WitnessedDifference.H3DischargeNinth
