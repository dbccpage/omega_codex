/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeTenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Tenth discharge

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/tenth/paper.md` (D12), `paper/tenth/claim_ledger.md` (C-L2),
`lean4/Tenth/Compare.lean` (`tagged_one_nothing`, `tagged_cost_fails`, `tagged_extra`),
`lean4/Tenth/Rename.lean` (`leftover_swap_addTerm`, `leftover_swap_remove`).

C-L2, quoted from the ledger: "Unchosen, kept: leftover tags the result."
Quoted from the paper: "A result is a ninth state together with the leftover
of the incoming change; the beginning is tagged nothing left."
Under that reading, D12 says the one-term state is two results and the clearable
tag costs 3 against size 1.

The identification case of `Rename.lean` is not closed in the pin. It stays open here.
The 2-term 4-round census is not restated.

Core Lean only.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeTenth

inductive Shape
  | empty
  | one
  | two
  | linked
  deriving DecidableEq, Repr

inductive Tag
  | nothing
  | clearable
  deriving DecidableEq, Repr

abbrev T := Shape × Tag

inductive Step : T → T → Prop
  | add0 : Step (.empty, .nothing) (.one, .nothing)
  | add1 : Step (.one, .nothing) (.two, .nothing)
  | link : Step (.two, .nothing) (.linked, .nothing)
  | unlink : Step (.linked, .nothing) (.two, .clearable)
  | identify : Step (.two, .nothing) (.one, .clearable)

inductive Reach : T → T → Nat → Prop
  | refl (s : T) : Reach s s 0
  | step {s t u : T} {n : Nat} : Reach s t n → Step t u → Reach s u (n + 1)

def start : T := (.empty, .nothing)

def oneNothing : T := (.one, .nothing)

def oneClear : T := (.one, .clearable)

/-- Size of the one-term state with nothing asserted: one term and no assertion. -/
def oneTermSize : Nat := 1

theorem Reach.zero_eq {s t : T} (h : Reach s t 0) : s = t := by
  cases h with
  | refl => rfl

theorem tagged_one_nothing : Reach start oneNothing 1 :=
  Reach.step (Reach.refl start) Step.add0

theorem tagged_clearable_route : Reach start oneClear 3 :=
  Reach.step (Reach.step (Reach.step (Reach.refl start) Step.add0) Step.add1) Step.identify

theorem tagged_extra : oneNothing ≠ oneClear := by
  decide

/-- C-L2, as quoted above: the beginning is tagged nothing, and the one-term shape carries two tags. -/
theorem c_l2_tags_the_result :
    start = (Shape.empty, Tag.nothing) ∧
      oneNothing = (Shape.one, Tag.nothing) ∧
      oneClear = (Shape.one, Tag.clearable) ∧
      oneNothing ≠ oneClear := by
  decide

theorem clearable_not_sooner {k : Nat} (hk : k ≤ 2) (h : Reach start oneClear k) : False := by
  cases k with
  | zero =>
      have hs := Reach.zero_eq h
      cases hs
  | succ k =>
      cases k with
      | zero =>
          cases h with
          | step prev st =>
              have hs := Reach.zero_eq prev
              subst hs
              cases st
      | succ k =>
          cases k with
          | zero =>
              cases h with
              | step prev st =>
                  cases prev with
                  | step prev0 st0 =>
                      have hs := Reach.zero_eq prev0
                      subst hs
                      cases st0
                      cases st
          | succ k =>
              have hk' : Nat.succ (Nat.succ (Nat.succ k)) ≤ 2 := hk
              have h3 : (3 : Nat) ≤ 2 :=
                Nat.le_trans
                  (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))) hk'
              exact False.elim ((by decide : ¬ ((3 : Nat) ≤ 2)) h3)

/-- Lower bound.
Task: reach the one-term state tagged clearable from the empty state tagged nothing.
Comparison class: `Reach start oneClear k` for the five tagged changes
`add0`, `add1`, `link`, `unlink`, and `identify`.
Cost measure: the number of changes `k`.
The minimum is 3. The nothing tag on the same one-term state is a different result
and is reached in 1. The size 1 is not this cost. -/
theorem clearable_minimum :
    Reach start oneClear 3 ∧
      (∀ k, Reach start oneClear k → 3 ≤ k) ∧
      Reach start oneNothing 1 ∧
      oneNothing ≠ oneClear := by
  refine ⟨tagged_clearable_route, ?_, tagged_one_nothing, tagged_extra⟩
  intro k h
  if hk : k ≤ 2 then
    exact False.elim (clearable_not_sooner hk h)
  else
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hk)

/-- D12 under the quoted C-L2 reading: the clearable tag costs 3 against size 1. -/
theorem clearable_costs_three_against_size :
    Reach start oneClear 3 ∧
      Reach start oneNothing 1 ∧
      oneTermSize = 1 ∧
      oneTermSize ≠ 3 := by
  exact ⟨tagged_clearable_route, tagged_one_nothing, rfl, by decide⟩

/-! ## One-step bare criterion on one state -/

def bare (term : Nat) (atoms : List (Nat × Nat)) : Bool :=
  Bool.not (atoms.any fun p => p.1 == term || p.2 == term)

inductive IdTag
  | clearable
  | uncleared
  deriving DecidableEq, Repr

def idTag (atoms : List (Nat × Nat)) (x y : Nat) : IdTag :=
  if bare x atoms || bare y atoms then .clearable else .uncleared

/-- Both terms of the empty pair are bare, so the one identification is clearable,
and that is one `Step.identify` from the two-term nothing state. -/
theorem one_step_bare :
    bare 0 ([] : List (Nat × Nat)) = true ∧
      bare 1 ([] : List (Nat × Nat)) = true ∧
      idTag [] 0 1 = IdTag.clearable ∧
      Step (.two, .nothing) (.one, .clearable) ∧
      Reach (.two, .nothing) oneClear 1 := by
  exact ⟨by decide, by decide, by decide, Step.identify,
    Reach.step (Reach.refl (.two, .nothing)) Step.identify⟩

theorem cross_not_bare :
    bare 0 ([(0, 1)] : List (Nat × Nat)) = false ∧
      bare 1 ([(0, 1)] : List (Nat × Nat)) = false ∧
      idTag [(0, 1)] 0 1 = IdTag.uncleared ∧
      idTag [(0, 1)] 0 1 ≠ IdTag.clearable := by
  decide

/-! ## One swap of the two relations -/

inductive Rel
  | r
  | s
  deriving DecidableEq, Repr

structure RAtom where
  q : Rel
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

def swapRel : Rel → Rel
  | .r => .s
  | .s => .r

theorem swapRel_invol (q : Rel) : swapRel (swapRel q) = q := by
  cases q <;> rfl

def swapR (a : RAtom) : RAtom := ⟨swapRel a.q, a.x, a.y⟩

structure Tiny where
  n : Nat
  atoms : List RAtom
  deriving DecidableEq, Repr

def Tiny.size (t : Tiny) : Nat := t.n + t.atoms.length

def Tiny.swap (t : Tiny) : Tiny := ⟨t.n, t.atoms.map swapR⟩

/-- One term and one `r` loop. -/
def loopState : Tiny := ⟨1, [⟨.r, 0, 0⟩]⟩

def addTermTiny (t : Tiny) : Tiny := ⟨t.n + 1, t.atoms⟩

def dropLoop (t : Tiny) : Tiny := ⟨t.n, []⟩

inductive Out
  | nothing
  | clearable
  deriving DecidableEq, Repr

def outcome : Bool → Out
  | false => .nothing
  | true => .clearable

/-- Exchanging the relations keeps the size of this state.
Adding a term raises that size by one on the state and on its exchange.
Dropping the loop reaches the same underlying state from both.
An addition is recorded as nothing. Dropping the loop is recorded as clearable. -/
theorem relation_swap_one_state :
    loopState.swap = ⟨1, [⟨.s, 0, 0⟩]⟩ ∧
      loopState.swap.size = loopState.size ∧
      loopState.size = 2 ∧
      (addTermTiny loopState).size = loopState.size + 1 ∧
      (addTermTiny loopState.swap).size = loopState.swap.size + 1 ∧
      dropLoop loopState = dropLoop loopState.swap ∧
      outcome false = Out.nothing ∧
      outcome true = Out.clearable ∧
      swapRel (swapRel Rel.r) = Rel.r := by
  decide

end WitnessedDifference.H3DischargeTenth
