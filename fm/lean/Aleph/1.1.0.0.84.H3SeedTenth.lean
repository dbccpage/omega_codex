/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedTenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Tenth seed: reading C-L2 on the one-term state

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/tenth/paper.md` D12, `lean4/Tenth/Compare.lean`
(`tagged_one_nothing`, `tagged_cost_fails`, `tagged_extra`),
`code/tenth/changes.py` (`tagged_perform`).

The pin route to the clearable tag is add a term, add a second term, then
identify the two empty terms. An addition leaves nothing. Identifying two
terms with nothing asserted leaves clearable. The nothing-left tag and the
clearable tag of the same one-term state are different results.

The comparison class is these tagged changes on at most two terms and at most
one cross assertion. The 2-term 4-round census (42 against 36) is not this theorem.
No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedTenth

/-- Underlying state in the fragment. `linked` asserts one cross pair. -/
inductive Shape
  | empty
  | one
  | two
  | linked
  deriving DecidableEq, Repr

/-- Leftover tag of the incoming change. The start is `nothing`. -/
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

theorem Reach.zero_eq {s t : T} (h : Reach s t 0) : s = t := by
  cases h with
  | refl => rfl

theorem tagged_one_nothing : Reach start oneNothing 1 :=
  Reach.step (Reach.refl _) Step.add0

theorem tagged_clearable_route : Reach start oneClear 3 :=
  Reach.step (Reach.step (Reach.step (Reach.refl _) Step.add0) Step.add1) Step.identify

theorem tagged_extra : oneNothing ≠ oneClear := by
  decide

theorem one_size : (1 : Nat) = 1 := rfl

/-- No shorter tagged route reaches the clearable one-term state.
`k = 0` is the empty start. `k = 1` is only `add0`, which is nothing-left.
`k = 2` continues only by `add1`, which is still two terms. -/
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
              have : 3 ≤ 2 := by
                have hk' : Nat.succ (Nat.succ (Nat.succ k)) ≤ 2 := hk
                exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))) hk'
              omega

/-- Task: reach the one-term state tagged clearable from the empty nothing-left start.
Comparison class: `Reach start oneClear k` for the five tagged changes
`add0`, `add1`, `link`, `unlink`, and `identify` (additions leave nothing;
identifying two empty terms leaves clearable; removing the cross assertion
leaves clearable on the two-term state).
Cost measure: the number of changes `k`.
Lower bound: `3`. The nothing-left tag of the same underlying state is a
different result and is reached in `1`. The underlying size `1` is not this cost.
Layer: operational specification.
Source: `paper/tenth/paper.md` D12, `lean4/Tenth/Compare.lean`. -/
theorem clearable_minimum :
    Reach start oneClear 3 ∧
      (∀ k, Reach start oneClear k → 3 ≤ k) ∧
      Reach start oneNothing 1 ∧
      oneNothing ≠ oneClear := by
  refine ⟨tagged_clearable_route, ?_, tagged_one_nothing, tagged_extra⟩
  intro k h
  by_cases hk : k ≤ 2
  · exact (clearable_not_sooner hk h).elim
  · omega

end WitnessedDifference.H3SeedTenth
