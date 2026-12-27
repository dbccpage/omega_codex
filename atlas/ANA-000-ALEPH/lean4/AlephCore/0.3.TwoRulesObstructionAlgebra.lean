import Init

set_option autoImplicit false

/-!
# AlephCore.TwoRulesObstructionAlgebra — Two-Rule Obstruction Algebra (RR-10)

AuthorityEffect: None.
Terms (host, priced): pure Lean core (`Init` only). Zero `sorry`, zero `admit`,
zero custom axioms, zero Mathlib.

The Omega Engine two-rule obstruction algebra (`RR-10`, constructive
lexicographic `Acc` termination + 6 finite independence countermodels),
consolidated from previously uncompiled components in
`experiments/006_below_above_outside_lean/`.

Split 2026-12-26 from `AlephCore.«010_TwoRulesObstructionAlgebra»`: the repair
material (former Parts 2–3) moved to `AlephCore.«0.4.RepairMinimality»`.
See `../RENAME_LEDGER.md`.
-/

namespace AlephCore.TwoRulesObstructionAlgebra

/-! ## Part 1 — Two-Rule Obstruction Algebra (`RR-10`) -/

/-- Lexicographic order on `(remaining_capacity, obstruction_count)`. -/
def Lex (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Constructive well-foundedness of `Lex` on `Nat × Nat`.
Supports: termination proofs for rank-decreasing two-rule transition systems.
Does not support: deciding whether an internal repair exists (exhaustion guard). -/
theorem lexAcc : ∀ p : Nat × Nat, Acc Lex p := by
  intro p
  have main : ∀ a b : Nat, Acc Lex (a, b) := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ihA =>
      intro b
      induction b using Nat.strongRecOn with
      | ind b ihB =>
        apply Acc.intro
        intro q hq
        rcases q with ⟨qa, qb⟩
        change qa < a ∨ (qa = a ∧ qb < b) at hq
        rcases hq with hfirst | ⟨heq, hsecond⟩
        · exact ihA qa hfirst qb
        · subst qa
          exact ihB qb hsecond
  exact main p.1 p.2

/-- Two-rule abstract step over bounded obstruction budget `E`.
Rule 1 (`repair`): holds capacity `r` fixed and strictly decreases `o`.
Rule 2 (`extend`): strictly decreases remaining capacity `r`, allowing new `o' ≤ E`. -/
inductive Move (E : Nat) : Nat × Nat → Nat × Nat → Prop where
  | repair {r o o'} (h : o' < o) : Move E (r, o) (r, o')
  | extend {r o r' o'} (h : r' < r) (hbound : o' ≤ E) : Move E (r, o) (r', o')

theorem moveDecreases {E : Nat} {p q : Nat × Nat}
    (h : Move E p q) : Lex q p := by
  cases h with
  | repair hlt => exact Or.inr ⟨rfl, hlt⟩
  | extend hlt _ => exact Or.inl hlt

private theorem accOfSubrelation {α : Type} {r s : α → α → Prop} {x : α}
    (hsub : ∀ {a b}, r a b → s a b) (hs : Acc s x) : Acc r x := by
  induction hs with
  | intro x _ ih =>
    apply Acc.intro
    intro y hyr
    exact ih y (hsub hyr)

/-- Every state in the bounded two-rule transition system is accessible under the
reverse step relation (no infinite rewrite sequence).
Supports: finite termination once states are mapped to `(remaining_capacity, |O|)`.
Does not support: justifying `extend` from a failed search for `repair`. -/
theorem moveTerminates (E : Nat) (p : Nat × Nat) :
    Acc (fun q r => Move E r q) p :=
  accOfSubrelation (fun h => moveDecreases h) (lexAcc p)

/-! ### Independence Countermodels for the Two Rules -/

/-- Countermodel 1: an extension that does not preserve protected demand `D`
(isotonicty of `Obs` is an independent requirement, not automatic from naming a step `extend`). -/
def nonMonotoneObs (added : Bool) : Bool := !added

theorem extension_can_destroy_protected_demand :
    nonMonotoneObs false = true ∧ nonMonotoneObs true = false :=
  ⟨rfl, rfl⟩

/-- Countermodel 2: a finite terminating system need not be confluent
(two incomparable minimal extensions `true` vs `false` from `none`). -/
inductive ForkState : Type
  | start | extA | extB
  deriving DecidableEq, Repr

inductive ForkStep : ForkState → ForkState → Prop
  | toA : ForkStep .start .extA
  | toB : ForkStep .start .extB

theorem fork_terminates : ∀ s : ForkState, Acc (fun b a => ForkStep a b) s := by
  intro s
  cases s with
  | extA => exact Acc.intro _ (fun _ h => nomatch h)
  | extB => exact Acc.intro _ (fun _ h => nomatch h)
  | start =>
    apply Acc.intro
    intro y hy
    cases hy with
    | toA => exact Acc.intro _ (fun _ h => nomatch h)
    | toB => exact Acc.intro _ (fun _ h => nomatch h)

theorem fork_not_confluent :
    ForkStep .start .extA ∧ ForkStep .start .extB ∧
      (∀ t, ¬ (ForkStep .extA t)) ∧ (∀ t, ¬ (ForkStep .extB t)) ∧
      ForkState.extA ≠ ForkState.extB := by
  refine ⟨.toA, .toB, ?_, ?_, by decide⟩
  · intro _ h; cases h
  · intro _ h; cases h

/-- Countermodel 3: termination does not imply progress (a stuck state with obstruction `true`). -/
structure StuckState where
  obstructed : Bool
  deriving DecidableEq

def noSteps (_ _ : StuckState) : Prop := False

theorem termination_not_progress :
    Acc (fun b a => noSteps a b) ⟨true⟩ ∧ (⟨true⟩ : StuckState).obstructed = true ∧
      ¬ ∃ t, noSteps ⟨true⟩ t := by
  refine ⟨Acc.intro _ (fun _ h => nomatch h), rfl, ?_⟩
  rintro ⟨_, h⟩
  exact h

/-- Countermodel 4: progress does not imply termination (infinite chain on `Nat`). -/
def chainStep (n m : Nat) : Prop := m = n + 1

theorem progress_not_termination :
    (∀ n : Nat, ∃ m : Nat, chainStep n m) ∧
      ¬ Acc (fun b a => chainStep a b) 0 := by
  refine ⟨fun n => ⟨n + 1, rfl⟩, ?_⟩
  intro hacc
  have noAcc : ∀ n : Nat, Acc (fun b a => chainStep a b) n → False := by
    intro n hn
    induction hn with
    | intro k _ ih => exact ih (k + 1) rfl
  exact noAcc 0 hacc

/-- Countermodel 5: a repair-only strict decrease on `{p, q}` terminates yet is not confluent
(`{p, q} → {q}` and `{p, q} → {p}` yield distinct normal forms). -/
inductive ObsPair : Type
  | pq | onlyP | onlyQ
  deriving DecidableEq

inductive RepairStep : ObsPair → ObsPair → Prop
  | dropP : RepairStep .pq .onlyQ
  | dropQ : RepairStep .pq .onlyP

theorem repair_order_not_confluent :
    RepairStep .pq .onlyQ ∧ RepairStep .pq .onlyP ∧
      (∀ t, ¬ RepairStep .onlyQ t) ∧ (∀ t, ¬ RepairStep .onlyP t) ∧
      ObsPair.onlyQ ≠ ObsPair.onlyP := by
  refine ⟨.dropP, .dropQ, ?_, ?_, by decide⟩
  · intro _ h; cases h
  · intro _ h; cases h

/-- Countermodel 6: a confluent terminating system need not take a minimal extension
(direct step `e → ab` bypasses the smaller sufficient step `e → a → ab`). -/
inductive NonMinState : Type
  | e | a | ab
  deriving DecidableEq

inductive NonMinStep : NonMinState → NonMinState → Prop
  | toA : NonMinStep .e .a
  | toAB_direct : NonMinStep .e .ab
  | aToAB : NonMinStep .a .ab

theorem confluent_allows_nonminimal_step :
    NonMinStep .e .a ∧ NonMinStep .a .ab ∧ NonMinStep .e .ab ∧
      NonMinState.a ≠ NonMinState.ab :=
  ⟨.toA, .aToAB, .toAB_direct, by decide⟩

end AlephCore.TwoRulesObstructionAlgebra
