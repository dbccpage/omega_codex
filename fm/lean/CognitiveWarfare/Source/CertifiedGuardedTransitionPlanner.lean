/-! A finite planner boundary: accept a state-changing plan only with a checked
receipt, otherwise return the untouched initial state and a typed refusal. -/

namespace CertifiedGuardedTransitionPlanner

inductive RefusalReason where
  | initialUnsafe
  | invariantRejected
  | budgetExceeded
  | goalNotReached
deriving Repr, DecidableEq

structure Receipt (State : Type) where
  initial : State
  final : State
  spent : Nat
  safe_final : Prop
  achieved : Prop
  within_budget : Prop

inductive Decision (State : Type) where
  | accepted (receipt : Receipt State)
  | refused (reason : RefusalReason) (returned : State)

def guardedRun {State Action : Type} (step : Action → State → State)
    (safe : State → Bool) : State → List Action → State
  | state, [] => state
  | state, action :: rest =>
      let proposed := step action state
      let next := if safe proposed then proposed else state
      guardedRun step safe next rest

theorem guardedRun_safe {State Action : Type} (step : Action → State → State)
    (safe : State → Bool) (state : State) (word : List Action)
    (initial : safe state = true) : safe (guardedRun step safe state word) = true := by
  induction word generalizing state with
  | nil => simpa [guardedRun]
  | cons action rest ih =>
      simp only [guardedRun]
      split <;> rename_i admitted
      · exact ih _ admitted
      · exact ih _ initial

def spent {Action : Type} (cost : Action → Nat) : List Action → Nat
  | [] => 0
  | action :: rest => cost action + spent cost rest

def Budgeted {Action : Type} (cost : Action → Nat) : Nat → List Action → Prop
  | _, [] => True
  | budget, action :: rest => cost action ≤ budget ∧ Budgeted cost (budget - cost action) rest

theorem spent_within_budget {Action : Type} (cost : Action → Nat)
    (budget : Nat) (word : List Action) (admitted : Budgeted cost budget word) :
    spent cost word ≤ budget := by
  induction word generalizing budget with
  | nil => simp [spent]
  | cons action rest ih =>
      obtain ⟨stepCost, restBudget⟩ := admitted
      simp only [spent]
      have tail := ih (budget - cost action) restBudget
      omega

/-- Validate an externally proposed finite plan before committing it. The caller
must provide a pure preview. This function never returns a changed state on any
refusal branch. -/
def certify {State : Type} (initial : State) (budget : Nat)
    (safe goal : State → Bool) (preview : Option (State × Nat)) : Decision State :=
  if safe initial = false then
    .refused .initialUnsafe initial
  else match preview with
    | none => .refused .goalNotReached initial
    | some (final, spent) =>
      if safe final = false then .refused .invariantRejected initial
      else if spent ≤ budget then
        if goal final = true then
          .accepted ⟨initial, final, spent, safe final = true, goal final = true, spent ≤ budget⟩
        else .refused .goalNotReached initial
      else .refused .budgetExceeded initial

theorem accepted_contract {State : Type} (initial : State) (budget : Nat)
    (safe goal : State → Bool) (preview : Option (State × Nat))
    (receipt : Receipt State)
    (accepted : certify initial budget safe goal preview = .accepted receipt) :
    receipt.initial = initial ∧ receipt.safe_final ∧ receipt.achieved ∧ receipt.within_budget := by
  by_cases initialUnsafe : safe initial = false
  · simp [certify, initialUnsafe] at accepted
  · cases preview with
  | none => simp [certify, initialUnsafe] at accepted
  | some result =>
      obtain ⟨final, spent⟩ := result
      by_cases finalUnsafe : safe final = false
      · simp [certify, initialUnsafe, finalUnsafe] at accepted
      by_cases affordable : spent ≤ budget
      · by_cases reached : goal final = true
        · simp [certify, initialUnsafe, finalUnsafe, affordable, reached] at accepted
          cases accepted
          exact ⟨rfl, trivial, trivial, trivial⟩
        · simp [certify, initialUnsafe, finalUnsafe, affordable, reached] at accepted
      · simp [certify, initialUnsafe, finalUnsafe, affordable] at accepted

theorem refusal_preserves_state {State : Type} (initial : State) (budget : Nat)
    (safe goal : State → Bool) (preview : Option (State × Nat))
    (reason : RefusalReason) (returned : State)
    (refused : certify initial budget safe goal preview = .refused reason returned) :
    returned = initial := by
  by_cases initialUnsafe : safe initial = false
  · simp [certify, initialUnsafe] at refused
    exact refused.2.symm
  · cases preview with
  | none =>
      simp [certify, initialUnsafe] at refused
      exact refused.2.symm
  | some result =>
      cases result with
      | mk final spent =>
          by_cases finalUnsafe : safe final = false
          · simp [certify, initialUnsafe, finalUnsafe] at refused
            exact refused.2.symm
          by_cases affordable : spent ≤ budget
          · by_cases reached : goal final = true
            · simp [certify, initialUnsafe, finalUnsafe, affordable, reached] at refused
            · simp [certify, initialUnsafe, finalUnsafe, affordable, reached] at refused
              exact refused.2.symm
          · simp [certify, initialUnsafe, finalUnsafe, affordable] at refused
            exact refused.2.symm

/-- Every possible continuation of the selected action must be safe and win
    within the remaining budget. An empty outcome list cannot certify a step. -/
inductive SafeBudgetReach {State Action : Type}
    (outcomes : State → Action → List State) (cost : Action → Nat)
    (safe goal : State → Bool) (choose : State → Option Action) : State → Nat → Prop where
  | done {s budget} : safe s = true → goal s = true →
      SafeBudgetReach outcomes cost safe goal choose s budget
  | act {s budget a} : safe s = true → choose s = some a → outcomes s a ≠ [] → cost a ≤ budget →
      (∀ next, next ∈ outcomes s a →
        SafeBudgetReach outcomes cost safe goal choose next (budget - cost a)) →
      SafeBudgetReach outcomes cost safe goal choose s budget

/-- The selected Bellman rows suffice for guarded reachability. Strictly
    positive charges allow induction on the certified natural cost bound. -/
theorem guarded_policy_reaches_goal {State Action : Type}
    (outcomes : State → Action → List State) (cost : Action → Nat)
    (safe goal : State → Bool) (value : State → Option Nat) (choose : State → Option Action)
    (rows : ∀ s n, value s = some n → safe s = true ∧
      (goal s = true ∨ ∃ a, choose s = some a ∧ outcomes s a ≠ [] ∧
        0 < cost a ∧ cost a ≤ n ∧
        ∀ next, next ∈ outcomes s a → ∃ m, value next = some m ∧ m ≤ n - cost a))
    (budget : Nat) (s : State) (covered : ∃ n, value s = some n ∧ n ≤ budget) :
    SafeBudgetReach outcomes cost safe goal choose s budget := by
  induction budget using Nat.strongRecOn generalizing s with
  | ind budget ih =>
      obtain ⟨n, valueAt, bound⟩ := covered
      obtain ⟨safeAt, done | ⟨a, chosen, enabled, positive, affordable, children⟩⟩ := rows s n valueAt
      · exact .done safeAt done
      · refine .act safeAt chosen enabled (by omega) ?_
        intro next possible
        obtain ⟨m, childValue, childBound⟩ := children next possible
        exact ih (budget - cost a) (by omega) next ⟨m, childValue, by omega⟩

#print axioms guardedRun_safe
#print axioms spent_within_budget
#print axioms accepted_contract
#print axioms refusal_preserves_state
#print axioms guarded_policy_reaches_goal

end CertifiedGuardedTransitionPlanner
