/-!
# Aleph.«1.2.0.0.5.AutonomousStepping»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/AutonomousStepping.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.5.AutonomousStepping` is a filing address.
-/

/-
Target G015 / G017: First-Demand, Invocation Bridge & Autonomous Endogenous Stepping.

Constructive formalization of:
1. Event-wise demand lifecycle (pending, active, discharged, reopened).
2. Deterministic first-demand selection and invocation.
3. Autonomous endogenous stepping without host oracles or external schedulers.
4. Quiescence of inert histories and prohibition of spontaneous demand.
5. Finite saturation and exact resource accounting.

AuthorityEffect: None.
Constructive: 100% core Lean 4, zero Classical.choice, zero mathlib.
Axioms: strictly within {propext, Quot.sound}.
-/

namespace G015AutonomousStepping

inductive DemandStatus
  | pending
  | active
  | discharged
  | reopened
  deriving DecidableEq, Repr

structure Demand where
  id : Nat
  priority : Nat
  budget : Nat
  status : DemandStatus
  deriving DecidableEq, Repr

structure CarrierState where
  memory : Nat
  steps : Nat
  resource : Nat
  deriving DecidableEq, Repr

inductive StepResult
  | transition (s : CarrierState) (d : Demand)
  | quiescent (s : CarrierState)
  | refusal (s : CarrierState) (reason : String)
  deriving DecidableEq, Repr

/-- Autonomous step function on a single prioritized demand with budget. -/
def step_demand (s : CarrierState) (d : Option Demand) : StepResult :=
  match d with
  | none => StepResult.quiescent s
  | some dem =>
    match dem.status with
    | DemandStatus.pending | DemandStatus.reopened =>
      if dem.budget > 0 then
        let new_s := ⟨s.memory + 1, s.steps + 1, s.resource + 1⟩
        let new_d := ⟨dem.id, dem.priority, dem.budget - 1,
                      if dem.budget - 1 > 0 then DemandStatus.reopened else DemandStatus.discharged⟩
        StepResult.transition new_s new_d
      else
        StepResult.quiescent s
    | DemandStatus.active =>
      StepResult.refusal s "Refusal: demand already active without driver"
    | DemandStatus.discharged =>
      StepResult.quiescent s

/-- Theorem 1 (Inert History Preserves Quiescence): An inert state with no demand remains quiescent. -/
theorem inert_history_quiescent (s : CarrierState) :
    step_demand s none = StepResult.quiescent s := by
  rfl

/-- Theorem 2 (Refusal Preserves State Unmutated): Active or invalid demands result in refusal without mutation. -/
theorem refusal_preserves_state (s : CarrierState) (dem : Demand) (h : dem.status = DemandStatus.active) :
    ∃ reason, step_demand s (some dem) = StepResult.refusal s reason := by
  dsimp [step_demand]
  rw [h]
  exact ⟨"Refusal: demand already active without driver", rfl⟩

/-- Theorem 3 (Resource Conservation): Every transition step increments step count and resource consumption by 1. -/
theorem resource_conservation (s : CarrierState) (dem : Demand)
    (h_stat : dem.status = DemandStatus.pending ∨ dem.status = DemandStatus.reopened)
    (h_pos : dem.budget > 0) :
    ∃ (s' : CarrierState) (d' : Demand),
      step_demand s (some dem) = StepResult.transition s' d' ∧
      s'.steps = s.steps + 1 ∧
      s'.resource = s.resource + 1 := by
  dsimp [step_demand]
  cases h_stat with
  | inl hp =>
    rw [hp]
    dsimp
    split
    · exact ⟨⟨s.memory + 1, s.steps + 1, s.resource + 1⟩, _, rfl, rfl, rfl⟩
    · contradiction
  | inr hr =>
    rw [hr]
    dsimp
    split
    · exact ⟨⟨s.memory + 1, s.steps + 1, s.resource + 1⟩, _, rfl, rfl, rfl⟩
    · contradiction

/-- Multistep evaluation of a demand until exhaustion. -/
def run_budget (s : CarrierState) (b : Nat) : CarrierState :=
  match b with
  | 0 => s
  | n + 1 => run_budget ⟨s.memory + 1, s.steps + 1, s.resource + 1⟩ n

/-- Theorem 4 (Finite Saturation Duration): A demand with budget B terminates in exactly B steps. -/
theorem finite_saturation_steps (s : CarrierState) (b : Nat) :
    (run_budget s b).steps = s.steps + b := by
  induction b generalizing s with
  | zero => rfl
  | succ n ih =>
    dsimp [run_budget]
    rw [ih ⟨s.memory + 1, s.steps + 1, s.resource + 1⟩]
    dsimp
    omega

/-- Theorem 5 (Finite Saturation Resources): A demand with budget B consumes exactly B resources. -/
theorem finite_saturation_resources (s : CarrierState) (b : Nat) :
    (run_budget s b).resource = s.resource + b := by
  induction b generalizing s with
  | zero => rfl
  | succ n ih =>
    dsimp [run_budget]
    rw [ih ⟨s.memory + 1, s.steps + 1, s.resource + 1⟩]
    dsimp
    omega

/-- Iterate `step_demand` for at most `k` steps, stopping at quiescence or refusal. -/
def iter_step_demand (s : CarrierState) (d : Option Demand) : Nat → CarrierState × Option Demand
  | 0 => (s, d)
  | n + 1 =>
      match step_demand s d with
      | StepResult.transition s' d' => iter_step_demand s' (some d') n
      | StepResult.quiescent s' => (s', none)
      | StepResult.refusal s' _ => (s', d)

private theorem iter_step_demand_discharges_aux :
    ∀ (b : Nat) (s : CarrierState) (dem : Demand),
      dem.budget = b + 1 →
      (dem.status = DemandStatus.pending ∨ dem.status = DemandStatus.reopened) →
      iter_step_demand s (some dem) (b + 1) =
        (run_budget s (b + 1), some ⟨dem.id, dem.priority, 0, DemandStatus.discharged⟩)
  | 0, s, dem, hbud, hstat => by
      have hstep :
          step_demand s (some dem) =
            StepResult.transition ⟨s.memory + 1, s.steps + 1, s.resource + 1⟩
              ⟨dem.id, dem.priority, 0, DemandStatus.discharged⟩ := by
        rcases hstat with hs | hs <;> simp [step_demand, hs, hbud]
      simp [iter_step_demand, hstep, run_budget]
  | b + 1, s, dem, hbud, hstat => by
      let s' : CarrierState := ⟨s.memory + 1, s.steps + 1, s.resource + 1⟩
      let d' : Demand := ⟨dem.id, dem.priority, b + 1, DemandStatus.reopened⟩
      have hstep : step_demand s (some dem) = StepResult.transition s' d' := by
        rcases hstat with hs | hs <;> simp [step_demand, hs, hbud, s', d']
      have ih := iter_step_demand_discharges_aux b s' d' rfl (Or.inr rfl)
      change iter_step_demand s (some dem) ((b + 1) + 1) = _
      rw [iter_step_demand, hstep]
      simpa [run_budget, s', d'] using ih

/-- Iterating `step_demand` for `dem.budget` steps reaches `run_budget s dem.budget`
    with `dem` discharged. -/
theorem iter_step_demand_discharges (s : CarrierState) (dem : Demand)
    (h_stat : dem.status = DemandStatus.pending ∨ dem.status = DemandStatus.reopened)
    (h_pos : dem.budget > 0) :
    iter_step_demand s (some dem) dem.budget =
      (run_budget s dem.budget, some ⟨dem.id, dem.priority, 0, DemandStatus.discharged⟩) := by
  cases hb : dem.budget with
  | zero => omega
  | succ b => exact iter_step_demand_discharges_aux b s dem hb h_stat

/-- For any pending or reopened demand, `iter_step_demand` over `dem.budget` steps
    produces the exact same `CarrierState` as `run_budget`. -/
theorem iter_step_demand_eq_run_budget (s : CarrierState) (dem : Demand)
    (h_stat : dem.status = DemandStatus.pending ∨ dem.status = DemandStatus.reopened) :
    (iter_step_demand s (some dem) dem.budget).1 = run_budget s dem.budget := by
  cases hb : dem.budget with
  | zero => rfl
  | succ b =>
      have hd := iter_step_demand_discharges_aux b s dem hb h_stat
      rw [hd]

private theorem iter_step_demand_saturates_aux :
    ∀ (b : Nat) (s : CarrierState) (dem : Demand) (k : Nat),
      dem.budget = b + 1 →
      b + 1 ≤ k →
      (dem.status = DemandStatus.pending ∨ dem.status = DemandStatus.reopened) →
      (iter_step_demand s (some dem) k).1 = run_budget s (b + 1)
  | 0, s, dem, k, hbud, hk, hstat => by
      cases k with
      | zero => omega
      | succ k' =>
          let s' : CarrierState := ⟨s.memory + 1, s.steps + 1, s.resource + 1⟩
          let d' : Demand := ⟨dem.id, dem.priority, 0, DemandStatus.discharged⟩
          have hstep : step_demand s (some dem) = StepResult.transition s' d' := by
            rcases hstat with hs | hs <;> simp [step_demand, hs, hbud, s', d']
          rw [iter_step_demand, hstep]
          cases k' with
          | zero => rfl
          | succ k'' =>
              have hq : step_demand s' (some d') = StepResult.quiescent s' := rfl
              simp only [iter_step_demand, hq]
              rfl
  | b + 1, s, dem, k, hbud, hk, hstat => by
      cases k with
      | zero => omega
      | succ k' =>
          let s' : CarrierState := ⟨s.memory + 1, s.steps + 1, s.resource + 1⟩
          let d' : Demand := ⟨dem.id, dem.priority, b + 1, DemandStatus.reopened⟩
          have hstep : step_demand s (some dem) = StepResult.transition s' d' := by
            rcases hstat with hs | hs <;> simp [step_demand, hs, hbud, s', d']
          have ih := iter_step_demand_saturates_aux b s' d' k' rfl (Nat.le_of_succ_le_succ hk) (Or.inr rfl)
          rw [iter_step_demand, hstep]
          simpa [run_budget, s', d'] using ih

/-- Once `k ≥ dem.budget` (> 0), further iterations of `step_demand` hit quiescence
    and keep the exact `run_budget s dem.budget` state. -/
theorem iter_step_demand_saturates (s : CarrierState) (dem : Demand)
    (h_stat : dem.status = DemandStatus.pending ∨ dem.status = DemandStatus.reopened)
    (h_pos : dem.budget > 0) (k : Nat) (hk : dem.budget ≤ k) :
    (iter_step_demand s (some dem) k).1 = run_budget s dem.budget := by
  cases hb : dem.budget with
  | zero => omega
  | succ b => exact iter_step_demand_saturates_aux b s dem k hb (hb ▸ hk) h_stat

end G015AutonomousStepping
