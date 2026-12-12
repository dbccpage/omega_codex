import Derivation.Erasure
import Derivation.Ext
import Aleph.«1.2.0.0.28.Ignition»
import Aleph.«1.2.0.0.5.AutonomousStepping»

/-!
# Aleph.«0.3.5.0.6.SupplyAndDemand»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/SupplyAndDemand.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. AutonomousStepping is not a lake root. It also imports pfp Derivation modules, which declare the same Derivation names as Aleph.«0.0.2.3.3.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

/-! Two historical state types and the input that drives each replay. -/
set_option autoImplicit false
namespace OmegaCodexEschaton.SupplyAndDemand
open Derivation

theorem supply_history (history : List Event) (only : Ignition.AllSupply history) (r : Regime) :
    replayE history r = some r := Ignition.inert_history history only r

theorem empty_results (i : Inst) (d e : Nat) :
    ¬ derivable genesis i ∧ collapsed genesis d e :=
  ⟨genesis_underivable i, collapsed_of_no_insts genesis rfl d e⟩

theorem empty_schedules :
    replayE [.supply 0] genesis = some genesis ∧
    replayE (Ignition.block genesis) genesis = some (Ignition.blockState genesis) ∧
    Ignition.blockState genesis ≠ genesis := by
  apply Ignition.idle_and_active_both_lawful
  refine ⟨?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [genesis]
  · simp [genesis]

theorem new_datum_criterion {r : Regime} (wf : r.wf) (rules : r.rules = []) (a : Nat) :
    collapsed (Ignition.grow r) a r.data ↔ ¬ Ignition.Mentioned r a :=
  Ignition.grow_demand_iff wf rules a

theorem duplicate_erases (t : TRegime) (token : Nat) (present : token ∈ t.tokens) :
    eraseEvent t (.admitDatum token) = .supply token ∧
      (replayT [.admitDatum token] t).map TRegime.erase = some t.erase := by
  refine ⟨by simp [eraseEvent, present], ?_⟩
  rw [erase_replay]
  simp [eraseHistory, eraseEvent, stepT, present, replayE, stepE]

theorem mention_ext {r s : Regime} (same : RegimeExt r s) (d : Nat) :
    Ignition.Mentioned r d ↔ Ignition.Mentioned s d := by
  constructor
  · rintro ⟨p, hp, hd⟩
    exact ⟨p, (same.2.2.1 p).mp hp, hd⟩
  · rintro ⟨p, hp, hd⟩
    exact ⟨p, (same.2.2.1 p).mpr hp, hd⟩

open G015AutonomousStepping

/-- A supplied policy resubmits the returned demand up to the given fuel. -/
def drive : Nat → CarrierState → Option Demand → CarrierState
  | 0, s, _ => s
  | n + 1, s, d =>
    match step_demand s d with
    | .transition next ticket => drive n next (some ticket)
    | .quiescent stopped | .refusal stopped _ => stopped

theorem no_ticket (fuel : Nat) (s : CarrierState) : drive fuel s none = s := by
  cases fuel <;> rfl

theorem drive_budget (s : CarrierState) (number priority : Nat) (status : DemandStatus)
    (eligible : status = .pending ∨ status = .reopened) (b : Nat) :
    drive b s (some ⟨number, priority, b, status⟩) = run_budget s b := by
  induction b generalizing s status with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rcases eligible with rfl | rfl <;> rfl
    | succ k =>
      rcases eligible with rfl | rfl <;>
        exact ih _ .reopened (Or.inr rfl)

theorem scheduled_counts (s : CarrierState) (number priority budget : Nat) :
    let result := drive budget s (some ⟨number, priority, budget, .pending⟩)
    result.steps = s.steps + budget ∧ result.resource = s.resource + budget := by
  dsimp only
  rw [drive_budget s number priority .pending (Or.inl rfl)]
  exact ⟨finite_saturation_steps s budget, finite_saturation_resources s budget⟩

#print axioms supply_history
#print axioms empty_results
#print axioms empty_schedules
#print axioms new_datum_criterion
#print axioms duplicate_erases
#print axioms mention_ext
#print axioms drive
#print axioms no_ticket
#print axioms drive_budget
#print axioms scheduled_counts

end OmegaCodexEschaton.SupplyAndDemand
