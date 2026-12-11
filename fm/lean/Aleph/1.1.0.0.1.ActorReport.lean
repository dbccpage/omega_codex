import Aleph.«1.1.0.0.0.AccountabilityInstances»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ActorReport.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.ActorReport

open WitnessedDifference.ProposalAdmissionBridge
open WitnessedDifference.AccountabilityInstances

/-- False means keep the current route. True means reroute. -/
def requiredAction (world : Bool) : Bool := world

def publicReport (_world : Bool) : Unit := ()

def inspectRoute (world : Bool) : Bool := world

def repeatPrice : Nat := 1
def inspectPrice : Nat := 3

theorem report_has_no_decoder : ¬ FactorsOnImage publicReport requiredAction :=
  equal_report_opposite_decision_no_decoder _ _ false true rfl (by decide)

theorem report_requires_ask (respond : Unit → Resp Bool)
    (correct : Correct publicReport requiredAction respond) :
    respond () = Resp.ask :=
  correct_asks_on_mixed _ _ respond correct false true rfl (by decide)

/-- Rereading has a single outcome. Inspection branches on the declared observation. -/
inductive Plan where
  | answer (reroute : Bool)
  | repeatReport (next : Plan)
  | inspect (ifFalse ifTrue : Plan)

def Plan.run : Plan → Bool → Bool
  | .answer action, _ => action
  | .repeatReport next, world => next.run world
  | .inspect ifFalse ifTrue, world =>
    if inspectRoute world then ifTrue.run world else ifFalse.run world

def Plan.cost : Plan → Bool → Nat
  | .answer _, _ => 0
  | .repeatReport next, world => repeatPrice + next.cost world
  | .inspect ifFalse ifTrue, world =>
    inspectPrice + (if inspectRoute world then ifTrue.cost world else ifFalse.cost world)

def Plan.solves (p : Plan) : Prop := ∀ world, p.run world = requiredAction world

def Plan.worstCost (p : Plan) : Nat := max (p.cost false) (p.cost true)

def inspectOnce : Plan := .inspect (.answer false) (.answer true)

theorem inspect_once_solves : inspectOnce.solves := by
  intro world
  cases world <;> rfl

theorem inspect_once_cost : inspectOnce.worstCost = inspectPrice := rfl

theorem correct_plan_pays_for_inspection (p : Plan) (good : p.solves) (world : Bool) :
    inspectPrice ≤ p.cost world := by
  induction p with
  | answer action =>
    have h0 := good false
    have h1 := good true
    cases action <;> simp [Plan.run, requiredAction] at h0 h1
  | repeatReport next ih =>
    exact Nat.le_trans (ih (fun w => good w)) (Nat.le_add_left _ _)
  | inspect no yes =>
    exact Nat.le_add_right _ _

theorem inspect_once_is_optimal (p : Plan) (good : p.solves) :
    inspectOnce.worstCost ≤ p.worstCost := by
  rw [inspect_once_cost]
  exact Nat.le_trans (correct_plan_pays_for_inspection p good false) (Nat.le_max_left _ _)

/-- The dispatch boundary receives a separate supplied permission decision. -/
def dispatch (permit : Option Bool) (action : Bool) : Option Bool :=
  if permit = some true then some action else none

theorem dispatch_iff_granted (permit : Option Bool) (action : Bool) :
    dispatch permit action = some action ↔ permit = some true := by
  cases permit with
  | none => simp [dispatch]
  | some allowed => cases allowed <;> simp [dispatch]

theorem resolved_action_has_no_permission_decoder :
    ¬ FactorsOnImage (fun s : Bool × Bool => inspectOnce.run s.1) Prod.snd :=
  equal_report_opposite_decision_no_decoder _ _ (false, false) (false, true) rfl (by decide)

end WitnessedDifference.ActorReport

#print axioms WitnessedDifference.ActorReport.report_has_no_decoder
#print axioms WitnessedDifference.ActorReport.report_requires_ask
#print axioms WitnessedDifference.ActorReport.inspect_once_solves
#print axioms WitnessedDifference.ActorReport.inspect_once_cost
#print axioms WitnessedDifference.ActorReport.correct_plan_pays_for_inspection
#print axioms WitnessedDifference.ActorReport.inspect_once_is_optimal
#print axioms WitnessedDifference.ActorReport.dispatch_iff_granted
#print axioms WitnessedDifference.ActorReport.resolved_action_has_no_permission_decoder
