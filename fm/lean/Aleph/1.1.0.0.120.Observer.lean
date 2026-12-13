import Aleph.«1.1.0.0.11.Difference»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/Observer.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Retention and observer layers

Presentation, memory, and evaluation are separate declared structures. An
evaluator verdict is not an authority grant.
-/

namespace WitnessedDifference

structure Retention (State Mark : Type _) where
  encode : State → Mark
  «recall» : Mark → State
  encode_recall : ∀ mark, encode («recall» mark) = mark

namespace Retention

def retain {State Mark : Type _} (R : Retention State Mark) : State → State :=
  fun state => R.recall (R.encode state)

@[simp] theorem encode_retain {State Mark : Type _}
    (R : Retention State Mark) (state : State) :
    R.encode (R.retain state) = R.encode state := by
  unfold retain
  rw [R.encode_recall]

@[simp] theorem retain_idempotent {State Mark : Type _}
    (R : Retention State Mark) (state : State) :
    R.retain (R.retain state) = R.retain state := by
  unfold retain
  rw [R.encode_recall]

end Retention

structure Presentation (World Report : Type _) where
  present : World → Report

structure Memory (Report Trace : Type _) where
  store : Report → Trace
  retrieve : Trace → Option Report
  retrieve_store : ∀ report, retrieve (store report) = some report

structure Evaluator (Report Verdict : Type _) where
  evaluate : Report → Verdict
  accepts : Verdict → Bool

structure ObserverPacket
    (World Report Trace Verdict : Type _) where
  presentation : Presentation World Report
  memory : Memory Report Trace
  evaluator : Evaluator Report Verdict

namespace ObserverPacket

def report {World Report Trace Verdict : Type _}
    (O : ObserverPacket World Report Trace Verdict) : World → Report :=
  O.presentation.present

@[simp] theorem report_reaccessible
    {World Report Trace Verdict : Type _}
    (O : ObserverPacket World Report Trace Verdict) (world : World) :
    O.memory.retrieve (O.memory.store (O.report world)) =
      some (O.report world) := by
  exact O.memory.retrieve_store (O.report world)

end ObserverPacket

inductive EvaluationStatus where
  | accept
  | refuse
  | reject
  deriving DecidableEq, Repr

/-!
`ObservationReceipt` records whatever status the evaluator returned. The type
does not silently turn refusal or rejection into acceptance.
-/
structure ObservationReceipt (World Report Trace : Type _) where
  observer : ObserverPacket World Report Trace EvaluationStatus
  world : World
  report : Report
  trace : Trace
  status : EvaluationStatus
  report_eq : report = observer.report world
  trace_eq : trace = observer.memory.store report
  status_eq : status = observer.evaluator.evaluate report

namespace ObservationReceipt

@[simp] theorem report_reaccessible
    {World Report Trace : Type _}
    (receipt : ObservationReceipt World Report Trace) :
    receipt.observer.memory.retrieve receipt.trace = some receipt.report := by
  rw [receipt.trace_eq]
  exact receipt.observer.memory.retrieve_store receipt.report

end ObservationReceipt

/-!
An accepted observation is a general receipt plus evidence that its actual
evaluator result is `accept`. This proof field prevents refusal and rejection
receipts from inhabiting the type.
-/
structure AcceptedObservation (World Report Trace : Type _) where
  receipt : ObservationReceipt World Report Trace
  accepted : receipt.status = .accept

namespace AcceptedObservation

theorem status_ne_refuse
    {World Report Trace : Type _}
    (observation : AcceptedObservation World Report Trace) :
    observation.receipt.status ≠ .refuse := by
  rw [observation.accepted]
  simp

theorem status_ne_reject
    {World Report Trace : Type _}
    (observation : AcceptedObservation World Report Trace) :
    observation.receipt.status ≠ .reject := by
  rw [observation.accepted]
  simp

end AcceptedObservation

structure AuthorityPolicy (Report : Type _) where
  authorized : Report → Prop

def AcceptedBy {Report Verdict : Type _}
    (E : Evaluator Report Verdict) (report : Report) : Prop :=
  E.accepts (E.evaluate report) = true

def acceptingUnitEvaluator : Evaluator Unit Bool where
  evaluate := fun _ => true
  accepts := fun verdict => verdict

def denyingUnitAuthority : AuthorityPolicy Unit where
  authorized := fun _ => False

theorem acceptance_does_not_entail_authority :
    ∃ (E : Evaluator Unit Bool) (A : AuthorityPolicy Unit) (report : Unit),
      AcceptedBy E report ∧ ¬ A.authorized report := by
  refine ⟨acceptingUnitEvaluator, denyingUnitAuthority, (), ?_, ?_⟩
  · rfl
  · simp [denyingUnitAuthority]

theorem presentation_blind_spot
    {State Report Output : Type _}
    (present : State → Report) {left right : State}
    (_hdistinct : left ≠ right)
    (hsame : present left = present right)
    (evaluate : Report → Output) :
    evaluate (present left) = evaluate (present right) := by
  exact congrArg evaluate hsame

/-- Coherence condition pairing a three-valued evaluator with its Boolean `accepts` predicate. -/
def Evaluator.StatusAligned {Report : Type _}
    (E : Evaluator Report EvaluationStatus) : Prop :=
  ∀ s : EvaluationStatus, E.accepts s = true ↔ s = .accept

/-- Under an aligned evaluator, every `AcceptedObservation` satisfies `AcceptedBy`. -/
theorem AcceptedObservation.acceptedBy_of_aligned
    {World Report Trace : Type _}
    (obs : AcceptedObservation World Report Trace)
    (halign : obs.receipt.observer.evaluator.StatusAligned) :
    AcceptedBy obs.receipt.observer.evaluator obs.receipt.report := by
  dsimp [AcceptedBy]
  rw [← obs.receipt.status_eq]
  exact (halign obs.receipt.status).mpr obs.accepted

/-- Under an aligned evaluator, `receipt.status = .accept` holds iff `AcceptedBy` holds on its report. -/
theorem ObservationReceipt.status_accept_iff_acceptedBy_of_aligned
    {World Report Trace : Type _}
    (r : ObservationReceipt World Report Trace)
    (halign : r.observer.evaluator.StatusAligned) :
    r.status = .accept ↔ AcceptedBy r.observer.evaluator r.report := by
  dsimp [AcceptedBy]
  rw [← r.status_eq]
  exact (halign r.status).symm

/-- Construct an `AcceptedObservation` for a world whenever an aligned evaluator accepts its report. -/
def AcceptedObservation.ofAcceptedBy
    {World Report Trace : Type _}
    (obs : ObserverPacket World Report Trace EvaluationStatus)
    (world : World)
    (halign : obs.evaluator.StatusAligned)
    (hacc : AcceptedBy obs.evaluator (obs.report world)) :
    AcceptedObservation World Report Trace :=
  let report := obs.report world
  { receipt :=
      { observer := obs
        world := world
        report := report
        trace := obs.memory.store report
        status := obs.evaluator.evaluate report
        report_eq := rfl
        trace_eq := rfl
        status_eq := rfl }
    accepted := (halign (obs.evaluator.evaluate report)).mp hacc }

/-- Equivalence between inhabiting `AcceptedObservation` at a world and `AcceptedBy` under an aligned evaluator. -/
theorem acceptedObservation_nonempty_iff_acceptedBy_of_aligned
    {World Report Trace : Type _}
    (obs : ObserverPacket World Report Trace EvaluationStatus)
    (world : World)
    (halign : obs.evaluator.StatusAligned) :
    (∃ a : AcceptedObservation World Report Trace,
      a.receipt.observer = obs ∧ a.receipt.world = world) ↔
      AcceptedBy obs.evaluator (obs.report world) := by
  constructor
  · rintro ⟨a, hobs, hw⟩
    have hacc := a.acceptedBy_of_aligned (by rw [hobs]; exact halign)
    rw [a.receipt.report_eq, hobs, hw] at hacc
    exact hacc
  · intro hacc
    exact ⟨AcceptedObservation.ofAcceptedBy obs world halign hacc, rfl, rfl⟩

end WitnessedDifference
