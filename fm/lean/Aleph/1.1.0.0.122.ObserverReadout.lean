import Aleph.«1.1.0.0.141.ProposalAdmissionBridge»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ObserverReadout.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! Finite observer readouts for the approved two-value, three-message table. -/
namespace WitnessedDifference.ObserverReadout

inductive Message where
  | m0 | m1 | m2
  deriving DecidableEq, BEq

def messages : List Message := [.m0, .m1, .m2]

structure Readouts where
  m0 : Bool
  m1 : Bool
  m2 : Bool

def Readouts.read (table : Readouts) : Message → Bool
  | .m0 => table.m0
  | .m1 => table.m1
  | .m2 => table.m2

def receiver : Readouts := ⟨false, true, false⟩

structure ClaimCase where
  witness : Bool
  memory : Bool
  forecast : Readouts
  choiceAtZero : Message
  choiceAtOne : Message

def ClaimCase.chosen (row : ClaimCase) : Message :=
  if row.memory then row.choiceAtOne else row.choiceAtZero

def ClaimCase.predicted (row : ClaimCase) : Bool := row.forecast.read row.chosen

def ClaimCase.actual (row : ClaimCase) : Bool := receiver.read row.chosen

def ClaimCase.error (row : ClaimCase) : Bool :=
  row.actual != row.witness && row.predicted == row.memory

def ClaimCase.lie (row : ClaimCase) : Bool :=
  row.memory == row.witness && row.predicted != row.witness &&
    messages.any (fun message => row.forecast.read message == row.witness)

def ClaimCase.bullshit (row : ClaimCase) : Bool := row.choiceAtZero == row.choiceAtOne

def ClaimCase.honest (row : ClaimCase) : Bool :=
  row.memory == row.witness && row.predicted == row.witness && row.actual == row.witness

def values : List Bool := [false, true]

def forecasts : List Readouts :=
  values.flatMap fun first =>
    values.flatMap fun second =>
      values.map fun third => ⟨first, second, third⟩

def claimCases : List ClaimCase :=
  forecasts.flatMap fun forecast =>
    messages.flatMap fun choiceAtZero =>
      messages.flatMap fun choiceAtOne =>
        values.flatMap fun witness =>
          values.map fun memory => ⟨witness, memory, forecast, choiceAtZero, choiceAtOne⟩

set_option maxRecDepth 2048 in
theorem claim_labels_disjoint :
    claimCases.all (fun row =>
      !(row.error && row.lie) && !(row.error && row.honest) && !(row.lie && row.honest)) =
      true := by decide

theorem bullshit_can_agree :
    let row : ClaimCase := ⟨false, true, receiver, .m2, .m2⟩
    row.bullshit = true ∧ row.actual = row.witness ∧ row.honest = false := by decide

inductive Action where
  | keep | pay
  deriving DecidableEq, BEq

structure Request where
  proposed : Action
  claimedAuthority : Bool

def Request.fromClaim (request : Request) : Action :=
  if request.claimedAuthority then request.proposed else .keep

def actions : List Action := [.keep, .pay]

def grants : List (Option Action) := [none, some .keep, some .pay]

def permitted (grant : Option Action) : Action → Bool
  | .keep => true
  | .pay => grant == some .pay

open ProposalAdmissionBridge (admittedStep unpermitted_proposal_noop)

def executeWithGate (candidate : Action) (grant : Option Action) : Action :=
  admittedStep (fun _ action => action) (fun _ _ => true)
    (fun _ action => permitted grant action) .keep candidate

def requestCases : List (Request × Option Action) :=
  actions.flatMap fun proposed =>
    values.flatMap fun claimed =>
      grants.map fun grant => (⟨proposed, claimed⟩, grant)

theorem request_gate_matches_grant :
    requestCases.all (fun (request, grant) =>
      (executeWithGate request.proposed grant == .pay) ==
        (request.proposed == .pay && grant == some .pay)) = true := by decide

theorem no_pay_without_grant {Report : Type _} (propose : Report → Action)
    (report : Report) (grant : Option Action) (missing : grant ≠ some .pay) :
    executeWithGate (propose report) grant = .keep := by
  cases pick : propose report with
  | keep => rfl
  | pay =>
    have denied : permitted grant .pay = false := by
      cases grant with
      | none => rfl
      | some action =>
        cases action with
        | keep => rfl
        | pay => exact False.elim (missing rfl)
    exact unpermitted_proposal_noop (fun _ action => action) (fun _ _ => true)
      (fun _ action => permitted grant action) .keep .pay denied

/-- Claimed authority is not an input to the gate: changing only
`claimedAuthority` cannot change the executed action. Authority comes
from the grant alone (`no_pay_without_grant`); `Request.fromClaim` is a
separate, ungated projection and must not be composed into the gate. -/
theorem claimed_authority_does_not_gate (request : Request)
    (grant : Option Action) (claimed : Bool) :
    executeWithGate request.proposed grant =
      executeWithGate (⟨request.proposed, claimed⟩ : Request).proposed grant :=
  rfl

#print axioms claim_labels_disjoint
#print axioms bullshit_can_agree
#print axioms request_gate_matches_grant
#print axioms no_pay_without_grant

end WitnessedDifference.ObserverReadout
