def schemaId : String := "DDC-TAPE-PACKET-v1.0"
def schemaTitle : String := "Discrete Deformation Calculus (DDC) Tape Execution Packet"
def authorityEffect : Option String := none
def referenceMonograph : String := "omega_engine_discrete_deformation_calculus"
def doi : String := "10.5281/zenodo.pending"

inductive Letter where
  | E
  | R
  | C
  | I
  | Lambda
  | D
  | M
  | T
  deriving DecidableEq, Repr

inductive ControlState where
  | Open
  | Refused
  | Terminalized
  deriving DecidableEq, Repr

inductive DiagnosticClass where
  | EXACT
  | CLOSED
  | ACTIVE
  | INADEQUATE
  deriving DecidableEq, Repr

abbrev Scalar := Int

structure State where
  carrier : String
  residual : List Scalar
  phi : Scalar
  gamma : Scalar
  adequate : Bool
  deriving Repr, DecidableEq

def State.IsExact (s : State) : Prop :=
  s.adequate = true ∧ s.gamma = 0 ∧ s.phi = 0

def State.IsClosed (s : State) : Prop :=
  s.adequate = true ∧ s.gamma = 0 ∧ 0 < s.phi

def State.IsActive (s : State) : Prop :=
  0 < s.gamma

def State.IsInadequate (s : State) : Prop :=
  s.adequate = false

def classify (s : State) : DiagnosticClass :=
  if s.adequate = false then
    .INADEQUATE
  else if s.gamma > 0 then
    .ACTIVE
  else if s.gamma = 0 then
    if s.phi = 0 then
      .EXACT
    else if s.phi > 0 then
      .CLOSED
    else
      .INADEQUATE
  else
    .INADEQUATE

def allows : DiagnosticClass → Letter → Bool
  | .EXACT, .E => true
  | .EXACT, .T => true
  | .EXACT, .I => true
  | .CLOSED, .R => true
  | .CLOSED, .Lambda => true
  | .CLOSED, .T => true
  | .CLOSED, .I => true
  | .ACTIVE, .R => true
  | .ACTIVE, .C => true
  | .ACTIVE, .D => true
  | .ACTIVE, .M => true
  | .ACTIVE, .I => true
  | .INADEQUATE, .Lambda => true
  | .INADEQUATE, .M => true
  | .INADEQUATE, .C => true
  | .INADEQUATE, .I => true
  | _, _ => false

def allowedLetters : DiagnosticClass → List Letter
  | .EXACT => [.E, .T, .I]
  | .CLOSED => [.R, .Lambda, .T, .I]
  | .ACTIVE => [.R, .C, .D, .M, .I]
  | .INADEQUATE => [.Lambda, .M, .C, .I]

structure Witness where
  receipt : Bool
  loss_ledger : Bool
  lift_licence : Bool
  reason : Option String
  deriving Repr, DecidableEq

def Witness.satisfies (w : Witness) : Letter → Bool
  | .E => w.receipt
  | .R => w.loss_ledger
  | .Lambda => w.lift_licence
  | .M => Option.isSome w.reason
  | .T => w.receipt && w.loss_ledger
  | _ => true

structure Step where
  letter : Letter
  after : State
  witness : Witness
  deriving Repr, DecidableEq

def Step.Admissible (st : Step) (before : State) : Prop :=
  allows (classify before) st.letter = true ∧
  Witness.satisfies st.witness st.letter = true

def ControlState.step : ControlState → Letter → ControlState
  | _, .M => .Refused
  | _, .T => .Terminalized
  | c, _ => c

structure DriverTape where
  name : String
  letters : List Letter
  deriving Repr, DecidableEq

def autopoieticTape : DriverTape :=
  { name := "autopoietic", letters := [.C, .R, .E, .I, .T] }

def refusalTape : DriverTape :=
  { name := "refusal", letters := [.C, .R, .M, .T] }

def selfExaminationTape : DriverTape :=
  { name := "self_examination", letters := [.C, .R, .Lambda, .I, .T] }

def allopoieticTape : DriverTape :=
  { name := "allopoietic", letters := [.D, .I, .T] }

structure Packet where
  packet_id : String
  genesis_carrier : String
  initial_state : State
  steps : List Step
  terminal_control : ControlState
  merkle_digest : String
  deriving Repr, DecidableEq

def Packet.controlTrace (p : Packet) : ControlState :=
  p.steps.foldl (fun c st => ControlState.step c st.letter) .Open

def Packet.WellFormed (p : Packet) : Prop :=
  p.terminal_control = p.controlTrace

def allLetters : List Letter :=
  [.E, .R, .C, .I, .Lambda, .D, .M, .T]

def controlStates : List ControlState :=
  [.Open, .Refused, .Terminalized]

def diagnosticClasses : List DiagnosticClass :=
  [.EXACT, .CLOSED, .ACTIVE, .INADEQUATE]

def driverTapes : List DriverTape :=
  [autopoieticTape, refusalTape, selfExaminationTape, allopoieticTape]

theorem allLetters_length : allLetters.length = 8 := rfl

theorem controlStates_length : controlStates.length = 3 := rfl

theorem diagnosticClasses_length : diagnosticClasses.length = 4 := rfl

theorem driverTapes_length : driverTapes.length = 4 := rfl

theorem autopoieticTape_letters :
    autopoieticTape.letters = [.C, .R, .E, .I, .T] := rfl

theorem refusalTape_letters :
    refusalTape.letters = [.C, .R, .M, .T] := rfl

theorem selfExaminationTape_letters :
    selfExaminationTape.letters = [.C, .R, .Lambda, .I, .T] := rfl

theorem allopoieticTape_letters :
    allopoieticTape.letters = [.D, .I, .T] := rfl

theorem EXACT_allows_E : allows .EXACT .E = true := rfl

theorem CLOSED_allows_lift : allows .CLOSED .Lambda = true := rfl

theorem ACTIVE_allows_refusal : allows .ACTIVE .M = true := rfl

theorem INADEQUATE_allows_exposure : allows .INADEQUATE .C = true := rfl

theorem EXACT_disallows_projection : allows .EXACT .R = false := rfl

theorem allows_iff_mem_allowedLetters (d : DiagnosticClass) (l : Letter) :
    allows d l = true ↔ l ∈ allowedLetters d := by
  sorry

theorem classify_EXACT_of (s : State)
    (ha : s.adequate = true) (hg : s.gamma = 0) (hp : s.phi = 0) :
    classify s = .EXACT := by
  sorry

theorem classify_ACTIVE_of (s : State)
    (ha : s.adequate = true) (hg : 0 < s.gamma) :
    classify s = .ACTIVE := by
  sorry

theorem classify_CLOSED_of (s : State)
    (ha : s.adequate = true) (hg : s.gamma = 0) (hp : 0 < s.phi) :
    classify s = .CLOSED := by
  sorry

theorem classify_INADEQUATE_of (s : State)
    (ha : s.adequate = false) :
    classify s = .INADEQUATE := by
  sorry

theorem classify_cases (s : State) :
    classify s = .EXACT ∨
    classify s = .CLOSED ∨
    classify s = .ACTIVE ∨
    classify s = .INADEQUATE := by
  sorry

theorem diagnosticClass_cases (d : DiagnosticClass) :
    d = .EXACT ∨ d = .CLOSED ∨ d = .ACTIVE ∨ d = .INADEQUATE := by
  cases d <;> simp

theorem controlState_cases (c : ControlState) :
    c = .Open ∨ c = .Refused ∨ c = .Terminalized := by
  cases c <;> simp

theorem letter_cases (l : Letter) :
    l = .E ∨ l = .R ∨ l = .C ∨ l = .I ∨
    l = .Lambda ∨ l = .D ∨ l = .M ∨ l = .T := by
  cases l <;> simp

theorem controlStep_M (c : ControlState) :
    ControlState.step c .M = .Refused := rfl

theorem controlStep_T (c : ControlState) :
    ControlState.step c .T = .Terminalized := rfl

theorem step_admissible_allows {st : Step} {before : State}
    (h : Step.Admissible st before) :
    allows (classify before) st.letter = true := h.1

theorem step_admissible_witness {st : Step} {before : State}
    (h : Step.Admissible st before) :
    Witness.satisfies st.witness st.letter = true := h.2

theorem packetWellFormed_control (p : Packet) (h : Packet.WellFormed p) :
    p.terminal_control = p.controlTrace := h

theorem packet_terminal_control_cases (p : Packet) (h : Packet.WellFormed p) :
    p.terminal_control = .Open ∨
    p.terminal_control = .Refused ∨
    p.terminal_control = .Terminalized := by
  sorry
