import Aleph.«0.3.3.0.1.PassageReports»
import Aleph.«0.1.0.0.0.ExtensionLabels»

/-!
# Checking a passage repair by replay

The input contains a finite history from genesis, a proposed column operation,
its claimed source and target, an ordered demand, a unit-budget price and the
applicable preservation policy. The checker replays the history, runs the
actual step and remeasures the obstruction on both states. A same-level repair
keeps previously separated protected pairs. Adding a column keeps every old
report through projection. The history may contain explicit funding events.
-/

namespace Aleph.PassageCertificates

open PrimitivePassage OmegaCodex.Genesis.GenesisReadings PassageReports

inductive Operation where
  | extend (column : List Nat)
  | refine (column : List Nat) (position : Nat)
  deriving Repr, DecidableEq

inductive Preservation where
  | projectOldReport
  | keepProtectedSeparations
  deriving Repr, DecidableEq

def Operation.event : Operation → PEvent
  | .extend c => .addCol c
  | .refine v p => .refineCol v p

def Operation.label : Operation → Rule
  | .extend _ => .addStructure
  | .refine _ _ => .removeObstruction

def Operation.policy : Operation → Preservation
  | .extend _ => .projectOldReport
  | .refine _ _ => .keepProtectedSeparations

/-- Reuse the subject's two acceptance guards and the corresponding funding gates. -/
def Operation.authorized (op : Operation) (s : PState) : Bool :=
  !s.halted && decide (0 < s.budget) && match op with
    | .extend c => colOk s c && s.licensed
    | .refine v p => refineOk s v p

def Operation.columns (op : Operation) (cols : List (List Nat)) : List (List Nat) :=
  match op with
  | .extend c => cols ++ [c]
  | .refine v p => cols.map fun c => if c = v then p :: c else c

theorem authorized_step {op : Operation} {s : PState} {cols : List (List Nat)}
    (observed : s.obs = some cols) (authorized : op.authorized s = true) :
    step s op.event = {s with obs := some (op.columns cols), budget := s.budget - 1} := by
  cases op with
  | extend c =>
    simp only [Operation.authorized, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at authorized
    obtain ⟨⟨live, funded⟩, guard, licensed⟩ := authorized
    simp [Operation.event, Operation.columns, step, live, guard, licensed, funded, observed]
  | refine v p =>
    simp only [Operation.authorized, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at authorized
    obtain ⟨⟨live, funded⟩, guard⟩ := authorized
    simp [Operation.event, Operation.columns, step, live, guard, funded, observed]

def Preserves (policy : Preservation) (s t : PState) : Prop :=
  ∀ old, s.obs = some old → ∃ next, t.obs = some next ∧ match policy with
    | .projectOldReport => ∀ i, (columnReading next i).dropLast = columnReading old i
    | .keepProtectedSeparations => ∀ r ∈ s.prot, sepP old r.1 r.2 = true → sepP next r.1 r.2 = true

theorem authorized_preserves {op : Operation} {s : PState} (authorized : op.authorized s = true) :
    Preserves op.policy s (step s op.event) := by
  intro old observed
  refine ⟨op.columns old, ?_, ?_⟩
  · rw [authorized_step observed authorized]
  · cases op with
    | extend c =>
      intro i
      simp [Operation.columns, reading_append_column]
    | refine v p =>
      simp only [Operation.authorized, Bool.and_eq_true] at authorized
      have passed := authorized.2
      simp only [refineOk, observed, Bool.and_eq_true, List.all_eq_true] at passed
      intro r registered separated
      simpa [Operation.columns, separated] using passed.2 r registered

/-- All the indices are observable inputs to a certificate. The paid cost is a
unit of the passage budget. History establishes the source by replay. -/
structure Certificate (history : List PEvent) (source : PState) (op : Operation)
    (target : PState) (demand : Nat × Nat) (cost : Nat) (policy : Preservation) : Prop where
  replayed : source = replayP history genesisP
  authorized : op.authorized source = true
  executed : target = step source op.event
  active : obstP source demand.1 demand.2 = true
  discharged : obstP target demand.1 demand.2 = false
  cost_one : cost = 1
  paid : target.budget + cost = source.budget
  policy_matches : policy = op.policy
  preserved : Preserves policy source target

/-- The proposal supplies states and indices. Submitting a residual flag cannot
change either measurement performed by this checker. -/
def check (history : List PEvent) (source : PState) (op : Operation)
    (target : PState) (demand : Nat × Nat) (cost : Nat) (policy : Preservation) : Bool :=
  decide (source = replayP history genesisP ∧ op.authorized source = true ∧
    target = step source op.event ∧ obstP source demand.1 demand.2 = true ∧
    obstP target demand.1 demand.2 = false ∧ cost = 1 ∧ policy = op.policy)

theorem check_iff_certificate (h : List PEvent) (s : PState) (op : Operation)
    (t : PState) (pair : Nat × Nat) (price : Nat) (policy : Preservation) :
    check h s op t pair price policy = true ↔ Certificate h s op t pair price policy := by
  simp only [check, decide_eq_true_eq]
  constructor
  · rintro ⟨replayed, authorized, executed, active, discharged, unit, policyEq⟩
    refine ⟨replayed, authorized, executed, active, discharged, unit, ?_, policyEq, ?_⟩
    · obtain ⟨cols, observed⟩ : ∃ cols, s.obs = some cols := by
        cases ho : s.obs with
        | some cols => exact ⟨cols, rfl⟩
        | none => exact False.elim (Bool.noConfusion ((obst_requires_observation _ _ _ ho).symm.trans active))
      have funded : 0 < s.budget := by
        simp only [Operation.authorized, Bool.and_eq_true, decide_eq_true_eq] at authorized
        exact authorized.1.2
      rw [unit, executed, authorized_step observed authorized]
      exact Nat.sub_add_cancel funded
    · rw [policyEq, executed]
      exact authorized_preserves authorized
  · intro cert
    exact ⟨cert.replayed, cert.authorized, cert.executed, cert.active, cert.discharged,
      cert.cost_one, cert.policy_matches⟩

theorem Certificate.changed {h s op t pair cost policy}
    (cert : Certificate h s op t pair cost policy) : s ≠ t := by
  intro eq
  have measured := cert.active
  rw [eq, cert.discharged] at measured
  contradiction

/-- Claiming that an inert step repaired a demand always fails. -/
theorem reject_noop (h : List PEvent) (s : PState) (op : Operation)
    (pair : Nat × Nat) (cost : Nat) (policy : Preservation) :
    check h s op s pair cost policy = false := by
  cases eq : check h s op s pair cost policy with
  | false => rfl
  | true => exact False.elim (((check_iff_certificate ..).mp eq).changed rfl)

/-- Neither an unrelated source nor a skipped event can be accepted as a replay. -/
theorem reject_wrong_replay {h s} (wrong : s ≠ replayP h genesisP) (op : Operation) (t : PState)
    (pair : Nat × Nat) (cost : Nat) (policy : Preservation) :
    check h s op t pair cost policy = false := by simp [check, wrong]

def fundedHistory : List PEvent := forwardHistory ++ [.setBudget 1]

theorem funded_extension_checked :
    let s := replayP fundedHistory genesisP
    let op := Operation.extend [0]
    check fundedHistory s op (step s op.event) (0, 1) 1 .projectOldReport = true := by decide

theorem rejected_controls :
    let s := replayP fundedHistory genesisP
    let op := Operation.extend [0]
    let t := step s op.event
    check fundedHistory s op t (1, 0) 1 .projectOldReport = false ∧
    check fundedHistory s op t (0, 1) 0 .projectOldReport = false ∧
    check fundedHistory s op t (0, 1) 1 .keepProtectedSeparations = false ∧
    check fundedHistory s (.extend []) t (0, 1) 1 .projectOldReport = false ∧
    check fundedHistory forgedDiagonal op t (0, 0) 1 .projectOldReport = false ∧
    check forwardHistory (replayP forwardHistory genesisP) op t (0, 1) 1 .projectOldReport = false ∧
    check (fundedHistory ++ [.halt]) (replayP (fundedHistory ++ [.halt]) genesisP)
      op t (0, 1) 1 .projectOldReport = false := by decide

/-- With three positions the accepted refinement keeps the registered old
separation (0,2), repairs (0,1), and can collapse the unregistered (1,2). -/
def refineHistory : List PEvent :=
  forwardHistory ++ [.admitOcc 2, .assertWit 0 2, .admitWit 0 2, .protect 0 2,
    .setBudget 2, .addCol [2]]

theorem refine_checked_and_recollapses :
    let s := replayP refineHistory genesisP
    let op := Operation.refine [2] 1
    let t := step s op.event
    check refineHistory s op t (0, 1) 1 .keepProtectedSeparations = true ∧
    s.obs = some [[2]] ∧ t.obs = some [[1, 2]] ∧
    columnReading [[2]] 1 ≠ columnReading [[2]] 2 ∧
    columnReading [[1, 2]] 1 = columnReading [[1, 2]] 2 := by decide

#print axioms authorized_step
#print axioms authorized_preserves
#print axioms check_iff_certificate
#print axioms Certificate.changed
#print axioms reject_noop
#print axioms reject_wrong_replay
#print axioms funded_extension_checked
#print axioms rejected_controls
#print axioms refine_checked_and_recollapses

end Aleph.PassageCertificates
