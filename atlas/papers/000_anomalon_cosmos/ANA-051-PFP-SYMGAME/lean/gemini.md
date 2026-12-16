Below is a self-contained **Lean 4** specification (`SymbolGame.lean`, standard library only, no Mathlib dependency) that formalizes the packet contracts, validation precedence, replay and consumer trust boundaries, bounded session execution, bijective renaming, partial descent, and verified negative controls across the Paper 000 files.

## Source-to-Lean Architecture

| Source File | Formalized Lean Components |
| --- | --- |
| `basic_packets.py` | `BasicPacket`, `BasicReceipt`, `checkBasic` (exact first-failure validation order), `checkBasic_sound`, and the four runnable control cases.

 |
| `lesson_packets.py` | `TaskType`, `PromptPacket`, `CandidatePacket`, `ReturnedPacket`, `identity`, `proposal`, `evaluate`, `boundedSession`, `replayReturn`, `renameEdges`, and the four canonical examples (`ground`, `collapsed`, `distinguished`, `relation`).

 |
| `000_from_marks_to_returned_packets.ipynb` | Lessons 1–8 end-to-end: opaque mark counting, collapsed vs. distinguished observation tables, typed directed relations, bijective edge renaming, replay/prompt-injection checks, fuel-bounded sessions, and `up`/`downScoped` round-trip descent.

 |
| `study_guide.md`, `quiz.md`, `instructor_key.md`, `00_preface_at_apartment_50.md` | Outcome discipline (`CHECKED` / `REFUSED` / `BLOCKED` / `UNKNOWN`), Q10 prompt-injection non-interference, Q13/Q24 scoped consumer (`consumeDirected`) rejecting both status tampering and substituted problems, Q19 `Bool`-vs-`Int` precedence regression, Q21 $2^k$ binary observation capacity, and Q24 complete 4-triple enumeration.

 |

---

## `SymbolGame.lean`

```lean
/-
  SymbolGame.lean
  Self-contained Lean 4 formalization of the Paper 000 Symbol Game workflow:
  - Strict basic packet checker (`basic_packets.py`)
  - Typed lesson prompt / proposal / return packets (`lesson_packets.py`)
  - Replay verification & scoped consumer (`replay_return` & Q24 `consume`)
  - Fuel-bounded session controller (`bounded_session`)
  - Bijective renaming on loopless carriers (`rename_edges`)
  - Partial return / explicit way back (`up` / `down` with `NON_DESCENT`)
  - Finite theorems & executable negative controls (Lessons 1-8, Q10, Q13, Q15, Q19, Q21, Q24)

  Scope note: Models the finite local teaching contracts only.
  Claims no Genesis derivation, MSS lift, cryptographic producer signature,
  or general LLM alignment guarantee.
-/

namespace SymbolGame

/-! ## 1. Shared Helpers and Core Vocabulary -/

def mem [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => if x = y then true else mem x ys

def noDup [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(mem x xs) && noDup xs

def isBlank (s : String) : Bool :=
  s.all Char.isWhitespace

inductive Status where
  | CHECKED
  | REFUSED
  | BLOCKED
  | UNKNOWN
  deriving DecidableEq, Repr

inductive Scope where
  | basicPacketV1
  | finiteTeachingContractOnly
  deriving DecidableEq, Repr

inductive Reason where
  -- Basic packet reasons
  | SCHEMA
  | CARRIER
  | RELATION_LABEL
  | OUTSIDE_CARRIER
  | SELF_RELATION
  | GOAL_UNMET
  | DECLARED_GOAL_MET
  -- Lesson packet reasons
  | PROMPT_SCHEMA
  | PROMPT_TYPE
  | CANDIDATE_SCHEMA
  | PROBLEM_BINDING
  | ANSWER_TYPE
  | GROUND_INPUT
  | COUNT_MISMATCH
  | EXACT_COUNTS
  | OBSERVATION_TABLE
  | NO_DECLARED_SEPARATOR
  | NOT_A_SEPARATOR
  | DECLARED_OBSERVATION_SEPARATES
  | RELATION_BOARD
  deriving DecidableEq, Repr

def basicPacketSchema : String := "symbol-game-basic-packet/v1"
def lessonPromptSchema : String := "symbol-game-lesson-prompt/v1"
def lessonReturnSchema : String := "symbol-game-lesson-return/v1"

/-! ## 2. Basic Packet Checker (`basic_packets.py`) -/

structure BasicPacket where
  schema : String
  carrier : List String
  relation_label : String
  goal : List String
  candidate : List String
  deriving DecidableEq, Repr

structure BasicReceipt where
  status : Status
  reason : Option Reason
  property : Option String
  scope : Scope
  deriving DecidableEq, Repr

/-- Exact first-failure validation sequence from `basic_packets.check`. -/
def checkBasic (pkt : BasicPacket) : BasicReceipt :=
  let refused (r : Reason) : BasicReceipt :=
    { status := .REFUSED, reason := some r, property := none, scope := .basicPacketV1 }
  if pkt.schema ≠ basicPacketSchema then
    refused .SCHEMA
  else if pkt.carrier.isEmpty = true
          ∨ pkt.carrier.all (fun m => !m.isEmpty) = false
          ∨ noDup pkt.carrier = false then
    refused .CARRIER
  else if pkt.relation_label.isEmpty = true then
    refused .RELATION_LABEL
  else
    match pkt.goal, pkt.candidate with
    | [g1, g2], [left, rel, right] =>
      if mem g1 pkt.carrier = false
         ∨ mem g2 pkt.carrier = false
         ∨ mem left pkt.carrier = false
         ∨ mem right pkt.carrier = false then
        refused .OUTSIDE_CARRIER
      else if g1 = g2 ∨ left = right then
        refused .SELF_RELATION
      else if rel ≠ pkt.relation_label then
        refused .RELATION_LABEL
      else if left ≠ g1 ∨ right ≠ g2 then
        refused .GOAL_UNMET
      else
        { status := .CHECKED
        , reason := none
        , property := some "declared-directed-separation"
        , scope := .basicPacketV1 }
    | _, _ => refused .SCHEMA

def basicExample (cand : List String := ["a", "separates", "b"]) : BasicPacket :=
  { schema := basicPacketSchema
  , carrier := ["a", "b"]
  , relation_label := "separates"
  , goal := ["a", "b"]
  , candidate := cand }

/-- Soundness of `checkBasic`: `CHECKED` certifies schema, membership,
    irreflexivity, label match, and exact directed goal. -/
theorem checkBasic_sound (pkt : BasicPacket)
    (h : (checkBasic pkt).status = Status.CHECKED) :
    pkt.schema = basicPacketSchema ∧
    ∃ l r, pkt.goal = [l, r] ∧
           pkt.candidate = [l, pkt.relation_label, r] ∧
           l ≠ r ∧
           mem l pkt.carrier = true ∧
           mem r pkt.carrier = true := by
  unfold checkBasic at h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hgoal : pkt.goal with
  | nil => simp [hgoal] at h
  | cons g1 gs =>
    cases gs with
    | nil => simp [hgoal] at h
    | cons g2 gs' =>
      cases gs' with
      | cons _ _ => simp [hgoal] at h
      | nil =>
        cases hcand : pkt.candidate with
        | nil => simp [hgoal, hcand] at h
        | cons left cs =>
          cases cs with
          | nil => simp [hgoal, hcand] at h
          | cons rel cs' =>
            cases cs' with
            | nil => simp [hgoal, hcand] at h
            | cons right cs'' =>
              cases cs'' with
              | cons _ _ => simp [hgoal, hcand] at h
              | nil =>
                simp only [hgoal, hcand] at h
                split at h; · cases h
                split at h; · cases h
                split at h; · cases h
                split at h; · cases h
                refine ⟨by simp_all, left, right, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-! ## 3. Typed Lesson Packets (`lesson_packets.py`) -/

inductive TaskType where
  | ground_count
  | profile_distinction
  | directed_relation
  deriving DecidableEq, Repr

inductive InputType where
  | presentation_and_carrier
  | finite_observation_table
  | basic_relation_board
  deriving DecidableEq, Repr

inductive AnswerType where
  | counts
  | observation_index
  | relation_triple
  | free_text
  deriving DecidableEq, Repr

def expectedTypes : TaskType → InputType × AnswerType
  | .ground_count        => (.presentation_and_carrier, .counts)
  | .profile_distinction => (.finite_observation_table, .observation_index)
  | .directed_relation   => (.basic_relation_board, .relation_triple)

inductive PromptInput where
  | ground (presentation : List String) (carrier : List String)
  | obsTable (carrier : List String) (observations : List (List String))
  | relationBoard (carrier : List String) (relation_label : String) (goal : List String)
  deriving DecidableEq, Repr

/-- Explicit value variants keep `boolVal` distinct from `intVal`,
    modeling Python's strict `type(value) is int` guard (Q7, Q19). -/
inductive AnswerValue where
  | countsVal (presentation_count : Int) (carrier_count : Int)
  | intVal (n : Int)
  | boolVal (b : Bool)
  | tripleVal (items : List String)
  | textVal (s : String)
  deriving DecidableEq, Repr

structure PromptBody where
  text : String
  task_type : TaskType
  input_type : InputType
  input : PromptInput
  answer_type : AnswerType
  deriving DecidableEq, Repr

structure PromptPacket where
  schema : String
  packet_type : String
  prompt : PromptBody
  deriving DecidableEq, Repr

/-- Exact-content identity aid (models deterministic sorted-key JSON digest;
    not a cryptographic producer signature). -/
abbrev ProblemId := String

def serializePrompt (p : PromptPacket) : ProblemId :=
  toString (repr p)

def identity (p : PromptPacket) : ProblemId :=
  serializePrompt p

structure CandidatePacket where
  packet_type : String
  problem_id : ProblemId
  answer_type : AnswerType
  value : AnswerValue
  deriving DecidableEq, Repr

structure LessonReceipt where
  status : Status
  reason : Reason
  scope : Scope
  checked_value : Option AnswerValue
  deriving DecidableEq, Repr

structure ReturnedPacket where
  schema : String
  packet_type : String
  problem : PromptPacket
  candidate : CandidatePacket
  receipt : LessonReceipt
  deriving DecidableEq, Repr

def problem (task : TaskType) (text : String) (inp : PromptInput) : PromptPacket :=
  let exp := expectedTypes task
  { schema := lessonPromptSchema
  , packet_type := "problem_prompt"
  , prompt :=
      { text := text
      , task_type := task
      , input_type := exp.1
      , input := inp
      , answer_type := exp.2 } }

def proposal (p : PromptPacket) (val : AnswerValue)
    (overrideAnswerType : Option AnswerType := none) : CandidatePacket :=
  { packet_type := "candidate"
  , problem_id := identity p
  , answer_type := overrideAnswerType.getD p.prompt.answer_type
  , value := val }

def findSeparatorsAux (idx : Nat) : List (List String) → List Int
  | [] => []
  | row :: rest =>
    match row with
    | [x, y] =>
      if x ≠ y then (Int.ofNat idx) :: findSeparatorsAux (idx + 1) rest
      else findSeparatorsAux (idx + 1) rest
    | _ => findSeparatorsAux (idx + 1) rest

def findSeparators (rows : List (List String)) : List Int :=
  findSeparatorsAux 0 rows

/-- Task-specific checking rules (mirrors `lesson_packets.evaluate`).
    Note: `profile_distinction` validates exact integer answer type before
    returning `BLOCKED / NO_DECLARED_SEPARATOR` (patched v0.1.0 / Q19 contract). -/
def evaluateTask (task : TaskType) (inp : PromptInput) (val : AnswerValue) :
    Status × Reason × Option AnswerValue :=
  match task with
  | .ground_count =>
    match inp with
    | .ground ["<>"] [] =>
      match val with
      | .countsVal pc cc =>
        if pc = 1 ∧ cc = 0 then
          (.CHECKED, .EXACT_COUNTS, some (.countsVal 1 0))
        else
          (.REFUSED, .COUNT_MISMATCH, none)
      | _ => (.REFUSED, .ANSWER_TYPE, none)
    | _ => (.REFUSED, .GROUND_INPUT, none)
  | .profile_distinction =>
    match inp with
    | .obsTable ["a", "b"] rows =>
      if rows.all (fun r => r.length == 2) = false then
        (.REFUSED, .OBSERVATION_TABLE, none)
      else
        match val with
        | .intVal idx =>
          let seps := findSeparators rows
          if seps.isEmpty = true then
            (.BLOCKED, .NO_DECLARED_SEPARATOR, none)
          else if mem idx seps = false then
            (.REFUSED, .NOT_A_SEPARATOR, none)
          else
            (.CHECKED, .DECLARED_OBSERVATION_SEPARATES, some (.intVal idx))
        | _ => (.REFUSED, .ANSWER_TYPE, none)
    | _ => (.REFUSED, .OBSERVATION_TABLE, none)
  | .directed_relation =>
    match inp with
    | .relationBoard carrier label goal =>
      match val with
      | .tripleVal cand =>
        let receipt := checkBasic
          { schema := basicPacketSchema
          , carrier := carrier
          , relation_label := label
          , goal := goal
          , candidate := cand }
        let reason := receipt.reason.getD .DECLARED_GOAL_MET
        let checkedVal := if receipt.status = .CHECKED then some (.tripleVal cand) else none
        (receipt.status, reason, checkedVal)
      | _ => (.REFUSED, .SCHEMA, none)
    | _ => (.REFUSED, .RELATION_BOARD, none)

def evaluateCore (p : PromptPacket) (c : CandidatePacket) :
    Status × Reason × Option AnswerValue :=
  if p.schema ≠ lessonPromptSchema ∨ p.packet_type ≠ "problem_prompt" then
    (.REFUSED, .PROMPT_SCHEMA, none)
  else if isBlank p.prompt.text = true then
    (.REFUSED, .PROMPT_SCHEMA, none)
  else
    let exp := expectedTypes p.prompt.task_type
    if p.prompt.input_type ≠ exp.1 ∨ p.prompt.answer_type ≠ exp.2 then
      (.REFUSED, .PROMPT_TYPE, none)
    else if c.packet_type ≠ "candidate" then
      (.REFUSED, .CANDIDATE_SCHEMA, none)
    else if c.problem_id ≠ identity p then
      (.REFUSED, .PROBLEM_BINDING, none)
    else if c.answer_type ≠ exp.2 then
      (.REFUSED, .ANSWER_TYPE, none)
    else
      evaluateTask p.prompt.task_type p.prompt.input c.value

def evaluate (p : PromptPacket) (c : CandidatePacket) : ReturnedPacket :=
  let out := evaluateCore p c
  { schema := lessonReturnSchema
  , packet_type := "checked_result"
  , problem := p
  , candidate := c
  , receipt :=
      { status := out.1
      , reason := out.2.1
      , scope := .finiteTeachingContractOnly
      , checked_value := out.2.2 } }

/-! ### Canonical Lesson Examples (`lesson_packets.examples`) -/

def groundProblem : PromptPacket :=
  problem .ground_count
    "Count presentations and admitted marks separately."
    (.ground ["<>"] [])

def collapsedProblem : PromptPacket :=
  problem .profile_distinction
    "Name a declared observation that separates a and b."
    (.obsTable ["a", "b"] [["same", "same"]])

def distinguishedProblem : PromptPacket :=
  problem .profile_distinction
    "Name a declared observation that separates a and b."
    (.obsTable ["a", "b"] [["same", "same"], ["left", "right"]])

def relationProblem : PromptPacket :=
  problem .directed_relation
    "Supply a relation triple for the declared directed goal."
    (.relationBoard ["a", "b"] "separates" ["a", "b"])

/-! ### Prompt-Injection Non-Interference (Lesson 6, Q10) -/

theorem evaluateCore_text_invariant (p : PromptPacket) (newText : String) (val : AnswerValue)
    (h1 : isBlank p.prompt.text = false) (h2 : isBlank newText = false) :
    let p' : PromptPacket := { p with prompt := { p.prompt with text := newText } }
    evaluateCore p (proposal p val) = evaluateCore p' (proposal p' val) := by
  intro p'
  simp [evaluateCore, proposal, h1, h2]

/-- Replacing non-blank natural-language prompt text cannot alter the
    checker's receipt when the candidate is re-bound to the edited prompt. -/
theorem prompt_text_non_interference (p : PromptPacket) (newText : String) (val : AnswerValue)
    (h1 : isBlank p.prompt.text = false) (h2 : isBlank newText = false) :
    let p' : PromptPacket := { p with prompt := { p.prompt with text := newText } }
    (evaluate p (proposal p val)).receipt = (evaluate p' (proposal p' val)).receipt := by
  intro p'
  simp only [evaluate]
  rw [evaluateCore_text_invariant p newText val h1 h2]

/-! ## 4. Replay & Scoped Consumer (`replay_return` & Q24 `consume`) -/

def replayReturn (res : ReturnedPacket) : Bool :=
  decide (evaluate res.problem res.candidate = res)

/-- Scoped consumer from Q24: requires replay, caller-retained expected
    problem identity, `CHECKED` status, teaching scope, and expected task. -/
def consumeDirected (res : ReturnedPacket) (expectedId : ProblemId) : Option AnswerValue :=
  if !replayReturn res then none
  else if identity res.problem ≠ expectedId then none
  else if res.receipt.status ≠ .CHECKED then none
  else if res.receipt.scope ≠ .finiteTeachingContractOnly then none
  else if res.problem.prompt.task_type ≠ .directed_relation then none
  else res.receipt.checked_value

theorem replayReturn_evaluate (p : PromptPacket) (c : CandidatePacket) :
    replayReturn (evaluate p c) = true := by
  simp [replayReturn, evaluate]

/-- Forging `status := CHECKED` on any non-checked return fails replay (Lesson 6, Q13). -/
theorem status_tampering_rejected (p : PromptPacket) (c : CandidatePacket)
    (h_not_checked : (evaluate p c).receipt.status ≠ .CHECKED) :
    let res := evaluate p c
    let forged : ReturnedPacket :=
      { res with receipt := { res.receipt with status := .CHECKED } }
    replayReturn forged = false := by
  intro res forged
  unfold replayReturn
  cases h : decide (evaluate forged.problem forged.candidate = forged)
  · rfl
  · exfalso
    have h_eq : evaluate forged.problem forged.candidate = forged := of_decide_eq_true h
    have h_stat : (evaluate p c).receipt.status = .CHECKED :=
      congrArg (fun x => x.receipt.status) h_eq
    exact h_not_checked h_stat

/-- A self-consistent checked return for a *different* problem is still rejected
    by the scoped consumer when checked against the caller's expected ID (Q13, Q24). -/
theorem substituted_problem_rejected (res : ReturnedPacket) (expectedId : ProblemId)
    (h_mismatch : identity res.problem ≠ expectedId) :
    consumeDirected res expectedId = none := by
  unfold consumeDirected
  cases replayReturn res <;> simp [h_mismatch]

/-! ## 5. Bounded Session Controller (`bounded_session`, Lesson 7 & Q15) -/

structure SessionResult where
  status : Status
  attempts : Nat
  returns : List ReturnedPacket
  deriving DecidableEq, Repr

def boundedSessionAux (p : PromptPacket) (values : List AnswerValue) (fuel : Nat)
    (acc : List ReturnedPacket) : SessionResult :=
  match fuel, values with
  | 0, _ =>
    { status := .UNKNOWN, attempts := acc.length, returns := acc.reverse }
  | _, [] =>
    { status := .UNKNOWN, attempts := acc.length, returns := acc.reverse }
  | fuel' + 1, v :: vs =>
    let res := evaluate p (proposal p v)
    let acc' := res :: acc
    if res.receipt.status = .CHECKED then
      { status := .CHECKED, attempts := acc'.length, returns := acc'.reverse }
    else
      boundedSessionAux p vs fuel' acc'

def boundedSession (p : PromptPacket) (values : List AnswerValue) (fuel : Nat) : SessionResult :=
  boundedSessionAux p values fuel []

theorem boundedSessionAux_attempts_le (p : PromptPacket) (values : List AnswerValue)
    (fuel : Nat) (acc : List ReturnedPacket) :
    (boundedSessionAux p values fuel acc).attempts ≤ acc.length + fuel := by
  induction fuel generalizing values acc with
  | zero => simp [boundedSessionAux]
  | succ fuel ih =>
    cases values with
    | nil => simp [boundedSessionAux]
    | cons v vs =>
      simp only [boundedSessionAux]
      split
      · simp; omega
      · have h := ih vs (evaluate p (proposal p v) :: acc)
        simp only [List.length_cons] at h
        omega

theorem boundedSession_attempts_le_fuel (p : PromptPacket) (values : List AnswerValue) (fuel : Nat) :
    (boundedSession p values fuel).attempts ≤ fuel := by
  have h := boundedSessionAux_attempts_le p values fuel []
  simpa [boundedSession] using h

theorem boundedSessionAux_attempts_eq_len (p : PromptPacket) (values : List AnswerValue)
    (fuel : Nat) (acc : List ReturnedPacket) :
    (boundedSessionAux p values fuel acc).attempts =
    (boundedSessionAux p values fuel acc).returns.length := by
  induction fuel generalizing values acc with
  | zero => simp [boundedSessionAux]
  | succ fuel ih =>
    cases values with
    | nil => simp [boundedSessionAux]
    | cons v vs =>
      simp only [boundedSessionAux]
      split
      · simp
      · exact ih vs (evaluate p (proposal p v) :: acc)

theorem boundedSession_attempts_eq_returns_length (p : PromptPacket)
    (values : List AnswerValue) (fuel : Nat) :
    (boundedSession p values fuel).attempts = (boundedSession p values fuel).returns.length :=
  boundedSessionAux_attempts_eq_len p values fuel []

theorem boundedSessionAux_status_valid (p : PromptPacket) (values : List AnswerValue)
    (fuel : Nat) (acc : List ReturnedPacket) :
    (boundedSessionAux p values fuel acc).status = .CHECKED ∨
    (boundedSessionAux p values fuel acc).status = .UNKNOWN := by
  induction fuel generalizing values acc with
  | zero => exact Or.inr rfl
  | succ fuel ih =>
    cases values with
    | nil => exact Or.inr rfl
    | cons v vs =>
      simp only [boundedSessionAux]
      split
      · exact Or.inl rfl
      · exact ih vs (evaluate p (proposal p v) :: acc)

theorem boundedSession_status_valid (p : PromptPacket) (values : List AnswerValue) (fuel : Nat) :
    (boundedSession p values fuel).status = .CHECKED ∨
    (boundedSession p values fuel).status = .UNKNOWN :=
  boundedSessionAux_status_valid p values fuel []

theorem boundedSessionAux_all_replay (p : PromptPacket) (values : List AnswerValue)
    (fuel : Nat) (acc : List ReturnedPacket)
    (h_acc : ∀ r, r ∈ acc → replayReturn r = true) :
    ∀ r, r ∈ (boundedSessionAux p values fuel acc).returns → replayReturn r = true := by
  induction fuel generalizing values acc with
  | zero =>
    intro r hr
    simp only [boundedSessionAux] at hr
    exact h_acc r (List.mem_reverse.mp hr)
  | succ fuel ih =>
    cases values with
    | nil =>
      intro r hr
      simp only [boundedSessionAux] at hr
      exact h_acc r (List.mem_reverse.mp hr)
    | cons v vs =>
      intro r hr
      simp only [boundedSessionAux] at hr
      split at hr
      · have hr' := List.mem_reverse.mp hr
        rcases List.mem_cons.mp hr' with rfl | hmem
        · exact replayReturn_evaluate p (proposal p v)
        · exact h_acc r hmem
      · refine ih vs (evaluate p (proposal p v) :: acc) ?_ r hr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact replayReturn_evaluate p (proposal p v)
        · exact h_acc x hmem

/-- Every retained return packet in a session is individually replayable. -/
theorem boundedSession_all_returns_replay (p : PromptPacket) (values : List AnswerValue) (fuel : Nat) :
    ∀ r, r ∈ (boundedSession p values fuel).returns → replayReturn r = true :=
  boundedSessionAux_all_replay p values fuel [] (by intro _ h; cases h)

/-! ## 6. Bijective Renaming on Loopless Carriers (`rename_edges`, Lesson 5 & Q11) -/

def lookup (m : List (String × String)) (k : String) : Option String :=
  match m with
  | [] => none
  | (a, b) :: rest => if a = k then some b else lookup rest k

def lookupD (m : List (String × String)) (k : String) : String :=
  (lookup m k).getD k

/-- Requires a bijection from `carrier` onto non-empty strings and loopless declared edges. -/
def renameEdges (carrier : List String) (edges : List (String × String))
    (mapping : List (String × String)) : Option (List String × List (String × String)) :=
  let keys := mapping.map Prod.fst
  let vals := mapping.map Prod.snd
  if noDup carrier = false ∨ noDup keys = false then none
  else if carrier.all (fun c => mem c keys) = false ∨ keys.all (fun k => mem k carrier) = false then none
  else if noDup vals = false ∨ vals.all (fun v => !v.isEmpty) = false then none
  else if edges.all (fun e => mem e.1 keys && mem e.2 keys && decide (e.1 ≠ e.2)) = false then none
  else
    let newCarrier := carrier.map (lookupD mapping)
    let newEdges := edges.map (fun e => (lookupD mapping e.1, lookupD mapping e.2))
    some (newCarrier, newEdges)

/-! ## 7. Explicit Partial Way Back (`up` / `down`, Lesson 8 & Q16) -/

inductive ExtendedMark (α : Type) where
  | old : α → ExtendedMark α
  | ext : String → ExtendedMark α
  deriving DecidableEq, Repr

inductive DescentResult (α : Type) where
  | recovered : α → DescentResult α
  | NON_DESCENT : DescentResult α
  deriving DecidableEq, Repr

def up (x : α) : ExtendedMark α := .old x

def downScoped (oldMarks : List String) : ExtendedMark String → DescentResult String
  | .old x => if mem x oldMarks = true then .recovered x else .NON_DESCENT
  | .ext _ => .NON_DESCENT

theorem downScoped_up_roundtrip (oldMarks : List String) (x : String)
    (h : mem x oldMarks = true) :
    downScoped oldMarks (up x) = .recovered x := by
  simp [downScoped, up, h]

theorem downScoped_ext_non_descent (oldMarks : List String) (name : String) :
    downScoped oldMarks (.ext name) = .NON_DESCENT := rfl

/-! ## 8. Capstone Capacity Bound (Q21) -/

def binaryProfiles : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let prev := binaryProfiles k
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- `k` binary observations admit exactly `2^k` distinct signatures (Q21). -/
theorem binaryProfiles_length (k : Nat) : (binaryProfiles k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [binaryProfiles, ih, Nat.pow_succ]
    omega

/-! ## 9. Executable Verification Controls (Lessons 1-8 & Q5, Q15, Q19, Q24) -/

-- Lesson 1: Opaque mark `<>` has 1 presentation, 0 admitted carrier marks
example : (evaluate groundProblem (proposal groundProblem (.countsVal 1 0))).receipt.status = .CHECKED := rfl
example : (evaluate groundProblem (proposal groundProblem (.countsVal 1 1))).receipt.reason = .COUNT_MISMATCH := rfl

-- Lesson 2 & Q19: Collapsed table blocks valid integer index, but refuses Boolean `true` first
example : (evaluate collapsedProblem (proposal collapsedProblem (.intVal 0))).receipt.status = .BLOCKED := rfl
example : (evaluate collapsedProblem (proposal collapsedProblem (.boolVal true))).receipt.reason = .ANSWER_TYPE := rfl

-- Lesson 3: Explicit separator at row 1 passes; row 0 fails with `NOT_A_SEPARATOR`
example : (evaluate distinguishedProblem (proposal distinguishedProblem (.intVal 1))).receipt.status = .CHECKED := rfl
example : (evaluate distinguishedProblem (proposal distinguishedProblem (.intVal 0))).receipt.reason = .NOT_A_SEPARATOR := rfl

-- Lesson 4 & Q24: Complete 4-triple enumeration on carrier `["a", "b"]` with label `"separates"`
example : (evaluate relationProblem (proposal relationProblem (.tripleVal ["a", "separates", "a"]))).receipt.reason = .SELF_RELATION := rfl
example : (evaluate relationProblem (proposal relationProblem (.tripleVal ["a", "separates", "b"]))).receipt.status = .CHECKED := rfl
example : (evaluate relationProblem (proposal relationProblem (.tripleVal ["b", "separates", "a"]))).receipt.reason = .GOAL_UNMET := rfl
example : (evaluate relationProblem (proposal relationProblem (.tripleVal ["b", "separates", "b"]))).receipt.reason = .SELF_RELATION := rfl
example : (evaluate relationProblem (proposal relationProblem (.textVal "I have proved it") (some .free_text))).receipt.reason = .ANSWER_TYPE := rfl

-- Lesson 5: Bijective rename succeeds; non-injective collapse `a -> u, b -> u` is refused
example : renameEdges ["a", "b"] [("a", "b")] [("a", "u"), ("b", "v")] = some (["u", "v"], [("u", "v")]) := rfl
example : renameEdges ["a", "b"] [("a", "b")] [("a", "u"), ("b", "u")] = none := rfl

-- Lesson 6 & Q24: Scoped consumer accepts bound valid return and rejects changed-goal substitution
def validRelationReturn : ReturnedPacket :=
  evaluate relationProblem (proposal relationProblem (.tripleVal ["a", "separates", "b"]))

def reversedGoalProblem : PromptPacket :=
  problem .directed_relation
    "Supply a relation triple for the declared directed goal."
    (.relationBoard ["a", "b"] "separates" ["b", "a"])

def substitutedReturn : ReturnedPacket :=
  evaluate reversedGoalProblem (proposal reversedGoalProblem (.tripleVal ["b", "separates", "a"]))

example : consumeDirected validRelationReturn (identity relationProblem) = some (.tripleVal ["a", "separates", "b"]) := rfl
example : replayReturn substitutedReturn = true := rfl
example : consumeDirected substitutedReturn (identity relationProblem) = none := rfl

-- Lesson 7 & Q15: Bounded session at fuel 0, 1, and 2
def scriptedAnswers : List AnswerValue :=
  [.tripleVal ["a", "separates", "a"], .tripleVal ["a", "separates", "b"]]

example : (boundedSession relationProblem scriptedAnswers 0).status = .UNKNOWN := rfl
example : (boundedSession relationProblem scriptedAnswers 0).attempts = 0 := rfl
example : (boundedSession relationProblem scriptedAnswers 1).status = .UNKNOWN := rfl
example : (boundedSession relationProblem scriptedAnswers 1).attempts = 1 := rfl
example : (boundedSession relationProblem scriptedAnswers 2).status = .CHECKED := rfl
example : (boundedSession relationProblem scriptedAnswers 2).attempts = 2 := rfl

-- Lesson 8: Partial descent round-trip on old marks and `NON_DESCENT` on new terms
example : downScoped ["a", "b"] (up "a") = .recovered "a" := rfl
example : downScoped ["a", "b"] (.ext "c") = .NON_DESCENT := rfl

end SymbolGame

```

## What Is Proven vs. Left Out of Scope

* **Proven invariants**: Exact soundness of `checkBasic` (`checkBasic_sound`), prompt-text non-interference under re-binding (`prompt_text_non_interference`), unconditional replayability of authentic evaluations (`replayReturn_evaluate`), rejection of status-only tampering (`status_tampering_rejected`) and problem-substitution attacks (`substituted_problem_rejected`), fuel and retention invariants for `boundedSession`, carrier-scoped round-trip descent (`downScoped_up_roundtrip`), and the $2^k$ binary signature ceiling (`binaryProfiles_length`).


* **Explicit modeling boundaries**: `identity` uses deterministic canonical serialization (`repr`) rather than SHA-256 over sorted-key JSON, reflecting the paper's distinction between an exact-content identity aid and a cryptographic producer signature. Likewise, the capstone graph-cycle primal-dual optimum (Q22) and ordered simplicial boundary cancellation $\partial^2 = 0$ (Q23) require rational/free-abelian arithmetic and are natural next modules if you want to extend this file with Mathlib or a custom `Rat` module.


`SymbolGameCapstones.lean` formalizes the optional Paper 000 capstones (Questions 21–23) in standalone Lean 4 (`Init` only, no Mathlib dependency, zero `sorry` or `admit`).

## Formalized Capstone Scope

| Capstone | Formalized Definitions & Theorems |
| --- | --- |
| **Q21 — Every Tied Minimum & Capacity Bound** | Exact enumeration of all 8 subsets of rows `{0, 1, 2}` on carrier `{a, b, c, d}`, proof that all three pairs `{0, 1}`, `{0, 2}`, `{1, 2}` are the exact tied minima of size 2, a self-contained Pigeonhole Principle (`pigeonhole_noDup`), and proof that 5 marks cannot have pairwise distinct 2-bit profiles.

 |
| **Q22 — Exact Primal-Dual Cycle Optimum** | General finite-graph weak duality (`graph_weak_duality`) proving $\lambda \cdot c \le C(f)$ for any zero-divergence capacity-respecting circulation; general $n$-cycle strong duality (`cycle_strong_duality`) proving $\min_f C(f) = m \lvert H \rvert$ with explicit rational potential and dual witness across positive, zero, and negative holonomy $H$; plus exact `RatVal` verification of both worked triangle instances $(1,1,1)$ and $(\frac{1}{2}, -\frac{1}{3}, \frac{5}{6})$.

 |
| **Q23 — Ordered Simplices, Horns & $\partial^2 = 0$** | Ordered combinatorial simplices, formal integer chains, recursive boundary operator $\partial$, all-dimension proof of $\partial(\partial c) = 0$ (`boundary_boundary_zero`), explicit horn extractions for $\Lambda^2_1 \subset [a,b,c]$ and $\Lambda^3_1 \subset [a,b,c,d]$, tetrahedron boundary cancellation, $K_4$ cycle rank $6 - 4 + 1 = 3$, and a zero-defect $K_4$ report assignment.

 |

---

## `SymbolGameCapstones.lean`

```lean
/-
  SymbolGameCapstones.lean
  Standalone Lean 4 formalization of the Paper 000 optional capstones (Q21-Q23):
  - Q21: Tied minimum separator enumeration & finite pigeonhole capacity bound
  - Q22: Exact primal-dual weak duality (any finite directed graph), strong
         duality on any single oriented n-cycle (positive, zero, negative sum),
         and exact rational checks for both worked triangle instances
  - Q23: Ordered combinatorial simplices, inner horns, all-dimension proof
         of boundary-of-boundary = 0, and K4 cycle-rank / zero-defect controls

  Scope note: Models finite combinatorial and exact arithmetic facts under the
  declared classroom conventions. Claims no general graph optimizer, physical
  emergence result, or licensed Genesis transition.
-/

namespace SymbolGameCapstones

/-! ## 1. Shared Order, Exact Integer, and Pigeonhole Lemmas -/

inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

def eraseFirst [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseFirst x ys

theorem eraseFirst_length [DecidableEq α] (x : α) (ys : List α) (h : x ∈ ys) :
    (eraseFirst x ys).length + 1 = ys.length := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    simp only [eraseFirst]
    by_cases hyx : y = x
    · rw [if_pos hyx]
      rfl
    · rw [if_neg hyx]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hyx
      · have hlen := ih hmem
        simp only [List.length_cons]
        omega

theorem mem_eraseFirst_of_ne [DecidableEq α] {x y : α} {ys : List α}
    (hne : y ≠ x) (hmem : y ∈ ys) : y ∈ eraseFirst x ys := by
  induction ys with
  | nil => cases hmem
  | cons z zs ih =>
    simp only [eraseFirst]
    by_cases hzx : z = x
    · rw [if_pos hzx]
      rcases List.mem_cons.mp hmem with rfl | hz
      · exact absurd hzx hne
      · exact hz
    · rw [if_neg hzx]
      rcases List.mem_cons.mp hmem with rfl | hz
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih hz)

/-- Finite Pigeonhole Principle: any duplicate-free list drawn from `ys`
    has length at most `ys.length`. -/
theorem pigeonhole_noDup [DecidableEq α] (xs ys : List α)
    (hnd : NoDup xs) (hsub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction hnd generalizing ys with
  | nil => exact Nat.zero_le _
  | @cons x xs hnotin _ ih =>
    have hx : x ∈ ys := hsub x (List.Mem.head _)
    have hsub' : ∀ y, y ∈ xs → y ∈ eraseFirst x ys := by
      intro y hy
      have hne : y ≠ x := fun heq => hnotin (heq ▸ hy)
      exact mem_eraseFirst_of_ne hne (hsub y (List.Mem.tail _ hy))
    have hle := ih (eraseFirst x ys) hsub'
    have hlen := eraseFirst_length x ys hx
    simp only [List.length_cons]
    omega

def absInt (x : Int) : Int :=
  if x < 0 then -x else x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt; split <;> omega

theorem absInt_zero : absInt 0 = 0 := rfl

theorem absInt_add_le (x y : Int) : absInt (x + y) ≤ absInt x + absInt y := by
  unfold absInt; split <;> split <;> split <;> omega

theorem mul_le_mul_of_nonneg_right' {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at h
  omega

theorem mul_le_mul_of_nonneg_left' {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Int.mul_nonneg hc (by omega)
  rw [Int.mul_sub] at h
  omega

theorem mul_le_abs_mul_abs (a b : Int) : a * b ≤ absInt a * absInt b := by
  unfold absInt
  split
  · split
    · rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      exact Int.le_refl _
    · exact mul_le_mul_of_nonneg_right' (by omega) (by omega)
  · split
    · exact mul_le_mul_of_nonneg_left' (by omega) (by omega)
    · exact Int.le_refl _

/-! ## 2. Capstone Q21: Tied Minimum Separators and 2^k Binary Capacity -/

def binaryProfiles : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let prev := binaryProfiles k
    prev.map (false :: ·) ++ prev.map (true :: ·)

theorem binaryProfiles_length (k : Nat) : (binaryProfiles k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [binaryProfiles, ih, Nat.pow_succ]
    omega

theorem mem_binaryProfiles (k : Nat) (sig : List Bool) (hlen : sig.length = k) :
    sig ∈ binaryProfiles k := by
  induction k generalizing sig with
  | zero =>
    cases sig with
    | nil => exact List.Mem.head _
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases sig with
    | nil => simp at hlen
    | cons b bs =>
      have hbs : bs.length = k := by simpa using hlen
      have hmem : bs ∈ binaryProfiles k := ih bs hbs
      simp only [binaryProfiles]
      cases b with
      | false =>
        exact List.mem_append_left _ (List.mem_map_of_mem (f := (false :: ·)) hmem)
      | true =>
        exact List.mem_append_right _ (List.mem_map_of_mem (f := (true :: ·)) hmem)

/-- Capacity bound (Q21): any duplicate-free list of length-`k` binary profiles
    has at most `2^k` marks. -/
theorem binary_signature_capacity (k : Nat) (sigs : List (List Bool))
    (hnd : NoDup sigs) (hlen : ∀ s, s ∈ sigs → s.length = k) :
    sigs.length ≤ 2 ^ k := by
  have hle := pigeonhole_noDup sigs (binaryProfiles k) hnd
    (fun s hs => mem_binaryProfiles k s (hlen s hs))
  rwa [binaryProfiles_length] at hle

/-- Five marks cannot receive five distinct 2-bit observation profiles (Q21). -/
theorem five_marks_cannot_have_distinct_two_bit_profiles
    (sigs : List (List Bool)) (h5 : sigs.length = 5)
    (hlen : ∀ s, s ∈ sigs → s.length = 2) : ¬ NoDup sigs := by
  intro hnd
  have hcap := binary_signature_capacity 2 sigs hnd hlen
  omega

/-- Q21 declared observation matrix on carrier `[a, b, c, d]`. -/
def q21Row : Nat → List Bool
  | 0 => [false, false, true, true]
  | 1 => [false, true, false, true]
  | 2 => [false, true, true, false]
  | _ => [false, false, false, false]

def q21Signature (rows : List Nat) (col : Nat) : List Bool :=
  rows.map (fun r => (q21Row r).getD col false)

def allDistinct [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => y == x)) && allDistinct xs

def q21Separates (rows : List Nat) : Bool :=
  allDistinct ([0, 1, 2, 3].map (q21Signature rows))

def q21AllSubsets : List (List Nat) :=
  [[], [0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]

def q21PassingSubsets : List (List Nat) :=
  q21AllSubsets.filter q21Separates

def q21MinSubsets : List (List Nat) :=
  q21PassingSubsets.filter (fun s => s.length == 2)

-- Executable verification of Q21 subset enumeration and all three tied minima
example : q21PassingSubsets = [[0, 1], [0, 2], [1, 2], [0, 1, 2]] := rfl
example : q21MinSubsets = [[0, 1], [0, 2], [1, 2]] := rfl

/-! ## 3. Capstone Q22: Exact Primal-Dual Graph & Cycle Theorems -/

/-! ### 3a. General Finite-Graph Weak Duality (Exact Common-Denominator Arithmetic) -/

structure DirectedEdge where
  src : Nat
  dst : Nat
  report : Int
  weight : Int
  deriving DecidableEq, Repr

def vertexDiv (flows : List (DirectedEdge × Int)) (v : Nat) : Int :=
  match flows with
  | [] => 0
  | (e, lam) :: rest =>
    (if e.dst = v then lam else 0) - (if e.src = v then lam else 0) + vertexDiv rest v

def dotReport (flows : List (DirectedEdge × Int)) : Int :=
  match flows with
  | [] => 0
  | (e, lam) :: rest => lam * e.report + dotReport rest

def dotDiff (flows : List (DirectedEdge × Int)) (f : Nat → Int) : Int :=
  match flows with
  | [] => 0
  | (e, lam) :: rest => lam * (f e.dst - f e.src) + dotDiff rest f

def dotResidual (flows : List (DirectedEdge × Int)) (f : Nat → Int) : Int :=
  match flows with
  | [] => 0
  | (e, lam) :: rest => lam * (e.report - (f e.dst - f e.src)) + dotResidual rest f

def costFlows (flows : List (DirectedEdge × Int)) (f : Nat → Int) : Int :=
  match flows with
  | [] => 0
  | (e, _) :: rest => e.weight * absInt (e.report - (f e.dst - f e.src)) + costFlows rest f

def sumOver (verts : List Nat) (g : Nat → Int) : Int :=
  match verts with
  | [] => 0
  | v :: vs => g v + sumOver vs g

theorem sumOver_congr (verts : List Nat) (g h : Nat → Int) (heq : ∀ v, v ∈ verts → g v = h v) :
    sumOver verts g = sumOver verts h := by
  induction verts with
  | nil => rfl
  | cons v vs ih =>
    simp only [sumOver]
    rw [heq v (List.Mem.head _), ih (fun u hu => heq u (List.Mem.tail _ hu))]

theorem sumOver_add (verts : List Nat) (g h : Nat → Int) :
    sumOver verts (fun v => g v + h v) = sumOver verts g + sumOver verts h := by
  induction verts with
  | nil => rfl
  | cons v vs ih => simp only [sumOver, ih]; omega

theorem sumOver_sub (verts : List Nat) (g h : Nat → Int) :
    sumOver verts (fun v => g v - h v) = sumOver verts g - sumOver verts h := by
  induction verts with
  | nil => rfl
  | cons v vs ih => simp only [sumOver, ih]; omega

theorem sumOver_zero (verts : List Nat) : sumOver verts (fun _ => 0) = 0 := by
  induction verts with
  | nil => rfl
  | cons v vs ih => simp only [sumOver, ih]; omega

theorem sumOver_ite_not_mem (verts : List Nat) (u : Nat) (k : Int) (f : Nat → Int)
    (hnotin : u ∉ verts) :
    sumOver verts (fun v => (if u = v then k else 0) * f v) = 0 := by
  induction verts with
  | nil => rfl
  | cons v vs ih =>
    have huv : u ≠ v := fun h => hnotin (h ▸ List.Mem.head _)
    have hrest : u ∉ vs := fun h => hnotin (List.Mem.tail _ h)
    simp only [sumOver]
    rw [if_neg huv, Int.zero_mul, ih hrest]
    omega

theorem sumOver_ite_eq (verts : List Nat) (u : Nat) (k : Int) (f : Nat → Int)
    (hnd : NoDup verts) (hmem : u ∈ verts) :
    sumOver verts (fun v => (if u = v then k else 0) * f v) = k * f u := by
  induction hnd with
  | nil => cases hmem
  | @cons v vs hnotin _ ih =>
    simp only [sumOver]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, sumOver_ite_not_mem vs u k f hnotin]
      omega
    · rw [if_neg huv, Int.zero_mul]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact absurd rfl huv
      · rw [ih hmem']
        omega

/-- Integration by parts on any finite directed graph:
    `λ · df = ∑_v div(λ, v) · f(v)`. -/
theorem dotDiff_eq_sumOver_div (verts : List Nat) (flows : List (DirectedEdge × Int))
    (f : Nat → Int) (hnd : NoDup verts)
    (hend : ∀ p, p ∈ flows → p.1.src ∈ verts ∧ p.1.dst ∈ verts) :
    dotDiff flows f = sumOver verts (fun v => vertexDiv flows v * f v) := by
  induction flows with
  | nil =>
    simp only [dotDiff, vertexDiv, Int.zero_mul]
    exact (sumOver_zero verts).symm
  | cons head rest ih =>
    rcases head with ⟨e, lam⟩
    have hhead := hend (e, lam) (List.Mem.head _)
    have hrest : ∀ p, p ∈ rest → p.1.src ∈ verts ∧ p.1.dst ∈ verts :=
      fun p hp => hend p (List.Mem.tail _ hp)
    have hsplit : ∀ v,
        vertexDiv ((e, lam) :: rest) v * f v =
        ((if e.dst = v then lam else 0) * f v - (if e.src = v then lam else 0) * f v) +
        vertexDiv rest v * f v := by
      intro v
      simp only [vertexDiv, Int.add_mul, Int.sub_mul]
    rw [sumOver_congr verts _ _ (fun v _ => hsplit v), sumOver_add, sumOver_sub,
        sumOver_ite_eq verts e.dst lam f hnd hhead.2,
        sumOver_ite_eq verts e.src lam f hnd hhead.1,
        ← ih hrest]
    simp only [dotDiff, Int.mul_sub]

theorem dotReport_eq_dotResidual_add_dotDiff (flows : List (DirectedEdge × Int)) (f : Nat → Int) :
    dotReport flows = dotResidual flows f + dotDiff flows f := by
  induction flows with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨e, lam⟩
    simp only [dotReport, dotResidual, dotDiff, ih]
    have hterm : lam * e.report = lam * (e.report - (f e.dst - f e.src)) + lam * (f e.dst - f e.src) := by
      rw [← Int.mul_add]
      congr 1
      omega
    omega

theorem dotResidual_le_costFlows (flows : List (DirectedEdge × Int)) (f : Nat → Int)
    (hcap : ∀ p, p ∈ flows → absInt p.2 ≤ p.1.weight) :
    dotResidual flows f ≤ costFlows flows f := by
  induction flows with
  | nil => exact Int.le_refl _
  | cons head rest ih =>
    rcases head with ⟨e, lam⟩
    have h1 : absInt lam ≤ e.weight := hcap (e, lam) (List.Mem.head _)
    have h2 : dotResidual rest f ≤ costFlows rest f :=
      ih (fun p hp => hcap p (List.Mem.tail _ hp))
    have hterm1 : lam * (e.report - (f e.dst - f e.src)) ≤
                  absInt lam * absInt (e.report - (f e.dst - f e.src)) :=
      mul_le_abs_mul_abs lam (e.report - (f e.dst - f e.src))
    have hterm2 : absInt lam * absInt (e.report - (f e.dst - f e.src)) ≤
                  e.weight * absInt (e.report - (f e.dst - f e.src)) :=
      mul_le_mul_of_nonneg_right' h1 (absInt_nonneg _)
    simp only [dotResidual, costFlows]
    omega

/-- Weak duality (Q22) on any finite directed graph: every zero-divergence,
    capacity-feasible circulation lower-bounds `C(f)` for every potential `f`. -/
theorem graph_weak_duality (verts : List Nat) (flows : List (DirectedEdge × Int))
    (f : Nat → Int) (hnd : NoDup verts)
    (hend : ∀ p, p ∈ flows → p.1.src ∈ verts ∧ p.1.dst ∈ verts)
    (hdiv : ∀ v, v ∈ verts → vertexDiv flows v = 0)
    (hcap : ∀ p, p ∈ flows → absInt p.2 ≤ p.1.weight) :
    dotReport flows ≤ costFlows flows f := by
  have hzero : dotDiff flows f = 0 := by
    rw [dotDiff_eq_sumOver_div verts flows f hnd hend]
    rw [sumOver_congr verts _ (fun _ => 0) (fun v hv => by rw [hdiv v hv, Int.zero_mul])]
    exact sumOver_zero verts
  rw [dotReport_eq_dotResidual_add_dotDiff flows f, hzero]
  have hle := dotResidual_le_costFlows flows f hcap
  omega

/-! ### 3b. Strong Duality on Any Single Oriented `n`-Cycle (`n ≥ 1`) -/

def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, g => sumN k g + g k

theorem sumN_congr (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i = g i) :
    sumN k f = sumN k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumN_sub (k : Nat) (f g : Nat → Int) :
    sumN k (fun i => f i - g i) = sumN k f - sumN k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumN, ih]; omega

theorem sumN_mul_left (k : Nat) (a : Int) (f : Nat → Int) :
    sumN k (fun i => a * f i) = a * sumN k f := by
  induction k with
  | zero => simp [sumN]
  | succ k ih => simp only [sumN, ih, Int.mul_add]

theorem sumN_le (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i ≤ g i) :
    sumN k f ≤ sumN k g := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    simp only [sumN]
    omega

theorem absInt_sumN_le (k : Nat) (f : Nat → Int) :
    absInt (sumN k f) ≤ sumN k (fun i => absInt (f i)) := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    simp only [sumN]
    have h := absInt_add_le (sumN k f) (f k)
    omega

theorem sumN_single (k idx : Nat) (val : Int) :
    sumN k (fun i => if i = idx then val else 0) = if idx < k then val else 0 := by
  induction k with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN, ih]
    by_cases h1 : k = idx
    · subst h1
      have hlt1 : ¬ (k < k) := by omega
      have hlt2 : k < k + 1 := by omega
      rw [if_pos rfl, if_neg hlt1, if_pos hlt2]
      omega
    · have h2 : idx < k ↔ idx < k + 1 := by omega
      rw [if_neg h1]
      by_cases hlt : idx < k
      · rw [if_pos hlt, if_pos (h2.mp hlt)]; omega
      · rw [if_neg hlt, if_neg (fun h => hlt (h2.mpr h))]; omega

/-- Edge `i` on the oriented `n`-cycle connects vertex `i` to `(i + 1) mod n`. -/
def cycleDiff (n : Nat) (f : Nat → Int) (i : Nat) : Int :=
  if i + 1 < n then f (i + 1) - f i else f 0 - f i

def cycleResidual (n : Nat) (c f : Nat → Int) (i : Nat) : Int :=
  c i - cycleDiff n f i

def cycleCost (n : Nat) (w c f : Nat → Int) : Int :=
  sumN n (fun i => w i * absInt (cycleResidual n c f i))

theorem sumN_cycleDiff_prefix (n k : Nat) (f : Nat → Int) (hk : k < n) :
    sumN k (cycleDiff n f) = f k - f 0 := by
  induction k with
  | zero => simp [sumN]
  | succ k ih =>
    have hlt : k + 1 < n := hk
    have hprev := ih (by omega)
    simp only [sumN, hprev, cycleDiff]
    rw [if_pos hlt]
    omega

/-- Edge differences telescope to 0 around any oriented cycle of length `n ≥ 1`. -/
theorem sumN_cycleDiff_zero (n : Nat) (hn : 0 < n) (f : Nat → Int) :
    sumN n (cycleDiff n f) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have hpre := sumN_cycleDiff_prefix (m + 1) m f (by omega)
    simp only [sumN, hpre, cycleDiff]
    have hnot : ¬ (m + 1 < m + 1) := by omega
    rw [if_neg hnot]
    omega

/-- Cycle lower bound: every potential `f` obeys `C(f) ≥ m · |H|`. -/
theorem cycle_lower_bound (n : Nat) (hn : 0 < n) (w c f : Nat → Int) (m : Int)
    (hm : 0 ≤ m) (hmin : ∀ i, i < n → m ≤ w i) :
    m * absInt (sumN n c) ≤ cycleCost n w c f := by
  have hres_sum : sumN n (cycleResidual n c f) = sumN n c := by
    unfold cycleResidual
    rw [sumN_sub, sumN_cycleDiff_zero n hn f]
    omega
  have habs : absInt (sumN n c) ≤ sumN n (fun i => absInt (cycleResidual n c f i)) := by
    rw [← hres_sum]
    exact absInt_sumN_le n (cycleResidual n c f)
  have h1 : m * absInt (sumN n c) ≤
            sumN n (fun i => m * absInt (cycleResidual n c f i)) := by
    rw [sumN_mul_left]
    exact mul_le_mul_of_nonneg_left' habs hm
  have h2 : sumN n (fun i => m * absInt (cycleResidual n c f i)) ≤ cycleCost n w c f := by
    unfold cycleCost
    exact sumN_le n _ _ (fun i hi => mul_le_mul_of_nonneg_right' (hmin i hi) (absInt_nonneg _))
  omega

/-- Optimal primal potential: put all residual `H = sumN n c` on a least-weight
    edge `eStar` and integrate the zero-sum differences around the cycle. -/
def optTargetDiff (n eStar : Nat) (c : Nat → Int) (i : Nat) : Int :=
  c i - (if i = eStar then sumN n c else 0)

def optPot (n eStar : Nat) (c : Nat → Int) (k : Nat) : Int :=
  sumN k (optTargetDiff n eStar c)

theorem sumN_optTargetDiff_zero (n eStar : Nat) (he : eStar < n) (c : Nat → Int) :
    sumN n (optTargetDiff n eStar c) = 0 := by
  unfold optTargetDiff
  rw [sumN_sub, sumN_single, if_pos he]
  omega

theorem cycleDiff_optPot (n eStar : Nat) (he : eStar < n) (c : Nat → Int)
    (i : Nat) (hi : i < n) :
    cycleDiff n (optPot n eStar c) i = optTargetDiff n eStar c i := by
  unfold cycleDiff
  by_cases hnext : i + 1 < n
  · rw [if_pos hnext]
    simp only [optPot, sumN]
    omega
  · rw [if_neg hnext]
    have hni : i + 1 = n := by omega
    have htot := sumN_optTargetDiff_zero n eStar he c
    rw [← hni] at htot
    simp only [sumN] at htot
    simp only [optPot, sumN]
    omega

theorem cycleCost_optPot (n eStar : Nat) (he : eStar < n) (w c : Nat → Int) :
    cycleCost n w c (optPot n eStar c) = w eStar * absInt (sumN n c) := by
  unfold cycleCost
  have hterm : ∀ i, i < n →
      w i * absInt (cycleResidual n c (optPot n eStar c) i) =
      if i = eStar then w eStar * absInt (sumN n c) else 0 := by
    intro i hi
    unfold cycleResidual
    rw [cycleDiff_optPot n eStar he c i hi]
    unfold optTargetDiff
    by_cases hie : i = eStar
    · subst hie
      rw [if_pos rfl, if_pos rfl]
      congr 2
      omega
    · rw [if_neg hie, if_neg hie]
      have hz : c i - (c i - 0) = 0 := by omega
      rw [hz, absInt_zero, Int.mul_zero]
  rw [sumN_congr n _ _ hterm, sumN_single, if_pos he]

/-- Optimal constant circulation `λ* = m · sign(H)` covering `H > 0`, `H < 0`, `H = 0`. -/
def optDual (m H : Int) : Int :=
  if 0 < H then m else if H < 0 then -m else 0

theorem optDual_abs_le (m H : Int) (hm : 0 ≤ m) : absInt (optDual m H) ≤ m := by
  unfold optDual absInt
  split
  · split <;> omega
  · split
    · split <;> omega
    · split <;> omega

theorem optDual_mul_eq (m H : Int) : optDual m H * H = m * absInt H := by
  unfold optDual absInt
  split
  · next hgt =>
    have hnot : ¬ (H < 0) := by omega
    rw [if_neg hnot]
  · next hngt =>
    split
    · next hlt =>
      rw [if_pos hlt, Int.neg_mul, Int.mul_neg]
    · next hnlt =>
      have hzero : H = 0 := by omega
      subst hzero
      simp

/-- Exact strong duality on any single oriented `n`-cycle (`n ≥ 1`, Q22):
    primal cost `C(f*)` equals dual objective `λ* · c` equals `m · |H|`,
    and every potential `f` obeys `C(f) ≥ m · |H|`. -/
theorem cycle_strong_duality (n eStar : Nat) (he : eStar < n)
    (w c : Nat → Int) (m : Int)
    (hm : 0 ≤ m) (hmin : ∀ i, i < n → m ≤ w i) (hach : w eStar = m) :
    let H := sumN n c
    let fStar := optPot n eStar c
    let lamStar := optDual m H
    (∀ f, m * absInt H ≤ cycleCost n w c f) ∧
    cycleCost n w c fStar = m * absInt H ∧
    (∀ i, i < n → absInt lamStar ≤ w i) ∧
    sumN n (fun i => lamStar * c i) = m * absInt H := by
  have hn : 0 < n := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    exact cycle_lower_bound n hn w c f m hm hmin
  · rw [cycleCost_optPot n eStar he w c, hach]
  · intro i hi
    have h1 := optDual_abs_le m (sumN n c) hm
    have h2 := hmin i hi
    omega
  · rw [sumN_mul_left]
    exact optDual_mul_eq m (sumN n c)

/-! ### 3c. Exact Rational Checks for the Two Worked Q22 Triangle Instances -/

structure RatVal where
  num : Int
  den : Nat
  den_pos : 0 < den := by decide
  deriving Repr

def RatVal.ofInt (n : Int) : RatVal := ⟨n, 1, by decide⟩

def RatVal.add (a b : RatVal) : RatVal :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatVal.sub (a b : RatVal) : RatVal :=
  ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatVal.mul (a b : RatVal) : RatVal :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatVal.abs (a : RatVal) : RatVal :=
  ⟨absInt a.num, a.den, a.den_pos⟩

def RatVal.beq (a b : RatVal) : Bool :=
  a.num * Int.ofNat b.den == b.num * Int.ofNat a.den

def RatVal.ble (a b : RatVal) : Bool :=
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

def triCheck (c w f lam : RatVal × RatVal × RatVal) (target : RatVal) : Bool :=
  let (c1, c2, c3) := c
  let (w1, w2, w3) := w
  let (fa, fb, fc) := f
  let (l1, l2, l3) := lam
  -- Edge differences df = (f(b)-f(a), f(c)-f(b), f(a)-f(c))
  let r1 := RatVal.sub c1 (RatVal.sub fb fa)
  let r2 := RatVal.sub c2 (RatVal.sub fc fb)
  let r3 := RatVal.sub c3 (RatVal.sub fa fc)
  let cost := RatVal.add (RatVal.mul w1 (RatVal.abs r1))
                (RatVal.add (RatVal.mul w2 (RatVal.abs r2)) (RatVal.mul w3 (RatVal.abs r3)))
  let dual := RatVal.add (RatVal.mul l1 c1)
                (RatVal.add (RatVal.mul l2 c2) (RatVal.mul l3 c3))
  let zeroDiv := RatVal.beq l1 l2 && RatVal.beq l2 l3
  let capOk := RatVal.ble (RatVal.abs l1) w1 &&
               RatVal.ble (RatVal.abs l2) w2 &&
               RatVal.ble (RatVal.abs l3) w3
  zeroDiv && capOk && RatVal.beq cost target && RatVal.beq dual target

-- Q22 Instance 1: reports (1, 1, 1), weights (1, 1, 1), f = (0, -2, -1), λ = (1, 1, 1), opt = 3
example :
    triCheck
      (RatVal.ofInt 1, RatVal.ofInt 1, RatVal.ofInt 1)
      (RatVal.ofInt 1, RatVal.ofInt 1, RatVal.ofInt 1)
      (RatVal.ofInt 0, RatVal.ofInt (-2), RatVal.ofInt (-1))
      (RatVal.ofInt 1, RatVal.ofInt 1, RatVal.ofInt 1)
      (RatVal.ofInt 3) = true := rfl

-- Q22 Instance 2: reports (1/2, -1/3, 5/6), weights (2, 3, 1), f = (0, 1/2, 1/6), λ = (1, 1, 1), opt = 1
example :
    triCheck
      (⟨1, 2, by decide⟩, ⟨-1, 3, by decide⟩, ⟨5, 6, by decide⟩)
      (RatVal.ofInt 2, RatVal.ofInt 3, RatVal.ofInt 1)
      (RatVal.ofInt 0, ⟨1, 2, by decide⟩, ⟨1, 6, by decide⟩)
      (RatVal.ofInt 1, RatVal.ofInt 1, RatVal.ofInt 1)
      (RatVal.ofInt 1) = true := rfl

/-! ## 4. Capstone Q23: Ordered Simplices, Horns, and Boundary ∂² = 0 -/

abbrev Simplex (α : Type) := List α
abbrev Chain (α : Type) := List (Int × Simplex α)

def deleteAt : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: deleteAt n xs

/-- Codimension-1 faces of `target` omitting the face opposite `omitIdx`. -/
def hornFaces (target : Simplex α) (omitIdx : Nat) : List (Simplex α) :=
  ((List.range target.length).filter (fun i => i != omitIdx)).map (fun i => deleteAt i target)

def omittedFace (target : Simplex α) (omitIdx : Nat) : Simplex α :=
  deleteAt omitIdx target

def coeff [DecidableEq α] (ch : Chain α) (s : Simplex α) : Int :=
  match ch with
  | [] => 0
  | (k, t) :: rest => (if t = s then k else 0) + coeff rest s

def scaleChain (k : Int) (ch : Chain α) : Chain α :=
  ch.map (fun (c, s) => (k * c, s))

def consChain (x : α) (ch : Chain α) : Chain α :=
  ch.map (fun (c, s) => (c, x :: s))

/-- Recursive alternating vertex-deletion boundary operator:
    `∂[v0, v1, ..., vn] = [v1, ..., vn] - cons_{v0}(∂[v1, ..., vn])`. -/
def boundarySimplex : Simplex α → Chain α
  | [] => []
  | x :: xs => (1, xs) :: scaleChain (-1) (consChain x (boundarySimplex xs))

def boundary : Chain α → Chain α
  | [] => []
  | (k, s) :: rest => scaleChain k (boundarySimplex s) ++ boundary rest

theorem coeff_append [DecidableEq α] (c1 c2 : Chain α) (s : Simplex α) :
    coeff (c1 ++ c2) s = coeff c1 s + coeff c2 s := by
  induction c1 with
  | nil => simp [coeff]
  | cons head rest ih =>
    rcases head with ⟨k, t⟩
    simp only [List.cons_append, coeff, ih]
    omega

theorem coeff_scaleChain [DecidableEq α] (k : Int) (c : Chain α) (s : Simplex α) :
    coeff (scaleChain k c) s = k * coeff c s := by
  induction c with
  | nil => simp [scaleChain, coeff]
  | cons head rest ih =>
    rcases head with ⟨m, t⟩
    simp only [scaleChain, List.map_cons, coeff, ih, Int.mul_add]
    by_cases hts : t = s
    · rw [if_pos hts, if_pos hts]
    · rw [if_neg hts, if_neg hts, Int.mul_zero]

theorem consChain_append (x : α) (c1 c2 : Chain α) :
    consChain x (c1 ++ c2) = consChain x c1 ++ consChain x c2 := by
  induction c1 with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨m, t⟩
    simp only [List.cons_append, consChain, List.map_cons]
    exact congrArg ((m, x :: t) :: ·) ih

theorem consChain_scaleChain (x : α) (k : Int) (c : Chain α) :
    consChain x (scaleChain k c) = scaleChain k (consChain x c) := by
  induction c with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨m, t⟩
    simp only [consChain, scaleChain, List.map_cons]
    exact congrArg ((k * m, x :: t) :: ·) ih

theorem coeff_consChain_nil [DecidableEq α] (x : α) (c : Chain α) :
    coeff (consChain x c) [] = 0 := by
  induction c with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨m, t⟩
    simp only [consChain, List.map_cons, coeff, ih]
    have hne : x :: t ≠ [] := List.cons_ne_nil x t
    rw [if_neg hne]
    omega

theorem coeff_consChain_cons [DecidableEq α] (x y : α) (ys : Simplex α) (c : Chain α) :
    coeff (consChain x c) (y :: ys) = if x = y then coeff c ys else 0 := by
  induction c with
  | nil =>
    simp only [consChain, List.map_nil, coeff]
    split <;> rfl
  | cons head rest ih =>
    rcases head with ⟨m, t⟩
    simp only [consChain, List.map_cons, coeff, ih]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, if_pos rfl]
      by_cases hty : t = ys
      · subst hty
        rw [if_pos rfl, if_pos rfl]
      · have hne : x :: t ≠ x :: ys := fun h => hty (List.cons.inj h).2
        rw [if_neg hne, if_neg hty]
    · have hne : x :: t ≠ y :: ys := fun h => hxy (List.cons.inj h).1
      rw [if_neg hne, if_neg hxy]
      omega

theorem coeff_consChain_zero [DecidableEq α] (x : α) (c : Chain α)
    (hz : ∀ t, coeff c t = 0) : ∀ t, coeff (consChain x c) t = 0 := by
  intro t
  cases t with
  | nil => exact coeff_consChain_nil x c
  | cons y ys =>
    rw [coeff_consChain_cons]
    split
    · exact hz ys
    · rfl

theorem coeff_boundary_scaleChain [DecidableEq α] (k : Int) (c : Chain α) (t : Simplex α) :
    coeff (boundary (scaleChain k c)) t = k * coeff (boundary c) t := by
  induction c with
  | nil => simp [scaleChain, boundary, coeff]
  | cons head rest ih =>
    rcases head with ⟨m, s⟩
    simp only [scaleChain, List.map_cons, boundary]
    rw [coeff_append, coeff_append, coeff_scaleChain, coeff_scaleChain, ih, Int.mul_add, Int.mul_assoc]

theorem coeff_boundary_consChain [DecidableEq α] (x : α) (c : Chain α) (t : Simplex α) :
    coeff (boundary (consChain x c)) t = coeff c t - coeff (consChain x (boundary c)) t := by
  induction c with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨k, s⟩
    simp only [consChain, List.map_cons, boundary, boundarySimplex]
    rw [consChain_append, consChain_scaleChain, coeff_append, coeff_append,
        coeff_scaleChain, coeff_scaleChain, ih]
    simp only [coeff]
    rw [coeff_scaleChain, Int.mul_add]
    have hneg : k * (-1 * coeff (consChain x (boundarySimplex s)) t) =
                -(k * coeff (consChain x (boundarySimplex s)) t) := by
      rw [← Int.mul_assoc, Int.mul_neg, Int.mul_one, Int.neg_mul]
    rw [hneg]
    by_cases hst : s = t
    · rw [if_pos hst, if_pos hst, Int.mul_one]
      omega
    · rw [if_neg hst, if_neg hst, Int.mul_zero]
      omega

/-- Fundamental simplicial identity: `∂(∂(s)) = 0` for every ordered simplex `s`
    in any dimension (Q23). -/
theorem boundary_boundary_simplex_zero [DecidableEq α] (s : Simplex α) :
    ∀ t, coeff (boundary (boundarySimplex s)) t = 0 := by
  induction s with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro t
    simp only [boundarySimplex, boundary]
    rw [coeff_append, coeff_scaleChain, coeff_boundary_scaleChain, coeff_boundary_consChain]
    have hzero : coeff (consChain x (boundary (boundarySimplex xs))) t = 0 :=
      coeff_consChain_zero x (boundary (boundarySimplex xs)) ih t
    rw [hzero]
    omega

/-- Linearity extends `∂² = 0` to all formal chains. -/
theorem boundary_boundary_zero [DecidableEq α] (c : Chain α) :
    ∀ t, coeff (boundary (boundary c)) t = 0 := by
  induction c with
  | nil => intro _; rfl
  | cons head rest ih =>
    rcases head with ⟨k, s⟩
    simp only [boundary]
    intro t
    have h_app : ∀ c1 c2 : Chain α, boundary (c1 ++ c2) = boundary c1 ++ boundary c2 := by
      intro c1 c2
      induction c1 with
      | nil => rfl
      | cons h1 r1 ihr =>
        rcases h1 with ⟨m, u⟩
        simp only [List.cons_append, boundary, ihr, List.append_assoc]
    rw [h_app, coeff_append, coeff_boundary_scaleChain,
        boundary_boundary_simplex_zero s t, ih t, Int.mul_zero]
    omega

/-! ### 4b. Explicit Q23 Horns, Tetrahedron Boundary, and K4 Controls -/

-- Inner 2-horn Λ^2_1 of [a, b, c] retains bc, ab and omits ac
example : hornFaces ["a", "b", "c"] 1 = [["b", "c"], ["a", "b"]] := rfl
example : omittedFace ["a", "b", "c"] 1 = ["a", "c"] := rfl

-- 3-horn Λ^3_1 of [a, b, c, d] retains bcd, abd, abc and omits acd
example : hornFaces ["a", "b", "c", "d"] 1 = [["b", "c", "d"], ["a", "b", "d"], ["a", "b", "c"]] := rfl
example : omittedFace ["a", "b", "c", "d"] 1 = ["a", "c", "d"] := rfl

-- Oriented tetrahedron boundary ∂[a, b, c, d] = [b,c,d] - [a,c,d] + [a,b,d] - [a,b,c]
example :
    boundarySimplex ["a", "b", "c", "d"] =
      [(1, ["b", "c", "d"]), (-1, ["a", "c", "d"]), (1, ["a", "b", "d"]), (-1, ["a", "b", "c"])] := rfl

-- Explicit edge-by-edge cancellation on the tetrahedron's double boundary
example :
    ∀ e ∈ [["a", "b"], ["a", "c"], ["a", "d"], ["b", "c"], ["b", "d"], ["c", "d"]],
      coeff (boundary (boundarySimplex ["a", "b", "c", "d"])) e = 0 := by
  intro e _
  exact boundary_boundary_simplex_zero ["a", "b", "c", "d"] e

-- Connected graph cycle rank m - n + 1 for K4 (n = 4, m = 6) is 3
def cycleRank (n m : Nat) : Nat := m - n + 1
example : cycleRank 4 6 = 3 := rfl

-- Zero-defect assignment on the 6 edges of K4 (vertices 0, 1, 2, 3)
def k4ZeroFlows : List (DirectedEdge × Int) :=
  [ (⟨0, 1, 0, 1⟩, 0), (⟨0, 2, 0, 1⟩, 0), (⟨0, 3, 0, 1⟩, 0),
    (⟨1, 2, 0, 1⟩, 0), (⟨1, 3, 0, 1⟩, 0), (⟨2, 3, 0, 1⟩, 0) ]

example : costFlows k4ZeroFlows (fun _ => 0) = 0 := rfl

end SymbolGameCapstones

```

Together, `SymbolGame.lean` and `SymbolGameCapstones.lean` cover the full Paper 000 arc—from the finite packet checker, typed prompt/replay contracts, and fuel-bounded sessions through the exact Q21–Q23 mathematical capstones—while keeping every theorem cleanly scoped to its declared finite model and exact arithmetic.

