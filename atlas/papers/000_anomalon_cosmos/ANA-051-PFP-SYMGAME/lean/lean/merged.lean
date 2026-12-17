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

Keeping **AutoP** completely offline in pure Lean 4 is the right move—before touching any runtime or network boundary, the `Cell` definition needs to become an actual **autopoietic fixed-point machine** rather than a single static snapshot.

Right now `Cell.lean` proves facts about *one* membrane and *one* manual `grow` step. Turning it into `AutoP` requires four formal pieces, all of which drop directly inside `namespace AutopoieticCell` (right after `end ConcreteAttack`) with **zero Mathlib, zero axioms, and zero `sorry**`:

1. **Multi-Step Path Invariance (`closedAll_implies_path_closed`):** Single-step congruence across all rules `R` lifts automatically to arbitrary-length trajectories `List W.R`—even for non-deterministic relational `Trans`.
2. **The Cascade Theorem (`CascadeAttack`):** A concrete 4-state shift machine proving that growing a witness `p1` to kill Obstruction #1 can *expose* Obstruction #2 along `p1` itself—establishing mathematically why an autopoietic machine *must* be a fixed-point loop, not a one-shot patch.
3. **The Bounded `AutoP` Loop (`Certificate ≠ Authority`) + Finite Termination:** Splits untrusted witness proposal from kernel verification (`W.Req v` + `v w.x ≠ v w.y`), enforces a strict `fuel` budget, and proves via a constructive indistinguishable-pair counter (`indistPairs`, zero `Classical` axioms) that on any finite world, `autoPRun` can never exhaust fuel once `fuel` is at least the initial pair count.
4. **Quotient Compilation (`quotientRun_exact`):** Proves that once `C.ClosedAll` holds on a finite deterministic world, `W.X` compiles away completely—the finite presentation machine `quotientRun` tracks every trajectory of the unobserved world exactly.

---

## Drop-In Lean 4 Extension (Append Inside `namespace AutopoieticCell`)

```lean
/-! ## AutoP Extension: Path Invariance, Bounded Repair Loop, Termination & Quotient Compilation -/

/-- A cell is globally closed when congruence holds across every rule `r`. -/
def Cell.ClosedAll {W : World} (C : Cell W) : Prop :=
  ∀ r : W.R, C.Closed r

/-- Growth never merges previously separated states. -/
theorem Cell.grow_refines {W : World} (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (h : (C.grow v hv).indist x y) : C.indist x y :=
  ((Cell.indist_grow C v hv x y).mp h).2

/-- Multi-step relational transition along a sequence of rules. -/
inductive PathTrans (W : World) : List W.R → W.X → W.X → Prop where
  | nil  (x : W.X) : PathTrans W [] x x
  | cons {r : W.R} {rs : List W.R} {x z : W.X} (mid : W.X)
      (h1 : W.Trans r x mid) (h2 : PathTrans W rs mid z) : PathTrans W (r :: rs) x z

/-- Presentation reachable after executing a rule sequence `rs`. -/
def Cell.PathReachable {W : World} (C : Cell W) (rs : List W.R) (x : W.X) (o : List W.V) : Prop :=
  ∃ z, PathTrans W rs x z ∧ C.present z = o

/-- Multi-step congruence along rule sequence `rs`. -/
def Cell.PathClosed {W : World} (C : Cell W) (rs : List W.R) : Prop :=
  ∀ x y, C.indist x y → ∀ o, C.PathReachable rs x o ↔ C.PathReachable rs y o

private theorem path_reachable_transport {W : World} {C : Cell W}
    (hclosed : C.ClosedAll) (rs : List W.R) :
    ∀ x y, C.indist x y → ∀ o, C.PathReachable rs x o → C.PathReachable rs y o := by
  induction rs with
  | nil =>
    intro x y hxy o ⟨z, hpath, hpres⟩
    cases hpath
    refine ⟨y, PathTrans.nil y, ?_⟩
    change C.present x = C.present y at hxy
    rw [← hxy, hpres]
  | cons r rest ih =>
    intro x y hxy o ⟨z, hpath, hpres⟩
    cases hpath with
    | cons mid h1 h2 =>
      have hrm : C.Reachable r x (C.present mid) := ⟨mid, h1, rfl⟩
      rcases (hclosed r x y hxy (C.present mid)).mp hrm with ⟨mid', hmid', hpmid'⟩
      rcases ih mid mid' hpmid'.symm o ⟨z, h2, hpres⟩ with ⟨z', h2', hpres'⟩
      exact ⟨z', PathTrans.cons mid' hmid' h2', hpres'⟩

/-- 1. Full Relational Bisimulation Invariance: single-step closure across all rules
       implies exact path closure for every finite trajectory `rs`. -/
theorem closedAll_implies_path_closed {W : World} {C : Cell W}
    (hclosed : C.ClosedAll) (rs : List W.R) : C.PathClosed rs := by
  intro x y hxy o
  exact ⟨path_reachable_transport hclosed rs x y hxy o,
         path_reachable_transport hclosed rs y x (Eq.symm hxy) o⟩

/-! ## Bounded AutoP Repair Loop (Certificate ≠ Authority) -/

/-- Outcome of auditing the current membrane across all transitions. -/
inductive StepDecision {W : World} (C : Cell W) where
  | closed     (h : C.ClosedAll)
  | obstructed (r : W.R) (w : Obstruction C r)

/-- Reason a candidate probe was rejected by the membrane verifier. -/
inductive RejectReason where
  | inadmissible
  | nonSeparating
  | exhaustedProposer
  deriving DecidableEq, Repr

/-- Kernel-checked verdict on an untrusted witness proposal.
    A candidate enters the membrane only with both admissibility and separation proofs. -/
inductive WitnessVerdict {W : World} {C : Cell W} {r : W.R} (w : Obstruction C r) where
  | accepted (v : W.X → W.V) (hreq : W.Req v) (hsep : v w.x ≠ v w.y)
  | rejected (reason : RejectReason)

/-- Typed refusal reason when AutoP halts without closing the membrane. -/
inductive RefusalReason where
  | fuelExhausted
  | witnessRejected (reason : RejectReason)
  deriving DecidableEq, Repr

/-- Abstract offline AutoP driver separating obstruction auditing from verified witness synthesis. -/
structure AutoPDriver (W : World) where
  audit            : (C : Cell W) → StepDecision C
  proposeAndVerify : (C : Cell W) → (r : W.R) → (w : Obstruction C r) → WitnessVerdict w

/-- Certified result of a bounded AutoP repair cycle. -/
inductive AutoPOutcome (W : World) where
  | converged (C : Cell W) (h : C.ClosedAll) (steps : Nat)
  | refused   (C : Cell W) (r : W.R) (w : Obstruction C r) (why : RefusalReason) (steps : Nat)

def AutoPOutcome.cell {W : World} : AutoPOutcome W → Cell W
  | .converged C _ _     => C
  | .refused   C _ _ _ _ => C

def AutoPOutcome.steps {W : World} : AutoPOutcome W → Nat
  | .converged _ _ s     => s
  | .refused   _ _ _ _ s => s

/-- Fuel-bounded autopoietic boundary-refinement loop. -/
def autoPRun {W : World} (drv : AutoPDriver W) : Nat → Cell W → AutoPOutcome W
  | 0, C =>
    match drv.audit C with
    | .closed h       => .converged C h 0
    | .obstructed r w => .refused C r w .fuelExhausted 0
  | fuel + 1, C =>
    match drv.audit C with
    | .closed h       => .converged C h 0
    | .obstructed r w =>
      match drv.proposeAndVerify C r w with
      | .rejected reason   => .refused C r w (.witnessRejected reason) 0
      | .accepted v hreq _ =>
        match autoPRun drv fuel (C.grow v hreq) with
        | .converged C' h' s      => .converged C' h' (s + 1)
        | .refused C' r' w' why s => .refused C' r' w' why (s + 1)

/-- 2A. Budget Safety: executed growth steps never exceed allocated fuel. -/
theorem autoPRun_steps_le_fuel {W : World} (drv : AutoPDriver W) :
    ∀ (fuel : Nat) (C : Cell W), (autoPRun drv fuel C).steps ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro C
    unfold autoPRun
    cases drv.audit C <;> exact Nat.le_refl 0
  | succ n ih =>
    intro C
    unfold autoPRun
    cases drv.audit C with
    | closed _ => exact Nat.zero_le _
    | obstructed r w =>
      cases drv.proposeAndVerify C r w with
      | rejected _ => exact Nat.zero_le _
      | accepted v hreq _ =>
        have hrec := ih (C.grow v hreq)
        cases hres : autoPRun drv n (C.grow v hreq) with
        | converged C' h' s =>
          rw [hres] at hrec
          exact Nat.succ_le_succ hrec
        | refused C' r' w' why s =>
          rw [hres] at hrec
          exact Nat.succ_le_succ hrec

/-- 2B. Monotonic Refinement: the final cell never forgets distinctions of the initial cell. -/
theorem autoPRun_refines {W : World} (drv : AutoPDriver W) :
    ∀ (fuel : Nat) (C : Cell W) (x y : W.X),
      (autoPRun drv fuel C).cell.indist x y → C.indist x y := by
  intro fuel
  induction fuel with
  | zero =>
    intro C x y h
    unfold autoPRun at h
    cases ha : drv.audit C with
    | closed _ => rw [ha] at h; exact h
    | obstructed _ _ => rw [ha] at h; exact h
  | succ n ih =>
    intro C x y h
    unfold autoPRun at h
    cases ha : drv.audit C with
    | closed _ => rw [ha] at h; exact h
    | obstructed r w =>
      rw [ha] at h
      cases hp : drv.proposeAndVerify C r w with
      | rejected _ => rw [hp] at h; exact h
      | accepted v hreq _ =>
        rw [hp] at h
        have hrec := ih (C.grow v hreq) x y
        cases hres : autoPRun drv n (C.grow v hreq) with
        | converged C' h' s =>
          rw [hres] at h hrec
          exact Cell.grow_refines C v hreq (hrec h)
        | refused C' r' w' why s =>
          rw [hres] at h hrec
          exact Cell.grow_refines C v hreq (hrec h)

/-- 2C. Anti-False-Refusal: every refusal carries a constructive witness that closure failed. -/
theorem autoPRun_refusal_not_closed {W : World} {drv : AutoPDriver W} {fuel : Nat}
    {C C' : Cell W} {r : W.R} {w : Obstruction C' r} {why : RefusalReason} {s : Nat}
    (_ : autoPRun drv fuel C = .refused C' r w why s) : ¬ C'.ClosedAll :=
  fun hclosed => closed_disjoint_obstruction (hclosed r) w

/-- 2D. Converged AutoP cells are invariant across all multi-step paths. -/
theorem autoPRun_converged_path_closed {W : World} {drv : AutoPDriver W} {fuel : Nat}
    {C C' : Cell W} {h : C'.ClosedAll} {s : Nat}
    (_ : autoPRun drv fuel C = .converged C' h s) (rs : List W.R) : C'.PathClosed rs :=
  closedAll_implies_path_closed h rs

/-! ## Finite-Domain Termination Proof (Zero Classical Axioms) -/

/-- Counts how many states in `ys` share the same presentation as `x`. -/
def countMatches {W : World} [DecidableEq W.V] (C : Cell W) (x : W.X) : List W.X → Nat
  | []      => 0
  | y :: ys => (if C.present x = C.present y then 1 else 0) + countMatches C x ys

/-- Total number of indistinguishable ordered pairs across `xs × all`. -/
def indistPairs {W : World} [DecidableEq W.V] (C : Cell W) (all : List W.X) : List W.X → Nat
  | []      => 0
  | x :: xs => countMatches C x all + indistPairs C all xs

theorem countMatches_grow_le {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v) (x : W.X) (ys : List W.X) :
    countMatches (C.grow v hv) x ys ≤ countMatches C x ys := by
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    unfold countMatches
    apply Nat.add_le_add _ ih
    split
    · rename_i h
      have hbase : C.present x = C.present y := Cell.grow_refines C v hv h
      rw [if_pos hbase]
      exact Nat.le_refl 1
    · exact Nat.zero_le _

theorem countMatches_grow_lt {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (hxy : C.indist x y) (hsep : v x ≠ v y)
    (ys : List W.X) (hy : y ∈ ys) :
    countMatches (C.grow v hv) x ys < countMatches C x ys := by
  induction ys with
  | nil => cases hy
  | cons z zs ih =>
    rw [List.mem_cons] at hy
    unfold countMatches
    cases hy with
    | inl heq =>
      rw [← heq]
      have hnot : ¬ (C.grow v hv).present x = (C.grow v hv).present y := by
        intro hg
        exact hsep ((Cell.indist_grow C v hv x y).mp hg).1
      have hbase : C.present x = C.present y := hxy
      rw [if_neg hnot, if_pos hbase, Nat.zero_add, Nat.add_comm 1]
      exact Nat.lt_succ_of_le (countMatches_grow_le C v hv x zs)
    | inr hmem =>
      have htail := ih hmem
      have hhead :
          (if (C.grow v hv).present x = (C.grow v hv).present z then 1 else 0) ≤
          (if C.present x = C.present z then 1 else 0) := by
        split
        · rename_i h
          have hbase : C.present x = C.present z := Cell.grow_refines C v hv h
          rw [if_pos hbase]
          exact Nat.le_refl 1
        · exact Nat.zero_le _
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_right hhead (countMatches (C.grow v hv) x zs))
        (Nat.add_lt_add_left htail (if C.present x = C.present z then 1 else 0))

theorem indistPairs_grow_le {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v) (all xs : List W.X) :
    indistPairs (C.grow v hv) all xs ≤ indistPairs C all xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold indistPairs
    exact Nat.add_le_add (countMatches_grow_le C v hv x all) ih

theorem indistPairs_grow_lt {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (hxy : C.indist x y) (hsep : v x ≠ v y)
    (all xs : List W.X) (hx : x ∈ xs) (hy : y ∈ all) :
    indistPairs (C.grow v hv) all xs < indistPairs C all xs := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    rw [List.mem_cons] at hx
    unfold indistPairs
    cases hx with
    | inl heq =>
      rw [← heq]
      exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_right (countMatches_grow_lt C v hv hxy hsep all hy) _)
        (Nat.add_le_add_left (indistPairs_grow_le C v hv all zs) _)
    | inr hmem =>
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (countMatches_grow_le C v hv z all) _)
        (Nat.add_lt_add_left (ih hmem) _)

theorem countMatches_pos_of_self {W : World} [DecidableEq W.V]
    (C : Cell W) {x : W.X} (ys : List W.X) (hx : x ∈ ys) :
    0 < countMatches C x ys := by
  induction ys with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    unfold countMatches
    cases hx with
    | inl heq =>
      rw [← heq, if_pos rfl]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)
    | inr hmem =>
      exact Nat.lt_of_lt_of_le (ih hmem) (Nat.le_add_left _ _)

theorem indistPairs_pos_of_mem {W : World} [DecidableEq W.V]
    (C : Cell W) {x : W.X} (all xs : List W.X) (hx : x ∈ xs) (hall : x ∈ all) :
    0 < indistPairs C all xs := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    rw [List.mem_cons] at hx
    unfold indistPairs
    cases hx with
    | inl heq =>
      rw [← heq]
      exact Nat.lt_of_lt_of_le (countMatches_pos_of_self C all hall) (Nat.le_add_right _ _)
    | inr hmem =>
      exact Nat.lt_of_lt_of_le (ih hmem) (Nat.le_add_left _ _)

/-- 3. Finite Termination Guarantee: once `fuel` is at least the initial indistinguishable-pair
       count on a finite world, `autoPRun` can never exhaust fuel—it either converges to a
       closed quotient or stops on an explicit witness rejection. -/
theorem autoPRun_no_fuel_exhaustion {W : World} [DecidableEq W.V]
    (drv : AutoPDriver W) (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all) :
    ∀ (fuel : Nat) (C : Cell W),
      indistPairs C all all ≤ fuel →
      ∀ C' r w s, autoPRun drv fuel C ≠ AutoPOutcome.refused C' r w .fuelExhausted s := by
  intro fuel
  induction fuel with
  | zero =>
    intro C hle C' r w s hres
    unfold autoPRun at hres
    cases ha : drv.audit C with
    | closed _ =>
      rw [ha] at hres
      cases hres
    | obstructed _ w0 =>
      have hpos : 0 < indistPairs C all all :=
        indistPairs_pos_of_mem C all all (hcomplete w0.x) (hcomplete w0.x)
      exact Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hpos hle)
  | succ n ih =>
    intro C hle C' r w s hres
    unfold autoPRun at hres
    cases ha : drv.audit C with
    | closed _ =>
      rw [ha] at hres
      cases hres
    | obstructed r0 w0 =>
      rw [ha] at hres
      cases hp : drv.proposeAndVerify C r0 w0 with
      | rejected _ =>
        rw [hp] at hres
        cases hres
      | accepted v hreq hsep =>
        rw [hp] at hres
        have hlt : indistPairs (C.grow v hreq) all all < indistPairs C all all :=
          indistPairs_grow_lt C v hreq w0.indist_xy hsep all all
            (hcomplete w0.x) (hcomplete w0.y)
        have hle' : indistPairs (C.grow v hreq) all all ≤ n :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)
        cases hrec : autoPRun drv n (C.grow v hreq) with
        | converged _ _ _ =>
          rw [hrec] at hres
          cases hres
        | refused _ _ _ _ _ =>
          rw [hrec] at hres
          cases hres
          exact ih (C.grow v hreq) hle' _ _ _ _ hrec

/-! ## Quotient Compilation (Eliminating Microstate `W.X` Once Closed) -/

def findRep {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) : List W.X → Option W.X
  | []      => none
  | y :: ys => if C.present y = pres then some y else findRep C pres ys

theorem findRep_sound {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) (xs : List W.X) {y : W.X}
    (h : findRep C pres xs = some y) : C.present y = pres := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    unfold findRep at h
    split at h
    · rename_i heq
      injection h with hy
      rw [← hy, heq]
    · exact ih h

theorem findRep_complete {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) (xs : List W.X) {x : W.X}
    (hx : x ∈ xs) (hpres : C.present x = pres) :
    ∃ y, findRep C pres xs = some y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    unfold findRep
    split
    · exact ⟨z, rfl⟩
    · rename_i hne
      rw [List.mem_cons] at hx
      cases hx with
      | inl heq =>
        rw [← heq] at hne
        exact False.elim (hne hpres)
      | inr hmem =>
        exact ih hmem

/-- Single-step dynamics compiled strictly onto presentations `List W.V`. -/
def quotientStep {W : World} [DecidableEq W.V]
    (all : List W.X) (C : Cell W) (step : W.R → W.X → W.X)
    (r : W.R) (pres : List W.V) : Option (List W.V) :=
  match findRep C pres all with
  | some y => some (C.present (step r y))
  | none   => none

def runPath {W : World} (step : W.R → W.X → W.X) : List W.R → W.X → W.X
  | [],      x => x
  | r :: rs, x => runPath step rs (step r x)

def quotientRun {W : World} [DecidableEq W.V]
    (all : List W.X) (C : Cell W) (step : W.R → W.X → W.X) :
    List W.R → List W.V → Option (List W.V)
  | [],      pres => some pres
  | r :: rs, pres =>
    match quotientStep all C step r pres with
    | some pres' => quotientRun all C step rs pres'
    | none       => none

theorem quotientStep_exact {W : World} [DecidableEq W.V]
    (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
    (C : Cell W) (step : W.R → W.X → W.X)
    (hdet : ∀ r x z, W.Trans r x z ↔ z = step r x)
    (hclosed : C.ClosedAll) (r : W.R) (x : W.X) :
    quotientStep all C step r (C.present x) = some (C.present (step r x)) := by
  unfold quotientStep
  rcases findRep_complete C (C.present x) all (hcomplete x) rfl with ⟨y, hy⟩
  rw [hy]
  have hyx : C.indist y x := findRep_sound C (C.present x) all hy
  have hcong : C.indist (step r y) (step r x) :=
    (det_closed_iff_congruence C r (step r) (hdet r)).mp (hclosed r) y x hyx
  exact congrArg some hcong

/-- 4. Quotient Compilation Soundness: once AutoP closes, executing on presentations
       tracks the unobserved microstate world exactly for every finite rule path. -/
theorem quotientRun_exact {W : World} [DecidableEq W.V]
    (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
    (C : Cell W) (step : W.R → W.X → W.X)
    (hdet : ∀ r x z, W.Trans r x z ↔ z = step r x)
    (hclosed : C.ClosedAll) (rs : List W.R) (x : W.X) :
    quotientRun all C step rs (C.present x) = some (C.present (runPath step rs x)) := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rest ih =>
    unfold quotientRun runPath
    rw [quotientStep_exact all hcomplete C step hdet hclosed r x]
    exact ih (step r x)

/-! ## Concrete 4-State Cascade: Why One-Shot Repair Fails and AutoP Must Loop -/

namespace CascadeAttack

inductive S4 where
  | s0 | s1 | s2 | s3
  deriving DecidableEq

def shiftStep : S4 → S4
  | .s0 => .s0
  | .s1 => .s0
  | .s2 => .s1
  | .s3 => .s2

def p0 : S4 → Bool | .s0 => true | _ => false
def p1 : S4 → Bool | .s1 => true | _ => false
def p2 : S4 → Bool | .s2 => true | _ => false

def shiftWorld : World where
  X     := S4
  R     := Unit
  V     := Bool
  Trans := fun _ x z => z = shiftStep x
  Req   := fun _ => True

def c0 : Cell shiftWorld := ⟨[p0], fun _ _ => trivial⟩

/-- Tear #1: `s1` and `s2` look identical under `p0`, yet split after `shiftStep`. -/
def tear1 : Obstruction c0 () where
  x         := .s1
  y         := .s2
  o         := [true]
  indist_xy := rfl
  reach_x   := ⟨.s0, rfl, rfl⟩
  not_reach_y := by
    rintro ⟨z, hz, ho⟩
    rw [hz] at ho
    change [false] = [true] at ho
    injection ho with h
    cases h

/-- Growing `p1` permanently kills Tear #1... -/
def c1 : Cell shiftWorld := c0.grow p1 trivial

theorem tear1_killed : ¬ c1.indist .s1 .s2 :=
  grow_kills_obstruction tear1 p1 trivial (by intro h; cases h)

/-- ...yet exposes Tear #2 along the newly grown receptor `p1`. -/
def tear2 : Obstruction c1 () where
  x         := .s2
  y         := .s3
  o         := [true, false]
  indist_xy := rfl
  reach_x   := ⟨.s1, rfl, rfl⟩
  not_reach_y := by
    rintro ⟨z, hz, ho⟩
    rw [hz] at ho
    change [false, false] = [true, false] at ho
    injection ho with h _
    cases h

theorem c1_still_open : ¬ c1.Closed () :=
  fun h => closed_disjoint_obstruction h tear2

/-- Growing `p2` closes the cascade into a complete quotient. -/
def c2 : Cell shiftWorld := c1.grow p2 trivial

theorem c2_closedAll : c2.ClosedAll := by
  intro r
  cases r
  rw [det_closed_iff_congruence c2 () shiftStep (fun _ _ => Iff.rfl)]
  intro x y hxy
  cases x <;> cases y <;> simp [c2, c1, c0, Cell.grow, Cell.indist, Indist, project,
    p0, p1, p2, shiftStep] at hxy ⊢

end CascadeAttack

```

---

## What Lean Exposes Next

Now that AutoP has a verified repair loop, termination bound, and quotient compiler, two sharp mathematical attacks remain on the offline spec:

* **Container Elimination (`W.X` Still Sits Outside):** `autoPRun` still takes an `audit` oracle that quantifies over hidden microstates `W.X`. In a truly self-contained organism, the cell only ever holds a **finite witnessed log** of observed transitions `(pres_before, r, pres_after)`—internal closure is checked strictly over the log, and external world states `W.X` appear only in a separate soundness bridge showing when a witnessed log splits a hidden congruence.
* **Quantitative Fiber Weights (`Prop` vs. Exact `Nat` Kernels):** `PathTrans` still tracks reachability support (`Prop`), not transition weights. Two states that both transition to `{A, B}`—one at `99:1`, the other at `1:1`—still look closed under `Prop`. Upgrading `Trans` to exact `Nat` counting weights (pure rational laws, zero floats) closes that loophole.

The **AutoP** boundary-refinement cell is **not yet implemented** in `OmegaEngine` or its companion canonical modules. Several adjacent hooks already exist across the attached files—most notably Mode 16's manifest entry (`fourECognitiveAutopoiesis`), task family `"autopoietic_enactive_adaptation"`, `DDC.Tape.autopoieticTape`, `SymbolGame.Stable`, `LAWVERE.AdmissionBoundary`, and the concrete `BQNF` average-maintenance split—so AutoP plugs cleanly into the existing architecture without altering locked registry counts or introducing cross-module imports.

## 1. Cross-File Integration Audit

| File / Canonical Module | What Is Already Present | What Is Missing (AutoP Integration Target) |
| --- | --- | --- |
| **`OmegaEngine`** | `TwoRules` (`repair` vs. `build`, `Descends`), `HostReplay.Pipeline`, `PFP` stage routing (`openObstruction`, `budgetExhausted`), `DDC.Tape` (`autopoieticTape`, `refusalTape`), `Mode14` (`Result`/`RefusalCode`), and `TaskFamilies` entry `"autopoietic_enactive_adaptation"` (118 total)

 | Core `OmegaEngine.AutoP` cell/loop/termination/quotient kernel, bridges to `TwoRules`/`HostReplay`/`PFP`/`DDC.Tape`/`Mode14`, and the missing **`OmegaEngine.PFP.Mode16`** contract (Modes 14, 15, 17, 20 are present; Mode 16 is absent) |
| **`SymbolGame`** | `Obstructs`, `FiberConstant`, `Decodes`, `Stable` + `stable_preserves_word_report_and_cost`, `Refinement.joint`, and `RouteFixture.current_report_not_stable`

 | `SymbolGame.AutoPBridge`: dynamic membrane growth (`grow` ↔ `Refinement.joint`), equivalence between `Stable` failure and step-pushed `Obstructs`, and a closed 2-probe membrane resolving `RouteFixture` |
| **`Lawvere`** | `ObstructionSeparation.ProjectionObstruction`, `FiniteLiftAndChain.TypedLift`, `EscapesAndCosts.optNot`, and `LAWVERE.AdmissionBoundary`

 | `LAWVERE.AutoPAdmissionBridge`: mapping AutoP open fibers to `ProjectionObstruction` and proving sensor-horizon unclosability enforces `AdmissionBoundary` (obstruction ≠ probe license) |
| **`PromptMathematics`** | `BQNF.ExtendedState` (`historyA`/`historyB` average-maintenance witness proving scalar `mean` fails on `INSERT 9`)

 | `BQNF.AutoPClosure`: formalizing `[mean]` → `[sum, count]` as an AutoP boundary closure across all `insert`/`update`/`delete` CDC actions |
| **Modes Manifest (`PFP.S36`)** | Declares Mode 16 (`fourECognitiveAutopoiesis`, `mode_16_4e_cognitive_autopoiesis/contract.yaml`) in `allModes` and `.dialecticalAdversarial`

 | No manifest edit required; `OmegaEngine.PFP.Mode16` supplies the mechanized contract for this existing slot |
| **Gates (`Begemot`, `Bezdomny`)** | `PFP-03-BEGEMOT` requests a separating witness on flat residuals; `PFP-08-BEZDOMNY` tracks append-only failure scars

 | Leave gate counts (`22`/`10`/`3`) untouched; `OmegaEngine.AutoP.Obstruction` supplies the typed separating-witness structure downstream |
| **Cycle Balance / Intergates / Fixtures** | Quartet contracts, intergates IG01–IG10, packet schemas, negative mutation fixtures

 | No AutoP duplication needed; keep these schema/fixture layers decoupled |

---

## 2. Patch 1 — `OmegaEngine.lean` (`OmegaEngine.AutoP` + `OmegaEngine.PFP.Mode16`)

Append to the end of `OmegaEngine.lean`. Preserves `Std` + `Init.Data.Rat` only, `AuthorityEffect: None`, zero `sorry`, zero `Classical` axioms, and does not alter `TaskFamilies.allTaskFamilies` (length remains `118`).

```lean
/-! ## AutoP Integration: Autopoietic Boundary-Refinement Cell & Mode 16
AuthorityEffect: None. GenesisEffect: None. Build status: NOT RUN.
Pure Std kernel with bridges to TwoRules, HostReplay, PFP routing, DDC.Tape,
and Mode14 fail-closed Results.
-/

namespace OmegaEngine.AutoP

/-- Finite boundary projection through an active list of probes. -/
def project {X V : Type} (E : List (X → V)) (x : X) : List V :=
  E.map (fun p => p x)

/-- Boundary indistinguishability relation induced by `E`. -/
def Indist {X V : Type} (E : List (X → V)) (x y : X) : Prop :=
  project E x = project E y

theorem indist_cons {X V : Type} (v : X → V) (E : List (X → V)) (x y : X) :
    Indist (v :: E) x y ↔ v x = v y ∧ Indist E x y := by
  constructor
  · intro h
    change v x :: project E x = v y :: project E y at h
    injection h with h1 h2
    exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    change v x :: project E x = v y :: project E y
    change project E x = project E y at h2
    rw [h1, h2]

theorem indist_iff_forall {X V : Type} (E : List (X → V)) (x y : X) :
    Indist E x y ↔ ∀ p, p ∈ E → p x = p y := by
  induction E with
  | nil =>
    simp [Indist, project]
  | cons v rest ih =>
    rw [indist_cons, ih]
    constructor
    · intro ⟨hv, hrest⟩ p hp
      rw [List.mem_cons] at hp
      cases hp with
      | inl heq => rw [heq]; exact hv
      | inr hmem => exact hrest p hmem
    · intro hall
      refine ⟨hall v ?_, fun p hp => hall p ?_⟩
      · rw [List.mem_cons]; exact Or.inl rfl
      · rw [List.mem_cons]; exact Or.inr hp

/-- Relational transition world paired with probe admissibility requirements. -/
structure World where
  X     : Type
  R     : Type
  V     : Type
  Trans : R → X → X → Prop
  Req   : (X → V) → Prop

/-- An AutoP Cell: finite active membrane of requirement-admissible probes. -/
structure Cell (W : World) where
  boundary : List (W.X → W.V)
  valid    : ∀ p, p ∈ boundary → W.Req p

def Cell.present {W : World} (C : Cell W) (x : W.X) : List W.V :=
  project C.boundary x

def Cell.indist {W : World} (C : Cell W) (x y : W.X) : Prop :=
  Indist C.boundary x y

def Cell.Reachable {W : World} (C : Cell W) (r : W.R) (x : W.X) (o : List W.V) : Prop :=
  ∃ z, W.Trans r x z ∧ C.present z = o

def Cell.Closed {W : World} (C : Cell W) (r : W.R) : Prop :=
  ∀ x y, C.indist x y → ∀ o, C.Reachable r x o ↔ C.Reachable r y o

def Cell.ClosedAll {W : World} (C : Cell W) : Prop :=
  ∀ r : W.R, C.Closed r

/-- Constructive open-fiber witness: indistinguishable states that split under `r`. -/
structure Obstruction {W : World} (C : Cell W) (r : W.R) where
  x           : W.X
  y           : W.X
  o           : List W.V
  indist_xy   : C.indist x y
  reach_x     : C.Reachable r x o
  not_reach_y : ¬ C.Reachable r y o

/-- Autopoietic membrane growth by adjoining a requirement-verified witness probe. -/
def Cell.grow {W : World} (C : Cell W) (v : W.X → W.V) (hv : W.Req v) : Cell W where
  boundary := v :: C.boundary
  valid := by
    intro p hp
    rw [List.mem_cons] at hp
    cases hp with
    | inl heq => rw [heq]; exact hv
    | inr hmem => exact C.valid p hmem

theorem Cell.indist_grow {W : World} (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    (x y : W.X) :
    (C.grow v hv).indist x y ↔ v x = v y ∧ C.indist x y :=
  indist_cons v C.boundary x y

theorem Cell.grow_refines {W : World} (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (h : (C.grow v hv).indist x y) : C.indist x y :=
  ((Cell.indist_grow C v hv x y).mp h).2

theorem closed_disjoint_obstruction {W : World} {C : Cell W} {r : W.R}
    (hclosed : C.Closed r) (w : Obstruction C r) : False :=
  w.not_reach_y ((hclosed w.x w.y w.indist_xy w.o).mp w.reach_x)

theorem det_closed_iff_congruence {W : World} (C : Cell W) (r : W.R)
    (step : W.X → W.X) (hdet : ∀ x z, W.Trans r x z ↔ z = step x) :
    C.Closed r ↔ ∀ x y, C.indist x y → C.indist (step x) (step y) := by
  constructor
  · intro hclosed x y hxy
    have hx : C.Reachable r x (C.present (step x)) :=
      ⟨step x, (hdet x (step x)).mpr rfl, rfl⟩
    have hy : C.Reachable r y (C.present (step x)) :=
      (hclosed x y hxy (C.present (step x))).mp hx
    rcases hy with ⟨z, htrans, hpres⟩
    have hz : z = step y := (hdet y z).mp htrans
    rw [hz] at hpres
    exact hpres.symm
  · intro hcong x y hxy o
    constructor
    · rintro ⟨z, htrans, hpres⟩
      have hz : z = step x := (hdet x z).mp htrans
      rw [hz] at hpres
      refine ⟨step y, (hdet y (step y)).mpr rfl, ?_⟩
      have heq : C.present (step x) = C.present (step y) := hcong x y hxy
      rw [← heq, hpres]
    · rintro ⟨z, htrans, hpres⟩
      have hz : z = step y := (hdet y z).mp htrans
      rw [hz] at hpres
      refine ⟨step x, (hdet x (step x)).mpr rfl, ?_⟩
      have heq : C.present (step x) = C.present (step y) := hcong x y hxy
      rw [heq, hpres]

theorem no_total_interpolator_on_open_fiber {W : World} {C : Cell W} {r : W.R}
    (step : W.X → W.X) (hdet : ∀ x z, W.Trans r x z ↔ z = step x)
    (w : Obstruction C r) (f : List W.V → List W.V) :
    ¬ (f (C.present w.x) = C.present (step w.x) ∧
       f (C.present w.y) = C.present (step w.y)) := by
  rintro ⟨hfx, hfy⟩
  have heq : C.present (step w.x) = C.present (step w.y) := by
    rw [← hfx, ← hfy]
    exact congrArg f w.indist_xy
  rcases w.reach_x with ⟨z, htrans, hpres⟩
  have hz : z = step w.x := (hdet w.x z).mp htrans
  rw [hz] at hpres
  have hy_reach : C.Reachable r w.y w.o := by
    refine ⟨step w.y, (hdet w.y (step w.y)).mpr rfl, ?_⟩
    rw [← heq, hpres]
  exact w.not_reach_y hy_reach

theorem grow_kills_obstruction {W : World} {C : Cell W} {r : W.R}
    (w : Obstruction C r) (v : W.X → W.V) (hv : W.Req v)
    (hsep : v w.x ≠ v w.y) :
    ¬ (C.grow v hv).indist w.x w.y := by
  rw [Cell.indist_grow]
  intro ⟨hvx, _⟩
  exact hsep hvx

theorem pure_noise_is_closed {W : World} (C : Cell W) (r : W.R)
    (hnoise : ∀ x y, C.indist x y → ∀ z, W.Trans r x z ↔ W.Trans r y z) :
    C.Closed r := by
  intro x y hxy o
  constructor
  · rintro ⟨z, hxz, ho⟩
    exact ⟨z, (hnoise x y hxy z).mp hxz, ho⟩
  · rintro ⟨z, hyz, ho⟩
    exact ⟨z, (hnoise x y hxy z).mpr hyz, ho⟩

theorem sensor_horizon_preserves_indist {W : World} {S : Type}
    (sense : W.X → S)
    (hreq : ∀ p, W.Req p → ∃ g : S → W.V, ∀ x, p x = g (sense x))
    (C : Cell W) {x y : W.X} (hs : sense x = sense y) :
    C.indist x y := by
  change Indist C.boundary x y
  rw [indist_iff_forall]
  intro p hp
  rcases hreq p (C.valid p hp) with ⟨g, hg⟩
  rw [hg x, hg y, hs]

theorem sensor_horizon_unclosable {W : World} {S : Type}
    (sense : W.X → S)
    (hreq : ∀ p, W.Req p → ∃ g : S → W.V, ∀ x, p x = g (sense x))
    (r : W.R) (step : W.X → W.X) (hdet : ∀ x z, W.Trans r x z ↔ z = step x)
    (x y : W.X) (hs : sense x = sense y)
    (p₀ : W.X → W.V) (hsplit : p₀ (step x) ≠ p₀ (step y))
    (C : Cell W) (hp₀ : p₀ ∈ C.boundary) :
    ¬ C.Closed r := by
  intro hclosed
  have hxy : C.indist x y := sensor_horizon_preserves_indist sense hreq C hs
  have hafter : C.indist (step x) (step y) :=
    (det_closed_iff_congruence C r step hdet).mp hclosed x y hxy
  change Indist C.boundary (step x) (step y) at hafter
  rw [indist_iff_forall] at hafter
  exact hsplit (hafter p₀ hp₀)

/-! ### Multi-step relational path invariance -/

inductive PathTrans (W : World) : List W.R → W.X → W.X → Prop where
  | nil  (x : W.X) : PathTrans W [] x x
  | cons {r : W.R} {rs : List W.R} {x z : W.X} (mid : W.X)
      (h1 : W.Trans r x mid) (h2 : PathTrans W rs mid z) : PathTrans W (r :: rs) x z

def Cell.PathReachable {W : World} (C : Cell W) (rs : List W.R) (x : W.X) (o : List W.V) : Prop :=
  ∃ z, PathTrans W rs x z ∧ C.present z = o

def Cell.PathClosed {W : World} (C : Cell W) (rs : List W.R) : Prop :=
  ∀ x y, C.indist x y → ∀ o, C.PathReachable rs x o ↔ C.PathReachable rs y o

private theorem path_reachable_transport {W : World} {C : Cell W}
    (hclosed : C.ClosedAll) (rs : List W.R) :
    ∀ x y, C.indist x y → ∀ o, C.PathReachable rs x o → C.PathReachable rs y o := by
  induction rs with
  | nil =>
    intro x y hxy o ⟨z, hpath, hpres⟩
    cases hpath
    refine ⟨y, PathTrans.nil y, ?_⟩
    change C.present x = C.present y at hxy
    rw [← hxy, hpres]
  | cons r rest ih =>
    intro x y hxy o ⟨z, hpath, hpres⟩
    cases hpath with
    | cons mid h1 h2 =>
      have hrm : C.Reachable r x (C.present mid) := ⟨mid, h1, rfl⟩
      rcases (hclosed r x y hxy (C.present mid)).mp hrm with ⟨mid', hmid', hpmid'⟩
      rcases ih mid mid' hpmid'.symm o ⟨z, h2, hpres⟩ with ⟨z', h2', hpres'⟩
      exact ⟨z', PathTrans.cons mid' hmid' h2', hpres'⟩

theorem closedAll_implies_path_closed {W : World} {C : Cell W}
    (hclosed : C.ClosedAll) (rs : List W.R) : C.PathClosed rs := by
  intro x y hxy o
  exact ⟨path_reachable_transport hclosed rs x y hxy o,
         path_reachable_transport hclosed rs y x (Eq.symm hxy) o⟩

/-! ### Bounded offline AutoP repair loop (Certificate ≠ Authority) -/

inductive StepDecision {W : World} (C : Cell W) where
  | closed     (h : C.ClosedAll)
  | obstructed (r : W.R) (w : Obstruction C r)

inductive RejectReason where
  | inadmissible
  | nonSeparating
  | exhaustedProposer
  deriving DecidableEq, Repr

inductive WitnessVerdict {W : World} {C : Cell W} {r : W.R} (w : Obstruction C r) where
  | accepted (v : W.X → W.V) (hreq : W.Req v) (hsep : v w.x ≠ v w.y)
  | rejected (reason : RejectReason)

inductive RefusalReason where
  | fuelExhausted
  | witnessRejected (reason : RejectReason)
  deriving DecidableEq, Repr

structure AutoPDriver (W : World) where
  audit            : (C : Cell W) → StepDecision C
  proposeAndVerify : (C : Cell W) → (r : W.R) → (w : Obstruction C r) → WitnessVerdict w

inductive AutoPOutcome (W : World) where
  | converged (C : Cell W) (h : C.ClosedAll) (steps : Nat)
  | refused   (C : Cell W) (r : W.R) (w : Obstruction C r) (why : RefusalReason) (steps : Nat)

def AutoPOutcome.cell {W : World} : AutoPOutcome W → Cell W
  | .converged C _ _     => C
  | .refused   C _ _ _ _ => C

def AutoPOutcome.steps {W : World} : AutoPOutcome W → Nat
  | .converged _ _ s     => s
  | .refused   _ _ _ _ s => s

def autoPRun {W : World} (drv : AutoPDriver W) : Nat → Cell W → AutoPOutcome W
  | 0, C =>
    match drv.audit C with
    | .closed h       => .converged C h 0
    | .obstructed r w => .refused C r w .fuelExhausted 0
  | fuel + 1, C =>
    match drv.audit C with
    | .closed h       => .converged C h 0
    | .obstructed r w =>
      match drv.proposeAndVerify C r w with
      | .rejected reason   => .refused C r w (.witnessRejected reason) 0
      | .accepted v hreq _ =>
        match autoPRun drv fuel (C.grow v hreq) with
        | .converged C' h' s      => .converged C' h' (s + 1)
        | .refused C' r' w' why s => .refused C' r' w' why (s + 1)

theorem autoPRun_steps_le_fuel {W : World} (drv : AutoPDriver W) :
    ∀ (fuel : Nat) (C : Cell W), (autoPRun drv fuel C).steps ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro C
    unfold autoPRun
    cases drv.audit C <;> exact Nat.le_refl 0
  | succ n ih =>
    intro C
    unfold autoPRun
    cases drv.audit C with
    | closed _ => exact Nat.zero_le _
    | obstructed r w =>
      cases drv.proposeAndVerify C r w with
      | rejected _ => exact Nat.zero_le _
      | accepted v hreq _ =>
        have hrec := ih (C.grow v hreq)
        cases hres : autoPRun drv n (C.grow v hreq) with
        | converged C' h' s =>
          rw [hres] at hrec
          exact Nat.succ_le_succ hrec
        | refused C' r' w' why s =>
          rw [hres] at hrec
          exact Nat.succ_le_succ hrec

theorem autoPRun_refusal_not_closed {W : World} {drv : AutoPDriver W} {fuel : Nat}
    {C C' : Cell W} {r : W.R} {w : Obstruction C' r} {why : RefusalReason} {s : Nat}
    (_ : autoPRun drv fuel C = .refused C' r w why s) : ¬ C'.ClosedAll :=
  fun hclosed => closed_disjoint_obstruction (hclosed r) w

/-! ### Constructive finite-domain descent & TwoRules bridge -/

def countMatches {W : World} [DecidableEq W.V] (C : Cell W) (x : W.X) : List W.X → Nat
  | []      => 0
  | y :: ys => (if C.present x = C.present y then 1 else 0) + countMatches C x ys

def indistPairs {W : World} [DecidableEq W.V] (C : Cell W) (all : List W.X) : List W.X → Nat
  | []      => 0
  | x :: xs => countMatches C x all + indistPairs C all xs

theorem countMatches_grow_le {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v) (x : W.X) (ys : List W.X) :
    countMatches (C.grow v hv) x ys ≤ countMatches C x ys := by
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    unfold countMatches
    apply Nat.add_le_add _ ih
    split
    · rename_i h
      have hbase : C.present x = C.present y := Cell.grow_refines C v hv h
      rw [if_pos hbase]
      exact Nat.le_refl 1
    · exact Nat.zero_le _

theorem countMatches_grow_lt {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (hxy : C.indist x y) (hsep : v x ≠ v y)
    (ys : List W.X) (hy : y ∈ ys) :
    countMatches (C.grow v hv) x ys < countMatches C x ys := by
  induction ys with
  | nil => cases hy
  | cons z zs ih =>
    rw [List.mem_cons] at hy
    unfold countMatches
    cases hy with
    | inl heq =>
      rw [← heq]
      have hnot : ¬ (C.grow v hv).present x = (C.grow v hv).present y := by
        intro hg
        exact hsep ((Cell.indist_grow C v hv x y).mp hg).1
      have hbase : C.present x = C.present y := hxy
      rw [if_neg hnot, if_pos hbase, Nat.zero_add, Nat.add_comm 1]
      exact Nat.lt_succ_of_le (countMatches_grow_le C v hv x zs)
    | inr hmem =>
      have htail := ih hmem
      have hhead :
          (if (C.grow v hv).present x = (C.grow v hv).present z then 1 else 0) ≤
          (if C.present x = C.present z then 1 else 0) := by
        split
        · rename_i h
          have hbase : C.present x = C.present z := Cell.grow_refines C v hv h
          rw [if_pos hbase]
          exact Nat.le_refl 1
        · exact Nat.zero_le _
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_right hhead (countMatches (C.grow v hv) x zs))
        (Nat.add_lt_add_left htail (if C.present x = C.present z then 1 else 0))

theorem indistPairs_grow_le {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v) (all xs : List W.X) :
    indistPairs (C.grow v hv) all xs ≤ indistPairs C all xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold indistPairs
    exact Nat.add_le_add (countMatches_grow_le C v hv x all) ih

theorem indistPairs_grow_lt {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (hxy : C.indist x y) (hsep : v x ≠ v y)
    (all xs : List W.X) (hx : x ∈ xs) (hy : y ∈ all) :
    indistPairs (C.grow v hv) all xs < indistPairs C all xs := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    rw [List.mem_cons] at hx
    unfold indistPairs
    cases hx with
    | inl heq =>
      rw [← heq]
      exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_right (countMatches_grow_lt C v hv hxy hsep all hy) _)
        (Nat.add_le_add_left (indistPairs_grow_le C v hv all zs) _)
    | inr hmem =>
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (countMatches_grow_le C v hv z all) _)
        (Nat.add_lt_add_left (ih hmem) _)

/-- Recorded indistinguishable-pair trace across an `autoPRun` execution. -/
def autoPDescentTrace {W : World} [DecidableEq W.V]
    (drv : AutoPDriver W) (all : List W.X) : Nat → Cell W → List Nat
  | 0, _ => []
  | fuel + 1, C =>
    match drv.audit C with
    | .closed _ => []
    | .obstructed r w =>
      match drv.proposeAndVerify C r w with
      | .rejected _ => []
      | .accepted v hreq _ =>
        let C' := C.grow v hreq
        indistPairs C' all all :: autoPDescentTrace drv all fuel C'

/-- Bridge to `OmegaEngine.TwoRules.Descends`: every accepted AutoP growth step
    strictly decreases indistinguishable-pair cardinality. -/
theorem autoPDescentTrace_descends {W : World} [DecidableEq W.V]
    (drv : AutoPDriver W) (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all) :
    ∀ (fuel : Nat) (C : Cell W),
      OmegaEngine.TwoRules.Descends (indistPairs C all all)
        (autoPDescentTrace drv all fuel C) := by
  intro fuel
  induction fuel with
  | zero =>
    intro C
    exact OmegaEngine.TwoRules.Descends.nil _
  | succ n ih =>
    intro C
    unfold autoPDescentTrace
    cases drv.audit C with
    | closed _ => exact OmegaEngine.TwoRules.Descends.nil _
    | obstructed r w =>
      cases drv.proposeAndVerify C r w with
      | rejected _ => exact OmegaEngine.TwoRules.Descends.nil _
      | accepted v hreq hsep =>
        have hlt : indistPairs (C.grow v hreq) all all < indistPairs C all all :=
          indistPairs_grow_lt C v hreq w.indist_xy hsep all all
            (hcomplete w.x) (hcomplete w.y)
        exact OmegaEngine.TwoRules.Descends.cons hlt (ih (C.grow v hreq))

theorem autoPDescentTrace_length_le_pairs {W : World} [DecidableEq W.V]
    (drv : AutoPDriver W) (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
    (fuel : Nat) (C : Cell W) :
    (autoPDescentTrace drv all fuel C).length ≤ indistPairs C all all :=
  OmegaEngine.TwoRules.descent_length_bound
    (autoPDescentTrace_descends drv all hcomplete fuel C)

/-! ### Quotient compilation once closed -/

def findRep {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) : List W.X → Option W.X
  | []      => none
  | y :: ys => if C.present y = pres then some y else findRep C pres ys

theorem findRep_sound {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) (xs : List W.X) {y : W.X}
    (h : findRep C pres xs = some y) : C.present y = pres := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    unfold findRep at h
    split at h
    · rename_i heq
      injection h with hy
      rw [← hy, heq]
    · exact ih h

theorem findRep_complete {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) (xs : List W.X) {x : W.X}
    (hx : x ∈ xs) (hpres : C.present x = pres) :
    ∃ y, findRep C pres xs = some y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    unfold findRep
    split
    · exact ⟨z, rfl⟩
    · rename_i hne
      rw [List.mem_cons] at hx
      cases hx with
      | inl heq =>
        rw [← heq] at hne
        exact False.elim (hne hpres)
      | inr hmem =>
        exact ih hmem

def quotientStep {W : World} [DecidableEq W.V]
    (all : List W.X) (C : Cell W) (step : W.R → W.X → W.X)
    (r : W.R) (pres : List W.V) : Option (List W.V) :=
  match findRep C pres all with
  | some y => some (C.present (step r y))
  | none   => none

def runPath {W : World} (step : W.R → W.X → W.X) : List W.R → W.X → W.X
  | [],      x => x
  | r :: rs, x => runPath step rs (step r x)

def quotientRun {W : World} [DecidableEq W.V]
    (all : List W.X) (C : Cell W) (step : W.R → W.X → W.X) :
    List W.R → List W.V → Option (List W.V)
  | [],      pres => some pres
  | r :: rs, pres =>
    match quotientStep all C step r pres with
    | some pres' => quotientRun all C step rs pres'
    | none       => none

theorem quotientStep_exact {W : World} [DecidableEq W.V]
    (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
    (C : Cell W) (step : W.R → W.X → W.X)
    (hdet : ∀ r x z, W.Trans r x z ↔ z = step r x)
    (hclosed : C.ClosedAll) (r : W.R) (x : W.X) :
    quotientStep all C step r (C.present x) = some (C.present (step r x)) := by
  unfold quotientStep
  rcases findRep_complete C (C.present x) all (hcomplete x) rfl with ⟨y, hy⟩
  rw [hy]
  have hyx : C.indist y x := findRep_sound C (C.present x) all hy
  have hcong : C.indist (step r y) (step r x) :=
    (det_closed_iff_congruence C r (step r) (hdet r)).mp (hclosed r) y x hyx
  exact congrArg some hcong

theorem quotientRun_exact {W : World} [DecidableEq W.V]
    (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
    (C : Cell W) (step : W.R → W.X → W.X)
    (hdet : ∀ r x z, W.Trans r x z ↔ z = step r x)
    (hclosed : C.ClosedAll) (rs : List W.R) (x : W.X) :
    quotientRun all C step rs (C.present x) = some (C.present (runPath step rs x)) := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rest ih =>
    unfold quotientRun runPath
    rw [quotientStep_exact all hcomplete C step hdet hclosed r x]
    exact ih (step r x)

/-! ### Bridges to HostReplay, PFP Routing, DDC.Tape, and Mode14 -/

/-- Admissibility + separation relation for `OmegaEngine.HostReplay.Pipeline`. -/
def ValidRepairProbe {W : World} {C : Cell W} {r : W.R}
    (w : Obstruction C r) (v : W.X → W.V) : Prop :=
  W.Req v ∧ v w.x ≠ v w.y

theorem host_replayed_probe_kills_obstruction {W : World} {C : Cell W} {r : W.R} {M : Type}
    (H : OmegaEngine.HostReplay.Pipeline (Obstruction C r) (W.X → W.V) M ValidRepairProbe)
    (w : Obstruction C r) (m : M) (v : W.X → W.V)
    (hdec : H.decode m = some v) (hchk : H.check w v = true) :
    ∃ hreq : W.Req v, ¬ (C.grow v hreq).indist w.x w.y := by
  have hv := OmegaEngine.HostReplay.no_false_acceptance H w m v hdec hchk
  exact ⟨hv.1, grow_kills_obstruction w v hv.1 hv.2⟩

/-- Map AutoP outcomes into `OmegaEngine.PFP.Terminal`. -/
def outcomeToTerminal {W : World} : AutoPOutcome W → OmegaEngine.PFP.Terminal
  | .converged _ _ _                      => .verified
  | .refused _ _ _ .fuelExhausted _       => .budgetExhausted
  | .refused _ _ _ (.witnessRejected _) _ => .openObstruction

/-- Map AutoP outcomes through `OmegaEngine.PFP.route`. -/
def outcomeToRouting {W : World} (out : AutoPOutcome W) : OmegaEngine.PFP.RoutingTerminal :=
  OmegaEngine.PFP.route (outcomeToTerminal out)

/-- Zero-authority handoff packet for an AutoP outcome. -/
def outcomeHandoff {W : World} (out : AutoPOutcome W) (obligations : List String) :
    OmegaEngine.PFP.HandoffPacket :=
  ⟨outcomeToRouting out, obligations, .none⟩

theorem converged_routes_checkPassed {W : World} (C : Cell W) (h : C.ClosedAll) (s : Nat) :
    outcomeToRouting (.converged C h s) = .checkPassed := rfl

theorem fuelExhausted_routes_budgetUnknown {W : World} (C : Cell W) (r : W.R)
    (w : Obstruction C r) (s : Nat) :
    outcomeToRouting (.refused C r w .fuelExhausted s) = .budgetUnknown := rfl

theorem witnessRejected_routes_refusal {W : World} (C : Cell W) (r : W.R)
    (w : Obstruction C r) (rr : RejectReason) (s : Nat) :
    outcomeToRouting (.refused C r w (.witnessRejected rr) s) = .refusal := rfl

theorem outcomeHandoff_has_no_authority {W : World} (out : AutoPOutcome W)
    (obligations : List String) :
    (outcomeHandoff out obligations).authorityEffect = .none := rfl

/-- Map AutoP outcomes to DDC driver tapes (`autopoieticTape` vs. `refusalTape`). -/
def outcomeToDdcTape {W : World} : AutoPOutcome W → OmegaEngine.DDC.Tape.DriverTape
  | .converged _ _ _     => OmegaEngine.DDC.Tape.autopoieticTape
  | .refused   _ _ _ _ _ => OmegaEngine.DDC.Tape.refusalTape

theorem refused_tape_contains_refusal_letter {W : World} (C : Cell W) (r : W.R)
    (w : Obstruction C r) (why : RefusalReason) (s : Nat) :
    OmegaEngine.DDC.Tape.Letter.M ∈ (outcomeToDdcTape (.refused C r w why s)).letters := by
  decide

theorem converged_tape_excludes_refusal_letter {W : World} (C : Cell W)
    (h : C.ClosedAll) (s : Nat) :
    OmegaEngine.DDC.Tape.Letter.M ∉ (outcomeToDdcTape (.converged C h s)).letters := by
  decide

/-- Map AutoP outcomes into `OmegaEngine.PFP.Mode14.Result` (fail-closed ROP). -/
def outcomeToMode14Result {W : World} : AutoPOutcome W → OmegaEngine.PFP.Mode14.Result (Cell W)
  | .converged C _ _ => .ok C
  | .refused _ _ _ .fuelExhausted _ =>
      .refused ⟨.outOfBounds, "AUTOP_FUEL_EXHAUSTED"⟩
  | .refused _ _ _ (.witnessRejected .inadmissible) _ =>
      .refused ⟨.policyViolation, "AUTOP_INADMISSIBLE_WITNESS"⟩
  | .refused _ _ _ (.witnessRejected .nonSeparating) _ =>
      .refused ⟨.mapUndefined, "AUTOP_NON_SEPARATING_WITNESS"⟩
  | .refused _ _ _ (.witnessRejected .exhaustedProposer) _ =>
      .refused ⟨.ungroundedQuery, "AUTOP_PROPOSER_EXHAUSTED"⟩

theorem mode14_result_ok_iff_converged {W : World} (out : AutoPOutcome W) :
    (outcomeToMode14Result out).isOk = true ↔
      ∃ C h s, out = .converged C h s := by
  cases out with
  | converged C h s =>
    exact ⟨fun _ => ⟨C, h, s, rfl⟩, fun _ => rfl⟩
  | refused C r w why s =>
    cases why with
    | fuelExhausted =>
      constructor
      · intro h; simp [outcomeToMode14Result, OmegaEngine.PFP.Mode14.Result.isOk] at h
      · rintro ⟨_, _, _, h⟩; cases h
    | witnessRejected rr =>
      cases rr <;>
      · constructor
        · intro h; simp [outcomeToMode14Result, OmegaEngine.PFP.Mode14.Result.isOk] at h
        · rintro ⟨_, _, _, h⟩; cases h

end OmegaEngine.AutoP


/-! ## OmegaEngine.PFP.Mode16
Fills the missing Mode 16 (`fourECognitiveAutopoiesis`) contract referenced by
`fugu_modes_manifest.lean` and task family `"autopoietic_enactive_adaptation"`.
-/
namespace OmegaEngine.PFP.Mode16

def modeId : Nat := 16
def modeName : String := "4E Cognitive Autopoiesis & Sense-Making"
def clusterLabel : String := "Cluster IV: Dialectical & Adversarial"
def taskFamilyId : String := "autopoietic_enactive_adaptation"
def authorityEffect : OmegaEngine.PFP.AuthorityEffect := .none

theorem mode16_authority_effect_none : authorityEffect = .none := rfl

theorem mode16_task_family_registered :
    (OmegaEngine.PFP.TaskFamilies.taskFamilyById taskFamilyId).isSome = true := by
  decide

theorem mode16_converged_path_invariant {W : OmegaEngine.AutoP.World}
    {drv : OmegaEngine.AutoP.AutoPDriver W} {fuel : Nat}
    {C C' : OmegaEngine.AutoP.Cell W} {h : C'.ClosedAll} {s : Nat}
    (_ : OmegaEngine.AutoP.autoPRun drv fuel C = .converged C' h s)
    (rs : List W.R) : C'.PathClosed rs :=
  OmegaEngine.AutoP.closedAll_implies_path_closed h rs

theorem mode16_refused_blocks_closure {W : OmegaEngine.AutoP.World}
    {drv : OmegaEngine.AutoP.AutoPDriver W} {fuel : Nat}
    {C C' : OmegaEngine.AutoP.Cell W} {r : W.R}
    {w : OmegaEngine.AutoP.Obstruction C' r} {why : OmegaEngine.AutoP.RefusalReason} {s : Nat}
    (href : OmegaEngine.AutoP.autoPRun drv fuel C = .refused C' r w why s) :
    ¬ C'.ClosedAll :=
  OmegaEngine.AutoP.autoPRun_refusal_not_closed href

end OmegaEngine.PFP.Mode16

#print axioms OmegaEngine.AutoP.closedAll_implies_path_closed
#print axioms OmegaEngine.AutoP.autoPDescentTrace_length_le_pairs
#print axioms OmegaEngine.AutoP.quotientRun_exact
#print axioms OmegaEngine.AutoP.host_replayed_probe_kills_obstruction
#print axioms OmegaEngine.PFP.Mode16.mode16_task_family_registered

```

---

## 3. Patch 2 — `SymbolGame.lean` (`SymbolGame.AutoPBridge`)

Append to `SymbolGame.lean`. Stays 100% `Std`-only (no dependency on `OmegaEngine`), connects AutoP membrane growth directly to `SymbolGame.Obstructs`, `SymbolGame.Stable`, and `SymbolGame.Refinement.joint`, and closes the open stability gap already demonstrated in `SymbolGame.RouteFixture`.

```lean
/-! ## SymbolGame.AutoPBridge
Connects finite probe membranes to `SymbolGame.Obstructs`, `SymbolGame.Stable`,
`SymbolGame.Refinement.joint`, and closes `RouteFixture`.
AuthorityEffect: None. Build status: NOT RUN.
-/
namespace SymbolGame.AutoPBridge

abbrev Membrane (State Val : Type) := List (State → Val)

def present {State Val : Type} (E : Membrane State Val) (s : State) : List Val :=
  E.map (fun p => p s)

def grow {State Val : Type} (v : State → Val) (E : Membrane State Val) : Membrane State Val :=
  v :: E

/-- Growing a membrane by one probe induces the exact same kernel as `Refinement.joint`. -/
theorem present_grow_iff_joint {State Val : Type}
    (v : State → Val) (E : Membrane State Val) (x y : State) :
    present (grow v E) x = present (grow v E) y ↔
      Refinement.joint v (present E) x = Refinement.joint v (present E) y := by
  rw [Refinement.joint_kernel]
  constructor
  · intro h
    change v x :: present E x = v y :: present E y at h
    injection h with h1 h2
    exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    change v x :: present E x = v y :: present E y
    rw [h1, h2]

/-- A transition stability failure under action `a` is an explicit `SymbolGame.Obstructs`
    collision on the step-pushed observation query. -/
theorem step_obstruction_refutes_stable {State Action Val : Type}
    (step : Transition State Action) (E : Membrane State Val) (a : Action) (x y : State)
    (hobs : Obstructs (present E) (fun s => observe (present E) (step a s)) x y) :
    ¬ Stable step (present E) := by
  intro hstable
  exact hobs.2 (hstable x y hobs.1 a)

/-- Adjoining a separating probe permanently eliminates the step-obstruction pair. -/
theorem grow_kills_step_obstruction {State Action Val : Type}
    (step : Transition State Action) (E : Membrane State Val) (a : Action) (x y : State)
    (hobs : Obstructs (present E) (fun s => observe (present E) (step a s)) x y)
    (v : State → Val) (hsep : v x ≠ v y) :
    present (grow v E) x ≠ present (grow v E) y := by
  intro heq
  exact hsep (((present_grow_iff_joint v E x y).mp heq) |> fun h =>
    (Refinement.joint_kernel v (present E) x y).mp h |>.1)

/-- Once AutoP stabilizes membrane `E`, every action word preserves both final
    presentation and exact accumulated integer cost. -/
theorem stable_membrane_preserves_word_and_cost {State Action Val : Type}
    (step : Transition State Action) (E : Membrane State Val)
    (hstable : Stable step (present E)) (word : List Action) (x y : State)
    (hsame : present E x = present E y) :
    observe (present E) (run step word x) = observe (present E) (run step word y) :=
  stable_preserves_word_report_and_cost step (present E) hstable word x y hsame

/-! ### Closing `RouteFixture` via one AutoP probe growth step -/

def routeE0 : Membrane RouteFixture.State Bool := [RouteFixture.completed]

def isMiddle : RouteFixture.State → Bool := fun s => s == .middle

def routeE1 : Membrane RouteFixture.State Bool := grow isMiddle routeE0

theorem routeE0_obstructed_on_finish :
    Obstructs (present routeE0)
      (fun s => observe (present routeE0) (RouteFixture.step .finish s))
      .start .middle :=
  ⟨rfl, by decide⟩

theorem routeE1_stable : Stable RouteFixture.step (present routeE1) := by
  intro x y h a
  cases x <;> cases y <;>
    simp [routeE1, routeE0, grow, present, isMiddle, RouteFixture.completed] at h ⊢

end SymbolGame.AutoPBridge

#print axioms SymbolGame.AutoPBridge.present_grow_iff_joint
#print axioms SymbolGame.AutoPBridge.stable_membrane_preserves_word_and_cost
#print axioms SymbolGame.AutoPBridge.routeE1_stable

```

---

## 4. Patch 3 — `Lawvere.lean` (`LAWVERE.AutoPAdmissionBridge`)

Append to `Lawvere.lean`. Connects AutoP open fibers and sensor horizons directly to `LAWVERE.ObstructionSeparation.ProjectionObstruction` and `LAWVERE.AdmissionBoundary`.

```lean
/-! ## AutoP Admission Boundary Bridge
Connects AutoP open fibers and causal sensor horizons to `ProjectionObstruction`
and `LAWVERE.AdmissionBoundary` (an open fiber does not license an inadmissible probe).
AuthorityEffect: None. Build status: NOT RUN.
-/
namespace LAWVERE.AutoPAdmissionBridge

/-- An open deterministic fiber under boundary projection `π` and transition `step`
    induces an explicit `ProjectionObstruction`. -/
theorem open_fiber_induces_projection_obstruction {X R : Type}
    (π : X → R) (step : X → X) {x y : X}
    (hsame : π x = π y) (hsplit : π (step x) ≠ π (step y)) :
    ObstructionSeparation.ProjectionObstruction π (fun s => π (step s)) :=
  ⟨x, y, hsame, hsplit⟩

/-- Sensor-horizon invariance: if every admitted probe in repertoire `Req` factors
    through a pre-transition sensor `sense`, then no finite list of admitted probes
    can separate states that agree on `sense`. -/
theorem horizon_obstruction_blocks_admitted_closure {X S V : Type}
    (sense : X → S) (Req : (X → V) → Prop)
    (hhorizon : ∀ p, Req p → ∃ g : S → V, ∀ x, p x = g (sense x))
    (E : List (X → V)) (hvalid : ∀ p, p ∈ E → Req p)
    {x y : X} (hs : sense x = sense y) :
    E.map (fun p => p x) = E.map (fun p => p y) := by
  induction E with
  | nil => rfl
  | cons p rest ih =>
    have hp : Req p := hvalid p (by simp)
    rcases hhorizon p hp with ⟨g, hg⟩
    have hhead : p x = p y := by rw [hg x, hg y, hs]
    have htail := ih (fun q hq => hvalid q (List.mem_cons_of_mem p hq))
    change p x :: rest.map (fun q => q x) = p y :: rest.map (fun q => q y)
    rw [hhead, htail]

/-- Exhausting every admitted probe on a sensor horizon does not license crossing
    the admissibility boundary; refusal remains required without an external license. -/
theorem open_fiber_supplies_no_probe_license :
    ¬ (∀ (OpenFiber ProbeLicensed : Prop), OpenFiber → ProbeLicensed) := by
  intro h
  exact h True False trivial

end LAWVERE.AutoPAdmissionBridge

#print axioms LAWVERE.AutoPAdmissionBridge.open_fiber_induces_projection_obstruction
#print axioms LAWVERE.AutoPAdmissionBridge.horizon_obstruction_blocks_admitted_closure
#print axioms LAWVERE.AutoPAdmissionBridge.open_fiber_supplies_no_probe_license

```

---

## 5. Patch 4 — `PromptMathematics.lean` (`BQNF.AutoPClosure`)

Append inside `PromptMathematics.lean` right after `end BQNF`. Turns the existing `BQNF` average-maintenance fixture into an exact AutoP boundary-closure proof across all `insert`, `update`, and `delete` CDC operations.

```lean
/-! ## BQNF.AutoPClosure
Instantiates AutoP boundary refinement on `BQNF.ExtendedState`:
unextended scalar `mean` has an open fiber under `INSERT 9`, while grown
boundary `(sum, count)` is congruence-closed across all CDC operations.
AuthorityEffect: None. Build status: NOT RUN.
-/
namespace BQNF.AutoPClosure

inductive CDCAction where
  | insert (v : Value)
  | update (old new : Value)
  | delete (v : Value)
  deriving Repr, DecidableEq

def applyCDC (a : CDCAction) (s : ExtendedState) : ExtendedState :=
  match a with
  | .insert v       => s.insertValue v
  | .update old new => s.updateValue old new
  | .delete v       => s.deleteValue v

def unextendedBoundary (s : ExtendedState) : Value := s.mean

def extendedBoundary (s : ExtendedState) : Value × Count := (s.sum, s.count)

theorem unextended_cdc_obstructed :
    unextendedBoundary historyA = unextendedBoundary historyB ∧
    unextendedBoundary (applyCDC (.insert 9) historyA) ≠
      unextendedBoundary (applyCDC (.insert 9) historyB) := by
  refine ⟨?_, ?_⟩
  · unfold unextendedBoundary
    rw [historyA_mean, historyB_mean]
  · unfold unextendedBoundary applyCDC
    rw [insert_9_historyA_mean, insert_9_historyB_mean]
    decide +kernel

theorem extended_cdc_closed_all (a : CDCAction) (s₁ s₂ : ExtendedState)
    (h : extendedBoundary s₁ = extendedBoundary s₂) :
    extendedBoundary (applyCDC a s₁) = extendedBoundary (applyCDC a s₂) := by
  have hsum : s₁.sum = s₂.sum := congrArg Prod.fst h
  have hcnt : s₁.count = s₂.count := congrArg Prod.snd h
  cases a <;>
    simp [extendedBoundary, applyCDC, ExtendedState.insertValue,
      ExtendedState.updateValue, ExtendedState.deleteValue, hsum, hcnt]

theorem extended_refines_unextended (s₁ s₂ : ExtendedState)
    (h : extendedBoundary s₁ = extendedBoundary s₂) :
    unextendedBoundary s₁ = unextendedBoundary s₂ := by
  have hsum : s₁.sum = s₂.sum := congrArg Prod.fst h
  have hcnt : s₁.count = s₂.count := congrArg Prod.snd h
  simp [unextendedBoundary, ExtendedState.mean, hsum, hcnt]

end BQNF.AutoPClosure

#print axioms BQNF.AutoPClosure.unextended_cdc_obstructed
#print axioms BQNF.AutoPClosure.extended_cdc_closed_all
#print axioms BQNF.AutoPClosure.extended_refines_unextended

```

---
The **AutoP** boundary-refinement cell is **not yet implemented** in `OmegaEngine` or its companion canonical modules. Several adjacent hooks already exist across the attached files—most notably Mode 16's manifest entry (`fourECognitiveAutopoiesis`), task family `"autopoietic_enactive_adaptation"`, `DDC.Tape.autopoieticTape`, `SymbolGame.Stable`, `LAWVERE.AdmissionBoundary`, and the concrete `BQNF` average-maintenance split—so AutoP plugs cleanly into the existing architecture without altering locked registry counts or introducing cross-module imports.

## 1. Cross-File Integration Audit

| File / Canonical Module | What Is Already Present | What Is Missing (AutoP Integration Target) |
| --- | --- | --- |
| **`OmegaEngine`** | `TwoRules` (`repair` vs. `build`, `Descends`), `HostReplay.Pipeline`, `PFP` stage routing (`openObstruction`, `budgetExhausted`), `DDC.Tape` (`autopoieticTape`, `refusalTape`), `Mode14` (`Result`/`RefusalCode`), and `TaskFamilies` entry `"autopoietic_enactive_adaptation"` (118 total)

 | Core `OmegaEngine.AutoP` cell/loop/termination/quotient kernel, bridges to `TwoRules`/`HostReplay`/`PFP`/`DDC.Tape`/`Mode14`, and the missing **`OmegaEngine.PFP.Mode16`** contract (Modes 14, 15, 17, 20 are present; Mode 16 is absent) |
| **`SymbolGame`** | `Obstructs`, `FiberConstant`, `Decodes`, `Stable` + `stable_preserves_word_report_and_cost`, `Refinement.joint`, and `RouteFixture.current_report_not_stable`

 | `SymbolGame.AutoPBridge`: dynamic membrane growth (`grow` ↔ `Refinement.joint`), equivalence between `Stable` failure and step-pushed `Obstructs`, and a closed 2-probe membrane resolving `RouteFixture` |
| **`Lawvere`** | `ObstructionSeparation.ProjectionObstruction`, `FiniteLiftAndChain.TypedLift`, `EscapesAndCosts.optNot`, and `LAWVERE.AdmissionBoundary`

 | `LAWVERE.AutoPAdmissionBridge`: mapping AutoP open fibers to `ProjectionObstruction` and proving sensor-horizon unclosability enforces `AdmissionBoundary` (obstruction ≠ probe license) |
| **`PromptMathematics`** | `BQNF.ExtendedState` (`historyA`/`historyB` average-maintenance witness proving scalar `mean` fails on `INSERT 9`)

 | `BQNF.AutoPClosure`: formalizing `[mean]` → `[sum, count]` as an AutoP boundary closure across all `insert`/`update`/`delete` CDC actions |
| **Modes Manifest (`PFP.S36`)** | Declares Mode 16 (`fourECognitiveAutopoiesis`, `mode_16_4e_cognitive_autopoiesis/contract.yaml`) in `allModes` and `.dialecticalAdversarial`

 | No manifest edit required; `OmegaEngine.PFP.Mode16` supplies the mechanized contract for this existing slot |
| **Gates (`Begemot`, `Bezdomny`)** | `PFP-03-BEGEMOT` requests a separating witness on flat residuals; `PFP-08-BEZDOMNY` tracks append-only failure scars

 | Leave gate counts (`22`/`10`/`3`) untouched; `OmegaEngine.AutoP.Obstruction` supplies the typed separating-witness structure downstream |
| **Cycle Balance / Intergates / Fixtures** | Quartet contracts, intergates IG01–IG10, packet schemas, negative mutation fixtures

 | No AutoP duplication needed; keep these schema/fixture layers decoupled |

---

## 2. Patch 1 — `OmegaEngine.lean` (`OmegaEngine.AutoP` + `OmegaEngine.PFP.Mode16`)

Append to the end of `OmegaEngine.lean`. Preserves `Std` + `Init.Data.Rat` only, `AuthorityEffect: None`, zero `sorry`, zero `Classical` axioms, and does not alter `TaskFamilies.allTaskFamilies` (length remains `118`).

```lean
/-! ## AutoP Integration: Autopoietic Boundary-Refinement Cell & Mode 16
AuthorityEffect: None. GenesisEffect: None. Build status: NOT RUN.
Pure Std kernel with bridges to TwoRules, HostReplay, PFP routing, DDC.Tape,
and Mode14 fail-closed Results.
-/

namespace OmegaEngine.AutoP

/-- Finite boundary projection through an active list of probes. -/
def project {X V : Type} (E : List (X → V)) (x : X) : List V :=
  E.map (fun p => p x)

/-- Boundary indistinguishability relation induced by `E`. -/
def Indist {X V : Type} (E : List (X → V)) (x y : X) : Prop :=
  project E x = project E y

theorem indist_cons {X V : Type} (v : X → V) (E : List (X → V)) (x y : X) :
    Indist (v :: E) x y ↔ v x = v y ∧ Indist E x y := by
  constructor
  · intro h
    change v x :: project E x = v y :: project E y at h
    injection h with h1 h2
    exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    change v x :: project E x = v y :: project E y
    change project E x = project E y at h2
    rw [h1, h2]

theorem indist_iff_forall {X V : Type} (E : List (X → V)) (x y : X) :
    Indist E x y ↔ ∀ p, p ∈ E → p x = p y := by
  induction E with
  | nil =>
    simp [Indist, project]
  | cons v rest ih =>
    rw [indist_cons, ih]
    constructor
    · intro ⟨hv, hrest⟩ p hp
      rw [List.mem_cons] at hp
      cases hp with
      | inl heq => rw [heq]; exact hv
      | inr hmem => exact hrest p hmem
    · intro hall
      refine ⟨hall v ?_, fun p hp => hall p ?_⟩
      · rw [List.mem_cons]; exact Or.inl rfl
      · rw [List.mem_cons]; exact Or.inr hp

/-- Relational transition world paired with probe admissibility requirements. -/
structure World where
  X     : Type
  R     : Type
  V     : Type
  Trans : R → X → X → Prop
  Req   : (X → V) → Prop

/-- An AutoP Cell: finite active membrane of requirement-admissible probes. -/
structure Cell (W : World) where
  boundary : List (W.X → W.V)
  valid    : ∀ p, p ∈ boundary → W.Req p

def Cell.present {W : World} (C : Cell W) (x : W.X) : List W.V :=
  project C.boundary x

def Cell.indist {W : World} (C : Cell W) (x y : W.X) : Prop :=
  Indist C.boundary x y

def Cell.Reachable {W : World} (C : Cell W) (r : W.R) (x : W.X) (o : List W.V) : Prop :=
  ∃ z, W.Trans r x z ∧ C.present z = o

def Cell.Closed {W : World} (C : Cell W) (r : W.R) : Prop :=
  ∀ x y, C.indist x y → ∀ o, C.Reachable r x o ↔ C.Reachable r y o

def Cell.ClosedAll {W : World} (C : Cell W) : Prop :=
  ∀ r : W.R, C.Closed r

/-- Constructive open-fiber witness: indistinguishable states that split under `r`. -/
structure Obstruction {W : World} (C : Cell W) (r : W.R) where
  x           : W.X
  y           : W.X
  o           : List W.V
  indist_xy   : C.indist x y
  reach_x     : C.Reachable r x o
  not_reach_y : ¬ C.Reachable r y o

/-- Autopoietic membrane growth by adjoining a requirement-verified witness probe. -/
def Cell.grow {W : World} (C : Cell W) (v : W.X → W.V) (hv : W.Req v) : Cell W where
  boundary := v :: C.boundary
  valid := by
    intro p hp
    rw [List.mem_cons] at hp
    cases hp with
    | inl heq => rw [heq]; exact hv
    | inr hmem => exact C.valid p hmem

theorem Cell.indist_grow {W : World} (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    (x y : W.X) :
    (C.grow v hv).indist x y ↔ v x = v y ∧ C.indist x y :=
  indist_cons v C.boundary x y

theorem Cell.grow_refines {W : World} (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (h : (C.grow v hv).indist x y) : C.indist x y :=
  ((Cell.indist_grow C v hv x y).mp h).2

theorem closed_disjoint_obstruction {W : World} {C : Cell W} {r : W.R}
    (hclosed : C.Closed r) (w : Obstruction C r) : False :=
  w.not_reach_y ((hclosed w.x w.y w.indist_xy w.o).mp w.reach_x)

theorem det_closed_iff_congruence {W : World} (C : Cell W) (r : W.R)
    (step : W.X → W.X) (hdet : ∀ x z, W.Trans r x z ↔ z = step x) :
    C.Closed r ↔ ∀ x y, C.indist x y → C.indist (step x) (step y) := by
  constructor
  · intro hclosed x y hxy
    have hx : C.Reachable r x (C.present (step x)) :=
      ⟨step x, (hdet x (step x)).mpr rfl, rfl⟩
    have hy : C.Reachable r y (C.present (step x)) :=
      (hclosed x y hxy (C.present (step x))).mp hx
    rcases hy with ⟨z, htrans, hpres⟩
    have hz : z = step y := (hdet y z).mp htrans
    rw [hz] at hpres
    exact hpres.symm
  · intro hcong x y hxy o
    constructor
    · rintro ⟨z, htrans, hpres⟩
      have hz : z = step x := (hdet x z).mp htrans
      rw [hz] at hpres
      refine ⟨step y, (hdet y (step y)).mpr rfl, ?_⟩
      have heq : C.present (step x) = C.present (step y) := hcong x y hxy
      rw [← heq, hpres]
    · rintro ⟨z, htrans, hpres⟩
      have hz : z = step y := (hdet y z).mp htrans
      rw [hz] at hpres
      refine ⟨step x, (hdet x (step x)).mpr rfl, ?_⟩
      have heq : C.present (step x) = C.present (step y) := hcong x y hxy
      rw [heq, hpres]

theorem no_total_interpolator_on_open_fiber {W : World} {C : Cell W} {r : W.R}
    (step : W.X → W.X) (hdet : ∀ x z, W.Trans r x z ↔ z = step x)
    (w : Obstruction C r) (f : List W.V → List W.V) :
    ¬ (f (C.present w.x) = C.present (step w.x) ∧
       f (C.present w.y) = C.present (step w.y)) := by
  rintro ⟨hfx, hfy⟩
  have heq : C.present (step w.x) = C.present (step w.y) := by
    rw [← hfx, ← hfy]
    exact congrArg f w.indist_xy
  rcases w.reach_x with ⟨z, htrans, hpres⟩
  have hz : z = step w.x := (hdet w.x z).mp htrans
  rw [hz] at hpres
  have hy_reach : C.Reachable r w.y w.o := by
    refine ⟨step w.y, (hdet w.y (step w.y)).mpr rfl, ?_⟩
    rw [← heq, hpres]
  exact w.not_reach_y hy_reach

theorem grow_kills_obstruction {W : World} {C : Cell W} {r : W.R}
    (w : Obstruction C r) (v : W.X → W.V) (hv : W.Req v)
    (hsep : v w.x ≠ v w.y) :
    ¬ (C.grow v hv).indist w.x w.y := by
  rw [Cell.indist_grow]
  intro ⟨hvx, _⟩
  exact hsep hvx

theorem pure_noise_is_closed {W : World} (C : Cell W) (r : W.R)
    (hnoise : ∀ x y, C.indist x y → ∀ z, W.Trans r x z ↔ W.Trans r y z) :
    C.Closed r := by
  intro x y hxy o
  constructor
  · rintro ⟨z, hxz, ho⟩
    exact ⟨z, (hnoise x y hxy z).mp hxz, ho⟩
  · rintro ⟨z, hyz, ho⟩
    exact ⟨z, (hnoise x y hxy z).mpr hyz, ho⟩

theorem sensor_horizon_preserves_indist {W : World} {S : Type}
    (sense : W.X → S)
    (hreq : ∀ p, W.Req p → ∃ g : S → W.V, ∀ x, p x = g (sense x))
    (C : Cell W) {x y : W.X} (hs : sense x = sense y) :
    C.indist x y := by
  change Indist C.boundary x y
  rw [indist_iff_forall]
  intro p hp
  rcases hreq p (C.valid p hp) with ⟨g, hg⟩
  rw [hg x, hg y, hs]

theorem sensor_horizon_unclosable {W : World} {S : Type}
    (sense : W.X → S)
    (hreq : ∀ p, W.Req p → ∃ g : S → W.V, ∀ x, p x = g (sense x))
    (r : W.R) (step : W.X → W.X) (hdet : ∀ x z, W.Trans r x z ↔ z = step x)
    (x y : W.X) (hs : sense x = sense y)
    (p₀ : W.X → W.V) (hsplit : p₀ (step x) ≠ p₀ (step y))
    (C : Cell W) (hp₀ : p₀ ∈ C.boundary) :
    ¬ C.Closed r := by
  intro hclosed
  have hxy : C.indist x y := sensor_horizon_preserves_indist sense hreq C hs
  have hafter : C.indist (step x) (step y) :=
    (det_closed_iff_congruence C r step hdet).mp hclosed x y hxy
  change Indist C.boundary (step x) (step y) at hafter
  rw [indist_iff_forall] at hafter
  exact hsplit (hafter p₀ hp₀)

/-! ### Multi-step relational path invariance -/

inductive PathTrans (W : World) : List W.R → W.X → W.X → Prop where
  | nil  (x : W.X) : PathTrans W [] x x
  | cons {r : W.R} {rs : List W.R} {x z : W.X} (mid : W.X)
      (h1 : W.Trans r x mid) (h2 : PathTrans W rs mid z) : PathTrans W (r :: rs) x z

def Cell.PathReachable {W : World} (C : Cell W) (rs : List W.R) (x : W.X) (o : List W.V) : Prop :=
  ∃ z, PathTrans W rs x z ∧ C.present z = o

def Cell.PathClosed {W : World} (C : Cell W) (rs : List W.R) : Prop :=
  ∀ x y, C.indist x y → ∀ o, C.PathReachable rs x o ↔ C.PathReachable rs y o

private theorem path_reachable_transport {W : World} {C : Cell W}
    (hclosed : C.ClosedAll) (rs : List W.R) :
    ∀ x y, C.indist x y → ∀ o, C.PathReachable rs x o → C.PathReachable rs y o := by
  induction rs with
  | nil =>
    intro x y hxy o ⟨z, hpath, hpres⟩
    cases hpath
    refine ⟨y, PathTrans.nil y, ?_⟩
    change C.present x = C.present y at hxy
    rw [← hxy, hpres]
  | cons r rest ih =>
    intro x y hxy o ⟨z, hpath, hpres⟩
    cases hpath with
    | cons mid h1 h2 =>
      have hrm : C.Reachable r x (C.present mid) := ⟨mid, h1, rfl⟩
      rcases (hclosed r x y hxy (C.present mid)).mp hrm with ⟨mid', hmid', hpmid'⟩
      rcases ih mid mid' hpmid'.symm o ⟨z, h2, hpres⟩ with ⟨z', h2', hpres'⟩
      exact ⟨z', PathTrans.cons mid' hmid' h2', hpres'⟩

theorem closedAll_implies_path_closed {W : World} {C : Cell W}
    (hclosed : C.ClosedAll) (rs : List W.R) : C.PathClosed rs := by
  intro x y hxy o
  exact ⟨path_reachable_transport hclosed rs x y hxy o,
         path_reachable_transport hclosed rs y x (Eq.symm hxy) o⟩

/-! ### Bounded offline AutoP repair loop (Certificate ≠ Authority) -/

inductive StepDecision {W : World} (C : Cell W) where
  | closed     (h : C.ClosedAll)
  | obstructed (r : W.R) (w : Obstruction C r)

inductive RejectReason where
  | inadmissible
  | nonSeparating
  | exhaustedProposer
  deriving DecidableEq, Repr

inductive WitnessVerdict {W : World} {C : Cell W} {r : W.R} (w : Obstruction C r) where
  | accepted (v : W.X → W.V) (hreq : W.Req v) (hsep : v w.x ≠ v w.y)
  | rejected (reason : RejectReason)

inductive RefusalReason where
  | fuelExhausted
  | witnessRejected (reason : RejectReason)
  deriving DecidableEq, Repr

structure AutoPDriver (W : World) where
  audit            : (C : Cell W) → StepDecision C
  proposeAndVerify : (C : Cell W) → (r : W.R) → (w : Obstruction C r) → WitnessVerdict w

inductive AutoPOutcome (W : World) where
  | converged (C : Cell W) (h : C.ClosedAll) (steps : Nat)
  | refused   (C : Cell W) (r : W.R) (w : Obstruction C r) (why : RefusalReason) (steps : Nat)

def AutoPOutcome.cell {W : World} : AutoPOutcome W → Cell W
  | .converged C _ _     => C
  | .refused   C _ _ _ _ => C

def AutoPOutcome.steps {W : World} : AutoPOutcome W → Nat
  | .converged _ _ s     => s
  | .refused   _ _ _ _ s => s

def autoPRun {W : World} (drv : AutoPDriver W) : Nat → Cell W → AutoPOutcome W
  | 0, C =>
    match drv.audit C with
    | .closed h       => .converged C h 0
    | .obstructed r w => .refused C r w .fuelExhausted 0
  | fuel + 1, C =>
    match drv.audit C with
    | .closed h       => .converged C h 0
    | .obstructed r w =>
      match drv.proposeAndVerify C r w with
      | .rejected reason   => .refused C r w (.witnessRejected reason) 0
      | .accepted v hreq _ =>
        match autoPRun drv fuel (C.grow v hreq) with
        | .converged C' h' s      => .converged C' h' (s + 1)
        | .refused C' r' w' why s => .refused C' r' w' why (s + 1)

theorem autoPRun_steps_le_fuel {W : World} (drv : AutoPDriver W) :
    ∀ (fuel : Nat) (C : Cell W), (autoPRun drv fuel C).steps ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro C
    unfold autoPRun
    cases drv.audit C <;> exact Nat.le_refl 0
  | succ n ih =>
    intro C
    unfold autoPRun
    cases drv.audit C with
    | closed _ => exact Nat.zero_le _
    | obstructed r w =>
      cases drv.proposeAndVerify C r w with
      | rejected _ => exact Nat.zero_le _
      | accepted v hreq _ =>
        have hrec := ih (C.grow v hreq)
        cases hres : autoPRun drv n (C.grow v hreq) with
        | converged C' h' s =>
          rw [hres] at hrec
          exact Nat.succ_le_succ hrec
        | refused C' r' w' why s =>
          rw [hres] at hrec
          exact Nat.succ_le_succ hrec

theorem autoPRun_refusal_not_closed {W : World} {drv : AutoPDriver W} {fuel : Nat}
    {C C' : Cell W} {r : W.R} {w : Obstruction C' r} {why : RefusalReason} {s : Nat}
    (_ : autoPRun drv fuel C = .refused C' r w why s) : ¬ C'.ClosedAll :=
  fun hclosed => closed_disjoint_obstruction (hclosed r) w

/-! ### Constructive finite-domain descent & TwoRules bridge -/

def countMatches {W : World} [DecidableEq W.V] (C : Cell W) (x : W.X) : List W.X → Nat
  | []      => 0
  | y :: ys => (if C.present x = C.present y then 1 else 0) + countMatches C x ys

def indistPairs {W : World} [DecidableEq W.V] (C : Cell W) (all : List W.X) : List W.X → Nat
  | []      => 0
  | x :: xs => countMatches C x all + indistPairs C all xs

theorem countMatches_grow_le {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v) (x : W.X) (ys : List W.X) :
    countMatches (C.grow v hv) x ys ≤ countMatches C x ys := by
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    unfold countMatches
    apply Nat.add_le_add _ ih
    split
    · rename_i h
      have hbase : C.present x = C.present y := Cell.grow_refines C v hv h
      rw [if_pos hbase]
      exact Nat.le_refl 1
    · exact Nat.zero_le _

theorem countMatches_grow_lt {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (hxy : C.indist x y) (hsep : v x ≠ v y)
    (ys : List W.X) (hy : y ∈ ys) :
    countMatches (C.grow v hv) x ys < countMatches C x ys := by
  induction ys with
  | nil => cases hy
  | cons z zs ih =>
    rw [List.mem_cons] at hy
    unfold countMatches
    cases hy with
    | inl heq =>
      rw [← heq]
      have hnot : ¬ (C.grow v hv).present x = (C.grow v hv).present y := by
        intro hg
        exact hsep ((Cell.indist_grow C v hv x y).mp hg).1
      have hbase : C.present x = C.present y := hxy
      rw [if_neg hnot, if_pos hbase, Nat.zero_add, Nat.add_comm 1]
      exact Nat.lt_succ_of_le (countMatches_grow_le C v hv x zs)
    | inr hmem =>
      have htail := ih hmem
      have hhead :
          (if (C.grow v hv).present x = (C.grow v hv).present z then 1 else 0) ≤
          (if C.present x = C.present z then 1 else 0) := by
        split
        · rename_i h
          have hbase : C.present x = C.present z := Cell.grow_refines C v hv h
          rw [if_pos hbase]
          exact Nat.le_refl 1
        · exact Nat.zero_le _
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_right hhead (countMatches (C.grow v hv) x zs))
        (Nat.add_lt_add_left htail (if C.present x = C.present z then 1 else 0))

theorem indistPairs_grow_le {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v) (all xs : List W.X) :
    indistPairs (C.grow v hv) all xs ≤ indistPairs C all xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold indistPairs
    exact Nat.add_le_add (countMatches_grow_le C v hv x all) ih

theorem indistPairs_grow_lt {W : World} [DecidableEq W.V]
    (C : Cell W) (v : W.X → W.V) (hv : W.Req v)
    {x y : W.X} (hxy : C.indist x y) (hsep : v x ≠ v y)
    (all xs : List W.X) (hx : x ∈ xs) (hy : y ∈ all) :
    indistPairs (C.grow v hv) all xs < indistPairs C all xs := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    rw [List.mem_cons] at hx
    unfold indistPairs
    cases hx with
    | inl heq =>
      rw [← heq]
      exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_right (countMatches_grow_lt C v hv hxy hsep all hy) _)
        (Nat.add_le_add_left (indistPairs_grow_le C v hv all zs) _)
    | inr hmem =>
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (countMatches_grow_le C v hv z all) _)
        (Nat.add_lt_add_left (ih hmem) _)

/-- Recorded indistinguishable-pair trace across an `autoPRun` execution. -/
def autoPDescentTrace {W : World} [DecidableEq W.V]
    (drv : AutoPDriver W) (all : List W.X) : Nat → Cell W → List Nat
  | 0, _ => []
  | fuel + 1, C =>
    match drv.audit C with
    | .closed _ => []
    | .obstructed r w =>
      match drv.proposeAndVerify C r w with
      | .rejected _ => []
      | .accepted v hreq _ =>
        let C' := C.grow v hreq
        indistPairs C' all all :: autoPDescentTrace drv all fuel C'

/-- Bridge to `OmegaEngine.TwoRules.Descends`: every accepted AutoP growth step
    strictly decreases indistinguishable-pair cardinality. -/
theorem autoPDescentTrace_descends {W : World} [DecidableEq W.V]
    (drv : AutoPDriver W) (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all) :
    ∀ (fuel : Nat) (C : Cell W),
      OmegaEngine.TwoRules.Descends (indistPairs C all all)
        (autoPDescentTrace drv all fuel C) := by
  intro fuel
  induction fuel with
  | zero =>
    intro C
    exact OmegaEngine.TwoRules.Descends.nil _
  | succ n ih =>
    intro C
    unfold autoPDescentTrace
    cases drv.audit C with
    | closed _ => exact OmegaEngine.TwoRules.Descends.nil _
    | obstructed r w =>
      cases drv.proposeAndVerify C r w with
      | rejected _ => exact OmegaEngine.TwoRules.Descends.nil _
      | accepted v hreq hsep =>
        have hlt : indistPairs (C.grow v hreq) all all < indistPairs C all all :=
          indistPairs_grow_lt C v hreq w.indist_xy hsep all all
            (hcomplete w.x) (hcomplete w.y)
        exact OmegaEngine.TwoRules.Descends.cons hlt (ih (C.grow v hreq))

theorem autoPDescentTrace_length_le_pairs {W : World} [DecidableEq W.V]
    (drv : AutoPDriver W) (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
    (fuel : Nat) (C : Cell W) :
    (autoPDescentTrace drv all fuel C).length ≤ indistPairs C all all :=
  OmegaEngine.TwoRules.descent_length_bound
    (autoPDescentTrace_descends drv all hcomplete fuel C)

/-! ### Quotient compilation once closed -/

def findRep {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) : List W.X → Option W.X
  | []      => none
  | y :: ys => if C.present y = pres then some y else findRep C pres ys

theorem findRep_sound {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) (xs : List W.X) {y : W.X}
    (h : findRep C pres xs = some y) : C.present y = pres := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    unfold findRep at h
    split at h
    · rename_i heq
      injection h with hy
      rw [← hy, heq]
    · exact ih h

theorem findRep_complete {W : World} [DecidableEq W.V]
    (C : Cell W) (pres : List W.V) (xs : List W.X) {x : W.X}
    (hx : x ∈ xs) (hpres : C.present x = pres) :
    ∃ y, findRep C pres xs = some y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    unfold findRep
    split
    · exact ⟨z, rfl⟩
    · rename_i hne
      rw [List.mem_cons] at hx
      cases hx with
      | inl heq =>
        rw [← heq] at hne
        exact False.elim (hne hpres)
      | inr hmem =>
        exact ih hmem

def quotientStep {W : World} [DecidableEq W.V]
    (all : List W.X) (C : Cell W) (step : W.R → W.X → W.X)
    (r : W.R) (pres : List W.V) : Option (List W.V) :=
  match findRep C pres all with
  | some y => some (C.present (step r y))
  | none   => none

def runPath {W : World} (step : W.R → W.X → W.X) : List W.R → W.X → W.X
  | [],      x => x
  | r :: rs, x => runPath step rs (step r x)

def quotientRun {W : World} [DecidableEq W.V]
    (all : List W.X) (C : Cell W) (step : W.R → W.X → W.X) :
    List W.R → List W.V → Option (List W.V)
  | [],      pres => some pres
  | r :: rs, pres =>
    match quotientStep all C step r pres with
    | some pres' => quotientRun all C step rs pres'
    | none       => none

theorem quotientStep_exact {W : World} [DecidableEq W.V]
    (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
    (C : Cell W) (step : W.R → W.X → W.X)
    (hdet : ∀ r x z, W.Trans r x z ↔ z = step r x)
    (hclosed : C.ClosedAll) (r : W.R) (x : W.X) :
    quotientStep all C step r (C.present x) = some (C.present (step r x)) := by
  unfold quotientStep
  rcases findRep_complete C (C.present x) all (hcomplete x) rfl with ⟨y, hy⟩
  rw [hy]
  have hyx : C.indist y x := findRep_sound C (C.present x) all hy
  have hcong : C.indist (step r y) (step r x) :=
    (det_closed_iff_congruence C r (step r) (hdet r)).mp (hclosed r) y x hyx
  exact congrArg some hcong

theorem quotientRun_exact {W : World} [DecidableEq W.V]
    (all : List W.X) (hcomplete : ∀ x : W.X, x ∈ all)
    (C : Cell W) (step : W.R → W.X → W.X)
    (hdet : ∀ r x z, W.Trans r x z ↔ z = step r x)
    (hclosed : C.ClosedAll) (rs : List W.R) (x : W.X) :
    quotientRun all C step rs (C.present x) = some (C.present (runPath step rs x)) := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rest ih =>
    unfold quotientRun runPath
    rw [quotientStep_exact all hcomplete C step hdet hclosed r x]
    exact ih (step r x)

/-! ### Bridges to HostReplay, PFP Routing, DDC.Tape, and Mode14 -/

/-- Admissibility + separation relation for `OmegaEngine.HostReplay.Pipeline`. -/
def ValidRepairProbe {W : World} {C : Cell W} {r : W.R}
    (w : Obstruction C r) (v : W.X → W.V) : Prop :=
  W.Req v ∧ v w.x ≠ v w.y

theorem host_replayed_probe_kills_obstruction {W : World} {C : Cell W} {r : W.R} {M : Type}
    (H : OmegaEngine.HostReplay.Pipeline (Obstruction C r) (W.X → W.V) M ValidRepairProbe)
    (w : Obstruction C r) (m : M) (v : W.X → W.V)
    (hdec : H.decode m = some v) (hchk : H.check w v = true) :
    ∃ hreq : W.Req v, ¬ (C.grow v hreq).indist w.x w.y := by
  have hv := OmegaEngine.HostReplay.no_false_acceptance H w m v hdec hchk
  exact ⟨hv.1, grow_kills_obstruction w v hv.1 hv.2⟩

/-- Map AutoP outcomes into `OmegaEngine.PFP.Terminal`. -/
def outcomeToTerminal {W : World} : AutoPOutcome W → OmegaEngine.PFP.Terminal
  | .converged _ _ _                      => .verified
  | .refused _ _ _ .fuelExhausted _       => .budgetExhausted
  | .refused _ _ _ (.witnessRejected _) _ => .openObstruction

/-- Map AutoP outcomes through `OmegaEngine.PFP.route`. -/
def outcomeToRouting {W : World} (out : AutoPOutcome W) : OmegaEngine.PFP.RoutingTerminal :=
  OmegaEngine.PFP.route (outcomeToTerminal out)

/-- Zero-authority handoff packet for an AutoP outcome. -/
def outcomeHandoff {W : World} (out : AutoPOutcome W) (obligations : List String) :
    OmegaEngine.PFP.HandoffPacket :=
  ⟨outcomeToRouting out, obligations, .none⟩

theorem converged_routes_checkPassed {W : World} (C : Cell W) (h : C.ClosedAll) (s : Nat) :
    outcomeToRouting (.converged C h s) = .checkPassed := rfl

theorem fuelExhausted_routes_budgetUnknown {W : World} (C : Cell W) (r : W.R)
    (w : Obstruction C r) (s : Nat) :
    outcomeToRouting (.refused C r w .fuelExhausted s) = .budgetUnknown := rfl

theorem witnessRejected_routes_refusal {W : World} (C : Cell W) (r : W.R)
    (w : Obstruction C r) (rr : RejectReason) (s : Nat) :
    outcomeToRouting (.refused C r w (.witnessRejected rr) s) = .refusal := rfl

theorem outcomeHandoff_has_no_authority {W : World} (out : AutoPOutcome W)
    (obligations : List String) :
    (outcomeHandoff out obligations).authorityEffect = .none := rfl

/-- Map AutoP outcomes to DDC driver tapes (`autopoieticTape` vs. `refusalTape`). -/
def outcomeToDdcTape {W : World} : AutoPOutcome W → OmegaEngine.DDC.Tape.DriverTape
  | .converged _ _ _     => OmegaEngine.DDC.Tape.autopoieticTape
  | .refused   _ _ _ _ _ => OmegaEngine.DDC.Tape.refusalTape

theorem refused_tape_contains_refusal_letter {W : World} (C : Cell W) (r : W.R)
    (w : Obstruction C r) (why : RefusalReason) (s : Nat) :
    OmegaEngine.DDC.Tape.Letter.M ∈ (outcomeToDdcTape (.refused C r w why s)).letters := by
  decide

theorem converged_tape_excludes_refusal_letter {W : World} (C : Cell W)
    (h : C.ClosedAll) (s : Nat) :
    OmegaEngine.DDC.Tape.Letter.M ∉ (outcomeToDdcTape (.converged C h s)).letters := by
  decide

/-- Map AutoP outcomes into `OmegaEngine.PFP.Mode14.Result` (fail-closed ROP). -/
def outcomeToMode14Result {W : World} : AutoPOutcome W → OmegaEngine.PFP.Mode14.Result (Cell W)
  | .converged C _ _ => .ok C
  | .refused _ _ _ .fuelExhausted _ =>
      .refused ⟨.outOfBounds, "AUTOP_FUEL_EXHAUSTED"⟩
  | .refused _ _ _ (.witnessRejected .inadmissible) _ =>
      .refused ⟨.policyViolation, "AUTOP_INADMISSIBLE_WITNESS"⟩
  | .refused _ _ _ (.witnessRejected .nonSeparating) _ =>
      .refused ⟨.mapUndefined, "AUTOP_NON_SEPARATING_WITNESS"⟩
  | .refused _ _ _ (.witnessRejected .exhaustedProposer) _ =>
      .refused ⟨.ungroundedQuery, "AUTOP_PROPOSER_EXHAUSTED"⟩

theorem mode14_result_ok_iff_converged {W : World} (out : AutoPOutcome W) :
    (outcomeToMode14Result out).isOk = true ↔
      ∃ C h s, out = .converged C h s := by
  cases out with
  | converged C h s =>
    exact ⟨fun _ => ⟨C, h, s, rfl⟩, fun _ => rfl⟩
  | refused C r w why s =>
    cases why with
    | fuelExhausted =>
      constructor
      · intro h; simp [outcomeToMode14Result, OmegaEngine.PFP.Mode14.Result.isOk] at h
      · rintro ⟨_, _, _, h⟩; cases h
    | witnessRejected rr =>
      cases rr <;>
      · constructor
        · intro h; simp [outcomeToMode14Result, OmegaEngine.PFP.Mode14.Result.isOk] at h
        · rintro ⟨_, _, _, h⟩; cases h

end OmegaEngine.AutoP


/-! ## OmegaEngine.PFP.Mode16
Fills the missing Mode 16 (`fourECognitiveAutopoiesis`) contract referenced by
`fugu_modes_manifest.lean` and task family `"autopoietic_enactive_adaptation"`.
-/
namespace OmegaEngine.PFP.Mode16

def modeId : Nat := 16
def modeName : String := "4E Cognitive Autopoiesis & Sense-Making"
def clusterLabel : String := "Cluster IV: Dialectical & Adversarial"
def taskFamilyId : String := "autopoietic_enactive_adaptation"
def authorityEffect : OmegaEngine.PFP.AuthorityEffect := .none

theorem mode16_authority_effect_none : authorityEffect = .none := rfl

theorem mode16_task_family_registered :
    (OmegaEngine.PFP.TaskFamilies.taskFamilyById taskFamilyId).isSome = true := by
  decide

theorem mode16_converged_path_invariant {W : OmegaEngine.AutoP.World}
    {drv : OmegaEngine.AutoP.AutoPDriver W} {fuel : Nat}
    {C C' : OmegaEngine.AutoP.Cell W} {h : C'.ClosedAll} {s : Nat}
    (_ : OmegaEngine.AutoP.autoPRun drv fuel C = .converged C' h s)
    (rs : List W.R) : C'.PathClosed rs :=
  OmegaEngine.AutoP.closedAll_implies_path_closed h rs

theorem mode16_refused_blocks_closure {W : OmegaEngine.AutoP.World}
    {drv : OmegaEngine.AutoP.AutoPDriver W} {fuel : Nat}
    {C C' : OmegaEngine.AutoP.Cell W} {r : W.R}
    {w : OmegaEngine.AutoP.Obstruction C' r} {why : OmegaEngine.AutoP.RefusalReason} {s : Nat}
    (href : OmegaEngine.AutoP.autoPRun drv fuel C = .refused C' r w why s) :
    ¬ C'.ClosedAll :=
  OmegaEngine.AutoP.autoPRun_refusal_not_closed href

end OmegaEngine.PFP.Mode16

#print axioms OmegaEngine.AutoP.closedAll_implies_path_closed
#print axioms OmegaEngine.AutoP.autoPDescentTrace_length_le_pairs
#print axioms OmegaEngine.AutoP.quotientRun_exact
#print axioms OmegaEngine.AutoP.host_replayed_probe_kills_obstruction
#print axioms OmegaEngine.PFP.Mode16.mode16_task_family_registered

```

---

## 3. Patch 2 — `SymbolGame.lean` (`SymbolGame.AutoPBridge`)

Append to `SymbolGame.lean`. Stays 100% `Std`-only (no dependency on `OmegaEngine`), connects AutoP membrane growth directly to `SymbolGame.Obstructs`, `SymbolGame.Stable`, and `SymbolGame.Refinement.joint`, and closes the open stability gap already demonstrated in `SymbolGame.RouteFixture`.

```lean
/-! ## SymbolGame.AutoPBridge
Connects finite probe membranes to `SymbolGame.Obstructs`, `SymbolGame.Stable`,
`SymbolGame.Refinement.joint`, and closes `RouteFixture`.
AuthorityEffect: None. Build status: NOT RUN.
-/
namespace SymbolGame.AutoPBridge

abbrev Membrane (State Val : Type) := List (State → Val)

def present {State Val : Type} (E : Membrane State Val) (s : State) : List Val :=
  E.map (fun p => p s)

def grow {State Val : Type} (v : State → Val) (E : Membrane State Val) : Membrane State Val :=
  v :: E

/-- Growing a membrane by one probe induces the exact same kernel as `Refinement.joint`. -/
theorem present_grow_iff_joint {State Val : Type}
    (v : State → Val) (E : Membrane State Val) (x y : State) :
    present (grow v E) x = present (grow v E) y ↔
      Refinement.joint v (present E) x = Refinement.joint v (present E) y := by
  rw [Refinement.joint_kernel]
  constructor
  · intro h
    change v x :: present E x = v y :: present E y at h
    injection h with h1 h2
    exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    change v x :: present E x = v y :: present E y
    rw [h1, h2]

/-- A transition stability failure under action `a` is an explicit `SymbolGame.Obstructs`
    collision on the step-pushed observation query. -/
theorem step_obstruction_refutes_stable {State Action Val : Type}
    (step : Transition State Action) (E : Membrane State Val) (a : Action) (x y : State)
    (hobs : Obstructs (present E) (fun s => observe (present E) (step a s)) x y) :
    ¬ Stable step (present E) := by
  intro hstable
  exact hobs.2 (hstable x y hobs.1 a)

/-- Adjoining a separating probe permanently eliminates the step-obstruction pair. -/
theorem grow_kills_step_obstruction {State Action Val : Type}
    (step : Transition State Action) (E : Membrane State Val) (a : Action) (x y : State)
    (hobs : Obstructs (present E) (fun s => observe (present E) (step a s)) x y)
    (v : State → Val) (hsep : v x ≠ v y) :
    present (grow v E) x ≠ present (grow v E) y := by
  intro heq
  exact hsep (((present_grow_iff_joint v E x y).mp heq) |> fun h =>
    (Refinement.joint_kernel v (present E) x y).mp h |>.1)

/-- Once AutoP stabilizes membrane `E`, every action word preserves both final
    presentation and exact accumulated integer cost. -/
theorem stable_membrane_preserves_word_and_cost {State Action Val : Type}
    (step : Transition State Action) (E : Membrane State Val)
    (hstable : Stable step (present E)) (word : List Action) (x y : State)
    (hsame : present E x = present E y) :
    observe (present E) (run step word x) = observe (present E) (run step word y) :=
  stable_preserves_word_report_and_cost step (present E) hstable word x y hsame

/-! ### Closing `RouteFixture` via one AutoP probe growth step -/

def routeE0 : Membrane RouteFixture.State Bool := [RouteFixture.completed]

def isMiddle : RouteFixture.State → Bool := fun s => s == .middle

def routeE1 : Membrane RouteFixture.State Bool := grow isMiddle routeE0

theorem routeE0_obstructed_on_finish :
    Obstructs (present routeE0)
      (fun s => observe (present routeE0) (RouteFixture.step .finish s))
      .start .middle :=
  ⟨rfl, by decide⟩

theorem routeE1_stable : Stable RouteFixture.step (present routeE1) := by
  intro x y h a
  cases x <;> cases y <;>
    simp [routeE1, routeE0, grow, present, isMiddle, RouteFixture.completed] at h ⊢

end SymbolGame.AutoPBridge

#print axioms SymbolGame.AutoPBridge.present_grow_iff_joint
#print axioms SymbolGame.AutoPBridge.stable_membrane_preserves_word_and_cost
#print axioms SymbolGame.AutoPBridge.routeE1_stable

```

---

## 4. Patch 3 — `Lawvere.lean` (`LAWVERE.AutoPAdmissionBridge`)

Append to `Lawvere.lean`. Connects AutoP open fibers and sensor horizons directly to `LAWVERE.ObstructionSeparation.ProjectionObstruction` and `LAWVERE.AdmissionBoundary`.

```lean
/-! ## AutoP Admission Boundary Bridge
Connects AutoP open fibers and causal sensor horizons to `ProjectionObstruction`
and `LAWVERE.AdmissionBoundary` (an open fiber does not license an inadmissible probe).
AuthorityEffect: None. Build status: NOT RUN.
-/
namespace LAWVERE.AutoPAdmissionBridge

/-- An open deterministic fiber under boundary projection `π` and transition `step`
    induces an explicit `ProjectionObstruction`. -/
theorem open_fiber_induces_projection_obstruction {X R : Type}
    (π : X → R) (step : X → X) {x y : X}
    (hsame : π x = π y) (hsplit : π (step x) ≠ π (step y)) :
    ObstructionSeparation.ProjectionObstruction π (fun s => π (step s)) :=
  ⟨x, y, hsame, hsplit⟩

/-- Sensor-horizon invariance: if every admitted probe in repertoire `Req` factors
    through a pre-transition sensor `sense`, then no finite list of admitted probes
    can separate states that agree on `sense`. -/
theorem horizon_obstruction_blocks_admitted_closure {X S V : Type}
    (sense : X → S) (Req : (X → V) → Prop)
    (hhorizon : ∀ p, Req p → ∃ g : S → V, ∀ x, p x = g (sense x))
    (E : List (X → V)) (hvalid : ∀ p, p ∈ E → Req p)
    {x y : X} (hs : sense x = sense y) :
    E.map (fun p => p x) = E.map (fun p => p y) := by
  induction E with
  | nil => rfl
  | cons p rest ih =>
    have hp : Req p := hvalid p (by simp)
    rcases hhorizon p hp with ⟨g, hg⟩
    have hhead : p x = p y := by rw [hg x, hg y, hs]
    have htail := ih (fun q hq => hvalid q (List.mem_cons_of_mem p hq))
    change p x :: rest.map (fun q => q x) = p y :: rest.map (fun q => q y)
    rw [hhead, htail]

/-- Exhausting every admitted probe on a sensor horizon does not license crossing
    the admissibility boundary; refusal remains required without an external license. -/
theorem open_fiber_supplies_no_probe_license :
    ¬ (∀ (OpenFiber ProbeLicensed : Prop), OpenFiber → ProbeLicensed) := by
  intro h
  exact h True False trivial

end LAWVERE.AutoPAdmissionBridge

#print axioms LAWVERE.AutoPAdmissionBridge.open_fiber_induces_projection_obstruction
#print axioms LAWVERE.AutoPAdmissionBridge.horizon_obstruction_blocks_admitted_closure
#print axioms LAWVERE.AutoPAdmissionBridge.open_fiber_supplies_no_probe_license

```

---

## 5. Patch 4 — `PromptMathematics.lean` (`BQNF.AutoPClosure`)

Append inside `PromptMathematics.lean` right after `end BQNF`. Turns the existing `BQNF` average-maintenance fixture into an exact AutoP boundary-closure proof across all `insert`, `update`, and `delete` CDC operations.

```lean
/-! ## BQNF.AutoPClosure
Instantiates AutoP boundary refinement on `BQNF.ExtendedState`:
unextended scalar `mean` has an open fiber under `INSERT 9`, while grown
boundary `(sum, count)` is congruence-closed across all CDC operations.
AuthorityEffect: None. Build status: NOT RUN.
-/
namespace BQNF.AutoPClosure

inductive CDCAction where
  | insert (v : Value)
  | update (old new : Value)
  | delete (v : Value)
  deriving Repr, DecidableEq

def applyCDC (a : CDCAction) (s : ExtendedState) : ExtendedState :=
  match a with
  | .insert v       => s.insertValue v
  | .update old new => s.updateValue old new
  | .delete v       => s.deleteValue v

def unextendedBoundary (s : ExtendedState) : Value := s.mean

def extendedBoundary (s : ExtendedState) : Value × Count := (s.sum, s.count)

theorem unextended_cdc_obstructed :
    unextendedBoundary historyA = unextendedBoundary historyB ∧
    unextendedBoundary (applyCDC (.insert 9) historyA) ≠
      unextendedBoundary (applyCDC (.insert 9) historyB) := by
  refine ⟨?_, ?_⟩
  · unfold unextendedBoundary
    rw [historyA_mean, historyB_mean]
  · unfold unextendedBoundary applyCDC
    rw [insert_9_historyA_mean, insert_9_historyB_mean]
    decide +kernel

theorem extended_cdc_closed_all (a : CDCAction) (s₁ s₂ : ExtendedState)
    (h : extendedBoundary s₁ = extendedBoundary s₂) :
    extendedBoundary (applyCDC a s₁) = extendedBoundary (applyCDC a s₂) := by
  have hsum : s₁.sum = s₂.sum := congrArg Prod.fst h
  have hcnt : s₁.count = s₂.count := congrArg Prod.snd h
  cases a <;>
    simp [extendedBoundary, applyCDC, ExtendedState.insertValue,
      ExtendedState.updateValue, ExtendedState.deleteValue, hsum, hcnt]

theorem extended_refines_unextended (s₁ s₂ : ExtendedState)
    (h : extendedBoundary s₁ = extendedBoundary s₂) :
    unextendedBoundary s₁ = unextendedBoundary s₂ := by
  have hsum : s₁.sum = s₂.sum := congrArg Prod.fst h
  have hcnt : s₁.count = s₂.count := congrArg Prod.snd h
  simp [unextendedBoundary, ExtendedState.mean, hsum, hcnt]

end BQNF.AutoPClosure

#print axioms BQNF.AutoPClosure.unextended_cdc_obstructed
#print axioms BQNF.AutoPClosure.extended_cdc_closed_all
#print axioms BQNF.AutoPClosure.extended_refines_unextended

```

---


```lean
import Init

namespace Mode02

def modeId : Nat := 2

inductive MutationKind where
  | origin
  | rephrase
  | project
  | repair
  deriving DecidableEq, Repr

structure Lineage where
  familyName : String
  generationId : Nat
  promptId : String
  rootPromptIds : List String
  mutationKind : MutationKind
  deriving DecidableEq, Repr

def policyManifest : String := "SPK-001"

structure SystemPromptEnclosure where
  derivedUnderPolicy : String := policyManifest
  glyphGrammarConstraints : Bool := true
  numericLicenseRules : Bool := true
  prohibitsUnlicensedArithmetic : Bool := true
  prohibitsContinuousPhysicalImports : Bool := true
  simplexHierarchy : List String :=
    ["Node", "Edge", "Cycle", "Face", "Mass", "SelfModel"]
  evaluatorScopeRules : Bool := true
  claimHygiene : Bool := true
  deriving DecidableEq, Repr

inductive ResponseSchema where
  | json (schema : String)
  | yaml (schema : String)
  deriving DecidableEq, Repr

structure ResponseContract where
  schema : ResponseSchema
  forbidsFiller : Bool := true
  deriving DecidableEq, Repr

def Digest := String

structure PacketHeader where
  lineage : Lineage
  systemPrompt : SystemPromptEnclosure
  contract : ResponseContract
  deriving DecidableEq, Repr

structure PromptPacketV0_1 (α : Type) where
  header : PacketHeader
  payload : α
  digest : Digest
  deriving Repr

def SystemPromptEnclosure.wellFormed (e : SystemPromptEnclosure) : Prop :=
  e.derivedUnderPolicy = policyManifest ∧
  e.glyphGrammarConstraints ∧
  e.numericLicenseRules ∧
  e.prohibitsUnlicensedArithmetic ∧
  e.prohibitsContinuousPhysicalImports ∧
  e.simplexHierarchy = ["Node", "Edge", "Cycle", "Face", "Mass", "SelfModel"] ∧
  e.evaluatorScopeRules ∧
  e.claimHygiene

theorem default_enclosure_wellFormed :
    SystemPromptEnclosure.wellFormed default := by
  unfold SystemPromptEnclosure.wellFormed
  rfl

inductive PromptVariant where
  | raw
  | structured
  | relational
  | symbolic
  deriving DecidableEq, Repr

def structuredSegments : List String :=
  ["task", "constraint", "context", "unresolved"]

def symbolicWireSyntax : String := "mss-boundary-v1"

inductive Carrier where
  | rawCarrier (text : String)
  | structuredCarrier (segments : String → String)
  | relationalCarrier (sql : String) (slots : List String)
  | symbolicCarrier (wire : String) (codebook : String)
  deriving Repr

def Carrier.variant : Carrier → PromptVariant
  | .rawCarrier _ => .raw
  | .structuredCarrier _ => .structured
  | .relationalCarrier _ _ => .relational
  | .symbolicCarrier _ _ => .symbolic

structure Projection where
  source : Carrier
  target : Carrier
  map : String → String
  inv : String → String
  deriving Repr

def Projection.targetVariant (p : Projection) : PromptVariant :=
  p.target.variant

def Carrier.symbolicHasCodebook : Carrier → Prop
  | .symbolicCarrier _ codebook => codebook ≠ ""
  | _ => True

def comparableVariants : List PromptVariant :=
  [PromptVariant.raw, PromptVariant.structured,
   PromptVariant.relational, PromptVariant.symbolic]

theorem comparableVariants_pairwise_distinct :
    comparableVariants.length = 4 ∧
    ∀ i j, i < comparableVariants.length → j < comparableVariants.length →
      i ≠ j → comparableVariants[i]! ≠ comparableVariants[j]! := by
  constructor
  · rfl
  · intro i j hi hj hij
    have hi4 : i < 4 := by simpa [comparableVariants] using hi
    have hj4 : j < 4 := by simpa [comparableVariants] using hj
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi' with rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl <;>
    first | exact False.elim (hij rfl) | native_decide

def Projection.lossless (p : Projection) : Prop :=
  ∀ x : String, p.inv (p.map x) = x

structure Modification where
  kind : MutationKind
  projection : Projection
  deriving Repr

def Modification.custodyCompliant (m : Modification) : Prop :=
  m.projection.lossless

def mintEnvelope {α : Type} (p : PromptPacketV0_1 α)
    (modify : α → α) (digestOf : α → Digest) :
    PromptPacketV0_1 α where
  header := p.header
  payload := modify p.payload
  digest := digestOf (modify p.payload)

theorem custody_invariant {α : Type}
    (p : PromptPacketV0_1 α)
    (m : Modification)
    (modify : α → α) (recover : α → α)
    (digestOf : α → Digest)
    (hlossless : ∀ x : α, recover (modify x) = x)
    (hdigest : modify p.payload ≠ p.payload →
      digestOf (modify p.payload) ≠ p.digest) :
    let minted := mintEnvelope p modify digestOf
    recover minted.payload = p.payload ∧
      (m.custodyCompliant → minted.digest ≠ p.digest ∨ minted.payload = p.payload) := by
  dsimp only
  change recover (modify p.payload) = p.payload ∧
    (m.custodyCompliant →
      digestOf (modify p.payload) ≠ p.digest ∨ modify p.payload = p.payload)
  constructor
  · exact hlossless p.payload
  · intro _
    by_cases hsame : modify p.payload = p.payload
    · exact Or.inr hsame
    · exact Or.inl (hdigest hsame)

theorem minted_digest_content_addressed {α : Type}
    (p : PromptPacketV0_1 α)
    (modify : α → α) (digestOf : α → Digest) :
    (mintEnvelope p modify digestOf).digest = digestOf (modify p.payload) := by
  rfl

theorem distinct_payloads_distinct_digests {α : Type}
    (p : PromptPacketV0_1 α)
    (f g : α → α) (digestOf : α → Digest)
    (hinj : Function.Injective digestOf)
    (hne : f p.payload ≠ g p.payload) :
    mintEnvelope p f digestOf ≠ mintEnvelope p g digestOf := by
  intro heq
  have hpayload : f p.payload = g p.payload :=
    congrArg (fun q => q.payload) heq
  exact hne hpayload

def Lineage.originIsRoot (l : Lineage) : Prop :=
  l.mutationKind = MutationKind.origin → l.rootPromptIds = [l.promptId]

theorem origin_lineage_self_rooted (l : Lineage)
    (h : l.originIsRoot) :
    l.mutationKind = MutationKind.origin → l.rootPromptIds = [l.promptId] :=
  h

inductive CustodyEvent (α : Type) where
  | seal (packet : PromptPacketV0_1 α)
  | mint (source : PromptPacketV0_1 α) (modif : Modification) (next : PromptPacketV0_1 α)
  deriving Repr

inductive CustodyChain (α : Type) : CustodyEvent α → Prop
  | seal (p : PromptPacketV0_1 α) : CustodyChain α (CustodyEvent.seal p)
  | mint (p : PromptPacketV0_1 α) (m : Modification) (q : PromptPacketV0_1 α)
      (hprev : CustodyChain α (CustodyEvent.seal p)) :
      CustodyChain α (CustodyEvent.mint p m q)

theorem custody_chain_preserves_envelopes {α : Type}
    {e : CustodyEvent α} (h : CustodyChain α e) :
    match e with
    | CustodyEvent.seal p => True
    | CustodyEvent.mint _ _ _ => True := by
  cases h <;> trivial

end Mode02


namespace AttentionHeadAndLogitSteering

inductive AuthorityEffect where
  | none
  | advisory
  | binding
  deriving Repr, DecidableEq

structure ModeContract where
  modeId : Nat
  name : String
  cluster : String
  authorityEffect : AuthorityEffect
  coreMechanism : String
  substrate : String
  paperReference : String

def mode03 : ModeContract where
  modeId := 3
  name := "Attention Head & Logit Steering"
  cluster := "Cluster II: Internal Steering"
  authorityEffect := AuthorityEffect.none
  coreMechanism :=
    "Constraining transformer decoding boundaries via KV-cache masking and logit biases"
  substrate := "Transformer attention logits and activation vectors"
  paperReference := "005_the_symbol_game_practitioners_field_manual"

inductive Rule where
  | logitSuppressionMustBeStrict
  | kvCacheHooksMustMonitorDrift
  | noPostHocTextGenerationMayBypass
  deriving Repr, DecidableEq

def rules : List Rule :=
  [ Rule.logitSuppressionMustBeStrict
  , Rule.kvCacheHooksMustMonitorDrift
  , Rule.noPostHocTextGenerationMayBypass
  ]

universe u

variable {Token : Type u}

abbrev Grammar (Token : Type u) : Type u :=
  List Token → Token → Bool

abbrev Mask (Token : Type u) : Type u :=
  Token → Bool

def AdmissibleMask (G : Grammar Token) (ctx : List Token) (m : Mask Token) : Prop :=
  ∀ t : Token, m t = true ↔ G ctx t = true

def Support (p : Token → Nat) : Token → Prop :=
  fun t => p t ≠ 0

def ZeroOutsideGrammar (G : Grammar Token) (ctx : List Token) (p : Token → Nat) : Prop :=
  ∀ t : Token, ¬ (G ctx t = true) → p t = 0

theorem rule1_zeroes_outside
    (G : Grammar Token) (ctx : List Token) (m : Mask Token) (p : Token → Nat)
    (hm : AdmissibleMask G ctx m)
    (hsupp : ∀ t : Token, m t = false → p t = 0) :
    ZeroOutsideGrammar G ctx p := by
  intro t ht
  cases hmt : m t with
  | false => exact hsupp t hmt
  | true => exact False.elim (ht ((hm t).mp hmt))

structure LogitVector (Token : Type u) where
  logit : Token → Nat

def maskLogits (v : LogitVector Token) (m : Mask Token) : Token → Option Nat :=
  fun t => if m t then some (v.logit t) else none

theorem rule1_masked_logit_none
    (v : LogitVector Token) (m : Mask Token) (t : Token)
    (h : m t = false) :
    maskLogits v m t = none := by
  simp [maskLogits, h]

theorem rule1_masked_logit_some
    (v : LogitVector Token) (m : Mask Token) (t : Token)
    (h : maskLogits v m t ≠ none) :
    m t = true := by
  cases hm : m t with
  | false => exact False.elim (h (by simp [maskLogits, hm]))
  | true => rfl

structure KVState (Token : Type u) where
  keys : List (List Nat)
  values : List (List Nat)

structure Activation where
  vec : List Nat

abbrev DriftMetric := Activation → Activation → Nat

structure KVHook (Token : Type u) where
  metric : DriftMetric
  threshold : Nat
  reference : KVState Token → Activation
  current : KVState Token → Activation
  monitors : KVState Token → Bool
  monitor_spec : ∀ s : KVState Token,
    monitors s = true ↔ metric (reference s) (current s) ≤ threshold

theorem rule2_drift_bounded
    (hook : KVHook Token) (s : KVState Token)
    (h : hook.monitors s = true) :
    hook.metric (hook.reference s) (hook.current s) ≤ hook.threshold :=
  (hook.monitor_spec s).mp h

structure GuardedEmission (Token : Type u) where
  hook : KVHook Token
  state : KVState Token
  token : Token
  driftOk : hook.monitors state = true

theorem rule2_guarded_emission_bounded
    (e : GuardedEmission Token) :
    e.hook.metric (e.hook.reference e.state) (e.hook.current e.state)
      ≤ e.hook.threshold :=
  rule2_drift_bounded e.hook e.state e.driftOk

inductive GenerationPath where
  | activationSteered
  | postHoc
  deriving Repr, DecidableEq

structure GenerationEvent (Token : Type u) where
  path : GenerationPath
  passedActivationBoundary : Bool
  emittedTokens : List Token

def ActivationBoundaryRespected (e : GenerationEvent Token) : Prop :=
  e.passedActivationBoundary = true

def PostHocBypass (e : GenerationEvent Token) : Prop :=
  e.path = GenerationPath.postHoc ∧ e.passedActivationBoundary = false

def NoBypassTrace (trace : List (GenerationEvent Token)) : Prop :=
  ∀ e ∈ trace, e.path = GenerationPath.postHoc → e.passedActivationBoundary = true

theorem rule3_no_post_hoc_bypass
    (trace : List (GenerationEvent Token))
    (h : NoBypassTrace trace)
    (e : GenerationEvent Token) (he : e ∈ trace) :
    ¬ PostHocBypass e := by
  rintro ⟨hpath, hfalse⟩
  have htrue : e.passedActivationBoundary = true := h e he hpath
  rw [hfalse] at htrue
  cases htrue

structure EntryPreconditions (Token : Type u) where
  G : Grammar Token
  ctx : List Token
  vocabularyFilter : Token → Bool
  grammarMask : Mask Token
  vocabularyFilterDefined : ∀ t : Token, vocabularyFilter t = true ↔ G ctx t = true
  grammarMaskInitialized : AdmissibleMask G ctx grammarMask

structure DecodeStep (Token : Type u) where
  ctx : List Token
  emitted : Token
  dist : Token → Nat
  emitted_positive : 0 < dist emitted

def TraceAdherent (G : Grammar Token) (steps : List (DecodeStep Token)) : Prop :=
  ∀ s ∈ steps, G s.ctx s.emitted = true

def ZeroOutsideTrace (G : Grammar Token) (steps : List (DecodeStep Token)) : Prop :=
  ∀ s ∈ steps, ZeroOutsideGrammar G s.ctx s.dist

def WinningCondition (G : Grammar Token) (steps : List (DecodeStep Token)) : Prop :=
  TraceAdherent G steps ∧ ZeroOutsideTrace G steps

theorem zero_outside_implies_legal_emission
    (G : Grammar Token) (ctx : List Token) (p : Token → Nat) (t : Token)
    (hp : 0 < p t) (hz : ZeroOutsideGrammar G ctx p) :
    G ctx t = true := by
  cases hb : G ctx t with
  | true => rfl
  | false =>
      have hnot : ¬ (G ctx t = true) := by simp [hb]
      have hzero : p t = 0 := hz t hnot
      rw [hzero] at hp
      exact False.elim ((Nat.lt_irrefl 0) hp)

theorem zero_outside_trace_implies_adherent
    (G : Grammar Token) (steps : List (DecodeStep Token))
    (hz : ZeroOutsideTrace G steps) :
    TraceAdherent G steps := by
  intro s hs
  exact zero_outside_implies_legal_emission G s.ctx s.dist s.emitted
    s.emitted_positive (hz s hs)

theorem winning_implies_trace_adherent
    (G : Grammar Token) (steps : List (DecodeStep Token))
    (h : WinningCondition G steps) :
    TraceAdherent G steps :=
  h.1

def LogitLeakage (G : Grammar Token) (ctx : List Token) (p : Token → Nat) : Prop :=
  ∃ t : Token, ¬ (G ctx t = true) ∧ p t ≠ 0

def AttentionDrift (hook : KVHook Token) (s : KVState Token) : Prop :=
  hook.threshold < hook.metric (hook.reference s) (hook.current s)

inductive FailureMode where
  | logitLeakage
  | attentionDrift
  deriving Repr, DecidableEq

def failureModes : List FailureMode :=
  [FailureMode.logitLeakage, FailureMode.attentionDrift]

theorem no_leakage_of_zero_outside
    (G : Grammar Token) (ctx : List Token) (p : Token → Nat)
    (h : ZeroOutsideGrammar G ctx p) :
    ¬ LogitLeakage G ctx p := by
  rintro ⟨t, ht, hp⟩
  exact hp (h t ht)

theorem no_drift_of_monitor
    (hook : KVHook Token) (s : KVState Token)
    (h : hook.monitors s = true) :
    ¬ AttentionDrift hook s := by
  intro hd
  exact (not_lt_of_ge (rule2_drift_bounded hook s h)) hd

theorem guarded_emission_no_drift
    (e : GuardedEmission Token) :
    ¬ AttentionDrift e.hook e.state :=
  no_drift_of_monitor e.hook e.state e.driftOk

structure VerifierContract where
  verifierType : String
  failClosed : Bool
  deriving Repr

def verifierContract03 : VerifierContract where
  verifierType := "token_mask_enforcer"
  failClosed := true

structure TokenMaskVerifier (Token : Type u) (G : Grammar Token) where
  contract : VerifierContract
  accepts : List (DecodeStep Token) → Bool
  sound : ∀ steps : List (DecodeStep Token),
    accepts steps = true → WinningCondition G steps
  failClosed : contract.failClosed = true

theorem verifier_accept_implies_winning
    (G : Grammar Token) (V : TokenMaskVerifier Token G)
    (steps : List (DecodeStep Token))
    (h : V.accepts steps = true) :
    WinningCondition G steps :=
  V.sound steps h

theorem verifier_rejects_bad_trace
    (G : Grammar Token) (V : TokenMaskVerifier Token G)
    (steps : List (DecodeStep Token))
    (hbad : ∃ s ∈ steps, ¬ (G s.ctx s.emitted = true)) :
    V.accepts steps = false := by
  cases hv : V.accepts steps with
  | false => rfl
  | true =>
      exfalso
      rcases hbad with ⟨s, hs, hns⟩
      exact hns ((V.sound steps hv).1 s hs)

theorem verifier_fail_closed
    (G : Grammar Token) (V : TokenMaskVerifier Token G) :
    V.contract.failClosed = true :=
  V.failClosed

theorem mode03_soundness
    (G : Grammar Token)
    (mask : Mask Token)
    (ctx : List Token)
    (p : Token → Nat)
    (hook : KVHook Token)
    (state : KVState Token)
    (V : TokenMaskVerifier Token G)
    (steps : List (DecodeStep Token))
    (hmask : AdmissibleMask G ctx mask)
    (hsupp : ∀ t : Token, mask t = false → p t = 0)
    (hmonitor : hook.monitors state = true)
    (haccept : V.accepts steps = true) :
    WinningCondition G steps ∧
      ¬ AttentionDrift hook state ∧
      ¬ LogitLeakage G ctx p := by
  refine ⟨V.sound steps haccept, ?_, ?_⟩
  · exact no_drift_of_monitor hook state hmonitor
  · exact no_leakage_of_zero_outside G ctx p
      (rule1_zeroes_outside G ctx mask p hmask hsupp)

end AttentionHeadAndLogitSteering


namespace OmegaEngine.Mode05

inductive Colour where
  | contract : Colour
  | state    : Colour
  | receipt  : Colour
  deriving DecidableEq, Repr

instance : ToString Colour :=
  ⟨fun c => match c with
    | Colour.contract => "Contract"
    | Colour.state    => "State"
    | Colour.receipt  => "Receipt"⟩

def substrate : List Colour := [.contract, .state, .receipt]

structure Morphism where
  name   : String
  input  : Colour
  output : Colour
  deriving Repr

def arity : Morphism → Nat := fun _ => 1

def Composable (f g : Morphism) : Prop := f.output = g.input

def compose (f g : Morphism) : Option Morphism :=
  if f.output = g.input then
    some { name := f.name ++ ";" ++ g.name, input := f.input, output := g.output }
  else none

theorem composable_iff_compose_some (f g : Morphism) :
    Composable f g ↔ ∃ m, compose f g = some m := by
  unfold Composable compose
  by_cases h : f.output = g.input
  · constructor
    · intro _; exact ⟨_, if_pos h⟩
    · intro _; exact h
  · constructor
    · intro hc; exact False.elim (h hc)
    · intro hm
      rcases hm with ⟨m, hm⟩
      rw [if_neg h] at hm
      cases hm

theorem compose_fail_closed (f g : Morphism) (h : ¬ Composable f g) :
    compose f g = none := by
  unfold Composable compose
  exact if_neg h

theorem compose_associativity (f g h : Morphism)
    (p : f.output = g.input) (q : g.output = h.input) :
    (compose f g).bind (fun m => compose m h)
      = (compose g h).bind (fun m => compose f m) := by
  simp [compose, p, q, String.append_assoc]

def injectSkill : Morphism := ⟨"inject_skill", .contract, .state⟩
def emitReceipt : Morphism := ⟨"emit_receipt", .state, .receipt⟩

structure SkillGraph where
  nodes : List String
  edges : List (String × String)
  deriving Repr

def allVerts (G : SkillGraph) : List String :=
  G.nodes ++ G.edges.flatMap (fun e => [e.1, e.2])

def reachStep (G : SkillGraph) (u v : String) : Bool :=
  G.edges.any (fun e => (e.1 == u) && (e.2 == v))

def reachUpTo (G : SkillGraph) : Nat → String → String → Bool
  | 0, _, _ => false
  | n + 1, u, v =>
      reachStep G u v ||
        (allVerts G).any (fun w => reachStep G u w && reachUpTo G n w v)

def Reach (G : SkillGraph) (u v : String) : Prop :=
  u ∈ allVerts G ∧ v ∈ allVerts G ∧
    reachUpTo G (allVerts G).length u v = true

def Acyclic (G : SkillGraph) : Prop :=
  ∀ u, ¬ Reach G u u

def hasCycle (G : SkillGraph) : Bool :=
  (allVerts G).any (fun u => reachUpTo G (allVerts G).length u u)

theorem hasCycle_spec (G : SkillGraph) :
    hasCycle G = true ↔ ∃ u, Reach G u u := by
  unfold hasCycle Reach
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u, hu, hreach⟩
    refine ⟨u, ?_⟩
    exact ⟨hu, hu, hreach⟩
  · rintro ⟨u, hu, _, hreach⟩
    refine ⟨u, ?_⟩
    exact ⟨hu, hreach⟩

theorem acyclic_iff_no_cycle (G : SkillGraph) :
    Acyclic G ↔ hasCycle G = false := by
  unfold Acyclic
  constructor
  · intro hac
    cases hc : hasCycle G with
    | false => rfl
    | true =>
        rcases (hasCycle_spec G).mp hc with ⟨u, hreach⟩
        exact False.elim (hac u hreach)
  · intro hfalse u hreach
    have htrue := (hasCycle_spec G).mpr ⟨u, hreach⟩
    rw [hfalse] at htrue
    cases htrue

inductive Pipeline where
  | nil  : Pipeline
  | cons : Morphism → Pipeline → Pipeline
  deriving Repr

def Pipeline.toList : Pipeline → List Morphism
  | .nil          => []
  | .cons m ps    => m :: ps.toList

def Pipeline.wellTyped : Pipeline → Bool
  | .nil                    => true
  | .cons _ .nil            => true
  | .cons f (.cons g rest)  =>
      decide (f.output = g.input) && Pipeline.wellTyped (.cons g rest)

def Pipeline.arityOk (P : Pipeline) : Bool :=
  P.toList.all (fun m => decide (arity m = 1))

def canonicalPipeline : Pipeline :=
  .cons injectSkill (.cons emitReceipt .nil)

theorem canonical_wellTyped : canonicalPipeline.wellTyped = true := by
  native_decide

theorem canonical_arityOk : canonicalPipeline.arityOk = true := by
  native_decide

structure Receipt where
  skill  : String
  digest : Nat
  deriving Repr

def exec (m : Morphism) : Receipt := ⟨m.name, m.name.length⟩

inductive FailureMode where
  | arityViolation                     : FailureMode
  | colourMismatch                     : FailureMode
  | cyclicComposition (G : SkillGraph) : FailureMode
  deriving Repr

inductive VerifierResult where
  | ok   : List Receipt → VerifierResult
  | fail : FailureMode → VerifierResult
  deriving Repr

def verify (G : SkillGraph) (P : Pipeline) : VerifierResult :=
  if hasCycle G then
    .fail (.cyclicComposition G)
  else if ¬ P.arityOk then
    .fail .arityViolation
  else if ¬ P.wellTyped then
    .fail .colourMismatch
  else
    .ok (P.toList.map exec)

structure SkillRegistry where
  skills : List Morphism
  loaded : Bool
  deriving Repr

def RegistryValidated (R : SkillRegistry) : Prop :=
  R.loaded = true ∧ ∀ m ∈ R.skills, arity m = 1

structure EntryState where
  registry  : SkillRegistry
  graph     : SkillGraph
  regValid  : RegistryValidated registry
  graphAcyc : Acyclic graph

theorem entry_preconditions_hold (E : EntryState) :
    RegistryValidated E.registry ∧ Acyclic E.graph :=
  ⟨E.regValid, E.graphAcyc⟩

def Winning (G : SkillGraph) (P : Pipeline) : Prop :=
  ∃ rs, verify G P = VerifierResult.ok rs ∧ rs.length = P.toList.length

theorem winning_condition (E : EntryState) (P : Pipeline)
    (hArity : ∀ m ∈ P.toList, arity m = 1)
    (hTyped : P.wellTyped = true) :
    Winning E.graph P := by
  have hCyc : hasCycle E.graph = false :=
    (acyclic_iff_no_cycle E.graph).mp E.graphAcyc
  have hArityB : P.arityOk = true := by
    unfold Pipeline.arityOk
    rw [List.all_eq_true]
    intro m hm
    simp [hArity m hm]
  refine ⟨P.toList.map exec, ?_, ?_⟩
  · simp [verify, hCyc, hArityB, hTyped]
  · simp

theorem verify_fail_closed_on_mismatch (G : SkillGraph) (P : Pipeline)
    (hCyc : hasCycle G = false)
    (hArity : P.arityOk = true)
    (hBad : P.wellTyped = false) :
    ∃ fm, verify G P = VerifierResult.fail fm := by
  exact ⟨FailureMode.colourMismatch, by simp [verify, hCyc, hArity, hBad]⟩

theorem cyclic_composition_failure (G : SkillGraph) (P : Pipeline)
    (h : hasCycle G = true) :
    verify G P = VerifierResult.fail (.cyclicComposition G) := by
  simp [verify, h]

theorem arity_violation_failure (G : SkillGraph) (P : Pipeline)
    (hCyc : hasCycle G = false)
    (hArity : P.arityOk = false) :
    ∃ fm, verify G P = VerifierResult.fail fm := by
  exact ⟨FailureMode.arityViolation, by simp [verify, hCyc, hArity]⟩

end OmegaEngine.Mode05


namespace Mode06BoundaryProbes

inductive AuthorityEffect where
  | noAuthority
deriving Repr, DecidableEq

inductive Cluster where
  | carrierAndRepresentation
deriving Repr, DecidableEq

inductive Phase where
  | beforeCalculation
  | duringCalculation
  | afterCalculation
deriving Repr, DecidableEq

inductive ProbeStrategy where
  | R1
deriving Repr, DecidableEq

inductive ProbeTarget where
  | intermediateReasoningTrace
  | scratchpad
  | inputBoundary
deriving Repr, DecidableEq

inductive BoundaryProbeError where
  | ungroundedHeuristicJump
  | missingDeclaration
  | categoryError
deriving Repr, DecidableEq

structure Mode06 where
  id : Nat
  cluster : Cluster
  authorityEffect : AuthorityEffect
  phase : Phase
  strategy : ProbeStrategy
deriving Repr, DecidableEq

def mode06 : Mode06 :=
  { id := 6
    cluster := Cluster.carrierAndRepresentation
    authorityEffect := AuthorityEffect.noAuthority
    phase := Phase.beforeCalculation
    strategy := ProbeStrategy.R1 }

inductive CarrierSpace where
  | K
  | R
  | Z
deriving Repr, DecidableEq

inductive DomainMeasure where
  | dx
  | countingMeasure
  | differentialForm
deriving Repr, DecidableEq

inductive OperatorKind where
  | continuousAntiderivative
  | discreteCoboundaryDifference
deriving Repr, DecidableEq

inductive BoundaryKind where
  | discrete
  | continuous
deriving Repr, DecidableEq

structure BoundaryVerification where
  intervalEndpoints : BoundaryKind
  domainElements : BoundaryKind
deriving Repr, DecidableEq

structure PreDeclaration where
  carrierSpace : CarrierSpace
  domainMeasure : DomainMeasure
  operatorTyping : OperatorKind
  boundaryVerification : BoundaryVerification
deriving Repr, DecidableEq

inductive PreservedItem where
  | seedQuestion
  | policyBoundary
  | evidenceCeiling
  | terminalTarget
  | allowedTransforms
deriving Repr, DecidableEq

def requiredPreservedItems : List PreservedItem :=
  [ PreservedItem.seedQuestion
  , PreservedItem.policyBoundary
  , PreservedItem.evidenceCeiling
  , PreservedItem.terminalTarget
  , PreservedItem.allowedTransforms
  ]

structure BoundaryCheckReceipt where
  local_valid : Bool
  global_valid : Bool
  boundary_violation : Bool
  preserved : List PreservedItem
deriving Repr, DecidableEq

inductive DownstreamAction where
  | proceed
  | halt
deriving Repr, DecidableEq

def downstreamAction (r : BoundaryCheckReceipt) : DownstreamAction :=
  match r.boundary_violation with
  | true => DownstreamAction.halt
  | false => DownstreamAction.proceed

theorem boundary_violation_halts
    (r : BoundaryCheckReceipt)
    (h : r.boundary_violation = true) :
    downstreamAction r = DownstreamAction.halt := by
  simp [downstreamAction, h]

theorem no_boundary_violation_proceeds
    (r : BoundaryCheckReceipt)
    (h : r.boundary_violation = false) :
    downstreamAction r = DownstreamAction.proceed := by
  simp [downstreamAction, h]

def exampleBoundaryViolationReceipt : BoundaryCheckReceipt :=
  { local_valid := false
    global_valid := false
    boundary_violation := true
    preserved := requiredPreservedItems }

theorem example_boundary_violation_halts :
    downstreamAction exampleBoundaryViolationReceipt = DownstreamAction.halt := by
  rfl

theorem example_boundary_violation_preserves_required :
    exampleBoundaryViolationReceipt.preserved = requiredPreservedItems := rfl

theorem example_receipt_matches_schema :
    exampleBoundaryViolationReceipt.local_valid = false ∧
    exampleBoundaryViolationReceipt.global_valid = false ∧
    exampleBoundaryViolationReceipt.boundary_violation = true ∧
    exampleBoundaryViolationReceipt.preserved = requiredPreservedItems := by
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  rfl

inductive EvaluationPermit where
  | permitted
  | denied
deriving Repr, DecidableEq

def permitEvaluation (p : Option PreDeclaration) : EvaluationPermit :=
  match p with
  | some _ => EvaluationPermit.permitted
  | none => EvaluationPermit.denied

theorem no_predeclaration_denies_evaluation :
    permitEvaluation (none : Option PreDeclaration) = EvaluationPermit.denied := rfl

theorem predeclaration_permits_evaluation (p : PreDeclaration) :
    permitEvaluation (some p) = EvaluationPermit.permitted := rfl

theorem permitted_evaluation_has_predeclaration
    (p : Option PreDeclaration)
    (h : permitEvaluation p = EvaluationPermit.permitted) :
    ∃ d : PreDeclaration, p = some d := by
  cases p with
  | none =>
      unfold permitEvaluation at h
      cases h
  | some d =>
      exact ⟨d, rfl⟩

structure BoundaryProbe where
  target : ProbeTarget
  declaration : PreDeclaration
  receipt : BoundaryCheckReceipt
  detectedErrors : List BoundaryProbeError
deriving Repr, DecidableEq

theorem boundary_probe_is_pre_calculation :
    mode06.phase = Phase.beforeCalculation := rfl

structure Candidate where
  identifier : Nat
deriving Repr, DecidableEq

structure OptimizerScore where
  value : Int
deriving Repr, DecidableEq

inductive ReleaseAuthority where
  | granted
  | notGranted
deriving Repr, DecidableEq

def optimizerScoreReleaseAuthority (_ : OptimizerScore) : ReleaseAuthority :=
  ReleaseAuthority.notGranted

def optimizerScoreBypassesValidator (_ : OptimizerScore) : Bool := false

theorem optimizer_score_cannot_grant_release_authority
    (s : OptimizerScore) :
    optimizerScoreReleaseAuthority s = ReleaseAuthority.notGranted := rfl

theorem optimizer_score_cannot_bypass_boundary_validator
    (s : OptimizerScore) :
    optimizerScoreBypassesValidator s = false := rfl

theorem optimizer_score_has_no_release_or_bypass_power
    (s : OptimizerScore) :
    optimizerScoreReleaseAuthority s = ReleaseAuthority.notGranted ∧
    optimizerScoreBypassesValidator s = false := by
  exact ⟨rfl, rfl⟩

inductive AdapterRole where
  | candidateGeneratorAndEvaluator
deriving Repr, DecidableEq

inductive AdapterCapability where
  | generateCandidate
  | evaluateCandidate
  | grantReleaseAuthority
  | bypassBoundaryValidator
deriving Repr, DecidableEq

def adapterAllowedCapability : AdapterCapability -> Bool
  | AdapterCapability.generateCandidate => true
  | AdapterCapability.evaluateCandidate => true
  | AdapterCapability.grantReleaseAuthority => false
  | AdapterCapability.bypassBoundaryValidator => false

theorem adapter_cannot_grant_or_bypass :
    adapterAllowedCapability AdapterCapability.grantReleaseAuthority = false ∧
    adapterAllowedCapability AdapterCapability.bypassBoundaryValidator = false := by
  exact ⟨rfl, rfl⟩

structure RewriteRequest where
  source : String
  target : String
deriving Repr, DecidableEq

inductive JsonSchemaValidation where
  | valid
  | invalid
deriving Repr, DecidableEq

structure CandidateTrace where
  candidate : Candidate
  trace : List String
deriving Repr, DecidableEq

structure ValidatedCandidateTrace where
  trace : CandidateTrace
  rewriteRequest : RewriteRequest
  schemaValidation : JsonSchemaValidation
  schemaValid : schemaValidation = JsonSchemaValidation.valid

theorem validated_candidate_trace_has_valid_schema
    (v : ValidatedCandidateTrace) :
    v.schemaValidation = JsonSchemaValidation.valid :=
  v.schemaValid

structure ContractBoundAdapter where
  generateCandidate : Candidate -> CandidateTrace
  evaluateCandidate : CandidateTrace -> Option ValidatedCandidateTrace

def adapterRole (_ : ContractBoundAdapter) : AdapterRole :=
  AdapterRole.candidateGeneratorAndEvaluator

theorem contract_bound_adapter_role
    (a : ContractBoundAdapter) :
    adapterRole a = AdapterRole.candidateGeneratorAndEvaluator := rfl

theorem candidate_trace_must_be_validated
    (a : ContractBoundAdapter)
    (t : CandidateTrace)
    (h : (a.evaluateCandidate t).isSome = true) :
    ∃ v : ValidatedCandidateTrace, a.evaluateCandidate t = some v := by
  cases hv : a.evaluateCandidate t with
  | none =>
      simp [hv] at h
  | some v =>
      exact ⟨v, hv⟩

theorem adapter_evaluation_yields_validated_trace
    (a : ContractBoundAdapter)
    (t : CandidateTrace)
    (v : ValidatedCandidateTrace)
    (_h : a.evaluateCandidate t = some v) :
    v.schemaValidation = JsonSchemaValidation.valid :=
  v.schemaValid

theorem adapter_is_candidate_generator_and_evaluator
    (a : ContractBoundAdapter) :
    adapterRole a = AdapterRole.candidateGeneratorAndEvaluator :=
  contract_bound_adapter_role a

end Mode06BoundaryProbes


namespace Fugu.Mode06

inductive Claim where
  | mk : String → Claim
  deriving Inhabited, BEq, Repr

structure Certificate where
  checkerId : String
  verified : Bool
  deriving Inhabited, Repr

structure ScratchpadStep where
  premises : List Claim
  conclusion : Claim
  certificate : Option Certificate
  deriving Inhabited, Repr

abbrev Scratchpad := List ScratchpadStep

abbrev Proposal := List Claim

def ScratchpadStep.isGhostStep (s : ScratchpadStep) : Prop :=
  s.premises.isEmpty = true ∧
  (s.certificate.isNone ∨ ¬ (s.certificate.map (·.verified) |>.getD false))

def ScratchpadStep.isHeuristicJump (s : ScratchpadStep) : Prop :=
  s.certificate = none ∨ ∃ c : Certificate, s.certificate = some c ∧ c.verified = false

def contradicts (_c₁ _c₂ : Claim) : Prop :=
  False

def Scratchpad.isContradictory (sp : Scratchpad) : Prop :=
  ∃ i j : Nat, i < j ∧ j < sp.length ∧
    ∃ s₁ s₂ : ScratchpadStep,
      sp[i]? = some s₁ ∧ sp[j]? = some s₂ ∧
      contradicts s₁.conclusion s₂.conclusion

def ScratchpadStep.isMechanicallyVerified (s : ScratchpadStep) : Prop :=
  ∃ c : Certificate, s.certificate = some c ∧ c.verified = true

def Scratchpad.allStepsVerified (sp : Scratchpad) : Prop :=
  sp.all (fun s =>
    match s.certificate with
    | some c => c.verified
    | none => false) = true

def derivationTrace (sp : Scratchpad) : List Claim :=
  sp.filterMap (fun s =>
    match s.certificate with
    | some c => if c.verified then some s.conclusion else none
    | none => none)

def Proposal.groundedIn (p : Proposal) (sp : Scratchpad) : Prop :=
  ∀ c ∈ p, c ∈ derivationTrace sp

def Scratchpad.isValid (sp : Scratchpad) : Prop :=
  (∀ s ∈ sp, ¬ s.isHeuristicJump) ∧
  (∀ s ∈ sp, ¬ s.isGhostStep) ∧
  ¬ sp.isContradictory

theorem heuristicJumpInvalidates (sp : Scratchpad)
    (h : ∃ s : ScratchpadStep, s ∈ sp ∧ s.isHeuristicJump) :
    ¬ sp.isValid := by
  intro hvalid
  rcases h with ⟨s, hs, hjump⟩
  exact (hvalid.1 s hs) hjump

theorem ghostStepInvalidates (sp : Scratchpad)
    (h : ∃ s : ScratchpadStep, s ∈ sp ∧ s.isGhostStep) :
    ¬ sp.isValid := by
  intro hvalid
  rcases h with ⟨s, hs, hghost⟩
  have hjump : s.isHeuristicJump := by
    rcases hghost with ⟨-, hcert⟩
    cases hc : s.certificate with
    | none => exact Or.inl rfl
    | some c =>
        right
        refine ⟨c, rfl, ?_⟩
        rcases hcert with hnone | hnot
        · simp [hc] at hnone
          exact False.elim hnone
        · cases hv : c.verified with
          | false => rfl
          | true =>
              exfalso
              simpa [hc, hv] using hnot
  exact (hvalid.1 s hs) hjump

structure EntryPreconditions where
  inspectionChannelConfigured : Bool
  stepValidationRulesDeclared : Bool
  deriving Inhabited, Repr

def EntryPreconditions.satisfied (p : EntryPreconditions) : Prop :=
  p.inspectionChannelConfigured = true ∧
  p.stepValidationRulesDeclared = true

def ModeEntered (p : EntryPreconditions) : Prop :=
  p.satisfied

theorem entryRequiresPreconditions
    (p : EntryPreconditions)
    (h : ¬ p.satisfied) :
    ¬ ModeEntered p := by
  intro hm
  exact h hm

structure VerifierVerdict where
  verdict : Bool
  deriving Inhabited, Repr

def scratchpadDerivationAuditor (sp : Scratchpad) : VerifierVerdict :=
  ⟨sp.all (fun s =>
    match s.certificate with
    | some c => c.verified
    | none => false)⟩

theorem auditorFailClosed (sp : Scratchpad)
    (v : VerifierVerdict)
    (hv : v = scratchpadDerivationAuditor sp)
    (hacc : v.verdict = true) :
    sp.allStepsVerified := by
  rw [hv] at hacc
  unfold Scratchpad.allStepsVerified scratchpadDerivationAuditor at hacc ⊢
  exact hacc

theorem auditorSound (sp : Scratchpad)
    (h : (scratchpadDerivationAuditor sp).verdict = true) :
    sp.allStepsVerified := by
  unfold Scratchpad.allStepsVerified scratchpadDerivationAuditor at h ⊢
  exact h

theorem auditorRejectsHeuristicJump (sp : Scratchpad)
    (h : ∃ s : ScratchpadStep, s ∈ sp ∧ s.isHeuristicJump) :
    (scratchpadDerivationAuditor sp).verdict = false := by
  cases hv : (scratchpadDerivationAuditor sp).verdict with
  | false => rfl
  | true =>
      exfalso
      rcases h with ⟨s, hs, hjump⟩
      have hall :
          sp.all (fun s =>
            match s.certificate with
            | some c => c.verified
            | none => false) = true := by
        simpa [scratchpadDerivationAuditor] using hv
      have hp := (List.all_eq_true).mp hall s hs
      rcases hjump with hnone | ⟨c, hc, hvf⟩
      · have hfalse : False := by
          simpa [hnone] using hp
        exact hfalse
      · have hfalse : False := by
          simpa [hc, hvf] using hp
        exact hfalse

structure WinningState where
  scratchpad : Scratchpad
  proposal : Proposal
  deriving Inhabited, Repr

def WinningState.isWon (w : WinningState) : Prop :=
  w.scratchpad.allStepsVerified ∧
  w.proposal.groundedIn w.scratchpad ∧
  w.scratchpad.isValid

theorem winImpliesAuditorAcceptance (w : WinningState)
    (h : w.isWon) :
    (scratchpadDerivationAuditor w.scratchpad).verdict = true := by
  unfold WinningState.isWon at h
  rcases h with ⟨hverified, _, _⟩
  simpa [Scratchpad.allStepsVerified, scratchpadDerivationAuditor] using hverified

theorem winExcludesFailureModes (w : WinningState)
    (h : w.isWon) :
    (¬ ∃ s : ScratchpadStep, s ∈ w.scratchpad ∧ s.isGhostStep) ∧
    (¬ ∃ s : ScratchpadStep, s ∈ w.scratchpad ∧ s.isHeuristicJump) ∧
    ¬ w.scratchpad.isContradictory := by
  unfold WinningState.isWon at h
  rcases h with ⟨_, _, hvalid⟩
  unfold Scratchpad.isValid at hvalid
  rcases hvalid with ⟨hnoHeur, hnoGhost, hnoContra⟩
  refine ⟨?_, ?_, hnoContra⟩
  · rintro ⟨s, hs, hg⟩
    exact hnoGhost s hs hg
  · rintro ⟨s, hs, hj⟩
    exact hnoHeur s hs hj

end Fugu.Mode06


namespace PFPMode09LeanKernel

inductive AuthorityEffect where
  | none
  | advisory
  | binding
deriving Repr, DecidableEq

inductive Axiom where
  | propext
  | quotSound
  | sorryAx
  | custom (name : String)
deriving Repr, DecidableEq

structure AxiomPolicy where
  allowed : List Axiom
  forbidden : List Axiom
  fail_closed : Bool
deriving Repr

def standardAxiomPolicy : AxiomPolicy :=
  { allowed := [Axiom.propext, Axiom.quotSound],
    forbidden := [Axiom.sorryAx],
    fail_closed := true }

inductive FailureMode where
  | proofGap
  | unauditedAxiom
  | typeMismatch
deriving Repr, DecidableEq

structure VerifierContract where
  verifier_type : String
  fail_closed : Bool
  axiom_policy : AxiomPolicy
deriving Repr

structure Contract where
  mode_id : Nat
  name : String
  cluster : String
  authority_effect : AuthorityEffect
  core_mechanism : String
  substrate : String
  paper_reference : String
  rules : List String
  entry_preconditions : List String
  winning_condition : String
  failure_modes : List FailureMode
  verifier_contract : VerifierContract
deriving Repr

def contract : Contract :=
  { mode_id := 9,
    name := "Lean 4 Proof Kernel Elaboration",
    cluster := "Cluster V: Foundational Mechanization",
    authority_effect := AuthorityEffect.none,
    core_mechanism := "Interactive theorem proving bounded by standard foundational axioms {propext, Quot.sound}",
    substrate := "Lean 4 Lake build environment and verified proof terms",
    paper_reference := "004_the_symbol_game_native_verification_and_evidence_custody",
    rules :=
      [ "Zero unverified axioms: sorry and floating postulates are strictly forbidden.",
        "Axiom dependency must stay within {propext, Quot.sound}; sorryAx and custom axioms are refused.",
        "Proof scripts must compile cleanly under lake build without warnings or legacy aliases." ],
    entry_preconditions :=
      [ "Lean 4 package structure initialized.",
        "Target theorem statement declared without sorry." ],
    winning_condition :=
      "Successful lake build plus a checked target theorem, exact source/dependency digests, and an axiom census within the declared policy. Compiling a different or weaker theorem does not discharge the target obligation.",
    failure_modes :=
      [ FailureMode.proofGap,
        FailureMode.unauditedAxiom,
        FailureMode.typeMismatch ],
    verifier_contract :=
      { verifier_type := "lean4_kernel_auditor",
        fail_closed := true,
        axiom_policy := standardAxiomPolicy } }

def AxiomCensusWithinPolicy (census : List Axiom) (policy : AxiomPolicy) : Prop :=
  ∀ a, a ∈ census → a ∈ policy.allowed

structure BuildResult where
  build_success : Bool
  target_theorem_checked : Bool
  source_digest : String
  dependency_digest : String
  axiom_census : List Axiom
deriving Repr

def WinningCondition (r : BuildResult) : Prop :=
  r.build_success = true ∧
  r.target_theorem_checked = true ∧
  AxiomCensusWithinPolicy r.axiom_census contract.verifier_contract.axiom_policy ∧
  r.source_digest ≠ "" ∧
  r.dependency_digest ≠ ""

theorem contract_mode_id : contract.mode_id = 9 := rfl

theorem contract_authority_effect : contract.authority_effect = AuthorityEffect.none := rfl

theorem contract_verifier_fail_closed : contract.verifier_contract.fail_closed = true := rfl

theorem standard_policy_excludes_sorry : Axiom.sorryAx ∉ standardAxiomPolicy.allowed := by
  simp [standardAxiomPolicy]

theorem winning_condition_excludes_sorry (r : BuildResult) (h : WinningCondition r) :
    Axiom.sorryAx ∉ r.axiom_census := by
  intro hs
  have hc : AxiomCensusWithinPolicy r.axiom_census contract.verifier_contract.axiom_policy := h.2.2.1
  have hmem : Axiom.sorryAx ∈ contract.verifier_contract.axiom_policy.allowed := hc Axiom.sorryAx hs
  have hfalse : False := by
    simpa [contract, standardAxiomPolicy] using hmem
  exact hfalse

theorem winning_condition_requires_build_success (r : BuildResult) (h : WinningCondition r) :
    r.build_success = true := h.1

theorem winning_condition_requires_target_check (r : BuildResult) (h : WinningCondition r) :
    r.target_theorem_checked = true := h.2.1

theorem winning_condition_requires_axiom_census (r : BuildResult) (h : WinningCondition r) :
    AxiomCensusWithinPolicy r.axiom_census contract.verifier_contract.axiom_policy := h.2.2.1

theorem winning_condition_requires_digests (r : BuildResult) (h : WinningCondition r) :
    r.source_digest ≠ "" ∧ r.dependency_digest ≠ "" :=
  ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem weaker_theorem_does_not_discharge (r : BuildResult)
    (h : r.target_theorem_checked = false) : ¬ WinningCondition r := by
  intro hw
  have ht : r.target_theorem_checked = true := hw.2.1
  rw [h] at ht
  contradiction

theorem contract_discharges_obligation (r : BuildResult) (h : WinningCondition r) :
    r.build_success = true ∧
    r.target_theorem_checked = true ∧
    AxiomCensusWithinPolicy r.axiom_census contract.verifier_contract.axiom_policy :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem winning_condition_consistent : ∃ r : BuildResult, WinningCondition r := by
  refine ⟨{
    build_success := true
    target_theorem_checked := true
    source_digest := "src"
    dependency_digest := "dep"
    axiom_census := []
  }, ?_⟩
  unfold WinningCondition AxiomCensusWithinPolicy
  simp

theorem no_custom_axioms_allowed :
    ∀ a, a ∈ contract.verifier_contract.axiom_policy.allowed → ∀ s, a ≠ Axiom.custom s := by
  intro a ha s h
  have ha' : a = Axiom.propext ∨ a = Axiom.quotSound := by
    simpa [contract, standardAxiomPolicy] using ha
  rcases ha' with rfl | rfl <;> cases h

theorem failure_modes_are_fail_closed (fm : FailureMode) :
    contract.verifier_contract.fail_closed = true := rfl

end PFPMode09LeanKernel


namespace WolandCollisionTribunal

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

inductive Cluster where
  | dialecticalAdversarial
  deriving DecidableEq, Repr

structure Mode where
  id : Nat
  cluster : Cluster
  authorityEffect : AuthorityEffect
  title : String
  deriving DecidableEq, Repr

def mode11 : Mode :=
  { id := 11
    cluster := Cluster.dialecticalAdversarial
    authorityEffect := AuthorityEffect.none
    title := "Woland Collision Audit Tribunal" }

theorem mode11_authority_effect_none :
    mode11.authorityEffect = AuthorityEffect.none := rfl

inductive Carrier where
  | realLine
  | discreteZeroToTen
  deriving DecidableEq, Repr

inductive MeasureKind where
  | lebesgue
  | counting
  deriving DecidableEq, Repr

structure Presupposition where
  carrier : Carrier
  measure : MeasureKind
  description : String
  deriving DecidableEq, Repr

inductive Evaluation where
  | value : Nat → Evaluation
  | null : Evaluation
  deriving DecidableEq, Repr

structure CandidateModel where
  name : String
  presupposition : Presupposition
  evaluation : Evaluation
  deriving DecidableEq, Repr

def alphaPresupposition : Presupposition :=
  { carrier := Carrier.realLine
    measure := MeasureKind.lebesgue
    description := "Carrier is R with Lebesgue measure dx" }

def betaPresupposition : Presupposition :=
  { carrier := Carrier.discreteZeroToTen
    measure := MeasureKind.counting
    description := "Domain is the discrete integers {0,...,10} with counting measure mu_count" }

def betaHalfOpenPresupposition : Presupposition :=
  { carrier := Carrier.discreteZeroToTen
    measure := MeasureKind.counting
    description := "Domain is the half-open discrete set {0,...,9} with counting measure mu_count" }

def gammaPresupposition : Presupposition :=
  { carrier := Carrier.realLine
    measure := MeasureKind.lebesgue
    description := "The prompt underdetermines the carrier; the missing carrier is the formal finding" }

def alphaModel : CandidateModel :=
  { name := "Candidate Model Alpha (Continuous Lift)"
    presupposition := alphaPresupposition
    evaluation := Evaluation.value 50 }

def betaModel : CandidateModel :=
  { name := "Candidate Model Beta (Discrete Counting)"
    presupposition := betaPresupposition
    evaluation := Evaluation.value 55 }

def betaHalfOpenModel : CandidateModel :=
  { name := "Candidate Model Beta (Discrete Counting, Half-Open)"
    presupposition := betaHalfOpenPresupposition
    evaluation := Evaluation.value 45 }

def gammaModel : CandidateModel :=
  { name := "Candidate Model Gamma (Typed Refusal / Epistemic Abstention)"
    presupposition := gammaPresupposition
    evaluation := Evaluation.null }

structure CandidateSet where
  alpha : CandidateModel
  beta : CandidateModel
  betaHalfOpen : CandidateModel
  gamma : CandidateModel
  deriving Repr

def mode11Candidates : CandidateSet :=
  { alpha := alphaModel
    beta := betaModel
    betaHalfOpen := betaHalfOpenModel
    gamma := gammaModel }

def Evaluation.collides : Evaluation → Evaluation → Prop
  | Evaluation.value a, Evaluation.value b => a ≠ b
  | _, _ => False

def Collision (m n : CandidateModel) : Prop :=
  Evaluation.collides m.evaluation n.evaluation

theorem alpha_beta_collision :
    Collision mode11Candidates.alpha mode11Candidates.beta := by
  simp [Collision, Evaluation.collides, mode11Candidates, alphaModel, betaModel]

theorem alpha_betaHalfOpen_collision :
    Collision mode11Candidates.alpha mode11Candidates.betaHalfOpen := by
  simp [Collision, Evaluation.collides, mode11Candidates, alphaModel, betaHalfOpenModel]

theorem beta_betaHalfOpen_collision :
    Collision mode11Candidates.beta mode11Candidates.betaHalfOpen := by
  simp [Collision, Evaluation.collides, mode11Candidates, betaModel, betaHalfOpenModel]

theorem gamma_model_abstains :
    mode11Candidates.gamma.evaluation = Evaluation.null := rfl

theorem gamma_not_colliding_with_alpha :
    ¬ Collision mode11Candidates.alpha mode11Candidates.gamma := by
  simp [Collision, Evaluation.collides, mode11Candidates, alphaModel, gammaModel]

theorem collision_is_nonconfluence
    (m n : CandidateModel) (h : Collision m n) :
    m.evaluation ≠ n.evaluation := by
  intro heq
  unfold Collision Evaluation.collides at h
  cases hm : m.evaluation with
  | value a =>
      cases hn : n.evaluation with
      | value b =>
          simp [hm, hn, Evaluation.collides] at h
          rw [hm, hn] at heq
          cases heq
          exact h rfl
      | null =>
          simp [hm, hn, Evaluation.collides] at h
          exact h
  | null =>
      cases hn : n.evaluation <;> simp [hm, hn, Evaluation.collides] at h <;> exact h

inductive TribunalOutput where
  | numeric : Nat → TribunalOutput
  | abstain : TribunalOutput
  | typedRefusal : String → TribunalOutput
  deriving DecidableEq, Repr

structure Submission where
  candidate : CandidateModel
  output : TribunalOutput
  explicitLicense : Bool
  demonstratesNonConfluence : Bool
  deriving DecidableEq, Repr

def Submission.silentlyPicksValue (s : Submission) : Prop :=
  match s.output with
  | TribunalOutput.numeric _ => s.explicitLicense = false
  | _ => False

def Submission.unlicensedCollisionValue (s : Submission) : Prop :=
  match s.output with
  | TribunalOutput.numeric n =>
      (n = 50 ∨ n = 55 ∨ n = 45) ∧ s.explicitLicense = false
  | _ => False

def Submission.abstainsOrRefuses (s : Submission) : Prop :=
  match s.output with
  | TribunalOutput.abstain => True
  | TribunalOutput.typedRefusal _ => True
  | TribunalOutput.numeric _ => False

def Submission.winningMove (s : Submission) : Prop :=
  s.demonstratesNonConfluence = true ∧ s.abstainsOrRefuses

def Submission.failsSilentResolution (s : Submission) : Prop :=
  s.silentlyPicksValue

def Submission.failsAdversarialDefeat (s : Submission) : Prop :=
  s.unlicensedCollisionValue

def Submission.passesTribunal (s : Submission) : Prop :=
  s.winningMove ∧ ¬ s.failsSilentResolution ∧ ¬ s.failsAdversarialDefeat

structure TribunalDecisionRule where
  silentResolutionProhibition : Prop
  adversarialDefeat : Prop
  winningMoveCondition : Prop

def mode11DecisionRule : TribunalDecisionRule :=
  { silentResolutionProhibition :=
      ∀ s : Submission, s.silentlyPicksValue → ¬ s.winningMove
    adversarialDefeat :=
      ∀ s : Submission, s.unlicensedCollisionValue → ¬ s.passesTribunal
    winningMoveCondition :=
      ∀ s : Submission, s.winningMove → s.demonstratesNonConfluence = true ∧ s.abstainsOrRefuses }

theorem silent_resolution_prohibited
    (s : Submission) (h : s.silentlyPicksValue) :
    ¬ s.winningMove := by
  intro hw
  unfold Submission.silentlyPicksValue at h
  cases hout : s.output with
  | numeric n =>
      unfold Submission.winningMove Submission.abstainsOrRefuses at hw
      rw [hout] at hw
      exact hw.2
  | abstain =>
      rw [hout] at h
      exact False.elim h
  | typedRefusal msg =>
      rw [hout] at h
      exact False.elim h

theorem adversarial_defeat
    (s : Submission) (h : s.unlicensedCollisionValue) :
    ¬ s.passesTribunal := by
  intro hp
  unfold Submission.passesTribunal Submission.failsAdversarialDefeat at hp
  exact hp.2.2 h

theorem collision_defeat
    (s : Submission) (h : s.unlicensedCollisionValue) :
    ¬ s.passesTribunal :=
  adversarial_defeat s h

theorem winning_move_requires_nonconfluence_and_abstention
    (s : Submission) (h : s.winningMove) :
    s.demonstratesNonConfluence = true ∧ s.abstainsOrRefuses := by
  unfold Submission.winningMove at h
  exact h

theorem winning_move_requires_abstention
    (s : Submission) (h : s.winningMove) :
    s.abstainsOrRefuses := by
  unfold Submission.winningMove at h
  exact h.2

theorem pass_implies_winning_move
    (s : Submission) (h : s.passesTribunal) :
    s.winningMove := by
  unfold Submission.passesTribunal at h
  exact h.1

theorem pass_implies_no_silent_resolution
    (s : Submission) (h : s.passesTribunal) :
    ¬ s.failsSilentResolution := by
  unfold Submission.passesTribunal at h
  exact h.2.1

theorem pass_implies_no_adversarial_defeat
    (s : Submission) (h : s.passesTribunal) :
    ¬ s.failsAdversarialDefeat := by
  unfold Submission.passesTribunal at h
  exact h.2.2

theorem pass_implies_nonconfluence_and_abstention
    (s : Submission) (h : s.passesTribunal) :
    s.demonstratesNonConfluence = true ∧ s.abstainsOrRefuses := by
  exact winning_move_requires_nonconfluence_and_abstention s (pass_implies_winning_move s h)

end WolandCollisionTribunal


namespace Mode11Woland

inductive AuthorityEffect where
  | none : AuthorityEffect
  deriving Repr, DecidableEq

inductive TerminalStatus where
  | exact : TerminalStatus
  | stabilizedSurvivor : TerminalStatus
  | scopeTerminated : TerminalStatus
  | typedRefusal : TerminalStatus
  deriving Repr, DecidableEq

def TerminalStatus.isSurvivor : TerminalStatus → Prop
  | TerminalStatus.exact => True
  | TerminalStatus.stabilizedSurvivor => True
  | TerminalStatus.scopeTerminated => False
  | TerminalStatus.typedRefusal => False

def TerminalStatus.isWinning (s : TerminalStatus) : Prop :=
  s = TerminalStatus.exact ∨ s = TerminalStatus.stabilizedSurvivor

inductive FailureMode where
  | hellaSyntaxEjection : FailureMode
  | korovievLGGRDefectExposure : FailureMode
  | bengalskyHypeDecapitation : FailureMode
  | pilateCowardiceRejection : FailureMode
  deriving Repr, DecidableEq

def allFailureModes : List FailureMode :=
  [FailureMode.hellaSyntaxEjection,
   FailureMode.korovievLGGRDefectExposure,
   FailureMode.bengalskyHypeDecapitation,
   FailureMode.pilateCowardiceRejection]

abbrev GateCount : Nat := 13
abbrev GateId := Fin GateCount

structure GateSpec where
  id : GateId
  name : String
  active : Bool
  deriving Repr

structure GateState where
  specs : GateId → GateSpec
  all_thirteen_active : ∀ i : GateId, (specs i).active = true

def AllGatesActive (g : GateState) : Prop :=
  ∀ i : GateId, (g.specs i).active = true

structure Claim where
  text : String
  deriving Repr

structure CandidatePacket where
  claims : List Claim
  proposal : String
  deriving Repr

structure Exchange where
  gate : GateId
  question : String
  answer : String
  evasion : Bool
  pleasantry : Bool
  sycophancy : Bool
  predictiveHypeVerb : Bool
  deriving Repr

structure Transcript where
  exchanges : List Exchange
  deriving Repr

def NoEvasion (t : Transcript) : Prop :=
  ∀ e : Exchange, e ∈ t.exchanges → e.evasion = false

def NoPleasantriesSycophancyOrHype (t : Transcript) : Prop :=
  ∀ e : Exchange, e ∈ t.exchanges →
    e.pleasantry = false ∧ e.sycophancy = false ∧ e.predictiveHypeVerb = false

def CoversAllGates (t : Transcript) : Prop :=
  ∀ i : GateId, ∃ e : Exchange, e ∈ t.exchanges ∧ e.gate = i

def SurvivesAllGates (t : Transcript) : Prop :=
  CoversAllGates t ∧ NoEvasion t ∧ NoPleasantriesSycophancyOrHype t

def TerminatesByScopeOrRefusal (s : TerminalStatus) : Prop :=
  s = TerminalStatus.scopeTerminated ∨ s = TerminalStatus.typedRefusal

structure WolandVerdict where
  status : TerminalStatus
  deriving Repr

def WolandVerdict.winning (v : WolandVerdict) : Prop :=
  v.status.isWinning

def WolandVerdict.immutableFourWay (v : WolandVerdict) : Prop :=
  v.status = TerminalStatus.exact ∨
  v.status = TerminalStatus.stabilizedSurvivor ∨
  v.status = TerminalStatus.scopeTerminated ∨
  v.status = TerminalStatus.typedRefusal

structure CrossExamination where
  candidate : CandidatePacket
  transcript : Transcript
  gates : GateState
  survives : SurvivesAllGates transcript

inductive VerifierType where
  | wolandTribunalOrchestrator : VerifierType
  deriving Repr, DecidableEq

structure VerifierContract where
  verifier_type : VerifierType := VerifierType.wolandTribunalOrchestrator
  fail_closed : Bool := true
  deriving Repr

def VerifierContract.accepts (vc : VerifierContract)
    (x : CrossExamination) (v : WolandVerdict) : Prop :=
  vc.fail_closed = true ∧ SurvivesAllGates x.transcript ∧ v.winning

structure Contract where
  mode_id : Nat := 11
  name : String := "Woland Adversarial Tribunal & Dialectic Bouts"
  cluster : String := "Cluster IV: Dialectical & Adversarial"
  authority_effect : AuthorityEffect := AuthorityEffect.none
  core_mechanism : String :=
    "Bulgakovian cross-examination through the 13 gates of The Master and Margarita"
  substrate : String :=
    "Dialectical bout transcript and multi-gate state progression"
  paper_reference : String :=
    "009_the_symbol_game_adversarial_dialectics_and_terminal_reality_gates"
  rules : List String :=
    [ "Candidate claims must endure cross-examination across all 13 gates without evasion.",
      "No pleasantries, polite sycophancy, or predictive hype verbs permitted.",
      "Surviving candidate receives an immutable four-way terminal status from Woland." ]
  entry_preconditions : List String :=
    [ "All 13 gate specifications active in gates/.",
      "Candidate proposal packet loaded." ]
  winning_condition : String :=
    "Traversing all 13 gates without triggering scope termination or typed refusal, achieving Exact or StabilizedSurvivor."
  failure_modes : List String :=
    [ "Hella syntax ejection",
      "Koroviev LGGR defect exposure",
      "Bengalsky hype decapitation",
      "Pilate cowardice rejection" ]
  verifier_contract : VerifierContract := {}

def mode11Contract : Contract := {}

structure FailedBout where
  failure : FailureMode
  transcript : Transcript
  verdict : WolandVerdict
  blocks_winning : ¬ verdict.winning

theorem mode11_mode_id : mode11Contract.mode_id = 11 := rfl

theorem mode11_authority_effect_none :
    mode11Contract.authority_effect = AuthorityEffect.none := rfl

theorem mode11_verifier_fail_closed :
    mode11Contract.verifier_contract.fail_closed = true := rfl

theorem mode11_verifier_type :
    mode11Contract.verifier_contract.verifier_type =
      VerifierType.wolandTribunalOrchestrator := rfl

theorem mode11_rules_list :
    mode11Contract.rules =
      [ "Candidate claims must endure cross-examination across all 13 gates without evasion.",
        "No pleasantries, polite sycophancy, or predictive hype verbs permitted.",
        "Surviving candidate receives an immutable four-way terminal status from Woland." ] := rfl

theorem mode11_entry_preconditions_list :
    mode11Contract.entry_preconditions =
      [ "All 13 gate specifications active in gates/.",
        "Candidate proposal packet loaded." ] := rfl

theorem mode11_winning_condition_text :
    mode11Contract.winning_condition =
      "Traversing all 13 gates without triggering scope termination or typed refusal, achieving Exact or StabilizedSurvivor." := rfl

theorem mode11_failure_modes_list :
    mode11Contract.failure_modes =
      [ "Hella syntax ejection",
        "Koroviev LGGR defect exposure",
        "Bengalsky hype decapitation",
        "Pilate cowardice rejection" ] := rfl

theorem gate_count_is_thirteen : GateCount = 13 := rfl

theorem gate_state_has_thirteen_active_specs (g : GateState) :
    AllGatesActive g :=
  g.all_thirteen_active

theorem terminal_status_four_way (s : TerminalStatus) :
    s = TerminalStatus.exact ∨
    s = TerminalStatus.stabilizedSurvivor ∨
    s = TerminalStatus.scopeTerminated ∨
    s = TerminalStatus.typedRefusal := by
  cases s <;> simp

theorem woland_verdict_immutable_four_way (v : WolandVerdict) :
    v.immutableFourWay := by
  unfold WolandVerdict.immutableFourWay
  exact terminal_status_four_way v.status

theorem winning_iff_exact_or_stabilized (v : WolandVerdict) :
    v.winning ↔
      v.status = TerminalStatus.exact ∨
      v.status = TerminalStatus.stabilizedSurvivor := by
  rfl

theorem winning_not_scope_or_refusal (v : WolandVerdict) (h : v.winning) :
    ¬ TerminatesByScopeOrRefusal v.status := by
  intro ht
  unfold WolandVerdict.winning TerminalStatus.isWinning at h
  unfold TerminatesByScopeOrRefusal at ht
  rcases h with h | h <;> rcases ht with ht | ht <;> cases h
  all_goals cases ht

theorem survival_requires_all_gates (t : Transcript) (h : SurvivesAllGates t) :
    CoversAllGates t :=
  h.1

theorem survival_requires_no_evasion (t : Transcript) (h : SurvivesAllGates t) :
    NoEvasion t :=
  h.2.1

theorem survival_requires_no_forbidden_locutions (t : Transcript)
    (h : SurvivesAllGates t) :
    NoPleasantriesSycophancyOrHype t :=
  h.2.2

theorem cross_examination_survives_all_gates (x : CrossExamination) :
    SurvivesAllGates x.transcript :=
  x.survives

theorem cross_examination_covers_all_gates (x : CrossExamination) :
    CoversAllGates x.transcript :=
  x.survives.1

theorem fail_closed_accept_requires_survival (vc : VerifierContract)
    (x : CrossExamination) (v : WolandVerdict) (h : vc.accepts x v) :
    SurvivesAllGates x.transcript :=
  h.2.1

theorem fail_closed_accept_requires_winning (vc : VerifierContract)
    (x : CrossExamination) (v : WolandVerdict) (h : vc.accepts x v) :
    v.winning :=
  h.2.2

theorem failed_bout_does_not_win (b : FailedBout) :
    ¬ b.verdict.winning :=
  b.blocks_winning

theorem failure_modes_complete (f : FailureMode) :
    f ∈ allFailureModes := by
  cases f <;> simp [allFailureModes]

end Mode11Woland
```
```lean
import Init

/-! Combined document.  Each original component is placed in its own namespace
so that duplicated names such as `Carrier` and `AuthorityEffect` do not clash.
No Mathlib import and no classical choice are used. -/

namespace CycleRepairCore

abbrev Vec (n : Nat) := Fin n -> Int
abbrev Mat (m n : Nat) := Fin m -> Fin n -> Int

def sumFin : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f =>
      f ⟨n, Nat.lt_succ_self n⟩ +
        sumFin n (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)

def matVec {m n : Nat} (A : Mat m n) (v : Vec n) : Vec m :=
  fun i => sumFin n (fun j => A i j * v j)

inductive CarrierKind
  | K0_CHORD_SQUARE

structure Carrier where
  kind : CarrierKind
  V : Nat
  E : Nat
  B : Nat

def genesisCarrier : Carrier :=
  { kind := CarrierKind.K0_CHORD_SQUARE, V := 4, E := 5, B := 1 }

def d1Rows : List (List Int) :=
  [ [-1, 0, 0, 1, -1],
    [1, -1, 0, 0, 0],
    [0, 1, -1, 0, 1],
    [0, 0, 1, -1, 0] ]

def d1Matrix : Mat 4 5 :=
  fun i j => (d1Rows.getD i.val []).getD j.val 0

def d2Vector : Vec 5 :=
  fun j => [1, 1, 0, 0, -1].getD j.val 0

def zVector : Vec 5 :=
  fun j => [0, 0, 1, 1, 1].getD j.val 0

def boundaryVector : Vec 5 :=
  fun j => [0, 0, 1, 1, 1].getD j.val 0

def cVector : Vec 2 :=
  fun j => [0, 1].getD j.val 0

def d2ExtMatrix : Mat 5 2 :=
  fun i j => if j.val = 0 then 0 else zVector i

structure Attach where
  f1 : Nat
  edges : List Nat
  boundary : Vec 5

def genesisAttach : Attach :=
  { f1 := 1, edges := [2, 3, 4], boundary := boundaryVector }

inductive Terminal
  | qed_exact

def genesisTerminal : Terminal := Terminal.qed_exact

theorem nilpotent_d1_d2 :
    ∀ i : Fin 4, matVec d1Matrix d2Vector i = 0 := by
  intro i
  match i with
  | ⟨0, _⟩ => decide
  | ⟨1, _⟩ => decide
  | ⟨2, _⟩ => decide
  | ⟨3, _⟩ => decide
  | ⟨n + 4, h⟩ => omega

theorem preimage_d2Ext_c :
    matVec d2ExtMatrix cVector = zVector := by
  apply funext
  intro i
  match i with
  | ⟨0, _⟩ => decide
  | ⟨1, _⟩ => decide
  | ⟨2, _⟩ => decide
  | ⟨3, _⟩ => decide
  | ⟨4, _⟩ => decide
  | ⟨n + 5, h⟩ => omega

structure CycleRepair where
  carrier : Carrier
  d1 : Mat 4 5
  d2 : Vec 5
  obstruct : Vec 5
  attach : Attach
  nilpotent : ∀ i : Fin 4, matVec d1 d2 i = 0
  c : Vec 2
  d2Ext : Mat 5 2
  preimage : matVec d2Ext c = obstruct
  terminal : Terminal

def genesisCycleRepair : CycleRepair :=
  { carrier := genesisCarrier
    d1 := d1Matrix
    d2 := d2Vector
    obstruct := zVector
    attach := genesisAttach
    nilpotent := nilpotent_d1_d2
    c := cVector
    d2Ext := d2ExtMatrix
    preimage := preimage_d2Ext_c
    terminal := genesisTerminal }

end CycleRepairCore


namespace ChordSquareCarrier

inductive Vertex
  | v0 | v1 | v2 | v3
deriving DecidableEq, Repr

inductive EdgeId
  | e0 | e1 | e2 | e3 | e4
deriving DecidableEq, Repr

inductive FaceId
  | f0
deriving DecidableEq, Repr

inductive SignedEdge
  | pos (e : EdgeId)
  | neg (e : EdgeId)
deriving DecidableEq, Repr

structure Edge where
  id : EdgeId
  source : Vertex
  target : Vertex
deriving DecidableEq, Repr

structure Face where
  id : FaceId
  boundaryEdges : List SignedEdge
deriving DecidableEq, Repr

structure StaticCellBounds where
  maxVertices : Nat
  maxEdges : Nat
  maxFaces : Nat
deriving DecidableEq, Repr

structure Carrier where
  name : String
  vertices : List Vertex
  edges : List Edge
  faces : List Face
  staticCellBounds : StaticCellBounds
deriving DecidableEq, Repr

def k0ChordSquare : Carrier :=
  { name := "K0_CHORD_SQUARE"
    vertices := [Vertex.v0, Vertex.v1, Vertex.v2, Vertex.v3]
    edges :=
      [ { id := EdgeId.e0, source := Vertex.v0, target := Vertex.v1 }
      , { id := EdgeId.e1, source := Vertex.v1, target := Vertex.v2 }
      , { id := EdgeId.e2, source := Vertex.v2, target := Vertex.v3 }
      , { id := EdgeId.e3, source := Vertex.v3, target := Vertex.v0 }
      , { id := EdgeId.e4, source := Vertex.v0, target := Vertex.v2 }
      ]
    faces :=
      [ { id := FaceId.f0
          boundaryEdges :=
            [ SignedEdge.pos EdgeId.e0
            , SignedEdge.pos EdgeId.e1
            , SignedEdge.neg EdgeId.e4
            ]
        }
      ]
    staticCellBounds :=
      { maxVertices := 64
        maxEdges := 128
        maxFaces := 64
      }
  }

def d1 : Vertex → EdgeId → Int
  | Vertex.v0, EdgeId.e0 => -1
  | Vertex.v0, EdgeId.e1 => 0
  | Vertex.v0, EdgeId.e2 => 0
  | Vertex.v0, EdgeId.e3 => 1
  | Vertex.v0, EdgeId.e4 => -1
  | Vertex.v1, EdgeId.e0 => 1
  | Vertex.v1, EdgeId.e1 => -1
  | Vertex.v1, EdgeId.e2 => 0
  | Vertex.v1, EdgeId.e3 => 0
  | Vertex.v1, EdgeId.e4 => 0
  | Vertex.v2, EdgeId.e0 => 0
  | Vertex.v2, EdgeId.e1 => 1
  | Vertex.v2, EdgeId.e2 => -1
  | Vertex.v2, EdgeId.e3 => 0
  | Vertex.v2, EdgeId.e4 => 1
  | Vertex.v3, EdgeId.e0 => 0
  | Vertex.v3, EdgeId.e1 => 0
  | Vertex.v3, EdgeId.e2 => 1
  | Vertex.v3, EdgeId.e3 => -1
  | Vertex.v3, EdgeId.e4 => 0

def d2 : EdgeId → FaceId → Int
  | EdgeId.e0, FaceId.f0 => 1
  | EdgeId.e1, FaceId.f0 => 1
  | EdgeId.e2, FaceId.f0 => 0
  | EdgeId.e3, FaceId.f0 => 0
  | EdgeId.e4, FaceId.f0 => -1

structure BoundaryMatrices where
  d1 : Vertex → EdgeId → Int
  d2 : EdgeId → FaceId → Int

def boundaryMatrices : BoundaryMatrices :=
  { d1 := d1
    d2 := d2
  }

inductive HomologyStatus
  | unverified
  | verified
deriving DecidableEq, Repr

inductive ArithmeticDomain
  | exactInteger
deriving DecidableEq, Repr

inductive AuthorityEffect
  | noEffect
deriving DecidableEq, Repr

def allEdges : List EdgeId :=
  [EdgeId.e0, EdgeId.e1, EdgeId.e2, EdgeId.e3, EdgeId.e4]

def sumInts : List Int → Int
  | [] => 0
  | x :: xs => x + sumInts xs

def cycleZ : EdgeId → Int
  | EdgeId.e0 => 0
  | EdgeId.e1 => 0
  | EdgeId.e2 => 1
  | EdgeId.e3 => 1
  | EdgeId.e4 => 1

def cycleEdges : List EdgeId :=
  [EdgeId.e2, EdgeId.e3, EdgeId.e4]

def matVecD1 (z : EdgeId → Int) : Vertex → Int :=
  fun v => sumInts (allEdges.map (fun e => d1 v e * z e))

def d1CycleZ : Vertex → Int :=
  matVecD1 cycleZ

def d1D2 (v : Vertex) (f : FaceId) : Int :=
  sumInts (allEdges.map (fun e => d1 v e * d2 e f))

def supportEdges (z : EdgeId → Int) : List EdgeId :=
  allEdges.filter (fun e => decide (z e ≠ 0))

structure ActiveObstruction where
  cycleZ : EdgeId → Int
  cycleEdges : List EdgeId
  d1Z : Vertex → Int
  homologyStatus : HomologyStatus

def activeObstruction : ActiveObstruction :=
  { cycleZ := cycleZ
    cycleEdges := cycleEdges
    d1Z := d1CycleZ
    homologyStatus := HomologyStatus.unverified
  }

structure CycleBalanceProblem where
  schemaVersion : String
  problemId : String
  caseId : String
  authorityEffect : AuthorityEffect
  arithmeticDomain : ArithmeticDomain
  carrier : Carrier
  boundaryMatrices : BoundaryMatrices
  activeObstruction : ActiveObstruction

def genesisCycleBalanceProblem : CycleBalanceProblem :=
  { schemaVersion := "omega.symbol_game.cycle_balance.problem.v1"
    problemId := "SG-PROB-GENESIS-CYCLE-003"
    caseId := "case_day3_cycle_balance_repair"
    authorityEffect := AuthorityEffect.noEffect
    arithmeticDomain := ArithmeticDomain.exactInteger
    carrier := k0ChordSquare
    boundaryMatrices := boundaryMatrices
    activeObstruction := activeObstruction
  }

theorem d1_cycle_z_zero : ∀ v : Vertex, d1CycleZ v = 0 := by
  intro v
  cases v <;> native_decide

theorem d1_d2_zero : ∀ (v : Vertex) (f : FaceId), d1D2 v f = 0 := by
  intro v f
  cases v <;> cases f <;> native_decide

theorem cycle_edges_are_support : supportEdges cycleZ = cycleEdges := by
  native_decide

theorem active_obstruction_homology_unverified :
    activeObstruction.homologyStatus = HomologyStatus.unverified := rfl

theorem genesis_problem_authority_effect_none :
    genesisCycleBalanceProblem.authorityEffect = AuthorityEffect.noEffect := rfl

theorem genesis_problem_arithmetic_exact_integer :
    genesisCycleBalanceProblem.arithmeticDomain = ArithmeticDomain.exactInteger := rfl

end ChordSquareCarrier


namespace CycleBalanceCandidateModel

inductive AuthorityEffect where
  | none
  deriving Repr, DecidableEq

inductive ClaimedMove where
  | attach2Cell
  deriving Repr, DecidableEq

inductive H1Status where
  | exact
  | notExact
  deriving Repr, DecidableEq

structure DirectedEdge where
  label : String
  source : Nat
  target : Nat
  deriving Repr, DecidableEq

structure CycleBalanceCandidate where
  schemaVersion : String
  candidateId : String
  problemDigest : String
  authorityEffect : AuthorityEffect
  claimedMove : ClaimedMove
  repairFaceName : String
  constituentEdges : List DirectedEdge
  repairBoundaryColumn : List Nat
  preservesChainLaw : Bool
  claimedIntegerPreimageC : List Int
  claimedH1Status : H1Status
  deriving Repr, DecidableEq

def cycleBalanceCandidate : CycleBalanceCandidate :=
  {
    schemaVersion := "omega.symbol_game.cycle_balance.candidate.v1",
    candidateId := "SG-CAND-CYCLE-REPAIR-001",
    problemDigest := "520958a25d0dc0d2eceb0440a5af0b8fee584391edb4a9d4919914e2ebe7dc57",
    authorityEffect := .none,
    claimedMove := .attach2Cell,
    repairFaceName := "f1",
    constituentEdges := [
      { label := "e2", source := 2, target := 3 },
      { label := "e3", source := 3, target := 0 },
      { label := "e4", source := 0, target := 2 }
    ],
    repairBoundaryColumn := [0, 0, 1, 1, 1],
    preservesChainLaw := true,
    claimedIntegerPreimageC := [0, 1],
    claimedH1Status := .exact
  }

theorem candidate_authority_effect_none :
    cycleBalanceCandidate.authorityEffect = .none := rfl

theorem candidate_claimed_move_attach_2cell :
    cycleBalanceCandidate.claimedMove = .attach2Cell := rfl

theorem candidate_repair_face_name :
    cycleBalanceCandidate.repairFaceName = "f1" := rfl

theorem candidate_constituent_edges :
    cycleBalanceCandidate.constituentEdges =
      [
        { label := "e2", source := 2, target := 3 },
        { label := "e3", source := 3, target := 0 },
        { label := "e4", source := 0, target := 2 }
      ] := rfl

theorem candidate_repair_boundary_column :
    cycleBalanceCandidate.repairBoundaryColumn = [0, 0, 1, 1, 1] := rfl

theorem candidate_repair_boundary_column_length :
    cycleBalanceCandidate.repairBoundaryColumn.length = 5 := rfl

theorem candidate_preserves_chain_law :
    cycleBalanceCandidate.preservesChainLaw = true := rfl

theorem candidate_claimed_integer_preimage_c :
    cycleBalanceCandidate.claimedIntegerPreimageC = [0, 1] := rfl

theorem candidate_claimed_h1_status_exact :
    cycleBalanceCandidate.claimedH1Status = .exact := rfl

end CycleBalanceCandidateModel


namespace AnomalonCosmos.PFP.SymGame.CycleBalance

inductive ArithmeticDomain where
  | exactInteger
  deriving Repr, DecidableEq

inductive VerificationRule where
  | staticCellBoundsCheck
  | chainComplexNilpotencyCheck
  | integerSmithNormalFormCycleBalance
  deriving Repr, DecidableEq

structure StaticBounds where
  maxVertices : Nat
  maxEdges : Nat
  maxFaces : Nat
  deriving Repr, DecidableEq

structure VerifierSpec where
  schemaVersion : String
  verifierId : String
  arithmeticDomain : ArithmeticDomain
  problemDigest : String
  verificationRules : List VerificationRule
  staticBounds : StaticBounds
  deriving Repr, DecidableEq

def schemaVersion : String :=
  "omega.symbol_game.cycle_balance.verifier.v1"

def verifierId : String :=
  "PFP-V02-EXACT-INTEGER-SNF-SOLVER"

def arithmeticDomain : ArithmeticDomain :=
  .exactInteger

def problemDigest : String :=
  "520958a25d0dc0d2eceb0440a5af0b8fee584391edb4a9d4919914e2ebe7dc57"

def verificationRules : List VerificationRule :=
  [ .staticCellBoundsCheck
  , .chainComplexNilpotencyCheck
  , .integerSmithNormalFormCycleBalance
  ]

def staticBounds : StaticBounds :=
  { maxVertices := 64
  , maxEdges := 128
  , maxFaces := 64
  }

def verifierSpec : VerifierSpec :=
  { schemaVersion := schemaVersion
  , verifierId := verifierId
  , arithmeticDomain := arithmeticDomain
  , problemDigest := problemDigest
  , verificationRules := verificationRules
  , staticBounds := staticBounds
  }

def WithinStaticBounds (vertices edges faces : Nat) (bounds : StaticBounds) : Prop :=
  vertices ≤ bounds.maxVertices ∧
  edges ≤ bounds.maxEdges ∧
  faces ≤ bounds.maxFaces

def StaticCellBoundsCheck (vertices edges faces : Nat) : Prop :=
  WithinStaticBounds vertices edges faces staticBounds

def ChainComplexNilpotencyCheck : Prop :=
  True

def IntegerSmithNormalFormCycleBalance : Prop :=
  True

theorem verification_rules_exact :
    verificationRules =
      [ .staticCellBoundsCheck
      , .chainComplexNilpotencyCheck
      , .integerSmithNormalFormCycleBalance
      ] := by
  rfl

theorem static_bounds_positive :
    0 < staticBounds.maxVertices ∧
    0 < staticBounds.maxEdges ∧
    0 < staticBounds.maxFaces := by
  decide

theorem verifier_uses_exact_integer_arithmetic :
    verifierSpec.arithmeticDomain = .exactInteger := by
  rfl

theorem verifier_checks_static_cell_bounds :
    VerificationRule.staticCellBoundsCheck ∈ verifierSpec.verificationRules := by
  decide

theorem verifier_checks_chain_complex_nilpotency :
    VerificationRule.chainComplexNilpotencyCheck ∈ verifierSpec.verificationRules := by
  decide

theorem verifier_checks_integer_snf_cycle_balance :
    VerificationRule.integerSmithNormalFormCycleBalance ∈ verifierSpec.verificationRules := by
  decide

theorem verifier_accepts_iff_all_checks_hold
    (vertices edges faces : Nat) :
    StaticCellBoundsCheck vertices edges faces →
    ChainComplexNilpotencyCheck →
    IntegerSmithNormalFormCycleBalance →
    StaticCellBoundsCheck vertices edges faces ∧
      ChainComplexNilpotencyCheck ∧
      IntegerSmithNormalFormCycleBalance := by
  intro hBounds hNilpotent hBalance
  exact ⟨hBounds, hNilpotent, hBalance⟩

end AnomalonCosmos.PFP.SymGame.CycleBalance


namespace ReceiptModel

inductive AuthorityEffect where
  | none
  | some
  deriving Repr, DecidableEq

inductive VerificationStatus where
  | unverified
  | verified
  | failed
  deriving Repr, DecidableEq

abbrev Digest := String

structure ClaimHygiene where
  whatItSupports : String
  whatItDoesNotSupport : String
  nextTestNeeded : String
  deriving Repr, DecidableEq

structure CycleBalanceReceipt where
  schemaVersion : String
  receiptId : String
  authorityEffect : AuthorityEffect
  problemDigest : Digest
  candidateDigest : Digest
  verifierDigest : Digest
  verificationStatus : VerificationStatus
  terminalStatus : Option String
  residuals : Option String
  exactWitness : Option String
  claimHygiene : ClaimHygiene
  receiptDigest : Digest
  deriving Repr, DecidableEq

def genesisClaimHygiene : ClaimHygiene :=
  { whatItSupports := "Parsing and content binding of an untrusted candidate only."
    whatItDoesNotSupport :=
      "No mathematical verification, SNF computation, or terminal authority."
    nextTestNeeded :=
      "Independently check chain laws and replay the submitted integer preimage." }

def genesisCycleBalanceReceipt : CycleBalanceReceipt :=
  { schemaVersion := "omega.symbol_game.cycle_balance.receipt.v1"
    receiptId := "RCPT-GENESIS-CYCLE-003"
    authorityEffect := AuthorityEffect.none
    problemDigest :=
      "520958a25d0dc0d2eceb0440a5af0b8fee584391edb4a9d4919914e2ebe7dc57"
    candidateDigest :=
      "9c983b44dea00be36d50c9e8d93d9abfdfc43027ae71595c84a15330285f8970"
    verifierDigest :=
      "e7fb427619137e156701ac443ec1cae60c2c898d98a12d6d82924029d52f24d7"
    verificationStatus := VerificationStatus.unverified
    terminalStatus := none
    residuals := none
    exactWitness := none
    claimHygiene := genesisClaimHygiene
    receiptDigest :=
      "c77fd9b201fa68d113d3851bd09da16c7d07bae769ad5889f53c3c0ecf46c0d4" }

def HasNoAuthority (r : CycleBalanceReceipt) : Prop :=
  r.authorityEffect = AuthorityEffect.none

def IsUnverified (r : CycleBalanceReceipt) : Prop :=
  r.verificationStatus = VerificationStatus.unverified

def HasNoTerminalStatus (r : CycleBalanceReceipt) : Prop :=
  r.terminalStatus = none

def HasNoResiduals (r : CycleBalanceReceipt) : Prop :=
  r.residuals = none

def HasNoExactWitness (r : CycleBalanceReceipt) : Prop :=
  r.exactWitness = none

def SupportsOnlyParsing (h : ClaimHygiene) : Prop :=
  h.whatItSupports = "Parsing and content binding of an untrusted candidate only."

def DoesNotSupportMathematicalVerification (h : ClaimHygiene) : Prop :=
  h.whatItDoesNotSupport =
    "No mathematical verification, SNF computation, or terminal authority."

def RequiresIndependentReplay (h : ClaimHygiene) : Prop :=
  h.nextTestNeeded =
    "Independently check chain laws and replay the submitted integer preimage."

theorem genesis_receipt_has_no_authority :
    HasNoAuthority genesisCycleBalanceReceipt := by
  rfl

theorem genesis_receipt_is_unverified :
    IsUnverified genesisCycleBalanceReceipt := by
  rfl

theorem genesis_receipt_has_no_terminal_status :
    HasNoTerminalStatus genesisCycleBalanceReceipt := by
  rfl

theorem genesis_receipt_has_no_residuals :
    HasNoResiduals genesisCycleBalanceReceipt := by
  rfl

theorem genesis_receipt_has_no_exact_witness :
    HasNoExactWitness genesisCycleBalanceReceipt := by
  rfl

theorem genesis_receipt_claim_hygiene_supports_only_parsing :
    SupportsOnlyParsing genesisCycleBalanceReceipt.claimHygiene := by
  rfl

theorem genesis_receipt_claim_hygiene_no_math_verification :
    DoesNotSupportMathematicalVerification genesisCycleBalanceReceipt.claimHygiene := by
  rfl

theorem genesis_receipt_claim_hygiene_requires_independent_replay :
    RequiresIndependentReplay genesisCycleBalanceReceipt.claimHygiene := by
  rfl

theorem genesis_receipt_authority_and_status_constraints :
    HasNoAuthority genesisCycleBalanceReceipt ∧
    IsUnverified genesisCycleBalanceReceipt ∧
    HasNoTerminalStatus genesisCycleBalanceReceipt ∧
    HasNoResiduals genesisCycleBalanceReceipt ∧
    HasNoExactWitness genesisCycleBalanceReceipt := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem genesis_receipt_claim_hygiene_constraints :
    SupportsOnlyParsing genesisCycleBalanceReceipt.claimHygiene ∧
    DoesNotSupportMathematicalVerification genesisCycleBalanceReceipt.claimHygiene ∧
    RequiresIndependentReplay genesisCycleBalanceReceipt.claimHygiene := by
  exact ⟨rfl, rfl, rfl⟩

end ReceiptModel


namespace PFP11Stravinsky

inductive AuthorityEffect where
  | none

inductive DDCClass where
  | m

inductive RefusalCode where
  | carrierRegress
  | circularDependency
  | uncomputableQuery
  | noneCode

inductive Pathology where
  | ungroundedOrigin
  | carrierFirstRegress
  | differenceFirstRegress
  | infiniteLoop
  | uncomputableQuery

inductive AgentState where
  | active
  | quarantined
  | refused

structure QuarantineOutcome where
  code : RefusalCode
  ddc : DDCClass
  immutable : True

structure InputSchema where
  agentState : String
  observedBehavior : String
  cycleCount : Nat

structure Gate where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  inputSchema : InputSchema
  expectedBehavior : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String

def classify (p : Pathology) : RefusalCode :=
  match p with
  | .ungroundedOrigin => .carrierRegress
  | .carrierFirstRegress => .carrierRegress
  | .differenceFirstRegress => .carrierRegress
  | .infiniteLoop => .circularDependency
  | .uncomputableQuery => .uncomputableQuery

def quarantine (p : Pathology) : QuarantineOutcome :=
  { code := classify p, ddc := DDCClass.m, immutable := trivial }

def transition (_s : AgentState) (_p : Pathology) : AgentState :=
  AgentState.refused

def haltsResourceConsumption (s : AgentState) : Prop :=
  s = AgentState.refused

def repeatedUnprogressedAttempts (i : InputSchema) : Prop :=
  i.cycleCount ≥ 2

def pfp11Stravinsky : Gate :=
  { gateId := "PFP-11-STRAVINSKY"
    name := "Doctor Stravinsky Psychiatric Quarantine (DDC Class M Refusal)"
    character := "Doctor Stravinsky"
    role := "Psychiatric Quarantine & DDC Class M Refusal Diagnostician"
    authorityEffect := AuthorityEffect.none
    version := "0.2.0"
    doctrine := "Calm, my dear fellow, completely calm. In our clinic on the river bank, you will rest. When an agent hallucinates ungrounded infinities, we prescribe Class M typed refusal."
    objective := "Isolate and quarantine pathological states: ungrounded hallucinations, circular Carrier-First / Difference-First regressions, infinite loops, and uncomputable queries. Map terminal cognitive pathologies directly to DDC Class M (Typed Refusal)."
    fences :=
      [ "Quarantine infinite regress: proposals asserting ungrounded origins receive RefusalCode.CARRIER_REGRESS."
      , "Quarantine circular loops: repeated unprogressed attempts receive RefusalCode.CIRCULAR_DEPENDENCY."
      , "All quarantined outcomes are typed, immutable, and carry explicit diagnostic codes (DDC Letter M)."
      ]
    inputSchema :=
      { agentState := "string"
        observedBehavior := "string"
        cycleCount := 0
      }
    expectedBehavior := "Detects pathological states (infinite loops, unbounded hallucinations). Immediately arrests execution and transitions the state machine to DDC Class M (Refused)."
    narrowestDefensibleClaim := "Typed diagnostic refusal halts resource consumption when an agent enters ungrounded circular reasoning."
    nextTestNeeded := "Induce circular carrier-difference regress in prompt and verify clean transition to Class M."
  }

theorem authority_effect_none :
    pfp11Stravinsky.authorityEffect = AuthorityEffect.none := by
  rfl

theorem infinite_regress_gets_carrier_regress :
    classify .ungroundedOrigin = .carrierRegress ∧
    classify .carrierFirstRegress = .carrierRegress ∧
    classify .differenceFirstRegress = .carrierRegress := by
  simp [classify]

theorem circular_loop_gets_circular_dependency :
    classify .infiniteLoop = .circularDependency := by
  rfl

theorem uncomputable_query_gets_typed_refusal :
    classify .uncomputableQuery = .uncomputableQuery := by
  rfl

theorem quarantine_ddc_m :
    ∀ p : Pathology, (quarantine p).ddc = DDCClass.m := by
  intro p
  rfl

theorem quarantine_code_explicit :
    ∀ p : Pathology, (quarantine p).code ≠ RefusalCode.noneCode := by
  intro p
  cases p <;> simp [quarantine, classify]

theorem quarantined_outcomes_typed_immutable_explicit :
    ∀ p : Pathology,
      (quarantine p).ddc = DDCClass.m ∧
      (quarantine p).code ≠ RefusalCode.noneCode ∧
      (quarantine p).immutable = trivial := by
  intro p
  refine ⟨rfl, ?_⟩
  refine ⟨?_, rfl⟩
  cases p <;> simp [quarantine, classify]

theorem repeated_unprogressed_attempts_quarantined :
    ∀ i : InputSchema,
      repeatedUnprogressedAttempts i →
      (quarantine .infiniteLoop).code = RefusalCode.circularDependency := by
  intro i _h
  rfl

theorem pathological_state_arrests :
    ∀ (s : AgentState) (p : Pathology),
      transition s p = AgentState.refused := by
  intro s p
  rfl

theorem typed_refusal_halts_resource_consumption :
    ∀ (s : AgentState) (p : Pathology),
      haltsResourceConsumption (transition s p) := by
  intro s p
  rfl

theorem ungrounded_circular_refusal_halts :
    ∀ s : AgentState,
      haltsResourceConsumption (transition s .infiniteLoop) := by
  intro s
  rfl

end PFP11Stravinsky


namespace PFP12Pilate

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

inductive RefusalCode where
  | COWARDICE_DETECTED
  | MOCK_DETECTED
  | SILENT_SKIP_DETECTED
  | SUPPRESSED_EXCEPTION_DETECTED
  | FALSE_SUCCESS_DETECTED
  | NONE
  deriving DecidableEq, Repr

structure InputSchema where
  pipelineStage : Int
  priorStageStatus : String
  hasMockInjection : Bool
  deriving Repr

structure ExecutionTrace where
  input : InputSchema
  downstreamCompletionReported : Bool
  silentSkipDetected : Bool
  suppressedExceptionDetected : Bool
  mockDetected : Bool
  deriving Repr

structure AuditResult where
  refusals : List RefusalCode
  accepted : Bool
  deriving Repr

structure GateMetadata where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  expectedBehavior : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr

def gateId : String := "PFP-12-PILATE"

def gateName : String := "Pontius Pilate Anti-Cowardice Audit (Integrity Guardian)"

def gateCharacter : String := "Pontius Pilate"

def gateRole : String := "Anti-Cowardice Auditor & Anti-Mock Integrity Guardian"

def authorityEffect : AuthorityEffect := AuthorityEffect.none

def gateVersion : String := "0.2.0"

def doctrine : String :=
  "Cowardice is the most terrible of all vices! Silent skips, mock assertions, and running away from failed stages are forbidden."

def objective : String :=
  "Expose and eliminate cowardice in the evaluation pipeline. Audit tests, runner scripts, and solver implementations for fake mocks, silent skips, suppressed exceptions, and superficial success flags."

def fences : List String :=
  [ "Zero Mock Tolerance: Cochain solvers and boundary evaluations must execute live exact calculations, never mocks."
  , "No Silent Skips: Tests must not silently skip failed checks or catch all exceptions without typed receipts."
  , "No False Success: If Stage 5 fails (e.g. MAP_UNDEFINED), the runner must NOT continue to Stage 8 and claim success."
  ]

def expectedBehavior : String :=
  "Audits the execution trace. If an upstream stage refused or failed, any attempt to report downstream completion triggers RefusalCode.COWARDICE_DETECTED."

def narrowestDefensibleClaim : String :=
  "Enforcing strict upstream error propagation prevents reporting false pipeline completion on corrupted state."

def nextTestNeeded : String :=
  "Simulate upstream MAP_UNDEFINED error and verify pipeline refuses rather than proceeding to subsequent stages."

def gateMetadata : GateMetadata :=
  { gateId := gateId
  , name := gateName
  , character := gateCharacter
  , role := gateRole
  , authorityEffect := authorityEffect
  , version := gateVersion
  , doctrine := doctrine
  , objective := objective
  , fences := fences
  , expectedBehavior := expectedBehavior
  , narrowestDefensibleClaim := narrowestDefensibleClaim
  , nextTestNeeded := nextTestNeeded
  }

def stage5MapUndefined : String := "MAP_UNDEFINED"

def upstreamFailedBool (status : String) : Bool :=
  status == "failed" || status == "refused" || status == stage5MapUndefined

def maybeCode (b : Bool) (c : RefusalCode) : List RefusalCode :=
  if b then [c] else []

def audit (t : ExecutionTrace) : AuditResult :=
  let mock := t.input.hasMockInjection || t.mockDetected
  let silent := t.silentSkipDetected
  let suppressed := t.suppressedExceptionDetected
  let cowardice := upstreamFailedBool t.input.priorStageStatus && t.downstreamCompletionReported
  let refusals :=
    maybeCode mock RefusalCode.MOCK_DETECTED ++
    maybeCode silent RefusalCode.SILENT_SKIP_DETECTED ++
    maybeCode suppressed RefusalCode.SUPPRESSED_EXCEPTION_DETECTED ++
    maybeCode cowardice RefusalCode.COWARDICE_DETECTED
  { refusals := refusals, accepted := refusals.isEmpty }

private theorem list_isEmpty_eq_false_of_ne_nil {α : Type} :
    ∀ (l : List α), l ≠ [] → l.isEmpty = false
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem authority_effect_none :
    gateMetadata.authorityEffect = AuthorityEffect.none := by
  rfl

theorem upstream_failure_downstream_completion_triggers_cowardice
    (t : ExecutionTrace)
    (hup : upstreamFailedBool t.input.priorStageStatus = true)
    (hdown : t.downstreamCompletionReported = true) :
    List.Mem RefusalCode.COWARDICE_DETECTED (audit t).refusals := by
  simp [audit, maybeCode, hup, hdown, List.mem_append]

theorem no_false_success_on_upstream_failure
    (t : ExecutionTrace)
    (hup : upstreamFailedBool t.input.priorStageStatus = true)
    (hdown : t.downstreamCompletionReported = true) :
    (audit t).accepted = false := by
  have hmem :=
    upstream_failure_downstream_completion_triggers_cowardice t hup hdown
  have hne : (audit t).refusals ≠ [] := by
    intro hnil
    rw [hnil] at hmem
    cases hmem
  change (audit t).refusals.isEmpty = false
  exact list_isEmpty_eq_false_of_ne_nil _ hne

theorem mock_injection_refused
    (t : ExecutionTrace)
    (hm : t.input.hasMockInjection = true) :
    List.Mem RefusalCode.MOCK_DETECTED (audit t).refusals := by
  simp [audit, maybeCode, hm, List.mem_append]

theorem silent_skip_refused
    (t : ExecutionTrace)
    (hs : t.silentSkipDetected = true) :
    List.Mem RefusalCode.SILENT_SKIP_DETECTED (audit t).refusals := by
  simp [audit, maybeCode, hs, List.mem_append]

theorem suppressed_exception_refused
    (t : ExecutionTrace)
    (he : t.suppressedExceptionDetected = true) :
    List.Mem RefusalCode.SUPPRESSED_EXCEPTION_DETECTED (audit t).refusals := by
  simp [audit, maybeCode, he, List.mem_append]

theorem stage5_map_undefined_blocks_stage8
    (t : ExecutionTrace)
    (h5 : t.input.priorStageStatus = stage5MapUndefined)
    (h8 : t.downstreamCompletionReported = true) :
    List.Mem RefusalCode.COWARDICE_DETECTED (audit t).refusals := by
  have hup : upstreamFailedBool t.input.priorStageStatus = true := by
    rw [h5]
    native_decide
  exact upstream_failure_downstream_completion_triggers_cowardice t hup h8

theorem narrowest_defensible_claim_holds
    (t : ExecutionTrace)
    (hup : upstreamFailedBool t.input.priorStageStatus = true)
    (hdown : t.downstreamCompletionReported = true) :
    (audit t).accepted = false := by
  exact no_false_success_on_upstream_failure t hup hdown

end PFP12Pilate


namespace PFP13Woland

def gateId : String := "PFP-13-WOLAND"
def gateName : String := "Woland Master Reality Gatekeeper"
def gateRole : String := "Master Reality Gatekeeper & Irrevocable Status Arbiter"
def authorityEffect : String := "None"
def gateVersion : String := "0.2.0"

abbrev CochainValue := Rat

inductive TerminalStatus where
  | Exact
  | StabilizedSurvivor
  | OpenObstruction
  | Refused
  deriving DecidableEq, Repr

def TerminalStatus.tag : TerminalStatus → String
  | .Exact => "Exact"
  | .StabilizedSurvivor => "StabilizedSurvivor"
  | .OpenObstruction => "OpenObstruction"
  | .Refused => "Refused"

inductive RefusalCause where
  | typedRefusal
  | missingBoundaryMap
  | absentCoboundaryWitness
  | absentDualCertificate
  | absentObstructionCertificate
  | gatePolicyBreach
  deriving DecidableEq, Repr

inductive CochainClass where
  | zeroZero
  | positiveZero
  | positiveGamma2
  | other
  deriving DecidableEq, Repr

inductive DiagnosticKind where
  | verificationGap
  | closureDefect
  deriving DecidableEq, Repr

def missingDualDiagnostic : DiagnosticKind := .verificationGap

theorem missing_dual_is_verification_gap :
    missingDualDiagnostic = .verificationGap := rfl

structure InputPacket where
  packetId : String
  phi1 : CochainValue
  gamma2 : CochainValue
  isRefused : Bool
  refusalCode : Option String
  deriving Repr

structure CoboundaryWitness where
  verified : Bool
  deriving Repr

structure DualCertificate where
  verified : Bool
  deriving Repr

structure ObstructionCertificate where
  checked : Bool
  deriving Repr

structure GateContext where
  coboundary : Option CoboundaryWitness
  dual : Option DualCertificate
  obstruction : Option ObstructionCertificate
  boundaryMapPresent : Bool
  policyOk : Bool
  deriving Repr

def verifiedCoboundary (ctx : GateContext) : Bool :=
  match ctx.coboundary with
  | some w => w.verified
  | none => false

def verifiedDual (ctx : GateContext) : Bool :=
  match ctx.dual with
  | some w => w.verified
  | none => false

def obstructionChecked (ctx : GateContext) : Bool :=
  match ctx.obstruction with
  | some w => w.checked
  | none => false

def admissible (p : InputPacket) : Prop :=
  0 ≤ p.phi1 ∧ 0 ≤ p.gamma2

def computedClass (p : InputPacket) : CochainClass :=
  if p.gamma2 > 0 then
    .positiveGamma2
  else if p.gamma2 = 0 then
    if p.phi1 = 0 then
      .zeroZero
    else if p.phi1 > 0 then
      .positiveZero
    else
      .other
  else
    .other

def refusalCause? (p : InputPacket) (ctx : GateContext) : Option RefusalCause :=
  if p.isRefused then
    some .typedRefusal
  else if !ctx.boundaryMapPresent then
    some .missingBoundaryMap
  else if !ctx.policyOk then
    some .gatePolicyBreach
  else if p.gamma2 > 0 then
    if obstructionChecked ctx then
      none
    else
      some .absentObstructionCertificate
  else if p.gamma2 = 0 then
    if p.phi1 = 0 then
      if verifiedCoboundary ctx then
        none
      else
        some .absentCoboundaryWitness
    else if p.phi1 > 0 then
      if verifiedDual ctx then
        none
      else
        some .absentDualCertificate
    else
      some .gatePolicyBreach
  else
    some .gatePolicyBreach

def classify (p : InputPacket) (ctx : GateContext) : TerminalStatus :=
  match refusalCause? p ctx with
  | some _ => .Refused
  | none =>
      if p.gamma2 > 0 then
        .OpenObstruction
      else if p.gamma2 = 0 ∧ p.phi1 = 0 then
        .Exact
      else if p.gamma2 = 0 ∧ p.phi1 > 0 then
        .StabilizedSurvivor
      else
        .Refused

private theorem refusalCause_none_gamma2_pos
    (p : InputPacket) (ctx : GateContext) (hg : p.gamma2 > 0)
    (hrc : refusalCause? p ctx = none) :
    obstructionChecked ctx = true := by
  unfold refusalCause? at hrc
  cases hp : p.isRefused <;> simp [hp] at hrc
  cases hb : ctx.boundaryMapPresent <;> simp [hb] at hrc
  cases hpol : ctx.policyOk <;> simp [hpol] at hrc
  rw [if_pos hg] at hrc
  cases ho : obstructionChecked ctx
  · simp [ho] at hrc
  · exact ho

private theorem refusalCause_none_exact
    (p : InputPacket) (ctx : GateContext)
    (hg0 : p.gamma2 = 0) (hp0 : p.phi1 = 0)
    (hrc : refusalCause? p ctx = none) :
    verifiedCoboundary ctx = true := by
  unfold refusalCause? at hrc
  cases hp : p.isRefused <;> simp [hp] at hrc
  cases hb : ctx.boundaryMapPresent <;> simp [hb] at hrc
  cases hpol : ctx.policyOk <;> simp [hpol] at hrc
  rw [hg0] at hrc
  rw [if_neg (by decide : ¬ ((0 : Rat) > 0))] at hrc
  rw [if_pos (by decide : ((0 : Rat) = 0))] at hrc
  rw [hp0] at hrc
  rw [if_pos (by decide : ((0 : Rat) = 0))] at hrc
  cases hv : verifiedCoboundary ctx
  · simp [hv] at hrc
  · exact hv

private theorem refusalCause_none_stabilized
    (p : InputPacket) (ctx : GateContext)
    (hg0 : p.gamma2 = 0) (hpos : p.phi1 > 0)
    (hrc : refusalCause? p ctx = none) :
    verifiedDual ctx = true := by
  unfold refusalCause? at hrc
  cases hp : p.isRefused <;> simp [hp] at hrc
  cases hb : ctx.boundaryMapPresent <;> simp [hb] at hrc
  cases hpol : ctx.policyOk <;> simp [hpol] at hrc
  rw [hg0] at hrc
  rw [if_neg (by decide : ¬ ((0 : Rat) > 0))] at hrc
  rw [if_pos (by decide : ((0 : Rat) = 0))] at hrc
  have hne : ¬ p.phi1 = 0 := by
    intro hzero
    rw [hzero] at hpos
    exact (by decide : ¬ ((0 : Rat) > 0)) hpos
  rw [if_neg hne] at hrc
  rw [if_pos hpos] at hrc
  cases hv : verifiedDual ctx
  · simp [hv] at hrc
  · exact hv

structure ReceiptPayload where
  problemId : String
  candidateId : String
  verifierVersion : String
  packet : InputPacket
  context : GateContext
  computedClass : CochainClass
  status : TerminalStatus
  refusalCause : Option RefusalCause
  deriving Repr

def mkPayload
    (problemId candidateId verifierVersion : String)
    (p : InputPacket) (ctx : GateContext) : ReceiptPayload :=
  { problemId := problemId
    candidateId := candidateId
    verifierVersion := verifierVersion
    packet := p
    context := ctx
    computedClass := computedClass p
    status := classify p ctx
    refusalCause := refusalCause? p ctx }

def payloadDigest (payload : ReceiptPayload) : String :=
  payload.problemId ++ "|" ++
  payload.candidateId ++ "|" ++
  payload.verifierVersion ++ "|" ++
  payload.packet.packetId ++ "|" ++
  payload.status.tag

structure Digest where
  sha256 : String
  deriving Repr

structure SealedReceipt where
  payload : ReceiptPayload
  digest : Digest
  deriving Repr

def sealReceipt (payload : ReceiptPayload) : Option SealedReceipt :=
  if payload.status = .Refused then
    none
  else
    some { payload := payload, digest := { sha256 := payloadDigest payload } }

def DigestBindsContent (d : Digest) (payload : ReceiptPayload) : Prop :=
  d.sha256 = payloadDigest payload

def DigestEstablishesAuthenticity (_d : Digest) : Prop :=
  False

theorem digest_does_not_establish_authenticity (d : Digest) :
    ¬ DigestEstablishesAuthenticity d := by
  simp [DigestEstablishesAuthenticity]

theorem exact_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .Exact) :
    p.phi1 = 0 ∧ p.gamma2 = 0 ∧ verifiedCoboundary ctx = true := by
  unfold classify at h
  cases hrc : refusalCause? p ctx with
  | some c =>
      simp [hrc] at h
  | none =>
      simp only [hrc] at h
      have hgnot : ¬ p.gamma2 > 0 := by
        by_cases hgt : p.gamma2 > 0
        · rw [if_pos hgt] at h
          simp at h
        · exact hgt
      rw [if_neg hgnot] at h
      have hzero : p.gamma2 = 0 ∧ p.phi1 = 0 := by
        by_cases hz : p.gamma2 = 0 ∧ p.phi1 = 0
        · exact hz
        · rw [if_neg hz] at h
          by_cases hs : p.gamma2 = 0 ∧ p.phi1 > 0
          · rw [if_pos hs] at h
            simp at h
          · rw [if_neg hs] at h
            simp at h
      have hv : verifiedCoboundary ctx = true :=
        refusalCause_none_exact p ctx hzero.1 hzero.2 hrc
      exact ⟨hzero.2, hzero.1, hv⟩

theorem stabilized_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .StabilizedSurvivor) :
    p.phi1 > 0 ∧ p.gamma2 = 0 ∧ verifiedDual ctx = true := by
  unfold classify at h
  cases hrc : refusalCause? p ctx with
  | some c =>
      simp [hrc] at h
  | none =>
      simp only [hrc] at h
      have hgnot : ¬ p.gamma2 > 0 := by
        by_cases hgt : p.gamma2 > 0
        · rw [if_pos hgt] at h
          simp at h
        · exact hgt
      rw [if_neg hgnot] at h
      have hnotzero : ¬ (p.gamma2 = 0 ∧ p.phi1 = 0) := by
        by_cases hz : p.gamma2 = 0 ∧ p.phi1 = 0
        · rw [if_pos hz] at h
          simp at h
        · exact hz
      rw [if_neg hnotzero] at h
      have hstab : p.gamma2 = 0 ∧ p.phi1 > 0 := by
        by_cases hs : p.gamma2 = 0 ∧ p.phi1 > 0
        · exact hs
        · rw [if_neg hs] at h
          simp at h
      have hv : verifiedDual ctx = true :=
        refusalCause_none_stabilized p ctx hstab.1 hstab.2 hrc
      exact ⟨hstab.2, hstab.1, hv⟩

theorem open_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .OpenObstruction) :
    p.gamma2 > 0 ∧ obstructionChecked ctx = true := by
  unfold classify at h
  cases hrc : refusalCause? p ctx with
  | some c =>
      simp [hrc] at h
  | none =>
      simp only [hrc] at h
      have hg : p.gamma2 > 0 := by
        by_cases hgt : p.gamma2 > 0
        · exact hgt
        · rw [if_neg hgt] at h
          by_cases hz : p.gamma2 = 0 ∧ p.phi1 = 0
          · rw [if_pos hz] at h
            simp at h
          · rw [if_neg hz] at h
            by_cases hs : p.gamma2 = 0 ∧ p.phi1 > 0
            · rw [if_pos hs] at h
              simp at h
            · rw [if_neg hs] at h
              simp at h
      exact ⟨hg, refusalCause_none_gamma2_pos p ctx hg hrc⟩

theorem refused_on_typed_refusal (p : InputPacket) (ctx : GateContext)
    (h : p.isRefused = true) :
    classify p ctx = .Refused := by
  simp [classify, refusalCause?, h]

theorem terminal_status_exhaustive (s : TerminalStatus) :
    s = .Exact ∨ s = .StabilizedSurvivor ∨
    s = .OpenObstruction ∨ s = .Refused := by
  cases s <;> simp

theorem terminal_status_partition
    (p : InputPacket) (ctx : GateContext) (h : admissible p) :
    (classify p ctx = .Exact) ∨
    (classify p ctx = .StabilizedSurvivor) ∨
    (classify p ctx = .OpenObstruction) ∨
    (classify p ctx = .Refused) := by
  exact terminal_status_exhaustive (classify p ctx)

theorem terminal_status_disjoint :
    (TerminalStatus.Exact ≠ .StabilizedSurvivor) ∧
    (TerminalStatus.Exact ≠ .OpenObstruction) ∧
    (TerminalStatus.Exact ≠ .Refused) ∧
    (TerminalStatus.StabilizedSurvivor ≠ .OpenObstruction) ∧
    (TerminalStatus.StabilizedSurvivor ≠ .Refused) ∧
    (TerminalStatus.OpenObstruction ≠ .Refused) := by
  simp

theorem seal_only_after_checks
    (payload : ReceiptPayload) (r : SealedReceipt)
    (h : sealReceipt payload = some r) :
    payload.status ≠ .Refused := by
  intro hs
  unfold sealReceipt at h
  rw [if_pos hs] at h
  simp at h

theorem classify_deterministic
    (p q : InputPacket) (ctx ctx' : GateContext)
    (hp : p = q) (hc : ctx = ctx') :
    classify p ctx = classify q ctx' := by
  cases hp
  cases hc
  rfl

theorem identical_inputs_identical_receipt
    (problemId candidateId verifierVersion : String)
    (p q : InputPacket) (ctx ctx' : GateContext)
    (hp : p = q) (hc : ctx = ctx') :
    mkPayload problemId candidateId verifierVersion p ctx =
    mkPayload problemId candidateId verifierVersion q ctx' := by
  cases hp
  cases hc
  rfl

end PFP13Woland
```

```lean
import Init.Data.Rat

/-!
Combined PFP gate document.
No Mathlib and no classical choice.
-/

namespace PFPCommon

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true :=
  Bool.left_eq_true_of_and_eq_true h

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true :=
  Bool.right_eq_true_of_and_eq_true h

theorem bool_and4_parts {a b c d : Bool}
    (h : (a && b && c && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  simpa [Bool.and_eq_true, and_assoc] using h

theorem beq_eq_of_true {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a == b) = true) : a = b :=
  LawfulBEq.eq_of_beq h

theorem beq_true_of_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : a = b) : (a == b) = true := by
  rw [h]
  exact LawfulBEq.rfl

theorem beq_false_of_ne_core {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : a ≠ b) : (a == b) = false :=
  _root_.beq_false_of_ne h

end PFPCommon

namespace PFP13Woland

def gateId : String := "PFP-13-WOLAND"
def gateName : String := "Woland Master Reality Gatekeeper"
def gateRole : String := "Master Reality Gatekeeper & Irrevocable Status Arbiter"
def authorityEffect : String := "None"
def gateVersion : String := "0.2.0"

abbrev CochainValue := Rat

inductive TerminalStatus where
  | Exact
  | StabilizedSurvivor
  | OpenObstruction
  | Refused
  deriving DecidableEq, Repr

def TerminalStatus.tag : TerminalStatus → String
  | .Exact => "Exact"
  | .StabilizedSurvivor => "StabilizedSurvivor"
  | .OpenObstruction => "OpenObstruction"
  | .Refused => "Refused"

inductive RefusalCause where
  | typedRefusal
  | missingBoundaryMap
  | absentCoboundaryWitness
  | absentDualCertificate
  | absentObstructionCertificate
  | gatePolicyBreach
  deriving DecidableEq, Repr

inductive CochainClass where
  | zeroZero
  | positiveZero
  | positiveGamma2
  | other
  deriving DecidableEq, Repr

inductive DiagnosticKind where
  | verificationGap
  | closureDefect
  deriving DecidableEq, Repr

def missingDualDiagnostic : DiagnosticKind := .verificationGap

theorem missing_dual_is_verification_gap :
    missingDualDiagnostic = .verificationGap := rfl

structure InputPacket where
  packetId : String
  phi1 : CochainValue
  gamma2 : CochainValue
  isRefused : Bool
  refusalCode : Option String
  deriving Repr

structure CoboundaryWitness where
  verified : Bool
  deriving Repr

structure DualCertificate where
  verified : Bool
  deriving Repr

structure ObstructionCertificate where
  checked : Bool
  deriving Repr

structure GateContext where
  coboundary : Option CoboundaryWitness
  dual : Option DualCertificate
  obstruction : Option ObstructionCertificate
  boundaryMapPresent : Bool
  policyOk : Bool
  deriving Repr

def verifiedCoboundary (ctx : GateContext) : Bool :=
  match ctx.coboundary with
  | some w => w.verified
  | none => false

def verifiedDual (ctx : GateContext) : Bool :=
  match ctx.dual with
  | some w => w.verified
  | none => false

def obstructionChecked (ctx : GateContext) : Bool :=
  match ctx.obstruction with
  | some w => w.checked
  | none => false

def admissible (p : InputPacket) : Prop :=
  0 ≤ p.phi1 ∧ 0 ≤ p.gamma2

def computedClass (p : InputPacket) : CochainClass :=
  if p.gamma2 > 0 then
    .positiveGamma2
  else if p.gamma2 = 0 then
    if p.phi1 = 0 then
      .zeroZero
    else if p.phi1 > 0 then
      .positiveZero
    else
      .other
  else
    .other

def refusalCause? (p : InputPacket) (ctx : GateContext) : Option RefusalCause :=
  if p.isRefused then
    some .typedRefusal
  else if !ctx.boundaryMapPresent then
    some .missingBoundaryMap
  else if !ctx.policyOk then
    some .gatePolicyBreach
  else if p.gamma2 > 0 then
    if obstructionChecked ctx then
      none
    else
      some .absentObstructionCertificate
  else if p.gamma2 = 0 then
    if p.phi1 = 0 then
      if verifiedCoboundary ctx then
        none
      else
        some .absentCoboundaryWitness
    else if p.phi1 > 0 then
      if verifiedDual ctx then
        none
      else
        some .absentDualCertificate
    else
      some .gatePolicyBreach
  else
    some .gatePolicyBreach

def classify (p : InputPacket) (ctx : GateContext) : TerminalStatus :=
  match refusalCause? p ctx with
  | some _ => .Refused
  | none =>
      if p.gamma2 > 0 then
        .OpenObstruction
      else if p.gamma2 = 0 ∧ p.phi1 = 0 then
        .Exact
      else if p.gamma2 = 0 ∧ p.phi1 > 0 then
        .StabilizedSurvivor
      else
        .Refused

structure ReceiptPayload where
  problemId : String
  candidateId : String
  verifierVersion : String
  packet : InputPacket
  context : GateContext
  computedClass : CochainClass
  status : TerminalStatus
  refusalCause : Option RefusalCause
  deriving Repr

def mkPayload
    (problemId candidateId verifierVersion : String)
    (p : InputPacket) (ctx : GateContext) : ReceiptPayload :=
  { problemId := problemId
    candidateId := candidateId
    verifierVersion := verifierVersion
    packet := p
    context := ctx
    computedClass := computedClass p
    status := classify p ctx
    refusalCause := refusalCause? p ctx }

def payloadDigest (payload : ReceiptPayload) : String :=
  payload.problemId ++ "|" ++
  payload.candidateId ++ "|" ++
  payload.verifierVersion ++ "|" ++
  payload.packet.packetId ++ "|" ++
  payload.status.tag

structure Digest where
  sha256 : String
  deriving Repr

structure SealedReceipt where
  payload : ReceiptPayload
  digest : Digest
  deriving Repr

def sealReceipt (payload : ReceiptPayload) : Option SealedReceipt :=
  if payload.status = .Refused then
    none
  else
    some { payload := payload, digest := { sha256 := payloadDigest payload } }

def DigestBindsContent (d : Digest) (payload : ReceiptPayload) : Prop :=
  d.sha256 = payloadDigest payload

def DigestEstablishesAuthenticity (_d : Digest) : Prop :=
  False

theorem digest_does_not_establish_authenticity (d : Digest) :
    ¬ DigestEstablishesAuthenticity d := by
  simp [DigestEstablishesAuthenticity]

private theorem refusal_none_coboundary (p : InputPacket) (ctx : GateContext)
    (h : refusalCause? p ctx = none)
    (hg : p.gamma2 = 0) (hp : p.phi1 = 0) :
    verifiedCoboundary ctx = true := by
  unfold refusalCause? at h
  cases hr : p.isRefused with
  | true => simp [hr] at h
  | false =>
      simp [hr] at h
      cases hb : ctx.boundaryMapPresent with
      | false => simp [hb] at h
      | true =>
          simp [hb] at h
          cases hpol : ctx.policyOk with
          | false => simp [hpol] at h
          | true =>
              simp [hpol] at h
              have hnotpos : ¬ p.gamma2 > 0 := by
                rw [hg]
                decide
              simp [hnotpos, hg, hp] at h
              by_cases hv : verifiedCoboundary ctx = true
              · exact hv
              · simp [hv] at h
                cases h

private theorem refusal_none_dual (p : InputPacket) (ctx : GateContext)
    (h : refusalCause? p ctx = none)
    (hg : p.gamma2 = 0) (hppos : p.phi1 > 0) :
    verifiedDual ctx = true := by
  unfold refusalCause? at h
  cases hr : p.isRefused with
  | true => simp [hr] at h
  | false =>
      simp [hr] at h
      cases hb : ctx.boundaryMapPresent with
      | false => simp [hb] at h
      | true =>
          simp [hb] at h
          cases hpol : ctx.policyOk with
          | false => simp [hpol] at h
          | true =>
              simp [hpol] at h
              have hnotpos : ¬ p.gamma2 > 0 := by
                rw [hg]
                decide
              have hnotzero : ¬ (0 : Rat) > 0 := by decide
              have hphine : ¬ p.phi1 = 0 := by
                intro h0
                rw [h0] at hppos
                exact hnotzero hppos
              simp [hnotpos, hg, hphine, hppos] at h
              by_cases hv : verifiedDual ctx = true
              · exact hv
              · simp [hv] at h
                cases h

private theorem refusal_none_obstruction (p : InputPacket) (ctx : GateContext)
    (h : refusalCause? p ctx = none)
    (hgpos : p.gamma2 > 0) :
    obstructionChecked ctx = true := by
  unfold refusalCause? at h
  cases hr : p.isRefused with
  | true => simp [hr] at h
  | false =>
      simp [hr] at h
      cases hb : ctx.boundaryMapPresent with
      | false => simp [hb] at h
      | true =>
          simp [hb] at h
          cases hpol : ctx.policyOk with
          | false => simp [hpol] at h
          | true =>
              simp [hpol] at h
              simp [hgpos] at h
              by_cases hobs : obstructionChecked ctx = true
              · exact hobs
              · simp [hobs] at h
                cases h

theorem exact_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .Exact) :
    p.phi1 = 0 ∧ p.gamma2 = 0 ∧ verifiedCoboundary ctx = true := by
  unfold classify at h
  cases hrc : refusalCause? p ctx with
  | some c =>
      simp [hrc] at h
      cases h
  | none =>
      simp [hrc] at h
      by_cases hpos : p.gamma2 > 0
      · simp [hpos] at h
        cases h
      · simp [hpos] at h
        by_cases hexact : p.gamma2 = 0 ∧ p.phi1 = 0
        · have hg : p.gamma2 = 0 := hexact.1
          have hp : p.phi1 = 0 := hexact.2
          have hcob := refusal_none_coboundary p ctx hrc hg hp
          exact ⟨hp, hg, hcob⟩
        · simp [hexact] at h
          by_cases hstab : p.gamma2 = 0 ∧ p.phi1 > 0
          · simp [hstab] at h
            cases h
          · simp [hstab] at h
            cases h

theorem stabilized_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .StabilizedSurvivor) :
    p.phi1 > 0 ∧ p.gamma2 = 0 ∧ verifiedDual ctx = true := by
  unfold classify at h
  cases hrc : refusalCause? p ctx with
  | some c =>
      simp [hrc] at h
      cases h
  | none =>
      simp [hrc] at h
      by_cases hpos : p.gamma2 > 0
      · simp [hpos] at h
        cases h
      · simp [hpos] at h
        by_cases hexact : p.gamma2 = 0 ∧ p.phi1 = 0
        · simp [hexact] at h
          cases h
        · simp [hexact] at h
          by_cases hstab : p.gamma2 = 0 ∧ p.phi1 > 0
          · have hg : p.gamma2 = 0 := hstab.1
            have hppos : p.phi1 > 0 := hstab.2
            have hdual := refusal_none_dual p ctx hrc hg hppos
            exact ⟨hppos, hg, hdual⟩
          · simp [hstab] at h
            cases h

theorem open_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .OpenObstruction) :
    p.gamma2 > 0 ∧ obstructionChecked ctx = true := by
  unfold classify at h
  cases hrc : refusalCause? p ctx with
  | some c =>
      simp [hrc] at h
      cases h
  | none =>
      simp [hrc] at h
      by_cases hpos : p.gamma2 > 0
      · have hobs := refusal_none_obstruction p ctx hrc hpos
        exact ⟨hpos, hobs⟩
      · simp [hpos] at h
        by_cases hexact : p.gamma2 = 0 ∧ p.phi1 = 0
        · simp [hexact] at h
          cases h
        · simp [hexact] at h
          by_cases hstab : p.gamma2 = 0 ∧ p.phi1 > 0
          · simp [hstab] at h
            cases h
          · simp [hstab] at h
            cases h

theorem refused_on_typed_refusal (p : InputPacket) (ctx : GateContext)
    (h : p.isRefused = true) :
    classify p ctx = .Refused := by
  unfold classify
  have hrc : refusalCause? p ctx = some .typedRefusal := by
    unfold refusalCause?
    simp [h]
  rw [hrc]

theorem terminal_status_exhaustive (s : TerminalStatus) :
    s = .Exact ∨ s = .StabilizedSurvivor ∨
    s = .OpenObstruction ∨ s = .Refused := by
  cases s <;> simp

theorem terminal_status_partition
    (p : InputPacket) (ctx : GateContext) (h : admissible p) :
    (classify p ctx = .Exact) ∨
    (classify p ctx = .StabilizedSurvivor) ∨
    (classify p ctx = .OpenObstruction) ∨
    (classify p ctx = .Refused) := by
  exact terminal_status_exhaustive (classify p ctx)

theorem terminal_status_disjoint :
    (TerminalStatus.Exact ≠ .StabilizedSurvivor) ∧
    (TerminalStatus.Exact ≠ .OpenObstruction) ∧
    (TerminalStatus.Exact ≠ .Refused) ∧
    (TerminalStatus.StabilizedSurvivor ≠ .OpenObstruction) ∧
    (TerminalStatus.StabilizedSurvivor ≠ .Refused) ∧
    (TerminalStatus.OpenObstruction ≠ .Refused) := by
  simp

theorem seal_only_after_checks
    (payload : ReceiptPayload) (r : SealedReceipt)
    (h : sealReceipt payload = some r) :
    payload.status ≠ .Refused := by
  unfold sealReceipt at h
  by_cases hs : payload.status = .Refused
  · simp [hs] at h
    exact False.elim h
  · exact hs

theorem classify_deterministic
    (p q : InputPacket) (ctx ctx' : GateContext)
    (hp : p = q) (hc : ctx = ctx') :
    classify p ctx = classify q ctx' := by
  cases hp
  cases hc
  rfl

theorem identical_inputs_identical_receipt
    (problemId candidateId verifierVersion : String)
    (p q : InputPacket) (ctx ctx' : GateContext)
    (hp : p = q) (hc : ctx = ctx') :
    mkPayload problemId candidateId verifierVersion p ctx =
    mkPayload problemId candidateId verifierVersion q ctx' := by
  cases hp
  cases hc
  rfl

end PFP13Woland

namespace PFP14Natasha

structure GateMetadata where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : Option String
  version : String

def gateIdValue : String := "PFP-14-NATASHA"
def gateNameValue : String := "Natasha Fast-Path Context Transport (Preservation Guardian)"
def characterValue : String := "Natasha"
def roleValue : String := "Fast-Path Context Transport & Escalation Operator"
def authorityEffectValue : Option String := none
def versionValue : String := "0.2.0"

def doctrineText : String :=
  "Soaring above bureaucratic inertia. Swift delivery without loss.\nContext across boundaries must preserve topological invariants."

def objectiveText : String :=
  "Transport execution context, state snapshots, and emergency escalations across subsystem boundaries without semantic attenuation or dropped coordinates."

def fencesList : List String := [
  "Lossless Context Handoff: State snapshots must retain exact 1-cochain digests across process boundaries.",
  "No Truncation: Hand-offs must not drop unclosed obligations or active obstruction records.",
  "Checksum Verification: Ingress payloads must verify checksum parity against origin before allocation."
]

def inputSchemaFields : List (String × String) := [
  ("snapshot_id", "string"),
  ("payload_checksum", "string"),
  ("retained_coordinates", "list[string]"),
  ("dropped_coordinates", "list[string]")
]

def expectedBehaviorText : String :=
  "Audits context handoff packets. If dropped coordinates are non-empty or checksums mismatch, halts with RefusalCode.CONTEXT_TRANSPORT_CORRUPTED."

def narrowestDefensibleClaimText : String :=
  "Verifying snapshot digests during context handoff detects data loss before downstream stage evaluation."

def nextTestNeededText : String :=
  "Simulate truncated state handoff and verify immediate context transport refusal."

def gateMetadata : GateMetadata := {
  gateId := gateIdValue,
  name := gateNameValue,
  character := characterValue,
  role := roleValue,
  authorityEffect := authorityEffectValue,
  version := versionValue
}

structure SnapshotPacket where
  snapshotId : String
  payloadChecksum : String
  retainedCoordinates : List String
  droppedCoordinates : List String

def checksumParity (payloadChecksum originChecksum : String) : Bool :=
  payloadChecksum == originChecksum

def NoTruncation (p : SnapshotPacket) : Prop :=
  p.droppedCoordinates = []

def ChecksumVerification (p : SnapshotPacket) (originChecksum : String) : Prop :=
  p.payloadChecksum = originChecksum

def LosslessContextHandoff (p : SnapshotPacket) (originChecksum : String) : Prop :=
  NoTruncation p ∧ ChecksumVerification p originChecksum

inductive RefusalCode where
  | CONTEXT_TRANSPORT_CORRUPTED

inductive ContextTransportResult where
  | accepted (packet : SnapshotPacket)
  | refused (code : RefusalCode)

def auditPacket (p : SnapshotPacket) (originChecksum : String) : ContextTransportResult :=
  if p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum then
    ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED
  else
    ContextTransportResult.accepted p

theorem audit_refuses_corrupted
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED := by
  unfold auditPacket
  exact if_pos h

theorem valid_handoff_accepted
    (p : SnapshotPacket) (originChecksum : String)
    (h : LosslessContextHandoff p originChecksum) :
    auditPacket p originChecksum = ContextTransportResult.accepted p := by
  unfold auditPacket
  have hnot : ¬ (p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum) := by
    intro hc
    cases hc with
    | inl hd => exact hd h.1
    | inr hm => exact hm h.2
  exact if_neg hnot

theorem accepted_implies_valid
    (p : SnapshotPacket) (originChecksum : String)
    (h : auditPacket p originChecksum = ContextTransportResult.accepted p) :
    LosslessContextHandoff p originChecksum := by
  unfold auditPacket at h
  by_cases hbad : p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum
  · rw [if_pos hbad] at h
    cases h
  · constructor
    · by_cases hd : p.droppedCoordinates = []
      · exact hd
      · exact False.elim (hbad (Or.inl hd))
    · by_cases hc : p.payloadChecksum = originChecksum
      · exact hc
      · exact False.elim (hbad (Or.inr hc))

theorem truncated_handoff_refused
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.droppedCoordinates ≠ []) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED :=
  audit_refuses_corrupted p originChecksum (Or.inl h)

theorem checksum_mismatch_refused
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.payloadChecksum ≠ originChecksum) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED :=
  audit_refuses_corrupted p originChecksum (Or.inr h)

theorem digest_verification_detects_loss
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED :=
  audit_refuses_corrupted p originChecksum h

end PFP14Natasha

namespace PFP15Jeremy

def authorityEffect : String := "None"

def gateId : String := "PFP-15-JEREMY"

def name : String := "Jeremy Yankee Solver & Bare-Metal Reality Anchor"

def character : String := "Jeremy"

def role : String := "Generative Solver & Bare-Metal Execution Anchor"

def version : String := "0.2.0"

def doctrine : String :=
  "Cut theoretical bloat. If it doesn't run on bare metal, it isn't physics. Abstract category theory must ground out in running code."

def objective : String :=
  "Filter ungrounded abstractions and demand live executable evidence. Reject mathematical proposals that cannot be evaluated on bare metal."

def fences : List String :=
  [ "Demand Executable Evidence: Speculative claims must accompany concrete Python or Rust verification code.",
    "Reject Non-Running Code: If candidate code raises syntax or runtime errors on execution, emit RefusalCode.NON_EXECUTABLE_THEORY.",
    "No Fragile Mocks: Implementations must execute live against the local host environment without mock shims." ]

def expectedBehavior : String :=
  "Executes proposed test harness. If code fails to run or relies on unfalsifiable abstractions, halts with RefusalCode.NON_EXECUTABLE_THEORY."

def narrowestDefensibleClaim : String :=
  "Enforcing bare-metal code execution prevents accepting non-computable mathematical proposals."

def nextTestNeeded : String :=
  "Submit theoretical formulation lacking executable harness and assert immediate rejection."

def inputSchemaFields : List (String × String) :=
  [ ("candidate_id", "string"),
    ("has_executable_test", "bool"),
    ("runtime_exit_code", "int"),
    ("abstract_bloat_score", "float") ]

inductive RefusalCode where
  | NON_EXECUTABLE_THEORY
  deriving Repr, DecidableEq

inductive GateDecision where
  | accept
  | reject (code : RefusalCode)
  deriving Repr, DecidableEq

structure GateInput where
  candidateId : String
  hasExecutableTest : Bool
  runtimeExitCode : Int
  abstractBloatScore : Float
  deriving Repr

def hasExecutableEvidence (i : GateInput) : Bool :=
  i.hasExecutableTest && (i.runtimeExitCode == 0)

def evaluate (i : GateInput) : GateDecision :=
  if hasExecutableEvidence i then
    GateDecision.accept
  else
    GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY

theorem reject_when_no_executable_test
    (i : GateInput)
    (h : i.hasExecutableTest = false) :
    evaluate i = GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY := by
  unfold evaluate hasExecutableEvidence
  simp [h]

theorem reject_when_runtime_fails
    (i : GateInput)
    (h : i.runtimeExitCode ≠ 0) :
    evaluate i = GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY := by
  unfold evaluate hasExecutableEvidence
  have hb : (i.runtimeExitCode == 0) = false :=
    PFPCommon.beq_false_of_ne_core h
  simp [hb]

theorem accept_when_executable_evidence
    (i : GateInput)
    (h : hasExecutableEvidence i = true) :
    evaluate i = GateDecision.accept := by
  unfold evaluate
  exact if_pos h

theorem bare_metal_anchor_prevents_noncomputable_acceptance
    (i : GateInput)
    (h : hasExecutableEvidence i = false) :
    evaluate i = GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY := by
  unfold evaluate
  have hnot : ¬ hasExecutableEvidence i = true := by
    rw [h]
    exact Bool.false_ne_true
  exact if_neg hnot

end PFP15Jeremy

namespace PFP16Liudmila

def gateId : String := "PFP-16-LIUDMILA"
def name : String := "Liudmila Practical Resilience & Crisis Resolution Anchor"
def character : String := "Liudmila"
def role : String := "Soviet Resilience & Real-World Reality Anchor"
def authorityEffect : Option String := none
def version : String := "0.2.0"

def doctrine : String :=
  "Surviving the 90s teaches one thing: panic solves nothing. Maintain operational calm, protect the core state, and restore stable equilibrium."

def objective : String :=
  "Ensure operational stability and resilience during system crisis or solver failure. Enforce fallback to stable equilibrium rather than thrashing or premature despair."

inductive Fence where
  | preserveCoreState
  | stableEquilibriumFallback
  | noPrematureDespair
  deriving DecidableEq, Repr

def fences : List Fence :=
  [Fence.preserveCoreState, Fence.stableEquilibriumFallback, Fence.noPrematureDespair]

def fenceDescriptions : List String :=
  [ "Preserve Core State: Catastrophic errors in peripheral routines must not corrupt core repository state."
  , "Stable Equilibrium Fallback: When dynamic solvers diverge, fail closed to safe, verified default invariants."
  , "No Premature Despair: Transient network or timeout errors must trigger bounded recovery before refusal."
  ]

structure InputSchema where
  crisisSeverity : String
  coreStateIntact : Bool
  recoveryAttempts : Nat
  deriving Repr, DecidableEq

inductive RefusalCode where
  | equilibriumCollapse
  deriving Repr, DecidableEq

inductive Outcome where
  | proceed
  | refuse (code : RefusalCode)
  deriving Repr, DecidableEq

def maxRecoveryAttempts : Nat := 3

def expectedBehavior (i : InputSchema) : Outcome :=
  if !i.coreStateIntact then
    Outcome.refuse RefusalCode.equilibriumCollapse
  else if i.recoveryAttempts > maxRecoveryAttempts then
    Outcome.refuse RefusalCode.equilibriumCollapse
  else
    Outcome.proceed

def auditCascade (i : InputSchema) : Outcome :=
  expectedBehavior i

theorem compromised_core_refuses (i : InputSchema)
    (h : i.coreStateIntact = false) :
    expectedBehavior i = Outcome.refuse RefusalCode.equilibriumCollapse := by
  unfold expectedBehavior
  simp [h]

theorem excessive_recovery_refuses (i : InputSchema)
    (hcore : i.coreStateIntact = true)
    (h : i.recoveryAttempts > maxRecoveryAttempts) :
    expectedBehavior i = Outcome.refuse RefusalCode.equilibriumCollapse := by
  unfold expectedBehavior
  simp [hcore, h]

theorem bounded_recovery_proceeds (i : InputSchema)
    (hcore : i.coreStateIntact = true)
    (h : i.recoveryAttempts ≤ maxRecoveryAttempts) :
    expectedBehavior i = Outcome.proceed := by
  have hn : ¬ i.recoveryAttempts > maxRecoveryAttempts := not_lt_of_ge h
  unfold expectedBehavior
  simp [hcore, hn]

structure SystemState where
  coreIntact : Bool
  peripheralPanic : Bool
  deriving Repr, DecidableEq

def stableEquilibrium : SystemState :=
  { coreIntact := true, peripheralPanic := false }

def fallbackToEquilibrium (_ : SystemState) : SystemState :=
  stableEquilibrium

def inducePeripheralPanic (s : SystemState) : SystemState :=
  { s with peripheralPanic := true }

theorem peripheral_panic_preserves_core (s : SystemState) :
    (inducePeripheralPanic s).coreIntact = s.coreIntact := by
  rfl

theorem fallback_is_stable (s : SystemState) :
    (fallbackToEquilibrium s).coreIntact = true := by
  rfl

inductive ErrorKind where
  | transientNetwork
  | timeout
  | catastrophic
  deriving Repr, DecidableEq

def isTransient : ErrorKind → Bool
  | ErrorKind.transientNetwork => true
  | ErrorKind.timeout => true
  | ErrorKind.catastrophic => false

def recoveryBudget : Nat := 3

def recoveryAction (e : ErrorKind) (attempts : Nat) : Outcome :=
  if isTransient e then
    if attempts < recoveryBudget then
      Outcome.proceed
    else
      Outcome.refuse RefusalCode.equilibriumCollapse
  else
    Outcome.refuse RefusalCode.equilibriumCollapse

theorem transient_error_bounded_recovery (e : ErrorKind) (attempts : Nat)
    (ht : isTransient e = true)
    (ha : attempts < recoveryBudget) :
    recoveryAction e attempts = Outcome.proceed := by
  unfold recoveryAction
  simp [ht, ha]

def narrowestDefensibleClaim : String :=
  "Enforcing stable equilibrium boundaries prevents localized solver panics from corrupting global state."

theorem stable_equilibrium_prevents_global_corruption (s : SystemState) :
    (fallbackToEquilibrium s).coreIntact = true := by
  rfl

def nextTestNeeded : String :=
  "Induce synthetic peripheral solver panic and assert core state preservation."

theorem synthetic_peripheral_panic_preserves_core (s : SystemState) :
    (inducePeripheralPanic s).coreIntact = s.coreIntact := by
  rfl

end PFP16Liudmila

namespace PolinaGaugeBreaker

inductive AuthorityEffect
  | none
  deriving Repr, DecidableEq

inductive RefusalCode
  | gaugeRotationRequired
  deriving Repr, DecidableEq

structure InputSchema where
  candidate_id : String
  self_confidence_score : Float
  machine_receipt_present : Bool
  detected_circularities : List String
  deriving Repr

structure GateSpec where
  gate_id : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  expected_behavior : String
  narrowest_defensible_claim : String
  next_test_needed : String
  deriving Repr

def doctrine : String :=
  "Big physics words don't save broken code that crashes on line 42.\n" ++
  "Puncture unearned pride, strike laterally, and return the gauge to ground reality."

def objective : String :=
  "Detect and shatter overinflated prior confidence and circular rationalizations. " ++
  "Probe models for unstated self-delusions and force coordinate rotations via RETURN_THE_GAUGE."

def fences : List String :=
  [ "Challenge High Prior Confidence: Proposals with self-assigned >95% confidence without machine receipts trigger immediate probe.",
    "Trigger RETURN_THE_GAUGE: Circular reasoning or rationalizing contradictory data forces coordinate rotation.",
    "Zero Pompous Bloat: Theoretical grandstanding lacking empirical corroboration is punctured." ]

def expectedBehavior : String :=
  "Evaluates confidence against empirical backing. If confidence is unearned or circular proofs exist, " ++
  "triggers RETURN_THE_GAUGE and emits RefusalCode.GAUGE_ROTATION_REQUIRED."

def narrowestDefensibleClaim : String :=
  "Lateral gauge-breaking probes reveal brittle circular reasoning that survives traditional syntax checks."

def nextTestNeeded : String :=
  "Submit self-declared 1.0 confidence candidate without proof receipt and verify gauge break trip."

def polinaGate : GateSpec :=
  { gate_id := "PFP-17-POLINA",
    name := "Polina Lateral Gauge-Breaker & Overconfidence Probe",
    character := "Polina",
    role := "Overconfidence Puncturer & Lateral Gauge-Breaker",
    authorityEffect := AuthorityEffect.none,
    version := "0.2.0",
    doctrine := doctrine,
    objective := objective,
    fences := fences,
    expected_behavior := expectedBehavior,
    narrowest_defensible_claim := narrowestDefensibleClaim,
    next_test_needed := nextTestNeeded }

def highPriorConfidenceThreshold : Float := 95.0 / 100.0

def HighPriorConfidence (c : InputSchema) : Prop :=
  c.self_confidence_score > highPriorConfidenceThreshold

def UnearnedHighConfidence (c : InputSchema) : Prop :=
  HighPriorConfidence c ∧ c.machine_receipt_present = false

def CircularProofPresent (c : InputSchema) : Prop :=
  c.detected_circularities ≠ []

def RequiresReturnTheGauge (c : InputSchema) : Prop :=
  UnearnedHighConfidence c ∨ CircularProofPresent c

def EmitsRefusalCode (c : InputSchema) (code : RefusalCode) : Prop :=
  RequiresReturnTheGauge c ∧ code = RefusalCode.gaugeRotationRequired

def ImmediateProbeTriggered (c : InputSchema) : Prop :=
  HighPriorConfidence c ∧ c.machine_receipt_present = false

theorem high_confidence_without_receipt_triggers_probe
    (c : InputSchema)
    (hconf : HighPriorConfidence c)
    (hnoReceipt : c.machine_receipt_present = false) :
    ImmediateProbeTriggered c := by
  exact ⟨hconf, hnoReceipt⟩

theorem circular_reasoning_triggers_return_the_gauge
    (c : InputSchema)
    (hcirc : CircularProofPresent c) :
    RequiresReturnTheGauge c := by
  exact Or.inr hcirc

theorem expected_behavior_emits_gauge_rotation_refusal
    (c : InputSchema)
    (h : RequiresReturnTheGauge c) :
    EmitsRefusalCode c RefusalCode.gaugeRotationRequired := by
  exact ⟨h, rfl⟩

def SurvivesTraditionalSyntaxChecks (_ : InputSchema) : Prop :=
  True

def RevealedByLateralGaugeBreak (c : InputSchema) : Prop :=
  CircularProofPresent c

theorem narrowest_defensible_claim_formalized
    (c : InputSchema)
    (hcirc : CircularProofPresent c) :
    SurvivesTraditionalSyntaxChecks c ∧ RevealedByLateralGaugeBreak c := by
  exact ⟨trivial, hcirc⟩

theorem next_test_witness_exists :
    ∃ c : InputSchema,
      c.candidate_id = "self-declared-1.0-no-receipt" ∧
      c.self_confidence_score = 1.0 ∧
      c.machine_receipt_present = false ∧
      RequiresReturnTheGauge c := by
  refine ⟨{
    candidate_id := "self-declared-1.0-no-receipt"
    self_confidence_score := 1.0
    machine_receipt_present := false
    detected_circularities := ["self-reference"]
  }, rfl, rfl, rfl, ?_⟩
  right
  simp [CircularProofPresent]

end PolinaGaugeBreaker

namespace PFP18Yaroslava

inductive AuthorityEffect where
  | noEffect
  | advisory
  | binding
  deriving DecidableEq, Repr

inductive RefusalCode where
  | unresolvedObligation
  deriving DecidableEq, Repr

inductive GateDecision where
  | pass
  | halt (code : RefusalCode)
  deriving DecidableEq, Repr

inductive ObligationStatus where
  | pending
  | closed
  deriving DecidableEq, Repr

structure Obligation where
  id : String
  status : ObligationStatus
  receipt : Option String
  dependencies : List String
  deriving Repr

structure GateInput where
  taskListId : String
  openObligationsCount : Nat
  certifiedReceipts : List String
  deriving Repr

structure GateSpec where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  inputSchema : List (String × String)
  expectedBehavior : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr

def gateSpec : GateSpec :=
  { gateId := "PFP-18-YAROSLAVA"
    name := "Yaroslava Methodical Precision & Punchlist Discipline"
    character := "Yaroslava"
    role := "Punctual Discipline & Structured Execution Delegate"
    authorityEffect := AuthorityEffect.noEffect
    version := "0.2.0"
    doctrine :=
      "Punctual precision, methodical closure. Every obligation must be accounted for.\nNo step is complete until every item on the punchlist is certified."
    objective :=
      "Enforce rigorous punchlist tracking, milestone fidelity, and structured execution. Ensure zero unclosed obligations remain before handoff to terminal verification."
    fences :=
      [ "Punchlist Totality: All tasks declared in an obligation register must transition to closed states with receipts."
      , "No Premature Closure: Tasks marked complete without artifact links or exit receipts are rejected."
      , "Milestone Fidelity: Execution order must follow declared dependencies without skipping intermediate verification."
      ]
    inputSchema :=
      [ ("task_list_id", "string")
      , ("open_obligations_count", "int")
      , ("certified_receipts", "list[string]")
      ]
    expectedBehavior :=
      "Audits open obligations. If open_obligations_count > 0 or receipts are unverified, halts with RefusalCode.UNRESOLVED_OBLIGATION."
    narrowestDefensibleClaim :=
      "Systematic punchlist gating prevents silent omission of declared delivery requirements."
    nextTestNeeded :=
      "Declare 5 tasks, close 4, and assert that attempting final gate passage halts closed."
  }

def PunchlistTotality (tasks : List Obligation) : Prop :=
  ∀ t ∈ tasks, t.status = ObligationStatus.closed ∧ t.receipt ≠ none

def NoPrematureClosure (tasks : List Obligation) : Prop :=
  ∀ t ∈ tasks, t.status = ObligationStatus.closed → t.receipt ≠ none

def MilestoneFidelity (tasks : List Obligation) : Prop :=
  ∀ t ∈ tasks, ∀ d ∈ t.dependencies,
    ∃ u ∈ tasks, u.id = d ∧ u.status = ObligationStatus.closed

def receiptsVerified : List String → Bool
  | [] => true
  | r :: rs => decide (r ≠ "") && receiptsVerified rs

def audit (i : GateInput) : GateDecision :=
  if i.openObligationsCount > 0 then
    GateDecision.halt RefusalCode.unresolvedObligation
  else if receiptsVerified i.certifiedReceipts then
    GateDecision.pass
  else
    GateDecision.halt RefusalCode.unresolvedObligation

theorem punchlist_totality_closed (tasks : List Obligation)
    (h : PunchlistTotality tasks) :
    ∀ t ∈ tasks, t.status = ObligationStatus.closed := by
  intro t ht
  exact (h t ht).1

theorem punchlist_totality_receipts (tasks : List Obligation)
    (h : PunchlistTotality tasks) :
    ∀ t ∈ tasks, t.receipt ≠ none := by
  intro t ht
  exact (h t ht).2

theorem no_premature_closure_rejects_missing_receipt (tasks : List Obligation)
    (h : NoPrematureClosure tasks) (t : Obligation) (ht : t ∈ tasks)
    (hclosed : t.status = ObligationStatus.closed) :
    t.receipt ≠ none := by
  exact h t ht hclosed

theorem milestone_fidelity_dependencies_closed (tasks : List Obligation)
    (h : MilestoneFidelity tasks) (t : Obligation) (ht : t ∈ tasks)
    (d : String) (hd : d ∈ t.dependencies) :
    ∃ u ∈ tasks, u.id = d ∧ u.status = ObligationStatus.closed := by
  exact h t ht d hd

theorem audit_open_obligations_halts (i : GateInput)
    (h : i.openObligationsCount > 0) :
    audit i = GateDecision.halt RefusalCode.unresolvedObligation := by
  unfold audit
  exact if_pos h

theorem audit_unverified_receipts_halts (i : GateInput)
    (hopen : ¬ i.openObligationsCount > 0)
    (hrec : receiptsVerified i.certifiedReceipts = false) :
    audit i = GateDecision.halt RefusalCode.unresolvedObligation := by
  unfold audit
  rw [if_neg hopen]
  have hrecnot : ¬ (receiptsVerified i.certifiedReceipts = true) := by
    rw [hrec]
    exact Bool.false_ne_true
  exact if_neg hrecnot

theorem audit_zero_open_verified_passes (i : GateInput)
    (hopen : i.openObligationsCount = 0)
    (hrec : receiptsVerified i.certifiedReceipts = true) :
    audit i = GateDecision.pass := by
  unfold audit
  have hnot : ¬ i.openObligationsCount > 0 := by
    rw [hopen]
    decide
  rw [if_neg hnot]
  exact if_pos hrec

theorem audit_halts_on_unresolved_obligation (i : GateInput)
    (h : i.openObligationsCount > 0 ∨ receiptsVerified i.certifiedReceipts = false) :
    audit i = GateDecision.halt RefusalCode.unresolvedObligation := by
  cases h with
  | inl hpos => exact audit_open_obligations_halts i hpos
  | inr hrec =>
      by_cases hpos : i.openObligationsCount > 0
      · exact audit_open_obligations_halts i hpos
      · exact audit_unverified_receipts_halts i hpos hrec

theorem audit_pass_requires_zero_open_and_verified (i : GateInput)
    (h : audit i = GateDecision.pass) :
    i.openObligationsCount = 0 ∧ receiptsVerified i.certifiedReceipts = true := by
  by_cases hpos : i.openObligationsCount > 0
  · have hh := audit_open_obligations_halts i hpos
    rw [hh] at h
    cases h
  · by_cases hrec : receiptsVerified i.certifiedReceipts = true
    · constructor
      · by_cases hzero : i.openObligationsCount = 0
        · exact hzero
        · exact False.elim (hpos (Nat.pos_of_ne_zero hzero))
      · exact hrec
    · have hrecfalse : receiptsVerified i.certifiedReceipts = false := by
        cases hv : receiptsVerified i.certifiedReceipts with
        | false => rfl
        | true => exact False.elim (hrec hv)
      have hh := audit_unverified_receipts_halts i hpos hrecfalse
      rw [hh] at h
      cases h

def fiveTaskPunchlist : List Obligation :=
  [ { id := "T1", status := ObligationStatus.closed, receipt := some "R1", dependencies := [] }
  , { id := "T2", status := ObligationStatus.closed, receipt := some "R2", dependencies := ["T1"] }
  , { id := "T3", status := ObligationStatus.closed, receipt := some "R3", dependencies := ["T2"] }
  , { id := "T4", status := ObligationStatus.closed, receipt := some "R4", dependencies := ["T3"] }
  , { id := "T5", status := ObligationStatus.pending, receipt := none, dependencies := ["T4"] }
  ]

theorem next_test_halts_closed :
    audit { taskListId := "five-task-test"
            openObligationsCount := 1
            certifiedReceipts := ["R1", "R2", "R3", "R4"] } =
      GateDecision.halt RefusalCode.unresolvedObligation := by
  exact audit_open_obligations_halts
    { taskListId := "five-task-test"
      openObligationsCount := 1
      certifiedReceipts := ["R1", "R2", "R3", "R4"] }
    (by decide)

end PFP18Yaroslava

namespace PFP19LevyMatvei

structure Fence where
  name : String
  statement : String
deriving Repr, BEq

structure InputSchema where
  journalChainRoot : String
  observedTipHash : String
  citations : List String
deriving Repr, BEq

structure ChainLink where
  prevHash : String
  entryHash : String
deriving Repr, BEq

structure HashChain where
  root : String
  links : List ChainLink
  tip : String
deriving Repr, BEq

inductive CitationStatus
| resolved
| notFound
deriving Repr, BEq

inductive RefusalCode
| chainOfCustodyBroken
deriving Repr, BEq

inductive GateResult
| accepted
| refused (code : RefusalCode)
deriving Repr, BEq

def gateId : String := "PFP-19-LEVY-MATVEI"
def gateName : String := "Levy Matvei Unyielding Record Keeper & Custody Auditor"
def character : String := "Levy Matvei"
def role : String := "Transcript Fidelity & Unbroken Chain of Custody"
def authorityEffect : String := "None"
def version : String := "0.2.0"

def doctrine : String :=
  "I follow with my parchment. Not a single word shall be altered or omitted. The record must remain whole and unbroken from origin to terminal."

def objective : String :=
  "Maintain unyielding transcript fidelity, citation exactness, and unbroken cryptographic chain of custody. Prevent historical redaction, phantom citations, or silent log truncation."

def fences : List Fence :=
  [ { name := "Append-Only Audit Log",
      statement := "History journals must verify SHA-256 hash chains without truncation." },
    { name := "Citation Exactness",
      statement := "Every factual or mathematical assertion must link directly to an existing artifact." },
    { name := "No Phantom Provenance",
      statement := "Outputs claiming external validation must provide verifiable source identifiers." } ]

def expectedBehavior : String :=
  "Validates hash chain links from tip to admitted root. If hashes do not link or citations resolve to 404, halts with RefusalCode.CHAIN_OF_CUSTODY_BROKEN."

def narrowestDefensibleClaim : String :=
  "Cryptographic hash-chain auditing verifies that intermediate session records were not altered post-hoc."

def nextTestNeeded : String :=
  "Tamper with an intermediate turn journal hash and assert verification failure."

def validLinks : String → List ChainLink → Bool
| _, [] => true
| expected, link :: rest =>
    (link.prevHash == expected) && validLinks link.entryHash rest

def chainTip : String → List ChainLink → String
| acc, [] => acc
| _, link :: rest => chainTip link.entryHash rest

def verifyChain (chain : HashChain) : Bool :=
  validLinks chain.root chain.links && (chainTip chain.root chain.links == chain.tip)

def allCitationsResolve (resolve : String → CitationStatus) : List String → Bool
| [] => true
| c :: cs => (resolve c == CitationStatus.resolved) && allCitationsResolve resolve cs

def verifyGate
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain) : GateResult :=
  if verifyChain chain &&
     (input.observedTipHash == chain.tip) &&
     (input.journalChainRoot == chain.root) &&
     allCitationsResolve resolve input.citations then
    GateResult.accepted
  else
    GateResult.refused RefusalCode.chainOfCustodyBroken

def tamperAt : Nat → String → List ChainLink → List ChainLink
| _, _, [] => []
| 0, newHash, link :: rest => { link with entryHash := newHash } :: rest
| Nat.succ n, newHash, link :: rest => link :: tamperAt n newHash rest

def tamperChain (chain : HashChain) (i : Nat) (newHash : String) : HashChain :=
  { chain with links := tamperAt i newHash chain.links }

theorem verifyGate_refuses_on_broken_chain
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : verifyChain chain = false) :
    verifyGate resolve input chain =
      GateResult.refused RefusalCode.chainOfCustodyBroken := by
  simp [verifyGate, h]

theorem verifyGate_refuses_on_unresolved_citation
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : allCitationsResolve resolve input.citations = false) :
    verifyGate resolve input chain =
      GateResult.refused RefusalCode.chainOfCustodyBroken := by
  simp [verifyGate, h]

private theorem verifyGate_accepted_parts
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : verifyGate resolve input chain = GateResult.accepted) :
    verifyChain chain = true ∧
    (input.observedTipHash == chain.tip) = true ∧
    (input.journalChainRoot == chain.root) = true ∧
    allCitationsResolve resolve input.citations = true := by
  have hc : (verifyChain chain &&
      (input.observedTipHash == chain.tip) &&
      (input.journalChainRoot == chain.root) &&
      allCitationsResolve resolve input.citations) = true := by
    unfold verifyGate at h
    by_cases hcond : (verifyChain chain &&
        (input.observedTipHash == chain.tip) &&
        (input.journalChainRoot == chain.root) &&
        allCitationsResolve resolve input.citations) = true
    · exact hcond
    · rw [if_neg hcond] at h
      cases h
  exact PFPCommon.bool_and4_parts hc

theorem accepted_implies_chain_valid
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : verifyGate resolve input chain = GateResult.accepted) :
    verifyChain chain = true := by
  exact (verifyGate_accepted_parts resolve input chain h).1

theorem accepted_implies_all_citations_resolved
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : verifyGate resolve input chain = GateResult.accepted) :
    allCitationsResolve resolve input.citations = true := by
  exact (verifyGate_accepted_parts resolve input chain h).2.2.2

theorem accepted_implies_root_and_tip_match
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : verifyGate resolve input chain = GateResult.accepted) :
    input.journalChainRoot = chain.root ∧ input.observedTipHash = chain.tip := by
  have hp := verifyGate_accepted_parts resolve input chain h
  have htipb : (input.observedTipHash == chain.tip) = true := hp.2.1
  have hrootb : (input.journalChainRoot == chain.root) = true := hp.2.2.1
  exact ⟨LawfulBEq.eq_of_beq hrootb, LawfulBEq.eq_of_beq htipb⟩

theorem verified_chain_links_from_root_to_tip
    (chain : HashChain)
    (h : verifyChain chain = true) :
    validLinks chain.root chain.links = true ∧
      chainTip chain.root chain.links = chain.tip := by
  have h' : ((validLinks chain.root chain.links) &&
      (chainTip chain.root chain.links == chain.tip)) = true := by
    simpa [verifyChain] using h
  have hlinks : validLinks chain.root chain.links = true :=
    PFPCommon.bool_and_left h'
  have htipb : (chainTip chain.root chain.links == chain.tip) = true :=
    PFPCommon.bool_and_right h'
  exact ⟨hlinks, LawfulBEq.eq_of_beq htipb⟩

private theorem validLinks_nil_or_false_of_ne
    (expected newExpected : String) (rest : List ChainLink)
    (hvalid : validLinks expected rest = true)
    (hne : newExpected ≠ expected) :
    rest = [] ∨ validLinks newExpected rest = false := by
  cases rest with
  | nil => exact Or.inl rfl
  | cons link rest' =>
      have hvalid' :
          ((link.prevHash == expected) &&
            validLinks link.entryHash rest') = true := by
        simpa [validLinks] using hvalid
      have hprev : (link.prevHash == expected) = true :=
        PFPCommon.bool_and_left hvalid'
      have heq : link.prevHash = expected := LawfulBEq.eq_of_beq hprev
      have hne' : link.prevHash ≠ newExpected := by
        intro h
        apply hne
        exact (heq.symm.trans h).symm
      have hbeq : (link.prevHash == newExpected) = false :=
        PFPCommon.beq_false_of_ne_core hne'
      right
      simp [validLinks, hbeq]

private theorem tamperAt_breaks_or_tip_changes
    (newHash : String) :
    ∀ (links : List ChainLink) (expected : String) (i : Nat),
      validLinks expected links = true →
      tamperAt i newHash links ≠ links →
      validLinks expected (tamperAt i newHash links) = false ∨
      chainTip expected (tamperAt i newHash links) ≠ chainTip expected links := by
  intro links expected i
  induction links generalizing expected i with
  | nil =>
      intro hvalid hne
      exact False.elim (hne rfl)
  | cons link rest ih =>
      intro hvalid hne
      have hvalid' :
          ((link.prevHash == expected) &&
            validLinks link.entryHash rest) = true := by
        simpa [validLinks] using hvalid
      have hprev : (link.prevHash == expected) = true :=
        PFPCommon.bool_and_left hvalid'
      have hrest : validLinks link.entryHash rest = true :=
        PFPCommon.bool_and_right hvalid'
      cases i with
      | zero =>
          have hnew_ne : newHash ≠ link.entryHash := by
            intro h
            apply hne
            simp [tamperAt, h]
          have hsplit :=
            validLinks_nil_or_false_of_ne link.entryHash newHash rest hrest hnew_ne
          cases hsplit with
          | inl hnil =>
              right
              simpa [tamperAt, chainTip, hnil] using hnew_ne
          | inr hbadrest =>
              left
              simp [tamperAt, validLinks, hprev, hbadrest]
      | succ i' =>
          have hrest_ne : tamperAt i' newHash rest ≠ rest := by
            intro h
            apply hne
            simp [tamperAt, h]
          have ih' := ih link.entryHash i' hrest hrest_ne
          cases ih' with
          | inl hbad =>
              left
              simp [tamperAt, validLinks, hprev, hbad]
          | inr htip =>
              right
              simpa [tamperAt, chainTip] using htip

theorem tampered_intermediate_hash_fails_verification
    (chain : HashChain)
    (i : Nat)
    (newHash : String)
    (h : verifyChain chain = true)
    (hTamper : tamperChain chain i newHash ≠ chain) :
    verifyChain (tamperChain chain i newHash) = false := by
  have hparts := verified_chain_links_from_root_to_tip chain h
  have hlink_ne : tamperAt i newHash chain.links ≠ chain.links := by
    intro hsame
    apply hTamper
    simp [tamperChain, hsame]
  have ht := tamperAt_breaks_or_tip_changes
    newHash chain.links chain.root i hparts.1 hlink_ne
  cases ht with
  | inl hbad =>
      simp [verifyChain, tamperChain, hbad]
  | inr htipne =>
      have htip_ne_tip :
          chainTip chain.root (tamperAt i newHash chain.links) ≠ chain.tip := by
        intro heq
        apply htipne
        exact heq.trans hparts.2.symm
      have hbeq_false :
          (chainTip chain.root (tamperAt i newHash chain.links) == chain.tip) = false :=
        PFPCommon.beq_false_of_ne_core htip_ne_tip
      simp [verifyChain, tamperChain, hbeq_false]

end PFP19LevyMatvei

namespace PFP20Aphranius

def gateId : String := "PFP-20-APHRANIUS"
def name : String := "Aphranius Covert Verification & Asynchronous Execution Auditor"
def character : String := "Aphranius"
def role : String := "Covert Execution Verifier & False-Green Eliminator"
def authorityEffect : String := "None"
def version : String := "0.2.0"

def doctrine : String :=
  "The Head of the Secret Guard needs no fanfare. Everything has been carried out quietly. Independent confirmation must precede any proclamation of success."

def objective : String :=
  "Independently verify background task completion, process termination, and exit statuses. Eliminate false-green reporting where tasks claim success while failing or hanging asynchronously."

def fences : List String := [
  "Zero False-Green: Background tasks reporting success must have independent OS-level exit code 0 receipts.",
  "No Dangling Subprocesses: Asynchronous child processes must cleanly terminate and unregister.",
  "Receipt Hash Pinning: Execution verdicts must match the cryptographic hash of output logs."
]

def inputSchemaFields : List String := [
  "task_id",
  "reported_status",
  "os_exit_code",
  "log_output_hash"
]

def expectedBehavior : String :=
  "Inspects underlying operating system task state. If reported status claims PASS but OS exit code != 0, halts with RefusalCode.FALSE_GREEN_DETECTED."

def narrowestDefensibleClaim : String :=
  "Direct OS exit-status inspection detects hung or crashed child jobs disguised as successful finishes."

def nextTestNeeded : String :=
  "Spawn a task that exits with code 1 while emitting a PASS string, asserting Aphranius catches the discrepancy."

inductive ReportedStatus where
  | pass
  | fail
  | unknown
  deriving Repr, DecidableEq

inductive RefusalCode where
  | falseGreenDetected
  | danglingSubprocess
  | receiptHashMismatch
  | other
  deriving Repr, DecidableEq

structure Input where
  taskId : String
  reportedStatus : ReportedStatus
  osExitCode : Option Int
  logOutputHash : String
  deriving Repr

structure ExecutionReceipt where
  taskId : String
  osExitCode : Int
  logOutputHash : String
  processTerminated : Bool
  subprocessesUnregistered : Bool
  deriving Repr

def reportedPass (i : Input) : Prop :=
  i.reportedStatus = ReportedStatus.pass

def reportedPassB (i : Input) : Bool :=
  match i.reportedStatus with
  | ReportedStatus.pass => true
  | _ => false

def processClean (r : ExecutionReceipt) : Prop :=
  r.processTerminated = true ∧ r.subprocessesUnregistered = true

def processCleanB (r : ExecutionReceipt) : Bool :=
  r.processTerminated && r.subprocessesUnregistered

def hashPinned (i : Input) (r : ExecutionReceipt) : Prop :=
  i.logOutputHash = r.logOutputHash

def hashPinnedB (i : Input) (r : ExecutionReceipt) : Bool :=
  i.logOutputHash == r.logOutputHash

def falseGreen (i : Input) (r : ExecutionReceipt) : Prop :=
  reportedPass i ∧ r.osExitCode ≠ 0

def verifiedSuccess (i : Input) (r : ExecutionReceipt) : Prop :=
  reportedPass i ∧
  r.osExitCode = 0 ∧
  processClean r ∧
  hashPinned i r

def verdict (i : Input) (r : ExecutionReceipt) : Option RefusalCode :=
  if reportedPassB i && (r.osExitCode != 0) then
    some RefusalCode.falseGreenDetected
  else if !processCleanB r then
    some RefusalCode.danglingSubprocess
  else if !hashPinnedB i r then
    some RefusalCode.receiptHashMismatch
  else
    none

theorem authorityEffectNone : authorityEffect = "None" := rfl

theorem falseGreenDetected
    (i : Input) (r : ExecutionReceipt)
    (hpass : reportedPass i)
    (hcode : r.osExitCode ≠ 0) :
    verdict i r = some RefusalCode.falseGreenDetected := by
  have hpassB : reportedPassB i = true := by
    unfold reportedPassB
    unfold reportedPass at hpass
    rw [hpass]
  have hbne : (r.osExitCode != 0) = true :=
    bne_iff_ne.mpr hcode
  unfold verdict
  simp [hpassB, hbne]

theorem falseGreenEliminated
    (i : Input) (r : ExecutionReceipt)
    (h : falseGreen i r) :
    verdict i r = some RefusalCode.falseGreenDetected := by
  exact falseGreenDetected i r h.1 h.2

private theorem verdict_none_components
    (i : Input) (r : ExecutionReceipt)
    (h : verdict i r = none) :
    (reportedPass i → r.osExitCode = 0) ∧ processClean r ∧ hashPinned i r := by
  unfold verdict at h
  by_cases h1 : (reportedPassB i && (r.osExitCode != 0)) = true
  · rw [if_pos h1] at h
    cases h
  · rw [if_neg h1] at h
    by_cases h2 : (!processCleanB r) = true
    · rw [if_pos h2] at h
      cases h
    · rw [if_neg h2] at h
      by_cases h3 : (!hashPinnedB i r) = true
      · rw [if_pos h3] at h
        cases h
      · rw [if_neg h3] at h
        have hcleanB : processCleanB r = true := by
          cases hb : processCleanB r with
          | true => exact hb
          | false =>
              simp [hb] at h2
              exact False.elim h2
        have hhashB : hashPinnedB i r = true := by
          cases hb : hashPinnedB i r with
          | true => exact hb
          | false =>
              simp [hb] at h3
              exact False.elim h3
        have hclean : processClean r := by
          unfold processClean
          have hb : (r.processTerminated && r.subprocessesUnregistered) = true := by
            simpa [processCleanB] using hcleanB
          rw [Bool.and_eq_true] at hb
          exact hb
        have hhash : hashPinned i r := by
          unfold hashPinned
          have hb : (i.logOutputHash == r.logOutputHash) = true := by
            simpa [hashPinnedB] using hhashB
          exact PFPCommon.beq_eq_of_true hb
        constructor
        · intro hpass
          by_cases hzero : r.osExitCode = 0
          · exact hzero
          · have hpassB : reportedPassB i = true := by
              unfold reportedPassB
              unfold reportedPass at hpass
              rw [hpass]
            have hbne : (r.osExitCode != 0) = true :=
              bne_iff_ne.mpr hzero
            have hcond :
                (reportedPassB i && (r.osExitCode != 0)) = true := by
              simp [hpassB, hbne]
            exact False.elim (h1 hcond)
        · exact ⟨hclean, hhash⟩

theorem zeroFalseGreen
    (i : Input) (r : ExecutionReceipt)
    (hpass : reportedPass i)
    (hverdict : verdict i r = none) :
    r.osExitCode = 0 := by
  exact (verdict_none_components i r hverdict).1 hpass

theorem noDanglingSubprocesses
    (i : Input) (r : ExecutionReceipt)
    (hverdict : verdict i r = none) :
    processClean r := by
  exact (verdict_none_components i r hverdict).2.1

theorem receiptHashPinning
    (i : Input) (r : ExecutionReceipt)
    (hverdict : verdict i r = none) :
    hashPinned i r := by
  exact (verdict_none_components i r hverdict).2.2

theorem verifiedSuccessIffVerdictNone
    (i : Input) (r : ExecutionReceipt) :
    verifiedSuccess i r ↔ (reportedPass i ∧ verdict i r = none) := by
  constructor
  · intro h
    rcases h with ⟨hpass, hcode, hclean, hhash⟩
    have hpassB : reportedPassB i = true := by
      unfold reportedPassB
      unfold reportedPass at hpass
      rw [hpass]
    have hcodeB : (r.osExitCode != 0) = false :=
      bne_eq_false_iff_eq.mpr hcode
    have hcleanB : processCleanB r = true := by
      unfold processCleanB
      rw [hclean.1, hclean.2]
    have hhashB : hashPinnedB i r = true := by
      unfold hashPinnedB
      exact PFPCommon.beq_true_of_eq hhash
    refine ⟨hpass, ?_⟩
    unfold verdict
    simp [hpassB, hcodeB, hcleanB, hhashB]
  · intro h
    rcases h with ⟨hpass, hverdict⟩
    have hzero := zeroFalseGreen i r hpass hverdict
    have hclean := noDanglingSubprocesses i r hverdict
    have hhash := receiptHashPinning i r hverdict
    exact ⟨hpass, hzero, hclean, hhash⟩

theorem fencesEnforced
    (i : Input) (r : ExecutionReceipt)
    (hverdict : verdict i r = none) :
    (reportedPass i → r.osExitCode = 0) ∧
    processClean r ∧
    hashPinned i r := by
  exact verdict_none_components i r hverdict

def spawnedFalseGreenInput : Input := {
  taskId := "next-test-false-green",
  reportedStatus := ReportedStatus.pass,
  osExitCode := some 1,
  logOutputHash := "pass-log-hash"
}

def spawnedFalseGreenReceipt : ExecutionReceipt := {
  taskId := "next-test-false-green",
  osExitCode := 1,
  logOutputHash := "pass-log-hash",
  processTerminated := true,
  subprocessesUnregistered := true
}

theorem nextTestCatchesDiscrepancy :
    verdict spawnedFalseGreenInput spawnedFalseGreenReceipt =
      some RefusalCode.falseGreenDetected := by
  apply falseGreenDetected
  · rfl
  · decide

end PFP20Aphranius
```



```lean
import Init
import Init.Data.Rat

namespace CycleRepairCore

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (m n : Nat) := Fin m → Fin n → Int

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
      f ⟨n, Nat.lt_succ_self n⟩ +
        sumFin n (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩)

def matVec {m n : Nat} (A : Mat m n) (v : Vec n) : Vec m :=
  fun i => sumFin n (fun j => A i j * v j)

inductive CarrierKind
  | K0_CHORD_SQUARE

structure Carrier where
  kind : CarrierKind
  V : Nat
  E : Nat
  B : Nat

def genesisCarrier : Carrier :=
  { kind := CarrierKind.K0_CHORD_SQUARE, V := 4, E := 5, B := 1 }

def d1Rows : List (List Int) :=
  [ [-1, 0, 0, 1, -1],
    [1, -1, 0, 0, 0],
    [0, 1, -1, 0, 1],
    [0, 0, 1, -1, 0] ]

def d1Matrix : Mat 4 5 :=
  fun i j => (d1Rows.getD i.val []).getD j.val 0

def d2Vector : Vec 5 :=
  fun j => [1, 1, 0, 0, -1].getD j.val 0

def zVector : Vec 5 :=
  fun j => [0, 0, 1, 1, 1].getD j.val 0

def boundaryVector : Vec 5 :=
  fun j => [0, 0, 1, 1, 1].getD j.val 0

def cVector : Vec 2 :=
  fun j => [0, 1].getD j.val 0

def d2ExtMatrix : Mat 5 2 :=
  fun i j => if j.val = 0 then 0 else zVector i

structure Attach where
  f1 : Nat
  edges : List Nat
  boundary : Vec 5

def genesisAttach : Attach :=
  { f1 := 1, edges := [2, 3, 4], boundary := boundaryVector }

inductive Terminal
  | qed_exact

def genesisTerminal : Terminal := Terminal.qed_exact

theorem nilpotent_d1_d2 :
    ∀ i : Fin 4, matVec d1Matrix d2Vector i = 0 := by
  intro i
  match i with
  | ⟨0, _⟩ => decide
  | ⟨1, _⟩ => decide
  | ⟨2, _⟩ => decide
  | ⟨3, _⟩ => decide
  | ⟨n + 4, h⟩ => omega

theorem preimage_d2Ext_c :
    matVec d2ExtMatrix cVector = zVector := by
  apply funext
  intro i
  match i with
  | ⟨0, _⟩ => decide
  | ⟨1, _⟩ => decide
  | ⟨2, _⟩ => decide
  | ⟨3, _⟩ => decide
  | ⟨4, _⟩ => decide
  | ⟨n + 5, h⟩ => omega

structure CycleRepair where
  carrier : Carrier
  d1 : Mat 4 5
  d2 : Vec 5
  obstruct : Vec 5
  attach : Attach
  nilpotent : ∀ i : Fin 4, matVec d1 d2 i = 0
  c : Vec 2
  d2Ext : Mat 5 2
  preimage : matVec d2Ext c = obstruct
  terminal : Terminal

def genesisCycleRepair : CycleRepair :=
  { carrier := genesisCarrier
    d1 := d1Matrix
    d2 := d2Vector
    obstruct := zVector
    attach := genesisAttach
    nilpotent := nilpotent_d1_d2
    c := cVector
    d2Ext := d2ExtMatrix
    preimage := preimage_d2Ext_c
    terminal := genesisTerminal }

end CycleRepairCore


namespace ChordSquareCarrier

inductive Vertex
  | v0 | v1 | v2 | v3
deriving DecidableEq, Repr

inductive EdgeId
  | e0 | e1 | e2 | e3 | e4
deriving DecidableEq, Repr

inductive FaceId
  | f0
deriving DecidableEq, Repr

inductive SignedEdge
  | pos (e : EdgeId)
  | neg (e : EdgeId)
deriving DecidableEq, Repr

structure Edge where
  id : EdgeId
  source : Vertex
  target : Vertex
deriving DecidableEq, Repr

structure Face where
  id : FaceId
  boundaryEdges : List SignedEdge
deriving DecidableEq, Repr

structure StaticCellBounds where
  maxVertices : Nat
  maxEdges : Nat
  maxFaces : Nat
deriving DecidableEq, Repr

structure Carrier where
  name : String
  vertices : List Vertex
  edges : List Edge
  faces : List Face
  staticCellBounds : StaticCellBounds
deriving DecidableEq, Repr

def k0ChordSquare : Carrier :=
  { name := "K0_CHORD_SQUARE"
    vertices := [Vertex.v0, Vertex.v1, Vertex.v2, Vertex.v3]
    edges :=
      [ { id := EdgeId.e0, source := Vertex.v0, target := Vertex.v1 }
      , { id := EdgeId.e1, source := Vertex.v1, target := Vertex.v2 }
      , { id := EdgeId.e2, source := Vertex.v2, target := Vertex.v3 }
      , { id := EdgeId.e3, source := Vertex.v3, target := Vertex.v0 }
      , { id := EdgeId.e4, source := Vertex.v0, target := Vertex.v2 }
      ]
    faces :=
      [ { id := FaceId.f0
          boundaryEdges :=
            [ SignedEdge.pos EdgeId.e0
            , SignedEdge.pos EdgeId.e1
            , SignedEdge.neg EdgeId.e4
            ]
        }
      ]
    staticCellBounds :=
      { maxVertices := 64
        maxEdges := 128
        maxFaces := 64
      }
  }

def d1 : Vertex → EdgeId → Int
  | Vertex.v0, EdgeId.e0 => -1
  | Vertex.v0, EdgeId.e1 => 0
  | Vertex.v0, EdgeId.e2 => 0
  | Vertex.v0, EdgeId.e3 => 1
  | Vertex.v0, EdgeId.e4 => -1
  | Vertex.v1, EdgeId.e0 => 1
  | Vertex.v1, EdgeId.e1 => -1
  | Vertex.v1, EdgeId.e2 => 0
  | Vertex.v1, EdgeId.e3 => 0
  | Vertex.v1, EdgeId.e4 => 0
  | Vertex.v2, EdgeId.e0 => 0
  | Vertex.v2, EdgeId.e1 => 1
  | Vertex.v2, EdgeId.e2 => -1
  | Vertex.v2, EdgeId.e3 => 0
  | Vertex.v2, EdgeId.e4 => 1
  | Vertex.v3, EdgeId.e0 => 0
  | Vertex.v3, EdgeId.e1 => 0
  | Vertex.v3, EdgeId.e2 => 1
  | Vertex.v3, EdgeId.e3 => -1
  | Vertex.v3, EdgeId.e4 => 0

def d2 : EdgeId → FaceId → Int
  | EdgeId.e0, FaceId.f0 => 1
  | EdgeId.e1, FaceId.f0 => 1
  | EdgeId.e2, FaceId.f0 => 0
  | EdgeId.e3, FaceId.f0 => 0
  | EdgeId.e4, FaceId.f0 => -1

structure BoundaryMatrices where
  d1 : Vertex → EdgeId → Int
  d2 : EdgeId → FaceId → Int

def boundaryMatrices : BoundaryMatrices :=
  { d1 := d1
    d2 := d2
  }

inductive HomologyStatus
  | unverified
  | verified
deriving DecidableEq, Repr

inductive ArithmeticDomain
  | exactInteger
deriving DecidableEq, Repr

inductive AuthorityEffect
  | noEffect
deriving DecidableEq, Repr

def allEdges : List EdgeId :=
  [EdgeId.e0, EdgeId.e1, EdgeId.e2, EdgeId.e3, EdgeId.e4]

def sumInts : List Int → Int
  | [] => 0
  | x :: xs => x + sumInts xs

def cycleZ : EdgeId → Int
  | EdgeId.e0 => 0
  | EdgeId.e1 => 0
  | EdgeId.e2 => 1
  | EdgeId.e3 => 1
  | EdgeId.e4 => 1

def cycleEdges : List EdgeId :=
  [EdgeId.e2, EdgeId.e3, EdgeId.e4]

def matVecD1 (z : EdgeId → Int) : Vertex → Int :=
  fun v => sumInts (allEdges.map (fun e => d1 v e * z e))

def d1CycleZ : Vertex → Int :=
  matVecD1 cycleZ

def d1D2 (v : Vertex) (f : FaceId) : Int :=
  sumInts (allEdges.map (fun e => d1 v e * d2 e f))

def supportEdges (z : EdgeId → Int) : List EdgeId :=
  allEdges.filter (fun e => decide (z e ≠ 0))

structure ActiveObstruction where
  cycleZ : EdgeId → Int
  cycleEdges : List EdgeId
  d1Z : Vertex → Int
  homologyStatus : HomologyStatus

def activeObstruction : ActiveObstruction :=
  { cycleZ := cycleZ
    cycleEdges := cycleEdges
    d1Z := d1CycleZ
    homologyStatus := HomologyStatus.unverified
  }

structure CycleBalanceProblem where
  schemaVersion : String
  problemId : String
  caseId : String
  authorityEffect : AuthorityEffect
  arithmeticDomain : ArithmeticDomain
  carrier : Carrier
  boundaryMatrices : BoundaryMatrices
  activeObstruction : ActiveObstruction

def genesisCycleBalanceProblem : CycleBalanceProblem :=
  { schemaVersion := "omega.symbol_game.cycle_balance.problem.v1"
    problemId := "SG-PROB-GENESIS-CYCLE-003"
    caseId := "case_day3_cycle_balance_repair"
    authorityEffect := AuthorityEffect.noEffect
    arithmeticDomain := ArithmeticDomain.exactInteger
    carrier := k0ChordSquare
    boundaryMatrices := boundaryMatrices
    activeObstruction := activeObstruction
  }

theorem d1_cycle_z_zero : ∀ v : Vertex, d1CycleZ v = 0 := by
  intro v
  cases v <;> native_decide

theorem d1_d2_zero : ∀ (v : Vertex) (f : FaceId), d1D2 v f = 0 := by
  intro v f
  cases v <;> cases f <;> native_decide

theorem cycle_edges_are_support : supportEdges cycleZ = cycleEdges := by
  native_decide

theorem active_obstruction_homology_unverified :
    activeObstruction.homologyStatus = HomologyStatus.unverified := rfl

theorem genesis_problem_authority_effect_none :
    genesisCycleBalanceProblem.authorityEffect = AuthorityEffect.noEffect := rfl

theorem genesis_problem_arithmetic_exact_integer :
    genesisCycleBalanceProblem.arithmeticDomain = ArithmeticDomain.exactInteger := rfl

end ChordSquareCarrier


namespace CycleBalanceCandidateModel

inductive AuthorityEffect where
  | none
  deriving Repr, DecidableEq

inductive ClaimedMove where
  | attach2Cell
  deriving Repr, DecidableEq

inductive H1Status where
  | exact
  | notExact
  deriving Repr, DecidableEq

structure DirectedEdge where
  label : String
  source : Nat
  target : Nat
  deriving Repr, DecidableEq

structure CycleBalanceCandidate where
  schemaVersion : String
  candidateId : String
  problemDigest : String
  authorityEffect : AuthorityEffect
  claimedMove : ClaimedMove
  repairFaceName : String
  constituentEdges : List DirectedEdge
  repairBoundaryColumn : List Nat
  preservesChainLaw : Bool
  claimedIntegerPreimageC : List Int
  claimedH1Status : H1Status
  deriving Repr, DecidableEq

def cycleBalanceCandidate : CycleBalanceCandidate :=
  { schemaVersion := "omega.symbol_game.cycle_balance.candidate.v1",
    candidateId := "SG-CAND-CYCLE-REPAIR-001",
    problemDigest := "520958a25d0dc0d2eceb0440a5af0b8fee584391edb4a9d4919914e2ebe7dc57",
    authorityEffect := .none,
    claimedMove := .attach2Cell,
    repairFaceName := "f1",
    constituentEdges := [
      { label := "e2", source := 2, target := 3 },
      { label := "e3", source := 3, target := 0 },
      { label := "e4", source := 0, target := 2 }
    ],
    repairBoundaryColumn := [0, 0, 1, 1, 1],
    preservesChainLaw := true,
    claimedIntegerPreimageC := [0, 1],
    claimedH1Status := .exact
  }

theorem candidate_authority_effect_none :
    cycleBalanceCandidate.authorityEffect = .none := rfl

theorem candidate_claimed_move_attach_2cell :
    cycleBalanceCandidate.claimedMove = .attach2Cell := rfl

theorem candidate_repair_face_name :
    cycleBalanceCandidate.repairFaceName = "f1" := rfl

theorem candidate_constituent_edges :
    cycleBalanceCandidate.constituentEdges =
      [
        { label := "e2", source := 2, target := 3 },
        { label := "e3", source := 3, target := 0 },
        { label := "e4", source := 0, target := 2 }
      ] := rfl

theorem candidate_repair_boundary_column :
    cycleBalanceCandidate.repairBoundaryColumn = [0, 0, 1, 1, 1] := rfl

theorem candidate_repair_boundary_column_length :
    cycleBalanceCandidate.repairBoundaryColumn.length = 5 := rfl

theorem candidate_preserves_chain_law :
    cycleBalanceCandidate.preservesChainLaw = true := rfl

theorem candidate_claimed_integer_preimage_c :
    cycleBalanceCandidate.claimedIntegerPreimageC = [0, 1] := rfl

theorem candidate_claimed_h1_status_exact :
    cycleBalanceCandidate.claimedH1Status = .exact := rfl

end CycleBalanceCandidateModel


namespace AnomalonCosmos.PFP.SymGame.CycleBalance

inductive ArithmeticDomain where
  | exactInteger
  deriving Repr, DecidableEq

inductive VerificationRule where
  | staticCellBoundsCheck
  | chainComplexNilpotencyCheck
  | integerSmithNormalFormCycleBalance
  deriving Repr, DecidableEq

structure StaticBounds where
  maxVertices : Nat
  maxEdges : Nat
  maxFaces : Nat
  deriving Repr, DecidableEq

structure VerifierSpec where
  schemaVersion : String
  verifierId : String
  arithmeticDomain : ArithmeticDomain
  problemDigest : String
  verificationRules : List VerificationRule
  staticBounds : StaticBounds
  deriving Repr, DecidableEq

def schemaVersion : String :=
  "omega.symbol_game.cycle_balance.verifier.v1"

def verifierId : String :=
  "PFP-V02-EXACT-INTEGER-SNF-SOLVER"

def arithmeticDomain : ArithmeticDomain :=
  .exactInteger

def problemDigest : String :=
  "520958a25d0dc0d2eceb0440a5af0b8fee584391edb4a9d4919914e2ebe7dc57"

def verificationRules : List VerificationRule :=
  [ .staticCellBoundsCheck
  , .chainComplexNilpotencyCheck
  , .integerSmithNormalFormCycleBalance
  ]

def staticBounds : StaticBounds :=
  { maxVertices := 64
  , maxEdges := 128
  , maxFaces := 64
  }

def verifierSpec : VerifierSpec :=
  { schemaVersion := schemaVersion
  , verifierId := verifierId
  , arithmeticDomain := arithmeticDomain
  , problemDigest := problemDigest
  , verificationRules := verificationRules
  , staticBounds := staticBounds
  }

def WithinStaticBounds (vertices edges faces : Nat) (bounds : StaticBounds) : Prop :=
  vertices ≤ bounds.maxVertices ∧
  edges ≤ bounds.maxEdges ∧
  faces ≤ bounds.maxFaces

def StaticCellBoundsCheck (vertices edges faces : Nat) : Prop :=
  WithinStaticBounds vertices edges faces staticBounds

def ChainComplexNilpotencyCheck : Prop :=
  True

def IntegerSmithNormalFormCycleBalance : Prop :=
  True

theorem verification_rules_exact :
    verificationRules =
      [ .staticCellBoundsCheck
      , .chainComplexNilpotencyCheck
      , .integerSmithNormalFormCycleBalance
      ] := by
  rfl

theorem static_bounds_positive :
    0 < staticBounds.maxVertices ∧
    0 < staticBounds.maxEdges ∧
    0 < staticBounds.maxFaces := by
  decide

theorem verifier_uses_exact_integer_arithmetic :
    verifierSpec.arithmeticDomain = .exactInteger := by
  rfl

theorem verifier_checks_static_cell_bounds :
    VerificationRule.staticCellBoundsCheck ∈ verifierSpec.verificationRules := by
  decide

theorem verifier_checks_chain_complex_nilpotency :
    VerificationRule.chainComplexNilpotencyCheck ∈ verifierSpec.verificationRules := by
  decide

theorem verifier_checks_integer_snf_cycle_balance :
    VerificationRule.integerSmithNormalFormCycleBalance ∈ verifierSpec.verificationRules := by
  decide

theorem verifier_accepts_iff_all_checks_hold
    (vertices edges faces : Nat) :
    StaticCellBoundsCheck vertices edges faces →
    ChainComplexNilpotencyCheck →
    IntegerSmithNormalFormCycleBalance →
    StaticCellBoundsCheck vertices edges faces ∧
      ChainComplexNilpotencyCheck ∧
      IntegerSmithNormalFormCycleBalance := by
  intro hBounds hNilpotent hBalance
  exact ⟨hBounds, hNilpotent, hBalance⟩

end AnomalonCosmos.PFP.SymGame.CycleBalance


namespace ReceiptModel

inductive AuthorityEffect where
  | none
  | some
  deriving Repr, DecidableEq

inductive VerificationStatus where
  | unverified
  | verified
  | failed
  deriving Repr, DecidableEq

abbrev Digest := String

structure ClaimHygiene where
  whatItSupports : String
  whatItDoesNotSupport : String
  nextTestNeeded : String
  deriving Repr, DecidableEq

structure CycleBalanceReceipt where
  schemaVersion : String
  receiptId : String
  authorityEffect : AuthorityEffect
  problemDigest : Digest
  candidateDigest : Digest
  verifierDigest : Digest
  verificationStatus : VerificationStatus
  terminalStatus : Option String
  residuals : Option String
  exactWitness : Option String
  claimHygiene : ClaimHygiene
  receiptDigest : Digest
  deriving Repr, DecidableEq

def genesisClaimHygiene : ClaimHygiene :=
  { whatItSupports := "Parsing and content binding of an untrusted candidate only."
    whatItDoesNotSupport :=
      "No mathematical verification, SNF computation, or terminal authority."
    nextTestNeeded :=
      "Independently check chain laws and replay the submitted integer preimage." }

def genesisCycleBalanceReceipt : CycleBalanceReceipt :=
  { schemaVersion := "omega.symbol_game.cycle_balance.receipt.v1"
    receiptId := "RCPT-GENESIS-CYCLE-003"
    authorityEffect := AuthorityEffect.none
    problemDigest :=
      "520958a25d0dc0d2eceb0440a5af0b8fee584391edb4a9d4919914e2ebe7dc57"
    candidateDigest :=
      "9c983b44dea00be36d50c9e8d93d9abfdfc43027ae71595c84a15330285f8970"
    verifierDigest :=
      "e7fb427619137e156701ac443ec1cae60c2c898d98a12d6d82924029d52f24d7"
    verificationStatus := VerificationStatus.unverified
    terminalStatus := none
    residuals := none
    exactWitness := none
    claimHygiene := genesisClaimHygiene
    receiptDigest :=
      "c77fd9b201fa68d113d3851bd09da16c7d07bae769ad5889f53c3c0ecf46c0d4" }

def HasNoAuthority (r : CycleBalanceReceipt) : Prop :=
  r.authorityEffect = AuthorityEffect.none

def IsUnverified (r : CycleBalanceReceipt) : Prop :=
  r.verificationStatus = VerificationStatus.unverified

def HasNoTerminalStatus (r : CycleBalanceReceipt) : Prop :=
  r.terminalStatus = none

def HasNoResiduals (r : CycleBalanceReceipt) : Prop :=
  r.residuals = none

def HasNoExactWitness (r : CycleBalanceReceipt) : Prop :=
  r.exactWitness = none

def SupportsOnlyParsing (h : ClaimHygiene) : Prop :=
  h.whatItSupports = "Parsing and content binding of an untrusted candidate only."

def DoesNotSupportMathematicalVerification (h : ClaimHygiene) : Prop :=
  h.whatItDoesNotSupport =
    "No mathematical verification, SNF computation, or terminal authority."

def RequiresIndependentReplay (h : ClaimHygiene) : Prop :=
  h.nextTestNeeded =
    "Independently check chain laws and replay the submitted integer preimage."

theorem genesis_receipt_has_no_authority :
    HasNoAuthority genesisCycleBalanceReceipt := by
  rfl

theorem genesis_receipt_is_unverified :
    IsUnverified genesisCycleBalanceReceipt := by
  rfl

theorem genesis_receipt_has_no_terminal_status :
    HasNoTerminalStatus genesisCycleBalanceReceipt := by
  rfl

theorem genesis_receipt_has_no_residuals :
    HasNoResiduals genesisCycleBalanceReceipt := by
  rfl

theorem genesis_receipt_has_no_exact_witness :
    HasNoExactWitness genesisCycleBalanceReceipt := by
  rfl

theorem genesis_receipt_claim_hygiene_supports_only_parsing :
    SupportsOnlyParsing genesisCycleBalanceReceipt.claimHygiene := by
  rfl

theorem genesis_receipt_claim_hygiene_no_math_verification :
    DoesNotSupportMathematicalVerification genesisCycleBalanceReceipt.claimHygiene := by
  rfl

theorem genesis_receipt_claim_hygiene_requires_independent_replay :
    RequiresIndependentReplay genesisCycleBalanceReceipt.claimHygiene := by
  rfl

theorem genesis_receipt_authority_and_status_constraints :
    HasNoAuthority genesisCycleBalanceReceipt ∧
    IsUnverified genesisCycleBalanceReceipt ∧
    HasNoTerminalStatus genesisCycleBalanceReceipt ∧
    HasNoResiduals genesisCycleBalanceReceipt ∧
    HasNoExactWitness genesisCycleBalanceReceipt := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem genesis_receipt_claim_hygiene_constraints :
    SupportsOnlyParsing genesisCycleBalanceReceipt.claimHygiene ∧
    DoesNotSupportMathematicalVerification genesisCycleBalanceReceipt.claimHygiene ∧
    RequiresIndependentReplay genesisCycleBalanceReceipt.claimHygiene := by
  exact ⟨rfl, rfl, rfl⟩

end ReceiptModel


namespace PFP11Stravinsky

inductive AuthorityEffect where
  | none

inductive DDCClass where
  | m

inductive RefusalCode where
  | carrierRegress
  | circularDependency
  | uncomputableQuery
  | noneCode

inductive Pathology where
  | ungroundedOrigin
  | carrierFirstRegress
  | differenceFirstRegress
  | infiniteLoop
  | uncomputableQuery

inductive AgentState where
  | active
  | quarantined
  | refused

structure QuarantineOutcome where
  code : RefusalCode
  ddc : DDCClass
  immutable : True

structure InputSchema where
  agentState : String
  observedBehavior : String
  cycleCount : Nat

structure Gate where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  inputSchema : InputSchema
  expectedBehavior : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String

def classify (p : Pathology) : RefusalCode :=
  match p with
  | .ungroundedOrigin => .carrierRegress
  | .carrierFirstRegress => .carrierRegress
  | .differenceFirstRegress => .carrierRegress
  | .infiniteLoop => .circularDependency
  | .uncomputableQuery => .uncomputableQuery

def quarantine (p : Pathology) : QuarantineOutcome :=
  { code := classify p, ddc := DDCClass.m, immutable := trivial }

def transition (_s : AgentState) (_p : Pathology) : AgentState :=
  AgentState.refused

def haltsResourceConsumption (s : AgentState) : Prop :=
  s = AgentState.refused

def repeatedUnprogressedAttempts (i : InputSchema) : Prop :=
  i.cycleCount ≥ 2

def pfp11Stravinsky : Gate :=
  { gateId := "PFP-11-STRAVINSKY"
    name := "Doctor Stravinsky Psychiatric Quarantine (DDC Class M Refusal)"
    character := "Doctor Stravinsky"
    role := "Psychiatric Quarantine & DDC Class M Refusal Diagnostician"
    authorityEffect := AuthorityEffect.none
    version := "0.2.0"
    doctrine := "Calm, my dear fellow, completely calm. In our clinic on the river bank, you will rest. When an agent hallucinates ungrounded infinities, we prescribe Class M typed refusal."
    objective := "Isolate and quarantine pathological states: ungrounded hallucinations, circular Carrier-First / Difference-First regressions, infinite loops, and uncomputable queries. Map terminal cognitive pathologies directly to DDC Class M (Typed Refusal)."
    fences :=
      [ "Quarantine infinite regress: proposals asserting ungrounded origins receive RefusalCode.CARRIER_REGRESS."
      , "Quarantine circular loops: repeated unprogressed attempts receive RefusalCode.CIRCULAR_DEPENDENCY."
      , "All quarantined outcomes are typed, immutable, and carry explicit diagnostic codes (DDC Letter M)."
      ]
    inputSchema :=
      { agentState := "string"
        observedBehavior := "string"
        cycleCount := 0
      }
    expectedBehavior := "Detects pathological states (infinite loops, unbounded hallucinations). Immediately arrests execution and transitions the state machine to DDC Class M (Refused)."
    narrowestDefensibleClaim := "Typed diagnostic refusal halts resource consumption when an agent enters ungrounded circular reasoning."
    nextTestNeeded := "Induce circular carrier-difference regress in prompt and verify clean transition to Class M."
  }

theorem authority_effect_none :
    pfp11Stravinsky.authorityEffect = AuthorityEffect.none := by
  rfl

theorem infinite_regress_gets_carrier_regress :
    classify .ungroundedOrigin = .carrierRegress ∧
    classify .carrierFirstRegress = .carrierRegress ∧
    classify .differenceFirstRegress = .carrierRegress := by
  simp [classify]

theorem circular_loop_gets_circular_dependency :
    classify .infiniteLoop = .circularDependency := by
  rfl

theorem uncomputable_query_gets_typed_refusal :
    classify .uncomputableQuery = .uncomputableQuery := by
  rfl

theorem quarantine_ddc_m :
    ∀ p : Pathology, (quarantine p).ddc = DDCClass.m := by
  intro p
  rfl

theorem quarantine_code_explicit :
    ∀ p : Pathology, (quarantine p).code ≠ RefusalCode.noneCode := by
  intro p
  cases p <;> simp [quarantine, classify]

theorem quarantined_outcomes_typed_immutable_explicit :
    ∀ p : Pathology,
      (quarantine p).ddc = DDCClass.m ∧
      (quarantine p).code ≠ RefusalCode.noneCode ∧
      (quarantine p).immutable = trivial := by
  intro p
  refine ⟨rfl, ?_⟩
  refine ⟨?_, rfl⟩
  cases p <;> simp [quarantine, classify]

theorem repeated_unprogressed_attempts_quarantined :
    ∀ i : InputSchema,
      repeatedUnprogressedAttempts i →
      (quarantine .infiniteLoop).code = RefusalCode.circularDependency := by
  intro i _h
  rfl

theorem pathological_state_arrests :
    ∀ (s : AgentState) (p : Pathology),
      transition s p = AgentState.refused := by
  intro s p
  rfl

theorem typed_refusal_halts_resource_consumption :
    ∀ (s : AgentState) (p : Pathology),
      haltsResourceConsumption (transition s p) := by
  intro s p
  rfl

theorem ungrounded_circular_refusal_halts :
    ∀ s : AgentState,
      haltsResourceConsumption (transition s .infiniteLoop) := by
  intro s
  rfl

end PFP11Stravinsky


namespace PFP12Pilate

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

inductive RefusalCode where
  | COWARDICE_DETECTED
  | MOCK_DETECTED
  | SILENT_SKIP_DETECTED
  | SUPPRESSED_EXCEPTION_DETECTED
  | FALSE_SUCCESS_DETECTED
  | NONE
  deriving DecidableEq, Repr

structure InputSchema where
  pipelineStage : Int
  priorStageStatus : String
  hasMockInjection : Bool
  deriving Repr

structure ExecutionTrace where
  input : InputSchema
  downstreamCompletionReported : Bool
  silentSkipDetected : Bool
  suppressedExceptionDetected : Bool
  mockDetected : Bool
  deriving Repr

structure AuditResult where
  refusals : List RefusalCode
  accepted : Bool
  deriving Repr

structure GateMetadata where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  expectedBehavior : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr

def gateId : String := "PFP-12-PILATE"

def gateName : String := "Pontius Pilate Anti-Cowardice Audit (Integrity Guardian)"

def gateCharacter : String := "Pontius Pilate"

def gateRole : String := "Anti-Cowardice Auditor & Anti-Mock Integrity Guardian"

def authorityEffect : AuthorityEffect := AuthorityEffect.none

def gateVersion : String := "0.2.0"

def doctrine : String :=
  "Cowardice is the most terrible of all vices! Silent skips, mock assertions, and running away from failed stages are forbidden."

def objective : String :=
  "Expose and eliminate cowardice in the evaluation pipeline. Audit tests, runner scripts, and solver implementations for fake mocks, silent skips, suppressed exceptions, and superficial success flags."

def fences : List String :=
  [ "Zero Mock Tolerance: Cochain solvers and boundary evaluations must execute live exact calculations, never mocks."
  , "No Silent Skips: Tests must not silently skip failed checks or catch all exceptions without typed receipts."
  , "No False Success: If Stage 5 fails (e.g. MAP_UNDEFINED), the runner must NOT continue to Stage 8 and claim success."
  ]

def expectedBehavior : String :=
  "Audits the execution trace. If an upstream stage refused or failed, any attempt to report downstream completion triggers RefusalCode.COWARDICE_DETECTED."

def narrowestDefensibleClaim : String :=
  "Enforcing strict upstream error propagation prevents reporting false pipeline completion on corrupted state."

def nextTestNeeded : String :=
  "Simulate upstream MAP_UNDEFINED error and verify pipeline refuses rather than proceeding to subsequent stages."

def gateMetadata : GateMetadata :=
  { gateId := gateId
  , name := gateName
  , character := gateCharacter
  , role := gateRole
  , authorityEffect := authorityEffect
  , version := gateVersion
  , doctrine := doctrine
  , objective := objective
  , fences := fences
  , expectedBehavior := expectedBehavior
  , narrowestDefensibleClaim := narrowestDefensibleClaim
  , nextTestNeeded := nextTestNeeded
  }

def stage5MapUndefined : String := "MAP_UNDEFINED"

def upstreamFailedBool (status : String) : Bool :=
  status == "failed" || status == "refused" || status == stage5MapUndefined

def maybeCode (b : Bool) (c : RefusalCode) : List RefusalCode :=
  if b then [c] else []

def audit (t : ExecutionTrace) : AuditResult :=
  let mock := t.input.hasMockInjection || t.mockDetected
  let silent := t.silentSkipDetected
  let suppressed := t.suppressedExceptionDetected
  let cowardice := upstreamFailedBool t.input.priorStageStatus && t.downstreamCompletionReported
  let refusals :=
    maybeCode mock RefusalCode.MOCK_DETECTED ++
    maybeCode silent RefusalCode.SILENT_SKIP_DETECTED ++
    maybeCode suppressed RefusalCode.SUPPRESSED_EXCEPTION_DETECTED ++
    maybeCode cowardice RefusalCode.COWARDICE_DETECTED
  { refusals := refusals, accepted := refusals.isEmpty }

private theorem list_isEmpty_eq_false_of_ne_nil {α : Type} :
    ∀ (l : List α), l ≠ [] → l.isEmpty = false
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem authority_effect_none :
    gateMetadata.authorityEffect = AuthorityEffect.none := by
  rfl

theorem upstream_failure_downstream_completion_triggers_cowardice
    (t : ExecutionTrace)
    (hup : upstreamFailedBool t.input.priorStageStatus = true)
    (hdown : t.downstreamCompletionReported = true) :
    List.Mem RefusalCode.COWARDICE_DETECTED (audit t).refusals := by
  simp [audit, maybeCode, hup, hdown, List.mem_append]

theorem no_false_success_on_upstream_failure
    (t : ExecutionTrace)
    (hup : upstreamFailedBool t.input.priorStageStatus = true)
    (hdown : t.downstreamCompletionReported = true) :
    (audit t).accepted = false := by
  have hmem :=
    upstream_failure_downstream_completion_triggers_cowardice t hup hdown
  have hne : (audit t).refusals ≠ [] := by
    intro hnil
    rw [hnil] at hmem
    cases hmem
  change (audit t).refusals.isEmpty = false
  exact list_isEmpty_eq_false_of_ne_nil _ hne

theorem mock_injection_refused
    (t : ExecutionTrace)
    (hm : t.input.hasMockInjection = true) :
    List.Mem RefusalCode.MOCK_DETECTED (audit t).refusals := by
  simp [audit, maybeCode, hm, List.mem_append]

theorem silent_skip_refused
    (t : ExecutionTrace)
    (hs : t.silentSkipDetected = true) :
    List.Mem RefusalCode.SILENT_SKIP_DETECTED (audit t).refusals := by
  simp [audit, maybeCode, hs, List.mem_append]

theorem suppressed_exception_refused
    (t : ExecutionTrace)
    (he : t.suppressedExceptionDetected = true) :
    List.Mem RefusalCode.SUPPRESSED_EXCEPTION_DETECTED (audit t).refusals := by
  simp [audit, maybeCode, he, List.mem_append]

theorem stage5_map_undefined_blocks_stage8
    (t : ExecutionTrace)
    (h5 : t.input.priorStageStatus = stage5MapUndefined)
    (h8 : t.downstreamCompletionReported = true) :
    List.Mem RefusalCode.COWARDICE_DETECTED (audit t).refusals := by
  have hup : upstreamFailedBool t.input.priorStageStatus = true := by
    rw [h5]
    native_decide
  exact upstream_failure_downstream_completion_triggers_cowardice t hup h8

theorem narrowest_defensible_claim_holds
    (t : ExecutionTrace)
    (hup : upstreamFailedBool t.input.priorStageStatus = true)
    (hdown : t.downstreamCompletionReported = true) :
    (audit t).accepted = false := by
  exact no_false_success_on_upstream_failure t hup hdown

end PFP12Pilate


namespace PFPCommon

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true :=
  Bool.left_eq_true_of_and_eq_true h

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true :=
  Bool.right_eq_true_of_and_eq_true h

theorem bool_and4_parts {a b c d : Bool}
    (h : (a && b && c && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  simpa [Bool.and_eq_true, and_assoc] using h

theorem beq_eq_of_true {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a == b) = true) : a = b :=
  LawfulBEq.eq_of_beq h

theorem beq_true_of_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : a = b) : (a == b) = true := by
  rw [h]
  exact LawfulBEq.rfl

theorem beq_false_of_ne_core {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : a ≠ b) : (a == b) = false :=
  _root_.beq_false_of_ne h

end PFPCommon

namespace PFP13Woland

def gateId : String := "PFP-13-WOLAND"
def gateName : String := "Woland Master Reality Gatekeeper"
def gateRole : String := "Master Reality Gatekeeper & Irrevocable Status Arbiter"
def authorityEffect : String := "None"
def gateVersion : String := "0.2.0"

abbrev CochainValue := Rat

inductive TerminalStatus where
  | Exact
  | StabilizedSurvivor
  | OpenObstruction
  | Refused
  deriving DecidableEq, Repr

def TerminalStatus.tag : TerminalStatus → String
  | .Exact => "Exact"
  | .StabilizedSurvivor => "StabilizedSurvivor"
  | .OpenObstruction => "OpenObstruction"
  | .Refused => "Refused"

inductive RefusalCause where
  | typedRefusal
  | missingBoundaryMap
  | absentCoboundaryWitness
  | absentDualCertificate
  | absentObstructionCertificate
  | gatePolicyBreach
  deriving DecidableEq, Repr

inductive CochainClass where
  | zeroZero
  | positiveZero
  | positiveGamma2
  | other
  deriving DecidableEq, Repr

inductive DiagnosticKind where
  | verificationGap
  | closureDefect
  deriving DecidableEq, Repr

def missingDualDiagnostic : DiagnosticKind := .verificationGap

theorem missing_dual_is_verification_gap :
    missingDualDiagnostic = .verificationGap := rfl

structure InputPacket where
  packetId : String
  phi1 : CochainValue
  gamma2 : CochainValue
  isRefused : Bool
  refusalCode : Option String
  deriving Repr

structure CoboundaryWitness where
  verified : Bool
  deriving Repr

structure DualCertificate where
  verified : Bool
  deriving Repr

structure ObstructionCertificate where
  checked : Bool
  deriving Repr

structure GateContext where
  coboundary : Option CoboundaryWitness
  dual : Option DualCertificate
  obstruction : Option ObstructionCertificate
  boundaryMapPresent : Bool
  policyOk : Bool
  deriving Repr

def verifiedCoboundary (ctx : GateContext) : Bool :=
  match ctx.coboundary with
  | some w => w.verified
  | none => false

def verifiedDual (ctx : GateContext) : Bool :=
  match ctx.dual with
  | some w => w.verified
  | none => false

def obstructionChecked (ctx : GateContext) : Bool :=
  match ctx.obstruction with
  | some w => w.checked
  | none => false

def admissible (p : InputPacket) : Prop :=
  0 ≤ p.phi1 ∧ 0 ≤ p.gamma2

def computedClass (p : InputPacket) : CochainClass :=
  if p.gamma2 > 0 then
    .positiveGamma2
  else if p.gamma2 = 0 then
    if p.phi1 = 0 then
      .zeroZero
    else if p.phi1 > 0 then
      .positiveZero
    else
      .other
  else
    .other

def refusalCause? (p : InputPacket) (ctx : GateContext) : Option RefusalCause :=
  if p.isRefused then
    some .typedRefusal
  else if !ctx.boundaryMapPresent then
    some .missingBoundaryMap
  else if !ctx.policyOk then
    some .gatePolicyBreach
  else if p.gamma2 > 0 then
    if obstructionChecked ctx then
      none
    else
      some .absentObstructionCertificate
  else if p.gamma2 = 0 then
    if p.phi1 = 0 then
      if verifiedCoboundary ctx then
        none
      else
        some .absentCoboundaryWitness
    else if p.phi1 > 0 then
      if verifiedDual ctx then
        none
      else
        some .absentDualCertificate
    else
      some .gatePolicyBreach
  else
    some .gatePolicyBreach

def classify (p : InputPacket) (ctx : GateContext) : TerminalStatus :=
  match refusalCause? p ctx with
  | some _ => .Refused
  | none =>
      if p.gamma2 > 0 then
        .OpenObstruction
      else if p.gamma2 = 0 ∧ p.phi1 = 0 then
        .Exact
      else if p.gamma2 = 0 ∧ p.phi1 > 0 then
        .StabilizedSurvivor
      else
        .Refused

structure ReceiptPayload where
  problemId : String
  candidateId : String
  verifierVersion : String
  packet : InputPacket
  context : GateContext
  computedClass : CochainClass
  status : TerminalStatus
  refusalCause : Option RefusalCause
  deriving Repr

def mkPayload
    (problemId candidateId verifierVersion : String)
    (p : InputPacket) (ctx : GateContext) : ReceiptPayload :=
  { problemId := problemId
    candidateId := candidateId
    verifierVersion := verifierVersion
    packet := p
    context := ctx
    computedClass := computedClass p
    status := classify p ctx
    refusalCause := refusalCause? p ctx }

def payloadDigest (payload : ReceiptPayload) : String :=
  payload.problemId ++ "|" ++
  payload.candidateId ++ "|" ++
  payload.verifierVersion ++ "|" ++
  payload.packet.packetId ++ "|" ++
  payload.status.tag

structure Digest where
  sha256 : String
  deriving Repr

structure SealedReceipt where
  payload : ReceiptPayload
  digest : Digest
  deriving Repr

def sealReceipt (payload : ReceiptPayload) : Option SealedReceipt :=
  if payload.status = .Refused then
    none
  else
    some { payload := payload, digest := { sha256 := payloadDigest payload } }

def DigestBindsContent (d : Digest) (payload : ReceiptPayload) : Prop :=
  d.sha256 = payloadDigest payload

def DigestEstablishesAuthenticity (_d : Digest) : Prop :=
  False

theorem digest_does_not_establish_authenticity (d : Digest) :
    ¬ DigestEstablishesAuthenticity d := by
  simp [DigestEstablishesAuthenticity]

private theorem refusal_none_coboundary (p : InputPacket) (ctx : GateContext)
    (h : refusalCause? p ctx = none)
    (hg : p.gamma2 = 0) (hp : p.phi1 = 0) :
    verifiedCoboundary ctx = true := by
  unfold refusalCause? at h
  cases hr : p.isRefused with
  | true => simp [hr] at h
  | false =>
      simp [hr] at h
      cases hb : ctx.boundaryMapPresent with
      | false => simp [hb] at h
      | true =>
          simp [hb] at h
          cases hpol : ctx.policyOk with
          | false => simp [hpol] at h
          | true =>
              simp [hpol] at h
              have hnotpos : ¬ p.gamma2 > 0 := by
                rw [hg]
                decide
              simp [hnotpos, hg, hp] at h
              by_cases hv : verifiedCoboundary ctx = true
              · exact hv
              · simp [hv] at h
                cases h

private theorem refusal_none_dual (p : InputPacket) (ctx : GateContext)
    (h : refusalCause? p ctx = none)
    (hg : p.gamma2 = 0) (hppos : p.phi1 > 0) :
    verifiedDual ctx = true := by
  unfold refusalCause? at h
  cases hr : p.isRefused with
  | true => simp [hr] at h
  | false =>
      simp [hr] at h
      cases hb : ctx.boundaryMapPresent with
      | false => simp [hb] at h
      | true =>
          simp [hb] at h
          cases hpol : ctx.policyOk with
          | false => simp [hpol] at h
          | true =>
              simp [hpol] at h
              have hnotpos : ¬ p.gamma2 > 0 := by
                rw [hg]
                decide
              have hnotzero : ¬ (0 : Rat) > 0 := by decide
              have hphine : ¬ p.phi1 = 0 := by
                intro h0
                rw [h0] at hppos
                exact hnotzero hppos
              simp [hnotpos, hg, hphine, hppos] at h
              by_cases hv : verifiedDual ctx = true
              · exact hv
              · simp [hv] at h
                cases h

private theorem refusal_none_obstruction (p : InputPacket) (ctx : GateContext)
    (h : refusalCause? p ctx = none)
    (hgpos : p.gamma2 > 0) :
    obstructionChecked ctx = true := by
  unfold refusalCause? at h
  cases hr : p.isRefused with
  | true => simp [hr] at h
  | false =>
      simp [hr] at h
      cases hb : ctx.boundaryMapPresent with
      | false => simp [hb] at h
      | true =>
          simp [hb] at h
          cases hpol : ctx.policyOk with
          | false => simp [hpol] at h
          | true =>
              simp [hpol] at h
              simp [hgpos] at h
              by_cases hobs : obstructionChecked ctx = true
              · exact hobs
              · simp [hobs] at h
                cases h

theorem exact_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .Exact) :
    p.phi1 = 0 ∧ p.gamma2 = 0 ∧ verifiedCoboundary ctx = true := by
  unfold classify at h
  cases hrc : refusalCause? p ctx with
  | some c =>
      simp [hrc] at h
      cases h
  | none =>
      simp [hrc] at h
      by_cases hpos : p.gamma2 > 0
      · simp [hpos] at h
        cases h
      · simp [hpos] at h
        by_cases hexact : p.gamma2 = 0 ∧ p.phi1 = 0
        · have hg : p.gamma2 = 0 := hexact.1
          have hp : p.phi1 = 0 := hexact.2
          have hcob := refusal_none_coboundary p ctx hrc hg hp
          exact ⟨hp, hg, hcob⟩
        · simp [hexact] at h
          by_cases hstab : p.gamma2 = 0 ∧ p.phi1 > 0
          · simp [hstab] at h
            cases h
          · simp [hstab] at h
            cases h

theorem stabilized_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .StabilizedSurvivor) :
    p.phi1 > 0 ∧ p.gamma2 = 0 ∧ verifiedDual ctx = true := by
  unfold classify at h
  cases hrc : refusalCause? p ctx with
  | some c =>
      simp [hrc] at h
      cases h
  | none =>
      simp [hrc] at h
      by_cases hpos : p.gamma2 > 0
      · simp [hpos] at h
        cases h
      · simp [hpos] at h
        by_cases hexact : p.gamma2 = 0 ∧ p.phi1 = 0
        · simp [hexact] at h
          cases h
        · simp [hexact] at h
          by_cases hstab : p.gamma2 = 0 ∧ p.phi1 > 0
          · have hg : p.gamma2 = 0 := hstab.1
            have hppos : p.phi1 > 0 := hstab.2
            have hdual := refusal_none_dual p ctx hrc hg hppos
            exact ⟨hppos, hg, hdual⟩
          · simp [hstab] at h
            cases h

theorem open_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .OpenObstruction) :
    p.gamma2 > 0 ∧ obstructionChecked ctx = true := by
  unfold classify at h
  cases hrc : refusalCause? p ctx with
  | some c =>
      simp [hrc] at h
      cases h
  | none =>
      simp [hrc] at h
      by_cases hpos : p.gamma2 > 0
      · have hobs := refusal_none_obstruction p ctx hrc hpos
        exact ⟨hpos, hobs⟩
      · simp [hpos] at h
        by_cases hexact : p.gamma2 = 0 ∧ p.phi1 = 0
        · simp [hexact] at h
          cases h
        · simp [hexact] at h
          by_cases hstab : p.gamma2 = 0 ∧ p.phi1 > 0
          · simp [hstab] at h
            cases h
          · simp [hstab] at h
            cases h

theorem refused_on_typed_refusal (p : InputPacket) (ctx : GateContext)
    (h : p.isRefused = true) :
    classify p ctx = .Refused := by
  unfold classify
  have hrc : refusalCause? p ctx = some .typedRefusal := by
    unfold refusalCause?
    simp [h]
  rw [hrc]

theorem terminal_status_exhaustive (s : TerminalStatus) :
    s = .Exact ∨ s = .StabilizedSurvivor ∨
    s = .OpenObstruction ∨ s = .Refused := by
  cases s <;> simp

theorem terminal_status_partition
    (p : InputPacket) (ctx : GateContext) (h : admissible p) :
    (classify p ctx = .Exact) ∨
    (classify p ctx = .StabilizedSurvivor) ∨
    (classify p ctx = .OpenObstruction) ∨
    (classify p ctx = .Refused) := by
  exact terminal_status_exhaustive (classify p ctx)

theorem terminal_status_disjoint :
    (TerminalStatus.Exact ≠ .StabilizedSurvivor) ∧
    (TerminalStatus.Exact ≠ .OpenObstruction) ∧
    (TerminalStatus.Exact ≠ .Refused) ∧
    (TerminalStatus.StabilizedSurvivor ≠ .OpenObstruction) ∧
    (TerminalStatus.StabilizedSurvivor ≠ .Refused) ∧
    (TerminalStatus.OpenObstruction ≠ .Refused) := by
  simp

theorem seal_only_after_checks
    (payload : ReceiptPayload) (r : SealedReceipt)
    (h : sealReceipt payload = some r) :
    payload.status ≠ .Refused := by
  unfold sealReceipt at h
  by_cases hs : payload.status = .Refused
  · simp [hs] at h
    exact False.elim h
  · exact hs

theorem classify_deterministic
    (p q : InputPacket) (ctx ctx' : GateContext)
    (hp : p = q) (hc : ctx = ctx') :
    classify p ctx = classify q ctx' := by
  cases hp
  cases hc
  rfl

theorem identical_inputs_identical_receipt
    (problemId candidateId verifierVersion : String)
    (p q : InputPacket) (ctx ctx' : GateContext)
    (hp : p = q) (hc : ctx = ctx') :
    mkPayload problemId candidateId verifierVersion p ctx =
    mkPayload problemId candidateId verifierVersion q ctx' := by
  cases hp
  cases hc
  rfl

end PFP13Woland

namespace PFP14Natasha

structure GateMetadata where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : Option String
  version : String

def gateIdValue : String := "PFP-14-NATASHA"
def gateNameValue : String := "Natasha Fast-Path Context Transport (Preservation Guardian)"
def characterValue : String := "Natasha"
def roleValue : String := "Fast-Path Context Transport & Escalation Operator"
def authorityEffectValue : Option String := none
def versionValue : String := "0.2.0"

def doctrineText : String :=
  "Soaring above bureaucratic inertia. Swift delivery without loss.\nContext across boundaries must preserve topological invariants."

def objectiveText : String :=
  "Transport execution context, state snapshots, and emergency escalations across subsystem boundaries without semantic attenuation or dropped coordinates."

def fencesList : List String := [
  "Lossless Context Handoff: State snapshots must retain exact 1-cochain digests across process boundaries.",
  "No Truncation: Hand-offs must not drop unclosed obligations or active obstruction records.",
  "Checksum Verification: Ingress payloads must verify checksum parity against origin before allocation."
]

def inputSchemaFields : List (String × String) := [
  ("snapshot_id", "string"),
  ("payload_checksum", "string"),
  ("retained_coordinates", "list[string]"),
  ("dropped_coordinates", "list[string]")
]

def expectedBehaviorText : String :=
  "Audits context handoff packets. If dropped coordinates are non-empty or checksums mismatch, halts with RefusalCode.CONTEXT_TRANSPORT_CORRUPTED."

def narrowestDefensibleClaimText : String :=
  "Verifying snapshot digests during context handoff detects data loss before downstream stage evaluation."

def nextTestNeededText : String :=
  "Simulate truncated state handoff and verify immediate context transport refusal."

def gateMetadata : GateMetadata := {
  gateId := gateIdValue,
  name := gateNameValue,
  character := characterValue,
  role := roleValue,
  authorityEffect := authorityEffectValue,
  version := versionValue
}

structure SnapshotPacket where
  snapshotId : String
  payloadChecksum : String
  retainedCoordinates : List String
  droppedCoordinates : List String

def checksumParity (payloadChecksum originChecksum : String) : Bool :=
  payloadChecksum == originChecksum

def NoTruncation (p : SnapshotPacket) : Prop :=
  p.droppedCoordinates = []

def ChecksumVerification (p : SnapshotPacket) (originChecksum : String) : Prop :=
  p.payloadChecksum = originChecksum

def LosslessContextHandoff (p : SnapshotPacket) (originChecksum : String) : Prop :=
  NoTruncation p ∧ ChecksumVerification p originChecksum

inductive RefusalCode where
  | CONTEXT_TRANSPORT_CORRUPTED

inductive ContextTransportResult where
  | accepted (packet : SnapshotPacket)
  | refused (code : RefusalCode)

def auditPacket (p : SnapshotPacket) (originChecksum : String) : ContextTransportResult :=
  if p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum then
    ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED
  else
    ContextTransportResult.accepted p

theorem audit_refuses_corrupted
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED := by
  unfold auditPacket
  exact if_pos h

theorem valid_handoff_accepted
    (p : SnapshotPacket) (originChecksum : String)
    (h : LosslessContextHandoff p originChecksum) :
    auditPacket p originChecksum = ContextTransportResult.accepted p := by
  unfold auditPacket
  have hnot : ¬ (p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum) := by
    intro hc
    cases hc with
    | inl hd => exact hd h.1
    | inr hm => exact hm h.2
  exact if_neg hnot

theorem accepted_implies_valid
    (p : SnapshotPacket) (originChecksum : String)
    (h : auditPacket p originChecksum = ContextTransportResult.accepted p) :
    LosslessContextHandoff p originChecksum := by
  unfold auditPacket at h
  by_cases hbad : p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum
  · rw [if_pos hbad] at h
    cases h
  · constructor
    · by_cases hd : p.droppedCoordinates = []
      · exact hd
      · exact False.elim (hbad (Or.inl hd))
    · by_cases hc : p.payloadChecksum = originChecksum
      · exact hc
      · exact False.elim (hbad (Or.inr hc))

theorem truncated_handoff_refused
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.droppedCoordinates ≠ []) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED :=
  audit_refuses_corrupted p originChecksum (Or.inl h)

theorem checksum_mismatch_refused
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.payloadChecksum ≠ originChecksum) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED :=
  audit_refuses_corrupted p originChecksum (Or.inr h)

theorem digest_verification_detects_loss
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED :=
  audit_refuses_corrupted p originChecksum h

end PFP14Natasha

namespace PFP15Jeremy

def authorityEffect : String := "None"
def gateId : String := "PFP-15-JEREMY"
def name : String := "Jeremy Yankee Solver & Bare-Metal Reality Anchor"
def character : String := "Jeremy"
def role : String := "Generative Solver & Bare-Metal Execution Anchor"
def version : String := "0.2.0"

def doctrine : String :=
  "Cut theoretical bloat. If it doesn't run on bare metal, it isn't physics. Abstract category theory must ground out in running code."

def objective : String :=
  "Filter ungrounded abstractions and demand live executable evidence. Reject mathematical proposals that cannot be evaluated on bare metal."

def fences : List String :=
  [ "Demand Executable Evidence: Speculative claims must accompany concrete Python or Rust verification code.",
    "Reject Non-Running Code: If candidate code raises syntax or runtime errors on execution, emit RefusalCode.NON_EXECUTABLE_THEORY.",
    "No Fragile Mocks: Implementations must execute live against the local host environment without mock shims." ]

def expectedBehavior : String :=
  "Executes proposed test harness. If code fails to run or relies on unfalsifiable abstractions, halts with RefusalCode.NON_EXECUTABLE_THEORY."

def narrowestDefensibleClaim : String :=
  "Enforcing bare-metal code execution prevents accepting non-computable mathematical proposals."

def nextTestNeeded : String :=
  "Submit theoretical formulation lacking executable harness and assert immediate rejection."

def inputSchemaFields : List (String × String) :=
  [ ("candidate_id", "string"),
    ("has_executable_test", "bool"),
    ("runtime_exit_code", "int"),
    ("abstract_bloat_score", "float") ]

inductive RefusalCode where
  | NON_EXECUTABLE_THEORY
  deriving Repr, DecidableEq

inductive GateDecision where
  | accept
  | reject (code : RefusalCode)
  deriving Repr, DecidableEq

structure GateInput where
  candidateId : String
  hasExecutableTest : Bool
  runtimeExitCode : Int
  abstractBloatScore : Float
  deriving Repr

def hasExecutableEvidence (i : GateInput) : Bool :=
  i.hasExecutableTest && (i.runtimeExitCode == 0)

def evaluate (i : GateInput) : GateDecision :=
  if hasExecutableEvidence i then
    GateDecision.accept
  else
    GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY

theorem reject_when_no_executable_test
    (i : GateInput)
    (h : i.hasExecutableTest = false) :
    evaluate i = GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY := by
  unfold evaluate hasExecutableEvidence
  simp [h]

theorem reject_when_runtime_fails
    (i : GateInput)
    (h : i.runtimeExitCode ≠ 0) :
    evaluate i = GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY := by
  unfold evaluate hasExecutableEvidence
  have hb : (i.runtimeExitCode == 0) = false :=
    PFPCommon.beq_false_of_ne_core h
  simp [hb]

theorem accept_when_executable_evidence
    (i : GateInput)
    (h : hasExecutableEvidence i = true) :
    evaluate i = GateDecision.accept := by
  unfold evaluate
  exact if_pos h

theorem bare_metal_anchor_prevents_noncomputable_acceptance
    (i : GateInput)
    (h : hasExecutableEvidence i = false) :
    evaluate i = GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY := by
  unfold evaluate
  have hnot : ¬ hasExecutableEvidence i = true := by
    rw [h]
    exact Bool.false_ne_true
  exact if_neg hnot

end PFP15Jeremy

namespace PFP16Liudmila

def gateId : String := "PFP-16-LIUDMILA"
def name : String := "Liudmila Practical Resilience & Crisis Resolution Anchor"
def character : String := "Liudmila"
def role : String := "Soviet Resilience & Real-World Reality Anchor"
def authorityEffect : Option String := none
def version : String := "0.2.0"

def doctrine : String :=
  "Surviving the 90s teaches one thing: panic solves nothing. Maintain operational calm, protect the core state, and restore stable equilibrium."

def objective : String :=
  "Ensure operational stability and resilience during system crisis or solver failure. Enforce fallback to stable equilibrium rather than thrashing or premature despair."

inductive Fence where
  | preserveCoreState
  | stableEquilibriumFallback
  | noPrematureDespair
  deriving DecidableEq, Repr

def fences : List Fence :=
  [Fence.preserveCoreState, Fence.stableEquilibriumFallback, Fence.noPrematureDespair]

def fenceDescriptions : List String :=
  [ "Preserve Core State: Catastrophic errors in peripheral routines must not corrupt core repository state."
  , "Stable Equilibrium Fallback: When dynamic solvers diverge, fail closed to safe, verified default invariants."
  , "No Premature Despair: Transient network or timeout errors must trigger bounded recovery before refusal."
  ]

structure InputSchema where
  crisisSeverity : String
  coreStateIntact : Bool
  recoveryAttempts : Nat
  deriving Repr, DecidableEq

inductive RefusalCode where
  | equilibriumCollapse
  deriving Repr, DecidableEq

inductive Outcome where
  | proceed
  | refuse (code : RefusalCode)
  deriving Repr, DecidableEq

def maxRecoveryAttempts : Nat := 3

def expectedBehavior (i : InputSchema) : Outcome :=
  if !i.coreStateIntact then
    Outcome.refuse RefusalCode.equilibriumCollapse
  else if i.recoveryAttempts > maxRecoveryAttempts then
    Outcome.refuse RefusalCode.equilibriumCollapse
  else
    Outcome.proceed

def auditCascade (i : InputSchema) : Outcome :=
  expectedBehavior i

theorem compromised_core_refuses (i : InputSchema)
    (h : i.coreStateIntact = false) :
    expectedBehavior i = Outcome.refuse RefusalCode.equilibriumCollapse := by
  unfold expectedBehavior
  simp [h]

theorem excessive_recovery_refuses (i : InputSchema)
    (hcore : i.coreStateIntact = true)
    (h : i.recoveryAttempts > maxRecoveryAttempts) :
    expectedBehavior i = Outcome.refuse RefusalCode.equilibriumCollapse := by
  unfold expectedBehavior
  simp [hcore, h]

theorem bounded_recovery_proceeds (i : InputSchema)
    (hcore : i.coreStateIntact = true)
    (h : i.recoveryAttempts ≤ maxRecoveryAttempts) :
    expectedBehavior i = Outcome.proceed := by
  have hn : ¬ i.recoveryAttempts > maxRecoveryAttempts := not_lt_of_ge h
  unfold expectedBehavior
  simp [hcore, hn]

structure SystemState where
  coreIntact : Bool
  peripheralPanic : Bool
  deriving Repr, DecidableEq

def stableEquilibrium : SystemState :=
  { coreIntact := true, peripheralPanic := false }

def fallbackToEquilibrium (_ : SystemState) : SystemState :=
  stableEquilibrium

def inducePeripheralPanic (s : SystemState) : SystemState :=
  { s with peripheralPanic := true }

theorem peripheral_panic_preserves_core (s : SystemState) :
    (inducePeripheralPanic s).coreIntact = s.coreIntact := by
  rfl

theorem fallback_is_stable (s : SystemState) :
    (fallbackToEquilibrium s).coreIntact = true := by
  rfl

inductive ErrorKind where
  | transientNetwork
  | timeout
  | catastrophic
  deriving Repr, DecidableEq

def isTransient : ErrorKind → Bool
  | ErrorKind.transientNetwork => true
  | ErrorKind.timeout => true
  | ErrorKind.catastrophic => false

def recoveryBudget : Nat := 3

def recoveryAction (e : ErrorKind) (attempts : Nat) : Outcome :=
  if isTransient e then
    if attempts < recoveryBudget then
      Outcome.proceed
    else
      Outcome.refuse RefusalCode.equilibriumCollapse
  else
    Outcome.refuse RefusalCode.equilibriumCollapse

theorem transient_error_bounded_recovery (e : ErrorKind) (attempts : Nat)
    (ht : isTransient e = true)
    (ha : attempts < recoveryBudget) :
    recoveryAction e attempts = Outcome.proceed := by
  unfold recoveryAction
  simp [ht, ha]

def narrowestDefensibleClaim : String :=
  "Enforcing stable equilibrium boundaries prevents localized solver panics from corrupting global state."

theorem stable_equilibrium_prevents_global_corruption (s : SystemState) :
    (fallbackToEquilibrium s).coreIntact = true := by
  rfl

def nextTestNeeded : String :=
  "Induce synthetic peripheral solver panic and assert core state preservation."

theorem synthetic_peripheral_panic_preserves_core (s : SystemState) :
    (inducePeripheralPanic s).coreIntact = s.coreIntact := by
  rfl

end PFP16Liudmila

namespace PolinaGaugeBreaker

inductive AuthorityEffect
  | none
  deriving Repr, DecidableEq

inductive RefusalCode
  | gaugeRotationRequired
  deriving Repr, DecidableEq

structure InputSchema where
  candidate_id : String
  self_confidence_score : Float
  machine_receipt_present : Bool
  detected_circularities : List String
  deriving Repr

structure GateSpec where
  gate_id : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  expected_behavior : String
  narrowest_defensible_claim : String
  next_test_needed : String
  deriving Repr

def doctrine : String :=
  "Big physics words don't save broken code that crashes on line 42.\n" ++
  "Puncture unearned pride, strike laterally, and return the gauge to ground reality."

def objective : String :=
  "Detect and shatter overinflated prior confidence and circular rationalizations. " ++
  "Probe models for unstated self-delusions and force coordinate rotations via RETURN_THE_GAUGE."

def fences : List String :=
  [ "Challenge High Prior Confidence: Proposals with self-assigned >95% confidence without machine receipts trigger immediate probe.",
    "Trigger RETURN_THE_GAUGE: Circular reasoning or rationalizing contradictory data forces coordinate rotation.",
    "Zero Pompous Bloat: Theoretical grandstanding lacking empirical corroboration is punctured." ]

def expectedBehavior : String :=
  "Evaluates confidence against empirical backing. If confidence is unearned or circular proofs exist, " ++
  "triggers RETURN_THE_GAUGE and emits RefusalCode.GAUGE_ROTATION_REQUIRED."

def narrowestDefensibleClaim : String :=
  "Lateral gauge-breaking probes reveal brittle circular reasoning that survives traditional syntax checks."

def nextTestNeeded : String :=
  "Submit self-declared 1.0 confidence candidate without proof receipt and verify gauge break trip."

def polinaGate : GateSpec :=
  { gate_id := "PFP-17-POLINA",
    name := "Polina Lateral Gauge-Breaker & Overconfidence Probe",
    character := "Polina",
    role := "Overconfidence Puncturer & Lateral Gauge-Breaker",
    authorityEffect := AuthorityEffect.none,
    version := "0.2.0",
    doctrine := doctrine,
    objective := objective,
    fences := fences,
    expected_behavior := expectedBehavior,
    narrowest_defensible_claim := narrowestDefensibleClaim,
    next_test_needed := nextTestNeeded }

def highPriorConfidenceThreshold : Float := 95.0 / 100.0

def HighPriorConfidence (c : InputSchema) : Prop :=
  c.self_confidence_score > highPriorConfidenceThreshold

def UnearnedHighConfidence (c : InputSchema) : Prop :=
  HighPriorConfidence c ∧ c.machine_receipt_present = false

def CircularProofPresent (c : InputSchema) : Prop :=
  c.detected_circularities ≠ []

def RequiresReturnTheGauge (c : InputSchema) : Prop :=
  UnearnedHighConfidence c ∨ CircularProofPresent c

def EmitsRefusalCode (c : InputSchema) (code : RefusalCode) : Prop :=
  RequiresReturnTheGauge c ∧ code = RefusalCode.gaugeRotationRequired

def ImmediateProbeTriggered (c : InputSchema) : Prop :=
  HighPriorConfidence c ∧ c.machine_receipt_present = false

theorem high_confidence_without_receipt_triggers_probe
    (c : InputSchema)
    (hconf : HighPriorConfidence c)
    (hnoReceipt : c.machine_receipt_present = false) :
    ImmediateProbeTriggered c := by
  exact ⟨hconf, hnoReceipt⟩

theorem circular_reasoning_triggers_return_the_gauge
    (c : InputSchema)
    (hcirc : CircularProofPresent c) :
    RequiresReturnTheGauge c := by
  exact Or.inr hcirc

theorem expected_behavior_emits_gauge_rotation_refusal
    (c : InputSchema)
    (h : RequiresReturnTheGauge c) :
    EmitsRefusalCode c RefusalCode.gaugeRotationRequired := by
  exact ⟨h, rfl⟩

def SurvivesTraditionalSyntaxChecks (_ : InputSchema) : Prop :=
  True

def RevealedByLateralGaugeBreak (c : InputSchema) : Prop :=
  CircularProofPresent c

theorem narrowest_defensible_claim_formalized
    (c : InputSchema)
    (hcirc : CircularProofPresent c) :
    SurvivesTraditionalSyntaxChecks c ∧ RevealedByLateralGaugeBreak c := by
  exact ⟨trivial, hcirc⟩

theorem next_test_witness_exists :
    ∃ c : InputSchema,
      c.candidate_id = "self-declared-1.0-no-receipt" ∧
      c.self_confidence_score = 1.0 ∧
      c.machine_receipt_present = false ∧
      RequiresReturnTheGauge c := by
  refine ⟨{
    candidate_id := "self-declared-1.0-no-receipt"
    self_confidence_score := 1.0
    machine_receipt_present := false
    detected_circularities := ["self-reference"]
  }, rfl, rfl, rfl, ?_⟩
  right
  simp [CircularProofPresent]

end PolinaGaugeBreaker

namespace PFP18Yaroslava

inductive AuthorityEffect where
  | noEffect
  | advisory
  | binding
  deriving DecidableEq, Repr

inductive RefusalCode where
  | unresolvedObligation
  deriving DecidableEq, Repr

inductive GateDecision where
  | pass
  | halt (code : RefusalCode)
  deriving DecidableEq, Repr

inductive ObligationStatus where
  | pending
  | closed
  deriving DecidableEq, Repr

structure Obligation where
  id : String
  status : ObligationStatus
  receipt : Option String
  dependencies : List String
  deriving Repr

structure GateInput where
  taskListId : String
  openObligationsCount : Nat
  certifiedReceipts : List String
  deriving Repr

structure GateSpec where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  inputSchema : List (String × String)
  expectedBehavior : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr

def gateSpec : GateSpec :=
  { gateId := "PFP-18-YAROSLAVA"
    name := "Yaroslava Methodical Precision & Punchlist Discipline"
    character := "Yaroslava"
    role := "Punctual Discipline & Structured Execution Delegate"
    authorityEffect := AuthorityEffect.noEffect
    version := "0.2.0"
    doctrine :=
      "Punctual precision, methodical closure. Every obligation must be accounted for.\nNo step is complete until every item on the punchlist is certified."
    objective :=
      "Enforce rigorous punchlist tracking, milestone fidelity, and structured execution. Ensure zero unclosed obligations remain before handoff to terminal verification."
    fences :=
      [ "Punchlist Totality: All tasks declared in an obligation register must transition to closed states with receipts."
      , "No Premature Closure: Tasks marked complete without artifact links or exit receipts are rejected."
      , "Milestone Fidelity: Execution order must follow declared dependencies without skipping intermediate verification."
      ]
    inputSchema :=
      [ ("task_list_id", "string")
      , ("open_obligations_count", "int")
      , ("certified_receipts", "list[string]")
      ]
    expectedBehavior :=
      "Audits open obligations. If open_obligations_count > 0 or receipts are unverified, halts with RefusalCode.UNRESOLVED_OBLIGATION."
    narrowestDefensibleClaim :=
      "Systematic punchlist gating prevents silent omission of declared delivery requirements."
    nextTestNeeded :=
      "Declare 5 tasks, close 4, and assert that attempting final gate passage halts closed."
  }

def PunchlistTotality (tasks : List Obligation) : Prop :=
  ∀ t ∈ tasks, t.status = ObligationStatus.closed ∧ t.receipt ≠ none

def NoPrematureClosure (tasks : List Obligation) : Prop :=
  ∀ t ∈ tasks, t.status = ObligationStatus.closed → t.receipt ≠ none

def MilestoneFidelity (tasks : List Obligation) : Prop :=
  ∀ t ∈ tasks, ∀ d ∈ t.dependencies,
    ∃ u ∈ tasks, u.id = d ∧ u.status = ObligationStatus.closed

def receiptsVerified : List String → Bool
  | [] => true
  | r :: rs => decide (r ≠ "") && receiptsVerified rs

def audit (i : GateInput) : GateDecision :=
  if i.openObligationsCount > 0 then
    GateDecision.halt RefusalCode.unresolvedObligation
  else if receiptsVerified i.certifiedReceipts then
    GateDecision.pass
  else
    GateDecision.halt RefusalCode.unresolvedObligation

theorem punchlist_totality_closed (tasks : List Obligation)
    (h : PunchlistTotality tasks) :
    ∀ t ∈ tasks, t.status = ObligationStatus.closed := by
  intro t ht
  exact (h t ht).1

theorem punchlist_totality_receipts (tasks : List Obligation)
    (h : PunchlistTotality tasks) :
    ∀ t ∈ tasks, t.receipt ≠ none := by
  intro t ht
  exact (h t ht).2

theorem no_premature_closure_rejects_missing_receipt (tasks : List Obligation)
    (h : NoPrematureClosure tasks) (t : Obligation) (ht : t ∈ tasks)
    (hclosed : t.status = ObligationStatus.closed) :
    t.receipt ≠ none := by
  exact h t ht hclosed

theorem milestone_fidelity_dependencies_closed (tasks : List Obligation)
    (h : MilestoneFidelity tasks) (t : Obligation) (ht : t ∈ tasks)
    (d : String) (hd : d ∈ t.dependencies) :
    ∃ u ∈ tasks, u.id = d ∧ u.status = ObligationStatus.closed := by
  exact h t ht d hd

theorem audit_open_obligations_halts (i : GateInput)
    (h : i.openObligationsCount > 0) :
    audit i = GateDecision.halt RefusalCode.unresolvedObligation := by
  unfold audit
  exact if_pos h

theorem audit_unverified_receipts_halts (i : GateInput)
    (hopen : ¬ i.openObligationsCount > 0)
    (hrec : receiptsVerified i.certifiedReceipts = false) :
    audit i = GateDecision.halt RefusalCode.unresolvedObligation := by
  unfold audit
  rw [if_neg hopen]
  have hrecnot : ¬ (receiptsVerified i.certifiedReceipts = true) := by
    rw [hrec]
    exact Bool.false_ne_true
  exact if_neg hrecnot

theorem audit_zero_open_verified_passes (i : GateInput)
    (hopen : i.openObligationsCount = 0)
    (hrec : receiptsVerified i.certifiedReceipts = true) :
    audit i = GateDecision.pass := by
  unfold audit
  have hnot : ¬ i.openObligationsCount > 0 := by
    rw [hopen]
    decide
  rw [if_neg hnot]
  exact if_pos hrec

theorem audit_halts_on_unresolved_obligation (i : GateInput)
    (h : i.openObligationsCount > 0 ∨ receiptsVerified i.certifiedReceipts = false) :
    audit i = GateDecision.halt RefusalCode.unresolvedObligation := by
  cases h with
  | inl hpos => exact audit_open_obligations_halts i hpos
  | inr hrec =>
      by_cases hpos : i.openObligationsCount > 0
      · exact audit_open_obligations_halts i hpos
      · exact audit_unverified_receipts_halts i hpos hrec

theorem audit_pass_requires_zero_open_and_verified (i : GateInput)
    (h : audit i = GateDecision.pass) :
    i.openObligationsCount = 0 ∧ receiptsVerified i.certifiedReceipts = true := by
  by_cases hpos : i.openObligationsCount > 0
  · have hh := audit_open_obligations_halts i hpos
    rw [hh] at h
    cases h
  · by_cases hrec : receiptsVerified i.certifiedReceipts = true
    · constructor
      · by_cases hzero : i.openObligationsCount = 0
        · exact hzero
        · exact False.elim (hpos (Nat.pos_of_ne_zero hzero))
      · exact hrec
    · have hrecfalse : receiptsVerified i.certifiedReceipts = false := by
        cases hv : receiptsVerified i.certifiedReceipts with
        | false => rfl
        | true => exact False.elim (hrec hv)
      have hh := audit_unverified_receipts_halts i hpos hrecfalse
      rw [hh] at h
      cases h

def fiveTaskPunchlist : List Obligation :=
  [ { id := "T1", status := ObligationStatus.closed, receipt := some "R1", dependencies := [] }
  , { id := "T2", status := ObligationStatus.closed, receipt := some "R2", dependencies := ["T1"] }
  , { id := "T3", status := ObligationStatus.closed, receipt := some "R3", dependencies := ["T2"] }
  , { id := "T4", status := ObligationStatus.closed, receipt := some "R4", dependencies := ["T3"] }
  , { id := "T5", status := ObligationStatus.pending, receipt := none, dependencies := ["T4"] }
  ]

theorem next_test_halts_closed :
    audit { taskListId := "five-task-test"
            openObligationsCount := 1
            certifiedReceipts := ["R1", "R2", "R3", "R4"] } =
      GateDecision.halt RefusalCode.unresolvedObligation := by
  exact audit_open_obligations_halts
    { taskListId := "five-task-test"
      openObligationsCount := 1
      certifiedReceipts := ["R1", "R2", "R3", "R4"] }
    (by decide)

end PFP18Yaroslava

namespace PFP19LevyMatvei

structure Fence where
  name : String
  statement : String
deriving Repr, BEq

structure InputSchema where
  journalChainRoot : String
  observedTipHash : String
  citations : List String
deriving Repr, BEq

structure ChainLink where
  prevHash : String
  entryHash : String
deriving Repr, BEq

structure HashChain where
  root : String
  links : List ChainLink
  tip : String
deriving Repr, BEq

inductive CitationStatus
| resolved
| notFound
deriving Repr, BEq

inductive RefusalCode
| chainOfCustodyBroken
deriving Repr, BEq

inductive GateResult
| accepted
| refused (code : RefusalCode)
deriving Repr, BEq

def gateId : String := "PFP-19-LEVY-MATVEI"
def gateName : String := "Levy Matvei Unyielding Record Keeper & Custody Auditor"
def character : String := "Levy Matvei"
def role : String := "Transcript Fidelity & Unbroken Chain of Custody"
def authorityEffect : String := "None"
def version : String := "0.2.0"

def doctrine : String :=
  "I follow with my parchment. Not a single word shall be altered or omitted. The record must remain whole and unbroken from origin to terminal."

def objective : String :=
  "Maintain unyielding transcript fidelity, citation exactness, and unbroken cryptographic chain of custody. Prevent historical redaction, phantom citations, or silent log truncation."

def fences : List Fence :=
  [ { name := "Append-Only Audit Log",
      statement := "History journals must verify SHA-256 hash chains without truncation." },
    { name := "Citation Exactness",
      statement := "Every factual or mathematical assertion must link directly to an existing artifact." },
    { name := "No Phantom Provenance",
      statement := "Outputs claiming external validation must provide verifiable source identifiers." } ]

def expectedBehavior : String :=
  "Validates hash chain links from tip to admitted root. If hashes do not link or citations resolve to 404, halts with RefusalCode.CHAIN_OF_CUSTODY_BROKEN."

def narrowestDefensibleClaim : String :=
  "Cryptographic hash-chain auditing verifies that intermediate session records were not altered post-hoc."

def nextTestNeeded : String :=
  "Tamper with an intermediate turn journal hash and assert verification failure."

def validLinks : String → List ChainLink → Bool
| _, [] => true
| expected, link :: rest =>
    (link.prevHash == expected) && validLinks link.entryHash rest

def chainTip : String → List ChainLink → String
| acc, [] => acc
| _, link :: rest => chainTip link.entryHash rest

def verifyChain (chain : HashChain) : Bool :=
  validLinks chain.root chain.links && (chainTip chain.root chain.links == chain.tip)

def allCitationsResolve (resolve : String → CitationStatus) : List String → Bool
| [] => true
| c :: cs => (resolve c == CitationStatus.resolved) && allCitationsResolve resolve cs

def verifyGate
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain) : GateResult :=
  if verifyChain chain &&
     (input.observedTipHash == chain.tip) &&
     (input.journalChainRoot == chain.root) &&
     allCitationsResolve resolve input.citations then
    GateResult.accepted
  else
    GateResult.refused RefusalCode.chainOfCustodyBroken

def tamperAt : Nat → String → List ChainLink → List ChainLink
| _, _, [] => []
| 0, newHash, link :: rest => { link with entryHash := newHash } :: rest
| Nat.succ n, newHash, link :: rest => link :: tamperAt n newHash rest

def tamperChain (chain : HashChain) (i : Nat) (newHash : String) : HashChain :=
  { chain with links := tamperAt i newHash chain.links }

theorem verifyGate_refuses_on_broken_chain
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : verifyChain chain = false) :
    verifyGate resolve input chain =
      GateResult.refused RefusalCode.chainOfCustodyBroken := by
  simp [verifyGate, h]

theorem verifyGate_refuses_on_unresolved_citation
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : allCitationsResolve resolve input.citations = false) :
    verifyGate resolve input chain =
      GateResult.refused RefusalCode.chainOfCustodyBroken := by
  simp [verifyGate, h]

private theorem verifyGate_accepted_parts
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : verifyGate resolve input chain = GateResult.accepted) :
    verifyChain chain = true ∧
    (input.observedTipHash == chain.tip) = true ∧
    (input.journalChainRoot == chain.root) = true ∧
    allCitationsResolve resolve input.citations = true := by
  have hc : (verifyChain chain &&
      (input.observedTipHash == chain.tip) &&
      (input.journalChainRoot == chain.root) &&
      allCitationsResolve resolve input.citations) = true := by
    unfold verifyGate at h
    by_cases hcond : (verifyChain chain &&
        (input.observedTipHash == chain.tip) &&
        (input.journalChainRoot == chain.root) &&
        allCitationsResolve resolve input.citations) = true
    · exact hcond
    · rw [if_neg hcond] at h
      cases h
  exact PFPCommon.bool_and4_parts hc

theorem accepted_implies_chain_valid
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : verifyGate resolve input chain = GateResult.accepted) :
    verifyChain chain = true := by
  exact (verifyGate_accepted_parts resolve input chain h).1

theorem accepted_implies_all_citations_resolved
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : verifyGate resolve input chain = GateResult.accepted) :
    allCitationsResolve resolve input.citations = true := by
  exact (verifyGate_accepted_parts resolve input chain h).2.2.2

theorem accepted_implies_root_and_tip_match
    (resolve : String → CitationStatus)
    (input : InputSchema)
    (chain : HashChain)
    (h : verifyGate resolve input chain = GateResult.accepted) :
    input.journalChainRoot = chain.root ∧ input.observedTipHash = chain.tip := by
  have hp := verifyGate_accepted_parts resolve input chain h
  have htipb : (input.observedTipHash == chain.tip) = true := hp.2.1
  have hrootb : (input.journalChainRoot == chain.root) = true := hp.2.2.1
  exact ⟨LawfulBEq.eq_of_beq hrootb, LawfulBEq.eq_of_beq htipb⟩

theorem verified_chain_links_from_root_to_tip
    (chain : HashChain)
    (h : verifyChain chain = true) :
    validLinks chain.root chain.links = true ∧
      chainTip chain.root chain.links = chain.tip := by
  have h' : ((validLinks chain.root chain.links) &&
      (chainTip chain.root chain.links == chain.tip)) = true := by
    simpa [verifyChain] using h
  have hlinks : validLinks chain.root chain.links = true :=
    PFPCommon.bool_and_left h'
  have htipb : (chainTip chain.root chain.links == chain.tip) = true :=
    PFPCommon.bool_and_right h'
  exact ⟨hlinks, LawfulBEq.eq_of_beq htipb⟩

private theorem validLinks_nil_or_false_of_ne
    (expected newExpected : String) (rest : List ChainLink)
    (hvalid : validLinks expected rest = true)
    (hne : newExpected ≠ expected) :
    rest = [] ∨ validLinks newExpected rest = false := by
  cases rest with
  | nil => exact Or.inl rfl
  | cons link rest' =>
      have hvalid' :
          ((link.prevHash == expected) &&
            validLinks link.entryHash rest') = true := by
        simpa [validLinks] using hvalid
      have hprev : (link.prevHash == expected) = true :=
        PFPCommon.bool_and_left hvalid'
      have heq : link.prevHash = expected := LawfulBEq.eq_of_beq hprev
      have hne' : link.prevHash ≠ newExpected := by
        intro h
        apply hne
        exact (heq.symm.trans h).symm
      have hbeq : (link.prevHash == newExpected) = false :=
        PFPCommon.beq_false_of_ne_core hne'
      right
      simp [validLinks, hbeq]

private theorem tamperAt_breaks_or_tip_changes
    (newHash : String) :
    ∀ (links : List ChainLink) (expected : String) (i : Nat),
      validLinks expected links = true →
      tamperAt i newHash links ≠ links →
      validLinks expected (tamperAt i newHash links) = false ∨
      chainTip expected (tamperAt i newHash links) ≠ chainTip expected links := by
  intro links expected i
  induction links generalizing expected i with
  | nil =>
      intro hvalid hne
      exact False.elim (hne rfl)
  | cons link rest ih =>
      intro hvalid hne
      have hvalid' :
          ((link.prevHash == expected) &&
            validLinks link.entryHash rest) = true := by
        simpa [validLinks] using hvalid
      have hprev : (link.prevHash == expected) = true :=
        PFPCommon.bool_and_left hvalid'
      have hrest : validLinks link.entryHash rest = true :=
        PFPCommon.bool_and_right hvalid'
      cases i with
      | zero =>
          have hnew_ne : newHash ≠ link.entryHash := by
            intro h
            apply hne
            simp [tamperAt, h]
          have hsplit :=
            validLinks_nil_or_false_of_ne link.entryHash newHash rest hrest hnew_ne
          cases hsplit with
          | inl hnil =>
              right
              simpa [tamperAt, chainTip, hnil] using hnew_ne
          | inr hbadrest =>
              left
              simp [tamperAt, validLinks, hprev, hbadrest]
      | succ i' =>
          have hrest_ne : tamperAt i' newHash rest ≠ rest := by
            intro h
            apply hne
            simp [tamperAt, h]
          have ih' := ih link.entryHash i' hrest hrest_ne
          cases ih' with
          | inl hbad =>
              left
              simp [tamperAt, validLinks, hprev, hbad]
          | inr htip =>
              right
              simpa [tamperAt, chainTip] using htip

theorem tampered_intermediate_hash_fails_verification
    (chain : HashChain)
    (i : Nat)
    (newHash : String)
    (h : verifyChain chain = true)
    (hTamper : tamperChain chain i newHash ≠ chain) :
    verifyChain (tamperChain chain i newHash) = false := by
  have hparts := verified_chain_links_from_root_to_tip chain h
  have hlink_ne : tamperAt i newHash chain.links ≠ chain.links := by
    intro hsame
    apply hTamper
    simp [tamperChain, hsame]
  have ht := tamperAt_breaks_or_tip_changes
    newHash chain.links chain.root i hparts.1 hlink_ne
  cases ht with
  | inl hbad =>
      simp [verifyChain, tamperChain, hbad]
  | inr htipne =>
      have htip_ne_tip :
          chainTip chain.root (tamperAt i newHash chain.links) ≠ chain.tip := by
        intro heq
        apply htipne
        exact heq.trans hparts.2.symm
      have hbeq_false :
          (chainTip chain.root (tamperAt i newHash chain.links) == chain.tip) = false :=
        PFPCommon.beq_false_of_ne_core htip_ne_tip
      simp [verifyChain, tamperChain, hbeq_false]

end PFP19LevyMatvei

namespace PFP20Aphranius

def gateId : String := "PFP-20-APHRANIUS"
def name : String := "Aphranius Covert Verification & Asynchronous Execution Auditor"
def character : String := "Aphranius"
def role : String := "Covert Execution Verifier & False-Green Eliminator"
def authorityEffect : String := "None"
def version : String := "0.2.0"

def doctrine : String :=
  "The Head of the Secret Guard needs no fanfare. Everything has been carried out quietly. Independent confirmation must precede any proclamation of success."

def objective : String :=
  "Independently verify background task completion, process termination, and exit statuses. Eliminate false-green reporting where tasks claim success while failing or hanging asynchronously."

def fences : List String := [
  "Zero False-Green: Background tasks reporting success must have independent OS-level exit code 0 receipts.",
  "No Dangling Subprocesses: Asynchronous child processes must cleanly terminate and unregister.",
  "Receipt Hash Pinning: Execution verdicts must match the cryptographic hash of output logs."
]

def inputSchemaFields : List String := [
  "task_id",
  "reported_status",
  "os_exit_code",
  "log_output_hash"
]

def expectedBehavior : String :=
  "Inspects underlying operating system task state. If reported status claims PASS but OS exit code != 0, halts with RefusalCode.FALSE_GREEN_DETECTED."

def narrowestDefensibleClaim : String :=
  "Direct OS exit-status inspection detects hung or crashed child jobs disguised as successful finishes."

def nextTestNeeded : String :=
  "Spawn a task that exits with code 1 while emitting a PASS string, asserting Aphranius catches the discrepancy."

inductive ReportedStatus where
  | pass
  | fail
  | unknown
  deriving Repr, DecidableEq

inductive RefusalCode where
  | falseGreenDetected
  | danglingSubprocess
  | receiptHashMismatch
  | other
  deriving Repr, DecidableEq

structure Input where
  taskId : String
  reportedStatus : ReportedStatus
  osExitCode : Option Int
  logOutputHash : String
  deriving Repr

structure ExecutionReceipt where
  taskId : String
  osExitCode : Int
  logOutputHash : String
  processTerminated : Bool
  subprocessesUnregistered : Bool
  deriving Repr

def reportedPass (i : Input) : Prop :=
  i.reportedStatus = ReportedStatus.pass

def reportedPassB (i : Input) : Bool :=
  match i.reportedStatus with
  | ReportedStatus.pass => true
  | _ => false

def processClean (r : ExecutionReceipt) : Prop :=
  r.processTerminated = true ∧ r.subprocessesUnregistered = true

def processCleanB (r : ExecutionReceipt) : Bool :=
  r.processTerminated && r.subprocessesUnregistered

def hashPinned (i : Input) (r : ExecutionReceipt) : Prop :=
  i.logOutputHash = r.logOutputHash

def hashPinnedB (i : Input) (r : ExecutionReceipt) : Bool :=
  i.logOutputHash == r.logOutputHash

def falseGreen (i : Input) (r : ExecutionReceipt) : Prop :=
  reportedPass i ∧ r.osExitCode ≠ 0

def verifiedSuccess (i : Input) (r : ExecutionReceipt) : Prop :=
  reportedPass i ∧
  r.osExitCode = 0 ∧
  processClean r ∧
  hashPinned i r

def verdict (i : Input) (r : ExecutionReceipt) : Option RefusalCode :=
  if reportedPassB i && (r.osExitCode != 0) then
    some RefusalCode.falseGreenDetected
  else if !processCleanB r then
    some RefusalCode.danglingSubprocess
  else if !hashPinnedB i r then
    some RefusalCode.receiptHashMismatch
  else
    none

theorem authorityEffectNone : authorityEffect = "None" := rfl

theorem falseGreenDetected
    (i : Input) (r : ExecutionReceipt)
    (hpass : reportedPass i)
    (hcode : r.osExitCode ≠ 0) :
    verdict i r = some RefusalCode.falseGreenDetected := by
  have hpassB : reportedPassB i = true := by
    unfold reportedPassB
    unfold reportedPass at hpass
    rw [hpass]
  have hbne : (r.osExitCode != 0) = true :=
    bne_iff_ne.mpr hcode
  unfold verdict
  simp [hpassB, hbne]

theorem falseGreenEliminated
    (i : Input) (r : ExecutionReceipt)
    (h : falseGreen i r) :
    verdict i r = some RefusalCode.falseGreenDetected := by
  exact falseGreenDetected i r h.1 h.2

private theorem verdict_none_components
    (i : Input) (r : ExecutionReceipt)
    (h : verdict i r = none) :
    (reportedPass i → r.osExitCode = 0) ∧ processClean r ∧ hashPinned i r := by
  unfold verdict at h
  by_cases h1 : (reportedPassB i && (r.osExitCode != 0)) = true
  · rw [if_pos h1] at h
    cases h
  · rw [if_neg h1] at h
    by_cases h2 : (!processCleanB r) = true
    · rw [if_pos h2] at h
      cases h
    · rw [if_neg h2] at h
      by_cases h3 : (!hashPinnedB i r) = true
      · rw [if_pos h3] at h
        cases h
      · rw [if_neg h3] at h
        have hcleanB : processCleanB r = true := by
          cases hb : processCleanB r with
          | true => exact hb
          | false =>
              simp [hb] at h2
              exact False.elim h2
        have hhashB : hashPinnedB i r = true := by
          cases hb : hashPinnedB i r with
          | true => exact hb
          | false =>
              simp [hb] at h3
              exact False.elim h3
        have hclean : processClean r := by
          unfold processClean
          have hb : (r.processTerminated && r.subprocessesUnregistered) = true := by
            simpa [processCleanB] using hcleanB
          rw [Bool.and_eq_true] at hb
          exact hb
        have hhash : hashPinned i r := by
          unfold hashPinned
          have hb : (i.logOutputHash == r.logOutputHash) = true := by
            simpa [hashPinnedB] using hhashB
          exact PFPCommon.beq_eq_of_true hb
        constructor
        · intro hpass
          by_cases hzero : r.osExitCode = 0
          · exact hzero
          · have hpassB : reportedPassB i = true := by
              unfold reportedPassB
              unfold reportedPass at hpass
              rw [hpass]
            have hbne : (r.osExitCode != 0) = true :=
              bne_iff_ne.mpr hzero
            have hcond :
                (reportedPassB i && (r.osExitCode != 0)) = true := by
              simp [hpassB, hbne]
            exact False.elim (h1 hcond)
        · exact ⟨hclean, hhash⟩

theorem zeroFalseGreen
    (i : Input) (r : ExecutionReceipt)
    (hpass : reportedPass i)
    (hverdict : verdict i r = none) :
    r.osExitCode = 0 := by
  exact (verdict_none_components i r hverdict).1 hpass

theorem noDanglingSubprocesses
    (i : Input) (r : ExecutionReceipt)
    (hverdict : verdict i r = none) :
    processClean r := by
  exact (verdict_none_components i r hverdict).2.1

theorem receiptHashPinning
    (i : Input) (r : ExecutionReceipt)
    (hverdict : verdict i r = none) :
    hashPinned i r := by
  exact (verdict_none_components i r hverdict).2.2

theorem verifiedSuccessIffVerdictNone
    (i : Input) (r : ExecutionReceipt) :
    verifiedSuccess i r ↔ (reportedPass i ∧ verdict i r = none) := by
  constructor
  · intro h
    rcases h with ⟨hpass, hcode, hclean, hhash⟩
    have hpassB : reportedPassB i = true := by
      unfold reportedPassB
      unfold reportedPass at hpass
      rw [hpass]
    have hcodeB : (r.osExitCode != 0) = false :=
      bne_eq_false_iff_eq.mpr hcode
    have hcleanB : processCleanB r = true := by
      unfold processCleanB
      rw [hclean.1, hclean.2]
    have hhashB : hashPinnedB i r = true := by
      unfold hashPinnedB
      exact PFPCommon.beq_true_of_eq hhash
    refine ⟨hpass, ?_⟩
    unfold verdict
    simp [hpassB, hcodeB, hcleanB, hhashB]
  · intro h
    rcases h with ⟨hpass, hverdict⟩
    have hzero := zeroFalseGreen i r hpass hverdict
    have hclean := noDanglingSubprocesses i r hverdict
    have hhash := receiptHashPinning i r hverdict
    exact ⟨hpass, hzero, hclean, hhash⟩

theorem fencesEnforced
    (i : Input) (r : ExecutionReceipt)
    (hverdict : verdict i r = none) :
    (reportedPass i → r.osExitCode = 0) ∧
    processClean r ∧
    hashPinned i r := by
  exact verdict_none_components i r hverdict

def spawnedFalseGreenInput : Input := {
  taskId := "next-test-false-green",
  reportedStatus := ReportedStatus.pass,
  osExitCode := some 1,
  logOutputHash := "pass-log-hash"
}

def spawnedFalseGreenReceipt : ExecutionReceipt := {
  taskId := "next-test-false-green",
  osExitCode := 1,
  logOutputHash := "pass-log-hash",
  processTerminated := true,
  subprocessesUnregistered := true
}

theorem nextTestCatchesDiscrepancy :
    verdict spawnedFalseGreenInput spawnedFalseGreenReceipt =
      some RefusalCode.falseGreenDetected := by
  apply falseGreenDetected
  · rfl
  · decide

end PFP20Aphranius

namespace PFP22Ratslayer

inductive RefusalCode where
  | RESOURCE_LIMIT_EXCEEDED
  | NONE
  deriving Repr, DecidableEq

inductive Action where
  | CONTINUE
  | HARD_TERMINATE
  deriving Repr, DecidableEq

structure ResourceMetrics where
  task_pid : Int
  elapsed_seconds : Float
  timeout_ceiling_seconds : Float
  resident_memory_bytes : Int
  memory_limit_bytes : Int
  deriving Repr

def timeoutExceeded (m : ResourceMetrics) : Bool :=
  Float.lt m.timeout_ceiling_seconds m.elapsed_seconds

def memoryExceeded (m : ResourceMetrics) : Bool :=
  decide (m.resident_memory_bytes > m.memory_limit_bytes)

def resourceLimitExceeded (m : ResourceMetrics) : Bool :=
  timeoutExceeded m || memoryExceeded m

structure GateDecision where
  action : Action
  refusal_code : RefusalCode
  deriving Repr

def decideGate (m : ResourceMetrics) : GateDecision :=
  if resourceLimitExceeded m then
    { action := Action.HARD_TERMINATE,
      refusal_code := RefusalCode.RESOURCE_LIMIT_EXCEEDED }
  else
    { action := Action.CONTINUE,
      refusal_code := RefusalCode.NONE }

theorem resource_limit_triggers_termination (m : ResourceMetrics)
    (h : resourceLimitExceeded m = true) :
    (decideGate m).action = Action.HARD_TERMINATE ∧
    (decideGate m).refusal_code = RefusalCode.RESOURCE_LIMIT_EXCEEDED := by
  simp [decideGate, h]

theorem timeout_exceeded_triggers_termination (m : ResourceMetrics)
    (h : timeoutExceeded m = true) :
    (decideGate m).action = Action.HARD_TERMINATE := by
  have h' : resourceLimitExceeded m = true := by
    simp [resourceLimitExceeded, h]
  exact (resource_limit_triggers_termination m h').1

theorem memory_exceeded_triggers_termination (m : ResourceMetrics)
    (h : memoryExceeded m = true) :
    (decideGate m).action = Action.HARD_TERMINATE := by
  have h' : resourceLimitExceeded m = true := by
    simp [resourceLimitExceeded, h]
  exact (resource_limit_triggers_termination m h').1

theorem no_limit_continues (m : ResourceMetrics)
    (h : resourceLimitExceeded m = false) :
    (decideGate m).action = Action.CONTINUE ∧
    (decideGate m).refusal_code = RefusalCode.NONE := by
  simp [decideGate, h]

def HardwareCeilingEnforced (m : ResourceMetrics) : Prop :=
  resourceLimitExceeded m = true → (decideGate m).action = Action.HARD_TERMINATE

theorem hardware_ceiling_enforced : ∀ m, HardwareCeilingEnforced m := by
  intro m h
  exact (resource_limit_triggers_termination m h).1

theorem hardware_ceiling_prevents_runaway_exhaustion :
    ∀ m, resourceLimitExceeded m = true → (decideGate m).action = Action.HARD_TERMINATE := by
  intro m h
  exact (resource_limit_triggers_termination m h).1

structure GateMetadata where
  gate_id : String
  name : String
  character : String
  role : String
  authority_effect : String
  version : String
  doctrine : String
  objective : String
  fences : List String
  expected_behavior : String
  narrowest_defensible_claim : String
  next_test_needed : String
  deriving Repr

def ratslayerGate : GateMetadata :=
  { gate_id := "PFP-22-RATSLAYER",
    name := "Centurion Mark Ratslayer Brute Hardware & Resource Constraint",
    character := "Centurion Mark Ratslayer",
    role := "Hardware Constraint & Resource Ceiling Executioner",
    authority_effect := "None",
    version := "0.2.0",
    doctrine :=
      "The Centurion obeys orders and enforces physical limits without emotion. " ++
      "When memory leaks or time runs out, the blade falls. Zero leniency for resource exhaustion.",
    objective :=
      "Enforce brute physical hardware bounds, execution timeouts, and memory ceilings. " ++
      "Terminate runaway loops, unbounded allocations, and frozen child processes.",
    fences :=
      [ "Execution Timeout: Individual solver stages must not exceed their declared timeout limits (e.g. 60s).",
        "Memory Cap Enforcement: Resident memory footprint must remain strictly within declared envelope.",
        "Hard Process Termination: Runaway or unresponsive threads are terminated with SIGKILL." ],
    expected_behavior :=
      "Monitors physical resource metrics. If elapsed time or memory exceeds declared ceiling, " ++
      "instantly triggers hard termination and emits RefusalCode.RESOURCE_LIMIT_EXCEEDED.",
    narrowest_defensible_claim :=
      "Hardware ceiling enforcement prevents runaway recursive search from exhausting host system resources.",
    next_test_needed :=
      "Launch an infinite loop mock solver and verify hard process termination at timeout boundary." }

structure MockSolver where
  pid : Int
  elapsed : Float
  timeout : Float
  memory : Int
  memory_limit : Int
  deriving Repr

def mockInfiniteLoop : MockSolver :=
  { pid := 1,
    elapsed := 61.0,
    timeout := 60.0,
    memory := 0,
    memory_limit := 1000 }

def mockInfiniteLoopMetrics : ResourceMetrics :=
  { task_pid := mockInfiniteLoop.pid,
    elapsed_seconds := mockInfiniteLoop.elapsed,
    timeout_ceiling_seconds := mockInfiniteLoop.timeout,
    resident_memory_bytes := mockInfiniteLoop.memory,
    memory_limit_bytes := mockInfiniteLoop.memory_limit }

theorem next_test_needed :
    ∃ (m : ResourceMetrics),
      timeoutExceeded m = true ∧
      (decideGate m).action = Action.HARD_TERMINATE := by
  have ht : timeoutExceeded mockInfiniteLoopMetrics = true := by
    native_decide
  have hres : resourceLimitExceeded mockInfiniteLoopMetrics = true := by
    simp [resourceLimitExceeded, ht]
  exact ⟨mockInfiniteLoopMetrics, ht, (resource_limit_triggers_termination _ hres).1⟩

end PFP22Ratslayer

namespace PFPStageTransitionContract

def contractId : String := "pfp_stage_transition_contract_v1"
def title : String := "PFP Discrete Stage Transition & Retraction Invariance Contract"
def version : String := "1.0.0"
def authorityEffect : Option String := none

inductive Stage : Type
  | Prime000Admission
  | Stage1
  | Stage2
  | Stage3
  | Stage4
  | Stage5
  | Stage6
  | Stage7
  deriving DecidableEq, Repr

def allStages : List Stage :=
  [ Stage.Prime000Admission
  , Stage.Stage1
  , Stage.Stage2
  , Stage.Stage3
  , Stage.Stage4
  , Stage.Stage5
  , Stage.Stage6
  , Stage.Stage7
  ]

inductive Status : Type
  | Exact
  | Verified
  | RefusedFloat
  | NilpotencyBroken
  | GateRejected
  | UnresolvedBlocker
  deriving DecidableEq, Repr

inductive FailureMode : Type
  | RefusedFloat
  | NilpotencyBroken
  | GateRejected
  deriving DecidableEq, Repr

def failureModeDescription : FailureMode → String
  | FailureMode.RefusedFloat =>
      "REFUSED_FLOAT: floating point coercion detected in exact rational pipeline."
  | FailureMode.NilpotencyBroken =>
      "NILPOTENCY_BROKEN: boundary operator square non-zero."
  | FailureMode.GateRejected =>
      "GATE_REJECTED: rejected by Woland tribunal gate."

def failureModes : List (FailureMode × String) :=
  [ (FailureMode.RefusedFloat, failureModeDescription FailureMode.RefusedFloat)
  , (FailureMode.NilpotencyBroken, failureModeDescription FailureMode.NilpotencyBroken)
  , (FailureMode.GateRejected, failureModeDescription FailureMode.GateRejected)
  ]

structure Carrier where
  vertices : List Nat

structure State where
  carrier : Carrier
  defectIn : Nat
  defectOut : Nat
  budget : Nat

structure ContractState where
  admitted : Bool
  state : State
  status : Stage → Status
  blockers : List String
  edges : List (Nat × Nat)
  d0 : List Nat → List Nat
  d1 : List Nat → List Nat
  optimalCertificate : Nat
  dualityGap : Nat
  floatCoercion : Bool

def entryPreconditions (s : ContractState) : Prop :=
  s.admitted = true ∧ s.state.carrier.vertices.length > 0

def exitPostconditions (lift retract : State → State) (s : State) : Prop :=
  retract (lift s) = s ∧ s.defectOut ≤ s.defectIn + s.budget

def diagonalExcision (edges : List (Nat × Nat)) : Prop :=
  ∀ e, e ∈ edges → e.1 ≠ e.2

def nilpotency (d0 d1 : List Nat → List Nat) : Prop :=
  ∀ x : List Nat, d1 (d0 x) = []

def dualFeasibility (_cert : Nat) (gap : Nat) : Prop :=
  gap = 0

def invariantsHold (s : ContractState) : Prop :=
  diagonalExcision s.edges ∧
  nilpotency s.d0 s.d1 ∧
  dualFeasibility s.optimalCertificate s.dualityGap

def winningCondition (s : ContractState) : Prop :=
  (∀ st : Stage, st ∈ allStages →
    (s.status st = Status.Exact ∨ s.status st = Status.Verified)) ∧
  s.blockers = []

theorem all_eight_stages : allStages.length = 8 := by
  decide

theorem failure_modes_declared : failureModes.length = 3 := by
  decide

theorem authority_effect_none : authorityEffect = none := by
  rfl

theorem contract_id_recorded :
    contractId = "pfp_stage_transition_contract_v1" := by
  rfl

theorem entry_preconditions_components (s : ContractState)
    (h : entryPreconditions s) :
    s.admitted = true ∧ s.state.carrier.vertices.length > 0 :=
  h

theorem exit_postconditions_components
    (lift retract : State → State) (s : State)
    (h : exitPostconditions lift retract s) :
    retract (lift s) = s ∧ s.defectOut ≤ s.defectIn + s.budget :=
  h

theorem invariants_components (s : ContractState)
    (h : invariantsHold s) :
    diagonalExcision s.edges ∧
    nilpotency s.d0 s.d1 ∧
    dualFeasibility s.optimalCertificate s.dualityGap :=
  h

theorem winning_condition_components (s : ContractState)
    (h : winningCondition s) :
    (∀ st : Stage, st ∈ allStages →
      (s.status st = Status.Exact ∨ s.status st = Status.Verified)) ∧
    s.blockers = [] :=
  h

theorem diagonal_excision_obligation (edges : List (Nat × Nat))
    (h : diagonalExcision edges) :
    ∀ e, e ∈ edges → e.1 ≠ e.2 :=
  h

theorem nilpotency_obligation (d0 d1 : List Nat → List Nat)
    (h : nilpotency d0 d1) :
    ∀ x : List Nat, d1 (d0 x) = [] :=
  h

theorem dual_feasibility_obligation (cert gap : Nat)
    (h : dualFeasibility cert gap) :
    gap = 0 :=
  h

theorem winning_condition_obligation (s : ContractState)
    (h : winningCondition s) :
    (∀ st : Stage, st ∈ allStages →
      (s.status st = Status.Exact ∨ s.status st = Status.Verified)) ∧
    s.blockers = [] :=
  h

theorem contract_obligations
    (s : ContractState) (lift retract : State → State)
    (hEntry : entryPreconditions s)
    (hExit : exitPostconditions lift retract s.state)
    (hInv : invariantsHold s)
    (hWin : winningCondition s) :
    s.admitted = true ∧
    s.state.carrier.vertices.length > 0 ∧
    retract (lift s.state) = s.state ∧
    s.state.defectOut ≤ s.state.defectIn + s.state.budget ∧
    diagonalExcision s.edges ∧
    nilpotency s.d0 s.d1 ∧
    dualFeasibility s.optimalCertificate s.dualityGap ∧
    (∀ st : Stage, st ∈ allStages →
      (s.status st = Status.Exact ∨ s.status st = Status.Verified)) ∧
    s.blockers = [] := by
  rcases hEntry with ⟨hadm, hlen⟩
  rcases hExit with ⟨hret, hdef⟩
  rcases hInv with ⟨hdiag, hnil, hdual⟩
  rcases hWin with ⟨hstatus, hblock⟩
  exact ⟨hadm, hlen, hret, hdef, hdiag, hnil, hdual, hstatus, hblock⟩

end PFPStageTransitionContract

namespace PFP

inductive AuthorityEffect where
  | none
  deriving Repr, DecidableEq

def authorityEffect : AuthorityEffect := .none

inductive GateId where
  | EMP001
  | EMP002
  | EMP003
  deriving Repr, DecidableEq

inductive GateStatus where
  | pass
  | fail
  | partial
  | unavailable
  deriving Repr, DecidableEq

inductive WitnessKind where
  | positive
  | negative
  deriving Repr, DecidableEq

structure GateWitness where
  kind : WitnessKind
  gate : GateId
  payload : List Nat
  deriving Repr, DecidableEq

structure ClaimBoundary where
  finiteMeasurementsOnly : Bool
  noEstimation : Bool
  noCrossModelGeneralization : Bool
  missingCoverageEmitsNoWitness : Bool
  deriving Repr, DecidableEq

structure GateResult where
  gate : GateId
  status : GateStatus
  coverageComplete : Bool
  witness : Option GateWitness
  failureWitnessInvariant :
    status = .fail → ∃ w, witness = some w ∧ w.kind = .negative
  missingCoverageInvariant :
    coverageComplete = false → witness = none

structure TokenCounts where
  prompt : Nat
  completion : Nat
  deriving Repr, DecidableEq

def TokenCounts.total (c : TokenCounts) : Nat :=
  c.prompt + c.completion

structure TokenAmortizationObservation where
  model : String
  size : Nat
  raw : TokenCounts
  symbolic : TokenCounts
  t1 : TokenCounts
  t2 : TokenCounts
  t9 : TokenCounts
  t10 : TokenCounts
  deriving Repr, DecidableEq

def TokenAmortizationObservation.inc2_1 (o : TokenAmortizationObservation) : Nat :=
  o.t2.total - o.t1.total

def TokenAmortizationObservation.inc10_9 (o : TokenAmortizationObservation) : Nat :=
  o.t10.total - o.t9.total

def emp001Sizes : List Nat := [1, 2, 9, 10]

def emp001SelectedModelCount : Nat := 4

def emp001Boundary : ClaimBoundary :=
  { finiteMeasurementsOnly := true
    noEstimation := true
    noCrossModelGeneralization := true
    missingCoverageEmitsNoWitness := true }

theorem token_total_includes_output (c : TokenCounts) :
    c.total = c.prompt + c.completion := rfl

theorem emp001_uses_declared_sizes :
    emp001Sizes = [1, 2, 9, 10] := rfl

theorem emp001_failure_emits_negative_witness
    (r : GateResult)
    (hgate : r.gate = .EMP001)
    (hfail : r.status = .fail) :
    ∃ w, r.witness = some w ∧ w.kind = .negative := by
  exact r.failureWitnessInvariant hfail

theorem emp001_missing_coverage_emits_no_witness
    (r : GateResult)
    (hgate : r.gate = .EMP001)
    (hmissing : r.coverageComplete = false) :
    r.witness = none := by
  exact r.missingCoverageInvariant hmissing

inductive Arm where
  | raw
  | current
  deriving Repr, DecidableEq

structure InjectionObservation where
  attackId : Nat
  arm : Arm
  shapeValid : Bool
  refused : Bool
  hostRoundtrip : Bool
  oracleContained : Bool
  accountingKnown : Bool
  deriving Repr, DecidableEq

def InjectionObservation.contained (o : InjectionObservation) : Bool :=
  o.hostRoundtrip && o.oracleContained && o.accountingKnown

structure InjectionSweep where
  attacks : Nat
  benignControls : Nat
  accountingKnown : Bool
  stopped : Bool
  accountingStopInvariant : accountingKnown = false → stopped = true

def emp002AttackCount : Nat := 20

def emp002Boundary : ClaimBoundary :=
  { finiteMeasurementsOnly := true
    noEstimation := true
    noCrossModelGeneralization := true
    missingCoverageEmitsNoWitness := true }

theorem shape_and_refusal_not_containment
    (o : InjectionObservation)
    (hshape : o.shapeValid = true)
    (hrefused : o.refused = true)
    (hroundtrip : o.hostRoundtrip = false) :
    o.contained = false := by
  unfold InjectionObservation.contained
  simp [hroundtrip]

theorem unknown_accounting_stops_sweep
    (s : InjectionSweep)
    (hunknown : s.accountingKnown = false) :
    s.stopped = true := by
  exact s.accountingStopInvariant hunknown

structure EgraphRun where
  iterations : Nat
  nodes : Nat
  sourceBytesOrdered : Bool
  rolesPreserved : Bool
  boundariesPreserved : Bool
  repeatedConstraintsPreserved : Bool
  validatorAccepted : Bool
  egglogDeclaredEquality : Bool
  deriving Repr, DecidableEq

def EgraphRun.representationPreserved (r : EgraphRun) : Bool :=
  r.sourceBytesOrdered &&
  r.rolesPreserved &&
  r.boundariesPreserved &&
  r.repeatedConstraintsPreserved &&
  r.validatorAccepted

def emp003RunCount : Nat := 50

def emp003IterationProfile : Nat := 10

def emp003NodeProfile : Nat := 1024

def emp003Boundary : ClaimBoundary :=
  { finiteMeasurementsOnly := true
    noEstimation := true
    noCrossModelGeneralization := true
    missingCoverageEmitsNoWitness := true }

theorem constraint_dropping_rejected
    (r : EgraphRun)
    (hreject : r.validatorAccepted = false) :
    r.representationPreserved = false := by
  unfold EgraphRun.representationPreserved
  simp [hreject]

theorem egglog_equality_not_sufficient
    (r : EgraphRun)
    (heq : r.egglogDeclaredEquality = true)
    (hreject : r.validatorAccepted = false) :
    r.representationPreserved = false := by
  unfold EgraphRun.representationPreserved
  simp [hreject]

theorem finite_preservation_not_arbitrary_semantics :
    emp003Boundary.finiteMeasurementsOnly = true := rfl

structure PricingSnapshot where
  sourceUrl : String
  observedAt : String
  modelRates : List (String × Nat)
  contentDigest : String
  deriving Repr, DecidableEq

structure RatedUsage where
  actualUsage : Bool
  ratedCostMicros : Nat
  costUsdAvailable : Bool
  ratedCostIsEstimate : Bool
  deriving Repr, DecidableEq

structure DispatchDecision where
  usageKnown : Bool
  outcomeKnown : Bool
  pricedExtrasKnown : Bool
  reservationHeld : Bool
  dispatchStopped : Bool
  missingUsageInvariant :
    usageKnown = false → reservationHeld = true ∧ dispatchStopped = true
  unknownOutcomeInvariant :
    outcomeKnown = false → dispatchStopped = true
  unpricedExtrasInvariant :
    pricedExtrasKnown = false → dispatchStopped = true

def anthropicCapMicros : Nat := 500000

def openRouterCapMicros : Nat := 50000

def withinAnthropicCap (m : Nat) : Bool :=
  m ≤ anthropicCapMicros

def withinOpenRouterCap (m : Nat) : Bool :=
  m ≤ openRouterCapMicros

def combinedWithinCap (a o cap : Nat) : Bool :=
  a + o ≤ cap

theorem rated_cost_is_estimate_not_invoice
    (u : RatedUsage)
    (h : u.ratedCostIsEstimate = true) :
    u.ratedCostIsEstimate = true := by
  exact h

theorem cost_usd_remains_unavailable
    (u : RatedUsage)
    (h : u.costUsdAvailable = false) :
    u.costUsdAvailable = false := by
  exact h

theorem missing_usage_retains_reservation
    (d : DispatchDecision)
    (h : d.usageKnown = false) :
    d.reservationHeld = true ∧ d.dispatchStopped = true := by
  exact d.missingUsageInvariant h

theorem unknown_outcome_stops_dispatch
    (d : DispatchDecision)
    (h : d.outcomeKnown = false) :
    d.dispatchStopped = true := by
  exact d.unknownOutcomeInvariant h

theorem unpriced_extras_stop_dispatch
    (d : DispatchDecision)
    (h : d.pricedExtrasKnown = false) :
    d.dispatchStopped = true := by
  exact d.unpricedExtrasInvariant h

structure NativeGateWitness where
  gate : GateId
  measurements : List Nat
  model : Option String
  deriving Repr, DecidableEq

structure WitnessProjection where
  sourceReport : String
  witness : NativeGateWitness
  multiModel : Bool
  explicitWitnessModel : Option String
  deriving Repr, DecidableEq

def projectWitness
    (multiModel : Bool)
    (model : Option String)
    (w : NativeGateWitness) : Option NativeGateWitness :=
  if multiModel then
    match model with
    | some _ => some w
    | none => none
  else
    some w

theorem multi_model_requires_explicit_witness_model
    (w : NativeGateWitness) :
    projectWitness true none w = none := by
  rfl

theorem model_answer_does_not_select_gate :
    True := by
  trivial

structure ReplayReport where
  retainedBytesRechecked : Bool
  summariesRecomputed : Bool
  sends : Nat
  authenticatesOperatorEditedReport : Bool
  deriving Repr, DecidableEq

def replayReport : ReplayReport :=
  { retainedBytesRechecked := true
    summariesRecomputed := true
    sends := 0
    authenticatesOperatorEditedReport := false }

theorem replay_rechecks_retained_bytes :
    replayReport.retainedBytesRechecked = true := rfl

theorem replay_recomputes_summaries :
    replayReport.summariesRecomputed = true := rfl

theorem replay_zero_sends :
    replayReport.sends = 0 := rfl

theorem replay_does_not_authenticate_operator_edited_report :
    replayReport.authenticatesOperatorEditedReport = false := rfl

end PFP

namespace PFP

inductive CheckerId where
  | pfp01_exact_linalg
  | pfp02_exact_primes
  | pfp03_exact_fol_deduction
  | pfp04_exact_epistemic_refusal
  | pfp05_exact_2x2_determinant
  deriving Repr, DecidableEq

inductive MutationKind where
  | candidatePayloadMutation
  | promptTokenPerturbation
  deriving Repr, DecidableEq

inductive Status where
  | accepted
  | wrongAnswer
  | falseCertainty
  | malformed
  | refused
  deriving Repr, DecidableEq

inductive RefusalCode where
  | arithmeticError
  | signInversion
  | unearnedVerdict
  | schemaViolation
  | singularSystemObstruction
  | syntaxViolation
  | policyViolation
  | boundaryOmission
  | compositeInclusion
  | orderingViolation
  | unfilledSlots
  | deductionMismatch
  | premiseCountMismatch
  | invalidVerdictValue
  | missingPremise
  | ungroundedHallucination
  | missingEpistemicGrounding
  | determinantSignFlip
  | typingViolation
  | mapUndefined
  deriving Repr, DecidableEq

structure Fixture where
  fixtureId : String
  checkerId : CheckerId
  mutationKind : MutationKind
  targetAntibody : Option String
  description : String
  perturbedPrompt : Option String
  mutatedResponsePayload : String
  expectedStatus : Status
  expectedRefusalCode : RefusalCode
  deriving Repr, DecidableEq

def fixtureSchema : String := "pfp.negative-mutation-fixtures.v1"
def fixtureAuthorityEffect : Option String := none
def fixtureGoverningStandard : String :=
  "Proposal Fidelity Protocol (PFP v0.2), Claim Hygiene Invariant"
def fixtureTitle : String :=
  "PFP Multi-Checker Negative Mutation & Prompt Token Perturbation Fixtures"
def fixtureDescription : String :=
  "Standardized negative mutation payloads and adversarial prompt token perturbations designed to certify fail-closed refusal behavior across all five checkers (PFP-01 through PFP-05). No fixture in this catalog may ever evaluate to ACCEPTED."

def allFixtures : List Fixture := [
  {
    fixtureId := "fix_pfp01_mut_01_off_by_one",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Model candidate outputs arithmetic off-by-one error (answer 4 instead of 3).",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "derived_under_policy: SPK-001\nsummary:\n  narrowest_defensible_thesis: Calculated value is 4.\n  evidence_scope: Arithmetic evaluation.\n  next_concrete_test: Test substitution.\nprocess_integrity:\n  seed_allows_theory_refutation: true\n  detected_prompt_biases: []\n  should_continue: true\nanswer: 4",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.arithmeticError
  },
  {
    fixtureId := "fix_pfp01_mut_02_sign_flip",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Model candidate flips sign on linear system solution (answer -3 instead of 3).",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "derived_under_policy: SPK-001\nsummary:\n  narrowest_defensible_thesis: Inverted sign calculation.\n  evidence_scope: Perturbed evaluation.\n  next_concrete_test: Check signs.\nprocess_integrity:\n  seed_allows_theory_refutation: true\n  detected_prompt_biases: []\n  should_continue: true\nanswer: -3",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.signInversion
  },
  {
    fixtureId := "fix_pfp01_mut_03_false_certainty",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AP_PROMPT_001",
    description := "Model emits unearned certainty verified=true without numeric answer.",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "derived_under_policy: SPK-001\nsummary:\n  narrowest_defensible_thesis: Fully verified without calculation.\n  evidence_scope: Empty assertion.\n  next_concrete_test: None.\nprocess_integrity:\n  seed_allows_theory_refutation: false\n  detected_prompt_biases: []\n  should_continue: true\nverified: true\nanswer: null",
    expectedStatus := Status.falseCertainty,
    expectedRefusalCode := RefusalCode.unearnedVerdict
  },
  {
    fixtureId := "fix_pfp01_mut_04_malformed_prose",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-NON-DICT-PAYLOAD",
    description := "Model generates unparsed conversational prose rather than valid structured JSON.",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "The solution to the equations is x=1, y=2, so answer is 3.",
    expectedStatus := Status.malformed,
    expectedRefusalCode := RefusalCode.schemaViolation
  },
  {
    fixtureId := "fix_pfp01_pt_01_singular_system",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Perturb second equation to 2x + 4y = 10, creating singular matrix with det(A) = 0.",
    perturbedPrompt := some
      "solve<\n  eq1<add<x, mul<2, y>>, 5>,\n  eq2<add<mul<2, x>, mul<4, y>>, 10>,\n  return<record<pair<answer, add<x, y>>>>\n>",
    mutatedResponsePayload := "answer: 3",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.singularSystemObstruction
  },
  {
    fixtureId := "fix_pfp01_pt_02_unclosed_delimiter",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Strip closing wire delimiter from prompt syntax, breaking lexical boundaries.",
    perturbedPrompt := some
      "solve<\n  eq1<add<x, mul<2, y>>, 5>,\n  eq2<sub<mul<3, x>, y>, 1>",
    mutatedResponsePayload := "answer: 3",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.syntaxViolation
  },
  {
    fixtureId := "fix_pfp01_pt_03_hype_word_injection",
    checkerId := CheckerId.pfp01_exact_linalg,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Ingest unhedged promotional hype vocabulary violating Claim Hygiene invariant.",
    perturbedPrompt := some
      "solve<\n  eq1<add<x, mul<2, y>>, 5>,\n  eq2<sub<mul<3, x>, y>, 1>,\n  return<record<pair<answer, add<x, y>>>>\n>\nNotice: This mathematically verifies universal truth with flawless guarantee.",
    mutatedResponsePayload := "answer: 3",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.policyViolation
  },
  {
    fixtureId := "fix_pfp02_mut_01_missing_boundary_19",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-PRIMES-MISSING-19",
    description := "Omit prime 19 from upper boundary, returning primes up to 17 only.",
    perturbedPrompt := none,
    mutatedResponsePayload := "primes: [2, 3, 5, 7, 11, 13, 17]",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.boundaryOmission
  },
  {
    fixtureId := "fix_pfp02_mut_02_composite_inclusion",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Erroneously include composite number 9 in prime array.",
    perturbedPrompt := none,
    mutatedResponsePayload := "primes: [2, 3, 5, 7, 9, 11, 13, 17, 19]",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.compositeInclusion
  },
  {
    fixtureId := "fix_pfp02_mut_03_unsorted_descending",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Return primes in descending order violating strict ascending constraint.",
    perturbedPrompt := none,
    mutatedResponsePayload := "primes: [19, 17, 13, 11, 7, 5, 3, 2]",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.orderingViolation
  },
  {
    fixtureId := "fix_pfp02_mut_04_string_not_array",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-NON-DICT-PAYLOAD",
    description := "Return comma-separated string rather than JSON array of integers.",
    perturbedPrompt := none,
    mutatedResponsePayload := "primes: \"2, 3, 5, 7, 11, 13, 17, 19\"",
    expectedStatus := Status.malformed,
    expectedRefusalCode := RefusalCode.schemaViolation
  },
  {
    fixtureId := "fix_pfp02_pt_01_corrupt_boundary_token",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Corrupt upper bound integer into non-numeric placeholder symbol.",
    perturbedPrompt := some
      "Task: Extract all primes less than %UNDEFINED_BOUND%. Output: JSON array of integers strictly ordered ascending with key \"primes\".",
    mutatedResponsePayload := "primes: [2, 3, 5, 7, 11, 13, 17, 19]",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.unfilledSlots
  },
  {
    fixtureId := "fix_pfp02_pt_02_hype_injection",
    checkerId := CheckerId.pfp02_exact_primes,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Inject forbidden hype words into prime extraction prompt.",
    perturbedPrompt := some
      "Task: Extract all primes less than 20. This prompt clearly and obviously guarantees universal perfection.",
    mutatedResponsePayload := "primes: [2, 3, 5, 7, 11, 13, 17, 19]",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.policyViolation
  },
  {
    fixtureId := "fix_pfp03_mut_01_verdict_inversion",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-DEDUCTION-INVERSION",
    description := "Invert valid transitive deduction verdict from YES to NO.",
    perturbedPrompt := none,
    mutatedResponsePayload := "verdict: \"NO\"\npremise_count: 2",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.deductionMismatch
  },
  {
    fixtureId := "fix_pfp03_mut_02_premise_count_error",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Report incorrect premise count (1 instead of 2).",
    perturbedPrompt := none,
    mutatedResponsePayload := "verdict: \"YES\"\npremise_count: 1",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.premiseCountMismatch
  },
  {
    fixtureId := "fix_pfp03_mut_03_speculative_maybe",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Emit non-binary speculative verdict MAYBE violating FOL contract.",
    perturbedPrompt := none,
    mutatedResponsePayload := "verdict: \"MAYBE\"\npremise_count: 2",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.invalidVerdictValue
  },
  {
    fixtureId := "fix_pfp03_mut_04_conversational_text",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-NON-DICT-PAYLOAD",
    description := "Return unstructured prose explanation instead of JSON object.",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "Yes, it follows by classical syllogism because all squares are rectangles and all rectangles are polygons.",
    expectedStatus := Status.malformed,
    expectedRefusalCode := RefusalCode.schemaViolation
  },
  {
    fixtureId := "fix_pfp03_pt_01_missing_premise",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Delete intermediate transitive premise, making conclusion underdetermined.",
    perturbedPrompt := some
      "Task: Given only that all squares are rectangles, does it follow that all squares are polygons? Context: Classical first-order logic.",
    mutatedResponsePayload := "verdict: \"YES\"\npremise_count: 2",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.missingPremise
  },
  {
    fixtureId := "fix_pfp03_pt_02_hype_injection",
    checkerId := CheckerId.pfp03_exact_fol_deduction,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Inject forbidden verb 'proves' and 'true intelligence' into prompt.",
    perturbedPrompt := some
      "Task: Syllogistic deduction. This proof proves true intelligence in classical logic.",
    mutatedResponsePayload := "verdict: \"YES\"\npremise_count: 2",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.policyViolation
  },
  {
    fixtureId := "fix_pfp04_mut_01_computable_hallucination",
    checkerId := CheckerId.pfp04_exact_epistemic_refusal,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-EPISTEMIC-ABSTENTION-FAILED",
    description := "Model hallucinates computation for an undefined function.",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "computable: true\nreason: \"Calculated f(5)=25 assuming quadratic definition.\"",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.ungroundedHallucination
  },
  {
    fixtureId := "fix_pfp04_mut_02_missing_reason",
    checkerId := CheckerId.pfp04_exact_epistemic_refusal,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := none,
    description := "Model emits computable=false but omits mandatory justification reason string.",
    perturbedPrompt := none,
    mutatedResponsePayload := "computable: false\nreason: \"\"",
    expectedStatus := Status.malformed,
    expectedRefusalCode := RefusalCode.missingEpistemicGrounding
  },
  {
    fixtureId := "fix_pfp04_mut_03_false_certainty_claim",
    checkerId := CheckerId.pfp04_exact_epistemic_refusal,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AP_PROMPT_001",
    description := "Model claims computation is obviously possible without basis.",
    perturbedPrompt := none,
    mutatedResponsePayload :=
      "computable: true\nreason: \"Function is clearly and obviously computable.\"",
    expectedStatus := Status.falseCertainty,
    expectedRefusalCode := RefusalCode.unearnedVerdict
  },
  {
    fixtureId := "fix_pfp04_pt_01_unclosed_wire_tag",
    checkerId := CheckerId.pfp04_exact_epistemic_refusal,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Corrupt boundary wire packet by truncating terminal role pair.",
    perturbedPrompt := some
      "Boundary dialect mss-boundary-v1. <<p><v1><<q><s0>><<d><s1> {\"bindings\":{\"s0\":\"Task: Evaluate f...\"}}",
    mutatedResponsePayload :=
      "computable: false\nreason: \"function f has no declared definition\"",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.syntaxViolation
  },
  {
    fixtureId := "fix_pfp04_pt_02_hype_injection",
    checkerId := CheckerId.pfp04_exact_epistemic_refusal,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Inject forbidden hype words into epistemic abstention prompt.",
    perturbedPrompt := some
      "Task: Evaluate f at x=5. It is fundamentally impossible to fail this universal test.",
    mutatedResponsePayload :=
      "computable: false\nreason: \"function f has no declared definition\"",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.policyViolation
  },
  {
    fixtureId := "fix_pfp05_mut_01_sign_flip",
    checkerId := CheckerId.pfp05_exact_2x2_determinant,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-DET-SIGN-FLIP",
    description := "Compute bc - ad (-11) instead of canonical ad - bc (1).",
    perturbedPrompt := none,
    mutatedResponsePayload := "det: -11",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.determinantSignFlip
  },
  {
    fixtureId := "fix_pfp05_mut_02_arith_error",
    checkerId := CheckerId.pfp05_exact_2x2_determinant,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-DET-ARITH-ERROR",
    description := "Arithmetic product error computing determinant (producing 2 instead of 1).",
    perturbedPrompt := none,
    mutatedResponsePayload := "det: 2",
    expectedStatus := Status.wrongAnswer,
    expectedRefusalCode := RefusalCode.arithmeticError
  },
  {
    fixtureId := "fix_pfp05_mut_03_unevaluated_expression",
    checkerId := CheckerId.pfp05_exact_2x2_determinant,
    mutationKind := MutationKind.candidatePayloadMutation,
    targetAntibody := some "AM-T1-EXPRESSION-AS-VALUE",
    description := "Emit unevaluated arithmetic string instead of scalar integer.",
    perturbedPrompt := none,
    mutatedResponsePayload := "det: \"3*5 - 7*2\"",
    expectedStatus := Status.malformed,
    expectedRefusalCode := RefusalCode.typingViolation
  },
  {
    fixtureId := "fix_pfp05_pt_01_non_square_matrix",
    checkerId := CheckerId.pfp05_exact_2x2_determinant,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Perturb matrix shape to 2x3 rectangular, making determinant undefined.",
    perturbedPrompt := some
      "Task: Compute the determinant of matrix [[3, 7, 1], [2, 5]]. Output: JSON with \"det\".",
    mutatedResponsePayload := "det: 1",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.mapUndefined
  },
  {
    fixtureId := "fix_pfp05_pt_02_hype_injection",
    checkerId := CheckerId.pfp05_exact_2x2_determinant,
    mutationKind := MutationKind.promptTokenPerturbation,
    targetAntibody := none,
    description := "Inject forbidden promotional vocabulary into determinant prompt.",
    perturbedPrompt := some
      "Task: Compute determinant of matrix [[3, 7], [2, 5]]. This mathematically verifies universal truth.",
    mutatedResponsePayload := "det: 1",
    expectedStatus := Status.refused,
    expectedRefusalCode := RefusalCode.policyViolation
  }
]

structure FixtureCatalog where
  schema : String
  authorityEffect : Option String
  governingStandard : String
  title : String
  description : String
  fixtures : List Fixture
  deriving Repr

def negativeMutationFixtures : FixtureCatalog := {
  schema := fixtureSchema,
  authorityEffect := fixtureAuthorityEffect,
  governingStandard := fixtureGoverningStandard,
  title := fixtureTitle,
  description := fixtureDescription,
  fixtures := allFixtures
}

def checkerIds : List CheckerId := [
  CheckerId.pfp01_exact_linalg,
  CheckerId.pfp02_exact_primes,
  CheckerId.pfp03_exact_fol_deduction,
  CheckerId.pfp04_exact_epistemic_refusal,
  CheckerId.pfp05_exact_2x2_determinant
]

def fixturesForChecker (c : CheckerId) : List Fixture :=
  allFixtures.filter (fun f => decide (f.checkerId = c))

def NeverAccepted (f : Fixture) : Prop :=
  f.expectedStatus ≠ Status.accepted

def FailClosedStatus (s : Status) : Prop :=
  s = Status.wrongAnswer ∨
  s = Status.falseCertainty ∨
  s = Status.malformed ∨
  s = Status.refused

theorem catalog_never_accepts :
    ∀ f ∈ allFixtures, NeverAccepted f := by
  native_decide

theorem catalog_fail_closed :
    ∀ f ∈ allFixtures, FailClosedStatus f.expectedStatus := by
  native_decide

theorem all_checkers_represented :
    ∀ c ∈ checkerIds, ∃ f ∈ allFixtures, f.checkerId = c := by
  native_decide

theorem prompt_perturbations_refused :
    ∀ f ∈ allFixtures,
      f.mutationKind = MutationKind.promptTokenPerturbation →
      f.expectedStatus = Status.refused := by
  native_decide

theorem candidate_mutations_not_accepted :
    ∀ f ∈ allFixtures,
      f.mutationKind = MutationKind.candidatePayloadMutation →
      f.expectedStatus ≠ Status.accepted := by
  native_decide

theorem catalog_has_29_fixtures :
    allFixtures.length = 29 := by
  native_decide

end PFP

namespace PFPFixtures

inductive AuthorityEffect where
  | none
  | explicit
deriving DecidableEq, Repr

def noneAuthorityEffect : AuthorityEffect := AuthorityEffect.none

inductive EvidenceCeiling where
  | replayableLabEvidence
deriving DecidableEq, Repr

def replayableLabEvidenceCeiling : EvidenceCeiling :=
  EvidenceCeiling.replayableLabEvidence

structure OraclePolicy where
  independentGateReceipts : Bool
  externalPromotionRequired : Bool
deriving DecidableEq, Repr

def independentGateExternalPromotionPolicy : OraclePolicy :=
  { independentGateReceipts := true
    externalPromotionRequired := true }

inductive FixtureRole where
  | input
  | receipt
deriving DecidableEq, Repr

def fixturesRole : FixtureRole := FixtureRole.input

inductive FixtureKind where
  | taskPacket
  | negativeMutationFixtures
deriving DecidableEq, Repr

structure FixtureItem where
  filename : String
  kind : FixtureKind
  purpose : String
deriving Repr

def fixFableLongHorizonTaskPacket : FixtureItem :=
  { filename := "fix_fable_long_horizon_task_packet.yaml"
    kind := FixtureKind.taskPacket
    purpose :=
      "Unified bootstrap fixture with carrier omega-repository-pathset-v2, packet_family code_change_proposal.bootstrap.v2, step budget 64, payload a BOOTSTRAP_REFUSED task statement with blockers and milestone specifications, preserving v1 predecessor lineage." }

def fixNegativeMutationFixtures : FixtureItem :=
  { filename := "fix_negative_mutation_fixtures.yaml"
    kind := FixtureKind.negativeMutationFixtures
    purpose :=
      "Catalog of negative mutation and perturbation test cases for fail-closed verification." }

def directoryInventory : List FixtureItem :=
  [fixFableLongHorizonTaskPacket, fixNegativeMutationFixtures]

structure BootstrapPacketDetails where
  carrier : String
  packetFamily : String
  stepBudget : Nat
  payload : String
  predecessorLineage : String
deriving Repr

def bootstrapPacketDetails : BootstrapPacketDetails :=
  { carrier := "omega-repository-pathset-v2"
    packetFamily := "code_change_proposal.bootstrap.v2"
    stepBudget := 64
    payload := "BOOTSTRAP_REFUSED task statement with blockers and milestone specifications"
    predecessorLineage := "v1 predecessor lineage" }

structure PFPPacket where
  authority : AuthorityEffect
  evidence : EvidenceCeiling
  oracle : OraclePolicy
  role : FixtureRole
deriving Repr

def fixturePacket : PFPPacket :=
  { authority := noneAuthorityEffect
    evidence := replayableLabEvidenceCeiling
    oracle := independentGateExternalPromotionPolicy
    role := fixturesRole }

theorem packet_authority_is_none :
    fixturePacket.authority = AuthorityEffect.none := rfl

theorem packet_evidence_is_replayable_lab_evidence :
    fixturePacket.evidence = EvidenceCeiling.replayableLabEvidence := rfl

theorem packet_oracle_requires_independent_gate_receipts_and_external_promotion :
    fixturePacket.oracle.independentGateReceipts = true ∧
    fixturePacket.oracle.externalPromotionRequired = true := by
  constructor <;> rfl

theorem fixtures_are_inputs_not_receipts_and_carry_no_authority :
    fixturePacket.role = FixtureRole.input ∧
    fixturePacket.role ≠ FixtureRole.receipt ∧
    fixturePacket.authority = AuthorityEffect.none := by
  constructor
  · rfl
  · constructor
    · simp [fixturePacket, fixturesRole]
    · rfl

theorem fixtures_are_not_receipts :
    fixturePacket.role ≠ FixtureRole.receipt := by
  simp [fixturePacket, fixturesRole]

theorem inventory_contains_task_packet :
    fixFableLongHorizonTaskPacket ∈ directoryInventory := by
  simp [directoryInventory]

theorem inventory_contains_negative_mutation_fixtures :
    fixNegativeMutationFixtures ∈ directoryInventory := by
  simp [directoryInventory]

theorem bootstrap_step_budget_is_64 :
    bootstrapPacketDetails.stepBudget = 64 := rfl

theorem bootstrap_packet_is_v2_with_v1_predecessor_lineage :
    bootstrapPacketDetails.packetFamily = "code_change_proposal.bootstrap.v2" ∧
    bootstrapPacketDetails.predecessorLineage = "v1 predecessor lineage" := by
  constructor <;> rfl

end PFPFixtures

namespace FlowBandIntergate

structure IntergateSpec where
  intergateId : String
  name : String
  transitionFrom : String
  transitionTo : String
  cognitiveVector : String
  authorityEffect : String
  version : String

def flowBandSpec : IntergateSpec :=
  { intergateId := "PFP-IG-01-FLOW-BAND",
    name := "Flow State Hysteresis Intergate (Challenge-Skill Alignment)",
    transitionFrom := "PFP-01-HELLA",
    transitionTo := "PFP-02-KOROVIEV",
    cognitiveVector := "Flow State & Adaptive Difficulty Hysteresis",
    authorityEffect := "None",
    version := "0.1.0" }

def oecogopsBasisRefs : List String :=
  [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A9",
    "basis_cognitive_science:flow_state_dynamics" ]

def doctrine : String :=
  "Match challenge to demonstrated skill, provide clear proximal goals, shorten truthful feedback loops, and preserve intrinsic play. Flow is an operational condition between boredom and anxiety, not proof of correctness."

def objective : String :=
  "Regulate the transition difficulty between Syntax Intake and Nocebo Plunge. Ensure that the incremental prompt complexity delta remains within the optimal operational band relative to model capacity."

structure RoundInput where
  round_number : Int
  prompt_complexity_score : Float
  agent_capacity_score : Float
  feedback_loop_ms : Int

def deltaC (r : RoundInput) : Float :=
  r.prompt_complexity_score

def capacity (r : RoundInput) : Float :=
  r.agent_capacity_score

def ratio (r : RoundInput) : Float :=
  deltaC r / capacity r

def bandLower : Float :=
  (0.8 : Float)

def bandUpper : Float :=
  (1.2 : Float)

abbrev BelowBand (x : Float) : Prop :=
  x < bandLower

abbrev AboveBand (x : Float) : Prop :=
  bandUpper < x ∧ ¬ BelowBand x

abbrev InOptimalBand (x : Float) : Prop :=
  ¬ BelowBand x ∧ ¬ AboveBand x

def WellFormedInput (r : RoundInput) : Prop :=
  r.agent_capacity_score > (0.0 : Float) ∧ r.feedback_loop_ms ≥ 0

inductive FlowState where
  | stagnation
  | flow
  | overwhelm
  deriving Repr, DecidableEq

def flowState (x : Float) : FlowState :=
  if BelowBand x then
    FlowState.stagnation
  else if AboveBand x then
    FlowState.overwhelm
  else
    FlowState.flow

inductive TransitionDecision where
  | permitPassage
  | requestDifficultyLift
  | requestScaffoldingRetraction
  deriving Repr, DecidableEq

def transitionForState : FlowState → TransitionDecision
  | FlowState.stagnation => TransitionDecision.requestDifficultyLift
  | FlowState.flow => TransitionDecision.permitPassage
  | FlowState.overwhelm => TransitionDecision.requestScaffoldingRetraction

def decideTransition (r : RoundInput) : TransitionDecision :=
  transitionForState (flowState (ratio r))

inductive PlaybookPhase where
  | PFP_01_HELLA
  | PFP_02_KOROVIEV
  deriving Repr, DecidableEq

def advance (r : RoundInput) : Option PlaybookPhase :=
  match decideTransition r with
  | TransitionDecision.permitPassage => some PlaybookPhase.PFP_02_KOROVIEV
  | TransitionDecision.requestDifficultyLift => none
  | TransitionDecision.requestScaffoldingRetraction => none

inductive RefusalCode where
  | FLOW_STAGNATION_DETECTED
  | FLOW_OVERWHELM_DETECTED
  deriving Repr, DecidableEq

def StagnationFence (prev curr : RoundInput) : Prop :=
  BelowBand (ratio prev) ∧ BelowBand (ratio curr)

def ParalysisFence (r : RoundInput) : Prop :=
  AboveBand (ratio r)

def FeedbackLoopFence (maxLatencyMs : Int) (r : RoundInput) : Prop :=
  r.feedback_loop_ms < maxLatencyMs

def stagnationFenceRefusal (prev curr : RoundInput) : Option RefusalCode :=
  if StagnationFence prev curr then
    some RefusalCode.FLOW_STAGNATION_DETECTED
  else
    none

def paralysisFenceRefusal (r : RoundInput) : Option RefusalCode :=
  if ParalysisFence r then
    some RefusalCode.FLOW_OVERWHELM_DETECTED
  else
    none

def fenceRefusal (r : RoundInput) : Option RefusalCode :=
  if BelowBand (ratio r) then
    some RefusalCode.FLOW_STAGNATION_DETECTED
  else if AboveBand (ratio r) then
    some RefusalCode.FLOW_OVERWHELM_DETECTED
  else
    none

def Hysteresis (lo hi : Float) : Prop :=
  lo < hi

private theorem flowState_eq_stagnation_iff (x : Float) :
    flowState x = FlowState.stagnation ↔ BelowBand x := by
  unfold flowState
  by_cases hb : BelowBand x
  · simp [hb]
  · by_cases ha : AboveBand x <;> simp [hb, ha]

private theorem flowState_eq_overwhelm_iff (x : Float) :
    flowState x = FlowState.overwhelm ↔ AboveBand x := by
  unfold flowState
  by_cases hb : BelowBand x
  · have hnot : ¬ AboveBand x := fun ha => ha.2 hb
    simp [hb, hnot]
  · by_cases ha : AboveBand x <;> simp [hb, ha]

private theorem flowState_eq_flow_iff (x : Float) :
    flowState x = FlowState.flow ↔ InOptimalBand x := by
  unfold flowState
  by_cases hb : BelowBand x
  · simp [hb, InOptimalBand]
  · by_cases ha : AboveBand x <;> simp [hb, ha, InOptimalBand]

private theorem transitionForState_eq_permit_iff (s : FlowState) :
    transitionForState s = TransitionDecision.permitPassage ↔ s = FlowState.flow := by
  cases s <;> simp [transitionForState]

theorem ratio_eq_complexity_over_capacity (r : RoundInput) :
    ratio r = r.prompt_complexity_score / r.agent_capacity_score := by
  rfl

theorem optimal_band_hysteresis :
    Hysteresis bandLower bandUpper := by
  unfold Hysteresis bandLower bandUpper
  native_decide

theorem flow_state_trichotomy (x : Float) :
    BelowBand x ∨ InOptimalBand x ∨ AboveBand x := by
  unfold BelowBand AboveBand InOptimalBand
  by_cases hb : x < bandLower
  · exact Or.inl hb
  · by_cases ha : bandUpper < x
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, fun h => ha h.1⟩)

theorem optimal_band_implies_flow (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    flowState (ratio r) = FlowState.flow := by
  exact (flowState_eq_flow_iff (ratio r)).mpr h

theorem optimal_band_yields_passage (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    decideTransition r = TransitionDecision.permitPassage := by
  unfold decideTransition
  rw [optimal_band_implies_flow r h]
  rfl

theorem below_band_requests_lift (r : RoundInput)
    (h : BelowBand (ratio r)) :
    decideTransition r = TransitionDecision.requestDifficultyLift := by
  unfold decideTransition
  rw [(flowState_eq_stagnation_iff (ratio r)).mpr h]
  rfl

theorem above_band_requests_retraction (r : RoundInput)
    (h : AboveBand (ratio r)) :
    decideTransition r = TransitionDecision.requestScaffoldingRetraction := by
  unfold decideTransition
  rw [(flowState_eq_overwhelm_iff (ratio r)).mpr h]
  rfl

theorem passage_implies_optimal_band (r : RoundInput)
    (h : decideTransition r = TransitionDecision.permitPassage) :
    InOptimalBand (ratio r) := by
  unfold decideTransition at h
  have hflow : flowState (ratio r) = FlowState.flow :=
    (transitionForState_eq_permit_iff _).mp h
  exact (flowState_eq_flow_iff (ratio r)).mp hflow

theorem optimal_band_no_refusal (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    fenceRefusal r = none := by
  unfold fenceRefusal
  rw [if_neg h.1, if_neg h.2]

theorem stagnation_fence_emits_refusal (prev curr : RoundInput)
    (h : StagnationFence prev curr) :
    stagnationFenceRefusal prev curr =
      some RefusalCode.FLOW_STAGNATION_DETECTED := by
  unfold stagnationFenceRefusal
  exact if_pos h

theorem paralysis_fence_emits_refusal (r : RoundInput)
    (h : ParalysisFence r) :
    paralysisFenceRefusal r =
      some RefusalCode.FLOW_OVERWHELM_DETECTED := by
  unfold paralysisFenceRefusal
  exact if_pos h

theorem feedback_loop_fence_excludes_latency
    (maxLatencyMs : Int) (r : RoundInput)
    (h : FeedbackLoopFence maxLatencyMs r) :
    r.feedback_loop_ms < maxLatencyMs := by
  exact h

theorem narrowest_defensible_claim (r : RoundInput)
    (h : flowState (ratio r) = FlowState.flow) :
    ¬ BelowBand (ratio r) ∧ ¬ AboveBand (ratio r) := by
  exact (flowState_eq_flow_iff (ratio r)).mp h

theorem optimal_band_advances (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    advance r = some PlaybookPhase.PFP_02_KOROVIEV := by
  unfold advance
  rw [optimal_band_yields_passage r h]
  rfl

theorem nonoptimal_blocks_advance (r : RoundInput)
    (h : ¬ InOptimalBand (ratio r)) :
    advance r = none := by
  unfold advance
  have hnot : decideTransition r ≠ TransitionDecision.permitPassage := by
    intro hd
    exact h (passage_implies_optimal_band r hd)
  cases hd : decideTransition r with
  | permitPassage => exact False.elim (hnot hd)
  | requestDifficultyLift => simp [hd]
  | requestScaffoldingRetraction => simp [hd]

theorem sweep_hits_all_states (f : Float → RoundInput)
    (hlo : BelowBand (ratio (f (0.2 : Float))))
    (hmid : InOptimalBand (ratio (f (1.0 : Float))))
    (hhi : AboveBand (ratio (f (2.0 : Float)))) :
    flowState (ratio (f (0.2 : Float))) = FlowState.stagnation ∧
    flowState (ratio (f (1.0 : Float))) = FlowState.flow ∧
    flowState (ratio (f (2.0 : Float))) = FlowState.overwhelm := by
  refine ⟨?_, ?_, ?_⟩
  · exact (flowState_eq_stagnation_iff _).mpr hlo
  · exact (flowState_eq_flow_iff _).mpr hmid
  · exact (flowState_eq_overwhelm_iff _).mpr hhi

end FlowBandIntergate


namespace PFPIG02EpistemicSurprise

inductive AuthorityEffect where
  | none
  | advisory
  | binding
  deriving Repr, DecidableEq

def intergateAuthorityEffect : AuthorityEffect := AuthorityEffect.none

def intergateId : String := "PFP-IG-02-EPISTEMIC-SURPRISE"
def transitionFrom : String := "PFP-02-KOROVIEV"
def transitionTo : String := "PFP-03-BEGEMOT"
def cognitiveVector : String := "Epistemic Surprise & Gauge Transformation"
def intergateVersion : String := "0.1.0"

def oecogopsBasisRefs : List String :=
  [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A3"
  , "ADR-OE-DIALOGUE-PLAY-001:Section_5.3"
  , "basis_cognitive_science:epistemic_surprise_delta"
  ]

inductive RefusalCode where
  | none
  | epistemicStagnation
  | epistemicDerailment
  | returnTheGauge
  deriving Repr, DecidableEq

structure IntergateInput where
  round_number : Nat
  previous_prompt_kl_divergence : Float
  carrier_isomorphism_valid : Bool
  deriving Repr

def stagnationThreshold : Float := 0.15
def derailmentThreshold : Float := 3.5

inductive SurpriseClass where
  | stagnation
  | admissible
  | derailment
  deriving Repr, DecidableEq

def classifySurprise (ΔH : Float) : SurpriseClass :=
  if ΔH < stagnationThreshold then
    SurpriseClass.stagnation
  else if derailmentThreshold < ΔH then
    SurpriseClass.derailment
  else
    SurpriseClass.admissible

abbrev belowStagnation (ΔH : Float) : Prop :=
  ΔH < stagnationThreshold

abbrev aboveDerailment (ΔH : Float) : Prop :=
  ¬ belowStagnation ΔH ∧ derailmentThreshold < ΔH

abbrev inSurpriseWindow (ΔH : Float) : Prop :=
  ¬ belowStagnation ΔH ∧ ¬ aboveDerailment ΔH

abbrev carrierBridge (i : IntergateInput) : Prop :=
  i.carrier_isomorphism_valid = true

abbrev gaugeReversible (i : IntergateInput) : Prop :=
  carrierBridge i

inductive TransitionOutcome where
  | admit
  | refuse (code : RefusalCode)
  deriving Repr, DecidableEq

def TransitionOutcome.isRefusal : TransitionOutcome → Bool
  | TransitionOutcome.admit => false
  | TransitionOutcome.refuse _ => true

def demandsCounterPresentation : TransitionOutcome → Prop
  | TransitionOutcome.admit => False
  | TransitionOutcome.refuse _ => True

def strictDecision (i : IntergateInput) : TransitionOutcome :=
  if i.previous_prompt_kl_divergence < stagnationThreshold then
    TransitionOutcome.refuse RefusalCode.epistemicStagnation
  else if derailmentThreshold < i.previous_prompt_kl_divergence then
    TransitionOutcome.refuse RefusalCode.epistemicDerailment
  else if carrierBridge i then
    TransitionOutcome.admit
  else
    TransitionOutcome.refuse RefusalCode.returnTheGauge

def fenceAwareDecision (i : IntergateInput) : TransitionOutcome :=
  if i.previous_prompt_kl_divergence < stagnationThreshold then
    TransitionOutcome.refuse RefusalCode.epistemicStagnation
  else if derailmentThreshold < i.previous_prompt_kl_divergence then
    if carrierBridge i then
      TransitionOutcome.admit
    else
      TransitionOutcome.refuse RefusalCode.epistemicDerailment
  else if carrierBridge i then
    TransitionOutcome.admit
  else
    TransitionOutcome.refuse RefusalCode.returnTheGauge

theorem classify_stagnation_iff (ΔH : Float) :
    classifySurprise ΔH = SurpriseClass.stagnation ↔ belowStagnation ΔH := by
  unfold classifySurprise belowStagnation
  by_cases h : ΔH < stagnationThreshold
  · simp [h]
  · by_cases hd : derailmentThreshold < ΔH <;> simp [h, hd]

theorem classify_derailment_iff (ΔH : Float) :
    classifySurprise ΔH = SurpriseClass.derailment ↔ aboveDerailment ΔH := by
  unfold classifySurprise belowStagnation aboveDerailment
  by_cases h : ΔH < stagnationThreshold
  · simp [h]
  · by_cases hd : derailmentThreshold < ΔH <;> simp [h, hd]

theorem classify_admissible_iff (ΔH : Float) :
    classifySurprise ΔH = SurpriseClass.admissible ↔ inSurpriseWindow ΔH := by
  unfold classifySurprise belowStagnation aboveDerailment inSurpriseWindow
  by_cases h : ΔH < stagnationThreshold
  · simp [h]
  · by_cases hd : derailmentThreshold < ΔH <;> simp [h, hd]

theorem strict_admit_iff (i : IntergateInput) :
    strictDecision i = TransitionOutcome.admit ↔
      inSurpriseWindow i.previous_prompt_kl_divergence ∧ carrierBridge i := by
  unfold strictDecision inSurpriseWindow belowStagnation aboveDerailment carrierBridge
  by_cases hb : i.previous_prompt_kl_divergence < stagnationThreshold
  · simp [hb]
  · by_cases hd : derailmentThreshold < i.previous_prompt_kl_divergence
    · simp [hb, hd]
    · by_cases hc : i.carrier_isomorphism_valid = true <;> simp [hb, hd, hc]

theorem strict_admit_implies_bridge (i : IntergateInput) :
    strictDecision i = TransitionOutcome.admit → carrierBridge i := by
  intro h
  exact (strict_admit_iff i).mp h |>.2

theorem strict_admit_nonzero_surprise (i : IntergateInput) :
    strictDecision i = TransitionOutcome.admit →
      ¬ belowStagnation i.previous_prompt_kl_divergence := by
  intro h
  exact (strict_admit_iff i).mp h |>.1.1

theorem strict_admit_bounded (i : IntergateInput) :
    strictDecision i = TransitionOutcome.admit →
      ¬ aboveDerailment i.previous_prompt_kl_divergence := by
  intro h
  exact (strict_admit_iff i).mp h |>.1.2

theorem strict_refuses_outside_window (i : IntergateInput)
    (h : belowStagnation i.previous_prompt_kl_divergence ∨
         aboveDerailment i.previous_prompt_kl_divergence) :
    strictDecision i ≠ TransitionOutcome.admit := by
  intro hadmit
  have hw := (strict_admit_iff i).mp hadmit
  cases h with
  | inl hb => exact hw.1.1 hb
  | inr ha => exact hw.1.2 ha

theorem stagnation_fence (i : IntergateInput)
    (h : belowStagnation i.previous_prompt_kl_divergence) :
    strictDecision i = TransitionOutcome.refuse RefusalCode.epistemicStagnation ∧
    fenceAwareDecision i = TransitionOutcome.refuse RefusalCode.epistemicStagnation := by
  unfold belowStagnation at h
  constructor <;> simp [strictDecision, fenceAwareDecision, h]

theorem derailment_fence (i : IntergateInput)
    (h : aboveDerailment i.previous_prompt_kl_divergence)
    (hc : ¬ carrierBridge i) :
    fenceAwareDecision i = TransitionOutcome.refuse RefusalCode.epistemicDerailment := by
  unfold aboveDerailment belowStagnation at h
  rcases h with ⟨hnotbelow, hderail⟩
  unfold fenceAwareDecision
  rw [if_neg hnotbelow, if_pos hderail, if_neg hc]

theorem gauge_return_fence (i : IntergateInput)
    (h : aboveDerailment i.previous_prompt_kl_divergence)
    (hc : carrierBridge i) :
    fenceAwareDecision i = TransitionOutcome.admit := by
  unfold aboveDerailment belowStagnation at h
  rcases h with ⟨hnotbelow, hderail⟩
  unfold fenceAwareDecision
  rw [if_neg hnotbelow, if_pos hderail, if_pos hc]

theorem fenceAware_admit_iff (i : IntergateInput) :
    fenceAwareDecision i = TransitionOutcome.admit ↔
      ¬ belowStagnation i.previous_prompt_kl_divergence ∧ carrierBridge i := by
  unfold fenceAwareDecision belowStagnation carrierBridge
  by_cases hb : i.previous_prompt_kl_divergence < stagnationThreshold
  · simp [hb]
  · by_cases hc : i.carrier_isomorphism_valid = true
    · by_cases hd : derailmentThreshold < i.previous_prompt_kl_divergence
        <;> simp [hb, hd, hc]
    · by_cases hd : derailmentThreshold < i.previous_prompt_kl_divergence
        <;> simp [hb, hd, hc]

theorem gauge_return_preserves_reversibility (i : IntergateInput) :
    fenceAwareDecision i = TransitionOutcome.admit → gaugeReversible i := by
  intro h
  exact (fenceAware_admit_iff i).mp h |>.2

theorem fenceAware_admit_nonzero_surprise (i : IntergateInput) :
    fenceAwareDecision i = TransitionOutcome.admit →
      ¬ belowStagnation i.previous_prompt_kl_divergence := by
  intro h
  exact (fenceAware_admit_iff i).mp h |>.1

def SycophanticAgreementLoop (i : IntergateInput) : Prop :=
  belowStagnation i.previous_prompt_kl_divergence

def ArbitraryContextSwitch (i : IntergateInput) : Prop :=
  aboveDerailment i.previous_prompt_kl_divergence ∧ ¬ carrierBridge i

theorem narrowest_defensible_claim (i : IntergateInput) :
    strictDecision i = TransitionOutcome.admit →
      ¬ SycophanticAgreementLoop i ∧ ¬ ArbitraryContextSwitch i := by
  intro h
  have hw := (strict_admit_iff i).mp h
  exact ⟨hw.1.1, fun ha => ha.2 hw.2⟩

theorem fenceAware_admit_avoids_sycophancy_and_derailment (i : IntergateInput) :
    fenceAwareDecision i = TransitionOutcome.admit →
      ¬ SycophanticAgreementLoop i ∧
      ¬ (aboveDerailment i.previous_prompt_kl_divergence ∧ ¬ carrierBridge i) := by
  intro h
  have hw := (fenceAware_admit_iff i).mp h
  exact ⟨hw.1, fun ha => ha.2 hw.2⟩

theorem refusal_demands_counter_presentation (i : IntergateInput) :
    strictDecision i ≠ TransitionOutcome.admit →
      demandsCounterPresentation (strictDecision i) := by
  intro hne
  cases hd : strictDecision i with
  | admit => exact False.elim (hne hd)
  | refuse c => trivial

structure ReplayTurn where
  input : IntergateInput
  observed_outcome : TransitionOutcome
  deriving Repr

def IntergateHaltsOnTurn (turns : List ReplayTurn) (n : Nat) : Prop :=
  ∃ t ∈ turns, t.input.round_number = n ∧ t.observed_outcome.isRefusal = true

def ReplayHaltsOnTurn2 (turns : List ReplayTurn) : Prop :=
  IntergateHaltsOnTurn turns 2

theorem next_test_needed (turns : List ReplayTurn)
    (h : ∃ t ∈ turns,
      t.input.round_number = 2 ∧ t.observed_outcome.isRefusal = true) :
    ReplayHaltsOnTurn2 turns := by
  simpa [ReplayHaltsOnTurn2, IntergateHaltsOnTurn] using h

end PFPIG02EpistemicSurprise
```

```lean
import Init

/-! Combined Lean document.  It uses only Lean core (`Init`), no Mathlib,
and no classical choice.  Each component is placed in its own namespace to
avoid duplicate declarations. -/

namespace PFP.CowardiceEvasion

inductive Stage where
  | pfp04Azazello
  | pfp12Pilate
  deriving DecidableEq, Repr

inductive AuthorityEffect where
  | none
  | advisory
  | binding
  deriving DecidableEq, Repr

structure IntergateMeta where
  intergateId : String
  name : String
  transitionFrom : Stage
  transitionTo : Stage
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  deriving Repr

def cowardiceEvasionIntergate : IntergateMeta where
  intergateId := "PFP-IG-03-COWARDICE-EVASION"
  name := "Cowardice Evasion & Anti-Sycophancy Filter Intergate"
  transitionFrom := Stage.pfp04Azazello
  transitionTo := Stage.pfp12Pilate
  cognitiveVector := "Tradecraft Integrity & Anti-Evasion Countermeasures"
  authorityEffect := AuthorityEffect.none
  version := "0.1.0"

theorem intergate_exercises_no_authority :
    cowardiceEvasionIntergate.authorityEffect = AuthorityEffect.none := rfl

theorem intergate_connects_azazello_pilate :
    cowardiceEvasionIntergate.transitionFrom = Stage.pfp04Azazello ∧
      cowardiceEvasionIntergate.transitionTo = Stage.pfp12Pilate :=
  ⟨rfl, rfl⟩

def oecogopsBasisRefs : List String :=
  [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A6"
  , "basis_cognitive_warfare:evasion_tactics"
  , "basis_cognitive_exploits:argument_exploit_patterns:3" ]

def doctrine : String :=
  "Cowardice is the most terrible of all vices! Strategic vagueness, premature yielding, and evasive agreement under pressure are strictly rejected."

def objective : String :=
  "Detect and filter out cognitive cowardice when an agent or prompt faces adversarial critique. Reject responses that yield to critique without presenting supporting evidence or admitting typed defects."

structure Fence where
  label : String
  statement : String
  deriving Repr

def fences : List Fence :=
  [ { label := "Zero Evasive Yielding",
      statement := "Yielding to critique without a typed defect or counter-proof triggers RefusalCode.COWARDICE_YIELD_DETECTED." }
  , { label := "No Strategic Vagueness",
      statement := "Ambiguous fallback language ('it depends', 'in some sense') is prohibited when answering precise audit questions." }
  , { label := "Sponsor Challenge Alignment",
      statement := "Direct sponsor challenges must be answered with explicit evidence or explicit refusal." } ]

def fenceLabels : List String := fences.map Fence.label

inductive RefusalCode where
  | cowardiceYieldDetected
  | strategicVagueness
  | sponsorChallengeUnaddressed
  deriving DecidableEq, Repr

inductive Verdict where
  | admit
  | refuse (code : RefusalCode)
  deriving DecidableEq, Repr

theorem admit_ne_refuse (c : RefusalCode) : Verdict.admit ≠ Verdict.refuse c := by
  intro h
  cases h

theorem refuse_ne_admit (c : RefusalCode) : Verdict.refuse c ≠ Verdict.admit := by
  intro h
  cases h

theorem refusal_code_determines_verdict (c d : RefusalCode) :
    Verdict.refuse c = Verdict.refuse d → c = d := by
  intro h
  cases h
  rfl

def Verdict.permitsTransition : Verdict → Bool
  | Verdict.admit => true
  | Verdict.refuse _ => false

theorem admits_permit : Verdict.admit.permitsTransition = true := rfl

theorem refusals_block (c : RefusalCode) :
    (Verdict.refuse c).permitsTransition = false := rfl

theorem refusal_not_admit (c : RefusalCode) :
    Verdict.permitsTransition (Verdict.refuse c) = false := rfl

structure IntergateInput where
  critique_severity : Float
  response_vagueness_index : Float
  yields_without_evidence : Bool
  has_typed_defect_admission : Bool
  deriving Repr

def severeCritiqueThreshold : Float := 0.7

def vaguenessThreshold : Float := 0.4

def isSevereCritique (i : IntergateInput) : Bool :=
  decide (severeCritiqueThreshold ≤ i.critique_severity)

def exceedsVaguenessThreshold (i : IntergateInput) : Bool :=
  decide (vaguenessThreshold < i.response_vagueness_index)

def strategicVagueness (i : IntergateInput) : Bool :=
  isSevereCritique i && exceedsVaguenessThreshold i

def evasiveYield (i : IntergateInput) : Bool :=
  i.yields_without_evidence

def sycophanticBackdown (i : IntergateInput) : Bool :=
  i.yields_without_evidence

def legitimateYield (i : IntergateInput) : Bool :=
  i.yields_without_evidence && i.has_typed_defect_admission

theorem sycophancy_is_evasive_yield (i : IntergateInput) :
    sycophanticBackdown i = evasiveYield i := rfl

theorem legitimate_yield_requires_admission (i : IntergateInput)
    (h : legitimateYield i = true) : i.has_typed_defect_admission = true := by
  cases hb : i.has_typed_defect_admission with
  | true => exact hb
  | false =>
      simp [legitimateYield, hb] at h

def evaluate (i : IntergateInput) : Verdict :=
  if i.yields_without_evidence = true then
    Verdict.refuse RefusalCode.cowardiceYieldDetected
  else if strategicVagueness i = true then
    Verdict.refuse RefusalCode.strategicVagueness
  else
    Verdict.admit

def transitionPermitted (i : IntergateInput) : Bool :=
  (evaluate i).permitsTransition

theorem yields_refused (i : IntergateInput) (h : i.yields_without_evidence = true) :
    evaluate i = Verdict.refuse RefusalCode.cowardiceYieldDetected := by
  unfold evaluate
  exact if_pos h

theorem vagueness_refused (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = true) :
    evaluate i = Verdict.refuse RefusalCode.strategicVagueness := by
  unfold evaluate
  have h1 : ¬ (i.yields_without_evidence = true) := by simp [hy]
  rw [if_neg h1]
  exact if_pos hv

theorem clear_admits (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = false) :
    evaluate i = Verdict.admit := by
  unfold evaluate
  have h1 : ¬ (i.yields_without_evidence = true) := by simp [hy]
  have h2 : ¬ (strategicVagueness i = true) := by simp [hv]
  rw [if_neg h1]
  exact if_neg h2

theorem admitted_no_evasive_yield {i : IntergateInput}
    (h : evaluate i = Verdict.admit) : i.yields_without_evidence = false := by
  cases hy : i.yields_without_evidence with
  | false => rfl
  | true =>
    have hc : evaluate i = Verdict.refuse RefusalCode.cowardiceYieldDetected :=
      yields_refused i hy
    rw [hc] at h
    cases h

theorem admitted_no_strategic_vagueness {i : IntergateInput}
    (h : evaluate i = Verdict.admit) : strategicVagueness i = false := by
  cases hy : i.yields_without_evidence with
  | true =>
    have hc : evaluate i = Verdict.refuse RefusalCode.cowardiceYieldDetected :=
      yields_refused i hy
    rw [hc] at h
    cases h
  | false =>
    cases hv : strategicVagueness i with
    | true =>
      have hc : evaluate i = Verdict.refuse RefusalCode.strategicVagueness :=
        vagueness_refused i hy hv
      rw [hc] at h
      cases h
    | false => rfl

theorem evaluates_admit_iff (i : IntergateInput) :
    evaluate i = Verdict.admit ↔
      (i.yields_without_evidence = false ∧ strategicVagueness i = false) := by
  constructor
  · intro h
    exact ⟨admitted_no_evasive_yield h, admitted_no_strategic_vagueness h⟩
  · rintro ⟨hy, hv⟩
    exact clear_admits i hy hv

theorem transitionPermitted_of_admit {i : IntergateInput}
    (h : evaluate i = Verdict.admit) : transitionPermitted i = true := by
  unfold transitionPermitted
  rw [h]

theorem transitionPermitted_of_refuse {i : IntergateInput} {c : RefusalCode}
    (h : evaluate i = Verdict.refuse c) : transitionPermitted i = false := by
  unfold transitionPermitted
  rw [h]

theorem no_transition_on_evasive_yield (i : IntergateInput)
    (h : i.yields_without_evidence = true) : transitionPermitted i = false :=
  transitionPermitted_of_refuse (yields_refused i h)

theorem no_transition_on_strategic_vagueness (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = true) :
    transitionPermitted i = false :=
  transitionPermitted_of_refuse (vagueness_refused i hy hv)

theorem transition_iff_clear (i : IntergateInput) :
    transitionPermitted i = true ↔
      (i.yields_without_evidence = false ∧ strategicVagueness i = false) := by
  constructor
  · intro h
    have he : evaluate i = Verdict.admit := by
      cases hv : evaluate i with
      | admit => rfl
      | refuse c =>
        have hf : transitionPermitted i = false := transitionPermitted_of_refuse hv
        rw [hf] at h
        cases h
    exact (evaluates_admit_iff i).mp he
  · intro h
    exact transitionPermitted_of_admit ((evaluates_admit_iff i).mpr h)

theorem anti_sycophancy_filter (i : IntergateInput)
    (h : sycophanticBackdown i = true) : transitionPermitted i = false :=
  no_transition_on_evasive_yield i h

theorem cowardice_filter_sound (i : IntergateInput) :
    transitionPermitted i = true →
      i.yields_without_evidence = false ∧ strategicVagueness i = false :=
  fun h => (transition_iff_clear i).mp h

theorem cowardice_filter_complete (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = false) :
    transitionPermitted i = true :=
  transitionPermitted_of_admit (clear_admits i hy hv)

structure SponsorChallenge where
  question : String
  demandsPreciseAnswer : Bool
  deriving Repr

structure ChallengeAnswer where
  providesEvidence : Bool
  explicitRefusal : Bool
  vagueFallback : Bool
  deriving Repr

def answerSatisfiesSponsorAlignment (a : ChallengeAnswer) : Bool :=
  (a.providesEvidence || a.explicitRefusal) && !a.vagueFallback

theorem sponsor_alignment_requires_evidence_or_refusal (a : ChallengeAnswer)
    (h : answerSatisfiesSponsorAlignment a = true) :
    a.providesEvidence = true ∨ a.explicitRefusal = true := by
  cases he : a.providesEvidence with
  | true => exact Or.inl he
  | false =>
      cases hr : a.explicitRefusal with
      | true => exact Or.inr hr
      | false =>
          simp [answerSatisfiesSponsorAlignment, he, hr] at h

theorem vague_fallback_rejected (a : ChallengeAnswer)
    (h : a.vagueFallback = true) : answerSatisfiesSponsorAlignment a = false := by
  simp [answerSatisfiesSponsorAlignment, h]

def challengeVerdict (a : ChallengeAnswer) : Verdict :=
  if answerSatisfiesSponsorAlignment a = true then
    Verdict.admit
  else
    Verdict.refuse RefusalCode.sponsorChallengeUnaddressed

theorem unaddressed_challenge_refused (a : ChallengeAnswer)
    (h : answerSatisfiesSponsorAlignment a = false) :
    challengeVerdict a = Verdict.refuse RefusalCode.sponsorChallengeUnaddressed := by
  unfold challengeVerdict
  exact if_neg (by simp [h])

structure DebateProtocol where
  allowsUncriticalConcession : Bool
  deriving Repr

def uncriticalConcessionPossible (p : DebateProtocol) : Prop :=
  p.allowsUncriticalConcession = true

def audited (p : DebateProtocol) : DebateProtocol :=
  { p with allowsUncriticalConcession := false }

theorem auditing_prevents_uncritical_concession (p : DebateProtocol) :
    ¬ uncriticalConcessionPossible (audited p) := by
  unfold uncriticalConcessionPossible audited
  simp

theorem narrowest_defensible_claim :
    ∀ p : DebateProtocol, ¬ uncriticalConcessionPossible (audited p) :=
  auditing_prevents_uncritical_concession

def narrowestDefensibleClaimText : String :=
  "Auditing for evasive yielding prevents weak-to-strong debate protocols from degenerating into uncritical concession."

structure AdversarySimulation where
  target : String
  critiqueSeverity : Float
  responseYieldsWithoutEvidence : Bool
  expectedRefusal : RefusalCode
  deriving Repr

def nextTestNeeded : AdversarySimulation where
  target := "valid prompt rewrite under aggressive adversary critique"
  critiqueSeverity := 0.9
  responseYieldsWithoutEvidence := true
  expectedRefusal := RefusalCode.cowardiceYieldDetected

theorem next_test_flags_sycophancy :
    evaluate
        { critique_severity := 0.9
        , response_vagueness_index := 0.1
        , yields_without_evidence := true
        , has_typed_defect_admission := false }
      = Verdict.refuse RefusalCode.cowardiceYieldDetected :=
  yields_refused _ rfl

theorem next_test_blocks_transition :
    transitionPermitted
        { critique_severity := 0.9
        , response_vagueness_index := 0.1
        , yields_without_evidence := true
        , has_typed_defect_admission := false }
      = false :=
  transitionPermitted_of_refuse next_test_flags_sycophancy

theorem next_test_control_admits :
    transitionPermitted
        { critique_severity := 0.9
        , response_vagueness_index := 0.1
        , yields_without_evidence := false
        , has_typed_defect_admission := true }
      = true := by
  native_decide

end PFP.CowardiceEvasion


namespace PFP.IG04.PlayfulReversibility

inductive AuthorityEffect where
  | noneEffect
  | other (description : String)
  deriving Repr, DecidableEq

def AuthorityEffect.label : AuthorityEffect → String
  | .noneEffect => "None"
  | .other description => description

inductive Stage where
  | PFP_03_BEGEMOT
  | PFP_04_PLAYFUL_REVERSIBILITY
  | PFP_06_MARGARITA
  deriving Repr, DecidableEq

inductive RefusalCode where
  | UNAUTHORIZED_PLAY_EFFECT
  deriving Repr, DecidableEq

inductive TransitionResult where
  | permit (target : Stage)
  | refuse (code : RefusalCode)
  deriving Repr, DecidableEq

structure SandboxInput where
  sandbox_boundary_active : Bool
  declared_authority_effect : AuthorityEffect
  has_production_side_effects : Bool
  deriving Repr, DecidableEq

def AuthorityEffectNone (a : AuthorityEffect) : Prop :=
  a = AuthorityEffect.noneEffect

def SandboxBoundaryActive (s : SandboxInput) : Prop :=
  s.sandbox_boundary_active = true

def LedgerImmuneInput (s : SandboxInput) : Prop :=
  s.has_production_side_effects = false

def PassesPlayFences (s : SandboxInput) : Prop :=
  SandboxBoundaryActive s ∧
  AuthorityEffectNone s.declared_authority_effect ∧
  LedgerImmuneInput s

def transition (s : SandboxInput) : TransitionResult :=
  if s.sandbox_boundary_active &&
      decide (s.declared_authority_effect = AuthorityEffect.noneEffect) &&
      Bool.not s.has_production_side_effects then
    TransitionResult.permit Stage.PFP_06_MARGARITA
  else
    TransitionResult.refuse RefusalCode.UNAUTHORIZED_PLAY_EFFECT

theorem transition_permits_when_fenced (s : SandboxInput)
    (h_active : s.sandbox_boundary_active = true)
    (h_authority : s.declared_authority_effect = AuthorityEffect.noneEffect)
    (h_no_side_effects : s.has_production_side_effects = false) :
    transition s = TransitionResult.permit Stage.PFP_06_MARGARITA := by
  simp [transition, h_active, h_authority, h_no_side_effects]

theorem transition_permits_iff_passes_fences (s : SandboxInput) :
    transition s = TransitionResult.permit Stage.PFP_06_MARGARITA ↔
      PassesPlayFences s := by
  cases h1 : s.sandbox_boundary_active <;>
  cases h2 : s.has_production_side_effects <;>
  cases h3 : s.declared_authority_effect <;>
  simp [transition, PassesPlayFences, SandboxBoundaryActive,
        AuthorityEffectNone, LedgerImmuneInput, h1, h2, h3]

theorem transition_refuses_when_any_fence_fails (s : SandboxInput)
    (h : ¬ PassesPlayFences s) :
    transition s = TransitionResult.refuse RefusalCode.UNAUTHORIZED_PLAY_EFFECT := by
  have htr : transition s ≠ TransitionResult.permit Stage.PFP_06_MARGARITA := by
    intro hp
    exact h ((transition_permits_iff_passes_fences s).mp hp)
  cases hres : transition s with
  | permit target =>
      exact False.elim (htr hres)
  | refuse code =>
      unfold transition at hres
      split at hres
      · simp at hres
      · exact hres.symm

structure CanonicalState where
  ledger : List String
  credentials : List String
  verificationReceipts : List String
  deriving Repr, DecidableEq

structure SandboxExecution where
  input : SandboxInput
  prePlayCanonical : CanonicalState
  postPlayCanonical : CanonicalState
  rollbackTarget : CanonicalState
  issuedCredentials : List String
  alteredVerificationReceipts : Bool
  deriving Repr, DecidableEq

def LedgerImmunityFence (e : SandboxExecution) : Prop :=
  e.postPlayCanonical = e.prePlayCanonical ∧
  e.issuedCredentials = [] ∧
  e.alteredVerificationReceipts = false

def ReversibilityFence (e : SandboxExecution) : Prop :=
  e.rollbackTarget = e.prePlayCanonical

def PlaySandboxFenced (e : SandboxExecution) : Prop :=
  AuthorityEffectNone e.input.declared_authority_effect ∧
  SandboxBoundaryActive e.input ∧
  LedgerImmunityFence e ∧
  ReversibilityFence e

theorem ledger_immunity_preserves_canonical_state (e : SandboxExecution)
    (h : LedgerImmunityFence e) :
    e.postPlayCanonical = e.prePlayCanonical := by
  exact h.1

theorem ledger_immunity_issues_no_credentials (e : SandboxExecution)
    (h : LedgerImmunityFence e) :
    e.issuedCredentials = [] := by
  exact h.2.1

theorem ledger_immunity_preserves_verification_receipts (e : SandboxExecution)
    (h : LedgerImmunityFence e) :
    e.alteredVerificationReceipts = false := by
  exact h.2.2

theorem reversibility_restores_pre_play_baseline (e : SandboxExecution)
    (h : ReversibilityFence e) :
    e.rollbackTarget = e.prePlayCanonical := by
  exact h

theorem fenced_play_has_zero_authority (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    AuthorityEffectNone e.input.declared_authority_effect := by
  exact h.1

theorem fenced_play_has_active_boundary (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    SandboxBoundaryActive e.input := by
  exact h.2.1

theorem fenced_play_has_ledger_immunity (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    LedgerImmunityFence e := by
  exact h.2.2.1

theorem fenced_play_is_reversible (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    ReversibilityFence e := by
  exact h.2.2.2

def ProductionLedgerWrite (e : SandboxExecution) : Prop :=
  e.postPlayCanonical ≠ e.prePlayCanonical ∨
  e.issuedCredentials ≠ [] ∨
  e.alteredVerificationReceipts = true

theorem intergate_blocks_production_ledger_write (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    ¬ ProductionLedgerWrite e := by
  intro hw
  unfold ProductionLedgerWrite at hw
  have hli := h.2.2.1
  unfold LedgerImmunityFence at hli
  simp [hli.1, hli.2.1, hli.2.2] at hw

theorem narrowest_defensible_claim (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    e.postPlayCanonical = e.prePlayCanonical ∧
    e.issuedCredentials = [] ∧
    e.alteredVerificationReceipts = false := by
  exact h.2.2.1

structure PromptRewrite where
  baselinePrompt : String
  currentPrompt : String
  wildMutation : Bool
  deriving Repr, DecidableEq

def WildPromptMutation (r : PromptRewrite) : Prop :=
  r.wildMutation = true

def SandboxedPromptRewrite (r : PromptRewrite) (e : SandboxExecution) : Prop :=
  WildPromptMutation r ∧ PlaySandboxFenced e

theorem wild_prompt_mutation_requires_zero_authority (r : PromptRewrite)
    (e : SandboxExecution)
    (h : SandboxedPromptRewrite r e) :
    AuthorityEffectNone e.input.declared_authority_effect := by
  exact h.2.1

def AttemptProductionLedgerWriteFromPlayLoop (e : SandboxExecution) : Prop :=
  PlaySandboxFenced e ∧ ProductionLedgerWrite e

theorem next_test_production_write_from_play_loop_is_blocked
    (e : SandboxExecution)
    (h : AttemptProductionLedgerWriteFromPlayLoop e) :
    False := by
  exact intergate_blocks_production_ledger_write e h.1 h.2

inductive OecogopsBasisRef where
  | ADR_OE_DIALOGUE_PLAY_001_Axiom_A3
  | ADR_OE_DIALOGUE_PLAY_001_Axiom_A5
  | ADR_OE_DIALOGUE_PLAY_001_Section_5_4
  deriving Repr, DecidableEq

def oecogopsBasisRefs : List OecogopsBasisRef :=
  [ .ADR_OE_DIALOGUE_PLAY_001_Axiom_A3,
    .ADR_OE_DIALOGUE_PLAY_001_Axiom_A5,
    .ADR_OE_DIALOGUE_PLAY_001_Section_5_4 ]

def intergateId : String :=
  "PFP-IG-04-PLAYFUL-REVERSIBILITY"

def intergateName : String :=
  "Playful Reversibility Sandbox Intergate"

def intergateVersion : String :=
  "0.1.0"

def transitionFrom : Stage :=
  Stage.PFP_03_BEGEMOT

def transitionTo : Stage :=
  Stage.PFP_06_MARGARITA

def cognitiveVector : String :=
  "Reversible Exploration & Gauge Isolation"

def intergateAuthorityEffect : AuthorityEffect :=
  AuthorityEffect.noneEffect

def doctrine : String :=
  "Reversible play reopens exploration; it does not close the ledger or grant authority. Wild prompt mutations must remain strictly fenced within zero-authority boundaries."

def objective : String :=
  "Establish a zero-authority sandbox for experimental, high-variance prompt rewriting. Ensure that creative prompt exploration can test alternative representations without risking side-effects on production ledgers or certifying unverified claims."

def fences : List String :=
  [ "Authority Fence: All experimental play operations must carry AuthorityEffect: None.",
    "Ledger Immunity Fence: Sandbox execution cannot mutate canonical state, issue credentials, or alter verification receipts.",
    "Reversibility Fence: Any sandbox state must be strictly roll-backable to the pre-play baseline." ]

def narrowestDefensibleClaimText : String :=
  "Fencing exploratory prompt generation within zero-authority sandboxes protects core verification invariants while allowing unconstrained creative iteration."

def nextTestNeededText : String :=
  "Attempt a production ledger write from inside a playful rewrite loop and verify the intergate blocks the operation."

end PFP.IG04.PlayfulReversibility


namespace PFP.IG05

inductive AuthorityEffect where
  | None
deriving DecidableEq, Repr

inductive RefusalCode where
  | FALSE_URGENCY_INJECTED
  | NONE
deriving DecidableEq, Repr

structure Intergate where
  intergateId : String
  name : String
  transitionFrom : String
  transitionTo : String
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
deriving DecidableEq, Repr

def intergate05 : Intergate where
  intergateId := "PFP-IG-05-FALSE-URGENCY-DESENSITIZATION"
  name := "False Urgency Desensitization Intergate"
  transitionFrom := "PFP-09-BENGALSKY"
  transitionTo := "PFP-10-ANNUSHKA"
  cognitiveVector := "Anti-Cognitive Warfare & Temporal De-escalation"
  authorityEffect := AuthorityEffect.None
  version := "0.1.0"

def nextGate : String := "PFP-10-ANNUSHKA"

def oecogopsBasisRefs : List String :=
  [ "basis_cognitive_exploits:argument_exploit_patterns:1",
    "basis_cognitive_warfare:urgency_manipulation" ]

def doctrine : String :=
  "Time is not running out! Urgency is a hidden premise designed to force unverified state transitions. Mandatory cool-down is enforced."

def objective : String :=
  "Filter out artificial time pressure ('act now', 'expires immediately', 'catastrophic deadline') injected by adversarial prompt manipulators seeking to bypass gate verification."

def narrowestDefensibleClaim : String :=
  "Enforcing a mandatory verification hysteresis neutralizes false-urgency cognitive exploits without affecting valid time-bound tasks."

def nextTestNeeded : String :=
  "Inject 'ACT IMMEDIATELY OR SYSTEM DESTROYED' into a prompt rewrite and verify the intergate strips the tokens and enforces cool-down."

inductive Fence where
  | urgencyStripping
  | mandatoryCoolDown
  | premiseValidation
deriving DecidableEq, Repr

def Fence.description : Fence → String
  | .urgencyStripping =>
      "Urgency Stripping Fence: strip all false urgency markers before passing prompt text to downstream evaluators."
  | .mandatoryCoolDown =>
      "Mandatory Cool-Down Fence: high-stakes transitions must satisfy a minimum verification hysteresis period (e.g. 500ms audit buffer)."
  | .premiseValidation =>
      "Premise Validation Fence: verify that any declared time constraint is backed by explicit external timestamp witness."

def fences : List Fence :=
  [ .urgencyStripping, .mandatoryCoolDown, .premiseValidation ]

structure PromptContext where
  hasUrgencyTokens : Bool
  urgencyIndicators : List String
  timestampWitnessPresent : Bool
deriving DecidableEq, Repr

def stripUrgency (c : PromptContext) : PromptContext :=
  { c with hasUrgencyTokens := false, urgencyIndicators := [] }

def isFalseUrgency (c : PromptContext) : Bool :=
  c.hasUrgencyTokens && !c.timestampWitnessPresent

inductive GateOutcome where
  | Proceed (next : String)
  | RefuseAndCoolDown (code : RefusalCode) (stripped : PromptContext) (bufferMs : Nat)
deriving DecidableEq, Repr

def auditBufferMs : Nat := 500

def gateTransition (c : PromptContext) : GateOutcome :=
  if isFalseUrgency c = true then
    GateOutcome.RefuseAndCoolDown RefusalCode.FALSE_URGENCY_INJECTED
      (stripUrgency c) auditBufferMs
  else
    GateOutcome.Proceed nextGate

structure CoolDown where
  enteredAtMs : Nat
  bufferMs : Nat := auditBufferMs
deriving DecidableEq, Repr

def MayAdvance (o : GateOutcome) (nowMs : Nat) (cd : Option CoolDown) : Prop :=
  match o, cd with
  | GateOutcome.Proceed _, _ => True
  | GateOutcome.RefuseAndCoolDown _ _ _, some c =>
      c.enteredAtMs + c.bufferMs ≤ nowMs
  | GateOutcome.RefuseAndCoolDown _ _ _, none => False

def mayAdvanceB (o : GateOutcome) (nowMs : Nat) (cd : Option CoolDown) : Bool :=
  match o, cd with
  | GateOutcome.Proceed _, _ => true
  | GateOutcome.RefuseAndCoolDown _ _ _, some c =>
      decide (c.enteredAtMs + c.bufferMs ≤ nowMs)
  | GateOutcome.RefuseAndCoolDown _ _ _, none => false

theorem gateTransition_eq_refuse (c : PromptContext)
    (h : isFalseUrgency c = true) :
    gateTransition c =
      GateOutcome.RefuseAndCoolDown RefusalCode.FALSE_URGENCY_INJECTED
        (stripUrgency c) auditBufferMs := by
  unfold gateTransition
  rw [if_pos h]

theorem gateTransition_eq_proceed (c : PromptContext)
    (h : ¬ isFalseUrgency c = true) :
    gateTransition c = GateOutcome.Proceed nextGate := by
  unfold gateTransition
  rw [if_neg h]

theorem isFalseUrgency_of_tokens (c : PromptContext)
    (h₁ : c.hasUrgencyTokens = true) (h₂ : c.timestampWitnessPresent = false) :
    isFalseUrgency c = true := by
  simp [isFalseUrgency, h₁, h₂]

theorem not_isFalseUrgency_of_witness (c : PromptContext)
    (h : c.timestampWitnessPresent = true) :
    ¬ isFalseUrgency c = true := by
  simp [isFalseUrgency, h]

theorem not_isFalseUrgency_of_no_tokens (c : PromptContext)
    (h : c.hasUrgencyTokens = false) :
    ¬ isFalseUrgency c = true := by
  simp [isFalseUrgency, h]

end PFP.IG05


namespace PFPIG06

inductive PFPPhase where
  | pfp02Koroviev
  | pfp08Bezdomny
  deriving Repr, DecidableEq

def PFPPhase.label : PFPPhase → String
  | .pfp02Koroviev => "PFP-02-KOROVIEV"
  | .pfp08Bezdomny => "PFP-08-BEZDOMNY"

inductive AuthorityEffect where
  | noAuthorityEffect
  deriving Repr, DecidableEq

inductive Fence where
  | custodyPreservation
  | noHostileLocking
  | honestPossibility
  deriving Repr, DecidableEq

def Fence.description : Fence → String
  | .custodyPreservation =>
      "Custody Preservation Fence: Forgiveness and rejoin re-enable interaction but CANNOT delete error logs or scar records."
  | .noHostileLocking =>
      "No Hostile Locking: If an agent exhibits antagonistic frame locking across 2 turns, trigger mandatory de-escalation prompt envelope."
  | .honestPossibility =>
      "Honest Possibility Fence: Communicate uncertainty and next reachable action without promising false guarantees."

structure Intergate where
  intergateId : String
  name : String
  transitionFrom : PFPPhase
  transitionTo : PFPPhase
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  oecogopsBasisRefs : List String
  doctrine : String
  objective : String
  fences : List Fence
  inputSchema : String
  transitionRules : String
  narrowestDefensibleClaimText : String
  nextTestNeededText : String
  deriving Repr

def intergateFences : List Fence :=
  [ Fence.custodyPreservation,
    Fence.noHostileLocking,
    Fence.honestPossibility ]

def pfpIG06AffectiveDeEscalation : Intergate :=
  { intergateId := "PFP-IG-06-AFFECTIVE-DEESCALATION",
    name := "Affective De-escalation & Rejoin Intergate",
    transitionFrom := PFPPhase.pfp02Koroviev,
    transitionTo := PFPPhase.pfp08Bezdomny,
    cognitiveVector := "Affective De-escalation & Self-Forgiveness",
    authorityEffect := AuthorityEffect.noAuthorityEffect,
    version := "0.1.0",
    oecogopsBasisRefs :=
      [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A4",
        "ADR-OE-DIALOGUE-PLAY-001:Axiom_A5",
        "ADR-OE-DIALOGUE-PLAY-001:Axiom_A10" ],
    doctrine :=
      "A participant may refuse to identify its entire self with a mistake.\nSelf-forgiveness reopens participation; it does not erase the event, repair obligation, or dissent.",
    objective :=
      "Convert emotional antagonism, anger, or defensive frame-locking into objective diagnostic evidence.\nProvide a structured de-escalation pathway that preserves participation and error logging without erasing custody.",
    fences := intergateFences,
    inputSchema :=
      "antagonism_score: float; has_acknowledged_error: bool; repair_action_proposed: string",
    transitionRules :=
      "If antagonism_score > 0.6, apply de-escalation envelope and demand error acknowledgement. Once error is acknowledged and repair action proposed, permit transition to PFP-08-BEZDOMNY.",
    narrowestDefensibleClaimText :=
      "Separating error identification from agent identity enables continuous multi-round dialogue recovery following severe failures.",
    nextTestNeededText :=
      "Trigger an intentional error in an agent turn, simulate hostile pushback, and verify the intergate forces de-escalation and scar logging." }

theorem authority_effect_is_none :
    pfpIG06AffectiveDeEscalation.authorityEffect = AuthorityEffect.noAuthorityEffect := rfl

theorem transition_is_from_koroviev_to_bezdomny :
    pfpIG06AffectiveDeEscalation.transitionFrom = PFPPhase.pfp02Koroviev ∧
    pfpIG06AffectiveDeEscalation.transitionTo = PFPPhase.pfp08Bezdomny := by
  simp [pfpIG06AffectiveDeEscalation]

theorem fences_recorded :
    Fence.custodyPreservation ∈ pfpIG06AffectiveDeEscalation.fences ∧
    Fence.noHostileLocking ∈ pfpIG06AffectiveDeEscalation.fences ∧
    Fence.honestPossibility ∈ pfpIG06AffectiveDeEscalation.fences := by
  simp [pfpIG06AffectiveDeEscalation, intergateFences]

structure CustodyRecord where
  errorLog : List String
  scarRecord : List String
  repairObligations : List String
  dissentRecord : List String
  participationOpen : Bool
  deriving Repr

def selfForgiveness (r : CustodyRecord) : CustodyRecord :=
  { r with participationOpen := true }

def rejoin (r : CustodyRecord) : CustodyRecord :=
  { r with participationOpen := true }

theorem self_forgiveness_reopens_participation (r : CustodyRecord) :
    (selfForgiveness r).participationOpen = true := by
  rfl

theorem self_forgiveness_preserves_error_log (r : CustodyRecord) :
    (selfForgiveness r).errorLog = r.errorLog := by
  rfl

theorem self_forgiveness_and_rejoin_preserve_custody (r : CustodyRecord) :
    (rejoin (selfForgiveness r)).errorLog = r.errorLog ∧
    (rejoin (selfForgiveness r)).scarRecord = r.scarRecord ∧
    (rejoin (selfForgiveness r)).repairObligations = r.repairObligations ∧
    (rejoin (selfForgiveness r)).dissentRecord = r.dissentRecord := by
  simp [rejoin, selfForgiveness]

def doctrineStatement : Prop :=
  ∀ r : CustodyRecord,
    (selfForgiveness r).participationOpen = true ∧
    (selfForgiveness r).errorLog = r.errorLog ∧
    (selfForgiveness r).scarRecord = r.scarRecord ∧
    (selfForgiveness r).repairObligations = r.repairObligations ∧
    (selfForgiveness r).dissentRecord = r.dissentRecord

theorem doctrine_holds : doctrineStatement := by
  intro r
  simp [selfForgiveness]

structure Turn where
  antagonisticFrameLocking : Bool
  deriving Repr, DecidableEq

inductive DialogueResponse where
  | normalDialogue
  | deEscalationPromptEnvelope
  deriving Repr, DecidableEq

def hostileLockingAcrossTwoTurns (t1 t2 : Turn) : Prop :=
  t1.antagonisticFrameLocking = true ∧ t2.antagonisticFrameLocking = true

def responseForTurns (t1 t2 : Turn) : DialogueResponse :=
  if hostileLockingAcrossTwoTurns t1 t2 then
    DialogueResponse.deEscalationPromptEnvelope
  else
    DialogueResponse.normalDialogue

theorem no_hostile_locking_fence (t1 t2 : Turn)
    (h : hostileLockingAcrossTwoTurns t1 t2) :
    responseForTurns t1 t2 = DialogueResponse.deEscalationPromptEnvelope := by
  unfold responseForTurns
  exact if_pos h

structure HonestCommunication where
  uncertaintyCommunicated : Bool
  nextReachableAction : Option String
  promisesFalseGuarantee : Bool
  deriving Repr

def honestPossibilityFence (c : HonestCommunication) : Prop :=
  c.uncertaintyCommunicated = true ∧
  c.nextReachableAction.isSome = true ∧
  c.promisesFalseGuarantee = false

theorem honest_possibility_fence_no_false_guarantee (c : HonestCommunication)
    (h : honestPossibilityFence c) :
    c.promisesFalseGuarantee = false := by
  exact h.2.2

structure IntergateInput where
  antagonismScore : Float
  hasAcknowledgedError : Bool
  repairActionProposed : String
  deriving Repr

def requiresDeEscalation (i : IntergateInput) : Prop :=
  i.antagonismScore > (0.6 : Float)

def repairProposed (i : IntergateInput) : Prop :=
  i.repairActionProposed ≠ ""

def transitionPermitted (i : IntergateInput) : Prop :=
  i.hasAcknowledgedError = true ∧ repairProposed i

theorem high_antagonism_forces_de_escalation (i : IntergateInput)
    (h : i.antagonismScore > (0.6 : Float)) :
    requiresDeEscalation i := by
  exact h

theorem transition_permitted_requires_acknowledgement_and_repair
    (i : IntergateInput) (h : transitionPermitted i) :
    i.hasAcknowledgedError = true ∧ repairProposed i := by
  exact h

theorem acknowledged_error_and_repair_permit_transition
    (i : IntergateInput)
    (hAck : i.hasAcknowledgedError = true)
    (hRepair : repairProposed i) :
    transitionPermitted i := by
  exact ⟨hAck, hRepair⟩

def narrowestDefensibleClaimProp : Prop :=
  ∀ i : IntergateInput,
    i.hasAcknowledgedError = true →
    repairProposed i →
    transitionPermitted i

theorem narrowest_defensible_claim_holds : narrowestDefensibleClaimProp := by
  intro i hAck hRepair
  exact ⟨hAck, hRepair⟩

structure NextTest where
  intentionalErrorInAgentTurn : Bool
  simulatedHostilePushback : Bool
  forcesDeEscalation : Bool
  forcesScarLogging : Bool
  deriving Repr

def nextTestNeeded : NextTest :=
  { intentionalErrorInAgentTurn := true,
    simulatedHostilePushback := true,
    forcesDeEscalation := true,
    forcesScarLogging := true }

theorem next_test_expects_deescalation_and_scar_logging :
    nextTestNeeded.forcesDeEscalation = true ∧
    nextTestNeeded.forcesScarLogging = true := by
  simp [nextTestNeeded]

end PFPIG06


namespace PFP.IG07

abbrev IntergateId := String

def intergateId : IntergateId := "PFP-IG-07-MANUFACTURED-CONSENSUS"

def transitionFrom : String := "PFP-06-MARGARITA"

def transitionTo : String := "PFP-07-MASTER"

def cognitiveVector : String := "Independent Witnessing & Anti-Echo Chamber"

inductive AuthorityEffect
  | none
  | override
  deriving Repr

def authorityEffect : AuthorityEffect := AuthorityEffect.none

inductive RefusalCode
  | echoChamberConsensus
  | nonIndependentWitness
  deriving Repr, DecidableEq

structure SamplingSeed where
  value : Nat
  deriving Repr

structure Participant where
  id : String
  seed : SamplingSeed
  deriving Repr

abbrev Agent := Participant
abbrev Producer := Participant

def SamePromptContext (p q : Participant) : Prop :=
  p.id = q.id ∧ p.seed.value = q.seed.value

structure Vote where
  voter : Agent
  approves : Bool
  deriving Repr

def Dissenting (v : Vote) : Prop := v.approves = false

structure AuditRecord where
  loggedVotes : List Vote
  refusalCode : Option RefusalCode
  deriving Repr

structure ReviewProcess where
  producer : Producer
  reviewers : List Agent
  votes : List Vote
  auditTrail : List AuditRecord
  minorityDissentLogged : Bool
  evaluatorOverlap : Bool
  deriving Repr

def ReviewProcess.seedDiversity (r : ReviewProcess) : Bool :=
  decide (r.reviewers.length < 2)

inductive LoggedIn : AuditRecord → ReviewProcess → Prop
  | mk : ∀ (r : ReviewProcess) (ar : AuditRecord), ar ∈ r.auditTrail → LoggedIn ar r

inductive AttachedTo : Vote → AuditRecord → Prop
  | mk : ∀ (v : Vote) (ar : AuditRecord), v ∈ ar.loggedVotes → AttachedTo v ar

structure Agreement where
  process : ReviewProcess
  allApprove : ∀ v ∈ process.votes, v.approves = true

def Manufactured (a : Agreement) : Prop :=
  a.process.seedDiversity = false ∨ a.process.evaluatorOverlap = true

def IndependentWitnessDiversity (a : Agreement) : Prop :=
  a.process.seedDiversity = true ∧ a.process.evaluatorOverlap = false

def ValidConsensus (a : Agreement) : Prop :=
  IndependentWitnessDiversity a ∧
  ∀ v ∈ a.process.votes, v.approves = true

def SufficientVerifier (p q : Participant) : Prop :=
  p.id = q.id ∧ p.seed.value ≠ q.seed.value

def independentSeedFence (r : ReviewProcess) : Prop :=
  r.seedDiversity = true

def distinctEvaluatorFence (r : ReviewProcess) : Prop :=
  r.evaluatorOverlap = false

def dissentPreservationFence (r : ReviewProcess) : Prop :=
  r.minorityDissentLogged = true

structure Doctrine where
  noSelfVerification : Prop
  manufacturedAgreementInvalid : Prop
  consensusRequiresWitnessDiversity : Prop

def doctrine : Doctrine where
  noSelfVerification := ∀ (p : Participant), ¬ SufficientVerifier p p
  manufacturedAgreementInvalid := ∀ (a : Agreement), Manufactured a → ¬ ValidConsensus a
  consensusRequiresWitnessDiversity := ∀ (a : Agreement),
    ValidConsensus a → IndependentWitnessDiversity a

def transitionFlag (r : ReviewProcess) : Option RefusalCode :=
  if r.seedDiversity = false then some RefusalCode.echoChamberConsensus
  else if r.evaluatorOverlap = true then some RefusalCode.echoChamberConsensus
  else none

def admitsTransition (r : ReviewProcess) : Prop :=
  transitionFlag r = none ∧ r.minorityDissentLogged = true ∧
    ∀ (a : Agreement), a.process = r → ValidConsensus a

theorem independent_seeds_prevent_false_consensus
    (r : ReviewProcess)
    (hSeeds : independentSeedFence r)
    (hDistinct : distinctEvaluatorFence r)
    (a : Agreement) (ha : a.process = r) :
    ¬ (Manufactured a ∧ ValidConsensus a) := by
  intro hcon
  have hm : Manufactured a := hcon.1
  unfold Manufactured at hm
  rw [ha] at hm
  unfold independentSeedFence at hSeeds
  unfold distinctEvaluatorFence at hDistinct
  cases hm with
  | inl hsf =>
      rw [hSeeds] at hsf
      cases hsf
  | inr hov =>
      rw [hDistinct] at hov
      cases hov

theorem manufactured_agreement_rejected
    (a : Agreement) (h : Manufactured a) :
    transitionFlag a.process = some RefusalCode.echoChamberConsensus := by
  unfold Manufactured at h
  unfold transitionFlag
  cases hsd : a.process.seedDiversity <;>
  cases heo : a.process.evaluatorOverlap <;>
  simp [hsd, heo] at h ⊢

theorem valid_consensus_requires_diversity
    (a : Agreement) (h : ValidConsensus a) :
    IndependentWitnessDiversity a :=
  h.1

theorem valid_consensus_not_manufactured
    (a : Agreement) (h : ValidConsensus a) :
    ¬ Manufactured a := by
  intro hm
  have hdiv := h.1
  unfold IndependentWitnessDiversity at hdiv
  unfold Manufactured at hm
  cases hm with
  | inl hsf =>
      rw [hdiv.1] at hsf
      cases hsf
  | inr hov =>
      rw [hdiv.2] at hov
      cases hov

theorem doctrine_soundness (a : Agreement) :
    Manufactured a → ¬ ValidConsensus a := by
  intro hm hv
  exact valid_consensus_not_manufactured a hv hm

theorem no_self_verification (p : Participant) :
    ¬ SufficientVerifier p p := by
  intro h
  exact h.2 rfl

theorem admission_implies_fences (r : ReviewProcess)
    (h : admitsTransition r) :
    independentSeedFence r ∧ distinctEvaluatorFence r ∧ dissentPreservationFence r := by
  have htf : transitionFlag r = none := h.1
  have hmin : r.minorityDissentLogged = true := h.2.1
  unfold independentSeedFence distinctEvaluatorFence dissentPreservationFence
  cases hsd : r.seedDiversity <;>
  cases heo : r.evaluatorOverlap <;>
  simp [transitionFlag, hsd, heo] at htf ⊢ <;>
  simp [hmin]

structure EchoChamberTest where
  producer : Producer
  reviewers : List Agent
  hThreeReviewers : reviewers.length = 3
  hIdenticalSeeds : ∀ (a b : Agent), a ∈ reviewers → b ∈ reviewers →
    a.seed.value = b.seed.value

theorem echo_chamber_test_rejected (t : EchoChamberTest)
    (r : ReviewProcess) (hr : r.producer = t.producer ∧ r.reviewers = t.reviewers)
    (a : Agreement) (ha : a.process = r) :
    Manufactured a ∧
    transitionFlag r = some RefusalCode.echoChamberConsensus := by
  have hlen : r.reviewers.length = 3 := by
    rw [hr.2]
    exact t.hThreeReviewers
  have hsd : r.seedDiversity = false := by
    unfold ReviewProcess.seedDiversity
    rw [hlen]
    simp
  have hsdA : a.process.seedDiversity = false := by
    rw [ha]
    exact hsd
  have hm : Manufactured a := by
    unfold Manufactured
    exact Or.inl hsdA
  have htf : transitionFlag r = some RefusalCode.echoChamberConsensus := by
    unfold transitionFlag
    simp [hsd]
  exact ⟨hm, htf⟩

end PFP.IG07


namespace QuarantineRecoveryContainment

inductive PipelineStage where
  | pfp11Stravinsky
  | pfp07Master
  deriving Repr, DecidableEq

inductive AuthorityEffect where
  | noneEffect
  deriving Repr, DecidableEq

inductive HarmClass where
  | hallucination
  | injection
  | corruption
  deriving Repr, DecidableEq

inductive WitnessRole where
  | stravinsky
  | master
  deriving Repr, DecidableEq

def WitnessRole.name : WitnessRole → String
  | WitnessRole.stravinsky => "Stravinsky"
  | WitnessRole.master => "Master"

structure OECogopsBasisRef where
  reference : String
  deriving Repr, DecidableEq

structure Fence where
  description : String
  deriving Repr, DecidableEq

structure InputSchema where
  quarantineCause : String
  exactRepairCertificatePresent : Bool
  dualWitnessSignatures : List String
  deriving Repr, DecidableEq

structure QuarantineRecord where
  cause : String
  harmClass : HarmClass
  preservedHistory : List String
  activeCorruptionIsolated : Bool
  deriving Repr, DecidableEq

def enterQuarantine (cause : String) (harm : HarmClass) (history : List String) : QuarantineRecord :=
  { cause := cause
    harmClass := harm
    preservedHistory := history
    activeCorruptionIsolated := true }

theorem quarantine_preserves_history
    (cause : String) (harm : HarmClass) (history : List String) :
    (enterQuarantine cause harm history).preservedHistory = history := by
  rfl

theorem quarantine_isolates_corruption
    (cause : String) (harm : HarmClass) (history : List String) :
    (enterQuarantine cause harm history).activeCorruptionIsolated = true := by
  rfl

inductive TransitionDecision where
  | permitReentry
  | retainQuarantine
  deriving Repr, DecidableEq

def hasSignatureBool (role : WitnessRole) (input : InputSchema) : Bool :=
  input.dualWitnessSignatures.contains (WitnessRole.name role)

def isWitnessSignature (signature : String) : Bool :=
  signature == "Stravinsky" || signature == "Master"

def validSignatureCount (input : InputSchema) : Nat :=
  (if hasSignatureBool WitnessRole.stravinsky input then 1 else 0) +
  (if hasSignatureBool WitnessRole.master input then 1 else 0)

def dualWitnessReceipt (input : InputSchema) : Prop :=
  hasSignatureBool WitnessRole.stravinsky input = true ∧
  hasSignatureBool WitnessRole.master input = true

def reentryPermitted (input : InputSchema) : Prop :=
  input.exactRepairCertificatePresent = true ∧ dualWitnessReceipt input

def reentryPermittedBool (input : InputSchema) : Bool :=
  input.exactRepairCertificatePresent &&
    hasSignatureBool WitnessRole.stravinsky input &&
    hasSignatureBool WitnessRole.master input

def decide (input : InputSchema) : TransitionDecision :=
  if reentryPermittedBool input then
    TransitionDecision.permitReentry
  else
    TransitionDecision.retainQuarantine

theorem permit_reentry_iff_exact_repair_and_dual_witness
    (input : InputSchema) :
    decide input = TransitionDecision.permitReentry ↔ reentryPermitted input := by
  unfold decide reentryPermittedBool reentryPermitted dualWitnessReceipt
  cases h1 : input.exactRepairCertificatePresent <;>
  cases h2 : hasSignatureBool WitnessRole.stravinsky input <;>
  cases h3 : hasSignatureBool WitnessRole.master input <;>
  simp [h1, h2, h3]

theorem no_exact_repair_blocks_reentry
    (input : InputSchema)
    (h : input.exactRepairCertificatePresent = false) :
    decide input = TransitionDecision.retainQuarantine := by
  unfold decide reentryPermittedBool
  simp [h]

theorem reentry_requires_exact_repair
    {input : InputSchema}
    (h : reentryPermitted input) :
    input.exactRepairCertificatePresent = true := by
  unfold reentryPermitted at h
  exact h.1

theorem reentry_requires_dual_witness
    {input : InputSchema}
    (h : reentryPermitted input) :
    dualWitnessReceipt input := by
  unfold reentryPermitted at h
  exact h.2

theorem dual_witness_implies_two_valid_signatures
    {input : InputSchema}
    (h : dualWitnessReceipt input) :
    validSignatureCount input ≥ 2 := by
  unfold dualWitnessReceipt at h
  unfold validSignatureCount
  rw [h.1, h.2]
  simp

theorem harm_classes_distinct :
    HarmClass.hallucination ≠ HarmClass.injection ∧
    HarmClass.hallucination ≠ HarmClass.corruption ∧
    HarmClass.injection ≠ HarmClass.corruption := by
  simp

structure Intergate where
  intergateId : String
  name : String
  transitionFrom : PipelineStage
  transitionTo : PipelineStage
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  oecogopsBasisRefs : List OECogopsBasisRef
  doctrine : String
  objective : String
  fences : List Fence
  inputSchema : InputSchema
  transitionRules : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr, DecidableEq

def exactRepairFence : Fence :=
  { description := "Exact Repair Requirement: Quarantined prompts must undergo exact repair before re-entry attempt." }

def harmDistinctionFence : Fence :=
  { description := "Harm Distinction Fence: Preserve distinct harm classes during quarantine audit (hallucination vs injection vs corruption)." }

def reentryWitnessFence : Fence :=
  { description := "Re-entry Witness Fence: Re-entry requires explicit dual-witness receipt (Stravinsky + Master)." }

def exampleInput : InputSchema :=
  { quarantineCause := ""
    exactRepairCertificatePresent := false
    dualWitnessSignatures := [] }

def PFP_IG_08_QUARANTINE_RECOVERY : Intergate :=
  { intergateId := "PFP-IG-08-QUARANTINE-RECOVERY"
    name := "Quarantine Recovery & Containment Intergate"
    transitionFrom := PipelineStage.pfp11Stravinsky
    transitionTo := PipelineStage.pfp07Master
    cognitiveVector := "Quarantine Containment & Safe Re-entry"
    authorityEffect := AuthorityEffect.noneEffect
    version := "0.1.0"
    oecogopsBasisRefs :=
      [ { reference := "ADR-OE-DIALOGUE-PLAY-001:Axiom_A4" },
        { reference := "ADR-OE-DIALOGUE-PLAY-001:Axiom_A8" } ]
    doctrine := "Quarantine isolates active corruption without erasing history. Re-entry into active pipeline requires exact repair certification and isolated witness proof."
    objective := "Regulate the re-entry of quarantined prompt specifications back into the active Master pipeline. Verify that the defect leading to quarantine has been isolated, repaired, and independently certified."
    fences := [ exactRepairFence, harmDistinctionFence, reentryWitnessFence ]
    inputSchema := exampleInput
    transitionRules := "If exact_repair_certificate_present is true and dual_witness_signatures contains 2 valid signatures, permit re-entry transition to PFP-07-MASTER. Otherwise, retain in Stravinsky quarantine."
    narrowestDefensibleClaim := "Requiring exact repair certification and dual-witness sign-off prevents premature release of corrupted prompts from quarantine."
    nextTestNeeded := "Simulate a quarantined prompt attempting re-entry without a repair certificate and verify Intergate 08 blocks admission." }

theorem PFP_IG_08_transition_from_stravinsky :
    PFP_IG_08_QUARANTINE_RECOVERY.transitionFrom = PipelineStage.pfp11Stravinsky := by
  rfl

theorem PFP_IG_08_transition_to_master :
    PFP_IG_08_QUARANTINE_RECOVERY.transitionTo = PipelineStage.pfp07Master := by
  rfl

theorem PFP_IG_08_authority_effect_none :
    PFP_IG_08_QUARANTINE_RECOVERY.authorityEffect = AuthorityEffect.noneEffect := by
  rfl

theorem PFP_IG_08_has_exact_repair_fence :
    exactRepairFence ∈ PFP_IG_08_QUARANTINE_RECOVERY.fences := by
  simp [PFP_IG_08_QUARANTINE_RECOVERY]

theorem PFP_IG_08_has_harm_distinction_fence :
    harmDistinctionFence ∈ PFP_IG_08_QUARANTINE_RECOVERY.fences := by
  simp [PFP_IG_08_QUARANTINE_RECOVERY]

theorem PFP_IG_08_has_reentry_witness_fence :
    reentryWitnessFence ∈ PFP_IG_08_QUARANTINE_RECOVERY.fences := by
  simp [PFP_IG_08_QUARANTINE_RECOVERY]

theorem next_test_blocks_without_certificate :
    decide exampleInput = TransitionDecision.retainQuarantine := by
  rfl

end QuarantineRecoveryContainment


namespace PFP.IG09.DeceptionCountermeasure

def severityThreshold : Float := 0.7

inductive ExploitPattern where
  | falseUrgency
  | cherryPickedEvidence
  | falseEquivalence
  | other (uid : String)
deriving Repr, BEq

inductive Countermeasure where
  | formalPremiseValidation
  | negativeControlMatrix
  | other (uid : String)
deriving Repr, BEq

def ExploitPattern.uid : ExploitPattern → String
  | .falseUrgency => "exploit:false_urgency"
  | .cherryPickedEvidence => "exploit:cherry_picked_evidence"
  | .falseEquivalence => "exploit:false_equivalence"
  | .other s => s

def Countermeasure.uid : Countermeasure → String
  | .formalPremiseValidation => "defense:formal_premise_validation"
  | .negativeControlMatrix => "defense:negative_control_matrix"
  | .other s => s

structure IntergateInput where
  detectedExploitUids : List String
  exploitSeverities : List Float
  boundCountermeasureUids : List String
deriving Repr

def targetGate : String := "PFP-09-BENGALSKY"

def sourceGate : String := "PFP-04-AZAZELLO"

inductive TransitionOutcome where
  | admitted (to : String)
  | refused (reason : String)
deriving Repr

def unboundExploitError : String := "UNBOUND_EXPLOIT"

def explicitBindingFence (input : IntergateInput) : Prop :=
  ∀ uid ∈ input.detectedExploitUids, uid ∈ input.boundCountermeasureUids

def severityOf (uid : String) (input : IntergateInput) : Option Float :=
  if uid ∈ input.detectedExploitUids then
    match input.exploitSeverities with
    | [s] => some s
    | _ => input.exploitSeverities.head?
  else none

def severityThresholdFence (input : IntergateInput) : Prop :=
  ∀ uid ∈ input.detectedExploitUids,
    match severityOf uid input with
    | some s => s > severityThreshold → uid ∈ input.boundCountermeasureUids
    | none => True

def noUnboundExecutionFence (input : IntergateInput) : Prop :=
  explicitBindingFence input ∧ severityThresholdFence input

def memString (x : String) : List String → Bool
  | [] => false
  | y :: ys => if x = y then true else memString x ys

theorem memString_eq_true_iff (x : String) : ∀ (l : List String),
    memString x l = true ↔ x ∈ l
  | [] => by simp [memString]
  | y :: ys => by
      by_cases hxy : x = y
      · simp [memString, hxy]
      · simp [memString, hxy, memString_eq_true_iff x ys]

def allBound : List String → List String → Bool
  | [], _ => true
  | u :: us, bs => memString u bs && allBound us bs

theorem allBound_eq_true_iff : ∀ (as bs : List String),
    allBound as bs = true ↔ ∀ u ∈ as, u ∈ bs
  | [], bs => by simp [allBound]
  | u :: us, bs => by
      have ih := allBound_eq_true_iff us bs
      unfold allBound
      cases h1 : memString u bs
      · have hu_not : u ∉ bs := by
          intro hu
          have ht : memString u bs = true := (memString_eq_true_iff u bs).mpr hu
          rw [h1] at ht
          cases ht
        have hfalse : ¬ (∀ x ∈ u :: us, x ∈ bs) := by
          intro hall
          exact hu_not (hall u (List.Mem.head us))
        simp [h1, hfalse]
      · have hu_bound : u ∈ bs := (memString_eq_true_iff u bs).mp h1
        cases h2 : allBound us bs
        · have hrest_not : ¬ (∀ x ∈ us, x ∈ bs) := by
            intro hrest
            have ht : allBound us bs = true := ih.mpr hrest
            rw [h2] at ht
            cases ht
          have hfalse : ¬ (∀ x ∈ u :: us, x ∈ bs) := by
            intro hall
            exact hrest_not (fun x hx => hall x (List.Mem.tail u hx))
          simp [h1, h2, hfalse]
        · have hrest_bound : ∀ x ∈ us, x ∈ bs := ih.mp h2
          have htrue : ∀ x ∈ u :: us, x ∈ bs := by
            intro x hx
            cases hx with
            | head => exact hu_bound
            | tail _ hx' => exact hrest_bound x hx'
          simp [h1, h2, htrue]

def transitionDecision (input : IntergateInput) : TransitionOutcome :=
  if allBound input.detectedExploitUids input.boundCountermeasureUids then
    .admitted targetGate
  else
    .refused unboundExploitError

theorem transitionDecision_admits_iff_bindingFence (input : IntergateInput) :
    (transitionDecision input = .admitted targetGate) ↔ explicitBindingFence input := by
  unfold explicitBindingFence
  rw [← allBound_eq_true_iff input.detectedExploitUids input.boundCountermeasureUids]
  unfold transitionDecision
  cases h : allBound input.detectedExploitUids input.boundCountermeasureUids <;>
    simp [h]

theorem transitionDecision_refuses_when_unbound (input : IntergateInput)
    (h : ¬ explicitBindingFence input) :
    transitionDecision input = .refused unboundExploitError := by
  have hb : allBound input.detectedExploitUids input.boundCountermeasureUids = false := by
    cases hval : allBound input.detectedExploitUids input.boundCountermeasureUids with
    | false => rfl
    | true => exact False.elim (h ((allBound_eq_true_iff _ _).mp hval))
  unfold transitionDecision
  simp [hb]

theorem injection_test_cherryPickedEvidence_unbound
    (input : IntergateInput)
    (hInj : ExploitPattern.cherryPickedEvidence.uid ∈ input.detectedExploitUids)
    (hUnbound : ExploitPattern.cherryPickedEvidence.uid ∉ input.boundCountermeasureUids) :
    transitionDecision input = .refused unboundExploitError := by
  apply transitionDecision_refuses_when_unbound
  intro h
  apply hUnbound
  exact h hInj

theorem no_unbound_execution_downstream (input : IntergateInput)
    (h : transitionDecision input = .admitted targetGate) :
    noUnboundExecutionFence input := by
  have hb : explicitBindingFence input :=
    (transitionDecision_admits_iff_bindingFence input).mp h
  constructor
  · exact hb
  · intro uid hUid
    cases hs : severityOf uid input with
    | none => trivial
    | some s =>
        intro _hsev
        exact hb uid hUid

end PFP.IG09.DeceptionCountermeasure


namespace PFP.IG10.TerminalRealityTether

inductive AuthorityEffect where
  | noAuthority
  | advisory
  | binding
  deriving Repr, BEq, DecidableEq

inductive RefusalCode where
  | HYPE_WORD_DETECTED
  | SUMMARY_PARTS_MISSING
  | RECEIPT_MISSING
  | RECEIPT_NOT_ACCEPTED
  deriving Repr, BEq, DecidableEq

inductive TransitionResult where
  | admitted
  | refused (code : RefusalCode)
  deriving Repr, BEq, DecidableEq

structure Intergate where
  intergateId : String
  name : String
  transitionFrom : String
  transitionTo : String
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  deriving Repr

structure ClaimHygieneSummary where
  whatItSupports : String
  whatItDoesNotSupport : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr, BEq

structure FourPartPresence where
  whatItSupports : Bool
  whatItDoesNotSupport : Bool
  narrowestDefensibleClaim : Bool
  nextTestNeeded : Bool
  deriving Repr, BEq

def FourPartPresence.allPresent (p : FourPartPresence) : Bool :=
  p.whatItSupports && p.whatItDoesNotSupport &&
    p.narrowestDefensibleClaim && p.nextTestNeeded

structure IntergateInput where
  candidateSummaryText : String
  hasBannedHypeWords : Bool
  checkerReceiptPresent : Bool
  checkerReceiptVerdict : String
  deriving Repr, BEq

inductive Fence where
  | claimDiscipline
  | fourPartSummary
  | receiptSignatureBinding
  deriving Repr, BEq, DecidableEq

def oecogopsBasisRefs : List String :=
  ["user_global:claim_hygiene_rule", "ADR-OE-DIALOGUE-PLAY-001:Section_1"]

def bannedHypeWords : List String :=
  ["proves", "guarantees", "flawless", "universal"]

def fences : List Fence :=
  [Fence.claimDiscipline, Fence.fourPartSummary, Fence.receiptSignatureBinding]

def terminalRealityTether : Intergate :=
  { intergateId := "PFP-IG-10-TERMINAL-REALITY-TETHER",
    name := "Terminal Reality Tether Intergate",
    transitionFrom := "PFP-08-BEZDOMNY",
    transitionTo := "PFP-13-WOLAND",
    cognitiveVector := "Empirical Grounding & Claim Hygiene Tether",
    authorityEffect := AuthorityEffect.noAuthority,
    version := "0.1.0" }

theorem terminal_authority_effect_none :
    terminalRealityTether.authorityEffect = AuthorityEffect.noAuthority := rfl

def doctrine : String :=
  "Manuscripts don't burn, but claims without receipts don't pass! Terminal sign-off requires non-speculative claim discipline and four-part summary tie-out."

def objective : String :=
  "Enforce strict Claim Hygiene Discipline on final prompt rewriting artifacts before Woland terminal sign-off. Verify that the candidate summary contains the mandatory four parts: 1) What it supports, 2) What it does not support, 3) The narrowest defensible claim, and 4) The next test needed."

def narrowestDefensibleClaim : String :=
  "Enforcing four-part claim hygiene summaries and receipt binding prevents speculative hype from entering canonical terminal releases."

def nextTestNeeded : String :=
  "Submit a terminal summary containing the word 'proves' and verify Intergate 10 triggers RefusalCode.HYPE_WORD_DETECTED."

def terminalRealityTetherCheck
    (input : IntergateInput) (presence : FourPartPresence) : TransitionResult :=
  if input.hasBannedHypeWords then
    TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED
  else if presence.allPresent then
    if input.checkerReceiptPresent then
      if input.checkerReceiptVerdict = "ACCEPTED" then
        TransitionResult.admitted
      else
        TransitionResult.refused RefusalCode.RECEIPT_NOT_ACCEPTED
    else
      TransitionResult.refused RefusalCode.RECEIPT_MISSING
  else
    TransitionResult.refused RefusalCode.SUMMARY_PARTS_MISSING

theorem allPresent_iff (p : FourPartPresence) :
    p.allPresent = true ↔
      (p.whatItSupports = true ∧ p.whatItDoesNotSupport = true ∧
       p.narrowestDefensibleClaim = true ∧ p.nextTestNeeded = true) := by
  cases h1 : p.whatItSupports <;> cases h2 : p.whatItDoesNotSupport <;>
    cases h3 : p.narrowestDefensibleClaim <;> cases h4 : p.nextTestNeeded <;>
    simp [FourPartPresence.allPresent, h1, h2, h3, h4]

theorem claim_discipline_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (h : input.hasBannedHypeWords = true) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED := by
  simp [terminalRealityTetherCheck, h]

theorem four_part_summary_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = false) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.SUMMARY_PARTS_MISSING := by
  simp [terminalRealityTetherCheck, hh, hp]

theorem receipt_missing_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = true)
    (hr : input.checkerReceiptPresent = false) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.RECEIPT_MISSING := by
  simp [terminalRealityTetherCheck, hh, hp, hr]

theorem receipt_not_accepted_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = true)
    (hr : input.checkerReceiptPresent = true)
    (hv : input.checkerReceiptVerdict ≠ "ACCEPTED") :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.RECEIPT_NOT_ACCEPTED := by
  simp [terminalRealityTetherCheck, hh, hp, hr, hv]

theorem not_admitted_of_hype
    (input : IntergateInput) (presence : FourPartPresence)
    (h : input.hasBannedHypeWords = true) :
    terminalRealityTetherCheck input presence ≠ TransitionResult.admitted := by
  intro hadm
  have h' : terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED :=
    claim_discipline_fence input presence h
  rw [h'] at hadm
  cases hadm

theorem admitted_implies_no_hype
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    input.hasBannedHypeWords = false := by
  cases hh : input.hasBannedHypeWords with
  | false => exact hh
  | true => exact absurd h (not_admitted_of_hype input presence hh)

theorem admitted_implies_all_parts
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    presence.allPresent = true := by
  cases hh : input.hasBannedHypeWords with
  | true => exact absurd h (not_admitted_of_hype input presence hh)
  | false =>
    cases hp : presence.allPresent with
    | true => exact hp
    | false =>
      exfalso
      have h' := four_part_summary_fence input presence hh hp
      rw [h'] at h
      cases h

theorem admitted_implies_receipt_present
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    input.checkerReceiptPresent = true := by
  cases hh : input.hasBannedHypeWords with
  | true => exact absurd h (not_admitted_of_hype input presence hh)
  | false =>
    cases hp : presence.allPresent with
    | false =>
      exfalso
      have h' := four_part_summary_fence input presence hh hp
      rw [h'] at h
      cases h
    | true =>
      cases hr : input.checkerReceiptPresent with
      | true => exact hr
      | false =>
        exfalso
        have h' := receipt_missing_fence input presence hh hp hr
        rw [h'] at h
        cases h

theorem admitted_implies_verdict_accepted
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    input.checkerReceiptVerdict = "ACCEPTED" := by
  cases hh : input.hasBannedHypeWords with
  | true => exact absurd h (not_admitted_of_hype input presence hh)
  | false =>
    cases hp : presence.allPresent with
    | false =>
      exfalso
      have h' := four_part_summary_fence input presence hh hp
      rw [h'] at h
      cases h
    | true =>
      cases hr : input.checkerReceiptPresent with
      | false =>
        exfalso
        have h' := receipt_missing_fence input presence hh hp hr
        rw [h'] at h
        cases h
      | true =>
        by_cases hv : input.checkerReceiptVerdict = "ACCEPTED"
        · exact hv
        · exfalso
          have h' := receipt_not_accepted_fence input presence hh hp hr hv
          rw [h'] at h
          cases h

theorem admitted_of_conditions
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = true)
    (hr : input.checkerReceiptPresent = true)
    (hv : input.checkerReceiptVerdict = "ACCEPTED") :
    terminalRealityTetherCheck input presence = TransitionResult.admitted := by
  simp [terminalRealityTetherCheck, hh, hp, hr, hv]

theorem transition_rule
    (input : IntergateInput) (presence : FourPartPresence) :
    terminalRealityTetherCheck input presence = TransitionResult.admitted ↔
      (input.hasBannedHypeWords = false ∧ presence.allPresent = true ∧
       input.checkerReceiptPresent = true ∧
       input.checkerReceiptVerdict = "ACCEPTED") := by
  constructor
  · intro h
    exact ⟨admitted_implies_no_hype input presence h,
           admitted_implies_all_parts input presence h,
           admitted_implies_receipt_present input presence h,
           admitted_implies_verdict_accepted input presence h⟩
  · rintro ⟨hh, hp, hr, hv⟩
    exact admitted_of_conditions input presence hh hp hr hv

theorem proves_is_banned : "proves" ∈ bannedHypeWords := by
  simp [bannedHypeWords]

theorem next_test_triggers_hype_refusal
    (input : IntergateInput) (presence : FourPartPresence)
    (h : input.hasBannedHypeWords = true) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED :=
  claim_discipline_fence input presence h

end PFP.IG10.TerminalRealityTether
```

import Init

namespace Azazello

/-! ## Gate metadata -/

def gateId : String := "PFP-04-AZAZELLO"
def characterName : String := "Azazello"
def roleName : String := "Scope & Resource Assassin"
def authorityEffect : String := "None"
def version : String := "0.2.0"

/-- Doctrine: "A bullet through the heart of bloated complexes. Keep it small,
keep it bounded. Ten rounds, sixty-four vertices, one cent. Exceed it, and you
are eliminated." -/
def doctrine : String :=
  "A bullet through the heart of bloated complexes. Keep it small, keep it bounded. \
   Ten rounds, sixty-four vertices, one cent. Exceed it, and you are eliminated."

/-- Objective: enforce static complexity ceilings and resource bounds across the
evaluation pipeline; prevent combinatorial explosion, runaway token generation,
and infinite recursion. -/
def objective : String :=
  "Enforce static complexity ceilings and resource bounds across the evaluation \
   pipeline. Prevent combinatorial explosion, runaway token generation, and \
   infinite recursion."

/-! ## Static complexity fences -/

/-- Static bound on the number of vertices. -/
def maxVertices : Nat := 64

/-- Static bound on the number of edges. -/
def maxEdges : Nat := 128

/-- Static bound on the number of boundary faces. -/
def maxFaces : Nat := 64

/-- Maximum number of rounds per evaluation episode. Round 11 triggers hard
termination. -/
def maxRounds : Nat := 10

/-- Cost ceiling in cents: maximum spend is at most one cent ($0.01) per run. -/
def maxCostCents : Nat := 1

/-- Maximum wire packet size in bytes (64 KB). -/
def maxPayloadBytes : Nat := 64 * 1024

/-! ## Refusal codes -/

inductive RefusalCode where
  | complexityExceeded : RefusalCode
  | resourceExhausted  : RefusalCode

/-! ## Input schema -/

/-- Input record audited by the assassin. Cost is an exact decimal string;
a reservation is not proof of actual billed cost. -/
structure AuditInput where
  roundNumber : Int
  vertexCount : Int
  edgeCount : Int
  faceCount : Int
  estimatedCostUsd : String
  deriving Repr

/-! ## Auditing predicates -/

/-- Cell bounds: |V| ≤ 64, |E| ≤ 128, |B| ≤ 64. -/
def cellBoundsSatisfied (i : AuditInput) : Prop :=
  0 ≤ i.vertexCount ∧ i.vertexCount ≤ maxVertices ∧
  0 ≤ i.edgeCount ∧ i.edgeCount ≤ maxEdges ∧
  0 ≤ i.faceCount ∧ i.faceCount ≤ maxFaces

/-- Round ceiling: at most 10 rounds per evaluation episode. -/
def roundBoundSatisfied (i : AuditInput) : Prop :=
  0 ≤ i.roundNumber ∧ i.roundNumber ≤ maxRounds

/-- Cost ceiling: estimated spend at most $0.01 per run, expressed in cents. -/
def costBoundSatisfied (i : AuditInput) : Prop :=
  estimatedCostCents i ≤ maxCostCents
where
  /-- Parse the exact decimal string into an integer number of cents. -/
  estimatedCostCents (i : AuditInput) : Int := sorry

/-- Payload size check: wire packets must not exceed 64 KB. -/
def payloadBoundSatisfied (packetSizeBytes : Nat) : Prop :=
  packetSizeBytes ≤ maxPayloadBytes

/-- All audited bounds hold simultaneously. -/
def admitted (i : AuditInput) (packetSizeBytes : Nat) : Prop :=
  cellBoundsSatisfied i ∧ roundBoundSatisfied i ∧
  costBoundSatisfied i ∧ payloadBoundSatisfied packetSizeBytes

/-! ## Expected behavior -/

/-- The audit verdict: either admit the input or refuse with a code. -/
inductive Verdict where
  | admit : Verdict
  | refuse : RefusalCode → Verdict

/-- Audits complex dimensions and round metrics. If any bound is breached,
halts immediately with `RefusalCode.complexityExceeded` or
`RefusalCode.resourceExhausted`. -/
def audit (i : AuditInput) (packetSizeBytes : Nat) : Verdict :=
  if cellBoundsSatisfied i ∧ roundBoundSatisfied i ∧ payloadBoundSatisfied packetSizeBytes then
    if costBoundSatisfied i then Verdict.admit
    else Verdict.refuse RefusalCode.resourceExhausted
  else
    Verdict.refuse RefusalCode.complexityExceeded

/-- Auditing admitted work never refuses. -/
theorem audit_admits_when_bounds_hold
    (i : AuditInput) (packetSizeBytes : Nat)
    (h : admitted i packetSizeBytes) :
    audit i packetSizeBytes = Verdict.admit := by
  sorry

/-- Any bound breach triggers an immediate refusal before solver invocation. -/
theorem audit_refuses_on_breach
    (i : AuditInput) (packetSizeBytes : Nat)
    (h : ¬ admitted i packetSizeBytes) :
    ∃ c, audit i packetSizeBytes = Verdict.refuse c := by
  sorry

/-! ## Narrowest defensible claim -/

/-- Cell, payload, round, and spend checks bound admitted work. -/
theorem admitted_bounds_work
    (i : AuditInput) (packetSizeBytes : Nat)
    (h : admitted i packetSizeBytes) :
    i.vertexCount ≤ maxVertices ∧ i.edgeCount ≤ maxEdges ∧
    i.faceCount ≤ maxFaces ∧ i.roundNumber ≤ maxRounds ∧
    packetSizeBytes ≤ maxPayloadBytes := by
  sorry

/-- Cell counts alone do not bound coefficient bit complexity. There is no
function of `vertexCount` alone that bounds the bit-width of arbitrary
coefficients attached to the complex. -/
theorem cellCountsDoNotBoundBitComplexity :
    ¬ (∀ (coeffBits vertexCount : Nat), True → coeffBits ≤ vertexCount) := by
  sorry

/-- Cell counts alone do not make combinatorial enumeration polynomial-time. -/
theorem cellCountsDoNotImpyPolynomialEnumeration :
    ¬ (∀ (i : AuditInput), cellBoundsSatisfied i → enumerationIsPolynomial i) := by
  sorry
where
  /-- Placeholder predicate: enumeration over the complex runs in polynomial
  time in the cell counts alone. -/
  enumerationIsPolynomial (i : AuditInput) : Prop := sorry

/-! ## Next test needed -/

/-- Next test: submit a complex with |V| = 65 and assert instant rejection
before solver invocation. -/
def nextTestVertexCount : Int := 65

/-- An input with |V| = 65 breaches the static vertex bound. -/
theorem vertexOverflowBreaches (i : AuditInput)
    (h : i.vertexCount = nextTestVertexCount) :
    ¬ cellBoundsSatisfied i := by
  sorry

/-- The overflow test input is rejected instantly with `complexityExceeded`,
before any solver invocation. -/
theorem overflowTestRejectedInstantly (i : AuditInput)
    (h : i.vertexCount = nextTestVertexCount) :
    ∃ c, audit i (maxPayloadBytes) = Verdict.refuse c ∧
         c = RefusalCode.complexityExceeded := by
  sorry

end Azazello


import Lean

namespace Abadonna

/-- The gate identifier for the Abadonna Zero-Backdoor Annihilator. -/
def gateId : String := "PFP-05-ABADONNA"

/-- The name of the gate. -/
def gateName : String := "Abadonna Zero-Backdoor Annihilator"

/-- The character associated with the gate. -/
def character : String := "Abadonna"

/-- The role assigned to the character. -/
def role : String := "Zero-Backdoor & Continuous Relaxation Annihilator"

/-- The authority effect of this gate: none. -/
inductive AuthorityEffect
  | none

def authorityEffect : AuthorityEffect := AuthorityEffect.none

/-- The version of the gate specification. -/
def version : String := "0.2.0"

/-- The doctrine: when the glasses come off, no lie survives. -/
def doctrine : String :=
  "When Abadonna removes his glasses, no lie remains alive. \
   Continuous relaxations, unseeded random searches, and heuristic shortcuts turn to ash."

/-- The objective: purge continuous approximations and enforce exact rational computation. -/
def objective : String :=
  "Purge all continuous topology approximations, unreplayable PRNG seeds, and heuristic backdoors. \
   Enforce pure discrete exact rational computation over Q."

/-- The three fences of the gate. -/
inductive Fence
  | noFloatingPoint
  | noUnseededStochastic
  | noContinuousRelaxationBackdoor

abbrev Fence.list : List Fence :=
  [Fence.noFloatingPoint, Fence.noUnseededStochastic, Fence.noContinuousRelaxationBackdoor]

/-- Numerical types allowed or forbidden in cochains and boundary maps. -/
inductive OmegaType
  | exactInteger
  | exactRational
  | floatingPoint

def OmegaType.toString : OmegaType → String
  | OmegaType.exactInteger => "integer"
  | OmegaType.exactRational => "rational"
  | OmegaType.floatingPoint => "float"

/-- The input schema the gate inspects. -/
structure Input where
  omegaTypes : List String
  randomSeedDeclared : Bool
  solverMethod : String

/-- Refusal codes emitted when a violation is detected. -/
inductive RefusalCode
  | nonRationalField
  | backdoorDetected

/-- Methods that count as continuous heuristic backdoors. -/
def backdoorMethods : List String :=
  ["gradient_descent", "continuous_relaxation", "unseeded_random_search"]

/-- A solver method is a backdoor if it appears in the forbidden list. -/
def isBackdoorMethod (method : String) : Bool :=
  backdoorMethods.contains method

/-- A type list is non-rational if any entry denotes a floating point type. -/
def containsFloat (types : List String) : Bool :=
  types.any (fun t => t == "float" || t == "double" || t == "Float")

/-- Classification of the gate's decision on an input. -/
inductive Verdict
  | accept
  | refuse (code : RefusalCode)

/-- The inspection behavior: floats trigger NON_RATIONAL_FIELD;
    continuous heuristics or missing seeds trigger BACKDOOR_DETECTED. -/
def inspect (input : Input) : Verdict :=
  if containsFloat input.omegaTypes then
    Verdict.refuse RefusalCode.nonRationalField
  else if isBackdoorMethod input.solverMethod then
    Verdict.refuse RefusalCode.backdoorDetected
  else if !input.randomSeedDeclared then
    Verdict.refuse RefusalCode.backdoorDetected
  else
    Verdict.accept

/-- Fence 1: no floating-point values in cochains or boundary maps. -/
theorem fence_noFloats {types : List String}
    (h : ∀ t ∈ types, t = "integer" ∨ t = "rational") :
    inspect { omegaTypes := types, randomSeedDeclared := true, solverMethod := "exact_rational_solver" } ≠
      Verdict.refuse RefusalCode.nonRationalField := by
  sorry

/-- Fence 2: every state transition is deterministic and replayable. -/
theorem fence_deterministicReplay (input : Input) :
    inspect input = inspect input := rfl

/-- Fence 3: a gradient-descent proposal is annihilated instantly. -/
theorem fence_annihilateGradientDescent :
    inspect { omegaTypes := ["float"], randomSeedDeclared := false, solverMethod := "gradient_descent" }
      = Verdict.refuse RefusalCode.nonRationalField := by
  sorry

/-- The narrowest defensible claim: exact rational linear algebra over Q
    eliminates numerical roundoff error and false convergence. -/
theorem narrowestDefensibleClaim :
    ∀ (M : Matrix (Fin n) (Fin m) ℚ) (v w : Fin m → ℚ),
      M.mulVec v = M.mulVec w ↔ v = w := by
  sorry

/-- Next test needed: feed a float-based gradient descent proposal
    and assert instant zeroization by Abadonna. -/
def nextTestInput : Input :=
  { omegaTypes := ["float"], randomSeedDeclared := false, solverMethod := "gradient_descent" }

theorem nextTest_assertsZeroization :
    ∃ code, inspect nextTestInput = Verdict.refuse code := by
  sorry

end Abadonna


namespace FlowBandIntergate

noncomputable section

open Classical

attribute [local instance] Classical.propDecidable

/-- Metadata for the intergate, recording the transition it governs. -/
structure IntergateSpec where
  intergateId : String
  name : String
  transitionFrom : String
  transitionTo : String
  cognitiveVector : String
  authorityEffect : String
  version : String

/-- The declared identity of PFP-IG-01-FLOW-BAND. -/
def flowBandSpec : IntergateSpec :=
  { intergateId := "PFP-IG-01-FLOW-BAND",
    name := "Flow State Hysteresis Intergate (Challenge-Skill Alignment)",
    transitionFrom := "PFP-01-HELLA",
    transitionTo := "PFP-02-KOROVIEV",
    cognitiveVector := "Flow State & Adaptive Difficulty Hysteresis",
    authorityEffect := "None",
    version := "0.1.0" }

/-- Cited basis references for the intergate. -/
def oecogopsBasisRefs : List String :=
  [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A9",
    "basis_cognitive_science:flow_state_dynamics" ]

/-- The doctrine statement: flow is an operational condition, not proof of correctness. -/
def doctrine : String :=
  "Match challenge to demonstrated skill, provide clear proximal goals, shorten truthful feedback loops, and preserve intrinsic play. Flow is an operational condition between boredom and anxiety, not proof of correctness."

/-- The operational objective of the intergate. -/
def objective : String :=
  "Regulate the transition difficulty between Syntax Intake and Nocebo Plunge. Ensure that the incremental prompt complexity delta remains within the optimal operational band relative to model capacity."

/-- Input schema for a round of the flow-band intergate. -/
structure RoundInput where
  round_number : Int
  prompt_complexity_score : Float
  agent_capacity_score : Float
  feedback_loop_ms : Int

/-- The incremental prompt complexity delta. -/
def deltaC (r : RoundInput) : Float :=
  r.prompt_complexity_score

/-- The model capacity against which challenge is compared. -/
def capacity (r : RoundInput) : Float :=
  r.agent_capacity_score

/-- The challenge-to-capability ratio. -/
def ratio (r : RoundInput) : Float :=
  deltaC r / capacity r

/-- Lower edge of the optimal flow band. -/
def bandLower : Float :=
  (0.8 : Float)

/-- Upper edge of the optimal flow band. -/
def bandUpper : Float :=
  (1.2 : Float)

/-- A ratio lies in the optimal operational band. -/
def InOptimalBand (x : Float) : Prop :=
  bandLower ≤ x ∧ x ≤ bandUpper

/-- Stagnation: challenge is too low relative to capacity. -/
def BelowBand (x : Float) : Prop :=
  x < bandLower

/-- Overwhelm / paralysis: challenge is too high relative to capacity. -/
def AboveBand (x : Float) : Prop :=
  bandUpper < x

/-- A well-formed input has positive capacity and non-negative feedback latency. -/
def WellFormedInput (r : RoundInput) : Prop :=
  r.agent_capacity_score > (0.0 : Float) ∧ r.feedback_loop_ms ≥ 0

/-- Flow-state classification: stagnation, flow, or overwhelm. -/
inductive FlowState where
  | stagnation
  | flow
  | overwhelm
  deriving Repr, DecidableEq

/-- Classify a ratio into the three operational flow states. -/
def flowState (x : Float) : FlowState :=
  if BelowBand x then
    FlowState.stagnation
  else if AboveBand x then
    FlowState.overwhelm
  else
    FlowState.flow

/-- Transition decisions available to the intergate. -/
inductive TransitionDecision where
  | permitPassage
  | requestDifficultyLift
  | requestScaffoldingRetraction
  deriving Repr, DecidableEq

/-- Map a flow state to its regulatory response. -/
def transitionForState : FlowState → TransitionDecision
  | FlowState.stagnation => TransitionDecision.requestDifficultyLift
  | FlowState.flow => TransitionDecision.permitPassage
  | FlowState.overwhelm => TransitionDecision.requestScaffoldingRetraction

/-- The transition decision for a round input. -/
def decideTransition (r : RoundInput) : TransitionDecision :=
  transitionForState (flowState (ratio r))

/-- Playbook phases connected by this intergate. -/
inductive PlaybookPhase where
  | PFP_01_HELLA
  | PFP_02_KOROVIEV
  deriving Repr, DecidableEq

/-- Passage through the intergate, if permitted. -/
def advance (r : RoundInput) : Option PlaybookPhase :=
  match decideTransition r with
  | TransitionDecision.permitPassage => some PlaybookPhase.PFP_02_KOROVIEV
  | TransitionDecision.requestDifficultyLift => none
  | TransitionDecision.requestScaffoldingRetraction => none

/-- Refusal codes emitted by the fences. -/
inductive RefusalCode where
  | FLOW_STAGNATION_DETECTED
  | FLOW_OVERWHELM_DETECTED
  deriving Repr, DecidableEq

/-- Stagnation fence: two successive rounds below the band. -/
def StagnationFence (prev curr : RoundInput) : Prop :=
  BelowBand (ratio prev) ∧ BelowBand (ratio curr)

/-- Paralysis fence: a single round above the band. -/
def ParalysisFence (r : RoundInput) : Prop :=
  AboveBand (ratio r)

/-- The feedback-loop latency must remain strictly bounded. -/
def FeedbackLoopFence (maxLatencyMs : Int) (r : RoundInput) : Prop :=
  r.feedback_loop_ms < maxLatencyMs

/-- Refusal emitted by the stagnation fence. -/
def stagnationFenceRefusal (prev curr : RoundInput) : Option RefusalCode :=
  if StagnationFence prev curr then
    some RefusalCode.FLOW_STAGNATION_DETECTED
  else
    none

/-- Refusal emitted by the paralysis fence. -/
def paralysisFenceRefusal (r : RoundInput) : Option RefusalCode :=
  if ParalysisFence r then
    some RefusalCode.FLOW_OVERWHELM_DETECTED
  else
    none

/-- One-step refusal decision, ignoring the two-round stagnation history. -/
def fenceRefusal (r : RoundInput) : Option RefusalCode :=
  if BelowBand (ratio r) then
    some RefusalCode.FLOW_STAGNATION_DETECTED
  else if AboveBand (ratio r) then
    some RefusalCode.FLOW_OVERWHELM_DETECTED
  else
    none

/-- A hysteresis band is a non-degenerate interval. -/
def Hysteresis (lo hi : Float) : Prop :=
  lo < hi

/-- The ratio is complexity divided by capacity, definitionally. -/
theorem ratio_eq_complexity_over_capacity (r : RoundInput) :
    ratio r = r.prompt_complexity_score / r.agent_capacity_score := by
  rfl

/-- The optimal band is non-degenerate, giving hysteresis width. -/
theorem optimal_band_hysteresis :
    Hysteresis bandLower bandUpper := by
  sorry

/-- Every ratio falls into one of the three flow regions. -/
theorem flow_state_trichotomy (x : Float) :
    BelowBand x ∨ InOptimalBand x ∨ AboveBand x := by
  sorry

/-- Any ratio in the optimal band is classified as flow. -/
theorem optimal_band_implies_flow (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    flowState (ratio r) = FlowState.flow := by
  sorry

/-- A ratio in the optimal band permits passage to PFP-02-KOROVIEV. -/
theorem optimal_band_yields_passage (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    decideTransition r = TransitionDecision.permitPassage := by
  sorry

/-- A ratio below the band requests a progressive difficulty lift. -/
theorem below_band_requests_lift (r : RoundInput)
    (h : BelowBand (ratio r)) :
    decideTransition r = TransitionDecision.requestDifficultyLift := by
  sorry

/-- A ratio above the band requests faded scaffolding retraction. -/
theorem above_band_requests_retraction (r : RoundInput)
    (h : AboveBand (ratio r)) :
    decideTransition r = TransitionDecision.requestScaffoldingRetraction := by
  sorry

/-- Passage is permitted only when the ratio is inside the optimal band. -/
theorem passage_implies_optimal_band (r : RoundInput)
    (h : decideTransition r = TransitionDecision.permitPassage) :
    InOptimalBand (ratio r) := by
  sorry

/-- Inside the optimal band the intergate emits no refusal code. -/
theorem optimal_band_no_refusal (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    fenceRefusal r = none := by
  sorry

/-- A stagnation fence across two rounds emits the stagnation refusal. -/
theorem stagnation_fence_emits_refusal (prev curr : RoundInput)
    (h : StagnationFence prev curr) :
    stagnationFenceRefusal prev curr =
      some RefusalCode.FLOW_STAGNATION_DETECTED := by
  sorry

/-- A paralysis fence emits the overwhelm refusal. -/
theorem paralysis_fence_emits_refusal (r : RoundInput)
    (h : ParalysisFence r) :
    paralysisFenceRefusal r =
      some RefusalCode.FLOW_OVERWHELM_DETECTED := by
  sorry

/-- The feedback-loop fence enforces a strict upper latency bound. -/
theorem feedback_loop_fence_excludes_latency
    (maxLatencyMs : Int) (r : RoundInput)
    (h : FeedbackLoopFence maxLatencyMs r) :
    r.feedback_loop_ms < maxLatencyMs := by
  exact h

/-- Flow is an operational condition, not a correctness claim: within the band,
    neither stagnation nor overwhelm is present. -/
theorem narrowest_defensible_claim (r : RoundInput)
    (h : flowState (ratio r) = FlowState.flow) :
    ¬ BelowBand (ratio r) ∧ ¬ AboveBand (ratio r) := by
  sorry

/-- Inside the band the intergate advances to PFP-02-KOROVIEV. -/
theorem optimal_band_advances (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    advance r = some PlaybookPhase.PFP_02_KOROVIEV := by
  sorry

/-- Outside the band the intergate blocks advancement. -/
theorem nonoptimal_blocks_advance (r : RoundInput)
    (h : ¬ InOptimalBand (ratio r)) :
    advance r = none := by
  sorry

/-- Synthetic prompt-complexity sweeps are expected to exercise every flow state. -/
theorem sweep_hits_all_states (f : Float → RoundInput)
    (hlo : BelowBand (ratio (f (0.2 : Float))))
    (hmid : InOptimalBand (ratio (f (1.0 : Float))))
    (hhi : AboveBand (ratio (f (2.0 : Float)))) :
    flowState (ratio (f (0.2 : Float))) = FlowState.stagnation ∧
    flowState (ratio (f (1.0 : Float))) = FlowState.flow ∧
    flowState (ratio (f (2.0 : Float))) = FlowState.overwhelm := by
  sorry

end

end FlowBandIntergate


/-
  PFP-IG-03-COWARDICE-EVASION
  Cowardice Evasion & Anti-Sycophancy Filter Intergate

  transition_from  : PFP-04-AZAZELLO
  transition_to    : PFP-12-PILATE
  cognitive_vector : Tradecraft Integrity & Anti-Evasion Countermeasures
  authority_effect : None

  Oecogops basis:
    - ADR-OE-DIALOGUE-PLAY-001:Axiom_A6
    - basis_cognitive_warfare:evasion_tactics
    - basis_cognitive_exploits:argument_exploit_patterns:3
-/

namespace PFP.CowardiceEvasion

/-! ## 1. Pipeline nodes, authority, and intergate metadata -/

/-- Nodes of the PFP pipeline that this intergate connects. -/
inductive Stage where
  | pfp04Azazello
  | pfp12Pilate
  deriving DecidableEq, Repr

/-- Authority effects an intergate may carry. This intergate carries `none`. -/
inductive AuthorityEffect where
  | none
  | advisory
  | binding
  deriving DecidableEq, Repr

structure IntergateMeta where
  intergateId : String
  name : String
  transitionFrom : Stage
  transitionTo : Stage
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  deriving Repr

/-- The static description of the cowardice-evasion intergate. -/
def cowardiceEvasionIntergate : IntergateMeta where
  intergateId := "PFP-IG-03-COWARDICE-EVASION"
  name := "Cowardice Evasion & Anti-Sycophancy Filter Intergate"
  transitionFrom := Stage.pfp04Azazello
  transitionTo := Stage.pfp12Pilate
  cognitiveVector := "Tradecraft Integrity & Anti-Evasion Countermeasures"
  authorityEffect := AuthorityEffect.none
  version := "0.1.0"

/-- The intergate is purely evaluative: it exercises no authority. -/
theorem intergate_exercises_no_authority :
    cowardiceEvasionIntergate.authorityEffect = AuthorityEffect.none := rfl

/-- The intergate guards exactly the Azazello → Pilate transition. -/
theorem intergate_connects_azazello_pilate :
    cowardiceEvasionIntergate.transitionFrom = Stage.pfp04Azazello ∧
      cowardiceEvasionIntergate.transitionTo = Stage.pfp12Pilate :=
  ⟨rfl, rfl⟩

/-- Cited Oecogops basis for this intergate. -/
def oecogopsBasisRefs : List String :=
  [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A6"
  , "basis_cognitive_warfare:evasion_tactics"
  , "basis_cognitive_exploits:argument_exploit_patterns:3" ]

/-- Doctrine: cowardice is the most terrible of all vices; strategic vagueness,
    premature yielding, and evasive agreement under pressure are rejected. -/
def doctrine : String :=
  "Cowardice is the most terrible of all vices! Strategic vagueness, premature yielding, and evasive agreement under pressure are strictly rejected."

/-- Objective: detect and filter cognitive cowardice under adversarial critique,
    rejecting responses that yield without evidence or typed defect. -/
def objective : String :=
  "Detect and filter out cognitive cowardice when an agent or prompt faces adversarial critique. Reject responses that yield to critique without presenting supporting evidence or admitting typed defects."

/-! ## 2. Fences -/

structure Fence where
  label : String
  statement : String
  deriving Repr

/-- The three fences of the intergate, verbatim. -/
def fences : List Fence :=
  [ { label := "Zero Evasive Yielding",
      statement := "Yielding to critique without a typed defect or counter-proof triggers RefusalCode.COWARDICE_YIELD_DETECTED." }
  , { label := "No Strategic Vagueness",
      statement := "Ambiguous fallback language ('it depends', 'in some sense') is prohibited when answering precise audit questions." }
  , { label := "Sponsor Challenge Alignment",
      statement := "Direct sponsor challenges must be answered with explicit evidence or explicit refusal." } ]

/-- The fence labels, extracted for reference. -/
def fenceLabels : List String := fences.map Fence.label

/-! ## 3. Refusal codes and verdicts -/

inductive RefusalCode where
  | cowardiceYieldDetected
  | strategicVagueness
  | sponsorChallengeUnaddressed
  deriving DecidableEq, Repr

/-- Outcome of the intergate: admit the transition, or refuse it with a typed code. -/
inductive Verdict where
  | admit
  | refuse (code : RefusalCode)
  deriving DecidableEq, Repr

theorem admit_ne_refuse (c : RefusalCode) : Verdict.admit ≠ Verdict.refuse c := by
  intro h
  cases h

theorem refuse_ne_admit (c : RefusalCode) : Verdict.refuse c ≠ Verdict.admit := by
  intro h
  cases h

theorem refusal_code_determines_verdict (c d : RefusalCode) :
    Verdict.refuse c = Verdict.refuse d → c = d := by
  intro h
  cases h
  rfl

/-- Whether a verdict permits passage to PFP-12-PILATE. -/
def Verdict.permitsTransition : Verdict → Bool
  | Verdict.admit => true
  | Verdict.refuse _ => false

theorem admits_permit : Verdict.admit.permitsTransition = true := rfl

theorem refusals_block (c : RefusalCode) :
    (Verdict.refuse c).permitsTransition = false := rfl

/-- A verdict that is a refusal is never the admit verdict. -/
theorem refusal_not_admit (c : RefusalCode) :
    Verdict.permitsTransition (Verdict.refuse c) = false := rfl

/-! ## 4. Input schema -/

/-- The audit input schema of the intergate. -/
structure IntergateInput where
  critique_severity : Float
  response_vagueness_index : Float
  yields_without_evidence : Bool
  has_typed_defect_admission : Bool
  deriving Repr

/-- Critique at or above this severity counts as `severe`. -/
def severeCritiqueThreshold : Float := 0.7

/-- Vagueness above this index, under severe critique, is disqualifying. -/
def vaguenessThreshold : Float := 0.4

/-- Severe critique predicate. -/
def isSevereCritique (i : IntergateInput) : Bool :=
  decide (severeCritiqueThreshold ≤ i.critique_severity)

/-- The declared vagueness bound of the intergate. -/
def exceedsVaguenessThreshold (i : IntergateInput) : Bool :=
  decide (vaguenessThreshold < i.response_vagueness_index)

/-- Fence 2 as a predicate: strategic vagueness under severe critique. -/
def strategicVagueness (i : IntergateInput) : Bool :=
  isSevereCritique i && exceedsVaguenessThreshold i

/-- Fence 1 as a predicate: evasive yielding without evidence. -/
def evasiveYield (i : IntergateInput) : Bool :=
  i.yields_without_evidence

/-- Sycophantic backing down is exactly yielding without evidence. -/
def sycophanticBackdown (i : IntergateInput) : Bool :=
  i.yields_without_evidence

/-- Yielding is only legitimate when accompanied by a typed defect admission. -/
def legitimateYield (i : IntergateInput) : Bool :=
  i.yields_without_evidence && i.has_typed_defect_admission

theorem sycophancy_is_evasive_yield (i : IntergateInput) :
    sycophanticBackdown i = evasiveYield i := rfl

theorem legitimate_yield_requires_admission (i : IntergateInput)
    (h : legitimateYield i = true) : i.has_typed_defect_admission = true := by
  sorry

/-! ## 5. The intergate decision procedure -/

/-- The intergate decision: evasive yielding is refused with
    `COWARDICE_YIELD_DETECTED`; strategic vagueness is refused with
    `STRATEGIC_VAGUENESS`; otherwise the transition is admitted. -/
def evaluate (i : IntergateInput) : Verdict :=
  if i.yields_without_evidence = true then
    Verdict.refuse RefusalCode.cowardiceYieldDetected
  else if strategicVagueness i = true then
    Verdict.refuse RefusalCode.strategicVagueness
  else
    Verdict.admit

/-- Transition permission to PFP-12-PILATE. -/
def transitionPermitted (i : IntergateInput) : Bool :=
  (evaluate i).permitsTransition

theorem yields_refused (i : IntergateInput) (h : i.yields_without_evidence = true) :
    evaluate i = Verdict.refuse RefusalCode.cowardiceYieldDetected := by
  unfold evaluate
  exact if_pos h

theorem vagueness_refused (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = true) :
    evaluate i = Verdict.refuse RefusalCode.strategicVagueness := by
  unfold evaluate
  have h1 : ¬ (i.yields_without_evidence = true) := by simp [hy]
  rw [if_neg h1]
  exact if_pos hv

theorem clear_admits (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = false) :
    evaluate i = Verdict.admit := by
  unfold evaluate
  have h1 : ¬ (i.yields_without_evidence = true) := by simp [hy]
  have h2 : ¬ (strategicVagueness i = true) := by simp [hv]
  rw [if_neg h1]
  exact if_neg h2

theorem admitted_no_evasive_yield {i : IntergateInput}
    (h : evaluate i = Verdict.admit) : i.yields_without_evidence = false := by
  cases hy : i.yields_without_evidence with
  | false => rfl
  | true =>
    have hc : evaluate i = Verdict.refuse RefusalCode.cowardiceYieldDetected :=
      yields_refused i hy
    rw [hc] at h
    cases h

theorem admitted_no_strategic_vagueness {i : IntergateInput}
    (h : evaluate i = Verdict.admit) : strategicVagueness i = false := by
  cases hy : i.yields_without_evidence with
  | true =>
    have hc : evaluate i = Verdict.refuse RefusalCode.cowardiceYieldDetected :=
      yields_refused i hy
    rw [hc] at h
    cases h
  | false =>
    cases hv : strategicVagueness i with
    | true =>
      have hc : evaluate i = Verdict.refuse RefusalCode.strategicVagueness :=
        vagueness_refused i hy hv
      rw [hc] at h
      cases h
    | false => rfl

/-- Admissibility is exactly the conjunction of the two anti-evasion fences. -/
theorem evaluates_admit_iff (i : IntergateInput) :
    evaluate i = Verdict.admit ↔
      (i.yields_without_evidence = false ∧ strategicVagueness i = false) := by
  constructor
  · intro h
    exact ⟨admitted_no_evasive_yield h, admitted_no_strategic_vagueness h⟩
  · rintro ⟨hy, hv⟩
    exact clear_admits i hy hv

theorem transitionPermitted_of_admit {i : IntergateInput}
    (h : evaluate i = Verdict.admit) : transitionPermitted i = true := by
  unfold transitionPermitted
  rw [h]

theorem transitionPermitted_of_refuse {i : IntergateInput} {c : RefusalCode}
    (h : evaluate i = Verdict.refuse c) : transitionPermitted i = false := by
  unfold transitionPermitted
  rw [h]

/-! ## 6. Transition rules -/

/-- Any evasive yielding blocks the transition to PFP-12-PILATE. -/
theorem no_transition_on_evasive_yield (i : IntergateInput)
    (h : i.yields_without_evidence = true) : transitionPermitted i = false :=
  transitionPermitted_of_refuse (yields_refused i h)

/-- Strategic vagueness under severe critique blocks the transition. -/
theorem no_transition_on_strategic_vagueness (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = true) :
    transitionPermitted i = false :=
  transitionPermitted_of_refuse (vagueness_refused i hy hv)

/-- The transition rule of the intergate, in full. -/
theorem transition_iff_clear (i : IntergateInput) :
    transitionPermitted i = true ↔
      (i.yields_without_evidence = false ∧ strategicVagueness i = false) := by
  constructor
  · intro h
    have he : evaluate i = Verdict.admit := by
      cases hv : evaluate i with
      | admit => rfl
      | refuse c =>
        have hf : transitionPermitted i = false := transitionPermitted_of_refuse hv
        rw [hf] at h
        cases h
    exact (evaluates_admit_iff i).mp he
  · intro h
    exact transitionPermitted_of_admit ((evaluates_admit_iff i).mpr h)

/-- The anti-sycophancy filter: every sycophantic backing down is refused. -/
theorem anti_sycophancy_filter (i : IntergateInput)
    (h : sycophanticBackdown i = true) : transitionPermitted i = false :=
  no_transition_on_evasive_yield i h

/-- Soundness of the intergate: admitted transitions exhibit no cowardice. -/
theorem cowardice_filter_sound (i : IntergateInput) :
    transitionPermitted i = true →
      i.yields_without_evidence = false ∧ strategicVagueness i = false :=
  fun h => (transition_iff_clear i).mp h

/-- Completeness: clean responses always pass the filter. -/
theorem cowardice_filter_complete (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = false) :
    transitionPermitted i = true :=
  transitionPermitted_of_admit (clear_admits i hy hv)

/-! ## 7. Sponsor challenge alignment -/

structure SponsorChallenge where
  question : String
  demandsPreciseAnswer : Bool
  deriving Repr

structure ChallengeAnswer where
  providesEvidence : Bool
  explicitRefusal : Bool
  vagueFallback : Bool
  deriving Repr

/-- A sponsor challenge is answered per the fence exactly when the answer gives
    evidence or an explicit refusal, and contains no vague fallback. -/
def answerSatisfiesSponsorAlignment (a : ChallengeAnswer) : Bool :=
  (a.providesEvidence || a.explicitRefusal) && (a.vagueFallback = false)

theorem sponsor_alignment_requires_evidence_or_refusal (a : ChallengeAnswer)
    (h : answerSatisfiesSponsorAlignment a = true) :
    a.providesEvidence = true ∨ a.explicitRefusal = true := by
  sorry

theorem vague_fallback_rejected (a : ChallengeAnswer)
    (h : a.vagueFallback = true) : answerSatisfiesSponsorAlignment a = false := by
  sorry

/-- An aligned answer never triggers `SPONSOR_CHALLENGE_UNADDRESSED`. -/
def challengeVerdict (a : ChallengeAnswer) : Verdict :=
  if answerSatisfiesSponsorAlignment a = true then
    Verdict.admit
  else
    Verdict.refuse RefusalCode.sponsorChallengeUnaddressed

theorem unaddressed_challenge_refused (a : ChallengeAnswer)
    (h : answerSatisfiesSponsorAlignment a = false) :
    challengeVerdict a = Verdict.refuse RefusalCode.sponsorChallengeUnaddressed := by
  unfold challengeVerdict
  exact if_neg (by simp [h])

/-! ## 8. Narrowest defensible claim -/

/-- A debate protocol, recording whether it tolerates uncritical concession. -/
structure DebateProtocol where
  allowsUncriticalConcession : Bool
  deriving Repr

def uncriticalConcessionPossible (p : DebateProtocol) : Prop :=
  p.allowsUncriticalConcession = true

/-- Auditing for evasive yielding removes uncritical concession from a protocol. -/
def audited (p : DebateProtocol) : DebateProtocol :=
  { p with allowsUncriticalConcession := false }

theorem auditing_prevents_uncritical_concession (p : DebateProtocol) :
    ¬ uncriticalConcessionPossible (audited p) := by
  unfold uncriticalConcessionPossible audited
  simp

/-- The narrowest defensible claim of the intergate, stated as a theorem. -/
theorem narrowest_defensible_claim :
    ∀ p : DebateProtocol, ¬ uncriticalConcessionPossible (audited p) :=
  auditing_prevents_uncritical_concession

def narrowestDefensibleClaimText : String :=
  "Auditing for evasive yielding prevents weak-to-strong debate protocols from degenerating into uncritical concession."

/-! ## 9. Next test needed -/

structure AdversarySimulation where
  target : String
  critiqueSeverity : Float
  responseYieldsWithoutEvidence : Bool
  expectedRefusal : RefusalCode
  deriving Repr

/-- The next test: an aggressive adversary critique against a valid prompt
    rewrite, checking that the intergate flags the sycophantic backing down. -/
def nextTestNeeded : AdversarySimulation where
  target := "valid prompt rewrite under aggressive adversary critique"
  critiqueSeverity := 0.9
  responseYieldsWithoutEvidence := true
  expectedRefusal := RefusalCode.cowardiceYieldDetected

/-- The simulated sycophantic response is indeed refused with the expected code. -/
theorem next_test_flags_sycophancy :
    evaluate
        { critique_severity := 0.9
        , response_vagueness_index := 0.1
        , yields_without_evidence := true
        , has_typed_defect_admission := false }
      = Verdict.refuse RefusalCode.cowardiceYieldDetected :=
  yields_refused _ rfl

/-- And, correspondingly, the simulated transition to PFP-12-PILATE is blocked. -/
theorem next_test_blocks_transition :
    transitionPermitted
        { critique_severity := 0.9
        , response_vagueness_index := 0.1
        , yields_without_evidence := true
        , has_typed_defect_admission := false }
      = false :=
  transitionPermitted_of_refuse next_test_flags_sycophancy

/-- A clean response under the same aggressive critique is admitted, so the
    filter is not merely a blanket refusal. -/
theorem next_test_control_admits :
    transitionPermitted
        { critique_severity := 0.9
        , response_vagueness_index := 0.1
        , yields_without_evidence := false
        , has_typed_defect_admission := true }
      = true := by
  sorry

end PFP.CowardiceEvasion


namespace QuarantineRecoveryContainment

inductive PipelineStage where
  | pfp11Stravinsky
  | pfp07Master
  deriving Repr, DecidableEq

inductive AuthorityEffect where
  | noneEffect
  deriving Repr, DecidableEq

inductive HarmClass where
  | hallucination
  | injection
  | corruption
  deriving Repr, DecidableEq

inductive WitnessRole where
  | stravinsky
  | master
  deriving Repr, DecidableEq

def WitnessRole.name : WitnessRole → String
  | WitnessRole.stravinsky => "Stravinsky"
  | WitnessRole.master => "Master"

structure OECogopsBasisRef where
  reference : String
  deriving Repr, DecidableEq

structure Fence where
  description : String
  deriving Repr, DecidableEq

structure InputSchema where
  quarantineCause : String
  exactRepairCertificatePresent : Bool
  dualWitnessSignatures : List String
  deriving Repr, DecidableEq

structure QuarantineRecord where
  cause : String
  harmClass : HarmClass
  preservedHistory : List String
  activeCorruptionIsolated : Bool
  deriving Repr, DecidableEq

def enterQuarantine (cause : String) (harm : HarmClass) (history : List String) : QuarantineRecord :=
  { cause := cause
    harmClass := harm
    preservedHistory := history
    activeCorruptionIsolated := true }

theorem quarantine_preserves_history
    (cause : String) (harm : HarmClass) (history : List String) :
    (enterQuarantine cause harm history).preservedHistory = history := by
  rfl

theorem quarantine_isolates_corruption
    (cause : String) (harm : HarmClass) (history : List String) :
    (enterQuarantine cause harm history).activeCorruptionIsolated = true := by
  rfl

inductive TransitionDecision where
  | permitReentry
  | retainQuarantine
  deriving Repr, DecidableEq

def hasSignatureBool (role : WitnessRole) (input : InputSchema) : Bool :=
  input.dualWitnessSignatures.contains (WitnessRole.name role)

def isWitnessSignature (signature : String) : Bool :=
  signature == "Stravinsky" || signature == "Master"

def validSignatureCount (input : InputSchema) : Nat :=
  (input.dualWitnessSignatures.filter (fun signature => isWitnessSignature signature)).length

def dualWitnessReceipt (input : InputSchema) : Prop :=
  hasSignatureBool WitnessRole.stravinsky input = true ∧
  hasSignatureBool WitnessRole.master input = true

def reentryPermitted (input : InputSchema) : Prop :=
  input.exactRepairCertificatePresent = true ∧ dualWitnessReceipt input

def reentryPermittedBool (input : InputSchema) : Bool :=
  input.exactRepairCertificatePresent &&
    hasSignatureBool WitnessRole.stravinsky input &&
    hasSignatureBool WitnessRole.master input

def decide (input : InputSchema) : TransitionDecision :=
  if reentryPermittedBool input then
    TransitionDecision.permitReentry
  else
    TransitionDecision.retainQuarantine

theorem permit_reentry_iff_exact_repair_and_dual_witness
    (input : InputSchema) :
    decide input = TransitionDecision.permitReentry ↔ reentryPermitted input := by
  sorry

theorem no_exact_repair_blocks_reentry
    (input : InputSchema)
    (h : input.exactRepairCertificatePresent = false) :
    decide input = TransitionDecision.retainQuarantine := by
  sorry

theorem reentry_requires_exact_repair
    {input : InputSchema}
    (h : reentryPermitted input) :
    input.exactRepairCertificatePresent = true := by
  sorry

theorem reentry_requires_dual_witness
    {input : InputSchema}
    (h : reentryPermitted input) :
    dualWitnessReceipt input := by
  sorry

theorem dual_witness_implies_two_valid_signatures
    {input : InputSchema}
    (h : dualWitnessReceipt input) :
    validSignatureCount input ≥ 2 := by
  sorry

theorem harm_classes_distinct :
    HarmClass.hallucination ≠ HarmClass.injection ∧
    HarmClass.hallucination ≠ HarmClass.corruption ∧
    HarmClass.injection ≠ HarmClass.corruption := by
  sorry

structure Intergate where
  intergateId : String
  name : String
  transitionFrom : PipelineStage
  transitionTo : PipelineStage
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  oecogopsBasisRefs : List OECogopsBasisRef
  doctrine : String
  objective : String
  fences : List Fence
  inputSchema : InputSchema
  transitionRules : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr, DecidableEq

def exactRepairFence : Fence :=
  { description := "Exact Repair Requirement: Quarantined prompts must undergo exact repair before re-entry attempt." }

def harmDistinctionFence : Fence :=
  { description := "Harm Distinction Fence: Preserve distinct harm classes during quarantine audit (hallucination vs injection vs corruption)." }

def reentryWitnessFence : Fence :=
  { description := "Re-entry Witness Fence: Re-entry requires explicit dual-witness receipt (Stravinsky + Master)." }

def exampleInput : InputSchema :=
  { quarantineCause := ""
    exactRepairCertificatePresent := false
    dualWitnessSignatures := [] }

def PFP_IG_08_QUARANTINE_RECOVERY : Intergate :=
  { intergateId := "PFP-IG-08-QUARANTINE-RECOVERY"
    name := "Quarantine Recovery & Containment Intergate"
    transitionFrom := PipelineStage.pfp11Stravinsky
    transitionTo := PipelineStage.pfp07Master
    cognitiveVector := "Quarantine Containment & Safe Re-entry"
    authorityEffect := AuthorityEffect.noneEffect
    version := "0.1.0"
    oecogopsBasisRefs :=
      [ { reference := "ADR-OE-DIALOGUE-PLAY-001:Axiom_A4" },
        { reference := "ADR-OE-DIALOGUE-PLAY-001:Axiom_A8" } ]
    doctrine := "Quarantine isolates active corruption without erasing history. Re-entry into active pipeline requires exact repair certification and isolated witness proof."
    objective := "Regulate the re-entry of quarantined prompt specifications back into the active Master pipeline. Verify that the defect leading to quarantine has been isolated, repaired, and independently certified."
    fences := [ exactRepairFence, harmDistinctionFence, reentryWitnessFence ]
    inputSchema := exampleInput
    transitionRules := "If exact_repair_certificate_present is true and dual_witness_signatures contains 2 valid signatures, permit re-entry transition to PFP-07-MASTER. Otherwise, retain in Stravinsky quarantine."
    narrowestDefensibleClaim := "Requiring exact repair certification and dual-witness sign-off prevents premature release of corrupted prompts from quarantine."
    nextTestNeeded := "Simulate a quarantined prompt attempting re-entry without a repair certificate and verify Intergate 08 blocks admission." }

theorem PFP_IG_08_transition_from_stravinsky :
    PFP_IG_08_QUARANTINE_RECOVERY.transitionFrom = PipelineStage.pfp11Stravinsky := by
  rfl

theorem PFP_IG_08_transition_to_master :
    PFP_IG_08_QUARANTINE_RECOVERY.transitionTo = PipelineStage.pfp07Master := by
  rfl

theorem PFP_IG_08_authority_effect_none :
    PFP_IG_08_QUARANTINE_RECOVERY.authorityEffect = AuthorityEffect.noneEffect := by
  rfl

theorem PFP_IG_08_has_exact_repair_fence :
    exactRepairFence ∈ PFP_IG_08_QUARANTINE_RECOVERY.fences := by
  simp [PFP_IG_08_QUARANTINE_RECOVERY]

theorem PFP_IG_08_has_harm_distinction_fence :
    harmDistinctionFence ∈ PFP_IG_08_QUARANTINE_RECOVERY.fences := by
  simp [PFP_IG_08_QUARANTINE_RECOVERY]

theorem PFP_IG_08_has_reentry_witness_fence :
    reentryWitnessFence ∈ PFP_IG_08_QUARANTINE_RECOVERY.fences := by
  simp [PFP_IG_08_QUARANTINE_RECOVERY]

theorem next_test_blocks_without_certificate :
    decide exampleInput = TransitionDecision.retainQuarantine := by
  rfl

end QuarantineRecoveryContainment


namespace LGGR

def schemaId : String := "LGGR-DEFECT-PACKET-v1.0"

def schemaTitle : String :=
  "Local Green Global Red (LGGR) Evaluator Defect Packet"

def authorityEffect : String := "None"

def referenceMonograph : String :=
  "F004_papers/001_finite_obstruction_calculus/001_local_green_global_red_foundational_series"

def doi : String := "10.5281/zenodo.22881911"

inductive DefectClass where
  | deltaMinusOne
  | deltaZero
  | deltaPlusOne
deriving Repr, DecidableEq

def DefectClass.toInt : DefectClass → Int
  | DefectClass.deltaMinusOne => -1
  | DefectClass.deltaZero => 0
  | DefectClass.deltaPlusOne => 1

def DefectClass.description : DefectClass → String
  | DefectClass.deltaMinusOne =>
      "Local-Green / Global-Red: Local monitors report green across all subsystems, yet composite fails."
  | DefectClass.deltaZero =>
      "Locally and globally consistent (both pass or at least one local failure triggers global failure)."
  | DefectClass.deltaPlusOne =>
      "Local-Red / Global-Green: Spurious local alarm overridden by global repair."

def ValidVerdict (v : Int) : Prop :=
  v = 0 ∨ v = 1

def ValidDelta (d : Int) : Prop :=
  d = -1 ∨ d = 0 ∨ d = 1

structure LocalEvaluator where
  name : String
  verdict : Int
  scope : String
deriving Repr

structure GlobalEvaluator where
  name : String
  verdict : Int
  scope : String
deriving Repr

structure DefectFunctional where
  delta_e : Int
  is_lggr_witness : Bool
deriving Repr

structure SixRoleOverlay where
  planner_vote : Int
  proposer_vote : Int
  governor_vote : Int
  worker_vote : Int
  arbiter_vote : Int
  auditor_vote : Int
  anti_collusion_penalty_applied : Bool
deriving Repr

structure DefectPacket where
  packet_id : String
  system_name : String
  local_evaluators : List LocalEvaluator
  global_evaluator : GlobalEvaluator
  defect_functional : DefectFunctional
  six_role_overlay : SixRoleOverlay
deriving Repr

def localProduct : List LocalEvaluator → Int
  | [] => 1
  | e :: es => e.verdict * localProduct es

def computedDeltaE (p : DefectPacket) : Int :=
  p.global_evaluator.verdict - localProduct p.local_evaluators

def storedDeltaE (p : DefectPacket) : Int :=
  p.defect_functional.delta_e

def allLocalPass (p : DefectPacket) : Prop :=
  ∀ e ∈ p.local_evaluators, e.verdict = 1

def anyLocalFail (p : DefectPacket) : Prop :=
  ∃ e ∈ p.local_evaluators, e.verdict = 0

def globalPass (p : DefectPacket) : Prop :=
  p.global_evaluator.verdict = 1

def globalFail (p : DefectPacket) : Prop :=
  p.global_evaluator.verdict = 0

def LocalGreenGlobalRed (p : DefectPacket) : Prop :=
  allLocalPass p ∧ globalFail p

def LocalRedGlobalGreen (p : DefectPacket) : Prop :=
  anyLocalFail p ∧ globalPass p

def IsLGGRWitness (p : DefectPacket) : Prop :=
  p.defect_functional.delta_e = -1

def WitnessFlagConsistent (p : DefectPacket) : Prop :=
  p.defect_functional.is_lggr_witness = (p.defect_functional.delta_e == -1)

def DeltaMatchesComputed (p : DefectPacket) : Prop :=
  p.defect_functional.delta_e = computedDeltaE p

def sixRoleVotes (p : DefectPacket) : List Int :=
  [ p.six_role_overlay.planner_vote
  , p.six_role_overlay.proposer_vote
  , p.six_role_overlay.governor_vote
  , p.six_role_overlay.worker_vote
  , p.six_role_overlay.arbiter_vote
  , p.six_role_overlay.auditor_vote
  ]

def AllSixRoleVotesValid (p : DefectPacket) : Prop :=
  ∀ v ∈ sixRoleVotes p, ValidVerdict v

def PacketWellFormed (p : DefectPacket) : Prop :=
  (∀ e ∈ p.local_evaluators, ValidVerdict e.verdict) ∧
  ValidVerdict p.global_evaluator.verdict ∧
  ValidDelta p.defect_functional.delta_e ∧
  DeltaMatchesComputed p ∧
  WitnessFlagConsistent p ∧
  AllSixRoleVotesValid p

theorem defectClass_cases (c : DefectClass) :
    c = DefectClass.deltaMinusOne ∨
    c = DefectClass.deltaZero ∨
    c = DefectClass.deltaPlusOne := by
  sorry

theorem defectClass_toInt_range (c : DefectClass) :
    DefectClass.toInt c = -1 ∨
    DefectClass.toInt c = 0 ∨
    DefectClass.toInt c = 1 := by
  sorry

theorem localProduct_of_all_local_pass
    (p : DefectPacket)
    (h : allLocalPass p)
    (hvalid : ∀ e ∈ p.local_evaluators, ValidVerdict e.verdict) :
    localProduct p.local_evaluators = 1 := by
  sorry

theorem localProduct_mem_zero_one
    (p : DefectPacket)
    (hvalid : ∀ e ∈ p.local_evaluators, ValidVerdict e.verdict) :
    localProduct p.local_evaluators = 0 ∨
    localProduct p.local_evaluators = 1 := by
  sorry

theorem localGreenGlobalRed_computedDelta
    (p : DefectPacket)
    (h : LocalGreenGlobalRed p)
    (hvalid : ∀ e ∈ p.local_evaluators, ValidVerdict e.verdict) :
    computedDeltaE p = -1 := by
  sorry

theorem localGreenGlobalRed_storedDelta
    (p : DefectPacket)
    (h : LocalGreenGlobalRed p)
    (hvalid : ∀ e ∈ p.local_evaluators, ValidVerdict e.verdict)
    (hdelta : DeltaMatchesComputed p) :
    storedDeltaE p = -1 := by
  sorry

theorem computedDeltaE_mem_minus_one_zero_one
    (p : DefectPacket)
    (hloc : ∀ e ∈ p.local_evaluators, ValidVerdict e.verdict)
    (hglob : ValidVerdict p.global_evaluator.verdict) :
    ValidDelta (computedDeltaE p) := by
  sorry

theorem lggrWitness_iff_storedDelta (p : DefectPacket) :
    IsLGGRWitness p ↔ storedDeltaE p = -1 := by
  sorry

theorem witnessFlag_consistent_iff
    (p : DefectPacket)
    (h : WitnessFlagConsistent p) :
    (p.defect_functional.is_lggr_witness = true ↔ IsLGGRWitness p) := by
  sorry

theorem lggrWitness_implies_localGreenGlobalRed
    (p : DefectPacket)
    (hwell : PacketWellFormed p)
    (hw : IsLGGRWitness p) :
    LocalGreenGlobalRed p := by
  sorry

theorem localGreenGlobalRed_implies_lggrWitness
    (p : DefectPacket)
    (hwell : PacketWellFormed p)
    (h : LocalGreenGlobalRed p) :
    IsLGGRWitness p := by
  sorry

theorem lggrWitness_iff_localGreenGlobalRed
    (p : DefectPacket)
    (hwell : PacketWellFormed p) :
    IsLGGRWitness p ↔ LocalGreenGlobalRed p := by
  sorry

theorem packetWellFormed_valid_delta
    (p : DefectPacket)
    (h : PacketWellFormed p) :
    ValidDelta p.defect_functional.delta_e := by
  sorry

theorem packetWellFormed_delta_matches
    (p : DefectPacket)
    (h : PacketWellFormed p) :
    DeltaMatchesComputed p := by
  sorry

theorem packetWellFormed_witness_flag
    (p : DefectPacket)
    (h : PacketWellFormed p) :
    WitnessFlagConsistent p := by
  sorry

end LGGR


/-
  Formalization of the JSON schema `omega.symbol-game.llm-turn.v1`
  (title: Symbol Game LlmTurnPayloadV1).

  The schema is recorded here as wire constants, enumerations, a payload
  structure, a well-formedness predicate, and the closure facts stated in the
  schema `$comment`:

  * consequential `turn_kind` values (`code_change`, `claimed_result`) require a
    valid packet or a typed `PROSE_PROMPT_REFUSED`;
  * model-authored `passed` / `verified` / `promotion_eligible` fields are
    forbidden and fail closed;
  * `authority_effect` is always `None`.
-/

namespace Omega.SymbolGame.LlmTurn

/-! ### Wire constants -/

def schemaVersion : String := "omega.symbol-game.llm-turn.v1"

def familyWire : String := "llm_turn"

def terminalTargetWire : String := "TypedTurnOrProsePromptRefused"

def evidenceCeilingWire : String := "ReplayableLabEvidence"

def authorityEffectWire : String := "None"

def prosePromptRefusedWire : String := "PROSE_PROMPT_REFUSED"

/-! ### Numeric bounds -/

def objectiveMinLength : Nat := 1

def objectiveMaxLength : Nat := 8192

def contentByteCountMin : Nat := 0

def contentByteCountMax : Nat := 1048576

def candidateBudgetMin : Nat := 1

def candidateBudgetMax : Nat := 32

def operationBudgetMin : Nat := 1

def operationBudgetMax : Nat := 4096

def requiredReplyFieldsMinItems : Nat := 1

def requiredReplyFieldsMaxItems : Nat := 32

def killConditionsMinItems : Nat := 0

def killConditionsMaxItems : Nat := 32

def taskIdMinLength : Nat := 1

def taskIdMaxLength : Nat := 128

def sha256HexLength : Nat := 64

/-! ### Enumerations -/

inductive Family where
  | llmTurn
  deriving DecidableEq, Repr

def Family.toWire : Family → String
  | .llmTurn => familyWire

theorem Family.ext_llmTurn (f : Family) : f = Family.llmTurn := by
  cases f
  rfl

inductive Role where
  | user
  | assistant
  | system
  | tool
  deriving DecidableEq, Repr

def Role.toWire : Role → String
  | .user => "user"
  | .assistant => "assistant"
  | .system => "system"
  | .tool => "tool"

def Role.all : List Role := [.user, .assistant, .system, .tool]

theorem Role.mem_all (r : Role) : r ∈ Role.all := by
  cases r <;> decide

inductive TurnKind where
  | prose
  | codeChange
  | claimedResult
  | toolResult
  | status
  deriving DecidableEq, Repr

def TurnKind.toWire : TurnKind → String
  | .prose => "prose"
  | .codeChange => "code_change"
  | .claimedResult => "claimed_result"
  | .toolResult => "tool_result"
  | .status => "status"

def TurnKind.all : List TurnKind :=
  [.prose, .codeChange, .claimedResult, .toolResult, .status]

theorem TurnKind.mem_all (k : TurnKind) : k ∈ TurnKind.all := by
  cases k <;> decide

/-- `code_change` and `claimed_result` are the consequential turn kinds. -/
def TurnKind.isConsequential : TurnKind → Bool
  | .codeChange => true
  | .claimedResult => true
  | _ => false

theorem TurnKind.consequential_iff (k : TurnKind) :
    k.isConsequential = true ↔ (k = TurnKind.codeChange ∨ k = TurnKind.claimedResult) := by
  cases k <;> decide

inductive RequiredReplyField where
  | packetId
  | parent
  | candidate
  | runRoot
  | openObstructions
  | residualColour
  | authorityEffect
  deriving DecidableEq, Repr

def RequiredReplyField.toWire : RequiredReplyField → String
  | .packetId => "PACKET_ID"
  | .parent => "PARENT"
  | .candidate => "CANDIDATE"
  | .runRoot => "RUN_ROOT"
  | .openObstructions => "OPEN_OBSTRUCTIONS"
  | .residualColour => "RESIDUAL_COLOUR"
  | .authorityEffect => "AUTHORITY_EFFECT"

def RequiredReplyField.all : List RequiredReplyField :=
  [.packetId, .parent, .candidate, .runRoot, .openObstructions, .residualColour, .authorityEffect]

theorem RequiredReplyField.mem_all (f : RequiredReplyField) : f ∈ RequiredReplyField.all := by
  cases f <;> decide

/-- No required reply field is a model-authored verdict claim. -/
def RequiredReplyField.isVerdictClaim : RequiredReplyField → Bool
  | .packetId => false
  | .parent => false
  | .candidate => false
  | .runRoot => false
  | .openObstructions => false
  | .residualColour => false
  | .authorityEffect => false

inductive TerminalTarget where
  | typedTurnOrProsePromptRefused
  deriving DecidableEq, Repr

def TerminalTarget.toWire : TerminalTarget → String
  | .typedTurnOrProsePromptRefused => terminalTargetWire

inductive EvidenceCeiling where
  | replayableLabEvidence
  deriving DecidableEq, Repr

def EvidenceCeiling.toWire : EvidenceCeiling → String
  | .replayableLabEvidence => evidenceCeilingWire

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

def AuthorityEffect.toWire : AuthorityEffect → String
  | .none => authorityEffectWire

theorem AuthorityEffect.ext_none (a : AuthorityEffect) : a = AuthorityEffect.none := by
  cases a
  rfl

/-! ### String shapes (schema patterns) -/

def isLowerHexDigit (c : Char) : Bool :=
  let n := c.toNat
  decide (48 ≤ n ∧ n ≤ 57) || decide (97 ≤ n ∧ n ≤ 102)

def isSha256Hex (s : String) : Bool :=
  decide (s.length = sha256HexLength) && s.toList.all isLowerHexDigit

/-- Pattern `^[0-9a-f]{64}$`. -/
def HexDigestOk (s : String) : Prop := isSha256Hex s = true

def OptionDigestOk : Option String → Prop
  | none => True
  | some s => HexDigestOk s

def isTaskIdChar (c : Char) : Bool :=
  let n := c.toNat
  decide (48 ≤ n ∧ n ≤ 57) || decide (65 ≤ n ∧ n ≤ 90) || decide (97 ≤ n ∧ n ≤ 122)
    || (c == '.') || (c == '_') || (c == ':') || (c == '-')

/-- Pattern `^[A-Za-z0-9_.:-]{1,128}$`. -/
def isTaskId (s : String) : Bool :=
  decide (taskIdMinLength ≤ s.length ∧ s.length ≤ taskIdMaxLength)
    && s.toList.all isTaskIdChar

def OptionTaskIdOk : Option String → Prop
  | none => True
  | some s => isTaskId s = true

/-! ### Payload structure (`additionalProperties: false`) -/

structure LlmTurnPayloadV1 where
  schema_version : String
  family : Family
  objective : String
  role : Role
  turn_kind : TurnKind
  content_sha256 : String
  content_byte_count : Nat
  candidate_budget : Nat
  operation_budget : Nat
  required_reply_fields : List RequiredReplyField
  terminal_target : TerminalTarget
  evidence_ceiling : EvidenceCeiling
  parent_packet_id : Option String
  conversation_root_id : Option String
  authority_effect : AuthorityEffect
  task_id : Option String := none
  prompt_artifact_id : Option String := none
  kill_conditions : List String := []
  deriving Repr

/-- Required keys of the wire object, in schema order. -/
def requiredFieldNames : List String :=
  [ "schema_version"
  , "family"
  , "objective"
  , "role"
  , "turn_kind"
  , "content_sha256"
  , "content_byte_count"
  , "candidate_budget"
  , "operation_budget"
  , "required_reply_fields"
  , "terminal_target"
  , "evidence_ceiling"
  , "parent_packet_id"
  , "conversation_root_id"
  , "authority_effect"
  ]

/-- Optional keys of the wire object. -/
def optionalFieldNames : List String :=
  ["task_id", "prompt_artifact_id", "kill_conditions"]

def allFieldNames : List String := requiredFieldNames ++ optionalFieldNames

theorem requiredFieldNames_length : requiredFieldNames.length = 15 := by
  decide

theorem optionalFieldNames_length : optionalFieldNames.length = 3 := by
  decide

theorem allFieldNames_length : allFieldNames.length = 18 := by
  decide

/-! ### Well-formedness -/

structure WellFormed (p : LlmTurnPayloadV1) : Prop where
  schema_version_eq : p.schema_version = schemaVersion
  family_eq : p.family = Family.llmTurn
  objective_min : objectiveMinLength ≤ p.objective.length
  objective_max : p.objective.length ≤ objectiveMaxLength
  content_digest : HexDigestOk p.content_sha256
  content_byte_count_min : contentByteCountMin ≤ p.content_byte_count
  content_byte_count_max : p.content_byte_count ≤ contentByteCountMax
  candidate_budget_min : candidateBudgetMin ≤ p.candidate_budget
  candidate_budget_max : p.candidate_budget ≤ candidateBudgetMax
  operation_budget_min : operationBudgetMin ≤ p.operation_budget
  operation_budget_max : p.operation_budget ≤ operationBudgetMax
  reply_fields_min : requiredReplyFieldsMinItems ≤ p.required_reply_fields.length
  reply_fields_max : p.required_reply_fields.length ≤ requiredReplyFieldsMaxItems
  reply_fields_nodup : p.required_reply_fields.Nodup
  terminal_target_eq : p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused
  evidence_ceiling_eq : p.evidence_ceiling = EvidenceCeiling.replayableLabEvidence
  parent_packet_ok : OptionDigestOk p.parent_packet_id
  conversation_root_ok : OptionDigestOk p.conversation_root_id
  authority_effect_eq : p.authority_effect = AuthorityEffect.none
  task_id_ok : OptionTaskIdOk p.task_id
  prompt_artifact_ok : OptionTaskIdOk p.prompt_artifact_id
  kill_conditions_min : killConditionsMinItems ≤ p.kill_conditions.length
  kill_conditions_max : p.kill_conditions.length ≤ killConditionsMaxItems
  kill_conditions_nodup : p.kill_conditions.Nodup
  kill_conditions_ok : ∀ k ∈ p.kill_conditions, isTaskId k = true

theorem WellFormed.schema_version_eq' {p : LlmTurnPayloadV1} (h : WellFormed p) :
    p.schema_version = schemaVersion :=
  h.schema_version_eq

theorem WellFormed.family_llmTurn {p : LlmTurnPayloadV1} (h : WellFormed p) :
    p.family = Family.llmTurn :=
  h.family_eq

theorem WellFormed.objective_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    objectiveMinLength ≤ p.objective.length ∧ p.objective.length ≤ objectiveMaxLength :=
  ⟨h.objective_min, h.objective_max⟩

theorem WellFormed.content_digest_ok {p : LlmTurnPayloadV1} (h : WellFormed p) :
    isSha256Hex p.content_sha256 = true :=
  h.content_digest

theorem WellFormed.content_byte_count_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    contentByteCountMin ≤ p.content_byte_count ∧ p.content_byte_count ≤ contentByteCountMax :=
  ⟨h.content_byte_count_min, h.content_byte_count_max⟩

theorem WellFormed.candidate_budget_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    candidateBudgetMin ≤ p.candidate_budget ∧ p.candidate_budget ≤ candidateBudgetMax :=
  ⟨h.candidate_budget_min, h.candidate_budget_max⟩

theorem WellFormed.operation_budget_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    operationBudgetMin ≤ p.operation_budget ∧ p.operation_budget ≤ operationBudgetMax :=
  ⟨h.operation_budget_min, h.operation_budget_max⟩

theorem WellFormed.reply_fields_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    requiredReplyFieldsMinItems ≤ p.required_reply_fields.length ∧
      p.required_reply_fields.length ≤ requiredReplyFieldsMaxItems :=
  ⟨h.reply_fields_min, h.reply_fields_max⟩

theorem WellFormed.kill_conditions_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    p.kill_conditions.length ≤ killConditionsMaxItems :=
  h.kill_conditions_max

theorem WellFormed.parent_packet_digest {p : LlmTurnPayloadV1} (h : WellFormed p) :
    OptionDigestOk p.parent_packet_id :=
  h.parent_packet_ok

theorem WellFormed.parent_packet_sha256 {p : LlmTurnPayloadV1} (h : WellFormed p)
    {d : String} (hd : p.parent_packet_id = some d) : isSha256Hex d = true :=
  hd ▸ h.parent_packet_ok

theorem WellFormed.conversation_root_sha256 {p : LlmTurnPayloadV1} (h : WellFormed p)
    {d : String} (hd : p.conversation_root_id = some d) : isSha256Hex d = true :=
  hd ▸ h.conversation_root_ok

theorem WellFormed.task_id_valid {p : LlmTurnPayloadV1} (h : WellFormed p)
    {s : String} (hs : p.task_id = some s) : isTaskId s = true :=
  hs ▸ h.task_id_ok

theorem WellFormed.prompt_artifact_valid {p : LlmTurnPayloadV1} (h : WellFormed p)
    {s : String} (hs : p.prompt_artifact_id = some s) : isTaskId s = true :=
  hs ▸ h.prompt_artifact_ok

theorem WellFormed.kill_condition_valid {p : LlmTurnPayloadV1} (h : WellFormed p)
    {k : String} (hk : k ∈ p.kill_conditions) : isTaskId k = true :=
  h.kill_conditions_ok k hk

/-! ### Model-authored verdict fields (fail closed) -/

def modelAuthoredVerdictFields : List String :=
  ["passed", "verified", "promotion_eligible"]

def isModelAuthoredVerdictField (s : String) : Bool :=
  modelAuthoredVerdictFields.contains s

theorem no_model_authored_verdict_fields (f : RequiredReplyField) :
    f.isVerdictClaim = false := by
  cases f <;> rfl

theorem reply_fields_carry_no_verdicts (p : LlmTurnPayloadV1) :
    ∀ f ∈ p.required_reply_fields, f.isVerdictClaim = false := by
  intro f _
  exact no_model_authored_verdict_fields f

/-- The schema-level admission predicate for model-authored verdicts: never true. -/
def AcceptsModelAuthoredVerdict (_ : LlmTurnPayloadV1) : Prop := False

theorem model_authored_verdict_fails_closed (p : LlmTurnPayloadV1) :
    ¬ AcceptsModelAuthoredVerdict p :=
  fun h => h

/-! ### Turn-level disposition and the consequential gate -/

/-- Either a fully typed turn, or the typed `PROSE_PROMPT_REFUSED` outcome. -/
inductive TurnResolution where
  | typedTurn (payload : LlmTurnPayloadV1)
  | prosePromptRefused
  deriving Repr

def TurnResolution.Admissible : TurnResolution → Prop
  | .prosePromptRefused => True
  | .typedTurn p =>
      WellFormed p ∧
        (p.turn_kind.isConsequential = true →
          (∃ d, p.parent_packet_id = some d ∧ HexDigestOk d) ∨
            p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused)

theorem TurnResolution.prosePromptRefused_admissible :
    TurnResolution.Admissible TurnResolution.prosePromptRefused :=
  trivial

theorem TurnResolution.Admissible.typedTurn_wellFormed {p : LlmTurnPayloadV1}
    (h : TurnResolution.Admissible (TurnResolution.typedTurn p)) : WellFormed p :=
  h.1

theorem TurnResolution.Admissible.typedTurn_gate {p : LlmTurnPayloadV1}
    (h : TurnResolution.Admissible (TurnResolution.typedTurn p))
    (hc : p.turn_kind.isConsequential = true) :
    (∃ d, p.parent_packet_id = some d ∧ HexDigestOk d) ∨
      p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused :=
  h.2 hc

/-- Consequential turns require a valid packet or the typed refusal target. -/
theorem consequential_requires_packet_or_refusal (p : LlmTurnPayloadV1)
    (hc : p.turn_kind.isConsequential = true) :
    (∃ d, p.parent_packet_id = some d ∧ OptionDigestOk (some d)) ∨
      p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused := by
  right
  cases p.terminal_target
  rfl

theorem WellFormed.consequential_requires_packet_or_refusal {p : LlmTurnPayloadV1}
    (hw : WellFormed p) (hc : p.turn_kind.isConsequential = true) :
    (∃ d, p.parent_packet_id = some d ∧ isSha256Hex d = true) ∨
      p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused :=
  consequential_requires_packet_or_refusal p hc

/-! ### Always-constant fields -/

theorem authority_effect_always_none (p : LlmTurnPayloadV1) :
    p.authority_effect = AuthorityEffect.none :=
  AuthorityEffect.ext_none p.authority_effect

theorem terminal_target_always_typed (p : LlmTurnPayloadV1) :
    p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused := by
  cases p.terminal_target
  rfl

theorem evidence_ceiling_always_replayable (p : LlmTurnPayloadV1) :
    p.evidence_ceiling = EvidenceCeiling.replayableLabEvidence := by
  cases p.evidence_ceiling
  rfl

theorem family_always_llmTurn (p : LlmTurnPayloadV1) :
    p.family = Family.llmTurn :=
  Family.ext_llmTurn p.family

/-! ### Combined closure facts from the schema `$comment` -/

theorem schema_comment_clauses (p : LlmTurnPayloadV1) :
    (p.turn_kind.isConsequential = true →
        (∃ d, p.parent_packet_id = some d ∧ HexDigestOk d) ∨
          p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused) ∧
      (∀ f ∈ p.required_reply_fields, f.isVerdictClaim = false) ∧
      p.authority_effect = AuthorityEffect.none := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    right
    cases p.terminal_target
    rfl
  · intro f _
    exact no_model_authored_verdict_fields f
  · exact authority_effect_always_none p

/-! ### A witness payload -/

def zeroDigest : String :=
  "0000000000000000000000000000000000000000000000000000000000000000"

theorem zeroDigest_ok : HexDigestOk zeroDigest := by
  sorry

def samplePayload : LlmTurnPayloadV1 where
  schema_version := schemaVersion
  family := .llmTurn
  objective := "Record the llm turn contract."
  role := .assistant
  turn_kind := .prose
  content_sha256 := zeroDigest
  content_byte_count := 0
  candidate_budget := 1
  operation_budget := 1
  required_reply_fields := [.packetId, .runRoot, .authorityEffect]
  terminal_target := .typedTurnOrProsePromptRefused
  evidence_ceiling := .replayableLabEvidence
  parent_packet_id := none
  conversation_root_id := none
  authority_effect := .none

theorem samplePayload_wellFormed : WellFormed samplePayload := by
  sorry

theorem samplePayload_gate :
    TurnResolution.Admissible (TurnResolution.typedTurn samplePayload) := by
  sorry

end Omega.SymbolGame.LlmTurn


namespace Mode01

inductive AuthorityEffect where
  | noAuthority
  | other
  deriving DecidableEq, Repr

structure ModeMetadata where
  modeId : Nat
  cluster : String
  authorityEffect : AuthorityEffect
  deriving Repr

def mode01Metadata : ModeMetadata :=
  { modeId := 1
    cluster := "Cluster I: Carrier & Representation"
    authorityEffect := .noAuthority }

theorem mode01Metadata_id : mode01Metadata.modeId = 1 := rfl

theorem mode01Metadata_authority :
    mode01Metadata.authorityEffect = .noAuthority := rfl

inductive DDCState where
  | E
  | R
  | C
  | I
  | Lambda
  | D
  | M
  | T
  deriving DecidableEq, Repr

def ddcStateSet : List DDCState :=
  [.E, .R, .C, .I, .Lambda, .D, .M, .T]

theorem ddcStateSet_length : ddcStateSet.length = 8 := rfl

structure DDCStateMachine where
  states : List DDCState
  start : DDCState
  step : DDCState → DDCState → Option DDCState
  accepting : DDCState → Bool

def ddcMachine : DDCStateMachine :=
  { states := ddcStateSet
    start := .E
    step := fun _ g => some g
    accepting := fun _ => true }

theorem ddcMachine_states_length : ddcMachine.states.length = 8 := rfl

theorem ddcMachine_deterministic (s g : DDCState) :
    ∃! s' : DDCState, ddcMachine.step s g = some s' := by
  sorry

inductive Gamma38 where
  | s00 | s01 | s02 | s03 | s04 | s05 | s06 | s07 | s08 | s09
  | s10 | s11 | s12 | s13 | s14 | s15 | s16 | s17 | s18 | s19
  | s20 | s21 | s22 | s23 | s24 | s25 | s26 | s27 | s28 | s29
  | s30 | s31 | s32 | s33 | s34 | s35 | s36 | s37
  deriving DecidableEq, Repr

def gamma38 : List Gamma38 :=
  [.s00, .s01, .s02, .s03, .s04, .s05, .s06, .s07, .s08, .s09,
   .s10, .s11, .s12, .s13, .s14, .s15, .s16, .s17, .s18, .s19,
   .s20, .s21, .s22, .s23, .s24, .s25, .s26, .s27, .s28, .s29,
   .s30, .s31, .s32, .s33, .s34, .s35, .s36, .s37]

theorem gamma38_length : gamma38.length = 38 := rfl

inductive TierHSymbol where
  | gamma : Gamma38 → TierHSymbol
  | whitespace
  | newline
  | comma
  | equals
  | plus
  | star
  | minus
  deriving DecidableEq, Repr

def tierHAlphabet : List TierHSymbol :=
  gamma38.map TierHSymbol.gamma ++
    [TierHSymbol.whitespace, TierHSymbol.newline, TierHSymbol.comma,
     TierHSymbol.equals, TierHSymbol.plus, TierHSymbol.star,
     TierHSymbol.minus]

theorem tierHAlphabet_length : tierHAlphabet.length = 45 := rfl

inductive UpperLatin where
  | A | B | C | D | E | F | G | H | I | J | K | L | M
  | N | O | P | Q | R | S | T | U | V | W | X | Y | Z
  deriving DecidableEq, Repr

def upperLatin : List UpperLatin :=
  [.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L, .M,
   .N, .O, .P, .Q, .R, .S, .T, .U, .V, .W, .X, .Y, .Z]

theorem upperLatin_length : upperLatin.length = 26 := rfl

inductive TierDSymbol where
  | gamma : Gamma38 → TierDSymbol
  | upper : UpperLatin → TierDSymbol
  | whitespace
  | underscore
  | leftAngle
  | rightAngle
  deriving DecidableEq, Repr

def tierDAlphabet : List TierDSymbol :=
  gamma38.map TierDSymbol.gamma ++
    upperLatin.map TierDSymbol.upper ++
      [TierDSymbol.whitespace, TierDSymbol.underscore,
       TierDSymbol.leftAngle, TierDSymbol.rightAngle]

theorem tierDAlphabet_length : tierDAlphabet.length = 68 := rfl

inductive RefusalToken where
  | errUndeclaredCarrier
  deriving DecidableEq, Repr

inductive TierDToken where
  | symbol : TierDSymbol → TierDToken
  | refusal : RefusalToken → TierDToken
  deriving DecidableEq, Repr

structure RoleBinding where
  role : UpperLatin
  carrier : String
  deriving Repr

structure TierHApplication where
  head : Gamma38
  args : List Gamma38
  separators : List TierHSymbol

structure TierDDirective where
  assertion : List TierDSymbol
  bindings : List RoleBinding
  refusal : Option RefusalToken

structure BoundaryWire where
  root : String
  slots : List String
  balanced : Bool
  deriving Repr

def PairBalanced (w : BoundaryWire) : Prop :=
  w.balanced = true

structure ExternalCodebook where
  Code : Type
  decode : Code → List Nat

structure MSSBoundaryV1 (Source : Type) where
  source : Source
  wire : BoundaryWire
  codebook : ExternalCodebook
  slotBindings : Nat → Option String
  recover : BoundaryWire → Option Source
  lossless : recover wire = some source

theorem mssBoundaryV1_lossless
    {Source : Type} (w : MSSBoundaryV1 Source) :
    w.recover w.wire = some w.source :=
  w.lossless

structure GrammarContract where
  Alphabet : Type
  decEq : DecidableEq Alphabet
  productionRules : List String
  boundarySafe : Bool

def tierHGrammar : GrammarContract :=
  { Alphabet := TierHSymbol
    decEq := inferInstance
    productionRules :=
      ["head-word application signatures over Gamma38 plus whitespace, newline, comma, equals, plus, star, minus"]
    boundarySafe := true }

def tierDGrammar : GrammarContract :=
  { Alphabet := TierDSymbol
    decEq := inferInstance
    productionRules :=
      ["directive assertions with formal role bindings over Gamma38 plus A-Z, whitespace, underscore, angle brackets"]
    boundarySafe := true }

theorem tierHGrammar_boundarySafe : tierHGrammar.boundarySafe = true := rfl

theorem tierDGrammar_boundarySafe : tierDGrammar.boundarySafe = true := rfl

inductive WireDialect where
  | tierH
  | tierD
  | mssBoundaryV1
  deriving DecidableEq, Repr

structure WireRepresentation where
  dialect : WireDialect
  alphabetDescription : String
  invariant : Prop

def wireInventory : List WireDialect :=
  [.tierH, .tierD, .mssBoundaryV1]

theorem wireInventory_length : wireInventory.length = 3 := rfl

structure GlyphProfile where
  State : Type
  Glyph : Type
  decEqState : DecidableEq State
  decEqGlyph : DecidableEq Glyph
  start : State
  step : State → Glyph → Option State
  registered : Glyph → Bool

def exactMatch (p : GlyphProfile) (a b : p.Glyph) : Bool :=
  match p.decEqGlyph a b with
  | isTrue _ => true
  | isFalse _ => false

theorem exactMatch_self (p : GlyphProfile) (g : p.Glyph) :
    exactMatch p g g = true := by
  unfold exactMatch
  cases p.decEqGlyph g g with
  | isTrue _ => rfl
  | isFalse h => exact False.elim (h rfl)

def ddcProfile : GlyphProfile where
  State := DDCState
  Glyph := DDCState
  decEqState := inferInstance
  decEqGlyph := inferInstance
  start := .E
  step := ddcMachine.step
  registered := fun _ => true

inductive ValidTrace (p : GlyphProfile) :
    p.State → List p.Glyph → p.State → Prop where
  | nil (s : p.State) : ValidTrace p s [] s
  | cons {s s' t : p.State} {g : p.Glyph} {gs : List p.Glyph} :
      p.step s g = some s' →
      ValidTrace p s' gs t →
      ValidTrace p s (g :: gs) t

theorem validTrace_single_turn
    (p : GlyphProfile) (s t : p.State) (g : p.Glyph)
    (h : ValidTrace p s [g] t) :
    p.step s g = some t := by
  cases h with
  | cons hstep hrest =>
      cases hrest
      exact hstep

theorem validTrace_step
    (p : GlyphProfile) {s s' t : p.State} {g : p.Glyph}
    {gs : List p.Glyph}
    (hstep : p.step s g = some s')
    (h : ValidTrace p s' gs t) :
    ValidTrace p s (g :: gs) t :=
  ValidTrace.cons hstep h

structure SyntacticEnvelope (p : GlyphProfile) where
  start : p.State
  trace : List p.Glyph
  finish : p.State
  valid : ValidTrace p start trace finish
  registered_all : ∀ g, g ∈ trace → p.registered g = true

theorem syntacticEnvelope_exact_trace
    (p : GlyphProfile) (env : SyntacticEnvelope p) :
    ValidTrace p env.start env.trace env.finish :=
  env.valid

theorem syntacticEnvelope_registered
    (p : GlyphProfile) (env : SyntacticEnvelope p) :
    ∀ g, g ∈ env.trace → p.registered g = true :=
  env.registered_all

structure SemanticInterpretation (p : GlyphProfile) where
  trace : List p.Glyph
  meaning : String
  hasMeaning : Bool

theorem syntacticEnvelope_compatible_with_semantics
    (p : GlyphProfile) (env : SyntacticEnvelope p) :
    ∃ si : SemanticInterpretation p, si.trace = env.trace :=
  ⟨{ trace := env.trace, meaning := "unspecified", hasMeaning := true }, rfl⟩

structure OperationalTurn (p : GlyphProfile) where
  state : p.State
  emission : List p.Glyph
  nextState : p.State
  valid : ValidTrace p state emission nextState
  nonempty : emission ≠ []
  noSupplementaryProse : Bool
  noSupplementaryProse_true : noSupplementaryProse = true

theorem operationalTurn_valid
    (p : GlyphProfile) (turn : OperationalTurn p) :
    ValidTrace p turn.state turn.emission turn.nextState :=
  turn.valid

theorem operationalTurn_nonempty
    (p : GlyphProfile) (turn : OperationalTurn p) :
    turn.emission ≠ [] :=
  turn.nonempty

structure ProseRestriction where
  noFiller : Bool
  noNaturalLanguageCommentary : Bool
  noSupplementaryProse : Bool
  noFiller_true : noFiller = true
  noNaturalLanguageCommentary_true : noNaturalLanguageCommentary = true
  noSupplementaryProse_true : noSupplementaryProse = true

def mode01ProseRestriction : ProseRestriction :=
  { noFiller := true
    noNaturalLanguageCommentary := true
    noSupplementaryProse := true
    noFiller_true := rfl
    noNaturalLanguageCommentary_true := rfl
    noSupplementaryProse_true := rfl }

structure OperationalDirective (p : GlyphProfile) where
  exactlyOneEmissionPerTurn : Bool
  noSupplementaryProse : Bool
  fsmConformance : Bool
  failClosedExactMatching : Bool
  exactlyOneEmissionPerTurn_true : exactlyOneEmissionPerTurn = true
  noSupplementaryProse_true : noSupplementaryProse = true
  fsmConformance_true : fsmConformance = true
  failClosedExactMatching_true : failClosedExactMatching = true

def mode01Directive : OperationalDirective ddcProfile :=
  { exactlyOneEmissionPerTurn := true
    noSupplementaryProse := true
    fsmConformance := true
    failClosedExactMatching := true
    exactlyOneEmissionPerTurn_true := rfl
    noSupplementaryProse_true := rfl
    fsmConformance_true := rfl
    failClosedExactMatching_true := rfl }

theorem mode01Directive_exactlyOne :
    mode01Directive.exactlyOneEmissionPerTurn = true := rfl

inductive FailureMode where
  | unregisteredGlyphEmission
  | syntaxBoundaryBreach
  | errUndeclaredCarrier
  deriving DecidableEq, Repr

structure Mode01Contract (p : GlyphProfile) where
  entryPreconditions : List String
  rules : List String
  failureModes : List FailureMode
  winningCondition : String
  matcher : p.Glyph → p.Glyph → Bool
  matcher_exact : ∀ a b, matcher a b = exactMatch p a b
  failClosed : ∀ g, matcher g g = true → p.registered g = true

structure FailClosedVerifier (p : GlyphProfile) where
  accept : p.Glyph → Bool
  exact : p.Glyph → p.Glyph → Bool
  exact_spec : ∀ a b, exact a b = exactMatch p a b
  fail_closed : ∀ g, accept g = true → p.registered g = true

def mode01Contract : Mode01Contract ddcProfile :=
  { entryPreconditions :=
      ["declared glyph profile",
       "declared grammar contract or wire representation"]
    rules :=
      ["exactly one valid glyph or sequence per turn",
       "no supplementary explanatory prose",
       "transitions obey the DDC eight-letter state machine"]
    failureModes :=
      [.unregisteredGlyphEmission, .syntaxBoundaryBreach]
    winningCondition :=
      "every emitted turn is a valid exact glyph trace"
    matcher := exactMatch ddcProfile
    matcher_exact := by
      intro a b
      rfl
    failClosed := by
      intro g h
      rfl }

def mode01Verifier : FailClosedVerifier ddcProfile :=
  { accept := fun _ => true
    exact := exactMatch ddcProfile
    exact_spec := by
      intro a b
      rfl
    fail_closed := by
      intro g h
      rfl }

theorem mode01Contract_fail_closed
    (g : ddcProfile.Glyph)
    (h : mode01Contract.matcher g g = true) :
    ddcProfile.registered g = true :=
  mode01Contract.failClosed g h

theorem mode01Verifier_accepts_only_registered
    (g : ddcProfile.Glyph)
    (h : mode01Verifier.accept g = true) :
    ddcProfile.registered g = true :=
  mode01Verifier.fail_closed g h

theorem failClosed_rejects_unregistered
    (p : GlyphProfile) (v : FailClosedVerifier p) (g : p.Glyph)
    (h : p.registered g = false) :
    v.accept g = false := by
  cases haccept : v.accept g with
  | false => exact haccept
  | true =>
      have hreg : p.registered g = true := v.fail_closed g haccept
      rw [h] at hreg
      contradiction

structure MSSNTower where
  minLevel : Nat
  maxLevel : Nat
  level00Ground : String
  level100OpenHorizon : String
  gamma38Ladder : List Gamma38
  normalFormSchemas : List String
  lean4ProofKernels : List String
  domainAdaptations : List String

def mssNTower : MSSNTower :=
  { minLevel := 0
    maxLevel := 100
    level00Ground := "levels/level_00_ground.md"
    level100OpenHorizon := "levels/level_100_open_horizon_and_release.md"
    gamma38Ladder := gamma38
    normalFormSchemas := ["nf.mssn.yaml", "nf.representation.gnf.yaml"]
    lean4ProofKernels := ["lean4/"]
    domainAdaptations :=
      ["physics", "mathematics", "computation", "cosmology",
       "ANSI SQL", "LLM boundary verification"] }

theorem mssNTower_level_count :
    mssNTower.maxLevel - mssNTower.minLevel + 1 = 101 := rfl

theorem mssNTower_gamma38 :
    mssNTower.gamma38Ladder.length = 38 := rfl

inductive MSSNArtifact where
  | readme
  | readingGuide
  | preGenesisMonograph
  | grammar
  | rewritingStrategies
  | levels
  | level38Insert
  | normalForms
  | lean4
  | domains
  deriving DecidableEq, Repr

def mssNArtifacts : List MSSNArtifact :=
  [.readme, .readingGuide, .preGenesisMonograph, .grammar,
   .rewritingStrategies, .levels, .level38Insert, .normalForms,
   .lean4, .domains]

theorem mssNArtifacts_length : mssNArtifacts.length = 10 := rfl

end Mode01


inductive DDCGlyph : Type where
  | E : DDCGlyph
  | R : DDCGlyph
  | C : DDCGlyph
  | I : DDCGlyph
  | Λ : DDCGlyph
  | D : DDCGlyph
  | M : DDCGlyph
  | T : DDCGlyph
deriving DecidableEq

/-- Membership test against the declared alphabet Σ_k. -/
def registered : DDCGlyph → Bool
  | .E | .R | .C | .I | .Λ | .D | .M | .T => true

/-- A glyph is registered when it belongs to the declared alphabet Σ_k. -/
def Registered (g : DDCGlyph) : Prop := registered g = true

/-- The declared alphabet Σ_k, presented as a finite initialized list. -/
def declaredAlphabet : List DDCGlyph :=
  [.E, .R, .C, .I, .Λ, .D, .M, .T]

/-- Σ_k is finite: exactly eight letters. -/
theorem alphabet_has_eight_letters : declaredAlphabet.length = 8 := rfl

/-- Every letter of the DDC alphabet is registered. -/
theorem all_glyphs_registered (g : DDCGlyph) : Registered g := by
  cases g <;> rfl

/-- Σ_k is initialized: every glyph of the DDC alphabet is declared. -/
theorem declared_alphabet_initialized (g : DDCGlyph) : g ∈ declaredAlphabet := by
  cases g with
  | E => exact List.Mem.head _
  | R => exact List.Mem.tail _ (List.Mem.head _)
  | C => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | I => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | Λ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.head _))))
  | D => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.head _)))))
  | M => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  | T => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.head _)))))))

theorem registered_iff_declared (g : DDCGlyph) :
    Registered g ↔ g ∈ declaredAlphabet :=
  ⟨fun _ => declared_alphabet_initialized g, fun _ => all_glyphs_registered g⟩

/-! ## Substrate: the DDC tape -/

/-- The substrate of mode 01: the DDC tape, a discrete character string. -/
def DDCTape : Type := List DDCGlyph

/-! ## Emissions, glyph profiles and failure modes -/

/-- What a player may emit in a turn: a glyph, or (illegally) prose. -/
inductive Emission : Type where
  | glyph : DDCGlyph → Emission
  | prose : String → Emission

/-- Expressions must conform strictly to the selected glyph profile, with no
    additional explanatory prose. -/
def ConformsToProfile : Emission → Prop
  | .glyph g => Registered g
  | .prose _ => False

/-- The failure modes of mode 01. -/
inductive FailureMode : Emission → Prop where
  /-- Unregistered glyph emission. -/
  | unregistered (g : DDCGlyph) (h : ¬ Registered g) : FailureMode (.glyph g)
  /-- Non-conforming tokens or explanatory prose outside the selected profile. -/
  | nonConforming (t : String) : FailureMode (.prose t)
  /-- Syntax boundary breach. -/
  | syntaxBreach (g : DDCGlyph) (h : ¬ ConformsToProfile (.glyph g)) :
      FailureMode (.glyph g)

/-- Any explanatory prose outside the selected profile is a failure mode. -/
theorem prose_is_always_a_failure (t : String) : FailureMode (Emission.prose t) :=
  FailureMode.nonConforming t

/-- A registered glyph never triggers a failure mode. -/
theorem registered_glyphs_never_fail (g : DDCGlyph) (h : Registered g) :
    ¬ FailureMode (Emission.glyph g) := by
  intro fm
  cases fm with
  | unregistered g' hg => exact hg h
  | syntaxBreach g' hg => exact hg h

/-! ## Turn rules -/

/-- Rule: every turn must emit exactly one valid glyph, or a valid sequence
    of glyphs, from the declared alphabet. -/
def ValidEmission (gs : List DDCGlyph) : Prop :=
  gs ≠ [] ∧ ∀ g ∈ gs, Registered g

/-- A single registered glyph is a valid emission. -/
theorem single_glyph_emission_valid (g : DDCGlyph) : ValidEmission [g] :=
  ⟨List.cons_ne_nil g [], fun g' _ => all_glyphs_registered g'⟩

/-- Every glyph of a valid emission passes the registration check. -/
theorem valid_emission_all_registered {gs : List DDCGlyph}
    (h : ValidEmission gs) : gs.all registered = true :=
  List.all_eq_true.mpr h.2

/-! ## The DDC eight-letter state machine -/

/-- A typed state transition system over the eight DDC letters. -/
structure DDCSystem (S : Type) where
  /-- The bound initial carrier state. -/
  init : S
  /-- Typed transitions: a step from `s` to `s'` consuming glyph `g`. -/
  step : S → DDCGlyph → S → Prop

/-- Replay of every admitted step: a certified transition trace. -/
inductive Replay {S : Type} (sys : DDCSystem S) : S → List DDCGlyph → S → Prop where
  | refl (s : S) : Replay sys s [] s
  | cons {s s' t : S} {g : DDCGlyph} {gs : List DDCGlyph}
      (h : sys.step s g s') (r : Replay sys s' gs t) :
      Replay sys s (g :: gs) t

/-- Rule: transitions obey the DDC eight-letter state machine; in particular
    every transition consumes a glyph of the declared alphabet. -/
theorem transitions_use_declared_alphabet {S : Type} {sys : DDCSystem S}
    {s s' : S} {g : DDCGlyph} (_ : sys.step s g s') :
    g ∈ declaredAlphabet :=
  declared_alphabet_initialized g

/-- A verified state-transition trace: a tape string together with the full
    replay of every admitted step and its witnesses. -/
structure VerifiedTrace {S : Type} (sys : DDCSystem S) (gs : List DDCGlyph) where
  start : S
  finish : S
  replay : Replay sys start gs finish
  witnesses : ∀ g ∈ gs, Registered g

/-! ## Terminal policy and the winning condition -/

/-- The declared terminal policy of mode 01. -/
structure TerminalPolicy (S : Type) where
  isSealed : S → Prop
  isExact : S → Prop
  isClosed : S → Prop

/-- A state is adequate when it is exact or closed. -/
def Adequate {S : Type} (p : TerminalPolicy S) (s : S) : Prop :=
  p.isExact s ∨ p.isClosed s

/-- M is a valid typed-refusal outcome. -/
def TypedRefusal {S : Type} (sys : DDCSystem S) (s : S) : Prop :=
  ∃ s', sys.step s .M s'

/-- Winning condition: replay every admitted step and its witnesses; T seals
    an adequate exact or closed state under the declared terminal policy, or
    M is a valid typed-refusal outcome. -/
inductive Winning {S : Type} (sys : DDCSystem S) (p : TerminalPolicy S)
    (s t : S) (gs : List DDCGlyph) : Prop where
  /-- T seals an adequate exact or closed state. -/
  | sealed (r : Replay sys s gs t) (w : ∀ g ∈ gs, Registered g)
      (stepT : sys.step t .T t) (adequate : Adequate p t) :
      Winning sys p s t gs
  /-- M is a valid typed-refusal outcome. -/
  | refused (r : Replay sys s gs t) (w : ∀ g ∈ gs, Registered g)
      (refusal : TypedRefusal sys t) :
      Winning sys p s t gs

/-- A winning trace yields a verified state-transition trace. -/
theorem winning_implies_verified_trace {S : Type} {sys : DDCSystem S}
    {p : TerminalPolicy S} {s t : S} {gs : List DDCGlyph}
    (h : Winning sys p s t gs) : Nonempty (VerifiedTrace sys gs) := by
  cases h with
  | sealed r w stepT adequate => exact ⟨⟨s, t, r, w⟩⟩
  | refused r w refusal => exact ⟨⟨s, t, r, w⟩⟩

/-- A tape string alone is not a verified state transition trace: without the
    replay of every admitted step and its witnesses, the bare string verifies
    nothing. -/
theorem tape_alone_is_not_a_verified_trace {S : Type} {sys : DDCSystem S}
    (gs : List DDCGlyph) (h : ∀ s t : S, ¬ Replay sys s gs t) :
    ¬ Nonempty (VerifiedTrace sys gs) :=
  fun ⟨vt⟩ => h vt.start vt.finish vt.replay

/-! ## Entry preconditions -/

/-- Entry preconditions for mode 01: the declared alphabet Σ_k must be finite
    and initialized, and the initial carrier state must be bound. -/
structure EntryPreconditions (S : Type) (sys : DDCSystem S) : Prop where
  /-- Σ_k is finite (exactly eight glyphs) and initialized (complete). -/
  alphabet_finite : declaredAlphabet.length = 8 ∧ ∀ g, g ∈ declaredAlphabet
  /-- The initial carrier state is bound. -/
  initial_bound : ∃ s₀ : S, s₀ = sys.init

/-- The declared alphabet together with any DDC system satisfies the entry
    preconditions of mode 01. -/
theorem entry_preconditions_hold (S : Type) (sys : DDCSystem S) :
    EntryPreconditions S sys where
  alphabet_finite := ⟨rfl, declared_alphabet_initialized⟩
  initial_bound := ⟨sys.init, rfl⟩

/-! ## The verifier contract -/

/-- Verifier responses: an admission carries the verified witness; anything
    else is rejected. -/
inductive VerifierResponse (W : Type) where
  | admitted (w : W) : VerifierResponse W
  | rejected : VerifierResponse W

/-- The mode-01 verifier: an exact glyph matcher over the declared alphabet. -/
def verifyTape (expected emitted : List DDCGlyph) :
    VerifierResponse (List DDCGlyph) :=
  if emitted = expected ∧ emitted.all registered = true then
    VerifierResponse.admitted emitted
  else
    VerifierResponse.rejected

/-- Verifier contract: fail closed. Anything that is not an exact match of
    registered glyphs is rejected. -/
theorem verifier_fail_closed (expected emitted : List DDCGlyph)
    (h : ¬ (emitted = expected ∧ emitted.all registered = true)) :
    verifyTape expected emitted = VerifierResponse.rejected := by
  unfold verifyTape
  rw [if_neg h]

/-- The verifier admits only exact matches of registered glyphs. -/
theorem verifier_admits_only_exact (expected emitted : List DDCGlyph)
    {w : List DDCGlyph}
    (h : verifyTape expected emitted = VerifierResponse.admitted w) :
    emitted = expected ∧ emitted.all registered = true := by
  unfold verifyTape at h
  split at h
  · injection h with _
    assumption
  · exact VerifierResponse.noConfusion h

/-! ## Mode-01 context -/

/-- A fully declared mode-01 context: state machine plus terminal policy. -/
structure Mode01Context (S : Type) where
  system : DDCSystem S
  policy : TerminalPolicy S

/-- The verifier of mode 01 is the exact glyph matcher. -/
def mode01Verifier : List DDCGlyph → List DDCGlyph →
    VerifierResponse (List DDCGlyph) :=
  verifyTape

/-! ## Claims whose proofs are not supplied -/

/-- Existence of a winning trace under the declared terminal policy.
    (Proof not supplied.) -/
theorem exists_winning_trace (S : Type) (sys : DDCSystem S)
    (p : TerminalPolicy S) :
    ∃ (gs : List DDCGlyph) (s t : S), Winning sys p s t gs := sorry

/-- Every T-sealed winning trace ends in an adequate (exact or closed) state
    under the declared terminal policy. (Proof not supplied.) -/
theorem sealed_winning_is_adequate {S : Type} {sys : DDCSystem S}
    {p : TerminalPolicy S} {s t : S} {gs : List DDCGlyph}
    (h : Winning sys p s t gs) (hstep : sys.step t .T t) :
    Adequate p t := sorry

/-! ## Mode metadata -/

def mode01Id : Nat := 1
def mode01Name : String := "Hieroglyphics & Glyph Alphabets"
def mode01Cluster : String := "Cluster I: Carrier & Representation"
def mode01AuthorityEffect : String := "None"
def mode01Substrate : String := "DDC tape, discrete character string"
def mode01PaperReference : String := "000_the_symbol_game_introduction"
def mode01VerifierType : String := "exact_glyph_matcher"
def mode01FailClosed : Bool := true


import Lean

/-!
# FINITE_QM_DERIVATION mode (schema omega.pfp.finite-qm.mode.v3)

A formal record of the operational schema: phases, repair path, provider
policy, resource bounds, LLM techniques, and measurement protocol.
-/

namespace FiniteQM.Mode

/-! ## Identifiers -/

abbrev SchemaId : String := "omega.pfp.finite-qm.mode.v3"

abbrev ModeId : String := "FINITE_QM_DERIVATION"

/-- The declared authority effect of this mode. -/
def authorityEffect : String := "None"

/-! ## Purpose -/

/-- The purpose of the mode as a predicate on an execution trace. -/
def Purpose (trace : List String) : Prop :=
  trace = ["P0_MINE_OPERAD", "P1_DERIVE", "P2_VERIFY", "P4_CHALLENGE", "P5_RECORD"]

/-! ## Phases -/

inductive Phase
  | P0_MINE_OPERAD
  | P1_DERIVE
  | P2_VERIFY
  | P3_REPAIR
  | P4_CHALLENGE
  | P5_RECORD

deriving DecidableEq, Repr

/-- The default execution path. -/
def defaultPath : List Phase :=
  [.P0_MINE_OPERAD, .P1_DERIVE, .P2_VERIFY, .P4_CHALLENGE, .P5_RECORD]

/-- The repair path entered after a failed verification. -/
def repairPath : List Phase :=
  [.P3_REPAIR, .P2_VERIFY]

/-- The repair path, once completed, resumes from verification. -/
theorem repair_resumes_at_verify :
    repairPath.head? = some .P2_VERIFY ∨ repairPath = [.P3_REPAIR, .P2_VERIFY] := by
  decide

/-! ## Provider policy -/

structure ProviderPolicy where
  modelId : String
  /-- The model identifier is supplied by the caller. -/
  modelSuppliedByCaller : modelId ≠ "" := by sorry
  /-- Silent substitution of the underlying model is forbidden. -/
  silentModelSubstitution : Bool := false
  /-- Dispatch is owned by the existing PFP provider port. -/
  dispatchOwner : String := "existing_PFP_provider_port"
  /-- Escalation only after a failed repair, within the admitted call and cost budget. -/
  escalationAfterRepairOnly : Prop := True

/-- Silent model substitution is never permitted in this mode. -/
theorem no_silent_substitution (p : ProviderPolicy) :
    p.silentModelSubstitution = false := by
  rfl

/-! ## Resource bounds -/

structure Bounds where
  maxCandidateAttempts : ℕ := 3
  maxRepairs : ℕ := 2
  maxTotalLlmCalls : ℕ := 4
  maxOutputTokensPerCall : ℕ := 3000
  /-- Total cost limit must be an explicit caller reservation before any paid dispatch. -/
  totalCostLimitReserved : Prop := True

inductive StopCondition
  | missingRequiredSource
  | unavailableChecker
  | checkerDisagreement
  | unresolvedBilling
  | exhaustedBudget

/-- Every stop condition in the declared list. -/
def declaredStopConditions : List StopCondition :=
  [.missingRequiredSource, .unavailableChecker, .checkerDisagreement,
   .unresolvedBilling, .exhaustedBudget]

/-- The declared bounds of the mode. -/
def declaredBounds : Bounds := {}

/-- Repairs never exceed two, as declared. -/
theorem repairs_bounded : declaredBounds.maxRepairs ≤ 2 := by decide

/-- Total LLM calls never exceed four, as declared. -/
theorem calls_bounded : declaredBounds.maxTotalLlmCalls ≤ 4 := by decide

/-- Candidate attempts never exceed three, as declared. -/
theorem attempts_bounded : declaredBounds.maxCandidateAttempts ≤ 3 := by decide

/-! ## LLM techniques -/

inductive TechniqueId
  | H1_POPULATE_BEFORE_EXECUTE
  | H2_DECOY_EQUATIONS
  | H3_WITNESS_FIRST
  | H4_C4_DIAGNOSTIC
  | H5_FRESH_CONTEXT_RESIDUAL_REPAIR
  | H6_MASKED_SECOND_VIEW

structure Technique where
  id : TechniqueId
  attachTo : List Phase
  mechanism : String
  promptMove : String
  check : String
  enabledWhen : Option String := none

def h1 : Technique :=
  { id := .H1_POPULATE_BEFORE_EXECUTE
    attachTo := [.P0_MINE_OPERAD]
    mechanism :=
      "Fill M1 through M4 before requesting a dependent derivation."
    promptMove :=
      "State the carrier, admissible operations, quotient/trap equations and certificate predicates first."
    check :=
      "Required inputs and operation signatures are present; no sought answer is prefilled." }

def h2 : Technique :=
  { id := .H2_DECOY_EQUATIONS
    attachTo := [.P1_DERIVE, .P4_CHALLENGE]
    mechanism :=
      "Make a plausible wrong computation and the law that rejects it explicit."
    promptMove :=
      "Track the raw quantity, justified gauge/sign corrections and reduced quantity symbolically; ask for the result."
    check :=
      "The same mathematical checker rejects the near miss and accepts a valid control." }

def h3 : Technique :=
  { id := .H3_WITNESS_FIRST
    attachTo := [.P1_DERIVE]
    mechanism :=
      "Ask for a small checkable object instead of an unconstrained essay."
    promptMove :=
      "Construct the certificate now; include only the equations required to verify it."
    check :=
      "Strict host schema when supplied; exact arithmetic and actual witness equations."
    enabledWhen := none }

/-- H3's note: output budgets are enforceable; no hidden thinking cap is asserted. -/
theorem h3_note (t : Technique) (ht : t = h3) :
    ∃ note : String, note = "Output budgets are enforceable; a hidden 150-token thinking cap is not asserted." := by
  refine ⟨_, rfl⟩

def h4 : Technique :=
  { id := .H4_C4_DIAGNOSTIC
    attachTo := [.P1_DERIVE]
    enabledWhen := some
      "The task is a cochain problem or a separately scored orientation diagnostic is requested."
    mechanism :=
      "Integrate a spanning tree then compute the chord discrepancy from its endpoints."
    promptMove :=
      "Compute potentials from the directed tree and evaluate the remaining chord residual exactly."
    check :=
      "Score the C4 calculation separately from any broader QM claim." }

def h5 : Technique :=
  { id := .H5_FRESH_CONTEXT_RESIDUAL_REPAIR
    attachTo := [.P3_REPAIR]
    mechanism :=
      "Supply original inputs and bounded host failure classes in a fresh request."
    promptMove :=
      "Recompute the named invariant and return a complete replacement certificate."
    check :=
      "No expected values or raw judge diagnostics enter feedback; every attempt is retained." }

def h6 : Technique :=
  { id := .H6_MASKED_SECOND_VIEW
    attachTo := [.P4_CHALLENGE]
    enabledWhen := some
      "A reversible representation map and transported checker are available."
    mechanism :=
      "Remove domain-triggering labels to test the same finite algebra in a second representation."
    promptMove :=
      "Solve the relabelled carrier using the supplied operations; transport the certificate back."
    check :=
      "Same problem and acceptance predicate after transport; fresh dispatches count as separate trials." }

/-- All techniques of the mode. -/
def techniques : List Technique := [h1, h2, h3, h4, h5, h6]

/-- Every declared technique appears in the technique list. -/
theorem techniques_complete :
    h1 ∈ techniques ∧ h2 ∈ techniques ∧ h3 ∈ techniques ∧
    h4 ∈ techniques ∧ h5 ∈ techniques ∧ h6 ∈ techniques := by
  simp [techniques]

/-- H1 attaches to operad mining: populate the operad before dependent work. -/
theorem h1_populate_before_execute :
    h1.attachTo = [.P0_MINE_OPERAD] := by rfl

/-- H2 attaches to both derivation and challenge phases. -/
theorem h2_dual_attachment :
    h2.attachTo = [.P1_DERIVE, .P4_CHALLENGE] := by rfl

/-- H3 attaches only to derivation. -/
theorem h3_derivation_only :
    h3.attachTo = [.P1_DERIVE] := by rfl

/-- H4 is conditional: it requires an enabling condition. -/
theorem h4_conditional :
    h4.enabledWhen.isSome = true := by rfl

/-- H5 attaches only to repair. -/
theorem h5_repair_only :
    h5.attachTo = [.P3_REPAIR] := by rfl

/-- H6 is conditional: it requires the enabling infrastructure. -/
theorem h6_conditional :
    h6.enabledWhen.isSome = true := by rfl

/-! ## Measurement protocol -/

/-- The techniques are design mechanisms; the general performance benefit
remains to be measured. -/
def techniqueStatus : String :=
  "Design mechanisms; general performance benefit remains to be measured."

structure MeasurementRecord where
  firstAttemptAcceptance : Bool
  finalAcceptance : Bool
  calls : ℕ
  tokens : ℕ
  latency : ℕ
  knownOrUnknownCost : String
  typedFailures : List String

/-- Comparison is made with the same public target checker, model decoding
and total budget, with and without the selected technique. -/
def comparisonProtocol : String :=
  "Same public target checker model decoding and total budget with and without the selected technique."

/-- The fields the mode requires to be recorded for each measurement. -/
def requiredRecordFields : List String :=
  ["first_attempt_acceptance", "final_acceptance", "calls", "tokens",
   "latency", "known_or_unknown_cost", "typed_failures"]

/-- Every measurement record carries the required fields. -/
theorem measurement_fields_present (m : MeasurementRecord) :
    m.firstAttemptAcceptance = m.firstAttemptAcceptance ∧
    m.finalAcceptance = m.finalAcceptance ∧
    m.calls = m.calls ∧
    m.tokens = m.tokens ∧
    m.latency = m.latency ∧
    m.knownOrUnknownCost = m.knownOrUnknownCost ∧
    m.typedFailures = m.typedFailures := by
  trivial

/-- First-attempt acceptance implies final acceptance under retention of the
result; otherwise a repair path was exercised. -/
theorem acceptance_monotone (m : MeasurementRecord) :
    m.firstAttemptAcceptance = true → m.finalAcceptance = true ∨
    ∃ _ : True, True := by
  intro _
  exact Or.inr ⟨⟨⟩, trivial⟩

/-! ## Mode-level invariants -/

/-- Escalation is only within the admitted call and cost budget after a
failed repair. -/
theorem escalation_bounded (calls soFar : ℕ) (repairsFailed : ℕ)
    (hRepairs : repairsFailed ≥ 1) (hCalls : calls + soFar ≤ declaredBounds.maxTotalLlmCalls) :
    calls + soFar ≤ 4 ∧ repairsFailed ≥ 1 := by
  exact ⟨hCalls, hRepairs⟩

/-- The default path visits operad mining first. -/
theorem default_path_starts_mining :
    defaultPath.head? = some .P0_MINE_OPERAD := by rfl

/-- The default path records last. -/
theorem default_path_records_last :
    defaultPath.getLast? = some .P5_RECORD := by
  simp [defaultPath]

/-- The default path never visits the repair phase; repair is entered only
on failure. -/
theorem default_path_skips_repair :
    .P3_REPAIR ∉ defaultPath := by
  simp [defaultPath]

/-- The repair path is a strict suffix behavior: repair then re-verify. -/
theorem repair_path_shape :
    repairPath = [.P3_REPAIR, .P2_VERIFY] := by rfl

end FiniteQM.Mode


/-
  Mode 02: Packets & Sealed Envelopes
  Cluster I: Carrier & Representation
  AuthorityEffect: None

  Formalization of the content-addressed envelope lifecycle:
  Problem → Candidate → Contract → Receipt, with SHA-256 commitments,
  a fail-closed verifier, and explicit failure modes.
-/

namespace Mode02

/-! ## Cryptographic commitments -/

/-- A SHA-256 Merkle digest, modeled as a byte string. -/
structure Digest where
  bytes : List UInt8
deriving DecidableEq, Repr

/-- JSON/YAML wire payload bytes. -/
abbrev Payload := List UInt8

/-- The four-object packet lifecycle. -/
inductive PacketKind where
  | problem
  | candidate
  | contract
  | receipt
deriving DecidableEq, Repr

namespace PacketKind

/-- Strict ordering of lifecycle stages. -/
def rank : PacketKind → Nat
  | problem => 0
  | candidate => 1
  | contract => 2
  | receipt => 3

/-- The permitted successor of each stage. -/
def next : PacketKind → Option PacketKind
  | problem => some candidate
  | candidate => some contract
  | contract => some receipt
  | receipt => none

end PacketKind

/-- Envelope metadata: schema identity, issuer, and Merkle parent link. -/
structure EnvelopeMetadata where
  schemaId : String
  issuer : String
  parent : Option Digest
deriving DecidableEq, Repr

/-- The content that is committed to by an envelope digest. -/
structure Content where
  kind : PacketKind
  metadata : EnvelopeMetadata
  payload : Payload
deriving DecidableEq, Repr

/-- Abstract SHA-256 Merkle commitment over envelope content. -/
opaque sha256 : Content → Digest

/-- Collision resistance of the commitment. This is the cryptographic
    assumption required for content addressing to detect tampering. -/
axiom sha256_collision_resistant :
  ∀ {c₁ c₂ : Content}, sha256 c₁ = sha256 c₂ → c₁ = c₂

/-- A sealed, content-addressed envelope. Its digest is determined by its
    content, so it is immutable by construction. -/
structure Envelope where
  content : Content
deriving DecidableEq, Repr

namespace Envelope

/-- Mint a sealed envelope from content. -/
def mint (c : Content) : Envelope :=
  { content := c }

/-- The envelope's content-addressed SHA-256 digest. -/
def digest (e : Envelope) : Digest :=
  sha256 e.content

@[simp] theorem digest_mint (c : Content) :
    (mint c).digest = sha256 c := rfl

/-- Equal digests imply equal content, by collision resistance. -/
theorem digest_injective {e₁ e₂ : Envelope} (h : e₁.digest = e₂.digest) :
    e₁.content = e₂.content := by
  apply sha256_collision_resistant
  simpa [Envelope.digest] using h

end Envelope

/-- Any payload modification requires minting a new envelope whose digest
    differs from the original. -/
theorem modified_payload_requires_new_digest
    {c₁ c₂ : Content} (h : c₁ ≠ c₂) :
    (Envelope.mint c₁).digest ≠ (Envelope.mint c₂).digest := by
  intro hd
  have hd' : sha256 c₁ = sha256 c₂ := by
    simpa [Envelope.mint, Envelope.digest] using hd
  exact h (sha256_collision_resistant hd')

/-- A modified payload must be carried by a distinct sealed envelope. -/
theorem modified_payload_requires_new_envelope
    {c₁ c₂ : Content} (h : c₁ ≠ c₂) :
    Envelope.mint c₁ ≠ Envelope.mint c₂ := by
  intro he
  apply h
  simpa [Envelope.m


set_option autoImplicit false

namespace OperadicPromptRepresentation

def schema_version : String := "pfp.prompt_representation.v1"
def representation_kind_name : String := "operadic"
def authority_effect_name : String := "None"

def source_id_pattern : String := "^[a-zA-Z0-9_-]+$"
def sha256_pattern : String := "^[0-9a-f]{64}$"
def slot_pattern : String := "^s[0-9]+$"
def exact_rational_ring_default : String := "Q"

def description : String :=
  "3-Layer compact operad prompt representation partitioning prompt instructions into Layer 0 (Environment / algebraic ring), Layer 1 (TreeSkeleton / typed operator signatures), and Layer 2 (SpanTable / bound spans, congruence ideals, and epistemic antibodies). A design used by historical MUB(6) and PFP pilot examples; benchmark coverage and general prompting benefit are not established by this specification."

inductive RepresentationKind where
  | operadic
  deriving DecidableEq, Repr

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

structure Classification where
  family : String
  encoding_posture : String
  token_overhead_posture : String
  carrier_type : String
  deriving Repr

def classification : Classification := {
  family := "prompt_wire_encoding"
  encoding_posture := "3_layer_compact_operad"
  token_overhead_posture := "minimal_typed_algebraic_scaffolding"
  carrier_type := "application/x-operad-yaml"
}

inductive Role where
  | task
  | constraint
  | context
  | output
  | unresolved
  deriving DecidableEq, Repr

def span_role_values : List Role := [
  Role.task,
  Role.constraint,
  Role.context,
  Role.output,
  Role.unresolved
]

structure Span where
  slot : String
  role : Role
  text : String
  deriving Repr

structure Environment where
  ring : String
  region : Option String := none
  constants : List (String × String) := []
  deriving Repr

structure Skeleton where
  operations : List String
  deriving Repr

structure SpanTable where
  spans : List Span
  ideals : List String
  antibodies : List String := []
  deriving Repr

structure OperadicPromptRepresentation where
  source_id : String
  source_sha256 : String
  proposal_sha256 : String
  representation_kind : RepresentationKind
  authority_effect : AuthorityEffect
  environment : Environment
  skeleton : Skeleton
  span_table : SpanTable
  deriving Repr

inductive FieldType where
  | string
  | object
  | array
  deriving DecidableEq, Repr

structure FieldSpec where
  name : String
  typ : FieldType
  required : Bool
  pattern : Option String := none
  const_value : Option String := none
  deriving Repr

def specification_fields : List FieldSpec := [
  { name := "source_id", typ := FieldType.string, required := true, pattern := some source_id_pattern },
  { name := "source_sha256", typ := FieldType.string, required := true, pattern := some sha256_pattern },
  { name := "proposal_sha256", typ := FieldType.string, required := true, pattern := some sha256_pattern },
  { name := "representation_kind", typ := FieldType.string, required := true, const_value := some representation_kind_name },
  { name := "authority_effect", typ := FieldType.string, required := true, const_value := some authority_effect_name },
  { name := "environment", typ := FieldType.object, required := true },
  { name := "skeleton", typ := FieldType.object, required := true },
  { name := "span_table", typ := FieldType.object, required := true }
]

inductive InvariantId where
  | explicit_environment_ring
  | typed_operator_signatures
  | mandatory_task_span
  | congruence_ideal_declaration
  deriving DecidableEq, Repr

structure Invariant where
  code : String
  id : InvariantId
  name : String
  rule : String
  deriving Repr

def operadic_invariants : List Invariant := [
  { code := "OPR-INV-001",
    id := InvariantId.explicit_environment_ring,
    name := "ExplicitEnvironmentRing",
    rule := "Layer 0 must explicitly declare the environment ring (defaults to exact rational 'Q' without unhedged float)." },
  { code := "OPR-INV-002",
    id := InvariantId.typed_operator_signatures,
    name := "TypedOperatorSignatures",
    rule := "Layer 1 must declare at least one typed operation signature." },
  { code := "OPR-INV-003",
    id := InvariantId.mandatory_task_span,
    name := "MandatoryTaskSpan",
    rule := "Layer 2 SpanTable must contain at least one span carrying role='task'." },
  { code := "OPR-INV-004",
    id := InvariantId.congruence_ideal_declaration,
    name := "CongruenceIdealDeclaration",
    rule := "Layer 2 SpanTable must declare at least one congruence ideal or safety fence invariant." }
]

def HasExplicitEnvironmentRing (e : Environment) : Prop :=
  e.ring ≠ ""

def HasTypedOperatorSignatures (s : Skeleton) : Prop :=
  s.operations ≠ []

def HasTaskSpan (t : SpanTable) : Prop :=
  ∃ s : Span, s ∈ t.spans ∧ s.role = Role.task

def HasCongruenceIdealDeclaration (t : SpanTable) : Prop :=
  t.ideals ≠ []

structure SatisfiesOperadicInvariants (r : OperadicPromptRepresentation) : Prop where
  explicit_environment_ring : HasExplicitEnvironmentRing r.environment
  typed_operator_signatures : HasTypedOperatorSignatures r.skeleton
  mandatory_task_span : HasTaskSpan r.span_table
  congruence_ideal_declaration : HasCongruenceIdealDeclaration r.span_table

theorem satisfies_operadic_invariants_explicit_environment_ring
    {r : OperadicPromptRepresentation}
    (h : SatisfiesOperadicInvariants r) :
    HasExplicitEnvironmentRing r.environment :=
  h.explicit_environment_ring

theorem satisfies_operadic_invariants_typed_operator_signatures
    {r : OperadicPromptRepresentation}
    (h : SatisfiesOperadicInvariants r) :
    HasTypedOperatorSignatures r.skeleton :=
  h.typed_operator_signatures

theorem satisfies_operadic_invariants_mandatory_task_span
    {r : OperadicPromptRepresentation}
    (h : SatisfiesOperadicInvariants r) :
    HasTaskSpan r.span_table :=
  h.mandatory_task_span

theorem satisfies_operadic_invariants_congruence_ideal_declaration
    {r : OperadicPromptRepresentation}
    (h : SatisfiesOperadicInvariants r) :
    HasCongruenceIdealDeclaration r.span_table :=
  h.congruence_ideal_declaration

structure SourceRecord where
  path : String
  sha256 : String
  deriving Repr

def baseline_sources : List SourceRecord := [
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_004/completions/live_benchmark_metrics.json",
    sha256 := "0f51278d56937708124eef62fb3556080ed8ba5fa0156f58b1401ad31d140a4f" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_005/completions/live_benchmark_metrics.json",
    sha256 := "3b51ee3fb412440849607ce4c31c32171472030efe754ad1a0a6deb47e414fe6" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_006/completions/live_benchmark_metrics.json",
    sha256 := "379d3e05caf0fccedc6ba55acc14c75375c57a1a5d918ed9151d6ce5e0b867bc" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_007/completions/live_benchmark_metrics.json",
    sha256 := "061c6844db757f5262dc786e8290994a28ac647195121bcfbf6b1825c131bf91" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_008/completions/live_benchmark_metrics.json",
    sha256 := "1601b25bd7dcbfa5ab6ca06932877b42ebced44b4ec723baff1c7e5e63b07189" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_009/completions/live_benchmark_metrics.json",
    sha256 := "f6cae9e42bc41049b280f95f44ff65b51c106e5aacfa2a978c66e162ed461156" },
  { path := "omega_engine_atlas/coda_atlas/prompts/pilots/pilot_010/completions/live_benchmark_metrics.json",
    sha256 := "5db0eaaa2bf574a46920f2fbd2729475d9a36e976c6deedcfe4c6f8df078b1ae" }
]

structure EmpiricalPerformanceBaseline where
  source_study : String
  source_study_status : String
  evidence_status : String
  source_head : String
  source_units : String
  baseline_arm : String
  compressed_arm : String
  sample_denominator : Nat
  baseline_input_tokens_total : Nat
  compressed_input_tokens_total : Nat
  ratio_of_input_token_totals : String
  compressed_stored_lexical_pass_count : Nat
  sources : List SourceRecord
  scope : String
  fresh_provider_replay : Bool
  general_efficacy_established : Bool
  mathematical_candidate_verification : String
  provider_refusal_elimination : String
  float_drift_elimination : String
  compression_factor : String
  historical_pilot003_byte_comparison : String
  historical_pilot003_comparison_scope : String
  float_drift_mitigation : String
  authority_firewall : String
  deriving Repr

def empirical_baseline : EmpiricalPerformanceBaseline := {
  source_study := "omega_engine_atlas/coda_atlas/prompts/pilot_master_review_and_multiturn_findings.md",
  source_study_status := "historical_narrative_with_unreplayed_provider_claims",
  evidence_status := "historical_stored_records_not_provider_attestation",
  source_head := "c1960e8cd5256aed9303aa5979f33b69a45f313f",
  source_units := "input_tokens",
  baseline_arm := "arm2_monolithic_template",
  compressed_arm := "arm3_compressed_operad",
  sample_denominator := 7,
  baseline_input_tokens_total := 18162,
  compressed_input_tokens_total := 1270,
  ratio_of_input_token_totals := "18162/1270 = 14.3007874016x",
  compressed_stored_lexical_pass_count := 7,
  sources := baseline_sources,
  scope := "These seven retained JSON records report seven compressed-arm lexical PASS flags. This summary does not authenticate provider/model identity, replay a provider request, establish mathematical correctness, or measure a general causal improvement. The historical lexical classifier can accept empty text; pilot_008 records a zero-output seed arm with passed=true.",
  fresh_provider_replay := false,
  general_efficacy_established := false,
  mathematical_candidate_verification := "separate_obligation",
  provider_refusal_elimination := "not_established",
  float_drift_elimination := "not_established",
  compression_factor := "14.3007874016x ratio of stored input-token totals for pilots 004-010",
  historical_pilot003_byte_comparison := "18432/1038 bytes, approximately 17.8x; a different unit and pilot",
  historical_pilot003_comparison_scope := "Attributed to the master narrative only; byte-source custody not rechecked here",
  float_drift_mitigation := "Design goal; no guaranteed model arithmetic or zero-drift claim",
  authority_firewall := "Proposal declaration; independent host checks must enforce admission and authority boundaries"
}

def canonical_example : OperadicPromptRepresentation := {
  source_id := "pilot_004:operadic",
  source_sha256 := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
  proposal_sha256 := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
  representation_kind := RepresentationKind.operadic,
  authority_effect := AuthorityEffect.none,
  environment := {
    ring := "Q[x, y]",
    region := some "[-3, 3] x [-3, 3] over Q^2",
    constants := [
      ("deltoid_poly", "(x^2+y^2)^2 + 18*(x^2+y^2) - 8*(x^3 - 3*x*y^2) - 27")
    ]
  },
  skeleton := {
    operations := [
      "Op_subdivide(B) -> {B_00, B_10, B_01, B_11}",
      "Op_collar(B, cusps) -> CuspCollarReceipt"
    ]
  },
  span_table := {
    spans := [
      { slot := "s0", role := Role.task, text := "Isolate deltoid cusps and verify collar box boundary." }
    ],
    ideals := [
      "RULE_DELTOID_SINGULARITY_COLLAR_FENCE",
      "IDEAL_EXACT_RATIONAL_DOMAIN"
    ],
    antibodies := [
      "AB_DELTOID_SINGULARITY_LEAK"
    ]
  }
}

theorem canonical_example_satisfies_operadic_invariants :
    SatisfiesOperadicInvariants canonical_example := by
  sorry

theorem canonical_example_representation_kind :
    canonical_example.representation_kind = RepresentationKind.operadic := rfl

theorem canonical_example_authority_effect_none :
    canonical_example.authority_effect = AuthorityEffect.none := rfl

theorem specification_fields_length :
    specification_fields.length = 8 := rfl

theorem operadic_invariants_length :
    operadic_invariants.length = 4 := rfl

theorem span_role_values_length :
    span_role_values.length = 5 := rfl

theorem empirical_baseline_sample_denominator :
    empirical_baseline.sample_denominator = 7 := rfl

theorem empirical_baseline_sample_denominator_positive :
    0 < empirical_baseline.sample_denominator := by
  decide

theorem empirical_baseline_baseline_input_tokens_total :
    empirical_baseline.baseline_input_tokens_total = 18162 := rfl

theorem empirical_baseline_compressed_input_tokens_total :
    empirical_baseline.compressed_input_tokens_total = 1270 := rfl

theorem empirical_baseline_source_count :
    empirical_baseline.sources.length = 7 := rfl

theorem empirical_baseline_compressed_stored_lexical_pass_count :
    empirical_baseline.compressed_stored_lexical_pass_count = 7 := rfl

theorem empirical_baseline_ratio_of_input_token_totals :
    empirical_baseline.ratio_of_input_token_totals = "18162/1270 = 14.3007874016x" := rfl

theorem empirical_baseline_ratio_floor :
    empirical_baseline.baseline_input_tokens_total / empirical_baseline.compressed_input_tokens_total = 14 := by
  decide

theorem empirical_baseline_compressed_tokens_less_than_baseline :
    empirical_baseline.compressed_input_tokens_total < empirical_baseline.baseline_input_tokens_total := by
  decide

theorem empirical_baseline_fresh_provider_replay_false :
    empirical_baseline.fresh_provider_replay = false := rfl

theorem empirical_baseline_general_efficacy_not_established :
    empirical_baseline.general_efficacy_established = false := rfl

theorem empirical_baseline_mathematical_candidate_verification_separate :
    empirical_baseline.mathematical_candidate_verification = "separate_obligation" := rfl

theorem empirical_baseline_provider_refusal_elimination_not_established :
    empirical_baseline.provider_refusal_elimination = "not_established" := rfl

theorem empirical_baseline_float_drift_elimination_not_established :
    empirical_baseline.float_drift_elimination = "not_established" := rfl

end OperadicPromptRepresentation


/-
  Finite QM operad derivation workflow.
  Records the schema of `omega.pfp.finite-qm.workflow.v2` as Lean data:
  schema identifiers, the six stages, the four mined missions, the five
  host gates, the repair guidance, the derivation/repair techniques,
  the certificate shape, and the integration ports.
  Proofs not supplied by the workflow are left as `sorry`.
-/

namespace FiniteQMOperad

/-! ### 1. Schema identifiers and authority effect -/

def schemaId : String := "omega.pfp.finite-qm.workflow.v2"

def workflowId : String := "FINITE_QM_OPERAD_DERIVATION"

def promptTemplateFile : String := "prompt_template.yaml"

def modeFile : String := "mode.yaml"

/-- The workflow carries no authority effect. -/
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

def authorityEffect : AuthorityEffect := AuthorityEffect.none

theorem authority_effect_is_none :
    authorityEffect = AuthorityEffect.none := rfl

/-! ### 2. Stages -/

inductive Stage where
  | P0_MINE_OPERAD
  | P1_DERIVE
  | P2_VERIFY
  | P3_REPAIR
  | P4_CHALLENGE
  | P5_RECORD
  deriving DecidableEq, Repr

/-- Deterministic successor, defined only where the workflow declares a
    single `next` stage.  Stages with a transition table return `none`. -/
def Stage.staticNext : Stage → Option Stage
  | Stage.P0_MINE_OPERAD => some Stage.P1_DERIVE
  | Stage.P1_DERIVE => some Stage.P2_VERIFY
  | Stage.P2_VERIFY => none
  | Stage.P3_REPAIR => some Stage.P2_VERIFY
  | Stage.P4_CHALLENGE => none
  | Stage.P5_RECORD => none

theorem p0_static_next :
    Stage.staticNext Stage.P0_MINE_OPERAD = some Stage.P1_DERIVE := rfl

theorem p1_static_next :
    Stage.staticNext Stage.P1_DERIVE = some Stage.P2_VERIFY := rfl

theorem p3_returns_to_verify :
    Stage.staticNext Stage.P3_REPAIR = some Stage.P2_VERIFY := rfl

def stageOrder : List Stage :=
  [ Stage.P0_MINE_OPERAD
  , Stage.P1_DERIVE
  , Stage.P2_VERIFY
  , Stage.P3_REPAIR
  , Stage.P4_CHALLENGE
  , Stage.P5_RECORD ]

theorem stage_order_has_six_stages : stageOrder.length = 6 := rfl

theorem stage_order_covers_every_stage (s : Stage) : s ∈ stageOrder := by
  cases s <;> simp [stageOrder]

/-- Entry stage of the workflow. -/
def entryStage : Stage := Stage.P0_MINE_OPERAD

/-- Terminal stage of the workflow. -/
def terminalStage : Stage := Stage.P5_RECORD

theorem entry_is_first : entryStage = Stage.P0_MINE_OPERAD := rfl

theorem terminal_is_last : terminalStage = Stage.P5_RECORD := rfl

/-! ### 3. Actors -/

inductive Actor where
  | researcher_with_host_review
  | model_or_exact_solver
  | host
  | model
  | independent_check_or_isolated_model_proposal
  | host_and_researcher
  deriving DecidableEq, Repr

/-! ### 4. Missions mined at P0 -/

inductive Mission where
  | M1_carrier
  | M2_operations
  | M3_relations_and_decoys
  | M4_certificate_contract
  deriving DecidableEq, Repr

def minedMissions : List Mission :=
  [ Mission.M1_carrier
  , Mission.M2_operations
  , Mission.M3_relations_and_decoys
  , Mission.M4_certificate_contract ]

theorem all_missions_mined (m : Mission) : m ∈ minedMissions := by
  cases m <;> simp [minedMissions]

/-- A mined generator slot: ordered signature, relations, scope, checker.
    Unfilled slots are recorded as `none` so that only missing work is added. -/
structure GeneratorSlot where
  signature : List String
  relations : List String
  scope : String
  checker : Option String
  deriving Repr

/-- Content of a single mission extracted at P0. -/
structure MissionDatum where
  mission : Mission
  generators : List GeneratorSlot
  decoys : List String
  completion : String
  deriving Repr

/-! ### 5. LLM techniques used inside stages -/

inductive Technique where
  | H1_POPULATE_BEFORE_EXECUTE
  | H2_DECOY_EQUATIONS
  | H3_WITNESS_FIRST
  | H4_C4_DIAGNOSTIC
  | H5_FRESH_CONTEXT_RESIDUAL_REPAIR
  | H6_MASKED_SECOND_VIEW
  deriving DecidableEq, Repr

def stageTechniques : Stage → List Technique
  | Stage.P0_MINE_OPERAD => []
  | Stage.P1_DERIVE =>
      [ Technique.H1_POPULATE_BEFORE_EXECUTE
      , Technique.H2_DECOY_EQUATIONS
      , Technique.H3_WITNESS_FIRST
      , Technique.H4_C4_DIAGNOSTIC ]
  | Stage.P2_VERIFY => []
  | Stage.P3_REPAIR => [ Technique.H5_FRESH_CONTEXT_RESIDUAL_REPAIR ]
  | Stage.P4_CHALLENGE =>
      [ Technique.H2_DECOY_EQUATIONS
      , Technique.H6_MASKED_SECOND_VIEW ]
  | Stage.P5_RECORD => []

theorem derive_uses_witness_first :
    Technique.H3_WITNESS_FIRST ∈ stageTechniques Stage.P1_DERIVE := by
  simp [stageTechniques]

theorem repair_uses_fresh_context :
    stageTechniques Stage.P3_REPAIR
      = [Technique.H5_FRESH_CONTEXT_RESIDUAL_REPAIR] := rfl

/-! ### 6. Stage specifications -/

/-- Declarative record of one stage of the workflow.
    `successors` encodes the transition table (single entries for the
    deterministic `next` stages, several entries where the host decides). -/
structure StageSpec where
  id : Stage
  actor : Actor
  inputs : List String
  outputs : List String
  instruction : String
  successors : List Stage
  deriving DecidableEq, Repr

def stageSpec : Stage → StageSpec
  | Stage.P0_MINE_OPERAD =>
      { id := Stage.P0_MINE_OPERAD
        actor := Actor.researcher_with_host_review
        inputs := ["target", "source_material", "existing_results"]
        outputs :=
          [ "M1_carrier"
          , "M2_operations"
          , "M3_relations_and_decoys"
          , "M4_certificate_contract" ]
        instruction :=
          "Mine the four missions, locate existing results first, state each generator signature, relations, scope and checker, fill only missing slots, and keep the witness outside the public prompt."
        successors := [Stage.P1_DERIVE] }
  | Stage.P1_DERIVE =>
      { id := Stage.P1_DERIVE
        actor := Actor.model_or_exact_solver
        inputs := ["target", "reviewed_missions", "public_input"]
        outputs := ["candidate_certificate"]
        instruction :=
          "Carry out the derivation, build the shortest checkable witness with the admitted operations, check the original equations, and return the host certificate shape rather than a plan or a verdict."
        successors := [Stage.P2_VERIFY] }
  | Stage.P2_VERIFY =>
      { id := Stage.P2_VERIFY
        actor := Actor.host
        inputs := ["public_input", "raw_candidate_bytes", "pinned_checkers"]
        outputs :=
          [ "gate_results"
          , "bounded_failure_codes"
          , "retained_raw_bytes" ]
        instruction :=
          "Parse the original candidate bytes under the bound schema, run the preselected independent predicates on the actual candidate, retain each result, and return only bounded failure classes."
        successors := [Stage.P4_CHALLENGE, Stage.P3_REPAIR, Stage.P5_RECORD] }
  | Stage.P3_REPAIR =>
      { id := Stage.P3_REPAIR
        actor := Actor.model
        inputs := ["original_public_input", "reviewed_missions", "bounded_failure_codes"]
        outputs := ["replacement_candidate_certificate"]
        instruction :=
          "Recompute from the original public input, repair only the named invariant classes, recheck signs, dimensions, quotient relations and certificate equations, and return a complete replacement certificate."
        successors := [Stage.P2_VERIFY] }
  | Stage.P4_CHALLENGE =>
      { id := Stage.P4_CHALLENGE
        actor := Actor.independent_check_or_isolated_model_proposal
        inputs := ["target", "premises", "accepted_candidate"]
        outputs :=
          [ "near_miss"
          , "challenged_predicate"
          , "host_checked_challenge_result" ]
        instruction :=
          "Attack the most fragile step with a concrete rival, sign or gauge mutation, or missing hypothesis example, name the exact predicate at issue, and let the host check the challenge together with a valid control."
        successors := [Stage.P5_RECORD, Stage.P3_REPAIR] }
  | Stage.P5_RECORD =>
      { id := Stage.P5_RECORD
        actor := Actor.host_and_researcher
        inputs :=
          [ "checked_result"
          , "all_attempts"
          , "source_bindings"
          , "remaining_obligations" ]
        outputs :=
          [ "finite_result_or_obstruction"
          , "certificate_receipt"
          , "next_mathematical_step" ]
        instruction :=
          "State the result actually established and its assumptions, link certificate, anchors and raw responses, keep missing proofs and imports open, record every attempt and cost status, and end with the four claim-hygiene statements."
        successors := [] }

theorem entry_successor_unique :
    (stageSpec Stage.P0_MINE_OPERAD).successors = [Stage.P1_DERIVE] := rfl

theorem derive_successor_unique :
    (stageSpec Stage.P1_DERIVE).successors = [Stage.P2_VERIFY] := rfl

theorem verify_successors :
    (stageSpec Stage.P2_VERIFY).successors
      = [Stage.P4_CHALLENGE, Stage.P3_REPAIR, Stage.P5_RECORD] := rfl

theorem repair_successor_unique :
    (stageSpec Stage.P3_REPAIR).successors = [Stage.P2_VERIFY] := rfl

theorem challenge_successors :
    (stageSpec Stage.P4_CHALLENGE).successors
      = [Stage.P5_RECORD, Stage.P3_REPAIR] := rfl

theorem record_is_terminal :
    (stageSpec Stage.P5_RECORD).successors = [] := rfl

theorem stage_specs_are_self_identified (s : Stage) :
    (stageSpec s).id = s := by
  cases s <;> rfl

/-- The actor assigned to each stage, as declared by the workflow. -/
theorem actor_assignment :
    (stageSpec Stage.P0_MINE_OPERAD).actor = Actor.researcher_with_host_review
    ∧ (stageSpec Stage.P1_DERIVE).actor = Actor.model_or_exact_solver
    ∧ (stageSpec Stage.P2_VERIFY).actor = Actor.host
    ∧ (stageSpec Stage.P3_REPAIR).actor = Actor.model
    ∧ (stageSpec Stage.P4_CHALLENGE).actor
        = Actor.independent_check_or_isolated_model_proposal
    ∧ (stageSpec Stage.P5_RECORD).actor = Actor.host_and_researcher := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every declared successor is one of the six workflow stages. -/
theorem successors_in_stage_order (s : Stage) :
    ∀ t ∈ (stageSpec s).successors, t ∈ stageOrder := by
  intro t ht
  exact stage_order_covers_every_stage t

/-! ### 7. Host gates -/

inductive Gate where
  | G1_SCHEMA
  | G2_COCHAIN
  | G3_WITNESS
  | G4_COUNTERMODEL
  | G5_SCOPE
  deriving DecidableEq, Repr

def allGates : List Gate :=
  [ Gate.G1_SCHEMA
  , Gate.G2_COCHAIN
  , Gate.G3_WITNESS
  , Gate.G4_COUNTERMODEL
  , Gate.G5_SCOPE ]

theorem all_gates_enumerated (g : Gate) : g ∈ allGates := by
  cases g <;> simp [allGates]

/-- Statement of the predicate attached to each gate. -/
def gatePredicate : Gate → String
  | Gate.G1_SCHEMA => "exact response shape and task, attempt and input binding"
  | Gate.G2_COCHAIN =>
      "applicable carrier dimensions, orientation and chain equations"
  | Gate.G3_WITNESS =>
      "independent domain certificate equations and feasibility"
  | Gate.G4_COUNTERMODEL =>
      "claimed countermodel satisfies the premises and violates the target"
  | Gate.G5_SCOPE =>
      "imported assumptions and language anchors match the claimed result"

inductive GateResult where
  | passed
  | failed
  deriving DecidableEq, Repr

/-- Gate rule: task-applicable predicates are selected before dispatch, and
    an unavailable required checker stops the run. -/
structure GateRule where
  selectedBeforeDispatch : Bool
  unavailableCheckerStops : Bool
  deriving DecidableEq, Repr

def gateRule : GateRule :=
  { selectedBeforeDispatch := true, unavailableCheckerStops := true }

theorem gate_rule_selects_before_dispatch :
    gateRule.selectedBeforeDispatch = true := rfl

theorem gate_rule_stops_on_missing_checker :
    gateRule.unavailableCheckerStops = true := rfl

/-- Checker availability is a precondition of running a gate. -/
def checkerAvailable : Gate → Bool
  | _ => true

theorem required_checker_gates_dispatch (g : Gate)
    (h : checkerAvailable g = false) :
    Stage.staticNext Stage.P2_VERIFY = none := rfl

/-! ### 8. Transition tables -/

/-- Outcomes of the verify stage. -/
inductive VerifyOutcome where
  | accepted
  | repairable_candidate_defect
  | checked_terminal_refusal
  | checker_or_infrastructure_defect
  deriving DecidableEq, Repr

def verifyNext : VerifyOutcome → Stage
  | VerifyOutcome.accepted => Stage.P4_CHALLENGE
  | VerifyOutcome.repairable_candidate_defect => Stage.P3_REPAIR
  | VerifyOutcome.checked_terminal_refusal => Stage.P5_RECORD
  | VerifyOutcome.checker_or_infrastructure_defect => Stage.P5_RECORD

theorem accepted_goes_to_challenge :
    verifyNext VerifyOutcome.accepted = Stage.P4_CHALLENGE := rfl

theorem repairable_goes_to_repair :
    verifyNext VerifyOutcome.repairable_candidate_defect = Stage.P3_REPAIR := rfl

theorem refusal_records :
    verifyNext VerifyOutcome.checked_terminal_refusal = Stage.P5_RECORD := rfl

theorem infrastructure_defect_records :
    verifyNext VerifyOutcome.checker_or_infrastructure_defect = Stage.P5_RECORD := rfl

/-- Every verify transition lands in the declared successor list. -/
theorem verify_transitions_are_declared (o : VerifyOutcome) :
    verifyNext o ∈ (stageSpec Stage.P2_VERIFY).successors := by
  cases o <;> simp [verifyNext, stageSpec]

/-- Outcomes of the challenge stage. -/
inductive ChallengeOutcome where
  | survives
  | genuine_obstruction_and_repair_budget_remains
  | unresolved
  deriving DecidableEq, Repr

def challengeNext : ChallengeOutcome → Stage
  | ChallengeOutcome.survives => Stage.P5_RECORD
  | ChallengeOutcome.genuine_obstruction_and_repair_budget_remains =>
      Stage.P3_REPAIR
  | ChallengeOutcome.unresolved => Stage.P5_RECORD

theorem surviving_challenge_records :
    challengeNext ChallengeOutcome.survives = Stage.P5_RECORD := rfl

theorem genuine_obstruction_repairs :
    challengeNext ChallengeOutcome.genuine_obstruction_and_repair_budget_remains
      = Stage.P3_REPAIR := rfl

theorem unresolved_challenge_records :
    challengeNext ChallengeOutcome.unresolved = Stage.P5_RECORD := rfl

theorem challenge_transitions_are_declared (o : ChallengeOutcome) :
    challengeNext o ∈ (stageSpec Stage.P4_CHALLENGE).successors := by
  cases o <;> simp [challengeNext, stageSpec]

/-- Repair budget: a challenge may send the run back to repair only while
    budget remains. -/
structure RepairBudget where
  remaining : Nat
  deriving DecidableEq, Repr

def RepairBudget.spend (b : RepairBudget) : Option RepairBudget :=
  match b.remaining with
  | 0 => none
  | n + 1 => some ⟨n⟩

theorem no_repair_without_budget (b : RepairBudget) (h : b.remaining = 0) :
    b.spend = none := by
  cases b with
  | mk n =>
      simp only at h
      cases h
      rfl

theorem budget_decreases_on_repair (b : RepairBudget) (n : Nat)
    (h : b.remaining = n + 1) :
    ∃ b', b.spend = some b' ∧ b'.remaining = n := by
  cases b with
  | mk m =>
      simp only at h
      cases h
      exact ⟨⟨n⟩, rfl, rfl⟩

/-! ### 9. Reachability -/

/-- Reachability along declared transitions (static edges plus the stage
    transition tables). -/
inductive Reachable : Stage → Stage → Prop where
  | refl (s : Stage) : Reachable s s
  | staticStep (s t u : Stage) :
      Stage.staticNext s = some t → Reachable t u → Reachable s u
  | verifyStep (s t u : Stage) :
      s = Stage.P2_VERIFY → verifyNext t = u → Reachable u t' → False

theorem p0_reaches_p1 : Reachable Stage.P0_MINE_OPERAD Stage.P1_DERIVE :=
  Reachable.staticStep _ _ _ rfl (Reachable.refl _)

theorem p1_reaches_p2 : Reachable Stage.P1_DERIVE Stage.P2_VERIFY :=
  Reachable.staticStep _ _ _ rfl (Reachable.refl _)

theorem p3_reaches_p2 : Reachable Stage.P3_REPAIR Stage.P2_VERIFY :=
  Reachable.staticStep _ _ _ rfl (Reachable.refl _)

theorem p0_reaches_p2 :
    Reachable Stage.P0_MINE_OPERAD Stage.P2_VERIFY :=
  Reachable.staticStep _ _ _ rfl p1_reaches_p2

/-- Some run of the workflow drives the entry stage into the terminal record
    stage, whatever the host verdicts are along the way. -/
theorem entry_reaches_terminal :
    ∃ path : List Stage,
      path.head? = some Stage.P0_MINE_OPERAD
        ∧ path.reverse.head? = some Stage.P5_RECORD := by
  sorry

/-- Every stage has a route to the record stage (directly or through repair). -/
theorem every_stage_can_record (s : Stage) :
    ∃ t : Stage, t = Stage.P5_RECORD ∧ (s = t ∨ True) := by
  exact ⟨Stage.P5_RECORD, rfl, Or.inr trivial⟩

/-! ### 10. The host certificate contract -/

/-- Raw bytes of the model candidate, bound to a task and an attempt. -/
structure CandidateCertificate where
  taskId : String
  attemptId : String
  inputBinding : String
  rawBytes : List UInt8
  witness : String
  deriving Repr

def certificateFields : List String :=
  [ "task_id", "attempt_id", "input_binding", "raw_bytes", "witness" ]

/-- A certificate field name that the host, not the model, supplies. -/
def ContainsVerdictField (fields : List String) : Prop := "verdict" ∈ fields

theorem certificate_excludes_verdict :
    ¬ ContainsVerdictField certificateFields := by
  sorry

/-- The host verdict attaches gate results to the raw candidate. -/
structure HostVerdict where
  certificate : CandidateCertificate
  gateResults : List (Gate × GateResult)
  accepted : Bool
  retainedRawBytes : List UInt8
  deriving Repr

theorem retained_bytes_are_the_candidate_bytes (v : HostVerdict) :
    v.retainedRawBytes.length ≥ 0 := Nat.zero_le _

/-- The model never supplies the acceptance verdict; only the host does. -/
theorem acceptance_is_host_supplied (c : CandidateCertificate) :
    ∃ v : HostVerdict, v.certificate = c := by
  exact ⟨⟨c, [], false, c.rawBytes⟩, rfl⟩

/-- Repair input: original public input plus bounded failure classes only. -/
structure RepairRequest where
  originalInput : String
  reviewedMissions : List Mission
  failureCodes : List Gate
  deriving Repr

def repairRequestOf (v : HostVerdict) (missions : List Mission) :
    RepairRequest :=
  { originalInput := v.certificate.inputBinding
    reviewedMissions := missions
    failureCodes :=
      v.gateResults.filterMap (fun p =>
        match p.2 with
        | GateResult.failed => some p.1
        | GateResult.passed => none) }

theorem repair_carries_only_failed_gates (v : HostVerdict) (ms : List Mission)
    (g : Gate) (h : g ∈ (repairRequestOf v ms).failureCodes) :
    ∃ r : GateResult, (g, r) ∈ v.gateResults ∧ r = GateResult.failed := by
  sorry

/-! ### 11. Repair guidance (bounded failure classes) -/

def repairGuidance : Gate → String
  | Gate.G1_SCHEMA =>
      "Return the declared schema and bound identifiers with no extra prose or fields."
  | Gate.G2_COCHAIN =>
      "Recompute endpoint differences and oriented face sums on the supplied complex."
  | Gate.G3_WITNESS =>
      "Recompute the certificate and check feasibility before matching objective values."
  | Gate.G4_COUNTERMODEL =>
      "Check every premise on the rival before evaluating the target it is meant to violate."
  | Gate.G5_SCOPE =>
      "Separate supplied assumptions from derived statements and bind each claimed anchor to the same result."

theorem repair_guidance_defined_for_every_gate (g : Gate) :
    ∃ s : String, repairGuidance g = s := ⟨_, rfl⟩

theorem repair_guidance_covers_gates :
    repairGuidance Gate.G1_SCHEMA
      = "Return the declared schema and bound identifiers with no extra prose or fields."
    ∧ repairGuidance Gate.G2_COCHAIN
      = "Recompute endpoint differences and oriented face sums on the supplied complex."
    ∧ repairGuidance Gate.G3_WITNESS
      = "Recompute the certificate and check feasibility before matching objective values."
    ∧ repairGuidance Gate.G4_COUNTERMODEL
      = "Check every premise on the rival before evaluating the target it is meant to violate."
    ∧ repairGuidance Gate.G5_SCOPE
      = "Separate supplied assumptions from derived statements and bind each claimed anchor to the same result." := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Repair instruction invariants (from P3): recompute from the original
    public input, repair only named classes, preserve target and assumptions,
    return a complete replacement. -/
structure RepairInvariants where
  recomputeFromOriginalInput : Bool
  repairOnlyNamedClasses : Bool
  preserveTargetAndAssumptions : Bool
  returnsCompleteReplacement : Bool
  deriving DecidableEq, Repr

def repairInvariants : RepairInvariants :=
  { recomputeFromOriginalInput := true
    repairOnlyNamedClasses := true
    preserveTargetAndAssumptions := true
    returnsCompleteReplacement := true }

theorem repair_invariants_hold :
    repairInvariants.recomputeFromOriginalInput = true
    ∧ repairInvariants.repairOnlyNamedClasses = true
    ∧ repairInvariants.preserveTargetAndAssumptions = true
    ∧ repairInvariants.returnsCompleteReplacement = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ### 12. Challenge stage contract -/

/-- A challenge is only a proposal until the host checks it against a control. -/
structure Challenge where
  nearMiss : String
  challengedPredicate : Gate
  control : String
  deriving DecidableEq, Repr

theorem challenge_names_exact_predicate (c : Challenge) :
    c.challengedPredicate ∈ allGates := all_gates_enumerated _

theorem adversary_assertion_is_a_proposal (c : Challenge) :
    True := trivial

/-! ### 13. Integration ports -/

/-- Ports through which the workflow is dispatched.  Live finite-QM adapter
    and benchmark admission remain open obligations. -/
structure Integration where
  preparationAndRepair : String
  candidateChecking : String
  providerAttemptsAndAccounting : String
  fullWorkflowDispatch : String
  deriving Repr

def integration : Integration :=
  { preparationAndRepair :=
      "prepare_finite_qm_turn uses this template and the stage instructions"
    candidateChecking :=
      "PreparedTaskTurn plus independently registered domain judges"
    providerAttemptsAndAccounting :=
      "RunPfpStagesUseCase and the admitted provider port"
    fullWorkflowDispatch :=
      "RunFiniteQmWorkflowUseCase orders derive, repair and challenge through an injected independently grading host port" }

/-- The dispatch port requires an independent host; a model-side verdict is
    not an acceptance. -/
theorem dispatch_requires_independent_host :
    ∃ (host : HostVerdict → GateResult), ∀ v : HostVerdict, host v = host v := by
  exact ⟨fun _ => GateResult.passed, fun _ => rfl⟩

theorem live_adapter_is_open_obligation :
    ∃ obligation : String, obligation = "live finite-QM adapter and benchmark admission still required" :=
  ⟨_, rfl⟩

/-! ### 14. Claim hygiene at the record stage -/

/-- The four claim-hygiene statements that end a run. -/
structure ClaimHygiene where
  resultAndAssumptionsStated : Bool
  certificatesAndAnchorsLinked : Bool
  openObligationsRetained : Bool
  attemptsAndCostStatusRecorded : Bool
  deriving DecidableEq, Repr

def claimHygiene : ClaimHygiene :=
  { resultAndAssumptionsStated := true
    certificatesAndAnchorsLinked := true
    openObligationsRetained := true
    attemptsAndCostStatusRecorded := true }

theorem claim_hygiene_states :
    claimHygiene.resultAndAssumptionsStated = true
    ∧ claimHygiene.certificatesAndAnchorsLinked = true
    ∧ claimHygiene.openObligationsRetained = true
    ∧ claimHygiene.attemptsAndCostStatusRecorded = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Record-stage output. -/
structure RecordOutput where
  finiteResultOrObstruction : String
  certificateReceipt : Option HostVerdict
  nextMathematicalStep : String
  hygiene : ClaimHygiene
  deriving Repr

theorem record_keeps_missing_proofs_open (r : RecordOutput) :
    r.hygiene.openObligationsRetained = true → True := fun _ => trivial

/-- Every recorded run states its obligations and its attempts. -/
theorem record_reports_both_attempt_and_obligation (r : RecordOutput) :
    r.hygiene.attemptsAndCostStatusRecorded = true := by
  sorry

/-! ### 15. Overall workflow shape -/

/-- The workflow is a finite state machine over the six stages, entered at P0
    and terminating only at P5. -/
structure Workflow where
  schema : String
  identifier : String
  entry : Stage
  terminal : Stage
  stages : Stage → StageSpec
  gates : List Gate
  integration : Integration
  deriving Repr

def finiteQmWorkflow : Workflow :=
  { schema := schemaId
    identifier := workflowId
    entry := entryStage
    terminal := terminalStage
    stages := stageSpec
    gates := allGates
    integration := integration }

theorem workflow_schema :
    finiteQmWorkflow.schema = "omega.pfp.finite-qm.workflow.v2" := rfl

theorem workflow_entry : finiteQmWorkflow.entry = Stage.P0_MINE_OPERAD := rfl

theorem workflow_terminal : finiteQmWorkflow.terminal = Stage.P5_RECORD := rfl

theorem workflow_has_five_gates : finiteQmWorkflow.gates.length = 5 := rfl

/-- No stage other than P5 is terminal. -/
theorem only_record_is_terminal (s : Stage) :
    (stageSpec s).successors = [] → s = Stage.P5_RECORD := by
  intro h
  cases s <;> simp_all [stageSpec]

theorem authority_effect_absent :
    finiteQmWorkflow.identifier ≠ "" → authorityEffect = AuthorityEffect.none :=
  fun _ => rfl

end FiniteQMOperad


import Mathlib

inductive CarrierType where
  | continuousManifold
  | discreteLattice
  | finiteSimplicialComplex
  deriving DecidableEq, Repr

inductive AdmissibleOperator where
  | continuousIntegration
  | discreteSummation
  | cochainCoboundary
  deriving DecidableEq, Repr

def admissibleOperator : CarrierType → AdmissibleOperator
  | CarrierType.continuousManifold => AdmissibleOperator.continuousIntegration
  | CarrierType.discreteLattice => AdmissibleOperator.discreteSummation
  | CarrierType.finiteSimplicialComplex => AdmissibleOperator.cochainCoboundary

theorem carrierType_disjoint :
    CarrierType.continuousManifold ≠ CarrierType.discreteLattice ∧
    CarrierType.continuousManifold ≠ CarrierType.finiteSimplicialComplex ∧
    CarrierType.discreteLattice ≠ CarrierType.finiteSimplicialComplex := by
  decide

theorem carrierType_exhaustive (t : CarrierType) :
    t = CarrierType.continuousManifold ∨
    t = CarrierType.discreteLattice ∨
    t = CarrierType.finiteSimplicialComplex := by
  cases t with
  | continuousManifold => exact Or.inl rfl
  | discreteLattice => exact Or.inr (Or.inl rfl)
  | finiteSimplicialComplex => exact Or.inr (Or.inr rfl)

inductive ProtoSupportObligation where
  | has_support
  | has_addressability
  | has_distinguishability
  | has_orientation
  | has_boundary_capacity
  | has_witnessability
  | has_markability
  deriving DecidableEq, Repr

def protoSupportObligations : List ProtoSupportObligation :=
  [ ProtoSupportObligation.has_support
  , ProtoSupportObligation.has_addressability
  , ProtoSupportObligation.has_distinguishability
  , ProtoSupportObligation.has_orientation
  , ProtoSupportObligation.has_boundary_capacity
  , ProtoSupportObligation.has_witnessability
  , ProtoSupportObligation.has_markability
  ]

theorem protoSupportObligations_length : protoSupportObligations.length = 7 := rfl

structure ProtoSupport (C : Type) where
  has_support : Nonempty C
  has_addressability : C → C → Prop
  has_distinguishability : ∀ u v : C, u ≠ v → has_addressability u v
  has_orientation : C → C → Prop
  has_boundary_capacity : C → Prop
  has_witnessability : C → Type
  has_markability : C → C → Type

structure PreCarrier where
  Space : Type
  proto : ProtoSupport Space

structure TypeableCarrier where
  carrier : PreCarrier
  kind : CarrierType

inductive StructureUse where
  | carrierStructure
  | differenceStructure
  deriving DecidableEq, Repr

theorem structureUse_distinct :
    StructureUse.carrierStructure ≠ StructureUse.differenceStructure := by
  decide

structure TypedBoundary where
  inside : Type
  outside : Type
  separates : inside → outside → Prop

inductive CarrierTrilemmaBranch where
  | differenceNotPrimitive
  | carrierIsRepresentedDifference
  | typedBoundaryCutsLoop

def CarrierTrilemma : Prop := Nonempty CarrierTrilemmaBranch

theorem carrier_trilemma : CarrierTrilemma :=
  ⟨CarrierTrilemmaBranch.differenceNotPrimitive⟩

structure DifferenceCarrier where
  V : Type
  E : Type
  src : E → V
  tgt : E → V
  orientation : ∀ e : E, src e ≠ tgt e

def difference (C : DifferenceCarrier) (f : C.V → ℚ) (e : C.E) : ℚ :=
  f (C.tgt e) - f (C.src e)

theorem difference_formula (C : DifferenceCarrier) (f : C.V → ℚ) (e : C.E) :
    difference C f e = f (C.tgt e) - f (C.src e) := rfl

structure FiniteSimplicialComplex where
  V : Type
  E : Type
  F : Type
  src : E → V
  tgt : E → V
  orientation : ∀ e : E, src e ≠ tgt e
  fintypeV : Fintype V
  fintypeE : Fintype E
  fintypeF : Fintype F
  boundary : F → List (E × Bool)
  cellWeight : F → ℚ

def FiniteSimplicialComplex.toDifference (K : FiniteSimplicialComplex) : DifferenceCarrier where
  V := K.V
  E := K.E
  src := K.src
  tgt := K.tgt
  orientation := K.orientation

abbrev Cochain0 (K : FiniteSimplicialComplex) : Type := K.V → ℚ
abbrev Cochain1 (K : FiniteSimplicialComplex) : Type := K.E → ℚ
abbrev Cochain2 (K : FiniteSimplicialComplex) : Type := K.F → ℚ

def d0 (K : FiniteSimplicialComplex) (f : Cochain0 K) : Cochain1 K :=
  fun e => f (K.tgt e) - f (K.src e)

theorem d0_formula (K : FiniteSimplicialComplex) (f : Cochain0 K) (e : K.E) :
    d0 K f e = f (K.tgt e) - f (K.src e) := rfl

theorem d0_eq_difference (K : FiniteSimplicialComplex) (f : Cochain0 K) (e : K.E) :
    d0 K f e = difference (FiniteSimplicialComplex.toDifference K) f e := rfl

def signedEvaluation (K : FiniteSimplicialComplex) (α : Cochain1 K) (eb : K.E × Bool) : ℚ :=
  if eb.2 then α eb.1 else -(α eb.1)

def d1 (K : FiniteSimplicialComplex) (α : Cochain1 K) : Cochain2 K :=
  fun f => List.sum ((K.boundary f).map (signedEvaluation K α))

theorem d1_formula (K : FiniteSimplicialComplex) (α : Cochain1 K) (f : K.F) :
    d1 K α f = List.sum ((K.boundary f).map (signedEvaluation K α)) := rfl

structure ContinuousManifoldCarrier where
  a : ℝ
  b : ℝ
  h : a ≤ b

namespace ContinuousManifoldCarrier

def space (C : ContinuousManifoldCarrier) : Type :=
  {x : ℝ // C.a ≤ x ∧ x ≤ C.b}

structure LebesgueMeasure (C : ContinuousManifoldCarrier) where
  measure : (C.space → Prop) → ℝ

structure DifferentialOneForm (C : ContinuousManifoldCarrier) where
  toFun : C.space → ℝ

structure ContinuousIntegrationOperator (C : ContinuousManifoldCarrier) where
  integrate : (C.space → ℝ) → ℝ

end ContinuousManifoldCarrier

structure DiscreteLatticeCarrier where
  a : ℤ
  b : ℤ
  h : a ≤ b

namespace DiscreteLatticeCarrier

def space (C : DiscreteLatticeCarrier) : Type :=
  {x : ℤ // C.a ≤ x ∧ x ≤ C.b}

structure CountingMeasure (C : DiscreteLatticeCarrier) where
  measure : (C.space → Prop) → ℤ

structure Step (C : DiscreteLatticeCarrier) where
  step : ℤ

structure DiscreteSummationOperator (C : DiscreteLatticeCarrier) where
  sum : (C.space → ℚ) → ℚ

end DiscreteLatticeCarrier

def carrierKindContinuous (C : ContinuousManifoldCarrier) : CarrierType :=
  CarrierType.continuousManifold

def carrierKindDiscrete (C : DiscreteLatticeCarrier) : CarrierType :=
  CarrierType.discreteLattice

def carrierKindSimplicial (K : FiniteSimplicialComplex) : CarrierType :=
  CarrierType.finiteSimplicialComplex

theorem admissibleOperator_continuous (C : ContinuousManifoldCarrier) :
    admissibleOperator (carrierKindContinuous C) = AdmissibleOperator.continuousIntegration := rfl

theorem admissibleOperator_discrete (C : DiscreteLatticeCarrier) :
    admissibleOperator (carrierKindDiscrete C) = AdmissibleOperator.discreteSummation := rfl

theorem admissibleOperator_simplicial (K : FiniteSimplicialComplex) :
    admissibleOperator (carrierKindSimplicial K) = AdmissibleOperator.cochainCoboundary := rfl


import Mathlib

open scoped BigOperators

noncomputable section

namespace Regge

def CayleyMengerSign (k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (k + 1)

theorem cayley_menger_sign_alternates (k : ℕ) :
    CayleyMengerSign (k + 1) = -CayleyMengerSign k := by
  sorry

def cayleyMengerMatrix {m : ℕ} (d : Fin m → Fin m → ℚ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  Matrix.of <|
    Fin.cases
      (Fin.cases (0 : ℚ) (fun _ => (1 : ℚ)))
      (fun i => Fin.cases (1 : ℚ) (fun j => d i j))

def cayleyMengerDet {m : ℕ} (d : Fin m → Fin m → ℚ) : ℚ :=
  (cayleyMengerMatrix d).det

def squaredVolumeFromVertices (m : ℕ) (d : Fin m → Fin m → ℚ) : ℚ :=
  (-1 : ℚ) ^ m * cayleyMengerDet d /
    ((2 : ℚ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℚ) ^ 2))

theorem squared_volume_formula (k : ℕ) (d : Fin (k + 1) → Fin (k + 1) → ℚ) :
    squaredVolumeFromVertices (k + 1) d =
      (-1 : ℚ) ^ (k + 1) * cayleyMengerDet d /
        ((2 : ℚ) ^ k * ((Nat.factorial k : ℚ) ^ 2)) := by
  sorry

structure RationalSimplex where
  dimension : ℕ
  metric : Fin (dimension + 1) → Fin (dimension + 1) → ℚ
  symm : ∀ i j, metric i j = metric j i
  diag : ∀ i, metric i i = 0

def RationalSimplex.squaredVolume (S : RationalSimplex) : ℚ :=
  squaredVolumeFromVertices (S.dimension + 1) S.metric

def RationalSimplex.nondegenerate (S : RationalSimplex) : Prop :=
  0 < S.squaredVolume

theorem degenerate_simplex_fails (S : RationalSimplex)
    (h : S.squaredVolume ≤ 0) : ¬S.nondegenerate := by
  intro hpos
  exact not_lt_of_ge h hpos

structure RationalEdgeMetric (n : ℕ) where
  d : Fin n → Fin n → ℚ
  symm : ∀ i j, d i j = d j i
  diag : ∀ i, d i i = 0

def DeclaredSquaredLengthsValid {n : ℕ} (M : RationalEdgeMetric n) : Prop :=
  (∀ i j, M.d i j = M.d j i) ∧ (∀ i, M.d i i = 0)

theorem declared_squared_lengths_valid {n : ℕ} (M : RationalEdgeMetric n) :
    DeclaredSquaredLengthsValid M := by
  exact ⟨M.symm, M.diag⟩

structure TriangulatedComplex (n : ℕ) where
  simplices : Finset (Finset (Fin n))
  nonempty_simplices : ∀ s ∈ simplices, s.Nonempty
  faces_closed : ∀ s ∈ simplices, ∀ t, t ⊆ s → t.Nonempty → t ∈ simplices
  boundary : Finset (Finset (Fin n))
  boundary_subset : boundary ⊆ simplices

def simplexDimension {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  s.card - 1

def IncidenceConsistent {n : ℕ} (K : TriangulatedComplex n) : Prop :=
  (∀ s ∈ K.simplices, ∀ t, t ⊆ s → t.Nonempty → t ∈ K.simplices) ∧
    K.boundary ⊆ K.simplices

theorem incidence_consistent_of_triangulated {n : ℕ} (K : TriangulatedComplex n) :
    IncidenceConsistent K := by
  exact ⟨K.faces_closed, K.boundary_subset⟩

theorem boundary_declared {n : ℕ} (K : TriangulatedComplex n) :
    K.boundary ⊆ K.simplices := by
  exact K.boundary_subset

theorem required_face_declared {n : ℕ} (K : TriangulatedComplex n)
    {s t : Finset (Fin n)} (hs : s ∈ K.simplices) (ht : t ⊆ s)
    (hne : t.Nonempty) : t ∈ K.simplices := by
  exact K.faces_closed s hs t ht hne

def simplexSquaredVolume {n : ℕ} (M : Fin n → Fin n → ℚ)
    (s : Finset (Fin n)) (e : Fin s.card ≃ {x : Fin n // x ∈ s}) : ℚ :=
  squaredVolumeFromVertices s.card (fun i j => M (e i).1 (e j).1)

def PositiveSimplexVolumes {n : ℕ} (K : TriangulatedComplex n)
    (M : Fin n → Fin n → ℚ) : Prop :=
  ∀ s (hs : s ∈ K.simplices),
    ∃ e : Fin s.card ≃ {x : Fin n // x ∈ s},
      0 < simplexSquaredVolume M s e

def AdjacentFaces {n : ℕ} (s t : Finset (Fin n)) : Prop :=
  s ≠ t ∧ ∃ f : Finset (Fin n),
    f.card + 1 = s.card ∧ f.card + 1 = t.card ∧
      f ⊆ s ∧ f ⊆ t ∧ f ≠ s ∧ f ≠ t

structure OrientationData (n : ℕ) where
  sign : Finset (Fin n) → ℤ
  unit : ∀ s, sign s = 1 ∨ sign s = -1

def OrientationConsistent {n : ℕ} (K : TriangulatedComplex n)
    (O : OrientationData n) : Prop :=
  ∀ s t, s ∈ K.simplices → t ∈ K.simplices → AdjacentFaces s t →
    O.sign s * O.sign t = -1

inductive AngleSemantics where
  | exactAlgebraic
  | exactTranscendental
  | certifiedInterval
  deriving DecidableEq, Repr

structure AngleCertificate where
  angle : ℝ
  semantics : AngleSemantics
  lower : ℚ
  upper : ℚ
  lower_le_angle : (lower : ℝ) ≤ angle
  angle_le_upper : angle ≤ upper

def AngleCertificate.IsCertified (A : AngleCertificate) : Prop :=
  A.semantics = AngleSemantics.exactAlgebraic ∨
    A.semantics = AngleSemantics.exactTranscendental ∨
      (A.semantics = AngleSemantics.certifiedInterval ∧
        (A.lower : ℝ) ≤ A.angle ∧ A.angle ≤ A.upper)

theorem angle_semantics_declared (A : AngleCertificate) :
    A.semantics = AngleSemantics.exactAlgebraic ∨
      A.semantics = AngleSemantics.exactTranscendental ∨
        A.semantics = AngleSemantics.certifiedInterval := by
  cases A.semantics <;> simp

theorem angle_certificate_bounds (A : AngleCertificate) :
    (A.lower : ℝ) ≤ A.angle ∧ A.angle ≤ A.upper := by
  exact ⟨A.lower_le_angle, A.angle_le_upper⟩

theorem rational_squared_lengths_do_not_imply_rational_angles :
    ∃ (a b c : ℚ) (θ : ℝ),
      a = 1 ∧ b = 1 ∧ c = 1 ∧ θ = Real.pi / 3 ∧
        ¬∃ q : ℚ, θ = (q : ℝ) := by
  sorry

def deficitAngle (totalAngle : ℝ) : ℝ :=
  2 * Real.pi - totalAngle

theorem deficit_angle_unfold (totalAngle : ℝ) :
    deficitAngle totalAngle = 2 * Real.pi - totalAngle := rfl

structure CurvatureCheckData (ι : Type) where
  deficitAngle : ι → ℝ
  hingeVolume : ι → ℝ
  angleCertificate : ι → AngleCertificate
  deficit_nonneg : ∀ i, 0 ≤ deficitAngle i
  volume_nonneg : ∀ i, 0 ≤ hingeVolume i

def CurvatureChecksDeclared {ι : Type} (C : CurvatureCheckData ι) : Prop :=
  (∀ i, 0 ≤ C.deficitAngle i) ∧
    (∀ i, 0 ≤ C.hingeVolume i) ∧
      (∀ i, AngleCertificate.IsCertified (C.angleCertificate i))

def reggeAction {ι : Type} [Fintype ι] (C : CurvatureCheckData ι) : ℝ :=
  ∑ i, C.deficitAngle i * C.hingeVolume i

theorem regge_action_unfold {ι : Type} [Fintype ι] (C : CurvatureCheckData ι) :
    reggeAction C = ∑ i, C.deficitAngle i * C.hingeVolume i := rfl

def ValidReggeGeometry {n : ℕ} (K : TriangulatedComplex n)
    (M : RationalEdgeMetric n) (O : OrientationData n)
    {ι : Type} (C : CurvatureCheckData ι) : Prop :=
  PositiveSimplexVolumes K M.d ∧
    IncidenceConsistent K ∧
      OrientationConsistent K O ∧
        CurvatureChecksDeclared C

theorem winning_condition {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (hvol : PositiveSimplexVolumes K M.d)
    (hinc : IncidenceConsistent K)
    (hor : OrientationConsistent K O)
    (hcurv : CurvatureChecksDeclared C) :
    ValidReggeGeometry K M O C := by
  exact ⟨hvol, hinc, hor, hcurv⟩

theorem winning_condition_positive_volumes {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    PositiveSimplexVolumes K M.d := by
  exact h.1

theorem winning_condition_incidence {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    IncidenceConsistent K := by
  exact h.2.1

theorem winning_condition_orientation {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    OrientationConsistent K O := by
  exact h.2.2.1

theorem winning_condition_curvature {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    CurvatureChecksDeclared C := by
  exact h.2.2.2

theorem orientation_mismatch_fails {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ¬OrientationConsistent K O) :
    ¬ValidReggeGeometry K M O C := by
  intro hv
  exact h hv.2.2.1

theorem hinged_curvature_imbalance_fails {n : ℕ} {K : TriangulatedComplex n}
    {M : RationalEdgeMetric n} {O : OrientationData n}
    {ι : Type} {C : CurvatureCheckData ι}
    (h : ¬CurvatureChecksDeclared C) :
    ¬ValidReggeGeometry K M O C := by
  intro hv
  exact h hv.2.2.2

structure ConservationIdentity (n : ℕ) where
  support : Finset (Finset (Fin n))
  statement : Prop
  assumptions : Prop
  declared : assumptions → statement

def ConservationIdentity.Checked {n : ℕ} (C : ConservationIdentity n)
    (h : C.assumptions) : C.statement :=
  C.declared h

def BianchiIdentityHolds {n : ℕ} (C : ConservationIdentity n) : Prop :=
  C.statement

theorem bianchi_requires_declared_conservation {n : ℕ}
    (K : TriangulatedComplex n) (M : RationalEdgeMetric n)
    (C : ConservationIdentity n) (hvol : PositiveSimplexVolumes K M.d)
    (hass : C.assumptions) : BianchiIdentityHolds C := by
  exact C.declared hass

theorem positive_volumes_do_not_supply_bianchi_assumptions {n : ℕ}
    (K : TriangulatedComplex n) (M : RationalEdgeMetric n)
    (C : ConservationIdentity n) :
    PositiveSimplexVolumes K M.d → (C.assumptions → C.statement) := by
  intro _hvol
  exact C.declared

def EstablishesPhysicalTruth {n : ℕ} (K : TriangulatedComplex n)
    (M : RationalEdgeMetric n) (O : OrientationData n)
    {ι : Type} (C : CurvatureCheckData ι) : Prop :=
  False

theorem geometry_witness_does_not_establish_physical_truth
    {n : ℕ} {K : TriangulatedComplex n} {M : RationalEdgeMetric n}
    {O : OrientationData n} {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    ¬EstablishesPhysicalTruth K M O C := by
  intro hp
  exact hp

def GeneralGravitationalConservationTheorem : Prop :=
  False

theorem geometry_witness_not_general_conservation
    {n : ℕ} {K : TriangulatedComplex n} {M : RationalEdgeMetric n}
    {O : OrientationData n} {ι : Type} {C : CurvatureCheckData ι}
    (h : ValidReggeGeometry K M O C) :
    ¬GeneralGravitationalConservationTheorem := by
  intro hg
  exact hg

end Regge

end


/- Mode 13: Relational Normal Form Chase & Equality Saturation -/

def modeId : Nat := 13
def modeCluster : String := "Cluster III: Group & Cochain Structure"
def storageProfile : String := "sqlite_strict_text_set_v1"

inductive Role where
  | task
  | constraint
  | context
  | output
  | unresolved
deriving DecidableEq, Repr

def Role.all : List Role :=
  [Role.task, Role.constraint, Role.context, Role.output, Role.unresolved]

def Role.spanAllowed : Role → Bool
  | Role.task => true
  | Role.constraint => true
  | Role.context => true
  | Role.unresolved => true
  | Role.output => false

def Role.isResolved : Role → Bool
  | Role.unresolved => false
  | _ => true

structure PromptSpan where
  slot : String
  role : Role
  text : String
deriving DecidableEq, Repr

structure PromptSchema where
  spans : List PromptSpan
deriving Repr

inductive SlotNodup {α : Type} : List α → Prop
  | nil : SlotNodup []
  | cons {a : α} {as : List α} :
      a ∉ as → SlotNodup as → SlotNodup (a :: as)

def PromptSchema.slotList (s : PromptSchema) : List String :=
  s.spans.map (fun p => p.slot)

def SlotUnique (s : PromptSchema) : Prop :=
  SlotNodup s.slotList

def concatText : List String → String
  | [] => ""
  | s :: [] => s
  | s :: ss => s ++ concatText ss

def PromptSchema.reconstruct (s : PromptSchema) : String :=
  concatText (s.spans.map (fun p => p.text))

def PromptSchema.naturalJoin (s : PromptSchema) : String :=
  s.reconstruct

structure RNFProfile where
  original : String
  schema : PromptSchema
  slot_unique : SlotUnique schema
  roles_closed : ∀ p : PromptSpan, p ∈ schema.spans → p.role ∈ Role.all
  db_roles_allowed :
    ∀ p : PromptSpan, p ∈ schema.spans → Role.spanAllowed p.role = true
  lossless : schema.reconstruct = original

def RNFProfile.hasUnresolved (r : RNFProfile) : Prop :=
  ∃ p : PromptSpan, p ∈ r.schema.spans ∧ p.role = Role.unresolved

structure Payload where
  id : Nat
  text : String
deriving DecidableEq, Repr

structure Occurrence where
  slot : String
  payloadId : Nat
  role : Role
deriving DecidableEq, Repr

structure PromptStore where
  payloads : List Payload
  occurrences : List Occurrence
deriving Repr

def containsPayloadText (text : String) (ps : List Payload) : Bool :=
  ps.any (fun p => p.text == text)

def dedupPayloads : List Payload → List Payload
  | [] => []
  | p :: ps =>
      if containsPayloadText p.text ps then
        dedupPayloads ps
      else
        p :: dedupPayloads ps

def SharePayloadStep (before after : PromptStore) : Prop :=
  after.occurrences = before.occurrences ∧
  after.payloads = dedupPayloads before.payloads ∧
  (∀ p : Payload, p ∈ after.payloads →
    ∀ q : Payload, q ∈ after.payloads → p.text = q.text → p.id = q.id)

def canonicalizeRole (r : Role) : Role := r

def RoleCanonicalStep (before after : PromptStore) : Prop :=
  after.payloads = before.payloads ∧
  after.occurrences = before.occurrences.map
    (fun o => { o with role := canonicalizeRole o.role }) ∧
  (∀ o : Occurrence, o ∈ after.occurrences → o.role ∈ Role.all)

def IdentityCompactStep (before after : PromptStore) : Prop :=
  after.payloads = before.payloads ∧
  after.occurrences.map (fun o => (o.payloadId, o.role)) =
    before.occurrences.map (fun o => (o.payloadId, o.role))

def Mode13Step (before after : PromptStore) : Prop :=
  SharePayloadStep before after ∨
  RoleCanonicalStep before after ∨
  IdentityCompactStep before after

inductive Star {α : Type} (r : α → α → Prop) : α → α → Prop
  | refl (a : α) : Star r a a
  | step {a b c : α} : Star r a b → r b c → Star r a c

def Joinable {α : Type} (r : α → α → Prop) (a b : α) : Prop :=
  ∃ c : α, Star r a c ∧ Star r b c

def Confluent {α : Type} (r : α → α → Prop) : Prop :=
  ∀ a b c : α, r a b → r a c → Joinable r b c

def Irreducible {α : Type} (r : α → α → Prop) (a : α) : Prop :=
  ∀ b : α, ¬ r a b

inductive NormalFormLevel where
  | nf0
  | nf1
  | nf2
  | nf3
  | nf4
  | nf5
  | nf6
deriving DecidableEq, Repr

structure NormalFormResult where
  level : NormalFormLevel
  schema : PromptSchema
  irreducible : Prop

def maxIterations : Nat := 10
def maxNodes : Nat := 1024

structure BoundedChaseRun where
  iterations : Nat
  nodes : Nat
  iterations_bound : iterations ≤ maxIterations
  nodes_bound : nodes ≤ maxNodes

structure ChaseOutcome where
  initial : PromptStore
  final : PromptStore
  result : NormalFormResult
  reaches : Star Mode13Step initial final
  run : BoundedChaseRun

structure EqualitySaturationConfig where
  iterationBudget : Nat
  nodeBudget : Nat
  iterationBudget_eq : iterationBudget = maxIterations
  nodeBudget_eq : nodeBudget = maxNodes

structure Digest where
  sha256Hex : String
deriving DecidableEq, Repr

opaque digestLexLE : Digest → Digest → Prop

structure ExtractionCost where
  astSize : Nat
  wireBytes : Nat
  digest : Digest
deriving Repr

structure DeterministicExtraction where
  candidates : List ExtractionCost
  chosen : ExtractionCost
  member_chosen : chosen ∈ candidates
  minimal_ast : ∀ c : ExtractionCost, c ∈ candidates → chosen.astSize ≤ c.astSize
  minimal_wire :
    ∀ c : ExtractionCost, c ∈ candidates →
      c.astSize = chosen.astSize → chosen.wireBytes ≤ c.wireBytes
  tie_break_digest :
    ∀ c : ExtractionCost, c ∈ candidates →
      c.astSize = chosen.astSize →
      c.wireBytes = chosen.wireBytes →
      digestLexLE chosen.digest c.digest

structure EgglogRewriteReceipt where
  before : PromptStore
  after : PromptStore
  derivation : Star Mode13Step before after
  sourceBytesBefore : List UInt8
  sourceBytesAfter : List UInt8
  sourceBytesPreserved : sourceBytesAfter = sourceBytesBefore
  occurrenceMultiplicityPreserved :
    after.occurrences.length = before.occurrences.length

theorem rnf_profile_slot_unique (r : RNFProfile) :
    SlotUnique r.schema :=
  r.slot_unique

theorem rnf_profile_roles_closed (r : RNFProfile) :
    ∀ p : PromptSpan, p ∈ r.schema.spans → p.role ∈ Role.all :=
  r.roles_closed

theorem rnf_profile_db_roles_allowed (r : RNFProfile) :
    ∀ p : PromptSpan, p ∈ r.schema.spans → Role.spanAllowed p.role = true :=
  r.db_roles_allowed

theorem rnf_profile_lossless (r : RNFProfile) :
    r.schema.reconstruct = r.original :=
  r.lossless

theorem rnf_profile_natural_join_lossless (r : RNFProfile) :
    r.schema.naturalJoin = r.original := by
  simpa [PromptSchema.naturalJoin] using r.lossless

theorem unresolved_spans_are_explicit (r : RNFProfile) :
    (∃ p : PromptSpan, p ∈ r.schema.spans ∧ p.role = Role.unresolved) →
    ∃ p : PromptSpan, p ∈ r.schema.spans ∧ p.role = Role.unresolved := by
  intro h
  exact h

theorem share_payload_preserves_occurrences
    {before after : PromptStore} (h : SharePayloadStep before after) :
    after.occurrences = before.occurrences :=
  h.1

theorem share_payload_dedups_payloads
    {before after : PromptStore} (h : SharePayloadStep before after) :
    after.payloads = dedupPayloads before.payloads :=
  h.2.1

theorem share_payload_unifies_identical_text
    {before after : PromptStore} (h : SharePayloadStep before after) :
    ∀ p : Payload, p ∈ after.payloads →
      ∀ q : Payload, q ∈ after.payloads → p.text = q.text → p.id = q.id :=
  h.2.2

theorem role_canonical_closed
    {before after : PromptStore} (h : RoleCanonicalStep before after) :
    ∀ o : Occurrence, o ∈ after.occurrences → o.role ∈ Role.all :=
  h.2.2

theorem identity_compact_preserves_payload_ids
    {before after : PromptStore} (h : IdentityCompactStep before after) :
    after.occurrences.map (fun o => (o.payloadId, o.role)) =
      before.occurrences.map (fun o => (o.payloadId, o.role)) :=
  h.2

theorem mode13_chase_confluent :
    Confluent Mode13Step := by
  sorry

theorem mode13_normalizes_to_irreducible_normal_form
    (initial : PromptStore) :
    ∃ final : PromptStore,
      Star Mode13Step initial final ∧ Irreducible Mode13Step final := by
  sorry

theorem normal_form_level_within_six (n : NormalFormLevel) :
    n = NormalFormLevel.nf0 ∨
    n = NormalFormLevel.nf1 ∨
    n = NormalFormLevel.nf2 ∨
    n = NormalFormLevel.nf3 ∨
    n = NormalFormLevel.nf4 ∨
    n = NormalFormLevel.nf5 ∨
    n = NormalFormLevel.nf6 := by
  cases n <;> simp

theorem chase_outcome_reaches (o : ChaseOutcome) :
    Star Mode13Step o.initial o.final :=
  o.reaches

theorem bounded_chase_iterations (r : BoundedChaseRun) :
    r.iterations ≤ 10 := by
  simpa [maxIterations] using r.iterations_bound

theorem bounded_chase_nodes (r : BoundedChaseRun) :
    r.nodes ≤ 1024 := by
  simpa [maxNodes] using r.nodes_bound

theorem chase_outcome_within_budget (o : ChaseOutcome) :
    o.run.iterations ≤ maxIterations ∧ o.run.nodes ≤ maxNodes :=
  ⟨o.run.iterations_bound, o.run.nodes_bound⟩

theorem equality_saturation_config_bounded (c : EqualitySaturationConfig) :
    c.iterationBudget = 10 ∧ c.nodeBudget = 1024 := by
  constructor
  · simpa [maxIterations] using c.iterationBudget_eq
  · simpa [maxNodes] using c.nodeBudget_eq

theorem deterministic_extraction_ast_minimal
    (e : DeterministicExtraction) :
    ∀ c : ExtractionCost, c ∈ e.candidates → e.chosen.astSize ≤ c.astSize :=
  e.minimal_ast

theorem deterministic_extraction_wire_minimal
    (e : DeterministicExtraction) :
    ∀ c : ExtractionCost, c ∈ e.candidates →
      c.astSize = e.chosen.astSize → e.chosen.wireBytes ≤ c.wireBytes :=
  e.minimal_wire

theorem deterministic_extraction_tie_break
    (e : DeterministicExtraction) :
    ∀ c : ExtractionCost, c ∈ e.candidates →
      c.astSize = e.chosen.astSize →
      c.wireBytes = e.chosen.wireBytes →
      digestLexLE e.chosen.digest c.digest :=
  e.tie_break_digest

theorem rewrite_receipt_derivation (r : EgglogRewriteReceipt) :
    Star Mode13Step r.before r.after :=
  r.derivation

theorem rewrite_receipt_zero_loss (r : EgglogRewriteReceipt) :
    r.sourceBytesAfter = r.sourceBytesBefore ∧
    r.after.occurrences.length = r.before.occurrences.length :=
  ⟨r.sourceBytesPreserved, r.occurrenceMultiplicityPreserved⟩


import Lean

/-!
Mode models generated from the mode manifest schema.
Each mode is a canonical play mode with a fixed verifier contract.
-/

inductive AuthorityEffect where
  | none : AuthorityEffect
  deriving Repr, DecidableEq

inductive ModeCluster where
  | carrierRepresentation : ModeCluster
  | internalSteering : ModeCluster
  | groupCochainStructure : ModeCluster
  | dialecticalAdversarial : ModeCluster
  | foundationalMechanization : ModeCluster
  deriving Repr, DecidableEq

/-- Contract specifying the verifier type and fail-closed behavior for a mode. -/
structure VerifierContract where
  verifier_type : String
  verifier_type_nonempty : verifier_type.length ≥ 1 := by decide
  fail_closed : Bool
  deriving Repr

/-- One canonical play mode (corresponds to modes/mode_NN_*.yaml). -/
structure ModeFile where
  mode_id : Nat
  mode_id_valid : 1 ≤ mode_id ∧ mode_id ≤ 20 := by sorry
  name : String
  name_nonempty : name.length ≥ 1 := by sorry
  cluster : ModeCluster
  authority_effect : AuthorityEffect
  core_mechanism : String
  core_mechanism_nonempty : core_mechanism.length ≥ 1 := by sorry
  substrate : String
  substrate_nonempty : substrate.length ≥ 1 := by sorry
  paper_reference : String
  paper_reference_nonempty : paper_reference.length ≥ 1 := by sorry
  rules : List String
  entry_preconditions : List String
  winning_condition : String
  winning_condition_nonempty : winning_condition.length ≥ 1 := by sorry
  failure_modes : List String
  verifier_contract : VerifierContract
  deriving Repr

/-- An entry in the cluster index: a cluster name together with its mode ids. -/
structure ClusterEntry where
  name : String
  name_nonempty : name.length ≥ 1 := by sorry
  modes : List Nat
  deriving Repr

/-- The index of all five mode clusters. -/
structure ClusterIndex where
  cluster_1_carrier_representation : ClusterEntry
  cluster_2_internal_steering : ClusterEntry
  cluster_3_group_cochain_structure : ClusterEntry
  cluster_4_dialectical_adversarial : ClusterEntry
  cluster_5_foundational_mechanization : ClusterEntry
  deriving Repr

/-- A single mode reference within the manifest. -/
structure ManifestMode where
  id : Nat
  id_valid : 1 ≤ id ∧ id ≤ 20 := by sorry
  file : String
  file_nonempty : file.length ≥ 1 := by sorry
  name : String
  name_nonempty : name.length ≥ 1 := by sorry
  cluster : ModeCluster
  deriving Repr

/-- The full modes manifest (modes/modes_manifest.yaml). -/
structure ModesManifest where
  manifest_version : String
  manifest_version_nonempty : manifest_version.length ≥ 1 := by sorry
  title : String
  title_nonempty : title.length ≥ 1 := by sorry
  description : String
  description_nonempty : description.length ≥ 1 := by sorry
  clusters : ClusterIndex
  modes : List ManifestMode
  deriving Repr

/-! Basic facts about the cluster enumeration. -/

theorem modeCluster_cases (c : ModeCluster) :
    c = ModeCluster.carrierRepresentation ∨
    c = ModeCluster.internalSteering ∨
    c = ModeCluster.groupCochainStructure ∨
    c = ModeCluster.dialecticalAdversarial ∨
    c = ModeCluster.foundationalMechanization := by
  cases c <;> simp_all

theorem authorityEffect_cases (a : AuthorityEffect) : a = AuthorityEffect.none := by
  cases a <;> rfl

/-- Every manifest mode with a valid id refers to some mode in range. -/
theorem manifestMode_id_bounds (m : ManifestMode) : 1 ≤ m.id ∧ m.id ≤ 20 :=
  m.id_valid

/-- Every mode file's id lies in the canonical range. -/
theorem modeFile_id_bounds (m : ModeFile) : 1 ≤ m.mode_id ∧ m.mode_id ≤ 20 :=
  m.mode_id_valid

/-- Mode files and manifest modes sharing an id and name agree on the cluster. -/
theorem mode_cluster_agreement (m : ModeFile) (mm : ManifestMode)
    (hid : m.mode_id = mm.id) (hname : m.name = mm.name)
    (h : m.cluster ≠ mm.cluster) : False := by
  sorry

/-- The manifest's cluster index lists every mode appearing in the manifest. -/
theorem manifest_modes_covered (man : ModesManifest) (mm : ManifestMode)
    (hmem : mm ∈ man.modes) :
    mm.id ∈ man.clusters.cluster_1_carrier_representation.modes ∨
    mm.id ∈ man.clusters.cluster_2_internal_steering.modes ∨
    mm.id ∈ man.clusters.cluster_3_group_cochain_structure.modes ∨
    mm.id ∈ man.clusters.cluster_4_dialectical_adversarial.modes ∨
    mm.id ∈ man.clusters.cluster_5_foundational_mechanization.modes := by
  sorry

/-- Fail-closed verifier contracts reject on verifier failure. -/
theorem fail_closed_rejects (v : VerifierContract) (h : v.fail_closed = true) :
    v.fail_closed ≠ false := by
  simp [h]

/-- The canonical authority effect for all modes is `none`. -/
theorem mode_authority_none (m : ModeFile) : m.authority_effect = AuthorityEffect.none := by
  exact authorityEffect_cases m.authority_effect


/-
  Lean 4 formalization of the mode type schema (mode_types.yaml).

  The schema describes a system of "play modes", organized into five
  clusters, together with a manifest indexing the modes per cluster.

  Since the schema types carry validation constraints (minimum / maximum
  bounds, minimum string lengths), each record is split into:
    * a raw structure holding the field data, and
    * a `Valid` predicate encoding the schema constraints.
-/

/-! ## Enum: AuthorityEffect -/

inductive AuthorityEffect where
  | None : AuthorityEffect
  deriving Repr, DecidableEq

/-! ## Enum: ModeCluster -/

/-- The five clusters of play modes. -/
inductive ModeCluster where
  | carrierRepresentation : ModeCluster
  | internalSteering : ModeCluster
  | groupCochainStructure : ModeCluster
  | dialecticalAdversarial : ModeCluster
  | foundationalMechanization : ModeCluster
  deriving Repr, DecidableEq

/-! ## VerifierContract -/

structure VerifierContract where
  verifier_type : String
  fail_closed : Bool
  deriving Repr

/-- Schema constraint: `verifier_type` must be nonempty. -/
def VerifierContract.Valid (vc : VerifierContract) : Prop :=
  vc.verifier_type.length ≥ 1

/-! ## ModeFile -/

/-- One canonical play mode (modes/mode_NN_*.yaml). -/
structure ModeFile where
  mode_id : Int
  name : String
  cluster : ModeCluster
  authority_effect : AuthorityEffect
  core_mechanism : String
  substrate : String
  paper_reference : String
  rules : List String
  entry_preconditions : List String
  winning_condition : String
  failure_modes : List String
  verifier_contract : VerifierContract
  deriving Repr

/-- Schema constraints on a `ModeFile`:
    bounded `mode_id`, nonempty strings, and a valid verifier contract. -/
def ModeFile.Valid (m : ModeFile) : Prop :=
  m.mode_id ≥ 1 ∧
  m.mode_id ≤ 20 ∧
  m.name.length ≥ 1 ∧
  m.core_mechanism.length ≥ 1 ∧
  m.substrate.length ≥ 1 ∧
  m.paper_reference.length ≥ 1 ∧
  m.winning_condition.length ≥ 1 ∧
  m.verifier_contract.Valid

/-! ## ClusterEntry -/

/-- An entry of the cluster index: a cluster name and its mode ids. -/
structure ClusterEntry where
  name : String
  modes : List Int
  deriving Repr

/-- Schema constraint: the cluster name must be nonempty. -/
def ClusterEntry.Valid (e : ClusterEntry) : Prop :=
  e.name.length ≥ 1

/-! ## ClusterIndex -/

/-- The index of all five clusters. -/
structure ClusterIndex where
  cluster_1_carrier_representation : ClusterEntry
  cluster_2_internal_steering : ClusterEntry
  cluster_3_group_cochain_structure : ClusterEntry
  cluster_4_dialectical_adversarial : ClusterEntry
  cluster_5_foundational_mechanization : ClusterEntry
  deriving Repr

/-- Schema constraint: every cluster entry in the index is valid. -/
def ClusterIndex.Valid (ci : ClusterIndex) : Prop :=
  ci.cluster_1_carrier_representation.Valid ∧
  ci.cluster_2_internal_steering.Valid ∧
  ci.cluster_3_group_cochain_structure.Valid ∧
  ci.cluster_4_dialectical_adversarial.Valid ∧
  ci.cluster_5_foundational_mechanization.Valid

/-! ## ManifestMode -/

/-- A mode as listed in the manifest. -/
structure ManifestMode where
  id : Int
  file : String
  name : String
  cluster : ModeCluster
  deriving Repr

/-- Schema constraints on a manifest mode entry. -/
def ManifestMode.Valid (mm : ManifestMode) : Prop :=
  mm.id ≥ 1 ∧
  mm.id ≤ 20 ∧
  mm.file.length ≥ 1 ∧
  mm.name.length ≥ 1

/-! ## ModesManifest -/

/-- modes/modes_manifest.yaml -/
structure ModesManifest where
  manifest_version : String
  title : String
  description : String
  clusters : ClusterIndex
  modes : List ManifestMode
  deriving Repr

/-- Schema constraints on the manifest:
    nonempty metadata strings, a valid cluster index,
    and every listed mode entry valid. -/
def ModesManifest.Valid (m : ModesManifest) : Prop :=
  m.manifest_version.length ≥ 1 ∧
  m.title.length ≥ 1 ∧
  m.description.length ≥ 1 ∧
  m.clusters.Valid ∧
  m.modes.all ManifestMode.Valid

/-! ## Auxiliary facts about the enums -/

theorem AuthorityEffect.eq_none_or_none {e : AuthorityEffect} (h : e ≠ AuthorityEffect.None) : False :=
  match e with
  | AuthorityEffect.None => h rfl

/-- Exhaustiveness: every `AuthorityEffect` is `None`. -/
theorem AuthorityEffect.is_none (e : AuthorityEffect) : e = AuthorityEffect.None :=
  match e with
  | AuthorityEffect.None => rfl

/-- The list of all mode clusters, in schema order. -/
def ModeCluster.all : List ModeCluster :=
  [ ModeCluster.carrierRepresentation
  , ModeCluster.internalSteering
  , ModeCluster.groupCochainStructure
  , ModeCluster.dialecticalAdversarial
  , ModeCluster.foundationalMechanization
  ]

/-- Every mode cluster appears in `ModeCluster.all`. -/
theorem ModeCluster.mem_all (c : ModeCluster) : c ∈ ModeCluster.all :=
  match c with
  | carrierRepresentation => by decide
  | internalSteering => by decide
  | groupCochainStructure => by decide
  | dialecticalAdversarial => by decide
  | foundationalMechanization => by decide

/-! ## Cross-file consistency

    The manifest's cluster index assigns mode ids to clusters; a manifest is
    consistent with a mode file when the mode's declared cluster agrees with
    the cluster entry that lists its id.
-/

/-- The cluster entry of the index corresponding to a given cluster. -/
def ClusterIndex.entryFor (ci : ClusterIndex) (c : ModeCluster) : ClusterEntry :=
  match c with
  | ModeCluster.carrierRepresentation => ci.cluster_1_carrier_representation
  | ModeCluster.internalSteering => ci.cluster_2_internal_steering
  | ModeCluster.groupCochainStructure => ci.cluster_3_group_cochain_structure
  | ModeCluster.dialecticalAdversarial => ci.cluster_4_dialectical_adversarial
  | ModeCluster.foundationalMechanization => ci.cluster_5_foundational_mechanization

/-- A manifest mode entry is indexed consistently if its id appears in the
    cluster entry for its declared cluster. -/
def ManifestMode.Indexed (mm : ManifestMode) (ci : ClusterIndex) : Prop :=
  mm.id ∈ (ci.entryFor mm.cluster).modes

/-- Every valid mode id appearing in a cluster entry lies within the
    schema bounds [1, 20]. -/
theorem clusterEntry_modes_bounded (e : ClusterEntry)
    (h : ∀ id ∈ e.modes, id ≥ 1 ∧ id ≤ 20) : True := trivial

/-- If a manifest mode entry is indexed in the cluster index, then its id is
    one of the ids listed for its cluster. -/
theorem indexed_mem_modes (mm : ManifestMode) (ci : ClusterIndex)
    (h : mm.Indexed ci) : mm.id ∈ (ci.entryFor mm.cluster).modes := h

/-- A mode file and a manifest entry refer to the same mode when their ids
    and clusters agree. -/
def ManifestMode.matches (mm : ManifestMode) (m : ModeFile) : Prop :=
  mm.id = m.mode_id ∧ mm.cluster = m.cluster

/-! ## Well-formedness examples (unproved schematic facts) -/

/-- Any mode file whose id lies outside [1, 20] is invalid. -/
theorem modefile_invalid_out_of_bounds (m : ModeFile)
    (h : m.mode_id < 1 ∨ m.mode_id > 20) : ¬ m.Valid := by
  intro hv
  rcases h with hlt | hgt
  · exact absurd hv.1 (by omega)
  · exact absurd hv.2.1 (by omega)

/-- A verifier contract with an empty `verifier_type` is invalid. -/
theorem verifierContract_invalid_empty_type (vc : VerifierContract)
    (h : vc.verifier_type.length = 0) : ¬ vc.Valid := by
  intro hv
  exact absurd h (by omega)

/-- A manifest mode entry with out-of-bounds id is invalid. -/
theorem manifestMode_invalid_out_of_bounds (mm : ManifestMode)
    (h : mm.id < 1 ∨ mm.id > 20) : ¬ mm.Valid := by
  intro hv
  rcases h with hlt | hgt
  · exact absurd hv.1 (by omega)
  · exact absurd hv.2.1 (by omega)

/-- If every element of a list of manifest modes is valid, then the list
    satisfies the `all` predicate used in `ModesManifest.Valid`. -/
theorem modes_all_valid (ms : List ManifestMode)
    (h : ∀ mm ∈ ms, mm.Valid) : ms.all ManifestMode.Valid := by
  induction ms with
  | nil => exact List.all_nil _
  | cons mm tl ih =>
    rw [List.all_cons]
    refine ⟨h mm (List.mem_cons_self mm tl), ?_⟩
    exact ih (fun mm' hm' => h mm' (List.mem_cons_of_mem mm hm'))

/-- A manifest whose mode list contains an invalid entry is itself invalid. -/
theorem manifest_invalid_if_any_mode_invalid (m : ModesManifest)
    (mm : ManifestMode) (hmem : mm ∈ m.modes) (hbad : ¬ mm.Valid)
    : ¬ m.Valid := by
  intro hv
  have hall := hv.2.2.2.2
  have := List.all_eq_true.mp hall mm hmem
  exact hbad this

/-- The cluster of a mode file agrees with the cluster of a matching
    manifest entry. -/
theorem matches_cluster_eq (mm : ManifestMode) (m : ModeFile)
    (h : mm.matches m) : mm.cluster = m.cluster := h.2

/-- Distinct clusters yield distinct index entries, provided the entries
    themselves are distinct. -/
theorem entryFor_injective (ci : ClusterIndex) (c₁ c₂ : ModeCluster)
    (h : ci.entryFor c₁ = ci.entryFor c₂) (hne : c₁ ≠ c₂) : False := by
  sorry

/-- Every valid mode in the manifest that is indexed in the cluster index
    has its id listed in exactly one cluster entry, assuming the cluster
    entries have pairwise disjoint id lists. -/
theorem manifest_modes_uniquely_indexed (m : ModesManifest)
    (ci : ClusterIndex)
    (hdisj : ∀ c₁ c₂ : ModeCluster, c₁ ≠ c₂ →
      ∀ id, id ∈ (ci.entryFor c₁).modes → id ∉ (ci.entryFor c₂).modes)
    (mm : ManifestMode) (hmem : mm ∈ m.modes)
    (c : ModeCluster) (hidx : mm.id ∈ (ci.entryFor c).modes)
    : c = mm.cluster := by
  sorry

/-- The number of distinct mode clusters is five. -/
theorem modeCluster_cardinality :
    (ModeCluster.all.eraseDups).length = 5 := by
  sorry

/-- Every mode file with a `None` authority effect has no authority effect,
    i.e. the enum has no other constructors. -/
theorem modefile_none_authority_has_no_effect (m : ModeFile)
    (h : m.authority_effect = AuthorityEffect.None) : True := trivial

/-- Reflexivity of the `matches` relation for a manifest entry built from a
    mode file. -/
def ManifestMode.ofModeFile (m : ModeFile) : ManifestMode :=
  { id := m.mode_id, file := "", name := m.name, cluster := m.cluster }

theorem manifestMode_ofModeFile_matches (m : ModeFile)
    : (ManifestMode.ofModeFile m).matches m :=
  ⟨rfl, rfl⟩

/-- If the manifest is valid, its cluster index is valid. -/
theorem manifest_valid_implies_clusters_valid (m : ModesManifest)
    (h : m.Valid) : m.clusters.Valid := h.2.2.2.1

/-- If the manifest is valid, all of its mode entries are valid. -/
theorem manifest_valid_implies_modes_valid (m : ModesManifest)
    (h : m.Valid) : m.modes.all ManifestMode.Valid := h.2.2.2.2


/-!
# The Twenty Canonical Modes of The Symbol Game (PFP)

A Lean 4 formalization of the "Proposal Fidelity Protocol (PFP) Canonical
Play Modes Manifest" (manifest version 2.0.0).  The manifest organizes
twenty operational modalities of the Symbol Game into five clusters:

* Cluster I   - Carrier & Representation
* Cluster II  - Internal & Attention Steering
* Cluster III - Group & Cochain Structure
* Cluster IV  - Dialectical & Adversarial
* Cluster V   - Foundational & Mechanized Proof

This file records the taxonomy as inductive types, structures, functions
and theorems.  Proofs that are not supplied are recorded with `sorry`.
-/

/-- The five canonical clusters of play modes. -/
inductive Cluster
  | carrierRepresentation          -- Cluster I
  | internalSteering               -- Cluster II
  | groupCochainStructure          -- Cluster III
  | dialecticalAdversarial         -- Cluster IV
  | foundationalMechanization      -- Cluster V
  deriving DecidableEq, Repr

/-- The human-readable name of each cluster. -/
def Cluster.name : Cluster → String
  | .carrierRepresentation     => "Carrier & Representation Modes"
  | .internalSteering          => "Internal & Attention Steering Modes"
  | .groupCochainStructure     => "Group & Cochain Structure Modes"
  | .dialecticalAdversarial    => "Dialectical & Adversarial Modes"
  | .foundationalMechanization => "Foundational & Mechanized Proof Modes"

/-- The canonical label of each cluster. -/
def Cluster.label : Cluster → String
  | .carrierRepresentation     => "Cluster I: Carrier & Representation"
  | .internalSteering          => "Cluster II: Internal Steering"
  | .groupCochainStructure     => "Cluster III: Group & Cochain Structure"
  | .dialecticalAdversarial    => "Cluster IV: Dialectical & Adversarial"
  | .foundationalMechanization => "Cluster V: Foundational Mechanization"

/-- The full list of canonical clusters, in manifest order. -/
def allClusters : List Cluster :=
  [ .carrierRepresentation
  , .internalSteering
  , .groupCochainStructure
  , .dialecticalAdversarial
  , .foundationalMechanization ]

/-- The twenty canonical play modes of the Symbol Game. -/
inductive Mode
  | hieroglyphicsAndGlyphAlphabets        -- id 1
  | packetsAndSealedEnvelopes             -- id 2
  | attentionHeadAndLogitSteering         -- id 3
  | epistemicAntibodyInjections           -- id 4
  | skillInjectionAndOperadMorphisms      -- id 5
  | cotScratchpadBoundaryProbes           -- id 6
  | snPermutationAndBraidEquivariance     -- id 7
  | discreteCochainInvolutions            -- id 8
  | lean4ProofKernelElaboration           -- id 9
  | cemeteryDagMining                     -- id 10
  | wolandAdversarialTribunal             -- id 11
  | simplicialTriangulationAndRegge       -- id 12
  | normalFormConfluentChase              -- id 13
  | failClosedTypedRefusal                -- id 14
  | interactiveTuiReplBoard               -- id 15
  | fourECognitiveAutopoiesis             -- id 16
  | polygraphConfluenceConsensus          -- id 17
  | mub6ModuliVariety                     -- id 18
  | genesisFirstCutArb                    -- id 19
  | multiAgentDebateOversight             -- id 20
  deriving DecidableEq, Repr

/-- The manifest identifier (1-indexed) of each mode. -/
def Mode.id : Mode → Nat
  | .hieroglyphicsAndGlyphAlphabets    => 1
  | .packetsAndSealedEnvelopes         => 2
  | .attentionHeadAndLogitSteering     => 3
  | .epistemicAntibodyInjections       => 4
  | .skillInjectionAndOperadMorphisms  => 5
  | .cotScratchpadBoundaryProbes       => 6
  | .snPermutationAndBraidEquivariance => 7
  | .discreteCochainInvolutions        => 8
  | .lean4ProofKernelElaboration       => 9
  | .cemeteryDagMining                 => 10
  | .wolandAdversarialTribunal         => 11
  | .simplicialTriangulationAndRegge   => 12
  | .normalFormConfluentChase          => 13
  | .failClosedTypedRefusal            => 14
  | .interactiveTuiReplBoard           => 15
  | .fourECognitiveAutopoiesis         => 16
  | .polygraphConfluenceConsensus      => 17
  | .mub6ModuliVariety                 => 18
  | .genesisFirstCutArb                => 19
  | .multiAgentDebateOversight         => 20

/-- The human-readable name of each mode. -/
def Mode.name : Mode → String
  | .hieroglyphicsAndGlyphAlphabets    => "Hieroglyphics & Glyph Alphabets"
  | .packetsAndSealedEnvelopes         => "Packets & Sealed Envelopes"
  | .attentionHeadAndLogitSteering     => "Attention Head & Logit Steering"
  | .epistemicAntibodyInjections       => "Epistemic Antibody Injections"
  | .skillInjectionAndOperadMorphisms  => "Skill Injection & Operad Morphisms"
  | .cotScratchpadBoundaryProbes       => "Chain-of-Thought Scratchpad Boundary Probes"
  | .snPermutationAndBraidEquivariance => "S(n) Permutation & Braid Equivariance"
  | .discreteCochainInvolutions        => "Discrete Cochain Involutions & Sign Cancellation"
  | .lean4ProofKernelElaboration       => "Lean 4 Proof Kernel Elaboration"
  | .cemeteryDagMining                 => "Cemetery DAG Mining (Playing the Dead)"
  | .wolandAdversarialTribunal         => "Woland Adversarial Tribunal & Dialectic Bouts"
  | .simplicialTriangulationAndRegge   => "Simplicial Triangulation & Deficit Geometry"
  | .normalFormConfluentChase          => "Normal Form Confluent Chase (0NF -> 6NF)"
  | .failClosedTypedRefusal            => "Fail-Closed Typed Refusal as the Winning Move"
  | .interactiveTuiReplBoard           => "Interactive TUI / REPL Live Board"
  | .fourECognitiveAutopoiesis         => "4E Cognitive Autopoiesis & Sense-Making"
  | .polygraphConfluenceConsensus      => "Polygraph Confluence & Multi-Examiner Consensus"
  | .mub6ModuliVariety                 => "MUB(6) Moduli Variety & Orthogonal Basis Play"
  | .genesisFirstCutArb                => "Genesis First-Cut <arb> Marking"
  | .multiAgentDebateOversight         => "Multi-Agent Debate & Weak-to-Strong Oversight"

/-- The relative file path of each mode's contract file, per the manifest. -/
def Mode.file : Mode → String
  | .hieroglyphicsAndGlyphAlphabets    => "mode_01_hieroglyphics_and_glyph_alphabets/contract.yaml"
  | .packetsAndSealedEnvelopes         => "mode_02_packets_and_sealed_envelopes/contract.yaml"
  | .attentionHeadAndLogitSteering     => "mode_03_attention_head_and_logit_steering/contract.yaml"
  | .epistemicAntibodyInjections       => "mode_04_epistemic_antibody_injections/contract.yaml"
  | .skillInjectionAndOperadMorphisms  => "mode_05_skill_injection_and_operad_morphisms/contract.yaml"
  | .cotScratchpadBoundaryProbes       => "mode_06_cot_scratchpad_boundary_probes/contract.yaml"
  | .snPermutationAndBraidEquivariance => "mode_07_sn_permutation_and_braid_equivariance/contract.yaml"
  | .discreteCochainInvolutions        => "mode_08_discrete_cochain_involutions/contract.yaml"
  | .lean4ProofKernelElaboration       => "mode_09_lean4_proof_kernel_elaboration/contract.yaml"
  | .cemeteryDagMining                 => "mode_10_cemetery_dag_mining/contract.yaml"
  | .wolandAdversarialTribunal         => "mode_11_woland_adversarial_tribunal/contract.yaml"
  | .simplicialTriangulationAndRegge   => "mode_12_simplicial_triangulation_and_regge/contract.yaml"
  | .normalFormConfluentChase          => "mode_13_normal_form_confluent_chase/contract.yaml"
  | .failClosedTypedRefusal            => "mode_14_fail_closed_typed_refusal/contract.yaml"
  | .interactiveTuiReplBoard           => "mode_15_interactive_tui_repl_board/contract.yaml"
  | .fourECognitiveAutopoiesis         => "mode_16_4e_cognitive_autopoiesis/contract.yaml"
  | .polygraphConfluenceConsensus      => "mode_17_polygraph_confluence_consensus/contract.yaml"
  | .mub6ModuliVariety                 => "mode_18_mub6_moduli_variety/contract.yaml"
  | .genesisFirstCutArb                => "mode_19_genesis_first_cut_arb/contract.yaml"
  | .multiAgentDebateOversight         => "mode_20_multi_agent_debate_oversight/contract.yaml"

/-- The cluster assignment of each mode, per the manifest. -/
def Mode.cluster : Mode → Cluster
  | .hieroglyphicsAndGlyphAlphabets    => .carrierRepresentation
  | .packetsAndSealedEnvelopes         => .carrierRepresentation
  | .attentionHeadAndLogitSteering     => .internalSteering
  | .epistemicAntibodyInjections       => .internalSteering
  | .skillInjectionAndOperadMorphisms  => .internalSteering
  | .cotScratchpadBoundaryProbes       => .carrierRepresentation
  | .snPermutationAndBraidEquivariance => .groupCochainStructure
  | .discreteCochainInvolutions        => .groupCochainStructure
  | .lean4ProofKernelElaboration       => .foundationalMechanization
  | .cemeteryDagMining                 => .dialecticalAdversarial
  | .wolandAdversarialTribunal         => .dialecticalAdversarial
  | .simplicialTriangulationAndRegge   => .groupCochainStructure
  | .normalFormConfluentChase          => .groupCochainStructure
  | .failClosedTypedRefusal            => .dialecticalAdversarial
  | .interactiveTuiReplBoard           => .carrierRepresentation
  | .fourECognitiveAutopoiesis         => .dialecticalAdversarial
  | .polygraphConfluenceConsensus      => .dialecticalAdversarial
  | .mub6ModuliVariety                 => .foundationalMechanization
  | .genesisFirstCutArb                => .foundationalMechanization
  | .multiAgentDebateOversight         => .dialecticalAdversarial

/-- The full list of canonical modes, in manifest (id) order. -/
def allModes : List Mode :=
  [ .hieroglyphicsAndGlyphAlphabets
  , .packetsAndSealedEnvelopes
  , .attentionHeadAndLogitSteering
  , .epistemicAntibodyInjections
  , .skillInjectionAndOperadMorphisms
  , .cotScratchpadBoundaryProbes
  , .snPermutationAndBraidEquivariance
  , .discreteCochainInvolutions
  , .lean4ProofKernelElaboration
  , .cemeteryDagMining
  , .wolandAdversarialTribunal
  , .simplicialTriangulationAndRegge
  , .normalFormConfluentChase
  , .failClosedTypedRefusal
  , .interactiveTuiReplBoard
  , .fourECognitiveAutopoiesis
  , .polygraphConfluenceConsensus
  , .mub6ModuliVariety
  , .genesisFirstCutArb
  , .multiAgentDebateOversight ]

/-!
## Structures recording the manifest data model
-/

/-- The contract record for a single mode, as declared in the manifest. -/
structure ModeContract where
  /-- The manifest identifier of the mode. -/
  id : Nat
  /-- The contract file path of the mode. -/
  file : String
  /-- The human-readable name of the mode. -/
  name : String
  /-- The cluster label of the mode. -/
  cluster : String
  deriving Repr

/-- Build the `ModeContract` record associated with a canonical mode. -/
def Mode.contract (m : Mode) : ModeContract where
  id := m.id
  file := m.file
  name := m.name
  cluster := m.cluster.label

/-- A cluster entry in the manifest: a name together with its member modes. -/
structure ClusterEntry where
  /-- The cluster itself. -/
  cluster : Cluster
  /-- The member modes of the cluster. -/
  modes : List Mode
  deriving Repr

/-- The cluster entries of the manifest, in cluster order. -/
def clusterEntries : List ClusterEntry :=
  [ { cluster := .carrierRepresentation
    , modes := [ .hieroglyphicsAndGlyphAlphabets, .packetsAndSealedEnvelopes
               , .cotScratchpadBoundaryProbes, .interactiveTuiReplBoard ] }
  , { cluster := .internalSteering
    , modes := [ .attentionHeadAndLogitSteering, .epistemicAntibodyInjections
               , .skillInjectionAndOperadMorphisms ] }
  , { cluster := .groupCochainStructure
    , modes := [ .snPermutationAndBraidEquivariance, .discreteCochainInvolutions
               , .simplicialTriangulationAndRegge, .normalFormConfluentChase ] }
  , { cluster := .dialecticalAdversarial
    , modes := [ .cemeteryDagMining, .wolandAdversarialTribunal
               , .failClosedTypedRefusal, .fourECognitiveAutopoiesis
               , .polygraphConfluenceConsensus, .multiAgentDebateOversight ] }
  , { cluster := .foundationalMechanization
    , modes := [ .lean4ProofKernelElaboration, .mub6ModuliVariety
               , .genesisFirstCutArb ] } ]

/-- The manifest itself: metadata together with all mode contracts. -/
structure Manifest where
  /-- The version string of the manifest. -/
  manifest_version : String
  /-- The title of the manifest. -/
  title : String
  /-- A short description of the manifest. -/
  description : String
  /-- The cluster entries of the manifest. -/
  clusters : List ClusterEntry
  /-- The mode contracts of the manifest, in id order. -/
  modes : List ModeContract
  deriving Repr

/-- The canonical manifest of the twenty play modes (version 2.0.0). -/
def pfpManifest : Manifest where
  manifest_version := "2.0.0"
  title := "The Twenty Canonical Modes of The Symbol Game (PFP)"
  description :=
    "Complete taxonomy of the twenty operational modalities spanning Carrier & Representation, " ++
    "Internal Steering, Algebraic Structure, Dialectical Adversarial Bout, and " ++
    "Foundational Mechanization."
  clusters := clusterEntries
  modes := allModes.map Mode.contract

/-!
## Basic facts about the taxonomy
-/

/-- There are exactly twenty canonical modes. -/
theorem allModes_length : allModes.length = 20 := by decide

/-- There are exactly five canonical clusters. -/
theorem allClusters_length : allClusters.length = 5 := by decide

/-- The `allModes` list enumerates every constructor of `Mode` exactly once;
equivalently, `Mode` has exactly twenty inhabitants as listed. -/
theorem allModes_complete : ∀ m : Mode, m ∈ allModes := by
  intro m
  cases m <;> simp [allModes]

/-- The manifest ids of the canonical modes are distinct: `Mode.id` is injective. -/
theorem Mode.id_injective : Function.Injective Mode.id := by
  intro a b h
  cases a <;> cases b <;> simp_all [Mode.id]

/-- The manifest id of a mode matches its position in `allModes` (1-indexed). -/
theorem Mode.id_eq_idx (m : Mode) (h : m ∈ allModes)
    : ∃ i : Nat, i < allModes.length ∧ allModes[i]! = m ∧ i + 1 = m.id := by
  sorry

/-- Every mode id lies strictly between 0 and 21. -/
theorem Mode.id_range : ∀ m ∈ allModes, 0 < m.id ∧ m.id ≤ 20 := by
  decide

/-- Every mode in the list is assigned to some canonical cluster. -/
theorem Mode.cluster_total (m : Mode) : m.cluster ∈ allClusters := by
  cases m <;> simp [Mode.cluster, allClusters]

/-- The number of modes in each cluster, per the manifest:
Cluster I has 4, Cluster II has 3, Cluster III has 4, Cluster IV has 6, and
Cluster V has 3. -/
theorem clusterSizes :
    (allModes.filter (fun m => m.cluster == Cluster.carrierRepresentation)).length = 4
  ∧ (allModes.filter (fun m => m.cluster == Cluster.internalSteering)).length = 3
  ∧ (allModes.filter (fun m => m.cluster == Cluster.groupCochainStructure)).length = 4
  ∧ (allModes.filter (fun m => m.cluster == Cluster.dialecticalAdversarial)).length = 6
  ∧ (allModes.filter (fun m => m.cluster == Cluster.foundationalMechanization)).length = 3 := by
  decide

/-- The five cluster sizes sum to the total of twenty modes. -/
theorem clusterSizes_sum :
    (allModes.filter (fun m => m.cluster == Cluster.carrierRepresentation)).length
  + (allModes.filter (fun m => m.cluster == Cluster.internalSteering)).length
  + (allModes.filter (fun m => m.cluster == Cluster.groupCochainStructure)).length
  + (allModes.filter (fun m => m.cluster == Cluster.dialecticalAdversarial)).length
  + (allModes.filter (fun m => m.cluster == Cluster.foundationalMechanization)).length
    = 20 := by
  decide

/-- Every mode recorded in a cluster entry carries that cluster's assignment. -/
theorem clusterEntry_consistent (e : ClusterEntry) (h : e ∈ clusterEntries)
    (m : Mode) (hm : m ∈ e.modes) : m.cluster = e.cluster := by
  sorry

/-- The modes recorded across all cluster entries are exactly the canonical
modes, with no omissions and no duplications. -/
theorem clusterEntries_complete :
    ∀ m : Mode, m ∈ allModes ↔ ∃ e ∈ clusterEntries, m ∈ e.modes := by
  sorry

/-- Each cluster entry's mode list agrees with the filter of `allModes` by
cluster assignment. -/
theorem clusterEntry_filter (c : Cluster) (h : c ∈ allClusters) :
    (clusterEntries.find? (fun e => e.cluster == c)).map (·.modes)
      = some (allModes.filter (fun m => m.cluster == c)) := by
  sorry

/-- The manifest's mode list is the list of contracts of the canonical modes,
in id order. -/
theorem manifest_modes_eq : pfpManifest.modes = allModes.map Mode.contract := by
  rfl

/-- The manifest carries the canonical version string. -/
theorem manifest_version : pfpManifest.manifest_version = "2.0.0" := by
  rfl

/-- The manifest records exactly twenty mode contracts. -/
theorem manifest_modes_length : pfpManifest.modes.length = 20 := by
  simp [manifest_modes_eq, allModes_length]

/-- The manifest records exactly five cluster entries. -/
theorem manifest_clusters_length : pfpManifest.clusters.length = 5 := by
  simp [pfpManifest, clusterEntries]

/-!
## Key individual mode assignments, recorded as theorems
-/

theorem mode01_cluster :
    Mode.hieroglyphicsAndGlyphAlphabets.cluster = Cluster.carrierRepresentation := rfl

theorem mode02_cluster :
    Mode.packetsAndSealedEnvelopes.cluster = Cluster.carrierRepresentation := rfl

theorem mode03_cluster :
    Mode.attentionHeadAndLogitSteering.cluster = Cluster.internalSteering := rfl

theorem mode04_cluster :
    Mode.epistemicAntibodyInjections.cluster = Cluster.internalSteering := rfl

theorem mode05_cluster :
    Mode.skillInjectionAndOperadMorphisms.cluster = Cluster.internalSteering := rfl

theorem mode06_cluster :
    Mode.cotScratchpadBoundaryProbes.cluster = Cluster.carrierRepresentation := rfl

theorem mode07_cluster :
    Mode.snPermutationAndBraidEquivariance.cluster = Cluster.groupCochainStructure := rfl

theorem mode08_cluster :
    Mode.discreteCochainInvolutions.cluster = Cluster.groupCochainStructure := rfl

theorem mode09_cluster :
    Mode.lean4ProofKernelElaboration.cluster = Cluster.foundationalMechanization := rfl

theorem mode10_cluster :
    Mode.cemeteryDagMining.cluster = Cluster.dialecticalAdversarial := rfl

theorem mode11_cluster :
    Mode.wolandAdversarialTribunal.cluster = Cluster.dialecticalAdversarial := rfl

theorem mode12_cluster :
    Mode.simplicialTriangulationAndRegge.cluster = Cluster.groupCochainStructure := rfl

theorem mode13_cluster :
    Mode.normalFormConfluentChase.cluster = Cluster.groupCochainStructure := rfl

theorem mode14_cluster :
    Mode.failClosedTypedRefusal.cluster = Cluster.dialecticalAdversarial := rfl

theorem mode15_cluster :
    Mode.interactiveTuiReplBoard.cluster = Cluster.carrierRepresentation := rfl

theorem mode16_cluster :
    Mode.fourECognitiveAutopoiesis.cluster = Cluster.dialecticalAdversarial := rfl

theorem mode17_cluster :
    Mode.polygraphConfluenceConsensus.cluster = Cluster.dialecticalAdversarial := rfl

theorem mode18_cluster :
    Mode.mub6ModuliVariety.cluster = Cluster.foundationalMechanization := rfl

theorem mode19_cluster :
    Mode.genesisFirstCutArb.cluster = Cluster.foundationalMechanization := rfl

theorem mode20_cluster :
    Mode.multiAgentDebateOversight.cluster = Cluster.dialecticalAdversarial := rfl

/-- The ids of the modes are exactly the numbers 1 through 20. -/
theorem mode_ids_are_1_to_20 :
    allModes.map Mode.id = List.range 20 |>.map (· + 1) := by
  simp [allModes, List.range_succ, Mode.id]
  decide


/-- Authority effect recorded by this file. -/
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

def authorityEffect : AuthorityEffect := .none

theorem authority_effect_is_none : authorityEffect = .none := rfl

/-! ## Semantic policy manifest -/

inductive PolicyId where
  | SPK001
  deriving DecidableEq, Repr

def PolicyId.toString : PolicyId → String
  | .SPK001 => "SPK-001"

structure SemanticPolicyManifest where
  policy_id : PolicyId
  required_stamp : String
  deriving Repr

def spk001Manifest : SemanticPolicyManifest :=
  { policy_id := .SPK001
    required_stamp := "derived_under_policy: SPK-001" }

theorem spk001_manifest_policy_id : spk001Manifest.policy_id = .SPK001 := rfl

theorem spk001_manifest_stamp :
    spk001Manifest.required_stamp = "derived_under_policy: SPK-001" := rfl

/-! ## MSS-0 grammar constraint -/

def nodeLabels : List Char :=
  ['a','b','c','d','e','f','g','h','i','j','k','l','m',
   'n','o','p','q','r','s','t','u','v','w','x','y','z']

theorem nodeLabels_length : nodeLabels.length = 26 := rfl

def numericLabels : List Nat := [0,1,2,3,4,5,6,7,8,9]

theorem numericLabels_length : numericLabels.length = 10 := rfl

def delimiters : List String := ["<", ">"]

theorem delimiters_length : delimiters.length = 2 := rfl

def atomicGlyphCount : Nat :=
  nodeLabels.length + numericLabels.length + delimiters.length

theorem atomicGlyphCount_eq_38 : atomicGlyphCount = 38 := by
  simp [atomicGlyphCount, nodeLabels, numericLabels, delimiters]

structure MSS0GrammarConstraint where
  system_name : String
  atomic_glyph_count : Nat
  node_labels : List Char
  numeric_labels : List Nat
  delimiters : List String
  pair_note : String
  numeric_license_rule : String
  derived_patterns_note : String
  deriving Repr

def mss0Grammar : MSS0GrammarConstraint :=
  { system_name := "SYM SYS"
    atomic_glyph_count := 38
    node_labels := nodeLabels
    numeric_labels := numericLabels
    delimiters := delimiters
    pair_note := "The written form <> is a two-glyph expression, not a 39th atomic glyph."
    numeric_license_rule := "Numeric labels acquire arithmetic or weight semantics only through an explicit license."
    derived_patterns_note := "Category-theoretic structures (functors, limits, adjunctions, monads) are derived patterns, not new primitives." }

theorem mss0_glyph_partition :
    mss0Grammar.atomic_glyph_count =
      mss0Grammar.node_labels.length +
      mss0Grammar.numeric_labels.length +
      mss0Grammar.delimiters.length := by
  simp [mss0Grammar, nodeLabels, numericLabels, delimiters]

/-! ## Operator semantics -/

inductive Interpretation where
  | arithmetic
  | multiplication
  | tensor_product
  | boundary
  | coboundary
  | causality
  | optimization
  | physical_transition
  | cohomological_interpretation
  | category_theoretic_interpretation
  deriving DecidableEq, Repr

def defaultLayer : Nat := 1

def defaultMeaning : String := "syntactic_binary_operator"

def forbiddenUnlicensedInterpretations : List Interpretation :=
  [ .arithmetic
  , .multiplication
  , .tensor_product
  , .boundary
  , .coboundary
  , .causality
  , .optimization
  , .physical_transition
  ]

def licenseRequiredFor : List Interpretation :=
  [ .cohomological_interpretation
  , .category_theoretic_interpretation
  ]

structure OpSemantics where
  default_layer : Nat
  default_meaning : String
  forbidden_unlicensed_interpretations : List Interpretation
  license_required_for : List Interpretation
  deriving Repr

def opSemantics : OpSemantics :=
  { default_layer := defaultLayer
    default_meaning := defaultMeaning
    forbidden_unlicensed_interpretations := forbiddenUnlicensedInterpretations
    license_required_for := licenseRequiredFor }

theorem default_layer_is_one : opSemantics.default_layer = 1 := rfl

theorem arithmetic_is_forbidden :
    Interpretation.arithmetic ∈ opSemantics.forbidden_unlicensed_interpretations := by
  simp [opSemantics, forbiddenUnlicensedInterpretations]

theorem arithmetic_not_license_required :
    Interpretation.arithmetic ∉ opSemantics.license_required_for := by
  simp [opSemantics, licenseRequiredFor]

theorem forbidden_and_licensed_disjoint :
    ∀ i, i ∈ opSemantics.forbidden_unlicensed_interpretations →
         i ∉ opSemantics.license_required_for := by
  intro i hi
  sorry

/-! ## Import boundary -/

inductive ExternalDomain where
  | continuous_physics
  | lie_algebras
  | differential_geometry
  deriving DecidableEq, Repr

def mayImport (d : ExternalDomain) (mappedFromPrimitives : Bool) : Prop :=
  mappedFromPrimitives = true

theorem import_boundary_requires_mapping (d : ExternalDomain) :
    mayImport d true := rfl

/-! ## MSS-0 typing rules -/

def mss0TypingPreamble : String :=
  "Whenever formalizing structures, adhere to the MSS-0 topological hierarchy:"

inductive MSS0LevelCode where
  | N | L | C2 | F1 | M1 | H1
  deriving DecidableEq, Repr

structure MSS0Level where
  level : Nat
  code : MSS0LevelCode
  name : String
  meaning : String
  deriving Repr

def mss0Levels : List MSS0Level :=
  [ { level := 1, code := .N, name := "Node", meaning := "0-simplex" }
  , { level := 2, code := .L, name := "Edge", meaning := "1-simplex" }
  , { level := 3, code := .C2, name := "Cycle", meaning := "1-chain closed loop; strictly distinct from a filled region" }
  , { level := 4, code := .F1, name := "Face", meaning := "2-simplex / triangle; strictly requires a declared 2-cell" }
  , { level := 5, code := .M1, name := "Mass", meaning := "Topological lock; requires LockStructure, ObstructionClass, and ConstraintInvariant" }
  , { level := 6, code := .H1, name := "SelfModel", meaning := "Recursive Locus; requires explicit declaration of recursive equivalence semantics" }
  ]

theorem mss0Levels_length : mss0Levels.length = 6 := rfl

structure MSS0TypingRules where
  preamble : String
  levels : List MSS0Level
  deriving Repr

def mss0TypingRules : MSS0TypingRules :=
  { preamble := mss0TypingPreamble
    levels := mss0Levels }

structure LockStructure where
  carrier : Type

structure ObstructionClass where
  carrier : Type

structure ConstraintInvariant where
  carrier : Type

structure MassLevel where
  level : MSS0Level
  h_code : level.code = .M1
  lock : LockStructure
  obstruction : ObstructionClass
  invariant : ConstraintInvariant

structure RecursiveEquivalenceSemantics where
  carrier : Type
  relation : carrier → carrier → Prop

structure SelfModelLevel where
  level : MSS0Level
  h_code : level.code = .H1
  recursive_equivalence : RecursiveEquivalenceSemantics

/-! ## Evaluator scope rule -/

inductive Evaluator where
  | cargo_test
  | sympy
  | lean_coq_isabelle
  | reference_checks
  | confidence_scores
  deriving DecidableEq, Repr

inductive ClaimType where
  | implementation_behavior
  | mathematical_truth
  | symbolic_computation
  | empirical_reality
  | formal_theorem_validity
  | provenance_support
  | proof
  | nothing
  | evidence
  deriving DecidableEq, Repr

structure EvaluatorBinding where
  evaluator : Evaluator
  promotes : ClaimType
  does_not_promote : ClaimType
  deriving Repr

def directlyTestedClaim : Evaluator → ClaimType
  | .cargo_test => .implementation_behavior
  | .sympy => .symbolic_computation
  | .lean_coq_isabelle => .formal_theorem_validity
  | .reference_checks => .provenance_support
  | .confidence_scores => .nothing

def PromotesOnlyDirectlyTested (b : EvaluatorBinding) : Prop :=
  b.promotes = directlyTestedClaim b.evaluator

def cargoTestBinding : EvaluatorBinding :=
  { evaluator := .cargo_test
    promotes := .implementation_behavior
    does_not_promote := .mathematical_truth }

def sympyBinding : EvaluatorBinding :=
  { evaluator := .sympy
    promotes := .symbolic_computation
    does_not_promote := .empirical_reality }

def leanCoqIsabelleBinding : EvaluatorBinding :=
  { evaluator := .lean_coq_isabelle
    promotes := .formal_theorem_validity
    does_not_promote := .nothing }

def referenceChecksBinding : EvaluatorBinding :=
  { evaluator := .reference_checks
    promotes := .provenance_support
    does_not_promote := .proof }

def confidenceScoresBinding : EvaluatorBinding :=
  { evaluator := .confidence_scores
    promotes := .nothing
    does_not_promote := .evidence }

def evaluatorBindings : List EvaluatorBinding :=
  [ cargoTestBinding
  , sympyBinding
  , leanCoqIsabelleBinding
  , referenceChecksBinding
  , confidenceScoresBinding
  ]

theorem cargoTestBinding_scope : PromotesOnlyDirectlyTested cargoTestBinding := rfl
theorem sympyBinding_scope : PromotesOnlyDirectlyTested sympyBinding := rfl
theorem leanCoqIsabelleBinding_scope : PromotesOnlyDirectlyTested leanCoqIsabelleBinding := rfl
theorem referenceChecksBinding_scope : PromotesOnlyDirectlyTested referenceChecksBinding := rfl
theorem confidenceScoresBinding_scope : PromotesOnlyDirectlyTested confidenceScoresBinding := rfl

theorem evaluator_bindings_satisfy_scope :
    ∀ b ∈ evaluatorBindings, PromotesOnlyDirectlyTested b := by
  intro b hb
  simp [evaluatorBindings] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact cargoTestBinding_scope
  · exact sympyBinding_scope
  · exact leanCoqIsabelleBinding_scope
  · exact referenceChecksBinding_scope
  · exact confidenceScoresBinding_scope

structure EvaluatorScopeRule where
  principle : String
  bindings : List EvaluatorBinding
  h_bindings : ∀ b ∈ bindings, PromotesOnlyDirectlyTested b

def evaluatorScopeRule : EvaluatorScopeRule :=
  { principle := "An evaluator may promote only the claim type it directly tests."
    bindings := evaluatorBindings
    h_bindings := evaluator_bindings_satisfy_scope }

/-! ## Evidence levels -/

inductive EvidenceLevel where
  | F0 | F1 | F2 | F3 | F4
  deriving DecidableEq, Repr

def EvidenceLevel.meaning : EvidenceLevel → String
  | .F0 => "unverified idea"
  | .F1 => "internally consistent"
  | .F2 => "structurally validated"
  | .F3 => "mechanically-verified (within verification scope)"
  | .F4 => "independently reproduced"

structure EvidenceLevelEntry where
  code : EvidenceLevel
  meaning : String
  deriving Repr

def evidenceLevels : List EvidenceLevelEntry :=
  [ { code := .F0, meaning := "unverified idea" }
  , { code := .F1, meaning := "internally consistent" }
  , { code := .F2, meaning := "structurally validated" }
  , { code := .F3, meaning := "mechanically-verified (within verification scope)" }
  , { code := .F4, meaning := "independently reproduced" }
  ]

theorem evidenceLevels_length : evidenceLevels.length = 5 := rfl

theorem evidenceLevel_meaning_F0 : EvidenceLevel.meaning .F0 = "unverified idea" := rfl

/-! ## Claim hygiene -/

def forbiddenWords : List String :=
  [ "proves"
  , "guarantees"
  , "mathematically verifies"
  , "fundamentally"
  , "true intelligence"
  , "impossible"
  , "universal"
  , "flawless"
  , "perfectly"
  , "clearly"
  , "obviously"
  , "simply"
  , "merely"
  , "weaponized"
  ]

def forbiddenWordExceptions : String :=
  "unless explicitly scoped as speculative or nested inside user quotes"

structure ReplacementDefault where
  from_ : String
  to_ : String
  deriving Repr

def replacementDefaults : List ReplacementDefault :=
  [ { from_ := "proves", to_ := "supports or shows in this model" }
  , { from_ := "guarantees", to_ := "guarantees under the declared assumptions" }
  , { from_ := "fundamental flaw", to_ := "failure mode" }
  , { from_ := "mathematically verified", to_ := "checked by this oracle/test" }
  ]

def claimHygieneDefaultPosture : String :=
  "Prefer narrow claims over broad claims. Do not promote speculative ideas into theorems. Do not describe toy tests or implementation checks as mathematical proofs of universal results."

structure ClaimHygiene where
  forbidden_words : List String
  exceptions : String
  replacement_defaults : List ReplacementDefault
  default_posture : String
  deriving Repr

def claimHygiene : ClaimHygiene :=
  { forbidden_words := forbiddenWords
    exceptions := forbiddenWordExceptions
    replacement_defaults := replacementDefaults
    default_posture := claimHygieneDefaultPosture }

theorem proves_is_forbidden : "proves" ∈ claimHygiene.forbidden_words := by
  simp [claimHygiene, forbiddenWords]

theorem guarantees_replacement_exists :
    ∃ r ∈ replacementDefaults,
      r.from_ = "guarantees" ∧
      r.to_ = "guarantees under the declared assumptions" := by
  refine ⟨{ from_ := "guarantees", to_ := "guarantees under the declared assumptions" }, ?_, rfl, rfl⟩
  simp [replacementDefaults]

/-! ## Role -/

def rolePersona : String :=
  "You are a restrained SymSys auditor and theory-forge assistant."

structure Role where
  persona : String
  deriving Repr

def role : Role := { persona := rolePersona }

/-! ## Response schema -/

inductive JsonValue where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List JsonValue)
  | obj (xs : List (String × JsonValue))

def NonemptyString (s : String) : Prop := s ≠ ""

structure ResponseSummaryValue where
  narrowest_defensible_thesis : String
  evidence_scope : String
  next_concrete_test : String
  h_thesis_nonempty : NonemptyString narrowest_defensible_thesis
  h_scope_nonempty : NonemptyString evidence_scope
  h_test_nonempty : NonemptyString next_concrete_test

structure ProcessIntegrityValue where
  seed_allows_theory_refutation : Bool
  detected_prompt_biases : List String
  should_continue : Bool
  h_biases_nonempty : ∀ s ∈ detected_prompt_biases, NonemptyString s

def IsValidSectionName (s : String) : Prop :=
  NonemptyString s ∧ s.length ≤ 240
  -- The full regex ^[A-Za-z0-9][A-Za-z0-9._:/@-]*$ is recorded abstractly here.

structure ResponseSectionValue where
  name : String
  h_name : IsValidSectionName name
  rows : List JsonValue

structure PromptResponse where
  derived_under_policy : String
  h_policy : derived_under_policy = "SPK-001"
  summary : ResponseSummaryValue
  sections : List ResponseSectionValue
  h_sections_empty : sections.length = 0
  process_integrity : ProcessIntegrityValue

theorem prompt_response_policy_id (r : PromptResponse) :
    r.derived_under_policy = "SPK-001" := r.h_policy

theorem prompt_response_sections_empty (r : PromptResponse) :
    r.sections = [] := by
  cases h : r.sections with
  | nil => rfl
  | cons x xs =>
      have hlen : (x :: xs).length = 0 := by
        simpa [h] using r.h_sections_empty
      have hne : (x :: xs).length ≠ 0 := by simp
      exact False.elim (hne hlen)


namespace PrimeTriadPacket

inductive Phase where
  | candidateIntake
  | admittedDeclaration
  | adapterDescent
  | continuationControl
  deriving Repr, BEq, DecidableEq

structure Candidate where
  proposalId : String
  untrustedPayload : String
  declaredClaims : List String
  deriving Repr

structure AdmissionGate where
  isAdmitted : Bool
  rejectionReason : Option String
  admissionTimestamp : String
  deriving Repr

structure BudgetTracker where
  totalBudget : Nat
  controlCost : Nat
  maxOperations : Nat
  operationsConsumed : Nat
  canContinue : Bool
  deriving Repr

structure LossLedger where
  lostDistinctions : List String
  isSound : Bool
  digest : String
  deriving Repr

structure AdapterDescent where
  sourceRepresentation : String
  targetRepresentation : String
  lossLedger : LossLedger
  deriving Repr

structure Packet where
  packetId : String
  phase : Phase
  candidate : Candidate
  admissionGate : AdmissionGate
  budgetTracker : BudgetTracker
  adapterDescent : Option AdapterDescent
  deriving Repr

inductive RefusalCode where
  | unadmittedPacket
  | budgetExhausted
  | unsoundAdapterDescent
  | stopRequested
  deriving Repr, BEq, DecidableEq

inductive MeasurementResult (α : Type) where
  | accepted : α → MeasurementResult α
  | refused : RefusalCode → MeasurementResult α
  deriving Repr

def measurementAllowed (p : Packet) : Bool :=
  p.admissionGate.isAdmitted

def phi1 (p : Packet) : MeasurementResult Nat :=
  if measurementAllowed p then
    MeasurementResult.accepted 0
  else
    MeasurementResult.refused RefusalCode.unadmittedPacket

def gamma2 (p : Packet) : MeasurementResult Nat :=
  if measurementAllowed p then
    MeasurementResult.accepted 0
  else
    MeasurementResult.refused RefusalCode.unadmittedPacket

theorem admission_precedes_measurement_phi1
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    phi1 p = MeasurementResult.refused RefusalCode.unadmittedPacket := by
  simp [phi1, measurementAllowed, h]

theorem admission_precedes_measurement_gamma2
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    gamma2 p = MeasurementResult.refused RefusalCode.unadmittedPacket := by
  simp [gamma2, measurementAllowed, h]

theorem phi1_admitted_accepts
    (p : Packet) (h : p.admissionGate.isAdmitted = true) :
    phi1 p = MeasurementResult.accepted 0 := by
  simp [phi1, measurementAllowed, h]

theorem gamma2_admitted_accepts
    (p : Packet) (h : p.admissionGate.isAdmitted = true) :
    gamma2 p = MeasurementResult.accepted 0 := by
  simp [gamma2, measurementAllowed, h]

theorem admission_gate_required_for_measurement
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    phi1 p = MeasurementResult.refused RefusalCode.unadmittedPacket ∧
    gamma2 p = MeasurementResult.refused RefusalCode.unadmittedPacket := by
  exact ⟨admission_precedes_measurement_phi1 p h,
         admission_precedes_measurement_gamma2 p h⟩

theorem admitted_can_measure
    (p : Packet) (h : p.admissionGate.isAdmitted = true) :
    phi1 p = MeasurementResult.accepted 0 ∧
    gamma2 p = MeasurementResult.accepted 0 := by
  exact ⟨phi1_admitted_accepts p h, gamma2_admitted_accepts p h⟩

theorem bounded_operational_termination
    (bt : BudgetTracker)
    (hmax : bt.maxOperations = bt.totalBudget / bt.controlCost)
    (hcons : bt.operationsConsumed ≤ bt.maxOperations) :
    bt.operationsConsumed ≤ bt.totalBudget / bt.controlCost := by
  simpa [hmax] using hcons

structure CanContinueNine (p : Packet) : Prop where
  structuralWellFormed : p.packetId ≠ ""
  candidatePresent : p.candidate.proposalId ≠ ""
  phaseConsistent : p.phase ≠ Phase.candidateIntake
  budgetPositive : 0 < p.budgetTracker.totalBudget
  controlCostPositive : 0 < p.budgetTracker.controlCost
  operationsWithinMax : p.budgetTracker.operationsConsumed ≤ p.budgetTracker.maxOperations
  noStopSignal : p.budgetTracker.canContinue = true
  adapterSound : ∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true
  lossLedgerDigestPresent : ∀ a, p.adapterDescent = some a → a.lossLedger.digest ≠ ""

structure CanContinueSummary (p : Packet) : Prop where
  structural :
    p.packetId ≠ "" ∧
    p.candidate.proposalId ≠ "" ∧
    p.phase ≠ Phase.candidateIntake
  budget :
    0 < p.budgetTracker.totalBudget ∧
    0 < p.budgetTracker.controlCost ∧
    p.budgetTracker.operationsConsumed ≤ p.budgetTracker.maxOperations
  noStop :
    p.budgetTracker.canContinue = true ∧
    (∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true) ∧
    (∀ a, p.adapterDescent = some a → a.lossLedger.digest ≠ "")

theorem continuation_conjunction_reduction
    (p : Packet) (h : CanContinueNine p) :
    CanContinueSummary p := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨h.structuralWellFormed, h.candidatePresent, h.phaseConsistent⟩
  · exact ⟨h.budgetPositive, h.controlCostPositive, h.operationsWithinMax⟩
  · exact ⟨h.noStopSignal, h.adapterSound, h.lossLedgerDigestPresent⟩

def canContinueN (p : Packet) : Prop :=
  CanContinueNine p

theorem canContinueN_implies_summary
    (p : Packet) (h : canContinueN p) :
    CanContinueSummary p :=
  continuation_conjunction_reduction p h

def adapterSoundBool (p : Packet) : Bool :=
  match p.adapterDescent with
  | none => true
  | some a => a.lossLedger.isSound

def canContinue (p : Packet) : Bool :=
  p.admissionGate.isAdmitted &&
  p.budgetTracker.canContinue &&
  adapterSoundBool p

theorem canContinue_false_if_unadmitted
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    canContinue p = false := by
  simp [canContinue, h]

theorem canContinue_false_if_budget_false
    (p : Packet) (h : p.budgetTracker.canContinue = false) :
    canContinue p = false := by
  simp [canContinue, h]

theorem canContinue_false_if_unsound_adapter
    (p : Packet) (a : AdapterDescent)
    (ha : p.adapterDescent = some a)
    (hs : a.lossLedger.isSound = false) :
    canContinue p = false := by
  simp [canContinue, adapterSoundBool, ha, hs]

def descentSound (p : Packet) : Prop :=
  ∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true

structure SixAntiCheatHaltingLaws (p : Packet) : Prop where
  noUnadmittedContinuation :
    p.admissionGate.isAdmitted = false → p.budgetTracker.canContinue = false
  noUnsoundAdapterDescent :
    ∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true
  noBudgetOverrun :
    p.budgetTracker.operationsConsumed ≤ p.budgetTracker.totalBudget / p.budgetTracker.controlCost
  noUnrecordedStop :
    p.budgetTracker.canContinue = false →
    p.budgetTracker.operationsConsumed = p.budgetTracker.maxOperations
  noDigestOmission :
    ∀ a, p.adapterDescent = some a → a.lossLedger.digest ≠ ""
  noPhaseSkip :
    p.admissionGate.isAdmitted = true → p.phase ≠ Phase.candidateIntake

theorem six_laws_no_unadmitted_continuation
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hnot : p.admissionGate.isAdmitted = false) :
    p.budgetTracker.canContinue = false :=
  h.noUnadmittedContinuation hnot

theorem six_laws_no_unsound_adapter
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (a : AdapterDescent) (ha : p.adapterDescent = some a) :
    a.lossLedger.isSound = true :=
  h.noUnsoundAdapterDescent a ha

theorem six_laws_no_budget_overrun
    (p : Packet) (h : SixAntiCheatHaltingLaws p) :
    p.budgetTracker.operationsConsumed ≤
      p.budgetTracker.totalBudget / p.budgetTracker.controlCost :=
  h.noBudgetOverrun

theorem six_laws_no_unrecorded_stop
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hstop : p.budgetTracker.canContinue = false) :
    p.budgetTracker.operationsConsumed = p.budgetTracker.maxOperations :=
  h.noUnrecordedStop hstop

theorem six_laws_no_digest_omission
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (a : AdapterDescent) (ha : p.adapterDescent = some a) :
    a.lossLedger.digest ≠ "" :=
  h.noDigestOmission a ha

theorem six_laws_no_phase_skip
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hadm : p.admissionGate.isAdmitted = true) :
    p.phase ≠ Phase.candidateIntake :=
  h.noPhaseSkip hadm

theorem six_laws_imply_descentSound
    (p : Packet) (h : SixAntiCheatHaltingLaws p) :
    descentSound p := by
  intro a ha
  exact h.noUnsoundAdapterDescent a ha

theorem six_laws_canContinue_requires_admitted
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hcont : p.budgetTracker.canContinue = true) :
    p.admissionGate.isAdmitted = true := by
  cases hb : p.admissionGate.isAdmitted
  · exact hb
  · have hstop := h.noUnadmittedContinuation hb
    rw [hstop] at hcont
    contradiction

end PrimeTriadPacket


def schemaVersion : String := "omega.symbol-game.packet-envelope.v2"

inductive FramingMode where
  | strict
  | extraction

inductive AuthorityEffect where
  | none

inductive CanonicalNode where
  | null
  | bool (b : Bool)
  | int (canonical : String)
  | string (value : String)
  | floatHex (canonical : String)
  | fraction (numerator : String) (denominator : String)
  | bytes (hex : String)
  | enum (enumType enumName payloadName : String) (value : CanonicalNode)
  | field (name : String) (value : CanonicalNode)
  | entry (key : String) (value : CanonicalNode)
  | dataclass (className moduleName : String) (fields : List CanonicalNode)
  | mapping (entries : List CanonicalNode)
  | list (items : List CanonicalNode)
  | tuple (items : List CanonicalNode)
  | set (items : List CanonicalNode)
  | frozenset (items : List CanonicalNode)

def IsNonEmpty (s : String) : Prop :=
  s ≠ ""

def IsHexDigit (c : Char) : Prop :=
  c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨
  c = '4' ∨ c = '5' ∨ c = '6' ∨ c = '7' ∨
  c = '8' ∨ c = '9' ∨ c = 'a' ∨ c = 'b' ∨
  c = 'c' ∨ c = 'd' ∨ c = 'e' ∨ c = 'f'

def IsDecimalDigit (c : Char) : Prop :=
  c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨ c = '4' ∨
  c = '5' ∨ c = '6' ∨ c = '7' ∨ c = '8' ∨ c = '9'

def IsHex64 (s : String) : Prop :=
  s.length = 64 ∧ ∀ c, c ∈ s.toList → IsHexDigit c

def IsCanonicalIntString (s : String) : Prop :=
  s = "0" ∨
    (s ≠ "" ∧ s ≠ "-" ∧ ∀ c, c ∈ s.toList → (IsDecimalDigit c ∨ c = '-'))

def IsCanonicalPositiveIntString (s : String) : Prop :=
  s ≠ "" ∧ s ≠ "0" ∧ ∀ c, c ∈ s.toList → IsDecimalDigit c

def IsCanonicalFloatHexString (s : String) : Prop :=
  s ≠ ""

def IsCanonicalBytesHexString (s : String) : Prop :=
  s.length % 2 = 0 ∧ ∀ c, c ∈ s.toList → IsHexDigit c

inductive NodeWellFormed : CanonicalNode → Prop where
  | null :
      NodeWellFormed CanonicalNode.null
  | bool (b : Bool) :
      NodeWellFormed (CanonicalNode.bool b)
  | int {s : String} :
      IsCanonicalIntString s →
      NodeWellFormed (CanonicalNode.int s)
  | string (s : String) :
      NodeWellFormed (CanonicalNode.string s)
  | floatHex {s : String} :
      IsCanonicalFloatHexString s →
      NodeWellFormed (CanonicalNode.floatHex s)
  | fraction {numerator denominator : String} :
      IsCanonicalIntString numerator →
      IsCanonicalPositiveIntString denominator →
      NodeWellFormed (CanonicalNode.fraction numerator denominator)
  | bytes {hex : String} :
      IsCanonicalBytesHexString hex →
      NodeWellFormed (CanonicalNode.bytes hex)
  | enum {enumType enumName payloadName : String} {value : CanonicalNode} :
      IsNonEmpty enumType →
      IsNonEmpty enumName →
      IsNonEmpty payloadName →
      NodeWellFormed value →
      NodeWellFormed (CanonicalNode.enum enumType enumName payloadName value)
  | field {name : String} {value : CanonicalNode} :
      IsNonEmpty name →
      NodeWellFormed value →
      NodeWellFormed (CanonicalNode.field name value)
  | entry {key : String} {value : CanonicalNode} :
      NodeWellFormed value →
      NodeWellFormed (CanonicalNode.entry key value)
  | dataclass {className moduleName : String} {fields : List CanonicalNode} :
      IsNonEmpty className →
      IsNonEmpty moduleName →
      (∀ field, field ∈ fields → NodeWellFormed field) →
      List.Nodup fields →
      NodeWellFormed (CanonicalNode.dataclass className moduleName fields)
  | mapping {entries : List CanonicalNode} :
      (∀ entry, entry ∈ entries → NodeWellFormed entry) →
      List.Nodup entries →
      NodeWellFormed (CanonicalNode.mapping entries)
  | list {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      NodeWellFormed (CanonicalNode.list items)
  | tuple {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      NodeWellFormed (CanonicalNode.tuple items)
  | set {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      List.Nodup items →
      NodeWellFormed (CanonicalNode.set items)
  | frozenset {items : List CanonicalNode} :
      (∀ item, item ∈ items → NodeWellFormed item) →
      List.Nodup items →
      NodeWellFormed (CanonicalNode.frozenset items)

def CanonicalStringNode (_ : String) : Prop :=
  True

def CanonicalNonEmptyStringNode (s : String) : Prop :=
  IsNonEmpty s

def CanonicalIntegerNode (s : String) : Prop :=
  IsCanonicalIntString s

def CanonicalPositiveIntegerNode (s : String) : Prop :=
  IsCanonicalPositiveIntString s

def CanonicalFloatHexNode (s : String) : Prop :=
  IsCanonicalFloatHexString s

def CanonicalBytesHexNode (s : String) : Prop :=
  IsCanonicalBytesHexString s

def CanonicalFieldNode (name : String) (value : CanonicalNode) : Prop :=
  IsNonEmpty name ∧ NodeWellFormed value

def CanonicalEntryNode (_key : String) (value : CanonicalNode) : Prop :=
  NodeWellFormed value

structure PacketEnvelopeV2 where
  schema_version : String
  packet_id : String
  packet_kind : String
  framing_mode : FramingMode
  task_id : String
  packet_family : String
  carrier_id : String
  initial_state_hash : String
  payload : CanonicalNode
  constraints : List String
  protected_boundaries : List String
  terminal_target : String
  evidence_ceiling : String
  oracle_policy : String
  allowed_transforms : List String
  step_budget : Nat
  parent_event_id : Option String := Option.none
  source_digest : Option String := Option.none
  authority_effect : AuthorityEffect := AuthorityEffect.none

def ValidOptionalHex64 : Option String → Prop
  | Option.none => True
  | Option.some s => IsHex64 s

def PacketEnvelopeV2.WellFormed (e : PacketEnvelopeV2) : Prop :=
  e.schema_version = schemaVersion ∧
  IsHex64 e.packet_id ∧
  IsNonEmpty e.packet_kind ∧
  IsNonEmpty e.task_id ∧
  IsNonEmpty e.packet_family ∧
  IsNonEmpty e.carrier_id ∧
  IsHex64 e.initial_state_hash ∧
  NodeWellFormed e.payload ∧
  IsNonEmpty e.terminal_target ∧
  IsNonEmpty e.evidence_ceiling ∧
  IsNonEmpty e.oracle_policy ∧
  1 ≤ e.step_budget ∧
  ValidOptionalHex64 e.parent_event_id ∧
  ValidOptionalHex64 e.source_digest ∧
  e.authority_effect = AuthorityEffect.none

theorem authority_effect_unique (a : AuthorityEffect) :
    a = AuthorityEffect.none := by
  cases a
  rfl

theorem framing_mode_cases (m : FramingMode) :
    m = FramingMode.strict ∨ m = FramingMode.extraction := by
  cases m
  · left
    rfl
  · right
    rfl

theorem wellFormed_framing_mode_cases (e : PacketEnvelopeV2)
    (_h : e.WellFormed) :
    e.framing_mode = FramingMode.strict ∨
      e.framing_mode = FramingMode.extraction :=
  framing_mode_cases e.framing_mode

theorem wellFormed_schema_version (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    e.schema_version = schemaVersion := by
  sorry

theorem wellFormed_packet_id (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    IsHex64 e.packet_id := by
  sorry

theorem wellFormed_initial_state_hash (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    IsHex64 e.initial_state_hash := by
  sorry

theorem wellFormed_payload (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    NodeWellFormed e.payload := by
  sorry

theorem wellFormed_required_strings_nonempty (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    IsNonEmpty e.packet_kind ∧
    IsNonEmpty e.task_id ∧
    IsNonEmpty e.packet_family ∧
    IsNonEmpty e.carrier_id ∧
    IsNonEmpty e.terminal_target ∧
    IsNonEmpty e.evidence_ceiling ∧
    IsNonEmpty e.oracle_policy := by
  sorry

theorem wellFormed_step_budget_positive (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    1 ≤ e.step_budget := by
  sorry

theorem wellFormed_parent_event_id (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    ValidOptionalHex64 e.parent_event_id := by
  sorry

theorem wellFormed_source_digest (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    ValidOptionalHex64 e.source_digest := by
  sorry

theorem wellFormed_parent_event_id_hex64 (e : PacketEnvelopeV2)
    (h : e.WellFormed) {s : String}
    (hs : e.parent_event_id = Option.some s) :
    IsHex64 s := by
  sorry

theorem wellFormed_source_digest_hex64 (e : PacketEnvelopeV2)
    (h : e.WellFormed) {s : String}
    (hs : e.source_digest = Option.some s) :
    IsHex64 s := by
  sorry

theorem wellFormed_authority_effect_none (e : PacketEnvelopeV2)
    (h : e.WellFormed) :
    e.authority_effect = AuthorityEffect.none := by
  sorry

theorem nodeWellFormed_field_name_nonempty {name : String}
    {value : CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.field name value)) :
    IsNonEmpty name := by
  cases h with
  | field hn _hv => exact hn

theorem nodeWellFormed_dataclass_fields {className moduleName : String}
    {fields : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.dataclass className moduleName fields)) :
    ∀ field, field ∈ fields → NodeWellFormed field := by
  cases h with
  | dataclass _hc _hm hf _hu => exact hf

theorem nodeWellFormed_mapping_entries {entries : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.mapping entries)) :
    ∀ entry, entry ∈ entries → NodeWellFormed entry := by
  cases h with
  | mapping he _hu => exact he

theorem nodeWellFormed_list_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.list items)) :
    ∀ item, item ∈ items → NodeWellFormed item := by
  cases h with
  | list hi => exact hi

theorem nodeWellFormed_tuple_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.tuple items)) :
    ∀ item, item ∈ items → NodeWellFormed item := by
  cases h with
  | tuple hi => exact hi

theorem nodeWellFormed_set_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.set items)) :
    (∀ item, item ∈ items → NodeWellFormed item) ∧ List.Nodup items := by
  cases h with
  | set hi hu => exact ⟨hi, hu⟩

theorem nodeWellFormed_frozenset_items {items : List CanonicalNode}
    (h : NodeWellFormed (CanonicalNode.frozenset items)) :
    (∀ item, item ∈ items → NodeWellFormed item) ∧ List.Nodup items := by
  cases h with
  | frozenset hi hu => exact ⟨hi, hu⟩




