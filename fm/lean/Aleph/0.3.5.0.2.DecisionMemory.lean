import Aleph.«0.3.5.0.3.KeepEndorsement»
import EmbeddedLimits
import Aleph.«1.1.0.0.201.LggrVIII»

/-!
# Aleph.«0.3.5.0.2.DecisionMemory»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/DecisionMemory.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. LGGR.LggrVIII is not a module of this package. The declarations in this file do not support an inference that needs that import.
-/

namespace U0.DecisionMemory

open KeepEndorsement

structure Event where
  day : Nat
  question : Question
  statement : Statement

/-- A rejected filing leaves the sheet available for the next event. -/
def advance (h : History) (e : Event) : History :=
  (file h e.day e.question e.statement).getD h

def keepId : Option Entry → Option Nat
  | some ⟨id, _, _, .keep⟩ => some id
  | _ => none

structure Memory where
  nextId : Nat
  current : Question → Option Nat

def retain (h : History) : Memory := ⟨h.length, fun q => keepId (latest q h)⟩

def accepts (m : Memory) (e : Event) : Bool :=
  match e.statement with
  | .keep => true
  | .withdraw id => decide (m.current e.question = some id)

theorem accepts_iff_allowed (h : History) (e : Event) :
    accepts (retain h) e = allowed e.question e.statement h := by
  rcases e with ⟨day, q, _ | id⟩
  · rfl
  · cases old : latest q h with
    | none => simp [accepts, retain, allowed, old, keepId]
    | some entry =>
      rcases entry with ⟨eid, d, query, _ | cited⟩ <;>
        simp [accepts, retain, allowed, old, keepId]

def update (m : Memory) (e : Event) : Memory :=
  if accepts m e then
    let id := match e.statement with
      | .keep => some m.nextId
      | .withdraw _ => none
    ⟨m.nextId + 1, fun q => if e.question = q then id else m.current q⟩
  else m

theorem retain_advance (h : History) (e : Event) :
    retain (advance h e) = update (retain h) e := by
  unfold advance file update
  rw [accepts_iff_allowed]
  cases ok : allowed e.question e.statement h with
  | false => rfl
  | true =>
    simp only [if_true, Option.getD_some, retain, List.length_cons]
    congr 1
    apply funext
    intro q
    by_cases same : e.question = q
    · cases e.statement <;> simp [latest, same, keepId]
    · simp [latest, same]

private theorem reads_stance (q : Question) (h : History) :
    ((retain h).current q).isSome = stands q h := by
  cases old : latest q h with
  | none => simp [retain, stands, old, keepId]
  | some entry =>
    rcases entry with ⟨id, d, p, _ | cited⟩ <;> simp [retain, stands, old, keepId]

def bothStand (take : Nat) (use : Use) (m : Memory) : Bool :=
  (m.current ⟨.liv, take, use⟩).isSome && (m.current ⟨.tom, take, use⟩).isSome

/-- Equal retained sheets agree on both endorsements after any finite list
of filings, including stale withdrawals and filings for other questions. -/
theorem equal_memory_preserves_future (take : Nat) (use : Use) {a b : History}
    (same : retain a = retain b) : EmbeddedLimits.FutureEq advance (joint take use) a b :=
  EmbeddedLimits.implemented_memory_preserves_future advance retain update
    (bothStand take use) (joint take use)
    (fun h => by simp [bothStand, joint, reads_stance]) retain_advance same

private def liv : Question := ⟨.liv, 7, .privateReview⟩
private def tom : Question := ⟨.tom, 7, .privateReview⟩
private def first : History := [⟨0, 1, liv, .keep⟩]
private def agreed : History := ⟨1, 1, tom, .keep⟩ :: first
private def one : History := ⟨2, 2, liv, .withdraw 0⟩ :: agreed
private def two : History := ⟨3, 2, tom, .withdraw 1⟩ :: one

private theorem filed_agreed : Filed agreed :=
  Filed.step (day := 1) (q := tom) (s := .keep)
    (Filed.step (day := 1) (q := liv) (s := .keep) Filed.empty rfl) rfl

theorem joint_loses_next_decision :
    ∃ a b : History, Filed a ∧ Filed b ∧ joint 7 .privateReview a = joint 7 .privateReview b ∧
      joint 7 .privateReview (advance a ⟨3, liv, .keep⟩) = true ∧
      joint 7 .privateReview (advance b ⟨3, liv, .keep⟩) = false := by
  have h : Filed one := Filed.step (day := 2) (q := liv) (s := .withdraw 0) filed_agreed rfl
  exact ⟨one, two, h, Filed.step (day := 2) (q := tom) (s := .withdraw 1) h rfl, rfl, rfl, rfl⟩

/-- Even both stance bits and the next ID collide when the two keeps were
filed in opposite orders. Only the first sheet accepts Liv's citation of 0. -/
theorem stance_bits_lose_citation :
    ∃ a b : History, Filed a ∧ Filed b ∧ a.length = b.length ∧
      stands liv a = stands liv b ∧ stands tom a = stands tom b ∧
      allowed liv (.withdraw 0) a = true ∧ allowed liv (.withdraw 0) b = false := by
  let reversed : History := [⟨1, 1, liv, .keep⟩, ⟨0, 1, tom, .keep⟩]
  have h : Filed reversed := Filed.step (day := 1) (q := liv) (s := .keep)
    (Filed.step (day := 1) (q := tom) (s := .keep) Filed.empty rfl) rfl
  exact ⟨agreed, reversed, filed_agreed, h, rfl, rfl, rfl, rfl, rfl⟩

/-- Two requests charged to one signed-delta budget must also pass the joint test. -/
def within (limit delta : Int) : Bool := decide (LggrVIII.absInt delta ≤ limit)

theorem independent_budget_checks_insufficient :
    ¬ ∀ limit x y : Int, limit > 0 → (within limit x && within limit y) = true →
      within limit (x + y) = true := by
  obtain ⟨x, y, limit, pos, hx, hy, over⟩ := LggrVIII.cross_branch_audit_splice_budget_breach
  intro combine
  have localPass : (within limit x && within limit y) = true := by simp [within, hx, hy]
  have fits := of_decide_eq_true (combine limit x y pos localPass)
  exact (Int.not_le_of_gt over) fits

#guard within 3 2 && !(within 3 (2 + 2))
#print axioms independent_budget_checks_insufficient
#print axioms accepts_iff_allowed
#print axioms retain_advance
#print axioms equal_memory_preserves_future
#print axioms joint_loses_next_decision
#print axioms stance_bits_lose_citation

end U0.DecisionMemory
