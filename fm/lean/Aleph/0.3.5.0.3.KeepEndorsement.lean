/-!
# Aleph.«0.3.5.0.3.KeepEndorsement»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/KeepEndorsement.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/
namespace Unpointed.KeepEndorsement

inductive Person | liv | tom deriving DecidableEq, Repr
inductive Use | privateReview | release deriving DecidableEq, Repr

structure Question where
  person : Person
  take : Nat
  use : Use
  deriving DecidableEq, Repr

inductive Statement
  | keep
  | withdraw (endorsementId : Nat)
  deriving DecidableEq, Repr

structure Entry where
  id : Nat
  day : Nat
  question : Question
  statement : Statement
  deriving DecidableEq, Repr

/-- The newest entry is first. The sheet is read in filing order. -/
abbrev History := List Entry

def latest (q : Question) : History → Option Entry
  | [] => none
  | e :: history => if e.question = q then some e else latest q history

/-- A new keep supersedes the previous entry. Withdrawal must cite the keep still standing. -/
def allowed (q : Question) (s : Statement) (history : History) : Bool :=
  match s with
  | .keep => true
  | .withdraw id =>
    match latest q history with
    | some e => decide (e.id = id ∧ e.statement = .keep)
    | none => false

def file (history : History) (day : Nat) (q : Question) (s : Statement) : Option History :=
  if allowed q s history then some (⟨history.length, day, q, s⟩ :: history) else none

def stands (q : Question) (history : History) : Bool :=
  match latest q history with
  | some e => decide (e.statement = .keep)
  | none => false

/-- The parties require both last-recorded endorsements for this particular use. -/
def joint (take : Nat) (use : Use) (history : History) : Bool :=
  stands ⟨.liv, take, use⟩ history && stands ⟨.tom, take, use⟩ history

theorem filed_preserves_history {before after : History} {day q s}
    (h : file before day q s = some after) :
    after = ⟨before.length, day, q, s⟩ :: before := by
  unfold file at h
  split at h <;> cases h <;> rfl

/-- The other participant, another take, and another use are all separate questions. -/
theorem other_entry_preserved {before after : History} {day q s other}
    (h : file before day q s = some after) (different : q ≠ other) :
    latest other after = latest other before := by
  rw [filed_preserves_history h]
  exact if_neg different

theorem withdrawal_requires_current_keep {before after : History} {day q id}
    (h : file before day q (.withdraw id) = some after) :
    ∃ e, latest q before = some e ∧ e.id = id ∧ e.statement = .keep := by
  unfold file at h
  split at h
  next ok =>
    unfold allowed at ok
    cases old : latest q before with
    | none => rw [old] at ok; contradiction
    | some e =>
      rw [old] at ok
      exact ⟨e, rfl, of_decide_eq_true ok⟩
  next => contradiction

/-- Histories produced by the filing rule, starting from an empty sheet. -/
inductive Filed : History → Prop where
  | empty : Filed []
  | step {before after : History} {day : Nat} {q : Question} {s : Statement} :
      Filed before → file before day q s = some after → Filed after

section Example

private def livK : Question := ⟨.liv, 7, .privateReview⟩
private def tomK : Question := ⟨.tom, 7, .privateReview⟩
private def yesterday : History := [⟨1, 1, tomK, .keep⟩, ⟨0, 1, livK, .keep⟩]
private def livOnly : History := ⟨2, 2, livK, .withdraw 0⟩ :: yesterday
private def bothWithdrew : History := ⟨3, 2, tomK, .withdraw 1⟩ :: livOnly

#guard ((file [] 1 livK .keep).bind (fun h => file h 1 tomK .keep)) = some yesterday
#guard joint 7 .privateReview yesterday && !(joint 7 .release yesterday)
#guard file yesterday 2 livK (.withdraw 0) = some livOnly
#guard latest tomK livOnly = some ⟨1, 1, tomK, .keep⟩
#guard file livOnly 2 tomK (.withdraw 1) = some bothWithdrew
#guard file yesterday 2 tomK (.withdraw 0) = none
#guard file yesterday 2 { livK with take := 8 } (.withdraw 0) = none
#guard file yesterday 2 { livK with use := .release } (.withdraw 0) = none
#guard file livOnly 2 livK (.withdraw 0) = none
#guard ((file livOnly 3 livK .keep).bind (fun h => file h 4 livK (.withdraw 0))) = none
#guard ((file livOnly 3 livK .keep).map (joint 7 .privateReview)) = some true

/-- Two reachable histories give the same joint decision and different answers about Tom. -/
theorem joint_cannot_recover_tom :
    ¬ ∃ decode : Bool → Bool, ∀ h : History, Filed h →
      decode (joint 7 .privateReview h) = stands ⟨.tom, 7, .privateReview⟩ h := by
  rintro ⟨decode, works⟩
  have first := Filed.step (day := 1) (q := livK) (s := .keep) Filed.empty rfl
  have agreement : Filed yesterday := Filed.step (day := 1) (q := tomK) (s := .keep) first rfl
  have liv : Filed livOnly := Filed.step (day := 2) (q := livK) (s := .withdraw 0) agreement rfl
  have both : Filed bothWithdrew := Filed.step (day := 2) (q := tomK) (s := .withdraw 1) liv rfl
  have one : decode false = true := works livOnly liv
  have two : decode false = false := works bothWithdrew both
  exact Bool.noConfusion (one.symm.trans two)

end Example

#print axioms filed_preserves_history
#print axioms withdrawal_requires_current_keep
#print axioms other_entry_preserved
#print axioms joint_cannot_recover_tom

end Unpointed.KeepEndorsement
