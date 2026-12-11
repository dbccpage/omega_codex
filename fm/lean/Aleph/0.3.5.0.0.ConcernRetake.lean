import Aleph.«0.3.5.0.4.Participation»

/-!
# Aleph.«0.3.5.0.0.ConcernRetake»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/ConcernRetake.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

namespace Participation.ConcernRetake

def early : Cues := ⟨10, 14⟩
def latePair : Cues := ⟨22, 26⟩

/-- Tom offers either pair for a single trial. The original route and aim still authorize the trial.
    The two rivals predict a frame; Liv's agreed landmark selects the Boolean readout. -/
def usable (mark : Nat) (c : Cues) : Prop :=
  (c = early ∨ c = latePair) ∧
    Separates (exampleRequest c .frame).available entrance
      (fun frame => decide (mark < frame)) c .lean .beat

theorem declared_landmark_changes_offer :
    (∃ choose : Nat → Cues, ∀ mark, (mark = 12 ∨ mark = 24) → usable mark (choose mark)) ∧
    ¬ (∃ c, ∀ mark, (mark = 12 ∨ mark = 24) → usable mark c) := by
  constructor
  · refine ⟨fun mark => if mark = 12 then early else latePair, ?_⟩
    intro mark allowed
    rcases allowed with rfl | rfl
    · exact ⟨Or.inl rfl, ⟨rfl, rfl⟩, by decide⟩
    · exact ⟨Or.inr rfl, ⟨rfl, rfl⟩, by decide⟩
  · rintro ⟨c, works⟩
    have first := works 12 (Or.inl rfl)
    have second := works 24 (Or.inr rfl)
    rcases first.1 with h | h
    · subst c
      exact second.2.2 rfl
    · subst c
      exact first.2.2 rfl

#print axioms declared_landmark_changes_offer

end Participation.ConcernRetake

/-
Liv says “I was waiting for Tom to let me in.” Suppose she accepts the follow-up
“Did you experience an opening to come in?” Compare two tasks on the same takes:
keep both her answer and the audience's laughter, or ask only her new question.
-/

namespace Participation.QuestionRevision

/-- One constructed take for which Liv accepts the question and gives an answer.
    The second field records her answer, not an inference from the audience. -/
structure AnsweredTake where
  laughed : Bool
  livReportedAnOpening : Bool
  deriving DecidableEq, Repr

/-- No row enters this comparison until Liv accepts its wording and answers it. -/
def answered? (laughed wordingAccepted : Bool) (reply : Option Bool) : Option AnsweredTake :=
  if wordingAccepted then reply.map (fun answer => ⟨laughed, answer⟩) else none

def added (t : AnsweredTake) : Bool × Bool := (t.laughed, t.livReportedAnOpening)

def replacement (t : AnsweredTake) : Bool := t.livReportedAnOpening

theorem laughter_cannot_answer_liv : ¬ Adequate AnsweredTake.laughed replacement := by
  rintro ⟨reader, correct⟩
  have yes : reader true = true := correct ⟨true, true⟩
  have no : reader true = false := correct ⟨true, false⟩
  exact Bool.noConfusion (yes.symm.trans no)

/-- Any report that answers both questions must distinguish all four answered takes. -/
theorem adding_separates {R : Type} {report : AnsweredTake → R}
    (old : Adequate report AnsweredTake.laughed) (new : Adequate report replacement)
    {a b : AnsweredTake} (same : report a = report b) : a = b := by
  obtain ⟨readOld, ho⟩ := old
  obtain ⟨readNew, hn⟩ := new
  have hLaugh := (ho a).symm.trans ((congrArg readOld same).trans (ho b))
  have hLiv := (hn a).symm.trans ((congrArg readNew same).trans (hn b))
  cases a
  cases b
  cases hLaugh
  cases hLiv
  rfl

theorem added_answers_both :
    Adequate added AnsweredTake.laughed ∧ Adequate added replacement :=
  ⟨⟨Prod.fst, fun _ => rfl⟩, ⟨Prod.snd, fun _ => rfl⟩⟩

/-- Liv's answer by itself suffices after replacement. Yesterday's audience
    response cannot be recovered from that answer alone. -/
theorem replacing_can_forget_laughter :
    Adequate replacement replacement ∧ ¬ Adequate replacement AnsweredTake.laughed := by
  refine ⟨⟨id, fun _ => rfl⟩, ?_⟩
  rintro ⟨reader, correct⟩
  have yes : reader true = true := correct ⟨true, true⟩
  have no : reader true = false := correct ⟨false, true⟩
  exact Bool.noConfusion (yes.symm.trans no)

#guard answered? true false (some true) = none
#guard answered? true true none = none
#guard answered? true true (some false) = some ⟨true, false⟩
#guard added ⟨true, true⟩ ≠ added ⟨true, false⟩
#guard replacement ⟨true, true⟩ = replacement ⟨false, true⟩

#print axioms laughter_cannot_answer_liv
#print axioms adding_separates
#print axioms added_answers_both
#print axioms replacing_can_forget_laughter

end Participation.QuestionRevision
