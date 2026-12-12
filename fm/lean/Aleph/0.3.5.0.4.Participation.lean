/-!
# Aleph.«0.3.5.0.4.Participation»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/Participation.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/
/- Finite U0 prototype. Run directly with the project's pinned Lean; no packages required. -/
namespace Participation

universe u v w x

/-- Recode an external mark on writing and undo that coding on reading.
Only round-trip recovery on the written marks is needed. -/
theorem coordinated_readout {C : Type u} {M : Type v} {N : Type w} {A : Type x}
    (write : C → M) (readMark : M → A) (encode : M → N) (decode : N → M)
    (roundTrip : ∀ c, decode (encode (write c)) = write c) (c : C) :
    readMark (decode (encode (write c))) = readMark (write c) := by
  rw [roundTrip c]

/-- Concrete convention: write contact as a bit; continue reaching on no contact. -/
theorem flipping_mark_alone (contact : Bool) :
    (!(!contact)) ≠ (!contact) := by cases contact <;> decide

structure Turn where
  cueOnFilm : Bool
  spoke : Bool
  deriving DecidableEq

/-- Stipulated handoff: the terminal speaks on the partner's grin. -/
def perform (grin : Bool) : Turn := ⟨grin, grin⟩
def redact (done : Turn) : Turn := { done with cueOnFilm := false }

theorem redact_or_withhold :
    (redact (perform true)).cueOnFilm = (perform false).cueOnFilm ∧
    (redact (perform true)).spoke ≠ (perform false).spoke := by decide

inductive Stage where | first | named
inductive Role where | performer | partner
inductive Delivery where | heckling | baffled
  deriving DecidableEq

/-- The performer introduces a new question. Each party answers in their own role. -/
inductive Question : Stage → Role → Type where
  | laughter {s p} : Question s p
  | ownDelivery : Question .named .performer
  | heardDelivery : Question .named .partner

def Answer {s p} : Question s p → Type
  | .laughter => Bool
  | .ownDelivery => Option Delivery
  | .heardDelivery => Option Delivery

def earlier? {p} : Question .named p → Option (Question .first p)
  | .laughter => some .laughter
  | .ownDelivery => none
  | .heardDelivery => none

structure NamedTake where
  laughed : Bool
  performerWords : Option Delivery
  partnerWords : Option Delivery
  deriving DecidableEq

def Take : Stage → Type
  | .first => Bool
  | .named => NamedTake

def ask {s p} (take : Take s) (q : Question s p) : Answer q :=
  match s, q, take with
  | .first, .laughter, b => b
  | .named, .laughter, t => t.laughed
  | .named, .ownDelivery, t => t.performerWords
  | .named, .heardDelivery, t => t.partnerWords

inductive Move : Stage → Stage → Type where
  | nameConcern (words : Option Delivery) : Move .first .named
  | revise (words : Option Delivery) : Move .named .named
  | partnerReplies (words : Option Delivery) : Move .named .named

def step {s t} (m : Move s t) : Take s → Take t :=
  match m with
  | .nameConcern w => fun b => ⟨b, w, none⟩
  | .revise w => fun old => { old with performerWords := w }
  | .partnerReplies w => fun old => { old with partnerWords := w }

theorem preserves_laughter {s t} (m : Move s t) (old : Take s) (p : Role) :
    ask (step m old) (.laughter (p := p)) = ask old (.laughter (p := p)) := by
  cases m <;> rfl

theorem new_question_has_no_earlier_counterpart :
    earlier? .ownDelivery = none := rfl

inductive Plan where | keep | stretchLean | leaveOpen | retry
  deriving DecidableEq

/-- Before the new concern the pair uses the laughter rule. -/
def firstPlan (laughed : Bool) : Plan := if laughed then .keep else .retry

/-- In this rehearsal the performer can seek either kind of delivery. -/
def planWithAim (aim : Delivery) : Option Delivery → Plan
  | some heard => if heard = aim then .keep else .stretchLean
  | none => .leaveOpen

def planFor := planWithAim .baffled

theorem same_words_different_aim :
    planWithAim .baffled (some .heckling) = .stretchLean ∧
    planWithAim .heckling (some .heckling) = .keep := by decide

def nextPlan (t : NamedTake) : Plan := planFor t.performerWords

def Adequate {X : Type u} {R : Type v} {Y : Type w} (report : X → R) (target : X → Y) :=
  ∃ d : R → Y, ∀ h, d (report h) = target h

/-- The mark and rehearsal interpretations use the same question-relative adequacy test. -/
theorem recoding_preserves_adequacy {X : Type u} {M : Type v} {N : Type w} {Y : Type x}
    (report : X → M) (target : X → Y) (encode : M → N) (decode : N → M)
    (roundTrip : ∀ h, decode (encode (report h)) = report h)
    (adequate : Adequate report target) : Adequate (fun h => encode (report h)) target := by
  obtain ⟨reader, correct⟩ := adequate
  exact ⟨fun n => reader (decode n), fun h =>
    (coordinated_readout report reader encode decode roundTrip h).trans (correct h)⟩

theorem words_support_plan : Adequate NamedTake.performerWords nextPlan :=
  ⟨planFor, fun _ => rfl⟩

theorem laughter_cannot_select_plan : ¬ Adequate NamedTake.laughed nextPlan := by
  intro ⟨decoder, correct⟩
  have h : decoder true = .stretchLean := correct ⟨true, some .heckling, none⟩
  have b : decoder true = .keep := correct ⟨true, some .baffled, none⟩
  exact (by decide : Plan.stretchLean ≠ Plan.keep) (h.symm.trans b)

theorem concern_changes_rehearsal :
    firstPlan true = .keep ∧
    nextPlan (step (.nameConcern (some .heckling)) true) = .stretchLean := by decide

theorem correction_leaves_partner_word (t : NamedTake) (w : Option Delivery) :
    (step (.revise w) t).partnerWords = t.partnerWords := rfl

inductive Variation where | leanOnly | leanAndBeat

structure Cues where
  leanFrame : Nat
  beatFrame : Nat
  deriving DecidableEq

inductive Follows where | lean | beat

def entrance : Follows → Cues → Nat
  | .lean, cues => cues.leanFrame
  | .beat, cues => cues.beatFrame

def later (frame : Nat) : Bool := decide (12 < frame)

def Variation.cues : Variation → Cues
  | .leanOnly => ⟨24, 12⟩
  | .leanAndBeat => ⟨24, 24⟩

def retakePredictions (t : NamedTake) (offer : Option Variation) : Option (Bool × Bool) :=
  if nextPlan t = .stretchLean then
    offer.map fun v => (later (entrance .lean v.cues), later (entrance .beat v.cues))
  else none

theorem partner_changes_available_test :
    let t := step (.nameConcern (some .heckling)) true
    retakePredictions t (some .leanOnly) = some (true, false) ∧
    retakePredictions t (some .leanAndBeat) = some (true, true) ∧
    retakePredictions t none = none := ⟨rfl, rfl, rfl⟩

/-- Routes remain data even when their endpoints coincide. -/
inductive Route : Stage → Stage → Type where
  | stay {s} : Route s s
  | thenDo {s t v} (before : Route s t) (m : Move t v) : Route s v

def Route.run {s t} (path : Route s t) (initial : Take s) : Take t :=
  match path with
  | .stay => initial
  | .thenDo prior m => step m (prior.run initial)

def Route.length {s t} : Route s t → Nat
  | .stay => 0
  | .thenDo prior _ => prior.length + 1

def direct : Route .first .named :=
  .thenDo .stay (.nameConcern (some .baffled))
def revised : Route .first .named :=
  .thenDo (.thenDo .stay (.nameConcern (some .heckling))) (.revise (some .baffled))

theorem equal_endpoint_different_route (laughed : Bool) :
    direct.run laughed = revised.run laughed ∧ direct.length ≠ revised.length :=
  ⟨rfl, by decide⟩

inductive TimingQuestion where | frame | laterThanBaseline

def TimingQuestion.Answer : TimingQuestion → Type
  | .frame => Nat
  | .laterThanBaseline => Bool

def TimingQuestion.read : (q : TimingQuestion) → Nat → q.Answer
  | .frame => id
  | .laterThanBaseline => later

inductive PartnerMove where
  | pass
  | offer (cues : Cues)

/-- The route keeps the original words, corrections and the partner's hearing.
The partner may offer alternative cue times or pass. -/
structure Request where
  opening : Route .first .named
  laughed : Bool
  aim : Delivery
  question : TimingQuestion
  partnerMove : PartnerMove

def Request.available (r : Request) (c : Cues) : Prop :=
  planWithAim r.aim (r.opening.run r.laughed).performerWords = .stretchLean ∧
    r.partnerMove = .offer c

def Separates {I H O A : Type} (available : I → Prop) (predict : H → I → O)
    (view : O → A) (i : I) (h k : H) : Prop :=
  available i ∧ view (predict h i) ≠ view (predict k i)

theorem exact_separates_iff (r : Request) (c : Cues) :
    Separates r.available entrance id c .lean .beat ↔
    r.available c ∧ c.leanFrame ≠ c.beatFrame := Iff.rfl

theorem equal_cues_never_separate {A : Type} (r : Request) (view : Nat → A) (n : Nat) :
    ¬ Separates r.available entrance view ⟨n, n⟩ .lean .beat :=
  fun h => h.2 rfl

theorem pass_has_no_separating_offer {A : Type} (r : Request) (pass : r.partnerMove = .pass)
    (view : Nat → A) : ¬ ∃ c, Separates r.available entrance view c .lean .beat := by
  intro ⟨c, offered, _⟩
  have impossible := pass.symm.trans offered.2
  contradiction

def Request.distinguishes (r : Request) (c : Cues) : Prop :=
  Separates r.available entrance r.question.read c .lean .beat

def exampleRequest (c : Cues) (q : TimingQuestion) : Request :=
  ⟨.thenDo .stay (.nameConcern (some .heckling)), true, .baffled, q, .offer c⟩

theorem exact_and_later_on_offers :
    (let c : Cues := ⟨24, 12⟩
     (exampleRequest c .laterThanBaseline).distinguishes c) ∧
    (let c : Cues := ⟨24, 36⟩
     (exampleRequest c .frame).distinguishes c ∧
     ¬ (exampleRequest c .laterThanBaseline).distinguishes c) := by
  refine ⟨⟨⟨rfl, rfl⟩, ?_⟩, ⟨⟨⟨rfl, rfl⟩, ?_⟩, fun h => h.2 rfl⟩⟩
  · change later 24 ≠ later 12
    decide
  · change (24 : Nat) ≠ 36
    decide

/-- A change of answer convention only needs to round-trip the predicted answers. -/
theorem recoding_preserves_separation {I H O A B : Type} (available : I → Prop)
    (predict : H → I → O) (view : O → A) (encode : A → B) (decode : B → A)
    (i : I) (h k : H)
    (recover : ∀ rival, decode (encode (view (predict rival i))) = view (predict rival i)) :
    Separates available predict (fun o => encode (view o)) i h k ↔
    Separates available predict view i h k := by
  constructor
  · intro sep
    exact ⟨sep.1, fun eq => sep.2 (congrArg encode eq)⟩
  · intro sep
    exact ⟨sep.1, fun eq => sep.2 ((recover h).symm.trans ((congrArg decode eq).trans (recover k)))⟩

/-- These are the performer's subsequent choices. Words can exceed the initial vocabulary. -/
inductive Reply where
  | keep (words : String) | tryAgain (words : String)
  | revise (newConcern : String) | withdraw

structure Retake (r : Request) where
  cues : Cues
  offered : r.available cues
  observedFrame : Nat
  performer : Reply
  partnerWords : Option String

def Retake.fits {r : Request} (t : Retake r) (h : Follows) : Prop :=
  r.question.read (entrance h t.cues) = r.question.read t.observedFrame

/-- Changing the performer's account after the take leaves its timing check fixed. -/
theorem timing_independent_of_reply {r : Request} (t : Retake r) (reply : Reply) (h : Follows) :
    ({ t with performer := reply } : Retake r).fits h ↔ t.fits h := Iff.rfl

end Participation
