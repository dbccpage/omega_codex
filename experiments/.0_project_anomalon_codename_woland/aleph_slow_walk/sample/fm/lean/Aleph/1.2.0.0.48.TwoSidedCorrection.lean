import Aleph.«1.2.0.0.26.FixedReader»
import Aleph.«0.2.5.0.5.EncounterAlignment»

/-!
# Aleph.«1.2.0.0.48.TwoSidedCorrection»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/TwoSidedCorrection.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.48.TwoSidedCorrection` is a filing address.
-/


/-!
# Two opposite pressure changes at the two ends of a pencil

Each participant chooses a first pulse and its opposite, senses its own motion,
and receives two corrections in order. They supply the codebook and the allowed mechanisms. The person constructor denotes
the assigned responder at a port. To read it as a particular human in a particular
physical encounter, the parties must bind names to ports and both records to that
occasion. A responsive replacement produces the same correction.

The adaptive test at the end specializes the query-and-branch idea in OpenAI's
OAI.Optimization.LinearProgramming.Lattice.SignQueries.run to Boolean pressure.
Source: openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6, QueryTree.lean
lines 14–23 (Apache-2.0). This module checks its own interpreter on the host toolchain.
-/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.TwoSidedCorrection

open EncounterPerformance
open Eschaton.Encounter

inductive Driver where
  | person                       -- the identified partner follows the current pulse
  | held (bit : Bool)            -- repeats a single recorded level
  | tape (first : Bool)          -- plays two prerecorded opposite levels in order
  | standIn                      -- a device follows the current pulse

/-- roundTwo advances a tape regardless of which pressure the participant applies. -/
def reply (driver : Driver) (roundTwo pressure : Bool) : Bool :=
  match driver with
  | .person | .standIn => !pressure
  | .held bit => bit
  | .tape first => if roundTwo then !first else first

def sweep (driver : Driver) (first : Bool) : Bool × Bool :=
  (reply driver false first, reply driver true (!first))

/-- A participant gets a reliable indication of its own actual corrective movement.
The other end receives only the resulting corrections. The restricted driver list
also binds this movement to the delivered correction. A moving human and a separate
servo delivering the force require two independently specified roles. -/
def ownMotion : Driver → Bool
  | .person => true
  | _ => false

def restricted : Driver → Prop
  | .person | .held _ => True
  | .tape _ | .standIn => False

structure Port where
  entry : Bool
  firstPulse : Bool
  driver : Driver

structure Session where
  left : Port
  right : Port

structure View where
  ownEntry : Bool
  receivedToken : Bool
  moved : Bool
  firstPulse : Bool
  corrections : Bool × Bool

def see (own other : Port) : View :=
  ⟨own.entry, other.entry, ownMotion own.driver, own.firstPulse, sweep other.driver own.firstPulse⟩

def leftView (s : Session) := see s.left s.right
def rightView (s : Session) := see s.right s.left

/-- The same executable rule with a different fixed local entry for each voice. -/
def accept (expected : Bool) (v : View) : Bool :=
  decide (v.ownEntry = expected ∧ v.receivedToken = !expected ∧ v.moved = true ∧
    v.corrections = (!v.firstPulse, v.firstPulse))

def readsLeft (v : View) : Prop := accept false v = true
def readsRight (v : View) : Prop := accept true v = true

/-- The intended local rows are false on Left and true on Right.
The pair is unique under the supplied reversing codebook. Each receives the other's bit. -/
theorem alignment_terms :
    RecognizedAt (TwoLogs.aligns true) ⟨false⟩ ⟨true⟩ ∧
    BothCanCheck (TwoLogs.aligns true) TwoLogs.LeftEntry.bit TwoLogs.RightEntry.bit := by
  refine ⟨TwoLogs.uniquePartner true ⟨false⟩, ?_⟩
  exact ⟨⟨fun l token => TwoLogs.leftAccepts true l token = true,
      fun l r => (TwoLogs.verdicts true l r).1⟩,
    ⟨fun token r => TwoLogs.rightAccepts true token r = true,
      fun l r => (TwoLogs.verdicts true l r).2⟩⟩

/-- Both target port codes and both assigned responding roles are present in this
modeled session. Physical identity, common origin of the two records, and whether the
motion counts as answering this other person are further terms. -/
def bothAnswered (s : Session) : Prop :=
  s.left.entry = false ∧ s.right.entry = true ∧ s.left.driver = .person ∧ s.right.driver = .person

abbrev Original := {s : Session // restricted s.left.driver ∧ restricted s.right.driver}

def atPair (l r : Bool) (dl dr : Driver) : Session := ⟨⟨false, l, dl⟩, ⟨true, r, dr⟩⟩
def live (l r : Bool) : Original := ⟨atPair l r .person .person, True.intro, True.intro⟩

private theorem named_of_motion {d : Driver} (h : ownMotion d = true) : d = .person := by
  cases d <;> cases h <;> rfl

/-- On the restricted mechanism list a held value cannot counter both opposite pulses. -/
private theorem named_of_sweep {d : Driver} (s : Bool) (allowed : restricted d)
    (restores : sweep d s = (!s, s)) : d = .person := by
  cases d with
  | person => rfl
  | held b => cases b <;> cases s <;> cases restores
  | tape _ => exact allowed.elim
  | standIn => exact allowed.elim

theorem accepted_iff (key : Bool) (own other : Port) (allowed : restricted other.driver) :
    accept key (see own other) = true ↔
      own.entry = key ∧ other.entry = !key ∧ own.driver = .person ∧ other.driver = .person := by
  constructor
  · intro yes
    obtain ⟨hk, ht, motion, restores⟩ := of_decide_eq_true yes
    exact ⟨hk, ht, named_of_motion motion, named_of_sweep own.firstPulse allowed restores⟩
  · rintro ⟨hk, ht, named, coupled⟩
    apply decide_eq_true
    refine ⟨hk, ht, ?_, ?_⟩
    · change ownMotion own.driver = true
      rw [named]
      rfl
    · change sweep other.driver own.firstPulse = (!own.firstPulse, own.firstPulse)
      rw [coupled]
      cases own.firstPulse <;> rfl

theorem both_fixed_readers (l r : Bool) :
    ReaderWarrantsAt (leftView ∘ Subtype.val) readsLeft (bothAnswered ∘ Subtype.val) (live l r) ∧
    ReaderWarrantsAt (rightView ∘ Subtype.val) readsRight (bothAnswered ∘ Subtype.val) (live l r) := by
  constructor
  · refine ⟨(accepted_iff false _ _ (live l r).property.2).mpr ⟨rfl,rfl,rfl,rfl⟩, ?_⟩
    exact fun k ok => (accepted_iff false _ _ k.property.2).mp ok
  · refine ⟨(accepted_iff true _ _ (live l r).property.1).mpr ⟨rfl,rfl,rfl,rfl⟩, ?_⟩
    intro k ok
    obtain ⟨kr, kl, dr, dl⟩ := (accepted_iff true _ _ k.property.1).mp ok
    exact ⟨kl, kr, dl, dr⟩

/-- The executable reader remains sound about the corrections recorded locally
throughout the larger domain, including tapes and responsive replacements. -/
theorem fixed_reader_warrants_returns {H : Type} (view : H → View) (key : Bool) (here : H)
    (accepted : accept key (view here) = true) :
    ReaderWarrantsAt view (fun v => accept key v = true)
      (fun h => (view h).corrections = (!(view h).firstPulse, (view h).firstPulse)) here :=
  ⟨accepted, fun _ yes => (of_decide_eq_true yes).2.2.2⟩

/-- One held level can get the first pulse right. A two-beat tape can even fit
one complete order. Reversing it exposes that same tape restarted at the same phase. -/
theorem replay_limits (first : Bool) :
    reply (.held (!first)) false first = reply .person false first ∧
    sweep (.held (!first)) first ≠ sweep .person first ∧
    sweep (.tape (!first)) first = sweep .person first ∧
    sweep (.tape (!first)) (!first) ≠ sweep .person (!first) := by
  cases first <;> decide

private theorem tape_ne (b : Bool) : Driver.tape b ≠ .person := by intro same; cases same
private theorem replacement_ne : Driver.standIn ≠ .person := by intro same; cases same

/-- A correctly timed tape preserves Left's entire actual record on this order. -/
theorem lucky_tape (l r : Bool) :
    let tape := atPair l r .person (.tape (!l))
    leftView tape = leftView (live l r).val ∧ readsLeft (leftView tape) ∧ ¬ bothAnswered tape := by
  have eq : leftView (atPair l r .person (.tape (!l))) = leftView (live l r).val := by
    cases l <;> rfl
  exact ⟨eq, eq.symm ▸ (both_fixed_readers l r).1.1, fun h => tape_ne _ h.2.2.2⟩

/-- Add only a right-hand replacement to the original domain. Left keeps
accepting in the added history. Right's own motion signal rejects it. -/
def withRightReplacement (l r : Bool) : Original ⊕ Unit → Session :=
  Sum.elim Subtype.val (fun _ => atPair l r .person .standIn)

theorem one_sided_extension (l r : Bool) :
    let includeCase := withRightReplacement l r
    (¬ ReaderWarrantsAt (leftView ∘ includeCase) readsLeft (bothAnswered ∘ includeCase) (.inl (live l r))) ∧
    ReaderWarrantsAt (rightView ∘ includeCase) readsRight (bothAnswered ∘ includeCase) (.inl (live l r)) := by
  obtain ⟨lw, rwarrant⟩ := both_fixed_readers l r
  constructor
  · intro extended
    exact replacement_ne (((readerWarrantsAt_sum_iff _ _ _ _).mp extended).2 () lw.1).2.2.2
  · apply (readerWarrantsAt_sum_iff _ _ _ _).mpr
    refine ⟨rwarrant, ?_⟩
    intro e yes
    have moved : ownMotion .standIn = true := (of_decide_eq_true yes).2.2.1
    cases moved

/-- Allow replacement on either side. For every choice of orders, a different
false history duplicates each party's entire live view. This defeats every local reader. -/
theorem replacements_defeat_both_voices (l r : Bool) :
    ¬ WarrantsAt leftView bothAnswered (live l r).val ∧
    ¬ WarrantsAt rightView bothAnswered (live l r).val := by
  constructor
  · intro w
    exact replacement_ne (((warrantsAt_iff _ _ _).mp w (atPair l r .person .standIn) rfl).2.2.2)
  · intro w
    exact replacement_ne (((warrantsAt_iff _ _ _).mp w (atPair l r .standIn .person) rfl).2.2.1)

/-- A finite pressure-only protocol may choose its next question from the previous answer. -/
inductive PressureTest (Answer : Type) where
  | finish (result : Answer)
  | pulse (pressure : Bool) (afterDown afterUp : PressureTest Answer)

def PressureTest.run {A : Type} (response : Bool → Bool) : PressureTest A → A
  | .finish result => result
  | .pulse p down up => if response p then up.run response else down.run response

/-- Finite decision trees using only a deterministic, memoryless Boolean pressure
response agree at every adaptive branch when the two functions agree pointwise. -/
theorem adaptive_agreement {A : Type} (test : PressureTest A) {f g : Bool → Bool}
    (same : ∀ p, f p = g p) : test.run f = test.run g := by
  induction test with
  | finish => rfl
  | pulse p down up ihDown ihUp =>
    simp only [PressureTest.run, same p]
    cases g p <;> assumption

theorem adaptive_replacement (A : Type) (test : PressureTest A) :
    test.run (reply .person false) = test.run (reply .standIn false) :=
  adaptive_agreement test (fun _ => rfl)

end OmegaCodex.Cosmos.TwoSidedCorrection
