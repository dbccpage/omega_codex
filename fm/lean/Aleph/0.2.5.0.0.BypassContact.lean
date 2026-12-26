import Aleph.«0.2.5.0.7.FixedCueResponse»

/-!
# Aleph.«0.2.5.0.0.BypassContact»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/BypassContact.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# A bypass contact at one grip

The question concerns a matching correction contributed by the named peer in
response to this grip's choice at the switched sample. The two ports and their
names, the choice and occasion are supplied. Either grip may ask in the same
experiment. Each port makes one identified selection per labeled sample.
The extra tongue reports load on a bypass around a selected return
strand. The terms specify the physical meaning of that separation.
-/

set_option autoImplicit false

namespace OmegaCodex.Genesis.BypassContact

open OmegaCodex.Cosmos.EncounterPerformance
open OmegaCodex.Cosmos.CorrectionOrigins (Name Occasion)
open OmegaCodex.Genesis.LocalContactWarrant (Port ownContact)
open OmegaCodex.Genesis.FixedCueResponse (Grip atGrip tabs genuine replaceAt)

universe u v

structure Query where
  receiver : Port
  tester : Port
  cue : Bool

def choice (q : Query) : Bool := ownContact q.receiver (tabs q.tester q.cue true)

def peerName (p : Port) : Name := match p with | .left => .b | .right => .a

inductive Source where
  | hand (name : Name)
  | motor

/-- Baseline and switch can belong to the very same encounter. -/
structure Sample where
  occasion : Occasion
  switched : Bool

def switchedHere : Sample := ⟨.target, true⟩

inductive Release where
  | selection (port : Port) (sample : Sample) (tab : Bool)
  | commonCue

/-- Actual source of a matching contribution, occasion of the stroke, and
what released it. These fields describe its causal history. -/
structure Stroke where
  source : Source
  struck : Sample
  release : Release

def requested (q : Query) : Stroke :=
  ⟨.hand (peerName q.receiver), switchedHere, .selection q.receiver switchedHere (choice q)⟩

inductive Feed where
  | current
  | stored (value : Bool)

/-- Keep the receiver's two original grip samples. Each line can carry a
matching contribution. Both may carry one in the same stroke. -/
structure Trial where
  original : Grip Bool × Grip Bool
  selected : Option Stroke
  bypass : Option Stroke
  feed : Feed

def flag (h : Trial) : Bool :=
  match h.feed with
  | .current => h.bypass.isSome
  | .stored value => value

def view {S : Type u} (extra : Trial → S) (h : Trial) := (h.original, extra h)

def matched (q : Query) (grip : Grip Bool × Grip Bool) : Prop :=
  grip.2.chosen = choice q ∧ grip.2.force = !(choice q)

/-- The named peer contributed the requested correction along either line. -/
def Answered (q : Query) (h : Trial) : Prop :=
  h.selected = some (requested q) ∨ h.bypass = some (requested q)

structure Terms (q : Query) (h : Trial) : Prop where
  covered : matched q h.original → h.selected.isSome = true ∨ h.bypass.isSome = true
  bypassReported : h.bypass.isSome = true → flag h = true
  named : ∀ s, h.selected = some s → s.source = .hand (peerName q.receiver)
  current : ∀ s, h.selected = some s → s.struck = switchedHere
  releasedByChoice : ∀ s, h.selected = some s →
    s.release = .selection q.receiver switchedHere (choice q)

/-- A matched correction and quiet bypass leave a loaded selected strand. -/
theorem quiet_sound (q : Query) (h : Trial) (w : Terms q h)
    (hit : matched q h.original) (quiet : flag h = false) : Answered q h := by
  rcases w.covered hit with present | bypass
  · cases pick : h.selected with
    | none => simp [pick] at present
    | some s =>
      have who := w.named s pick
      have when_ := w.current s pick
      have why := w.releasedByChoice s pick
      obtain ⟨a, t, r⟩ := s
      change a = _ at who
      change t = _ at when_
      change r = _ at why
      subst a
      subst t
      subst r
      exact Or.inl pick
  · exact Bool.noConfusion (quiet.symm.trans (w.bypassReported bypass))

abbrev Wired (q : Query) := {h : Trial // Terms q h}

def live (q : Query) : Trial :=
  ⟨atGrip q.receiver q.tester q.cue (genuine q.cue), some (requested q), none, .current⟩

def motor (q : Query) : Stroke := { requested q with source := .motor }

def servo (q : Query) : Trial :=
  ⟨atGrip q.receiver q.tester q.cue (replaceAt q.receiver q.cue true .standIn),
    none, some (motor q), .current⟩

private theorem selected_wired (q : Query) (h : Trial) (selected : h.selected = some (requested q))
    (reported : h.bypass.isSome = true → flag h = true) : Terms q h where
  covered _ := Or.inl (by simp [selected])
  bypassReported := reported
  named _ pick := congrArg Stroke.source (Option.some.inj (pick.symm.trans selected))
  current _ pick := congrArg Stroke.struck (Option.some.inj (pick.symm.trans selected))
  releasedByChoice _ pick := congrArg Stroke.release (Option.some.inj (pick.symm.trans selected))

def liveWired (q : Query) : Wired q := ⟨live q, selected_wired q _ rfl (fun h => h)⟩

def servoWired (q : Query) : Wired q := by
  refine ⟨servo q, {
    covered := fun _ => Or.inr rfl
    bypassReported := fun _ => rfl
    named := ?_
    current := ?_
    releasedByChoice := ?_ }⟩
  all_goals
    intro s pick
    cases pick

private theorem servo_same_grip (q : Query) : (servo q).original = (live q).original := by
  rcases q with ⟨p, t, c⟩
  cases p <;> cases t <;> cases c <;> rfl

private theorem servo_no_answer (q : Query) : ¬ Answered q (servo q) := by
  simp [Answered, servo, motor, requested]

/-- The accepting reader uses the existing matched correction and one quiet
tongue. A false alarm can make this reader withhold. -/
theorem local_warrant (q : Query) (here : Wired q) (hit : matched q here.val.original)
    (quiet : flag here.val = false) :
    WarrantsAt (fun k : Wired q => view flag k.val) (fun k => Answered q k.val) here :=
  ⟨fun v => matched q v.1 ∧ v.2 = false, ⟨hit, quiet⟩,
    fun k accept => quiet_sound q k.val k.property accept.1 accept.2⟩

/-- Exact local test for any history family, including uncertainty about the
wiring. Only histories sharing this grip's old and new readings enter. -/
theorem reading_iff {H : Type u} {S : Type v} (q : Query) (trace : H → Trial)
    (extra : H → S) (here : H) :
    WarrantsAt (fun k => ((trace k).original, extra k)) (fun k => Answered q (trace k)) here ↔
      ∀ k, (trace k).original = (trace here).original → extra k = extra here →
        Answered q (trace k) := by
  refine (warrantsAt_iff _ _ _).trans ?_
  exact ⟨fun sound k old same => sound k (Prod.ext old same),
    fun sound k same => sound k (congrArg Prod.fst same) (congrArg Prod.snd same)⟩

/-- At live two supplementary values are necessary in the same old-grip class.
The Boolean contact attains this cost for either receiver. -/
theorem minimum_at_live (q : Query) :
    (∀ {S : Type u} (extra : Wired q → S),
      WarrantsAt (fun k => (k.val.original, extra k)) (fun k => Answered q k.val) (liveWired q) →
      extra (servoWired q) ≠ extra (liveWired q)) ∧
    WarrantsAt (fun k : Wired q => view flag k.val) (fun k => Answered q k.val) (liveWired q) ∧
    flag (live q) = false ∧ flag (servo q) = true := by
  refine ⟨?_, local_warrant q _ ?_ rfl, rfl, rfl⟩
  · intro S extra warrant same
    exact servo_no_answer q ((reading_iff q Subtype.val extra (liveWired q)).mp warrant
      (servoWired q) (servo_same_grip q) same)
  · rcases q with ⟨p, t, c⟩
    cases p <;> cases t <;> cases c <;> exact ⟨rfl, rfl⟩

/-- A real contribution can coexist with a loaded bypass. The two readings
then also fit a servo alone, even within the wired family. -/
theorem raised_is_ambiguous (q : Query) :
    ∃ yes no : Wired q, view flag yes.val = view flag no.val ∧
      Answered q yes.val ∧ ¬ Answered q no.val := by
  let both := { live q with bypass := some (motor q) }
  refine ⟨⟨both, selected_wired q _ rfl (fun _ => rfl)⟩, servoWired q,
    Prod.ext (servo_same_grip q).symm rfl, Or.inl rfl, servo_no_answer q⟩

/-- The earlier human correction is played at the switched sample; the
supplementary contact displays its saved quiet value. -/
def replay (q : Query) : Trial :=
  ⟨atGrip q.receiver q.tester q.cue (replaceAt q.receiver q.cue true (.held (!(choice q)))),
    none, some ⟨.hand (peerName q.receiver), ⟨.earlier, true⟩,
      .selection q.receiver ⟨.earlier, true⟩ (choice q)⟩,
    .stored false⟩

/-- A responsive motor is connected to the selected strand itself. -/
def tapped (q : Query) : Trial :=
  { servo q with selected := some (motor q), bypass := none }

/-- A current human stroke initiated by a common cue happens to give the
required correction. The selected strand failed to gate its release. -/
def cueStroke (q : Query) : Trial :=
  { live q with selected := some { requested q with release := .commonCue } }

def LooksLive (q : Query) (h : Trial) : Prop :=
  view flag h = view flag (live q) ∧ ¬ Answered q h

theorem replay_and_servo (q : Query) :
    LooksLive q (replay q) ∧ LooksLive q (tapped q) ∧ LooksLive q (cueStroke q) := by
  refine ⟨⟨?_, ?_⟩, ⟨Prod.ext (servo_same_grip q) rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · rcases q with ⟨p, t, c⟩
    cases p <;> cases t <;> cases c <;> rfl
  · simp [Answered, replay, requested, switchedHere]
  · simp [Answered, tapped, motor, requested]
  · simp [Answered, cueStroke, live, requested]

/-- The nonswitching grip chose the same tab twice. Its peer can really
stroke in the switched sample but respond to its baseline selection. -/
theorem earlier_selection_same_tab (q : Query) (unchanged : q.receiver ≠ q.tester) :
    choice q = q.cue ∧
      LooksLive q { live q with selected := some { requested q with
        release := .selection q.receiver ⟨.target, false⟩ q.cue } } := by
  constructor
  · rcases q with ⟨p, t, c⟩
    cases p <;> cases t <;> cases c <;> first | rfl | exact (unchanged rfl).elim
  · exact ⟨rfl, by simp [Answered, live, requested, switchedHere]⟩

/-- Even one same-view false rival defeats every reader in the two-history
comparison that admits it alongside live. -/
theorem rival_defeats (q : Query) (h : Trial) (rival : LooksLive q h) :
    let history := fun useRival : Bool => if useRival then h else live q
    ¬ WarrantsAt (fun i => view flag (history i)) (fun i => Answered q (history i)) false := by
  intro history warrant
  exact rival.2 ((warrantsAt_iff _ _ _).mp warrant true rival.1)

end OmegaCodex.Genesis.BypassContact
