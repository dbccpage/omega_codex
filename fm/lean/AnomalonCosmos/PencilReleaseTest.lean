import Aleph.«1.2.0.0.48.TwoSidedCorrection»

/-!
# A pencil return with the finger drive released

The nudger tilts the pencil. The responder corrects through a releasable finger
pad. Both keep a separate light sensing contact on the pencil. They feel the
return after each nudge in a marked window. The nudger tilts one way, then the
opposite way, then repeats that second tilt with the pad disconnected. The
responder can keep moving against the pad in every window.

The parties identify both grips, the tested finger and this occasion. They
supply one force source per stroke, an isolated tilt input, a fixed external
cue, a stable response to the same tilt, a working release and reliable local
touch. A motor on the pencil stays powered across release. A motor on the pad
loses its path at release. The law receives only the tilt. A clocked response
that changes between windows would require a wider family of histories.

The target is mechanical responsiveness to the identified partner's tilt.
Reading this as personal recognition requires further terms between the parties.

From the repository root, build the imported module with
`lake -d fm/lean build +TwoSidedCorrection`. Replay this test with
`lake -d fm/lean env lean fm/PencilReleaseTest.lean`.
-/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.PencilReleaseTest

open EncounterPerformance
open TwoSidedCorrection (reply)

inductive Grip where | left | right
inductive Power where | finger | motor
inductive MotorMount where | pencil | pad

/-- One direction of the encounter. A single law gives the return to either
tilt while the other inputs stay fixed. None means no kick in the marked window. -/
structure Stroke where
  firstTilt : Bool
  power : Power
  kick : Bool → Option Bool

def manual (p : Bool) : Stroke := ⟨p, .finger, fun t => some (reply .person false t)⟩
def servo (p : Bool) : Stroke := ⟨p, .motor, fun t => some (reply .standIn false t)⟩

/-- Delivered by this finger, opposing either choice of tilt from the other end. -/
def answers (s : Stroke) : Prop :=
  s.power = .finger ∧ s.kick false = some true ∧ s.kick true = some false

/-- The pencil has opposite local sign conventions at the two grips. -/
def sign (g : Grip) (tilt : Bool) : Bool :=
  match g with | .left => tilt | .right => !tilt

def afterRelease (mount : MotorMount) (s : Stroke) : Option Bool :=
  match s.power, mount with
  | .motor, .pencil => s.kick (!s.firstTilt)
  | _, _ => none

structure Trace where
  tilt : Bool
  firstKick : Option Bool
  oppositeKick : Option Bool
  releasedKick : Option Bool
  deriving BEq, Repr

/-- Each participant feels all three windows through their own sensing contact. -/
def view (g : Grip) (mount : MotorMount) (s : Stroke) : Trace :=
  ⟨sign g s.firstTilt, (s.kick s.firstTilt).map (sign g),
    (s.kick (!s.firstTilt)).map (sign g), (afterRelease mount s).map (sign g)⟩

def accept (v : Trace) : Bool :=
  decide (v.firstKick = some (!v.tilt) ∧ v.oppositeKick = some v.tilt ∧ v.releasedKick = none)

/-- With an independently powered motor on the pencil, the local test is exact
for every stable return law, including silence and fixed cues. -/
theorem accept_iff (g : Grip) (s : Stroke) :
    accept (view g .pencil s) = true ↔ answers s := by
  obtain ⟨p, power, kick⟩ := s
  cases g <;> cases power <;> cases p <;>
    simp [accept, view, sign, afterRelease, answers, and_comm, and_left_comm]
  -- On the same opposite tilt a bypass motor would have to give a kick and be silent.
  all_goals
    intro silent up down
    simp_all

/-- Apply the same test with the roles exchanged on the same supplied occasion.
Each grip reads both trials locally. The two strokes and the two tilts may differ. -/
theorem each_grip_warrants_both (g : Grip) (p q : Bool) :
    ReaderWarrantsAt
      (fun pair : Stroke × Stroke => (view g .pencil pair.1, view g .pencil pair.2))
      (fun traces => (accept traces.1 && accept traces.2) = true)
      (fun pair => answers pair.1 ∧ answers pair.2) (manual p, manual q) := by
  constructor
  · exact Bool.and_eq_true_iff.mpr
      ⟨(accept_iff g _).mpr ⟨rfl, rfl, rfl⟩, (accept_iff g _).mpr ⟨rfl, rfl, rfl⟩⟩
  · intro pair yes
    obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨(accept_iff g _).mp first, (accept_iff g _).mp second⟩

/-- A motor on the finger side of the release duplicates the entire local trace
at either grip. Even a different reader of that trace cannot warrant the answer. -/
theorem pad_motor_copies (g : Grip) (p : Bool) :
    answers (manual p) ∧ view g .pad (servo p) = view g .pad (manual p) ∧
      ¬ WarrantsAt (view g .pad) answers (manual p) := by
  have same : view g .pad (servo p) = view g .pad (manual p) := rfl
  refine ⟨⟨rfl, rfl, rfl⟩, same, ?_⟩
  intro w
  have impossible := ((warrantsAt_iff _ _ _).mp w (servo p) same).1
  cases impossible

-- At Left the down/up/up nudges give the following loads for the two responsive sources.
#guard view .left .pencil (manual false) == ⟨false, some true, some false, none⟩
#guard view .left .pencil (servo false) == ⟨false, some true, some false, some false⟩
#guard !accept (view .left .pencil ⟨false, .finger, fun _ => some true⟩)
#guard view .right .pad (servo false) == ⟨true, some false, some true, none⟩

#print axioms accept_iff
#print axioms each_grip_warrants_both
#print axioms pad_motor_copies

end OmegaCodex.Cosmos.PencilReleaseTest
