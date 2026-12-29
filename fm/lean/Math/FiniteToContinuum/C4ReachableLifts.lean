import FiniteToContinuum.ReachableDyadicGrowth
import WitnessedDifference.ProbeAndLiftSelection

/-! OWE-10, rank 17. Read four successive settings in the original PR cover,
then test what happens if its supported local bit is retained as well. -/
namespace FiniteToContinuum.C4ReachableLifts

open Aleph.Unpointed.LocalDifference (prNext prCover prSupport sharedIsAlice outcomeIndex prOutcome pr_table_support)
open WitnessedDifference.ChshRepairFloor (prBox)
open WitnessedDifference.ProbeAndLiftSelection (sheetCoordinates)
open ReachableDyadicGrowth (Reached)

abbrev Setting := Bool × Bool

def origin : Setting := (false, false)

/-- The right endpoint of the source overlap beginning at this setting. -/
abbrev next (s : Setting) : Setting := prNext s.1 s.2

/-- A word in the single forward command is specified by its length. -/
def word {X : Type u} (f : X → X) (s : X) : Nat → X
  | 0 => s
  | n+1 => f (word f s n)

def phase : Setting → Fin 4
  | (false, false) => 0
  | (false, true) => 1
  | (true, true) => 2
  | (true, false) => 3

/-- Use the old sheet's visible bit, the parity of the two settings. -/
def coarse (s : Setting) : Fin 2 := if (sheetCoordinates s).1 then 1 else 0

theorem settings_table :
    ([0,1,2,3,4] : List Nat).map (word next origin) =
      [(false,false),(false,true),(true,true),(true,false),(false,false)] := rfl

theorem setting_readings (s : Setting) :
    prCover.right s = next s ∧ phase (next s) = phase s + 1 ∧
    (phase s).val % 2 = (coarse s).val ∧ (coarse s = 0 ↔ sharedIsAlice s = true) := by
  refine ⟨rfl, ?_⟩
  rcases s with ⟨x,y⟩
  cases x <;> cases y <;> decide

/-- The clock origin and the directed unit step force this cyclic labelling. -/
theorem phase_forced (read : Setting → Fin 4) (atOrigin : read origin = 0)
    (ticks : ∀ s, read (next s) = read s + 1) (s : Setting) : read s = phase s := by
  have s1 := ticks origin
  have s2 := ticks (next origin)
  have s3 := ticks (next (next origin))
  rw [atOrigin] at s1
  rw [s1] at s2
  rw [s2] at s3
  rcases s with ⟨x,y⟩
  cases x <;> cases y
  · exact atOrigin
  · exact s1
  · exact s3
  · exact s2

theorem two_steps_exchange_lifts (s : Setting) :
    word next s 2 = (!s.1, !s.2) ∧ coarse (word next s 2) = coarse s ∧
    phase (word next s 2) = phase s + 2 := by
  rcases s with ⟨x,y⟩
  cases x <;> cases y <;> decide

/-- Starting at 00, the lower and upper words for coarse a have lengths
a and a+2. The readout is also the result of the declared DER-56 lift. -/
theorem words_for_both_lifts (a : Fin 2) (upper : Bool) :
    let n := a.val + (if upper then 2 else 0)
    let s := word next origin n
    (phase s).val = n ∧ coarse s = a ∧ Reached 2 n := by
  dsimp only
  have old : Reached 1 a.val := (ReachableDyadicGrowth.reached_iff 1 a.val).mpr a.isLt
  cases upper with
  | false =>
    exact ⟨(by decide : ∀ a : Fin 2, (phase (word next origin a.val)).val = a.val) a,
      (by decide : ∀ a : Fin 2, coarse (word next origin a.val) = a) a, .lower old⟩
  | true =>
    exact ⟨(by decide : ∀ a : Fin 2, (phase (word next origin (a.val + 2))).val = a.val + 2) a,
      (by decide : ∀ a : Fin 2, coarse (word next origin (a.val + 2)) = a) a, .upper old⟩

/-- Count source-successor calls from 00; phase i first occurs after i calls. -/
theorem first_visit (i : Fin 4) (k : Nat) (shorter : k < i.val) :
    phase (word next origin k) ≠ i := by
  exact (by decide : ∀ i j : Fin 4, j.val < i.val → phase (word next origin j.val) ≠ i)
    i ⟨k, Nat.lt_trans shorter i.isLt⟩ shorter

theorem settings_repeat (s : Setting) (n : Nat) : word next s (n+4) = word next s n := by
  induction n with
  | zero => rcases s with ⟨x,y⟩; cases x <;> cases y <;> rfl
  | succ n ih => exact congrArg next ih

/-- No readout of the setting alone advances by one mod 8 on every edge. -/
theorem no_setting_clock_eight (read : Setting → Fin 8)
    (ticks : ∀ s, read (next s) = read s + 1) : False := by
  have fourth := ticks (next (next (next origin)))
  rw [ticks (next (next origin)), ticks (next origin), ticks origin] at fourth
  exact (by decide : ∀ a : Fin 8, a ≠ a + 1 + 1 + 1 + 1) (read origin) fourth

/-- A local supported outcome is specified by Alice's bit at this setting.
The target bit is recovered by checking the source's overlap maps. -/
abbrev LocalState := Setting × Bool

private def leftBit (c : Setting) (a : Bool) : Bool := (prSupport.restrictLeft c).f a
private def rightBit (c : Setting) (b : Bool) : Bool := (prSupport.restrictRight c).f b

def nextLocal (s : LocalState) : LocalState :=
  (next s.1, if rightBit s.1 false = leftBit s.1 s.2 then false else true)

def matchesOverlap (s z : LocalState) : Prop :=
  z.1 = next s.1 ∧ rightBit s.1 z.2 = leftBit s.1 s.2

theorem unique_overlap_successor (s z : LocalState) : matchesOverlap s z ↔ z = nextLocal s := by
  unfold matchesOverlap
  rcases s with ⟨⟨x,y⟩,a⟩
  rcases z with ⟨⟨u,v⟩,b⟩
  cases x <;> cases y <;> cases a <;> cases u <;> cases v <;> cases b <;> decide

theorem local_state_supported (s : LocalState) :
    prBox (outcomeIndex s.1.1 s.1.2 s.2 (prOutcome s.1.1 s.1.2 s.2)) = 1 :=
  (pr_table_support _ _ _ _).mpr rfl

/-- Carrying an inert bit also projects to the source settings. It returns
after four steps and violates the actual overlap equation at 01. -/
theorem inert_bit_control :
    (∀ s : LocalState, word (fun z => (next z.1, z.2)) s 4 = s) ∧
    ¬ matchesOverlap ((false,true),false) ((true,true),false) := by
  constructor
  · rintro ⟨⟨x,y⟩,a⟩
    cases x <;> cases y <;> rfl
  · unfold matchesOverlap
    decide

def localPhase (s : LocalState) : Fin 8 :=
  let p := (phase s.1).val
  ⟨p + (if s.2 = s.1.1 then 0 else 4), by
    have h := (phase s.1).isLt
    dsimp [p]
    split <;> omega⟩

theorem local_clock (s : LocalState) :
    (nextLocal s).1 = next s.1 ∧ localPhase (nextLocal s) = localPhase s + 1 ∧
    (localPhase s).val % 4 = (phase s.1).val ∧
    word nextLocal s 4 = (s.1, !s.2) ∧ word nextLocal s 8 = s := by
  rcases s with ⟨⟨x,y⟩,a⟩
  cases x <;> cases y <;> cases a <;> decide

theorem reaches_eight_local_phases : ∀ i : Fin 8,
    localPhase (word nextLocal (origin,false) i.val) = i := by decide

/-- A projection to settings forgets the bit toggled by a full turn. -/
theorem no_factor_through_settings (f : Setting → Fin 8) :
    ¬ ∀ s : LocalState, f s.1 = localPhase s := by
  intro h
  have zero : f origin = 0 := h (origin,false)
  have four : f origin = 4 := h (origin,true)
  exact (by decide : (0 : Fin 8) ≠ 4) (zero.symm.trans four)

#print axioms settings_table
#print axioms setting_readings
#print axioms phase_forced
#print axioms two_steps_exchange_lifts
#print axioms words_for_both_lifts
#print axioms first_visit
#print axioms settings_repeat
#print axioms no_setting_clock_eight
#print axioms unique_overlap_successor
#print axioms local_state_supported
#print axioms inert_bit_control
#print axioms local_clock
#print axioms reaches_eight_local_phases
#print axioms no_factor_through_settings

end FiniteToContinuum.C4ReachableLifts
