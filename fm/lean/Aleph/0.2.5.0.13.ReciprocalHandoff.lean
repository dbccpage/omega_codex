import Aleph.«0.2.5.0.10.PartialObservation»

/-!
# Aleph.«0.2.5.0.13.ReciprocalHandoff»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/ReciprocalHandoff.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

namespace Eschaton.Handoff

open PartialObservation

variable {E A B : Type}

/-- When the recipient has an answer, the sender can supply a report accepted
    by the proposed translation for that answer. Silence makes no demand. -/
def Replays (send : E → Option A) (receive : E → Option B) (read : A → B → Prop) : Prop :=
  ∀ ⦃e b⦄, receive e = some b → ∃ a, send e = some a ∧ read a b

def CanReplay (send : E → Option A) (receive : E → Option B) : Prop :=
  ∃ read, SingleValued read ∧ Replays send receive read

def Covers (send : E → Option A) (receive : E → Option B) : Prop :=
  ∀ ⦃e b⦄, receive e = some b → ∃ a, send e = some a

/-- Tested only on pairs of encounters where the recipient has an answer at each. -/
def Consistent (send : E → Option A) (receive : E → Option B) : Prop :=
  ∀ ⦃e f a b c⦄, send e = some a → send f = some a →
    receive e = some b → receive f = some c → b = c

theorem replay_iff (send : E → Option A) (receive : E → Option B) :
    CanReplay send receive ↔ Covers send receive ∧ Consistent send receive := by
  constructor
  · rintro ⟨read, single, replay⟩
    constructor
    · intro e b hb
      obtain ⟨a, ha, _⟩ := replay hb
      exact ⟨a, ha⟩
    · intro e f a b c he hf hb hc
      obtain ⟨x, hx, hxb⟩ := replay hb
      obtain ⟨y, hy, hyc⟩ := replay hc
      have ex := Option.some.inj (hx.symm.trans he)
      have ey := Option.some.inj (hy.symm.trans hf)
      subst x
      subst y
      exact single hxb hyc
  · rintro ⟨covers, consistent⟩
    refine ⟨fun a b => ∃ e, send e = some a ∧ receive e = some b, ?_, ?_⟩
    · rintro a b c ⟨e, he, hb⟩ ⟨f, hf, hc⟩
      exact consistent he hf hb hc
    · intro e b hb
      obtain ⟨a, ha⟩ := covers hb
      exact ⟨a, ha, e, ha, hb⟩

/-- The direction of the handoff is an argument; both directions use the same rule. -/
theorem reciprocal_iff (left : E → Option A) (right : E → Option B) :
    (CanReplay left right ∧ CanReplay right left) ↔
    (Covers left right ∧ Covers right left) ∧
    (Consistent left right ∧ Consistent right left) := by
  constructor
  · rintro ⟨forward, backward⟩
    obtain ⟨fl, fc⟩ := (replay_iff left right).mp forward
    obtain ⟨bl, bc⟩ := (replay_iff right left).mp backward
    exact ⟨⟨fl, bl⟩, ⟨fc, bc⟩⟩
  · rintro ⟨⟨fl, bl⟩, ⟨fc, bc⟩⟩
    exact ⟨(replay_iff left right).mpr ⟨fl, fc⟩, (replay_iff right left).mpr ⟨bl, bc⟩⟩

/-- A possible report translator for R2 accepts a value only after a present
    sender report. This gives exactly the two-party replay obligation. -/
theorem replays_iff_recovers (send : E → Option A) (receive : E → Option B) (read : A → B → Prop) :
    Replays send receive read ↔
    Recovers (fun e b => receive e = some b) send
      (fun report b => ∃ a, report = some a ∧ read a b) := Iff.rfl

/-- A pair distinguished by this locally available test supplies an R1 edge. -/
def Distinguishes (test : E → Option A) (e f : E) : Prop :=
  ∃ a b, test e = some a ∧ test f = some b ∧ a ≠ b

theorem separated_inputs {test : E → Option A} {e f : E}
    (edge : Distinguishes test e f) : e ≠ f := by
  obtain ⟨a, b, ha, hb, ne⟩ := edge
  rintro rfl
  exact ne (Option.some.inj (ha.symm.trans hb))

/-- Availability of translators alone allows two permanently silent instruments. -/
theorem silentReciprocal (E : Type) :
    let mute : E → Option Bool := fun _ => none
    CanReplay mute mute ∧ CanReplay mute mute := by
  dsimp
  have h : CanReplay (fun _ : E => (none : Option Bool)) (fun _ => (none : Option Bool)) := by
    refine ⟨Graph id, graph_singleValued _, ?_⟩
    intro e b hb
    cases hb
  exact ⟨h, h⟩

namespace Panel

/-- Two features of a signal and one case on which both instruments are silent. -/
inductive Event where
  | quiet
  | signal (band mark : Bool)

def left : Event → Option (Bool × Bool)
  | .quiet => none
  | .signal band mark => some (band, mark)

def right : Event → Option (Bool × Bool)
  | .quiet => none
  | .signal band mark => some (mark, band)

def bandOnly : Event → Option Bool
  | .quiet => none
  | .signal band _ => some band

/-- Concrete translators for the two directions. -/
theorem crossReads :
    Replays left right (Graph Prod.swap) ∧ Replays right left (Graph Prod.swap) := by
  constructor <;> intro e b h <;> cases e with
  | quiet => cases h
  | signal band mark => cases h; exact ⟨_, rfl, rfl⟩

theorem reciprocal : CanReplay left right ∧ CanReplay right left :=
  ⟨⟨Graph Prod.swap, graph_singleValued Prod.swap, crossReads.1⟩,
   ⟨Graph Prod.swap, graph_singleValued Prod.swap, crossReads.2⟩⟩

/-- Both instruments distinguish this pair even after the mark channel is erased.
    The failed return handoff uses a different pair with the same band. -/
theorem sharedContrast :
    Distinguishes left (.signal false false) (.signal true false) ∧
    Distinguishes bandOnly (.signal false false) (.signal true false) :=
  ⟨⟨(false, false), (true, false), rfl, rfl, by decide⟩,
   ⟨false, true, rfl, rfl, by decide⟩⟩

theorem oneWay :
    CanReplay left bandOnly ∧ ¬ CanReplay bandOnly left := by
  constructor
  · refine ⟨Graph Prod.fst, graph_singleValued _, ?_⟩
    intro e b h
    cases e with
    | quiet => cases h
    | signal band mark => cases h; exact ⟨_, rfl, rfl⟩
  · intro reverse
    have consistent : Consistent bandOnly left := ((replay_iff bandOnly left).mp reverse).2
    have bad := consistent
      (e := .signal false false) (f := .signal false true) (a := false)
      (b := (false, false)) (c := (false, true)) rfl rfl rfl rfl
    exact (by decide : (false, false) ≠ (false, true)) bad

/-- Silence can block coverage even when no conflicting answers exist. -/
theorem silenceBlocks :
    Consistent (fun _ : Unit => (none : Option Bool)) (fun _ => some true) ∧
    ¬ CanReplay (fun _ : Unit => (none : Option Bool)) (fun _ => some true) := by
  constructor
  · intro _ _ _ _ _ h
    cases h
  · intro replay
    have covers : Covers (fun _ : Unit => (none : Option Bool)) (fun _ => some true) :=
      ((replay_iff _ _).mp replay).1
    obtain ⟨a, h⟩ := covers (e := ()) (b := true) rfl
    cases h

end Panel
end Eschaton.Handoff
