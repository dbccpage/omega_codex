import Aleph.«0.2.4.0.24.EncounterWarrants»
import Aleph.«0.2.5.0.13.ReciprocalHandoff»
import Aleph.«0.2.5.0.6.EncounterCollision»

/-!
# Aleph.«0.2.5.0.5.EncounterAlignment»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/EncounterAlignment.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

namespace Eschaton.Encounter

open Handoff
open PartialObservation

variable {L R K A B : Type}

/-- Unambiguous recognition of this particular pair under the parties' matching rule. -/
def RecognizedAt (matchPair : L → R → Prop) (l : L) (r : R) : Prop :=
  matchPair l r ∧ (∀ r', matchPair l r' → r' = r) ∧ (∀ l', matchPair l' r → l' = l)

/-- Left retains its own index and receives only a right token. Right has the
    opposite interface. Each verdict must agree with the specified pairing
    on every proposed pair. These readers are logical predicates. -/
def BothCanCheck {T U : Type} (m : L → R → Prop) (lt : L → T) (rt : R → U) : Prop :=
  (∃ check : L → U → Prop, ∀ l r, check l (rt r) ↔ m l r) ∧
  (∃ check : T → R → Prop, ∀ l r, check (lt l) r ↔ m l r)

theorem bothCanCheck_iff {T U : Type} (m : L → R → Prop) (lt : L → T) (rt : R → U) :
    BothCanCheck m lt rt ↔
      (∀ l r r', rt r = rt r' → (m l r ↔ m l r')) ∧
      (∀ l l' r, lt l = lt l' → (m l r ↔ m l' r)) := by
  constructor
  · rintro ⟨⟨readL, hl⟩, ⟨readR, hr⟩⟩
    constructor
    · intro l r r' h
      exact (hl l r).symm.trans (show readL l (rt r) ↔ m l r' by rw [h]; exact hl l r')
    · intro l l' r h
      exact (hr l r).symm.trans (show readR (lt l) r ↔ m l' r by rw [h]; exact hr l' r)
  · rintro ⟨stableR, stableL⟩
    constructor
    · refine ⟨fun l u => ∃ r, rt r = u ∧ m l r, ?_⟩
      intro l r
      exact ⟨fun ⟨s, hs, hm⟩ => (stableR l s r hs).mp hm, fun hm => ⟨r, rfl, hm⟩⟩
    · refine ⟨fun t r => ∃ l, lt l = t ∧ m l r, ?_⟩
      intro l r
      exact ⟨fun ⟨s, hs, hm⟩ => (stableL s l r hs).mp hm, fun hm => ⟨l, rfl, hm⟩⟩

def KeyMatch (lk : L → K) (rk : R → K) (l : L) (r : R) : Prop := lk l = rk r

def UniqueAt (key : L → K) (l : L) : Prop :=
  ∀ l', key l' = key l → l' = l

theorem recognition_iff (lk : L → K) (rk : R → K) (l : L) (r : R) :
    RecognizedAt (KeyMatch lk rk) l r ↔
      lk l = rk r ∧ UniqueAt lk l ∧ UniqueAt rk r := by
  constructor
  · rintro ⟨h, rightOnly, leftOnly⟩
    exact ⟨h, fun x hx => leftOnly x (hx.trans h),
      fun y hy => rightOnly y (h.trans hy.symm)⟩
  · rintro ⟨h, leftOnly, rightOnly⟩
    exact ⟨h, fun y hy => rightOnly y (hy.symm.trans h),
      fun x hx => leftOnly x (hx.trans h.symm)⟩

/-- Derived pairs carrying evidence of the supplied alignment. Neither party has
    to index its inputs by this type. Readers below receive only report values. -/
abbrev PairOn (m : L → R → Prop) := { p : L × R // m p.1 p.2 }

def leftOn {m : L → R → Prop} (test : L → Option A) (p : PairOn m) := test p.val.1
def rightOn {m : L → R → Prop} (test : R → Option B) (p : PairOn m) := test p.val.2

/-- If one side can reproduce a contrast from the other side's reports,
    both reports there must be present and distinguish the pair. -/
theorem contrast_at_sender {E : Type} {send : E → Option A} {receive : E → Option B}
    (replay : CanReplay send receive) {p q : E} (edge : Distinguishes receive p q) :
    Distinguishes send p q := by
  obtain ⟨a, b, hp, hq, different⟩ := edge
  obtain ⟨covers, consistent⟩ := (replay_iff send receive).mp replay
  obtain ⟨x, hx⟩ := covers hp
  obtain ⟨y, hy⟩ := covers hq
  refine ⟨x, y, hx, hy, ?_⟩
  rintro rfl
  exact different (consistent hx hy hp hq)

theorem aligned_contrast_iff {m : L → R → Prop} {left : L → Option A} {right : R → Option B}
    (lr : CanReplay (leftOn (m := m) left) (rightOn right))
    (rl : CanReplay (rightOn (m := m) right) (leftOn left)) (p q : PairOn m) :
    Distinguishes left p.val.1 q.val.1 ↔ Distinguishes right p.val.2 q.val.2 := by
  exact ⟨fun h => contrast_at_sender rl (p := p) (q := q) h,
         fun h => contrast_at_sender lr (p := p) (q := q) h⟩

/-- A key can erase an exhibited local difference. This uses the fragment of
    the frozen PrimDiff module reconstructed in EncounterCollision. -/
theorem key_erases_contrast {test : L → Option A} {key : L → K} {l l' : L}
    (edge : Distinguishes test l l') (same : key l = key l') :
    Collision.CollapseCollision (Distinguishes test) key ∧ ¬ UniqueAt key l := by
  refine ⟨Collision.collision_of_identifying_witness edge same, ?_⟩
  intro unique
  exact separated_inputs edge (unique l' same.symm).symm

namespace TwoLogs

structure LeftEntry where
  bit : Bool
structure RightEntry where
  bit : Bool

def leftRead (l : LeftEntry) := some l.bit
def rightRead (r : RightEntry) := some r.bit
def code (flip bit : Bool) := if flip then !bit else bit

theorem undo (flip bit : Bool) : code flip (code flip bit) = bit := by
  cases flip <;> cases bit <;> rfl

def aligns (flip : Bool) := KeyMatch LeftEntry.bit (fun r : RightEntry => code flip r.bit)

def partner (flip : Bool) (l : LeftEntry) : RightEntry := ⟨code flip l.bit⟩

theorem uniquePartner (flip : Bool) (l : LeftEntry) :
    RecognizedAt (aligns flip) l (partner flip l) := by
  apply (recognition_iff _ _ _ _).mpr
  refine ⟨(undo flip l.bit).symm, ?_, ?_⟩
  · intro x hx
    cases x; cases l; cases hx; rfl
  · intro y hy
    have h := (undo flip y.bit).symm.trans ((congrArg (code flip) hy).trans (undo flip _))
    cases y; cases l; exact congrArg RightEntry.mk h

def counterpart (flip : Bool) (r : RightEntry) : LeftEntry := ⟨code flip r.bit⟩

theorem uniqueFromRight (flip : Bool) (r : RightEntry) :
    RecognizedAt (aligns flip) (counterpart flip r) r := by
  have h : partner flip (counterpart flip r) = r := by
    cases r with
    | mk bit => exact congrArg RightEntry.mk (undo flip bit)
  have paired := uniquePartner flip (counterpart flip r)
  rw [h] at paired
  exact paired

/-- Each side can test a proposed match with its own row and the other token.
    The Boolean readers in this fixture share the selected codebook. -/
def leftAccepts (flip : Bool) (l : LeftEntry) (received : Bool) : Bool :=
  l.bit == code flip received

def rightAccepts (flip received : Bool) (r : RightEntry) : Bool :=
  code flip received == r.bit

theorem verdicts (flip : Bool) (l : LeftEntry) (r : RightEntry) :
    (leftAccepts flip l r.bit = true ↔ aligns flip l r) ∧
    (rightAccepts flip l.bit r = true ↔ aligns flip l r) := by
  cases l with
  | mk a =>
    cases r with
    | mk b => cases flip <;> cases a <;> cases b <;> unfold aligns KeyMatch <;> decide

/-- Erase the right token to one value. The left can no longer verify the
    direct registration, although the right still has its own index. -/
theorem erasedTokenFails : ¬ BothCanCheck (aligns false) LeftEntry.bit (fun _ => ()) := by
  intro both
  have stable := ((bothCanCheck_iff _ _ _).mp both).1
  have impossible := (stable ⟨false⟩ ⟨false⟩ ⟨true⟩ rfl).mp (show aligns false ⟨false⟩ ⟨false⟩ from rfl)
  exact (by decide : false ≠ true) impossible

theorem erasedKeyCollision :
    Collision.CollapseCollision (Distinguishes rightRead) (fun _ => ()) ∧
      ¬ UniqueAt (fun _ : RightEntry => ()) ⟨false⟩ :=
  key_erases_contrast (test := rightRead) (key := fun _ => ()) (l := ⟨false⟩) (l' := ⟨true⟩)
    ⟨false, true, rfl, rfl, by decide⟩ rfl

def entry (flip bit : Bool) : PairOn (aligns flip) :=
  ⟨(⟨bit⟩, partner flip ⟨bit⟩), (uniquePartner flip ⟨bit⟩).1⟩

theorem replayBoth (flip : Bool) :
    CanReplay (leftOn (m := aligns flip) leftRead) (rightOn rightRead) ∧
    CanReplay (rightOn (m := aligns flip) rightRead) (leftOn leftRead) := by
  constructor
  · refine ⟨Graph (code flip), graph_singleValued _, ?_⟩
    intro p b hb
    have h : p.val.1.bit = code flip p.val.2.bit := p.property
    exact ⟨_, rfl, (congrArg (code flip) h).trans ((undo flip _).trans (Option.some.inj hb))⟩
  · refine ⟨Graph (code flip), graph_singleValued _, ?_⟩
    intro p a ha
    have h : p.val.1.bit = code flip p.val.2.bit := p.property
    exact ⟨_, rfl, h.symm.trans (Option.some.inj ha)⟩

theorem positiveBoth (flip : Bool) :
    let p := entry flip false
    let q := entry flip true
    Distinguishes leftRead p.val.1 q.val.1 ∧ Distinguishes rightRead p.val.2 q.val.2 := by
  have edge : Distinguishes leftRead (entry flip false).val.1 (entry flip true).val.1 :=
    ⟨false, true, rfl, rfl, by decide⟩
  exact ⟨edge, (aligned_contrast_iff (replayBoth flip).1 (replayBoth flip).2 _ _).mp edge⟩

/-- Both codebooks have unique partners, reciprocal readers, and a positive
    contrast. Their answers about these same local entries disagree. -/
theorem ambiguousRegistration :
    RecognizedAt (aligns false) ⟨false⟩ ⟨false⟩ ∧
    RecognizedAt (aligns true) ⟨false⟩ ⟨true⟩ ∧
    ¬ aligns true ⟨false⟩ ⟨false⟩ :=
  ⟨uniquePartner false _, uniquePartner true _, by change false ≠ true; decide⟩

/-- Even a judge given both raw local indices cannot decide the intended match
    uniformly across the two calibrations without being told which one applies. -/
theorem noUncalibratedVerdict :
    ¬ ∃ read : LeftEntry → RightEntry → Bool,
      ∀ flip l r, read l r = true ↔ aligns flip l r := by
  rintro ⟨read, correct⟩
  have yes := (correct false ⟨false⟩ ⟨false⟩).mpr ambiguousRegistration.1.1
  exact ambiguousRegistration.2.2 ((correct true ⟨false⟩ ⟨false⟩).mp yes)

/-- One cross-log calibration distinguishes the two proposed conventions. -/
theorem anchor_selects (flip : Bool) : aligns flip ⟨false⟩ ⟨false⟩ ↔ flip = false := by
  unfold aligns KeyMatch
  cases flip <;> decide

end TwoLogs
end Eschaton.Encounter

namespace OmegaCodex.Cosmos.PrimitiveVocabulary

/-- Both matching rules accept two different right entries for one left entry. -/
theorem togetherness_can_leave_encounter_ambiguous :
    let pairing := Togetherness (fun (_ : Unit) (_ : Bool) => True) (fun _ _ => True)
    pairing () false ∧ pairing () true ∧ ¬ Eschaton.Encounter.RecognizedAt pairing () false := by
  refine ⟨⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩, ?_⟩
  intro unique
  exact Bool.noConfusion (unique.2.1 true ⟨True.intro, True.intro⟩)

#print axioms togetherness_can_leave_encounter_ambiguous

end OmegaCodex.Cosmos.PrimitiveVocabulary
