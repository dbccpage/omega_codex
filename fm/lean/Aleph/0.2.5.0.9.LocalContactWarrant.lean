import Aleph.«1.2.0.0.22.EncounterPerformance»
import Aleph.«0.2.5.0.10.PartialObservation»

/-!
# Aleph.«0.2.5.0.9.LocalContactWarrant»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/LocalContactWarrant.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# What one more reading at each grip can establish

The two ports, one sampling occasion, and an accurate own-contact reading at
each grip are supplied. A contact can have been held closed since an earlier
occasion. Crediting a person with a fresh answer requires terms connecting
that person and action to this sample.
-/

set_option autoImplicit false

namespace OmegaCodex.Genesis.LocalContactWarrant

open OmegaCodex.Cosmos.EncounterPerformance
open Eschaton.PartialObservation

universe u v w

/-- Suppose the old view already warrants the party's own act. The new reading
must settle the peer's act throughout the part of the old view left compatible. -/
theorem with_reading_iff {H : Type u} {V : Type v} {S : Type w}
    (view : H → V) (reading : H → S) (own peer : H → Prop) (here : H)
    (self : WarrantsAt view own here) :
    WarrantsAt (fun h => (view h, reading h)) (fun h => own h ∧ peer h) here ↔
      ∀ k, view k = view here → reading k = reading here → peer k := by
  rw [warrantsAt_iff]
  constructor
  · intro holds k sameView sameReading
    exact (holds k (Prod.ext sameView sameReading)).2
  · intro holds k same
    have sameView := congrArg Prod.fst same
    exact ⟨(warrantsAt_iff _ _ _).mp self k sameView, holds k sameView (congrArg Prod.snd same)⟩

inductive Port where
  | left | right
  deriving DecidableEq

abbrev Contacts := Bool × Bool

def live : Contacts := (true, true)

def bothClosed (c : Contacts) : Prop := c.1 = true ∧ c.2 = true

def ownContact : Port → Contacts → Bool
  | .left => Prod.fst
  | .right => Prod.snd

def alone : Port → Contacts
  | .left => (true, false)
  | .right => (false, true)

def grip {S : Type u} (p : Port) (reading : Contacts → S) (c : Contacts) : Bool × S :=
  (ownContact p c, reading c)

/-- Each voice has exactly one rival left once it feels its own contact closed. -/
theorem local_warrant_iff {S : Type u} (p : Port) (reading : Contacts → S) :
    WarrantsAt (grip p reading) bothClosed live ↔ reading (alone p) ≠ reading live := by
  rw [warrantsAt_iff]
  constructor
  · intro all same
    have closed := all (alone p) (Prod.ext (by cases p <;> rfl) same)
    cases p with
    | left => exact Bool.noConfusion closed.2
    | right => exact Bool.noConfusion closed.1
  · intro separates ⟨left, right⟩ same
    have own := congrArg Prod.fst same
    have signal := congrArg Prod.snd same
    cases p <;> cases left <;> cases right <;>
      first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion own | exact (separates signal).elim

/-- A common reading may take any value when neither contact is closed. -/
theorem common_reading_iff {S : Type u} (reading : Contacts → S) :
    (∀ p, WarrantsAt (grip p reading) bothClosed live) ↔
      reading (true, false) ≠ reading live ∧ reading (false, true) ≠ reading live := by
  constructor
  · intro both
    exact ⟨(local_warrant_iff .left _).mp (both .left),
      (local_warrant_iff .right _).mp (both .right)⟩
  · rintro ⟨left, right⟩ p
    cases p with
    | left => exact (local_warrant_iff .left _).mpr left
    | right => exact (local_warrant_iff .right _).mpr right

/-- One realized supplementary value fails even for a single grip. -/
theorem one_value_fails {S : Type u} (p : Port) (reading : Contacts → S)
    (constant : ∀ c, reading c = reading live) : ¬ WarrantsAt (grip p reading) bothClosed live :=
  fun warrant => (local_warrant_iff p reading).mp warrant (constant (alone p))

/-- The lamp lights when the two current contact states match. -/
def agreement (c : Contacts) : Bool := c.1 == c.2

theorem agreement_warrants (p : Port) : WarrantsAt (grip p agreement) bothClosed live :=
  (common_reading_iff agreement).mpr ⟨by decide, by decide⟩ p

/-- This particular comparison also permits an executable peer-contact reading
in all four states, through the existing U1 partial-observation interface. -/
theorem agreement_recovers_peer (p : Port) :
    Recovers (Graph (ownContact (match p with | .left => .right | .right => .left)))
      (grip p agreement) (Graph (fun v : Bool × Bool => if v.2 then v.1 else !v.1)) := by
  apply (graph_recovers_iff _ _ _).mpr
  rintro ⟨left, right⟩
  cases p <;> cases left <;> cases right <;> rfl

/-- A copy at a permitted grip displays the live lamp while only its own
contact is closed. Both grips still read their own contact accurately. -/
inductive History (mayCopy : Port → Prop) where
  | current (contacts : Contacts)
  | copyAt (port : Port) (allowed : mayCopy port)

def contacts {mayCopy : Port → Prop} : History mayCopy → Contacts
  | .current c => c
  | .copyAt p _ => alone p

def shown {mayCopy : Port → Prop} (p : Port) : History mayCopy → Bool × Bool
  | .current c => grip p agreement c
  | .copyAt q _ => (ownContact p (alone q), if p = q then agreement live else agreement (alone q))

/-- Allowing a copy at this grip defeats its warrant. Allowing one only at the
other grip still leaves this grip sound for the conjunction. -/
theorem copied_reading_iff (mayCopy : Port → Prop) (p : Port) :
    WarrantsAt (shown p) (fun h : History mayCopy => bothClosed (contacts h)) (.current live) ↔
      ¬ mayCopy p := by
  rw [warrantsAt_iff]
  constructor
  · intro all allowed
    have closed := all (.copyAt p allowed) (by cases p <;> rfl)
    cases p with
    | left => exact Bool.noConfusion closed.2
    | right => exact Bool.noConfusion closed.1
  · intro excludes h same
    cases h with
    | current c => exact (warrantsAt_iff _ _ _).mp (agreement_warrants p) c same
    | copyAt q allowed =>
      have own := congrArg Prod.fst same
      cases p <;> cases q <;> first | exact (excludes allowed).elim | exact Bool.noConfusion own

/-- Someone supplied both full records can read the two honest own contacts,
including when the lamp at either grip can be copied. -/
theorem pooled_warrants (mayCopy : Port → Prop) :
    WarrantsAt (fun h : History mayCopy => (shown .left h, shown .right h))
      (fun h => bothClosed (contacts h)) (.current live) := by
  apply (warrantsAt_iff _ _ _).mpr
  intro h same
  have left := congrArg (fun v : (Bool × Bool) × (Bool × Bool) => v.1.1) same
  have right := congrArg (fun v : (Bool × Bool) × (Bool × Bool) => v.2.1) same
  cases h with
  | current c => exact ⟨left, right⟩
  | copyAt p _ => exact ⟨left, right⟩

end OmegaCodex.Genesis.LocalContactWarrant
