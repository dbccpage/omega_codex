import Aleph.«1.2.0.0.37.PartnerNameWarrant»

/-!
# Aleph.«1.2.0.0.35.OccasionNameBinding»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/OccasionNameBinding.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.35.OccasionNameBinding` is a filing address.
-/


/-! A party watches two initially identified lanes up to its opposite seat on
one fixed occasion. Each lane contains one person; they may cross once.
The local sighting follows bodies. A displayed tag may name anyone. -/

namespace OmegaCodex.Cosmos.OccasionNameBinding

open EncounterPerformance PartnerNameWarrant

/-- The two live speakers. For each speaker, the intended partner starts
in the arrival lane and person 2 starts in the other lane. -/
def speakers : Seating (Fin 3) := ⟨0, 1, by decide⟩

structure Trial where
  crossed : Bool
  clear : Bool
  tag : Fin 3

def arrives (side crossed : Bool) : Fin 3 :=
  if crossed then 2 else occupant speakers (!side)

def sight (h : Trial) : Option Bool :=
  if h.clear then some h.crossed else none

/-- The scope on the handoff is fixed. The copied-tag test gives the same
scope, position, own name and display to the party in both histories. -/
def view (scope : Nat) (side : Bool) (h : Trial) :=
  (handoff scope, side, occupant speakers side, h.tag, sight h)

def tagFits (side : Bool) (h : Trial) : Prop := arrives side h.crossed = h.tag

private theorem two_arrivals_differ (side : Bool) : arrives side false ≠ arrives side true := by
  cases side <;> decide

/-- In this two-lane family a party warrants the displayed name exactly when
the current crossing is visible to it and the actual arrival bears that name.
Either crossing is allowed in the blind spot, independently of the tag. -/
theorem warrants_binding_iff (scope : Nat) (side : Bool) (here : Trial) :
    WarrantsAt (view scope side) (tagFits side) here ↔
      here.clear = true ∧ tagFits side here := by
  rw [warrantsAt_iff]
  constructor
  · intro all
    refine ⟨?_, all here rfl⟩
    cases vis : here.clear with
    | true => rfl
    | false =>
      have both (b : Bool) : arrives side b = here.tag :=
        all ⟨b, false, here.tag⟩ (by simp [view, sight, vis])
      exact False.elim (two_arrivals_differ side ((both false).trans (both true).symm))
  · rintro ⟨vis, hit⟩ k same
    have tagEq : k.tag = here.tag := congrArg (fun v => v.2.2.2.1) same
    have sameSight : sight k = sight here := congrArg (fun v => v.2.2.2.2) same
    have route : sight k = some here.crossed := by simpa only [sight, vis, if_true] using sameSight
    cases seen : k.clear with
    | false => simp [sight, seen] at route
    | true =>
      have moveEq : k.crossed = here.crossed := by simpa [sight, seen] using route
      simpa [tagFits, moveEq, tagEq] using hit

/-- This reader takes just the displayed tag and the speaker's sighting.
A blind crossing withholds a positive verdict. -/
def accepts (side : Bool) (tag : Fin 3) : Option Bool → Bool
  | none => false
  | some crossed => decide (arrives side crossed = tag)

theorem accepts_iff_warrants (scope : Nat) (side : Bool) (here : Trial) :
    accepts side here.tag (sight here) = true ↔
      WarrantsAt (view scope side) (tagFits side) here := by
  rw [warrants_binding_iff]
  cases vis : here.clear <;> simp [accepts, sight, vis, tagFits]

/-- Even with the view blocked the speaker can warrant what its display says. -/
theorem warrants_display (scope : Nat) (side : Bool) (here : Trial) :
    WarrantsAt (view scope side) (fun k => k.tag = here.tag) here := by
  apply (warrantsAt_iff ..).2
  intro k same
  exact congrArg (fun v => v.2.2.2.1) same

/-- At the same blind crossing, a substitute can arrive wearing a copy of
the intended person's tag. The observing speaker stays in place. -/
theorem copied_tag (scope : Nat) (side : Bool) :
    let live : Trial := ⟨false, false, occupant speakers (!side)⟩
    let copy := { live with crossed := true }
    view scope side copy = view scope side live ∧
      tagFits side live ∧ ¬ tagFits side copy ∧
      ¬ WarrantsAt (view scope side) (tagFits side) live := by
  intro live copy
  exact ⟨rfl, rfl, Ne.symm (two_arrivals_differ side),
    fun w => Bool.noConfusion ((warrants_binding_iff ..).1 w).1⟩

/-- Relax two terms independently: which person occupied the arrival lane
at the start, and which crossing the local movement record depicts. -/
structure Feed where
  now : Trial
  earlierCrossed : Bool
  useEarlier : Bool
  exchangedAtStart : Bool

/-- An initial exchange reverses which name arrives for the same body paths. -/
def currentFit (side : Bool) (h : Feed) : Prop :=
  arrives side (h.exchangedAtStart ^^ h.now.crossed) = h.now.tag

def feedView (scope : Nat) (side : Bool) (h : Feed) :=
  view scope side { h.now with crossed := if h.useEarlier then h.earlierCrossed else h.now.crossed }

/-- Replaying a clear sighting of a straight walk hides a current crossing
by the substitute. The enlarged family loses warrant even at genuine live. -/
theorem replay_clear_sighting (scope : Nat) (side : Bool) :
    let genuine : Feed := ⟨⟨false, true, occupant speakers (!side)⟩, false, false, false⟩
    let stale : Feed := ⟨{ genuine.now with crossed := true }, false, true, false⟩
    feedView scope side stale = feedView scope side genuine ∧
      currentFit side genuine ∧ ¬ currentFit side stale ∧
      ¬ WarrantsAt (feedView scope side) (currentFit side) genuine := by
  intro genuine stale
  have wrong : ¬ currentFit side stale := Ne.symm (two_arrivals_differ side)
  exact ⟨rfl, rfl, wrong, fun w => wrong ((warrantsAt_iff ..).1 w stale rfl)⟩

/-- Even a current, clear observation of bodies going straight cannot correct
an initial identification made solely from the copied name tag. -/
theorem exchanged_start (scope : Nat) (side : Bool) :
    let knownStart : Feed := ⟨⟨false, true, occupant speakers (!side)⟩, false, false, false⟩
    let wrongStart := { knownStart with exchangedAtStart := true }
    feedView scope side wrongStart = feedView scope side knownStart ∧
      currentFit side knownStart ∧ ¬ currentFit side wrongStart := by
  intro knownStart wrongStart
  exact ⟨rfl, rfl, Ne.symm (two_arrivals_differ side)⟩

end OmegaCodex.Cosmos.OccasionNameBinding
