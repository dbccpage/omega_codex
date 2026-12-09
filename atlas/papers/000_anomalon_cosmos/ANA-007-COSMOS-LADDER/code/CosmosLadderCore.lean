/-
CosmosLadderCore.lean — ANA-007 core witnesses (Anomalon Cosmos ladder).

Lean 4.33.0, `Init`-only (no Mathlib, no imports beyond the auto-loaded
prelude).  No `sorry`.  No custom axioms; the `#print axioms` block at the
bottom records the actual dependency set of every named theorem.

The four required lemma groups, mirroring the rungs of the ladder:

  1. Rung 0 — carrier underspecification (OWE-05 stays open): the same raw
     byte stream carries two readings with opposite Bool carriers.
  2. Rung 3 — |S| = 3 failure: no classification of the 10 observers into 3
     symbols separates all reports (pigeonhole on the first four observers
     already forces a collision).
  3. Rung 5 — five-clone lineage invariance: shared ancestry (same kernel)
     gives zero internal disagreement, even with every clone globally wrong.
  4. Rung 6–7 — 10-subject deadlock under rule 224, the escalation boundary
     `fight` fires exactly when all closed-regime conditions hold, and the
     four non-necessity controls each leave the horizon fight-free.

AuthorityEffect: None. This file makes no claim about real persons,
institutions, or events; it witnesses the ladder's formal objects only.
-/

namespace Cosmos

/-! ## Rung 0 — byte atoms and carrier underspecification -/

def atomLT : Nat := 0x3C
def atomGT : Nat := 0x3E

def RawStream : Type := List Nat

def pairStream : RawStream := [atomLT, atomGT]

/-- A reading interprets a raw stream by attaching a carrier bit.
    The observation is the stream itself, before interpretation. -/
structure Reading where
  stream : RawStream
  carrier : Bool

def observe : Reading → RawStream := fun r => r.stream

/-- T-02: the Bool carrier is purchased, not derived.  The same byte stream
admits two readings with opposite carriers, so the carrier assignment is a
supply-side choice (OWE-05 stays open). -/
theorem carrier_underspecified :
    ∃ r₁ r₂ : Reading,
      observe r₁ = observe r₂ ∧ r₁.carrier ≠ r₂.carrier :=
  ⟨⟨pairStream, true⟩, ⟨pairStream, false⟩, rfl, by decide⟩

/-! ## Rung 1 — difference kernel, Irrefl, and the G3 obstacle -/

/-- Agreement on measured items: equal up to one unit. -/
def near (x y : Nat) : Bool := (x - y).ble 1 && (y - x).ble 1

/-- T-04: disagreement predicate `D` over the kernel: the complement of the
same-report relation. -/
def D (x y : Nat) : Bool := !near x y

/-- T-05: irreflexivity — no item disagrees with itself. -/
theorem D_irrefl (x : Nat) : D x x = false := by
  have h : x - x = 0 := by omega
  have e : D x x = !((x - x).ble 1 && (x - x).ble 1) := rfl
  rw [e, h]
  rfl

/-- The G3 obstacle (cf. `nearCm 10/11/12`): agreement is not transitive, so
agreement-chaining cannot replace the kernel purchase. -/
theorem g3_not_transitive :
    D 10 11 = false ∧ D 11 12 = false ∧ D 10 12 = true := by
  unfold D near
  decide

/-! ## Rung 3 — ten observers, three symbols: no common invariant of size 3 -/

/-- T-10: any 3-symbol classification of the 10 observers (codes 0–9) merges
two distinct observers.  Four observers already force the collision: among
`f 0, f 1, f 2, f 3` two symbols must repeat. -/
theorem pigeon10into3 (f : Nat → Nat) (h3 : ∀ n, f n < 3) :
    ∃ i j : Nat, i < 10 ∧ j < 10 ∧ i ≠ j ∧ f i = f j := by
  by_cases h01 : f 0 = f 1
  · exact ⟨0, 1, by omega, by omega, by omega, h01⟩
  by_cases h02 : f 0 = f 2
  · exact ⟨0, 2, by omega, by omega, by omega, h02⟩
  by_cases h03 : f 0 = f 3
  · exact ⟨0, 3, by omega, by omega, by omega, h03⟩
  by_cases h12 : f 1 = f 2
  · exact ⟨1, 2, by omega, by omega, by omega, h12⟩
  by_cases h13 : f 1 = f 3
  · exact ⟨1, 3, by omega, by omega, by omega, h13⟩
  by_cases h23 : f 2 = f 3
  · exact ⟨2, 3, by omega, by omega, by omega, h23⟩
  exfalso
  have h0 := h3 0
  have h1' := h3 1
  have h2' := h3 2
  have h3'' := h3 3
  omega

/-! ## Rung 5 — shared ancestry: same kernel, zero internal disagreement -/

/-- Two agents `k₁, k₂` (kernels) disagree on item `x` when their reports
differ. -/
def disagree (k₁ k₂ : Nat → Bool) (x : Nat) : Bool := !(k₁ x == k₂ x)

/-- T-17: shared ancestry (pointwise-equal kernels) gives zero internal
disagreement on every item. -/
theorem same_ancestry_zero_disagreement
    (k₁ k₂ : Nat → Bool) (same : ∀ n, k₁ n = k₂ n) (x : Nat) :
    disagree k₁ k₂ x = false := by
  simp [disagree, same x]

/-- T-18: even when every clone reports wrong on every item (the ground truth
differs from the shared kernel everywhere), internal disagreement stays zero
and the wrongness persists: zero internal disagreement with all wrong. -/
theorem zero_disagreement_with_all_wrong
    (k truth : Nat → Bool) (wrong : ∀ n, k n = !truth n) (x : Nat) :
    disagree k k x = false ∧ k x ≠ truth x := by
  constructor
  · simp [disagree]
  · intro h
    rw [wrong x] at h
    cases hb : truth x with
    | false => rw [hb] at h; simp at h
    | true => rw [hb] at h; simp at h

/-! ## Rung 6–7 — forced action, rule-224 deadlock, escalation, controls -/

/-- Faction utilities on the two collective proposals `P1` (codify ¬P) and
`P2` (codify refusal): each faction strictly prefers its own. -/
def uF1 : Nat → Nat := fun p => if p = 1 then 1 else 0
def uF2 : Nat → Nat := fun p => if p = 1 then 0 else 1

/-- Rule 224: a collective proposal passes only with zero vetoes — both
factions must rate it acceptable (utility 1). -/
def passes (p : Nat) : Bool := uF1 p == 1 && uF2 p == 1

/-- T-25: with orthogonal utilities, rule 224 vetoes every proposal:
the 10-subject council deadlock. -/
theorem veto_deadlock : passes 1 = false ∧ passes 2 = false := by
  constructor <;> rfl

/-- The closed-regime flag set, one Bool per purchased condition:
`abstainAllowed` (control 1), `exitCheap` (control 2, `c_exit < c_conflict`),
`probeOpen` (control 3, probe budget ≥ 1 with symmetric burden),
`auditWindow` (control 4, external audit window). -/
structure Regime where
  abstainAllowed : Bool
  exitCheap : Bool
  probeOpen : Bool
  auditWindow : Bool

/-- Rung 7: the fight transition fires exactly when every closed-regime
condition holds at once — forced choice, dear exit, no probe, no audit. -/
def fight (r : Regime) : Bool :=
  !r.abstainAllowed && !r.exitCheap && !r.probeOpen && !r.auditWindow

/-- The escalation boundary: under the closed regime the fight fires.
(Witness regime: nothing purchased open.) -/
theorem fight_fires_closed :
    fight ⟨false, false, false, false⟩ = true := rfl

/-- T-28 control 1: abstention decouples authorization from assertion —
the forced choice voids and the horizon stays fight-free. -/
theorem control1_peace (r : Regime) (h : r.abstainAllowed = true) :
    fight r = false := by
  simp [fight, h]

/-- T-28 control 2: exit cheaper than conflict ⇒ peaceful split. -/
theorem control2_peace (r : Regime) (h : r.exitCheap = true) :
    fight r = false := by
  simp [fight, h]

/-- T-28 control 3: probe budget ≥ 1 with symmetric burden reopens the
suppressed item — no fight. -/
theorem control3_peace (r : Regime) (h : r.probeOpen = true) :
    fight r = false := by
  simp [fight, h]

/-- T-28 control 4: an external audit window suspends the proxy lock —
no fight. -/
theorem control4_peace (r : Regime) (h : r.auditWindow = true) :
    fight r = false := by
  simp [fight, h]

/-- T-27: injury is the predicate `b j < cConflict` on body budgets. -/
def injured (b : Nat → Nat) (cConflict : Nat) (j : Nat) : Bool :=
  (b j).ble cConflict

/-- Witness bodies: member 7 carries budget 6, everyone else 8. -/
def bodyBudget : Nat → Nat := fun i => if i = 7 then 6 else 8

/-- The weakest member sits under the conflict cost: injury. -/
theorem weakest_injured : injured bodyBudget 7 7 = true := rfl

/-- A strong member is not injured. -/
theorem strong_uninjured : injured bodyBudget 7 1 = false := rfl

end Cosmos

-- Verification record: actual axiom dependencies of every named theorem.
#print axioms Cosmos.carrier_underspecified
#print axioms Cosmos.D_irrefl
#print axioms Cosmos.g3_not_transitive
#print axioms Cosmos.pigeon10into3
#print axioms Cosmos.same_ancestry_zero_disagreement
#print axioms Cosmos.zero_disagreement_with_all_wrong
#print axioms Cosmos.veto_deadlock
#print axioms Cosmos.fight_fires_closed
#print axioms Cosmos.control1_peace
#print axioms Cosmos.control2_peace
#print axioms Cosmos.control3_peace
#print axioms Cosmos.control4_peace
#print axioms Cosmos.weakest_injured
#print axioms Cosmos.strong_uninjured
