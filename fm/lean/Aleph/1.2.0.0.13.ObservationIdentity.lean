/-!
# Aleph.«1.2.0.0.13.ObservationIdentity»

AuthorityEffect: None.

Absorbed from `fm/lean/AnomalonCosmos/ObservationIdentity.lean`.
Declarations keep their source statements and source names.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# Count the same observation once (Milestone 10.2)

Layer: formal distinction with an operational specification of a count; no
statistical model and no reading of any actual report.

A report carries a name, digest or model session (`tag`), a subject, a predicate,
an evidence span and a lineage: the chain of relays, origin last. Two reports bind
the same underlying observation when they are about the same subject and
predicate and their lineages end at the same origin. The kind of independence
counted here is evidential: distinct origins for one subject and predicate. It is
not logical independence (different statements) and not statistical
independence (which needs a joint distribution; OWE-11001).

`witnessCount s p rs` counts the distinct origins of the bound reports about
`s, p`. A report is bound when it has a span with start below end and a
non-empty lineage.

* `tag_invariant`: renaming names, digests or sessions does not change the count.
* `duplicate_invariant`: a report already present adds nothing.
* `relay_invariant`: relaying a report with a non-empty lineage does not change
  its origin, so the count is unchanged; `relay_unbound_counterexample` shows that
  a report with an empty lineage, once relayed, would make the relay its origin:
  lineage binding has to be checked before relaying.
* `count_le_bound`: the count is at most the number of bound reports about `s, p`.
* Fixtures: six reports under six tags from one origin count once; two origins
  count twice; a report about another predicate, a report with no span, an empty
  span and an empty lineage are not counted; distinct spans of one origin count
  once.

Related: DER-10603 (draft PR #296) counts origins on a who-heard-whom graph; this
module binds each report to its observation. Terms used: `S0_lean_core_host`.
Not claimed: that distinct origins are statistically independent, or that a
lineage as reported is the lineage as it happened.
-/
set_option autoImplicit false

namespace OmegaCodex.Reasoning.ObservationIdentity

structure Report where
  tag : Nat
  subject : Nat
  predicate : Nat
  span : Option (Nat × Nat)
  lineage : List Nat
  deriving Repr, DecidableEq

def origin (r : Report) : Option Nat := r.lineage.getLast?

def spanOk : Option (Nat × Nat) → Bool
  | none => false
  | some (a, b) => decide (a < b)

def bound (r : Report) : Bool := spanOk r.span && (origin r).isSome

def about (s p : Nat) (r : Report) : Bool := r.subject == s && r.predicate == p

/-- The origin a report contributes to the count of `s, p`, if any. -/
def contributes (s p : Nat) (r : Report) : Option Nat :=
  if about s p r && bound r then origin r else none

def dd : List Nat → List Nat
  | [] => []
  | x :: l => if l.contains x then dd l else x :: dd l

def origins (s p : Nat) (rs : List Report) : List Nat := dd (rs.filterMap (contributes s p))

def witnessCount (s p : Nat) (rs : List Report) : Nat := (origins s p rs).length

def boundCount (s p : Nat) (rs : List Report) : Nat := (rs.filterMap (contributes s p)).length

/-! ## Laws -/

theorem mem_dd (x : Nat) (l : List Nat) : x ∈ dd l ↔ x ∈ l := by
  induction l with
  | nil => simp [dd]
  | cons y l ih =>
      unfold dd
      by_cases h : l.contains y = true
      · rw [if_pos h, ih]
        have hy : y ∈ l := List.contains_iff_mem.mp h
        constructor
        · intro hx; exact List.mem_cons_of_mem y hx
        · intro hx
          cases List.mem_cons.mp hx with
          | inl e => rw [e]; exact hy
          | inr m => exact m
      · rw [if_neg h, List.mem_cons, List.mem_cons, ih]

theorem dd_length_le (l : List Nat) : (dd l).length ≤ l.length := by
  induction l with
  | nil => simp [dd]
  | cons y l ih =>
      unfold dd
      split
      · exact Nat.le_succ_of_le ih
      · simp only [List.length_cons]; omega

def retag (f : Nat → Nat) (r : Report) : Report := { r with tag := f r.tag }

theorem contributes_retag (f : Nat → Nat) (s p : Nat) (r : Report) :
    contributes s p (retag f r) = contributes s p r := rfl

theorem tag_invariant (f : Nat → Nat) (s p : Nat) (rs : List Report) :
    witnessCount s p (rs.map (retag f)) = witnessCount s p rs := by
  unfold witnessCount origins
  rw [List.filterMap_map]
  rfl

theorem dd_cons_mem (x : Nat) (l : List Nat) (h : x ∈ l) : dd (x :: l) = dd l := by
  show (if l.contains x then dd l else x :: dd l) = dd l
  rw [if_pos (List.contains_iff_mem.mpr h)]

theorem duplicate_invariant (s p : Nat) (r : Report) (rs : List Report) (h : r ∈ rs) :
    witnessCount s p (r :: rs) = witnessCount s p rs := by
  unfold witnessCount origins
  rw [List.filterMap_cons]
  cases hc : contributes s p r with
  | none => rfl
  | some o =>
      have : o ∈ rs.filterMap (contributes s p) := List.mem_filterMap.mpr ⟨r, h, hc⟩
      show (dd (o :: rs.filterMap (contributes s p))).length = _
      rw [dd_cons_mem o _ this]

def relay (a : Nat) (r : Report) : Report := { r with lineage := a :: r.lineage }

theorem origin_relay (a : Nat) (r : Report) (h : r.lineage ≠ []) :
    origin (relay a r) = origin r := by
  unfold origin relay
  cases hl : r.lineage with
  | nil => exact absurd hl h
  | cons b l => simp [List.getLast?_cons_cons]

theorem contributes_relay (a s p : Nat) (r : Report) (h : r.lineage ≠ []) :
    contributes s p (relay a r) = contributes s p r := by
  unfold contributes bound about
  rw [origin_relay a r h]
  rfl

theorem relay_invariant (a s p : Nat) (r : Report) (rs : List Report) (h : r.lineage ≠ []) :
    witnessCount s p (relay a r :: rs) = witnessCount s p (r :: rs) := by
  unfold witnessCount origins
  rw [List.filterMap_cons, List.filterMap_cons, contributes_relay a s p r h]

theorem count_le_bound (s p : Nat) (rs : List Report) : witnessCount s p rs ≤ boundCount s p rs :=
  dd_length_le _

/-! ## Fixtures: subject 1, predicate 2 -/

def fromOrigin (tag o : Nat) : Report := ⟨tag, 1, 2, some (0, 10), [o]⟩

def sixNames : List Report := (List.range 6).map (fun t => fromOrigin t 7)

theorem six_names_one_witness : witnessCount 1 2 sixNames = 1 := by decide

theorem six_names_six_bound : boundCount 1 2 sixNames = 6 := by decide

theorem two_origins_two_witnesses :
    witnessCount 1 2 [fromOrigin 0 7, fromOrigin 1 8, fromOrigin 2 7] = 2 := by decide

theorem other_predicate_not_counted :
    witnessCount 1 2 [fromOrigin 0 7, ⟨1, 1, 3, some (0, 10), [8]⟩] = 1 := by decide

theorem unbound_not_counted :
    witnessCount 1 2 [fromOrigin 0 7, ⟨1, 1, 2, none, [8]⟩, ⟨2, 1, 2, some (5, 5), [9]⟩,
      ⟨3, 1, 2, some (0, 10), []⟩] = 1 := by decide

theorem distinct_spans_one_origin :
    witnessCount 1 2 [⟨0, 1, 2, some (0, 5), [7]⟩, ⟨1, 1, 2, some (5, 10), [7]⟩] = 1 := by decide

theorem relayed_report_same_count :
    witnessCount 1 2 [relay 3 (fromOrigin 0 7), relay 4 (relay 3 (fromOrigin 1 7)), fromOrigin 2 8] = 2 := by
  decide

/-- Without lineage binding a relay would become an origin: the unbound report counts
0, its relayed copy counts 1. -/
theorem relay_unbound_counterexample :
    witnessCount 1 2 [⟨0, 1, 2, some (0, 10), []⟩] = 0 ∧
    witnessCount 1 2 [relay 3 ⟨0, 1, 2, some (0, 10), []⟩] = 1 := by decide

end OmegaCodex.Reasoning.ObservationIdentity

#print axioms OmegaCodex.Reasoning.ObservationIdentity.count_le_bound
#print axioms OmegaCodex.Reasoning.ObservationIdentity.duplicate_invariant
