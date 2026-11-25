# code bundle for atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation

Part 1. Unique sources: 5.

## `atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation/cost.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation/cost.py`
- sha256: `52bacbc2bf823494c29465d9a2ad34518247ae4f98d14b27c49da0bcc127fa9b`
- words: 574

```python
"""Exact costs and admitted constructions for unnamed finite targets.

The written proofs are in paper.md, section 3.4. These algorithms are not
Lean certificates. The meeting-set search takes exponential time in n;
it is intended for the small research carriers used by this derivation.
"""

from __future__ import annotations

from itertools import combinations

from model import Change, DState, Kind, empty, perform


def _require_target(target: DState) -> None:
    if target.names is not None:
        raise ValueError("targets from the empty beginning must be unnamed")
    if type(target.n) is not int or any(type(k) is not int for k in (*target.r, *target.s)):
        raise ValueError("term counts and multiplicities must be natural integers")


def shared_pairs(target: DState) -> frozenset[tuple[int, int]]:
    """Ordered pairs asserted positively in both relations; loops are included."""
    _require_target(target)
    return frozenset(
        (x, y)
        for x in range(target.n)
        for y in range(target.n)
        if target.has("r", x, y) and target.has("s", x, y)
    )


def minimum_meeting_terms(target: DState) -> tuple[int, ...]:
    """First smallest term set meeting every shared pair, by exact enumeration."""
    pairs = shared_pairs(target)
    return next(
        subset
        for size in range(target.n + 1)
        for subset in combinations(range(target.n), size)
        if all(x in subset or y in subset for x, y in pairs)
    )


def minimum_changes(target: DState) -> int:
    """n + m + twice the minimum meeting-set size; see the written proof."""
    return target.n + target.m + 2 * len(minimum_meeting_terms(target))


def minimum_peak_terms(target: DState) -> int:
    """n+1 exactly when a nonempty target has no overlap-free term."""
    incident = {vertex for pair in shared_pairs(target) for vertex in pair}
    return target.n + int(bool(target.n) and len(incident) == target.n)


def shortest_construction(target: DState) -> tuple[tuple[Change, DState], ...]:
    """Attain both optima, with no removals, returning each admitted step.

    State writings are kept literal during the path. The final writing may
    permute target terms to put an overlap-free term last; it is the same
    unnamed result. At most one fresh helper is present at any time.
    """
    pairs = shared_pairs(target)
    incident = {vertex for pair in pairs for vertex in pair}
    spare = next((v for v in range(target.n) if v not in incident), None)
    order = [v for v in range(target.n) if v != spare]
    if spare is not None:
        order.append(spare)
    index = {old: new for new, old in enumerate(order)}
    relation_pairs = [
        [
            (index[x], index[y])
            for x in range(target.n)
            for y in range(target.n)
            for _ in range(values[x * target.n + y])
        ]
        for values in (target.r, target.s)
    ]
    renamed = DState.of(target.n, *relation_pairs)
    pairs = shared_pairs(renamed)
    meeting = minimum_meeting_terms(renamed)
    base_n = target.n - int(spare is not None)
    state = empty()
    trace: list[tuple[Change, DState]] = []

    def step(change: Change) -> None:
        nonlocal state
        state = perform(state, change)
        trace.append((change, state))

    for _ in range(base_n):
        step(Change(Kind.ADD_TERM))
    for x in range(base_n):
        for y in range(base_n):
            for _ in range(renamed.r[x * target.n + y]):
                step(Change(Kind.ADD_ASSERTION, "r", x, y))
            if (x, y) not in pairs:
                for _ in range(renamed.s[x * target.n + y]):
                    step(Change(Kind.ADD_ASSERTION, "s", x, y))
    for vertex in meeting:
        step(Change(Kind.ADD_TERM))
        for x, y in sorted(pairs):
            owner = x if x in meeting else y
            if owner != vertex:
                continue
            for _ in range(renamed.s[x * target.n + y]):
                step(
                    Change(
                        Kind.ADD_ASSERTION,
                        "s",
                        base_n if x == vertex else x,
                        base_n if y == vertex else y,
                    )
                )
        step(Change(Kind.IDENTIFY, "", vertex, base_n))
    if spare is not None:
        step(Change(Kind.ADD_TERM))
        last = target.n - 1
        for x in range(target.n):
            for y in range(target.n):
                if x != last and y != last:
                    continue
                for rel, values in (("r", renamed.r), ("s", renamed.s)):
                    for _ in range(values[x * target.n + y]):
                        step(Change(Kind.ADD_ASSERTION, rel, x, y))
    return tuple(trace)

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation/Derivation.lean.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation/Derivation.lean`
- sha256: `f9a267a466dbf353fe5d014d8a9932ee14fd1e6c35e3a41c885db9536cfee4d9`
- words: 2030

```lean
/-!
# Formal Derivation for Problem 02: Cross-Relation Guard

Candidate: C21 (meta/next_ten/02-relation-cross-guard)
Parent derivation: Ninth (`code/ninth/`, `lean4/Ninth/`, `paper/ninth/`)

Seed modification:
  "Adding `xry` is a change only if `xsy` is not asserted, and adding `xsy`
  is a change only if `xry` is not asserted."

Key results formalized:
1. `Step9`: Ninth derivation transition semantics.
2. `StepG`: Guarded transition semantics enforcing the cross-relation guard.
3. `StepG.toStep9`: Conservative embedding of guarded steps into ninth steps.
4. `blocked_pair_cannot_add`: Direct addition of complementary relation is blocked.
5. `DisjointSupport`: Invariant preserved by guarded additions alone.
6. `additions_alone_disjoint`: Induction showing states reached by additions alone have disjoint supports.
7. `identification_bypass`: Construction showing identification can produce overlapping assertions from disjoint states.
-/

namespace Derivation02

/-- Two relations: false = r, true = s. -/
abbrev Rel := Bool

def otherRel (q : Rel) : Rel := !q

@[simp] theorem otherRel_false : otherRel false = true := rfl
@[simp] theorem otherRel_true : otherRel true = false := rfl

/-- Two-relation state representation without names. -/
structure NDSt where
  T : List Nat
  M : Rel → Nat × Nat → Nat

def empty : NDSt := ⟨[], fun _ _ => 0⟩

def addTerm (s : NDSt) (t : Nat) : NDSt :=
  ⟨t :: s.T, s.M⟩

def addAssertion (s : NDSt) (q : Rel) (x y : Nat) : NDSt :=
  ⟨s.T, fun q' p =>
    if q' = q ∧ p = (x, y) then s.M q p + 1 else s.M q' p⟩

def removeAssertion (s : NDSt) (q : Rel) (x y : Nat) : NDSt :=
  ⟨s.T, fun q' p =>
    if q' = q ∧ p = (x, y) then s.M q p - 1 else s.M q' p⟩

def merge (u v t : Nat) : Nat :=
  if t = v then u else t

def pairs (T : List Nat) : List (Nat × Nat) :=
  T.flatMap (fun x => T.map (fun y => (x, y)))

/-- Merging terms u and v in every assertion across both relations. -/
def identify (s : NDSt) (u v : Nat) : NDSt :=
  ⟨s.T.filter (· ≠ v), fun q p =>
    ((pairs s.T).filter (fun w => (merge u v w.1, merge u v w.2) = p)).foldl (fun acc w => acc + s.M q w) 0⟩

/-! ## Step Relations -/

/-- One step of the parent ninth derivation (unguarded additions). -/
inductive Step9 : NDSt → NDSt → Prop
  | addTerm (s : NDSt) (t : Nat) (ht : t ∉ s.T) :
      Step9 s (addTerm s t)
  | addAssertion (s : NDSt) (q : Rel) (x y : Nat) (hx : x ∈ s.T) (hy : y ∈ s.T) :
      Step9 s (addAssertion s q x y)
  | remove (s : NDSt) (q : Rel) (x y : Nat) (hp : s.M q (x, y) ≠ 0) :
      Step9 s (removeAssertion s q x y)
  | identify (s : NDSt) (u v : Nat) (hu : u ∈ s.T) (hv : v ∈ s.T) (huv : u ≠ v) :
      Step9 s (identify s u v)

/-- One step of Problem 02: adding an assertion requires the other relation to not be asserted. -/
inductive StepG : NDSt → NDSt → Prop
  | addTerm (s : NDSt) (t : Nat) (ht : t ∉ s.T) :
      StepG s (addTerm s t)
  | addAssertion (s : NDSt) (q : Rel) (x y : Nat) (hx : x ∈ s.T) (hy : y ∈ s.T)
      (hg : s.M (!q) (x, y) = 0) :
      StepG s (addAssertion s q x y)
  | remove (s : NDSt) (q : Rel) (x y : Nat) (hp : s.M q (x, y) ≠ 0) :
      StepG s (removeAssertion s q x y)
  | identify (s : NDSt) (u v : Nat) (hu : u ∈ s.T) (hv : v ∈ s.T) (huv : u ≠ v) :
      StepG s (identify s u v)

/-! ## Embedding into Ninth -/

/-- Every guarded step is an admissible step of the parent ninth derivation. -/
theorem StepG.toStep9 {s t : NDSt} (h : StepG s t) : Step9 s t := by
  cases h with
  | addTerm t ht =>
    exact Step9.addTerm s t ht
  | addAssertion q x y hx hy _ =>
    exact Step9.addAssertion s q x y hx hy
  | remove q x y hp =>
    exact Step9.remove s q x y hp
  | identify u v hu hv huv =>
    exact Step9.identify s u v hu hv huv

/-! ## Multi-Step Reachability -/

inductive ReachG : NDSt → NDSt → Nat → Prop
  | refl (s : NDSt) : ReachG s s 0
  | step {s t u : NDSt} {n : Nat} (h1 : ReachG s t n) (h2 : StepG t u) : ReachG s u (n + 1)

inductive Reach9 : NDSt → NDSt → Nat → Prop
  | refl (s : NDSt) : Reach9 s s 0
  | step {s t u : NDSt} {n : Nat} (h1 : Reach9 s t n) (h2 : Step9 t u) : Reach9 s u (n + 1)

/-- Every guarded path embeds into a ninth path of identical length. -/
theorem ReachG.toReach9 {s t : NDSt} {n : Nat} (h : ReachG s t n) : Reach9 s t n := by
  induction h with
  | refl => exact Reach9.refl _
  | step _ h2 ih => exact Reach9.step ih h2.toStep9

/-! ## Target 1: Blocked Pair Witness -/

def isCrossGuarded (s : NDSt) (q : Rel) (x y : Nat) : Prop :=
  s.M (!q) (x, y) ≠ 0

/-- If a pair is cross-guarded, adding relation q on that pair is not an admitted StepG. -/
theorem blocked_pair_cannot_add (s : NDSt) (q : Rel) (x y : Nat)
    (hb : isCrossGuarded s q x y) :
    s.M (!q) (x, y) = 0 → False := by
  intro hg
  exact hb hg

/-- Concrete witness: state with 0r0 asserted blocks addition of 0s0. -/
def s_witness : NDSt :=
  ⟨[0], fun q p => if q = false ∧ p = (0, 0) then 1 else 0⟩

theorem s_witness_r_asserted : s_witness.M false (0, 0) = 1 := by
  rfl

theorem s_witness_blocks_s : isCrossGuarded s_witness true 0 0 := by
  dsimp [isCrossGuarded, s_witness]
  intro h
  contradiction

/-! ## Target 2: Disjoint Support Invariant Under Additions -/

/-- A state has disjoint support if no ordered pair has positive multiplicity in both relations. -/
def DisjointSupport (s : NDSt) : Prop :=
  ∀ x y, s.M false (x, y) = 0 ∨ s.M true (x, y) = 0

theorem empty_disjoint : DisjointSupport empty := by
  intro x y
  left
  rfl

theorem addTerm_disjoint (s : NDSt) (t : Nat) (hs : DisjointSupport s) :
    DisjointSupport (addTerm s t) := by
  exact hs

theorem addAssertion_disjoint (s : NDSt) (q : Rel) (x y : Nat)
    (hg : s.M (!q) (x, y) = 0) (hs : DisjointSupport s) :
    DisjointSupport (addAssertion s q x y) := by
  intro a b
  dsimp [addAssertion, DisjointSupport]
  cases q with
  | false =>
    by_cases h : a = x ∧ b = y
    · right
      have h1 : ¬(true = false ∧ (a, b) = (x, y)) := by intro ⟨h_rel, _⟩; contradiction
      rw [if_neg h1]
      rcases h with ⟨rfl, rfl⟩
      exact hg
    · cases hs a b with
      | inl hr =>
        left
        have h_pair : ¬((a, b) = (x, y)) := by intro heq; cases heq; exact h ⟨rfl, rfl⟩
        have h1 : ¬(false = false ∧ (a, b) = (x, y)) := by intro ⟨_, heq⟩; exact h_pair heq
        rw [if_neg h1]
        exact hr
      | inr hs_val =>
        right
        have h1 : ¬(true = false ∧ (a, b) = (x, y)) := by intro ⟨h_rel, _⟩; contradiction
        rw [if_neg h1]
        exact hs_val
  | true =>
    by_cases h : a = x ∧ b = y
    · left
      have h1 : ¬(false = true ∧ (a, b) = (x, y)) := by intro ⟨h_rel, _⟩; contradiction
      rw [if_neg h1]
      rcases h with ⟨rfl, rfl⟩
      exact hg
    · cases hs a b with
      | inl hr =>
        left
        have h1 : ¬(false = true ∧ (a, b) = (x, y)) := by intro ⟨h_rel, _⟩; contradiction
        rw [if_neg h1]
        exact hr
      | inr hs_val =>
        right
        have h_pair : ¬((a, b) = (x, y)) := by intro heq; cases heq; exact h ⟨rfl, rfl⟩
        have h1 : ¬(true = true ∧ (a, b) = (x, y)) := by intro ⟨_, heq⟩; exact h_pair heq
        rw [if_neg h1]
        exact hs_val

/-- Guarded additions: step relation restricted to additions alone. -/
inductive StepG_Add : NDSt → NDSt → Prop
  | addTerm (s : NDSt) (t : Nat) (ht : t ∉ s.T) :
      StepG_Add s (addTerm s t)
  | addAssertion (s : NDSt) (q : Rel) (x y : Nat) (hx : x ∈ s.T) (hy : y ∈ s.T)
      (hg : s.M (!q) (x, y) = 0) :
      StepG_Add s (addAssertion s q x y)

inductive ReachG_Add : NDSt → NDSt → Nat → Prop
  | refl (s : NDSt) : ReachG_Add s s 0
  | step {s t u : NDSt} {n : Nat} (h1 : ReachG_Add s t n) (h2 : StepG_Add t u) : ReachG_Add s u (n + 1)

/-- Additions alone preserve disjoint support from the empty beginning. -/
theorem reach_add_preserves_disjoint {s : NDSt} {n : Nat}
    (h : ReachG_Add empty s n) : DisjointSupport s := by
  induction h with
  | refl => exact empty_disjoint
  | step _ h2 ih =>
    cases h2 with
    | addTerm u ht => exact addTerm_disjoint _ u ih
    | addAssertion q x y _ _ hg => exact addAssertion_disjoint _ q x y hg ih

/-! ## Target 3: Overlapping Support and Identification Bypass -/

/-- An overlapping state asserts both relations on at least one pair. -/
def Overlapping (s : NDSt) : Prop :=
  ∃ x y, s.M false (x, y) > 0 ∧ s.M true (x, y) > 0

theorem overlapping_not_disjoint {s : NDSt} (h : Overlapping s) : ¬ DisjointSupport s := by
  intro hd
  rcases h with ⟨x, y, hr, hs⟩
  cases hd x y with
  | inl h0 => rw [h0] at hr; contradiction
  | inr h0 => rw [h0] at hs; contradiction

/-- Overlapping states are unreachable by additions alone. -/
theorem overlapping_unreachable_by_additions {s : NDSt} {n : Nat}
    (h_reach : ReachG_Add empty s n) (h_ov : Overlapping s) : False := by
  have hd := reach_add_preserves_disjoint h_reach
  exact overlapping_not_disjoint h_ov hd

/-- Identification bypass witness state before merge:
    terms {0, 1}, r on (1, 1), s on (0, 0).
    Has disjoint support. -/
def s_pre : NDSt :=
  ⟨[0, 1], fun q p =>
    if q = false ∧ p = (1, 1) then 1
    else if q = true ∧ p = (0, 0) then 1
    else 0⟩

theorem s_pre_disjoint : DisjointSupport s_pre := by
  intro x y
  dsimp [s_pre, DisjointSupport]
  by_cases hx : x = 1
  · subst hx
    by_cases hy : y = 1
    · subst hy
      right
      rfl
    · left
      split
      · rename_i h
        cases h.2
        contradiction
      · rfl
  · left
    split
    · rename_i h
      cases h.2
      contradiction
    · rfl

/-- The state after identifying term 0 and term 1 has overlapping assertions on (0, 0). -/
def s_post : NDSt := identify s_pre 0 1

theorem s_post_overlapping : Overlapping s_post := by
  refine ⟨0, 0, ?_, ?_⟩
  · decide
  · decide

/-- Identification step is valid under StepG. -/
theorem step_identify_valid :
    StepG s_pre s_post := by
  apply StepG.identify s_pre 0 1
  · decide
  · decide
  · decide

/-- The identification bypass theorem:
    Identification can transition from a disjoint support state to an overlapping state,
    bypassing the addition cross-guard. -/
theorem identification_bypasses_guard :
    DisjointSupport s_pre ∧ StepG s_pre s_post ∧ Overlapping s_post := by
  exact ⟨s_pre_disjoint, step_identify_valid, s_post_overlapping⟩

#print axioms StepG.toStep9
#print axioms ReachG.toReach9
#print axioms blocked_pair_cannot_add
#print axioms s_witness_r_asserted
#print axioms s_witness_blocks_s
#print axioms empty_disjoint
#print axioms addTerm_disjoint
#print axioms addAssertion_disjoint
#print axioms reach_add_preserves_disjoint
#print axioms overlapping_not_disjoint
#print axioms overlapping_unreachable_by_additions
#print axioms s_pre_disjoint
#print axioms s_post_overlapping
#print axioms step_identify_valid
#print axioms identification_bypasses_guard

end Derivation02


```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation/evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation/evidence.py`
- sha256: `43256069c154f65ff99b9ca1674f61fe3d55b2837369d2a6a6b916c32c349d24`
- words: 924

```python
"""Deterministic evidence generator for Problem 02 (relation-cross-guard).

Generates evidence files and verifies byte-identical reproduction under --check.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections.abc import Sequence
from itertools import combinations_with_replacement
from pathlib import Path
from typing import Any

# Ensure derivation package and repo code are importable
_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from cost import (  # noqa: E402 - standalone path bootstrap above
    minimum_changes,
    minimum_peak_terms,
    shortest_construction,
)
from model import (  # noqa: E402 - standalone path bootstrap above
    DState,
    GuardedExploration,
    canonical,
    compare_with_ninth,
    count_disjoint_results,
    empty,
    explore,
    witness_blocked_pair,
    witness_identification_bypass,
    witness_two_term_bypass,
)

EVIDENCE_DIR = _HERE / "evidence"


def sha256_text(text: str) -> str:
    """Compute hex SHA-256 digest of utf-8 text."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def generate_run_evidence(exp: GuardedExploration) -> dict[str, Any]:
    """Generate summary data for guarded exploration."""
    return {
        "bound_terms": exp.bound_terms,
        "bound_assertions": exp.bound_assertions,
        "rounds": exp.rounds,
        "total_results": exp.total_results,
        "last_new_round": exp.last_new_round,
        "new_per_round": exp.new_per_round,
        "attempts_per_round": exp.attempts_per_round,
        "blocked_attempts_per_round": exp.blocked_attempts_per_round,
        "frontier_count": len(exp.frontier),
    }


def generate_frontier_evidence(exp: GuardedExploration) -> list[dict[str, str]]:
    """Generate exact frontier record of exits beyond declared bounds."""
    out: list[dict[str, str]] = []
    for exit_item in exp.frontier:
        out.append(
            {
                "source_state": exit_item.state.key(),
                "change": exit_item.change.written(exit_item.state),
                "reason": exit_item.reason,
            }
        )
    return out


def generate_witnesses_evidence() -> dict[str, Any]:
    """Generate concrete witness data for blocked addition and identification bypasses."""
    s_blocked, c_blocked = witness_blocked_pair()
    p1 = witness_identification_bypass()
    p2 = witness_two_term_bypass()

    return {
        "blocked_pair": {
            "state": s_blocked.key(),
            "change": c_blocked.written(s_blocked),
            "rel": c_blocked.rel,
            "x": c_blocked.x,
            "y": c_blocked.y,
        },
        "one_term_bypass": {
            "target": p1[-1][1].key(),
            "steps": len(p1),
            "sequence": [
                {"step": i + 1, "change": c.written(s), "result": next_s.key()}
                for i, ((c, next_s), s) in enumerate(
                    zip(p1, [canonical(empty())] + [x[1] for x in p1[:-1]])
                )
            ],
        },
        "two_term_bypass": {
            "target": p2[-1][1].key(),
            "steps": len(p2),
            "sequence": [
                {"step": i + 1, "change": c.written(s), "result": next_s.key()}
                for i, ((c, next_s), s) in enumerate(
                    zip(p2, [canonical(empty())] + [x[1] for x in p2[:-1]])
                )
            ],
        },
    }


def generate_differential_checks() -> dict[str, Any]:
    """Run differential comparisons between independent models."""
    cmp_ninth = compare_with_ninth(bound_terms=3, bound_assertions=3, rounds=6)

    # Differential check 1: Round 3 divergence
    r3_ninth_diff = cmp_ninth["diff_per_round"][3]  # type: ignore[index]
    r3_check_pass = r3_ninth_diff == ["1::0-0*1|0-0*1"]

    # Differential check 2: Pure additions vs full changes at round 5
    exp_all = explore(bound_terms=3, bound_assertions=3, rounds=5, additions_only=False)
    exp_add = explore(bound_terms=3, bound_assertions=3, rounds=5, additions_only=True)
    round5_divergence = sorted(
        s.key() for s in (set(exp_all.results_at_round(5)) - set(exp_add.results_at_round(5)))
    )
    r5_check_pass = round5_divergence == ["1::0-0*1|0-0*1"]

    # Differential check 3: 2-term target reachability with n<=2 vs n<=3
    target_2term = canonical(DState.of(2, ((0, 1),), ((0, 1),)))
    exp_n2 = explore(bound_terms=2, bound_assertions=4, rounds=8)
    exp_n3 = explore(bound_terms=3, bound_assertions=4, rounds=8)
    n2_reachable = target_2term in exp_n2.depth
    n3_reachable = target_2term in exp_n3.depth
    term_inflation_pass = (not n2_reachable) and n3_reachable

    return {
        "cmp_ninth": cmp_ninth,
        "round3_divergence": r3_ninth_diff,
        "round3_check_pass": r3_check_pass,
        "round5_additions_vs_all_divergence": round5_divergence,
        "round5_check_pass": r5_check_pass,
        "two_term_target_reachable_n2": n2_reachable,
        "two_term_target_reachable_n3": n3_reachable,
        "term_inflation_check_pass": term_inflation_pass,
    }


def generate_cost_checks() -> dict[str, Any]:
    """Compare exact formulas and paths with a separately enumerated finite census."""
    targets: set[DState] = set()
    for n in range(3):
        for m in range(5):
            for slots in combinations_with_replacement(range(2 * n * n), m):
                values = [0] * (2 * n * n)
                for slot in slots:
                    values[slot] += 1
                targets.add(canonical(DState(n, tuple(values[: n * n]), tuple(values[n * n :]))))
    exp = explore(bound_terms=2, bound_assertions=4, rounds=10)
    predicted = {state for state in targets if minimum_peak_terms(state) <= 2}
    if set(exp.depth) != predicted or any(
        exp.depth[state] != minimum_changes(state) for state in predicted
    ):
        raise ValueError("cost or term-cap prediction disagrees with bounded exploration")
    for target in sorted(targets, key=lambda state: state.key()):
        trace = shortest_construction(target)
        final = trace[-1][1] if trace else empty()
        if (
            canonical(final) != target
            or len(trace) != minimum_changes(target)
            or max([0, *(state.n for _, state in trace)]) != minimum_peak_terms(target)
        ):
            raise ValueError("constructed path disagrees with target, cost or peak")
    return {
        "term_bound": 2,
        "assertion_bound": 4,
        "rounds": 10,
        "canonical_targets": len(targets),
        "reachable_within_term_bound": len(exp.depth),
        "all_depths_and_constructions_match": True,
        "scope": "Bounded computational checks only; the general statements have written proofs, not new Lean theorems.",
    }


def build_all_artifacts(target_dir: Path) -> dict[str, str]:
    """Compute and serialize all evidence artifacts to dict of filename -> json text."""
    exp = explore(bound_terms=3, bound_assertions=3, rounds=6)

    run_data = generate_run_evidence(exp)
    frontier_data = generate_frontier_evidence(exp)
    witness_data = generate_witnesses_evidence()
    diff_data = generate_differential_checks()
    disjoint_counts = count_disjoint_results(bound_terms=3, bound_assertions=3)
    formal_status = {
        "lean_source_sha256": hashlib.sha256((_HERE / "Derivation.lean").read_bytes()).hexdigest(),
        "compiler_executed_by_this_writer": False,
        "general_cost_and_peak_formalized": False,
        "python_lean_transport_proved": False,
        "retained_static_annotation": "lean_axioms.txt",
        "scope": "The retained annotation was hardcoded by the historical writer. It is excluded from the current computational manifest and is not a compiler attestation. Capture actual compiler output independently.",
    }

    artifacts: dict[str, str] = {
        "run.json": json.dumps(run_data, indent=2, sort_keys=True) + "\n",
        "frontier.json": json.dumps(frontier_data, indent=2, sort_keys=True) + "\n",
        "witnesses.json": json.dumps(witness_data, indent=2, sort_keys=True) + "\n",
        "differential.json": json.dumps(diff_data, indent=2, sort_keys=True) + "\n",
        "disjoint_counts.json": json.dumps(disjoint_counts, indent=2, sort_keys=True) + "\n",
        "formal_status.json": json.dumps(formal_status, indent=2, sort_keys=True) + "\n",
        "cost_checks.json": json.dumps(generate_cost_checks(), indent=2, sort_keys=True) + "\n",
    }

    # Manifest
    manifest_lines = []
    for name in sorted(artifacts.keys()):
        digest = sha256_text(artifacts[name])
        manifest_lines.append(f"{digest}  {name}\n")
    artifacts["MANIFEST.sha256"] = "".join(manifest_lines)

    return artifacts


def write_evidence(out_dir: Path) -> None:
    """Generate and write all evidence artifacts to out_dir."""
    out_dir.mkdir(parents=True, exist_ok=True)
    artifacts = build_all_artifacts(out_dir)
    for name, content in artifacts.items():
        (out_dir / name).write_bytes(content.encode("utf-8"))


def check_evidence(out_dir: Path) -> bool:
    """Verify that existing evidence directory matches regenerated artifacts byte-for-byte."""
    if not out_dir.exists():
        return False
    artifacts = build_all_artifacts(out_dir)
    for name, expected in artifacts.items():
        file_path = out_dir / name
        if not file_path.exists():
            return False
        if file_path.read_bytes() != expected.encode("utf-8"):
            return False
    return True


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entry point for evidence generation and checking."""
    parser = argparse.ArgumentParser(description="Evidence generator for Problem 02")
    parser.add_argument("--out", type=Path, default=EVIDENCE_DIR, help="Output evidence directory")
    parser.add_argument(
        "--check", action="store_true", help="Verify byte-identical match with existing evidence"
    )
    args = parser.parse_args(argv)

    if args.check:
        if not check_evidence(args.out):
            print(f"Evidence check FAILED: directory {args.out} differs or is missing.")
            return 1
        print(f"Evidence check PASSED: all artifacts in {args.out} match byte-for-byte.")
        return 0

    write_evidence(args.out)
    print(f"Evidence successfully written to {args.out}.")
    return 0


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation/model.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation/model.py`
- sha256: `aa8858edebcabc514479e4d9600a7c4406a3def0551ce0a4fc0ef4fe9d3de4cf`
- words: 1395

```python
"""Typed model of Problem 02: two-relation state exploration with cross-relation guard.

Seed modification:
    Adding `xry` is a change only if `xsy` is not asserted, and adding `xsy`
    is a change only if `xry` is not asserted.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final

# Ensure repository code/ directory is available for base primitives.
_REPO_ROOT = Path(__file__).resolve().parents[4]
_CODE_DIR = _REPO_ROOT / "code"
if str(_CODE_DIR) not in sys.path:
    sys.path.insert(0, str(_CODE_DIR))

from eighth.changes import Change, Kind  # noqa: E402 - standalone path bootstrap above
from eighth.changes import perform as perform_base  # noqa: E402 - standalone path bootstrap above
from ninth.changes import changes as ninth_changes  # noqa: E402 - standalone path bootstrap above
from ninth.state import (  # noqa: E402 - standalone path bootstrap above
    DState,
    canonical,
    empty,
    same,
)

__all__ = [
    "RELATIONS",
    "Change",
    "DState",
    "Exit",
    "GuardedExploration",
    "Kind",
    "attempt_change",
    "can_add_assertion",
    "canonical",
    "compare_with_ninth",
    "count_disjoint_results",
    "empty",
    "explore",
    "guarded_additions",
    "guarded_changes",
    "is_cross_guarded",
    "is_disjoint_support",
    "is_guarded_change",
    "other_relation",
    "perform",
    "same",
    "witness_blocked_pair",
    "witness_identification_bypass",
    "witness_two_term_bypass",
]

RELATIONS: Final[tuple[str, str]] = ("r", "s")


def other_relation(rel: str) -> str:
    """Return the complementary relation: r -> s, s -> r."""
    if rel == "r":
        return "s"
    if rel == "s":
        return "r"
    raise ValueError(f"Unknown relation: {rel}")


def is_cross_guarded(state: DState, rel: str, x: int, y: int) -> bool:
    """Check whether adding rel(x, y) is guarded by the presence of other_rel(x, y)."""
    other = other_relation(rel)
    return state.has(other, x, y)


def can_add_assertion(state: DState, rel: str, x: int, y: int) -> bool:
    """Check if assertion of rel on ordered pair (x, y) is an admitted change."""
    if not (0 <= x < state.n and 0 <= y < state.n):
        return False
    return not is_cross_guarded(state, rel, x, y)


def is_guarded_change(state: DState, change: Change) -> bool:
    """Test whether change is an admitted change on state under the guarded seed."""
    if change.kind is Kind.ADD_TERM:
        return True
    if change.kind is Kind.IDENTIFY:
        return 0 <= change.x < change.y < state.n
    if change.kind is Kind.REMOVE:
        return (
            0 <= change.x < state.n
            and 0 <= change.y < state.n
            and state.has(change.rel, change.x, change.y)
        )
    if change.kind is Kind.ADD_ASSERTION:
        return can_add_assertion(state, change.rel, change.x, change.y)
    return False


def guarded_changes(state: DState) -> tuple[Change, ...]:
    """Every admitted change of the guarded seed on state, fewest additions first."""
    n = state.n
    if n == 0:
        return (Change(Kind.ADD_TERM),)

    out: list[Change] = []
    # 0 additions: identifications
    for x in range(n):
        for y in range(x + 1, n):
            out.append(Change(Kind.IDENTIFY, "", x, y))

    # 0 additions: removals in r then in s
    for rel in RELATIONS:
        for x, y in state.part(rel).pairs:
            out.append(Change(Kind.REMOVE, rel, x, y))

    # 1 term addition
    out.append(Change(Kind.ADD_TERM))

    # 1 assertion addition: in r then in s, respecting cross guard
    for rel in RELATIONS:
        other = other_relation(rel)
        for x in range(n):
            for y in range(n):
                if not state.has(other, x, y):
                    out.append(Change(Kind.ADD_ASSERTION, rel, x, y))

    return tuple(out)


def guarded_additions(state: DState) -> tuple[Change, ...]:
    """Return only addition changes admitted under the cross guard."""
    return tuple(c for c in guarded_changes(state) if c.kind in (Kind.ADD_TERM, Kind.ADD_ASSERTION))


def perform(state: DState, change: Change) -> DState:
    """Apply an admitted change to state. Raises ValueError if not admitted."""
    if not is_guarded_change(state, change):
        raise ValueError(f"Change {change} is not admitted on state {state}")
    return perform_base(state, change)


def is_disjoint_support(state: DState) -> bool:
    """Check whether r and s have disjoint asserted pairs (no pair asserted in both)."""
    n = state.n
    for x in range(n):
        for y in range(n):
            if state.has("r", x, y) and state.has("s", x, y):
                return False
    return True


@dataclass(frozen=True)
class Exit:
    """A change attempt that leaves the finite exploration bound."""

    state: DState
    change: Change
    reason: str


@dataclass
class GuardedExploration:
    """Exploration state and statistics for guarded relation exploration."""

    start: DState
    bound_terms: int
    bound_assertions: int
    rounds: int
    depth: dict[DState, int]
    new_per_round: list[int]
    attempts_per_round: list[int]
    blocked_attempts_per_round: list[int]
    frontier: list[Exit] = field(default_factory=list)
    shortest_paths: dict[DState, tuple[Change, ...]] = field(default_factory=dict)

    @property
    def total_results(self) -> int:
        """Total distinct results discovered within declared bounds."""
        return len(self.depth)

    @property
    def last_new_round(self) -> int:
        """Last round that produced a new result."""
        return max((r for r, count in enumerate(self.new_per_round) if count > 0), default=0)

    def results_at_round(self, round_idx: int) -> list[DState]:
        """Return results first reached in round_idx."""
        return sorted(
            [s for s, r in self.depth.items() if r == round_idx], key=lambda s: (s.n, s.m, s.r, s.s)
        )


def attempt_change(
    state: DState, change: Change, bound_terms: int, bound_assertions: int
) -> tuple[DState | None, bool, str]:
    """Attempt change on state within declared bounds."""
    out = perform(state, change)
    if out.n > bound_terms:
        return None, True, "terms_bound_exceeded"
    if out.m > bound_assertions:
        return None, True, "assertions_bound_exceeded"
    return canonical(out), False, "ok"


def explore(
    start: DState | None = None,
    bound_terms: int = 3,
    bound_assertions: int = 3,
    rounds: int = 6,
    additions_only: bool = False,
) -> GuardedExploration:
    """Breadth-first exploration under cross-relation guard."""
    if start is None:
        start = empty()
    root = canonical(start)

    depth: dict[DState, int] = {root: 0}
    shortest_paths: dict[DState, tuple[Change, ...]] = {root: ()}
    wave: list[DState] = [root]

    new_per_round: list[int] = [1]
    attempts_per_round: list[int] = [0]
    blocked_attempts_per_round: list[int] = [0]
    frontier: list[Exit] = []

    for _ in range(1, rounds + 1):
        nxt_wave: list[DState] = []
        attempts_this_round = 0
        blocked_this_round = 0

        for s in wave:
            # Count potential additions that were blocked by cross guard
            for rel in RELATIONS:
                other = other_relation(rel)
                for x in range(s.n):
                    for y in range(s.n):
                        if s.has(other, x, y):
                            blocked_this_round += 1

            changes_fn = guarded_additions if additions_only else guarded_changes
            for c in changes_fn(s):
                attempts_this_round += 1
                out, beyond, reason = attempt_change(s, c, bound_terms, bound_assertions)
                if beyond:
                    frontier.append(Exit(s, c, reason))
                elif out is not None and out not in depth:
                    depth[out] = len(new_per_round)
                    shortest_paths[out] = shortest_paths[s] + (c,)
                    nxt_wave.append(out)

        new_per_round.append(len(nxt_wave))
        attempts_per_round.append(attempts_this_round)
        blocked_attempts_per_round.append(blocked_this_round)
        wave = nxt_wave

    return GuardedExploration(
        start=root,
        bound_terms=bound_terms,
        bound_assertions=bound_assertions,
        rounds=rounds,
        depth=depth,
        new_per_round=new_per_round,
        attempts_per_round=attempts_per_round,
        blocked_attempts_per_round=blocked_attempts_per_round,
        frontier=frontier,
        shortest_paths=shortest_paths,
    )


def count_disjoint_results(bound_terms: int, bound_assertions: int) -> dict[str, int]:
    """Exact enumeration of canonical results whose assertion supports are disjoint."""
    counts: dict[str, int] = {}
    # Build results using BFS with guarded changes
    exp = explore(
        start=empty(),
        bound_terms=bound_terms,
        bound_assertions=bound_assertions,
        rounds=bound_terms + bound_assertions + 2,
    )
    for state in exp.depth:
        if is_disjoint_support(state):
            key = f"{state.n}/{state.m}"
            counts[key] = counts.get(key, 0) + 1
    return counts


def compare_with_ninth(
    bound_terms: int = 3, bound_assertions: int = 3, rounds: int = 5
) -> dict[str, object]:
    """Compare round-by-round reachability between ninth and guarded systems."""
    root = canonical(empty())

    # Ninth waves
    seen_9: set[DState] = {root}
    curr_9: set[DState] = {root}
    waves_9: list[set[DState]] = [set(curr_9)]

    # Guarded waves
    seen_g: set[DState] = {root}
    curr_g: set[DState] = {root}
    waves_g: list[set[DState]] = [set(curr_g)]

    for _ in range(rounds):
        nxt_9: set[DState] = set()
        for s in curr_9:
            for c in ninth_changes(s):
                out = perform_base(s, c)
                if out.n <= bound_terms and out.m <= bound_assertions:
                    nxt_9.add(canonical(out))
        new_9 = nxt_9 - seen_9
        seen_9 |= new_9
        curr_9 = new_9
        waves_9.append(set(curr_9))

        nxt_g: set[DState] = set()
        for s in curr_g:
            for c in guarded_changes(s):
                out = perform_base(s, c)
                if out.n <= bound_terms and out.m <= bound_assertions:
                    nxt_g.add(canonical(out))
        new_g = nxt_g - seen_g
        seen_g |= new_g
        curr_g = new_g
        waves_g.append(set(curr_g))

    ninth_new = [len(w) for w in waves_9]
    guarded_new = [len(w) for w in waves_g]

    # Differences per round
    diff_per_round: list[list[str]] = []
    for r in range(len(waves_9)):
        unreached_by_guarded = sorted(s.key() for s in (waves_9[r] - waves_g[r]))
        diff_per_round.append(unreached_by_guarded)

    return {
        "ninth_new_per_round": ninth_new,
        "guarded_new_per_round": guarded_new,
        "diff_per_round": diff_per_round,
        "falsifier_satisfied": ninth_new == guarded_new,
    }


def witness_blocked_pair() -> tuple[DState, Change]:
    """Construct a concrete state and change that is blocked by the cross guard."""
    one_term = DState.of(1, ((0, 0),), ())
    blocked_change = Change(Kind.ADD_ASSERTION, "s", 0, 0)
    assert not is_guarded_change(one_term, blocked_change)
    return one_term, blocked_change


def witness_identification_bypass() -> list[tuple[Change, DState]]:
    """Produce the shortest sequence reaching 1::0-0*1|0-0*1 in 5 steps via identification."""
    s0 = canonical(empty())
    c1 = Change(Kind.ADD_TERM)
    s1 = canonical(perform(s0, c1))
    c2 = Change(Kind.ADD_TERM)
    s2 = canonical(perform(s1, c2))
    c3 = Change(Kind.ADD_ASSERTION, "r", 1, 1)
    s3 = canonical(perform(s2, c3))
    c4 = Change(Kind.ADD_ASSERTION, "s", 0, 0)
    s4 = canonical(perform(s3, c4))
    c5 = Change(Kind.IDENTIFY, "", 0, 1)
    s5 = canonical(perform(s4, c5))

    target = canonical(DState.of(1, ((0, 0),), ((0, 0),)))
    assert s5 == target
    return [(c1, s1), (c2, s2), (c3, s3), (c4, s4), (c5, s5)]


def witness_two_term_bypass() -> list[tuple[Change, DState]]:
    """Produce the 6-step sequence reaching 2::0-1*1|0-1*1 requiring 3 terms."""
    s0 = canonical(empty())
    c1 = Change(Kind.ADD_TERM)
    s1 = canonical(perform(s0, c1))
    c2 = Change(Kind.ADD_TERM)
    s2 = canonical(perform(s1, c2))
    c3 = Change(Kind.ADD_TERM)
    s3 = canonical(perform(s2, c3))
    c4 = Change(Kind.ADD_ASSERTION, "r", 2, 1)
    s4 = canonical(perform(s3, c4))
    c5 = Change(Kind.ADD_ASSERTION, "s", 0, 1)
    s5 = canonical(perform(s4, c5))
    c6 = Change(Kind.IDENTIFY, "", 0, 2)
    s6 = canonical(perform(s5, c6))

    target = canonical(DState.of(2, ((0, 1),), ((0, 1),)))
    assert s6 == target
    return [(c1, s1), (c2, s2), (c3, s3), (c4, s4), (c5, s5), (c6, s6)]

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/02-relation-cross-guard/derivation/test_derivation.py`
- sha256: `fcaf5f22c26c57d496af2cd57b8d8772a0e5f932d5ffe86d0713a896cc11f4ec`
- words: 1346

```python
"""Comprehensive test suite for Problem 02 derivation.

Covers:
- Guarded steps (r guarded by s, s guarded by r)
- Blocked pair witnesses
- Identification bypass (1-term in 5 steps, 2-term in 6 steps via term inflation)
- Disjoint support invariant under additions
- Comparison with ninth derivation and falsifier failure
- Evidence generator and byte-identical check
"""

from __future__ import annotations

import json
import random
import runpy
import sys
from itertools import combinations_with_replacement
from pathlib import Path

import pytest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import evidence  # noqa: E402 - standalone path bootstrap above
import model  # noqa: E402 - standalone path bootstrap above
from eighth.changes import Change, Kind  # noqa: E402 - standalone path bootstrap above


@pytest.mark.parametrize("x,y", [(-1, 0), (0, -1), (1, 0), (0, 1), (9, 9)])
def test_malformed_removal_is_not_admitted(x: int, y: int) -> None:
    state = model.DState.of(1, ((0, 0),))
    change = Change(Kind.REMOVE, "r", x, y)
    assert not model.is_guarded_change(state, change)
    with pytest.raises(ValueError, match="not admitted"):
        model.perform(state, change)


def _check_constructed_path(target: model.DState) -> None:
    from cost import minimum_changes, minimum_peak_terms, shortest_construction

    trace = shortest_construction(target)
    state = model.empty()
    for change, result in trace:
        assert model.is_guarded_change(state, change)
        assert change.kind is not Kind.REMOVE
        assert model.perform(state, change) == result
        assert result.m <= target.m
        state = result
    assert model.canonical(state) == model.canonical(target)
    assert len(trace) == minimum_changes(target)
    assert max([0, *(state.n for _, state in trace)]) == minimum_peak_terms(target)


@pytest.mark.parametrize("max_n,max_m,rounds", [(3, 2, 8), (2, 4, 10)])
def test_cost_and_term_cap_against_independent_bfs(max_n: int, max_m: int, rounds: int) -> None:
    from cost import minimum_changes, minimum_peak_terms

    targets = set()
    for n in range(max_n + 1):
        for m in range(max_m + 1):
            for slots in combinations_with_replacement(range(2 * n * n), m):
                values = [0] * (2 * n * n)
                for slot in slots:
                    values[slot] += 1
                target = model.DState(n, tuple(values[: n * n]), tuple(values[n * n :]))
                targets.add(model.canonical(target))
    exploration = model.explore(bound_terms=max_n, bound_assertions=max_m, rounds=rounds)
    predicted = {target for target in targets if minimum_peak_terms(target) <= max_n}
    assert set(exploration.depth) == predicted
    assert all(exploration.depth[target] == minimum_changes(target) for target in predicted)
    for target in targets:
        _check_constructed_path(target)


def test_seeded_multiplicities_loops_and_relabeling() -> None:
    generator = random.Random(20261019)
    for _ in range(100):
        n = generator.randrange(6)
        values = [0] * (2 * n * n)
        if n:
            for _ in range(generator.randrange(13)):
                values[generator.randrange(len(values))] += 1
        _check_constructed_path(model.DState(n, tuple(values[: n * n]), tuple(values[n * n :])))


@pytest.mark.parametrize(
    "pairs,expected_meeting",
    [
        ([(0, 0), (1, 1), (2, 2)], 3),
        ([(0, 1), (1, 2), (2, 0)], 2),
        ([(0, 1), (1, 2), (0, 2)], 2),
    ],
)
def test_multiple_identifications_are_needed(
    pairs: list[tuple[int, int]], expected_meeting: int
) -> None:
    from cost import minimum_changes, minimum_meeting_terms, minimum_peak_terms

    target = model.DState.of(3, pairs, pairs)
    assert len(minimum_meeting_terms(target)) == expected_meeting
    assert minimum_changes(target) == 3 + 2 * len(pairs) + 2 * expected_meeting
    assert minimum_peak_terms(target) == 4
    _check_constructed_path(target)


def test_overlap_can_fit_target_term_count_and_spare_can_have_assertions() -> None:
    from cost import minimum_peak_terms

    target = model.DState.of(2, [(0, 0)], [(0, 0)])
    assert minimum_peak_terms(target) == 2
    _check_constructed_path(target)
    target = model.DState.of(3, [(1, 1), (0, 1), (2, 0)], [(1, 1), (1, 0), (0, 0)])
    assert minimum_peak_terms(target) == 3
    _check_constructed_path(target)


@pytest.mark.parametrize(
    "target",
    [
        model.DState.of(1, (), names=(0, 0)),
        model.DState(True, (0,), (0,)),
        model.DState(1, (True,), (0,)),
        model.DState(1, (0.5,), (0,)),
    ],
)
def test_cost_rejects_states_outside_the_written_theorem(target: model.DState) -> None:
    from cost import (
        minimum_changes,
        minimum_meeting_terms,
        minimum_peak_terms,
        shared_pairs,
        shortest_construction,
    )

    for operation in (
        minimum_changes,
        minimum_meeting_terms,
        minimum_peak_terms,
        shared_pairs,
        shortest_construction,
    ):
        with pytest.raises(ValueError, match="unnamed|natural integers"):
            operation(target)


def test_other_relation() -> None:
    assert model.other_relation("r") == "s"
    assert model.other_relation("s") == "r"
    with pytest.raises(ValueError, match="Unknown relation"):
        model.other_relation("t")


def test_cross_guard_semantics() -> None:
    # Empty state has no terms, only add_term is admitted
    s0 = model.empty()
    assert model.is_guarded_change(s0, Change(Kind.ADD_TERM))
    assert not model.is_guarded_change(s0, Change(Kind.ADD_ASSERTION, "r", 0, 0))

    # 1 term, no assertions
    s1 = model.canonical(model.perform(s0, Change(Kind.ADD_TERM)))
    assert model.is_guarded_change(s1, Change(Kind.ADD_ASSERTION, "r", 0, 0))
    assert model.is_guarded_change(s1, Change(Kind.ADD_ASSERTION, "s", 0, 0))

    # Add 0r0
    s_r = model.canonical(model.perform(s1, Change(Kind.ADD_ASSERTION, "r", 0, 0)))
    assert s_r.has("r", 0, 0)
    assert not s_r.has("s", 0, 0)

    # Now 0s0 is guarded (blocked)
    assert model.is_cross_guarded(s_r, "s", 0, 0)
    assert not model.can_add_assertion(s_r, "s", 0, 0)
    assert not model.is_guarded_change(s_r, Change(Kind.ADD_ASSERTION, "s", 0, 0))

    # But adding 0r0 again is admitted (multiplicity rises)
    assert not model.is_cross_guarded(s_r, "r", 0, 0)
    assert model.can_add_assertion(s_r, "r", 0, 0)
    assert model.is_guarded_change(s_r, Change(Kind.ADD_ASSERTION, "r", 0, 0))

    # Performing blocked change raises ValueError
    with pytest.raises(ValueError, match="not admitted"):
        model.perform(s_r, Change(Kind.ADD_ASSERTION, "s", 0, 0))

    # Out of bounds indices
    assert not model.can_add_assertion(s_r, "r", -1, 0)
    assert not model.can_add_assertion(s_r, "r", 0, 5)


def test_removals_and_identifications() -> None:
    s = model.DState.of(2, ((0, 1),), ((1, 0),))
    # Removals
    assert model.is_guarded_change(s, Change(Kind.REMOVE, "r", 0, 1))
    assert model.is_guarded_change(s, Change(Kind.REMOVE, "s", 1, 0))
    assert not model.is_guarded_change(s, Change(Kind.REMOVE, "r", 1, 0))

    # Identifications
    assert model.is_guarded_change(s, Change(Kind.IDENTIFY, "", 0, 1))
    assert not model.is_guarded_change(s, Change(Kind.IDENTIFY, "", 1, 0))
    assert not model.is_guarded_change(s, Change(Kind.IDENTIFY, "", 0, 2))


def test_guarded_changes_ordering() -> None:
    s = model.canonical(model.DState.of(2, ((0, 0),), ()))
    changes = model.guarded_changes(s)
    # Order: IDENTIFY first, then REMOVE, then ADD_TERM, then ADD_ASSERTION
    kinds = [c.kind for c in changes]
    assert Kind.IDENTIFY in kinds
    assert Kind.REMOVE in kinds
    assert Kind.ADD_TERM in kinds
    assert Kind.ADD_ASSERTION in kinds

    # Ensure guarded additions are subset
    additions = model.guarded_additions(s)
    for c in additions:
        assert c.kind in (Kind.ADD_TERM, Kind.ADD_ASSERTION)


def test_witness_blocked_pair() -> None:
    state, change = model.witness_blocked_pair()
    assert state.has("r", 0, 0)
    assert change.rel == "s" and change.x == 0 and change.y == 0
    assert not model.is_guarded_change(state, change)


def test_one_term_identification_bypass() -> None:
    steps = model.witness_identification_bypass()
    assert len(steps) == 5
    target = model.canonical(model.DState.of(1, ((0, 0),), ((0, 0),)))
    assert steps[-1][1] == target

    # Verify each intermediate transition
    curr = model.canonical(model.empty())
    for change, nxt in steps:
        assert model.is_guarded_change(curr, change)
        res = model.canonical(model.perform(curr, change))
        assert res == nxt
        curr = res


def test_two_term_identification_bypass() -> None:
    steps = model.witness_two_term_bypass()
    assert len(steps) == 6
    target = model.canonical(model.DState.of(2, ((0, 1),), ((0, 1),)))
    assert steps[-1][1] == target

    # Intermediate state at step 5 has 3 terms
    assert steps[4][1].n == 3

    # Verification within n<=2 bound vs n<=3 bound
    exp_n2 = model.explore(bound_terms=2, bound_assertions=4, rounds=8)
    exp_n3 = model.explore(bound_terms=3, bound_assertions=4, rounds=8)
    assert target not in exp_n2.depth
    assert target in exp_n3.depth
    assert exp_n3.depth[target] == 6


def test_disjoint_support_invariant() -> None:
    # Under additions alone, support is always disjoint
    exp_add = model.explore(bound_terms=3, bound_assertions=3, rounds=6, additions_only=True)
    for s in exp_add.depth:
        assert model.is_disjoint_support(s)

    # Target 1::0-0*1|0-0*1 violates disjoint support
    target = model.canonical(model.DState.of(1, ((0, 0),), ((0, 0),)))
    assert not model.is_disjoint_support(target)
    assert target not in exp_add.depth

    # Count disjoint results
    counts = model.count_disjoint_results(bound_terms=3, bound_assertions=3)
    assert isinstance(counts, dict)
    assert len(counts) > 0


def test_comparison_with_ninth_and_falsifier() -> None:
    cmp_res = model.compare_with_ninth(bound_terms=3, bound_assertions=3, rounds=6)
    assert not cmp_res["falsifier_satisfied"]
    ninth_new = cmp_res["ninth_new_per_round"]
    guarded_new = cmp_res["guarded_new_per_round"]
    diff = cmp_res["diff_per_round"]

    assert isinstance(ninth_new, list)
    assert isinstance(guarded_new, list)
    assert isinstance(diff, list)

    # Differ at round 3
    assert ninth_new[3] == 8
    assert guarded_new[3] == 7
    assert diff[3] == ["1::0-0*1|0-0*1"]


def test_evidence_generation_and_check(tmp_path: Path) -> None:
    out_dir = tmp_path / "evidence"
    # Test generation
    evidence.write_evidence(out_dir)
    assert (out_dir / "run.json").exists()
    assert (out_dir / "frontier.json").exists()
    assert (out_dir / "witnesses.json").exists()
    assert (out_dir / "differential.json").exists()
    assert (out_dir / "disjoint_counts.json").exists()
    assert (out_dir / "MANIFEST.sha256").exists()

    # Test check passes
    assert evidence.check_evidence(out_dir)

    # Test check fails on missing file
    (out_dir / "run.json").unlink()
    assert not evidence.check_evidence(out_dir)

    # Test check fails on non-existent dir
    assert not evidence.check_evidence(tmp_path / "non_existent")

    # Test check fails on tampered content
    (out_dir / "run.json").write_text("corrupted", encoding="utf-8")
    assert not evidence.check_evidence(out_dir)


def test_evidence_main_cli(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out_dir = tmp_path / "evidence_cli"
    # Run write
    rc = evidence.main(["--out", str(out_dir)])
    assert rc == 0
    captured = capsys.readouterr()
    assert "successfully written" in captured.out

    # Run check pass
    rc_check = evidence.main(["--out", str(out_dir), "--check"])
    assert rc_check == 0
    captured_check = capsys.readouterr()
    assert "PASSED" in captured_check.out

    # Run check fail
    (out_dir / "run.json").write_text("{}", encoding="utf-8")
    rc_fail = evidence.main(["--out", str(out_dir), "--check"])
    assert rc_fail == 1
    captured_fail = capsys.readouterr()
    assert "FAILED" in captured_fail.out


def test_evidence_compares_bytes_and_does_not_fabricate_a_lean_run(tmp_path: Path) -> None:
    evidence.write_evidence(tmp_path)
    assert not (tmp_path / "lean_axioms.txt").exists()
    status = json.loads((tmp_path / "formal_status.json").read_bytes())
    assert status["compiler_executed_by_this_writer"] is False
    assert status["general_cost_and_peak_formalized"] is False
    assert status["python_lean_transport_proved"] is False
    run = tmp_path / "run.json"
    original = run.read_bytes()
    assert b"\r" not in original
    run.write_bytes(original.replace(b"\n", b"\r\n"))
    assert not evidence.check_evidence(tmp_path)
    run.write_bytes(original)
    assert evidence.check_evidence(tmp_path)


@pytest.mark.parametrize("corruption", ["cost", "peak", "path"])
def test_cost_evidence_refuses_disagreement(
    monkeypatch: pytest.MonkeyPatch, corruption: str
) -> None:
    if corruption == "cost":
        monkeypatch.setattr(evidence, "minimum_changes", lambda state: -1)
    elif corruption == "peak":
        monkeypatch.setattr(evidence, "minimum_peak_terms", lambda state: 0)
    else:
        monkeypatch.setattr(evidence, "shortest_construction", lambda state: ())
    with pytest.raises(ValueError, match="disagrees"):
        evidence.generate_cost_checks()


def test_evidence_bootstrap_when_loaded_without_its_parent_on_path() -> None:
    previous = sys.path
    try:
        sys.path = [entry for entry in previous if entry != str(_HERE)]
        namespace = runpy.run_path(
            str(_HERE / "evidence.py"), run_name="isolated_evidence_entrypoint"
        )
        assert namespace["_HERE"] == _HERE
        assert str(_HERE) in sys.path
    finally:
        sys.path = previous

```
