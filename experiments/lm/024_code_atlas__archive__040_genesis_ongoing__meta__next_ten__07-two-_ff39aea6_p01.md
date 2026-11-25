# code bundle for atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation

Part 1. Unique sources: 4.

## `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/Derivation.lean.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/Derivation.lean`
- sha256: `e9f8895aa3e384aaee292da4b731a0c120f69f35c382f28fa5975a7e07cb9ab3`
- words: 1089

```lean
/-!
# Problem 07: Two-Term Readings Formalization in Lean 4

Seed edit from Eighteenth seed:
"A reading names at most two terms and records the assertions between them.
Two results are the same if every such reading gives the same record."

This formalization establishes:
1. `LocalRecord`: The extraction of 0-, 1-, and 2-term sub-reading records.
2. `LocalEquiv`: The equivalence relation defined by agreement of local record sets.
3. Proof that `LocalEquiv` is reflexive, symmetric, and transitive.
4. Witness 1: `arb` and `bra` are distinct written states on two terms, yet locally equivalent.
5. Witness 2: Two non-isomorphic states on three terms (2 assertions vs 4 assertions)
   are locally equivalent.
6. Step non-congruence: Demonstrates that the one-step transition system does NOT descend
   to equivalence classes of `LocalEquiv`.
-/

/-- Induced assertion configuration between two ordered terms. -/
inductive EdgeConfig : Type
  | none : EdgeConfig
  | fwd  : EdgeConfig
  | bwd  : EdgeConfig
  | both : EdgeConfig
  deriving DecidableEq, Repr

/-- A local reading record of at most two terms:
- `rec0`: the 0-term reading (no terms named)
- `rec1`: a 1-term reading recording whether a self-loop is present
- `rec2`: a 2-term reading recording the induced assertions between two ordered terms
-/
inductive LocalRecord : Type
  | rec0 : LocalRecord
  | rec1 (loop : Bool) : LocalRecord
  | rec2 (cfg : EdgeConfig) : LocalRecord
  deriving DecidableEq, Repr

/-- A finite state with `n` terms (0 .. n-1) and a list of asserted pairs. -/
structure LState where
  n : Nat
  A : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Membership test for directed assertions. -/
def hasEdge (s : LState) (u v : Nat) : Bool :=
  (u, v) ∈ s.A

/-- Extract the edge configuration between two distinct terms u and v. -/
def edgeBetween (s : LState) (u v : Nat) : EdgeConfig :=
  match hasEdge s u v, hasEdge s v u with
  | true, true   => EdgeConfig.both
  | true, false  => EdgeConfig.fwd
  | false, true  => EdgeConfig.bwd
  | false, false => EdgeConfig.none

/-- The complete list of local reading records for a state. -/
def allRecords (s : LState) : List LocalRecord :=
  let r0 := [LocalRecord.rec0]
  let r1 := (List.range s.n).map (fun u => LocalRecord.rec1 (hasEdge s u u))
  let r2 := (List.range s.n).flatMap (fun u =>
    (List.range s.n).filterMap (fun v =>
      if u ≠ v then some (LocalRecord.rec2 (edgeBetween s u v)) else none
    )
  )
  r0 ++ r1 ++ r2

/-- Two results are the same if every such reading gives the same record. -/
def LocalEquiv (s1 s2 : LState) : Prop :=
  ∀ r : LocalRecord, r ∈ allRecords s1 ↔ r ∈ allRecords s2

/-! ## Equivalence relation properties -/

theorem localEquiv_refl (s : LState) : LocalEquiv s s := by
  intro r
  exact Iff.rfl

theorem localEquiv_symm {s1 s2 : LState} (h : LocalEquiv s1 s2) : LocalEquiv s2 s1 := by
  intro r
  exact (h r).symm

theorem localEquiv_trans {s1 s2 s3 : LState} (h12 : LocalEquiv s1 s2) (h23 : LocalEquiv s2 s3) :
    LocalEquiv s1 s3 := by
  intro r
  exact (h12 r).trans (h23 r)

/-- Decision helper for local equivalence of concrete finite states. -/
theorem localEquiv_decide {s1 s2 : LState}
    (h : (∀ r ∈ allRecords s1, r ∈ allRecords s2) ∧ (∀ r ∈ allRecords s2, r ∈ allRecords s1)) :
    LocalEquiv s1 s2 := by
  intro r
  constructor
  · exact fun hr => h.1 r hr
  · exact fun hr => h.2 r hr

/-! ## Witness 1: Collapsing distinct written states at n = 2 -/

/-- `arb` asserted on two terms. -/
def s_arb : LState := ⟨2, [(0, 1)]⟩

/-- `bra` asserted on two terms. -/
def s_bra : LState := ⟨2, [(1, 0)]⟩

/-- In the eighteenth derivation, these are distinct results. -/
theorem s_arb_ne_s_bra : s_arb ≠ s_bra := by
  intro h
  injection h with h1 h2
  have : [(0, 1)] ≠ [(1, 0)] := by decide
  exact this h2

/-- Under local readings, every such reading gives the same record. -/
theorem arb_equiv_bra : LocalEquiv s_arb s_bra := by
  apply localEquiv_decide
  decide

/-! ## Witness 2: Collapsing non-isomorphic states at n = 3 -/

/-- State A: 3 terms, one 2-cycle (arb, bra) and one isolated vertex (2 assertions). -/
def s_A : LState := ⟨3, [(0, 1), (1, 0)]⟩

/-- State B: 3 terms, two 2-cycles (arb, bra, arc, cra) (4 assertions). -/
def s_B : LState := ⟨3, [(0, 1), (1, 0), (0, 2), (2, 0)]⟩

/-- They have different edge counts, so they are non-isomorphic under FREE rewriting. -/
theorem s_A_ne_s_B_size : s_A.A.length ≠ s_B.A.length := by decide

/-- Yet every local reading of at most two terms yields the same record set. -/
theorem s_A_equiv_s_B : LocalEquiv s_A s_B := by
  apply localEquiv_decide
  decide

/-! ## Step non-congruence -/

/-- One-step assertion removal transition. -/
def stepRemove (s : LState) (p : Nat × Nat) : LState :=
  ⟨s.n, s.A.erase p⟩

/-- One step from s_A removing (1, 0) leaves a single directed edge. -/
def s_A_next : LState := stepRemove s_A (1, 0)

/-- s_A_next has no bidirectional 2-cycle. -/
theorem s_A_next_has_no_both : LocalRecord.rec2 EdgeConfig.both ∉ allRecords s_A_next := by decide

/-- The four possible one-step removals from s_B. -/
def s_B_rem1 : LState := stepRemove s_B (0, 1)
def s_B_rem2 : LState := stepRemove s_B (1, 0)
def s_B_rem3 : LState := stepRemove s_B (0, 2)
def s_B_rem4 : LState := stepRemove s_B (2, 0)

/-- Every single removal from s_B leaves at least one bidirectional 2-cycle. -/
theorem s_B_rem1_has_both : LocalRecord.rec2 EdgeConfig.both ∈ allRecords s_B_rem1 := by decide
theorem s_B_rem2_has_both : LocalRecord.rec2 EdgeConfig.both ∈ allRecords s_B_rem2 := by decide
theorem s_B_rem3_has_both : LocalRecord.rec2 EdgeConfig.both ∈ allRecords s_B_rem3 := by decide
theorem s_B_rem4_has_both : LocalRecord.rec2 EdgeConfig.both ∈ allRecords s_B_rem4 := by decide

/-- Consequently, s_A_next is not locally equivalent to any single-removal outcome of s_B. -/
theorem s_A_next_not_equiv_s_B_rem1 : ¬ LocalEquiv s_A_next s_B_rem1 := by
  intro h
  have hb : LocalRecord.rec2 EdgeConfig.both ∈ allRecords s_A_next := (h _).2 s_B_rem1_has_both
  exact s_A_next_has_no_both hb

theorem s_A_next_not_equiv_s_B_rem2 : ¬ LocalEquiv s_A_next s_B_rem2 := by
  intro h
  have hb : LocalRecord.rec2 EdgeConfig.both ∈ allRecords s_A_next := (h _).2 s_B_rem2_has_both
  exact s_A_next_has_no_both hb

theorem s_A_next_not_equiv_s_B_rem3 : ¬ LocalEquiv s_A_next s_B_rem3 := by
  intro h
  have hb : LocalRecord.rec2 EdgeConfig.both ∈ allRecords s_A_next := (h _).2 s_B_rem3_has_both
  exact s_A_next_has_no_both hb

theorem s_A_next_not_equiv_s_B_rem4 : ¬ LocalEquiv s_A_next s_B_rem4 := by
  intro h
  have hb : LocalRecord.rec2 EdgeConfig.both ∈ allRecords s_A_next := (h _).2 s_B_rem4_has_both
  exact s_A_next_has_no_both hb

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/evidence.py`
- sha256: `4be13b4448f278c788b6f988086b31030cd81c7db50aa921ba4875e84c8ffbf2`
- words: 562

```python
"""Problem 07 (Two-Term Readings) Evidence Script.

Generates deterministic evidence JSON summarizing the local reading quotient,
comparison against eighteenth (written) and base (FREE canonical) sameness,
smallest colliding pairs, and step congruence failure.

Supports `--check` to verify that evidence regenerates byte-identically.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Sequence

# Ensure derivation directory is on sys.path
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

# Ensure repo code/ directory is on sys.path
ROOT = Path(__file__).resolve().parents[4]
if str(ROOT / "code") not in sys.path:  # pragma: no cover
    sys.path.insert(0, str(ROOT / "code"))

from model import (  # noqa: E402
    check_step_congruence,
    explore_quotient,
    find_smallest_free_collision,
    find_smallest_written_collision,
    record_multiset,
    record_set,
    same_local,
)
from eighteenth.explore import explore_written  # noqa: E402
from eighteenth.writing import same_written  # noqa: E402
from xry.state import Sameness, canonical, given  # noqa: E402

EVIDENCE_FILE = HERE / "evidence.json"


def generate_evidence_data() -> dict[str, object]:
    """Compute the deterministic evidence data dictionary."""
    start_free = given(False, Sameness.FREE)
    start_anchored = given(False, Sameness.ANCHORED)

    expl_free = explore_written(start_free, bound=3, rounds=12)
    expl_anchored = explore_written(start_anchored, bound=3, rounds=12)

    free_states = list(expl_free.depth.keys())
    anchored_states = list(expl_anchored.depth.keys())

    written_count_free = len(free_states)
    canonical_count_free = len({canonical(s) for s in free_states})
    multiset_count_free = len({record_multiset(s) for s in free_states})
    set_count_free = len({record_set(s) for s in free_states})

    written_count_anchored = len(anchored_states)
    canonical_count_anchored = len({canonical(s) for s in anchored_states})
    set_count_anchored = len({record_set(s) for s in anchored_states})

    # Smallest colliding written pair
    written_pair = find_smallest_written_collision(free_states)
    assert written_pair is not None
    s_w1, s_w2 = written_pair

    # Smallest colliding non-isomorphic pair
    free_pair = find_smallest_free_collision(free_states)
    assert free_pair is not None
    s_f1, s_f2 = free_pair

    # Step congruence test
    congruent, failures = check_step_congruence(free_states, max_terms=3)

    # Quotient exploration
    q_expl = explore_quotient(start_free, bound=3, rounds=12)

    return {
        "problem": "07-two-term-readings",
        "parent_derivation": "eighteenth",
        "seed_edit": (
            "A reading names at most two terms and records the assertions between them. "
            "Two results are the same if every such reading gives the same record."
        ),
        "parameters": {
            "bound_terms": 3,
            "max_rounds": 12,
        },
        "partitions_free": {
            "written_classes": written_count_free,
            "free_canonical_classes": canonical_count_free,
            "multiset_local_classes": multiset_count_free,
            "set_local_classes": set_count_free,
            "hierarchy_holds": (
                written_count_free > canonical_count_free > multiset_count_free > set_count_free
            ),
        },
        "partitions_anchored": {
            "written_classes": written_count_anchored,
            "anchored_canonical_classes": canonical_count_anchored,
            "set_local_classes": set_count_anchored,
        },
        "hypothesis_resolution": {
            "hypothesis": "Sameness by local readings differs from both written equality and FREE rewriting.",
            "hypothesis_confirmed": (
                set_count_free != written_count_free and set_count_free != canonical_count_free
            ),
            "falsifier": "The bounded partitions agree with one of the parent's two equivalences.",
            "falsifier_refuted": (
                set_count_free != written_count_free and set_count_free != canonical_count_free
            ),
        },
        "smallest_written_collision": {
            "state_a_key": s_w1.key(),
            "state_a_written": s_w1.written(),
            "state_b_key": s_w2.key(),
            "state_b_written": s_w2.written(),
            "same_local": same_local(s_w1, s_w2),
            "same_written": same_written(s_w1, s_w2),
        },
        "smallest_free_collision": {
            "state_a_key": s_f1.key(),
            "state_a_canonical": canonical(s_f1).key(),
            "state_a_written": s_f1.written(),
            "state_b_key": s_f2.key(),
            "state_b_canonical": canonical(s_f2).key(),
            "state_b_written": s_f2.written(),
            "same_local": same_local(s_f1, s_f2),
            "canonical_equal": canonical(s_f1) == canonical(s_f2),
        },
        "step_congruence": {
            "descends_to_quotient": congruent,
            "total_failure_witnesses": len(failures),
            "sample_failure": {
                "state_a": failures[0].state_a.key(),
                "state_b": failures[0].state_b.key(),
                "reachable_classes_a_count": len(failures[0].reachable_classes_a),
                "reachable_classes_b_count": len(failures[0].reachable_classes_b),
            }
            if failures
            else None,
        },
        "quotient_exploration": {
            "start_key": start_free.key(),
            "total_written_states": q_expl.total_written_states,
            "distinct_classes": q_expl.distinct_quotient_classes,
            "new_classes_per_round": q_expl.new_classes_per_round,
        },
    }


def main(argv: Sequence[str] | None = None) -> int:
    """Generate or check evidence."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify evidence matches committed evidence.json without writing.",
    )
    args = parser.parse_args(argv)

    data = generate_evidence_data()
    serialized = json.dumps(data, indent=2, sort_keys=True) + "\n"

    if args.check:
        if not EVIDENCE_FILE.exists():
            print(f"ERROR: {EVIDENCE_FILE} does not exist for check.", file=sys.stderr)
            return 1
        existing = EVIDENCE_FILE.read_text(encoding="utf-8")
        if existing != serialized:
            print(f"ERROR: {EVIDENCE_FILE} differs from regenerated evidence.", file=sys.stderr)
            return 1
        print("PASS: Evidence verified byte-identically.")
        return 0

    EVIDENCE_FILE.write_text(serialized, encoding="utf-8", newline="\n")
    print(f"Wrote evidence to {EVIDENCE_FILE}")
    print(serialized)
    return 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/model.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/model.py`
- sha256: `8f7f1314fa96149fadbf15ce34c1e5281fe994cfefc536ff48b82153544007b0`
- words: 1086

```python
"""Problem 07 (Two-Term Readings) Derivation Model.

Seed edit from Eighteenth seed:
"A reading names at most two terms and records the assertions between them.
Two results are the same if every such reading gives the same record."

This module formalizes:
1. Sub-readings: extraction of all 0-, 1-, and 2-term sub-readings from a state.
2. Record sets: the set of induced assertion records across all choices of <= 2 terms.
3. Local sameness: equivalence relation where s1 ~ s2 iff their record sets agree.
4. Unchosen alternative: multiset of local records (recording multiplicity of subgraphs).
5. Quotient exploration: exploring reachable states under local reading equivalence.
6. Comparison against eighteenth (written equality) and base (FREE canonical rewriting).
7. Smallest colliding pairs (witnesses of coarseness):
   - At n=2: arb and bra have identical local records but are distinct written states.
   - At n=3: non-isomorphic states (e.g. 2 edges vs 4 edges) share identical local records.
8. Step congruence check: demonstrating that the one-step transition system does NOT
   descend to the local reading quotient.
"""

from __future__ import annotations

import sys
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Sequence

# Ensure repo code/ directory is on sys.path
ROOT = Path(__file__).resolve().parents[4]
if str(ROOT / "code") not in sys.path:  # pragma: no cover
    sys.path.insert(0, str(ROOT / "code"))

from eighteenth.explore import WrittenExploration, explore_written  # noqa: E402
from eighteenth.writing import same_written  # noqa: E402
from xry.changes import Change, changes, obstruction, perform  # noqa: E402
from xry.explore import Exit, order  # noqa: E402
from xry.state import Sameness, State, canonical, given, rewrite  # noqa: E402

__all__ = [
    "LocalRecord",
    "Record0",
    "Record1",
    "Record2",
    "Subreadings",
    "extract_records",
    "record_set",
    "record_multiset",
    "same_local",
    "same_local_multiset",
    "explore_quotient",
    "find_smallest_written_collision",
    "find_smallest_free_collision",
    "check_step_congruence",
    "QuotientExploration",
    "StepCongruenceFailure",
]

# Record types:
# Record0: (0, ()) representing the unique 0-term reading.
# Record1: (1, loop) where loop is ((0, 0),) if loop is present, else ().
# Record2: (2, pairs) where pairs is a sorted tuple of induced edges among {(0, 1), (1, 0)}.
Pair = tuple[int, int]
Record0 = tuple[int, tuple[()]]
Record1 = tuple[int, tuple[Pair, ...]]
Record2 = tuple[int, tuple[Pair, ...]]
LocalRecord = tuple[int, tuple[Pair, ...]]


def extract_records(state: State) -> list[LocalRecord]:
    """Extract all 0-, 1-, and 2-term sub-readings in order.

    For each choice of at most two terms:
    - 0 terms: choice () -> (0, ())
    - 1 term: choice (u,) -> (1, ((0, 0),)) if loop else (1, ())
    - 2 terms: ordered choice (u, v) with u != v ->
      (2, edges) where edges is the sorted tuple of relations between term 0 (u)
      and term 1 (v).
    """
    records: list[LocalRecord] = []

    # 0 terms: exactly one choice
    records.append((0, ()))

    # 1 term: n choices
    for u in range(state.n):
        loop: tuple[Pair, ...] = ((0, 0),) if state.has(u, u) else ()
        records.append((1, loop))

    # 2 terms: n * (n - 1) ordered choices with u != v
    for u in range(state.n):
        for v in range(state.n):
            if u != v:
                pairs: list[Pair] = []
                if state.has(u, v):
                    pairs.append((0, 1))
                if state.has(v, u):
                    pairs.append((1, 0))
                records.append((2, tuple(pairs)))

    return records


def record_set(state: State) -> frozenset[LocalRecord]:
    """The set of all local reading records (the chosen reading)."""
    return frozenset(extract_records(state))


def record_multiset(state: State) -> tuple[tuple[LocalRecord, int], ...]:
    """The multiset of all local reading records (the unchosen reading)."""
    counts = Counter(extract_records(state))
    return tuple(sorted(counts.items()))


def same_local(left: State, right: State) -> bool:
    """The chosen sameness: two results are the same if every reading gives the same record.

    In the chosen set reading, this corresponds to equality of record sets.
    """
    return record_set(left) == record_set(right)


def same_local_multiset(left: State, right: State) -> bool:
    """The unchosen alternative: two results are the same if multiset of readings agree."""
    return record_multiset(left) == record_multiset(right)


@dataclass(frozen=True)
class StepCongruenceFailure:
    """Witness that step transitions do not descend to equivalence classes.

    Attributes:
        state_a: First state in equivalence class.
        state_b: Second state in equivalence class (same_local(state_a, state_b) is True).
        reachable_classes_a: Equivalence classes reachable in one step from state_a.
        reachable_classes_b: Equivalence classes reachable in one step from state_b.
    """

    state_a: State
    state_b: State
    reachable_classes_a: frozenset[frozenset[LocalRecord]]
    reachable_classes_b: frozenset[frozenset[LocalRecord]]


def check_step_congruence(
    states: Iterable[State],
    max_terms: int = 3,
) -> tuple[bool, list[StepCongruenceFailure]]:
    """Test whether the one-step transition system descends to the local reading quotient.

    For any pair s1 ~ s2 in the same local equivalence class, their sets of
    one-step reachable equivalence classes must coincide.
    """
    by_rec: dict[frozenset[LocalRecord], list[State]] = {}
    for s in states:
        by_rec.setdefault(record_set(s), []).append(s)

    failures: list[StepCongruenceFailure] = []
    for rec, group in by_rec.items():
        if len(group) <= 1:
            continue
        # Map each state in the group to its set of reachable quotient classes
        out_per_state: list[tuple[State, frozenset[frozenset[LocalRecord]]]] = []
        for s in group:
            reachable_recs = set()
            for ch in changes(s):
                if not obstruction(s, ch):
                    out = perform(s, ch)
                    if out.legal and out.n <= max_terms:
                        reachable_recs.add(record_set(out))
            out_per_state.append((s, frozenset(reachable_recs)))

        first_s, first_out = out_per_state[0]
        for other_s, other_out in out_per_state[1:]:
            if first_out != other_out:
                failures.append(
                    StepCongruenceFailure(first_s, other_s, first_out, other_out)
                )

    return (len(failures) == 0, failures)


@dataclass
class QuotientExploration:
    """Results explored under local reading quotient."""

    start: State
    bound: int
    rounds: int
    total_written_states: int
    distinct_quotient_classes: int
    new_classes_per_round: list[int]
    class_members: dict[frozenset[LocalRecord], list[State]]
    canonical_forms_per_class: dict[frozenset[LocalRecord], set[State]]


def explore_quotient(
    start: State,
    bound: int = 3,
    rounds: int = 12,
) -> QuotientExploration:
    """Explore reachable states and compute the quotient partition by local readings."""
    expl = explore_written(start, bound=bound, rounds=rounds)
    class_members: dict[frozenset[LocalRecord], list[State]] = {}
    canonicals_per_class: dict[frozenset[LocalRecord], set[State]] = {}

    for s in sorted(expl.depth, key=order):
        rec = record_set(s)
        class_members.setdefault(rec, []).append(s)
        canonicals_per_class.setdefault(rec, set()).add(canonical(s))

    # Track discovery round of each quotient class
    class_first_round: dict[frozenset[LocalRecord], int] = {}
    for s, rnd in expl.depth.items():
        rec = record_set(s)
        if rec not in class_first_round or rnd < class_first_round[rec]:
            class_first_round[rec] = rnd

    max_round = max(expl.depth.values()) if expl.depth else 0
    new_per_round = [0] * (max_round + 1)
    for rnd in class_first_round.values():
        new_per_round[rnd] += 1

    return QuotientExploration(
        start=start,
        bound=bound,
        rounds=rounds,
        total_written_states=len(expl.depth),
        distinct_quotient_classes=len(class_members),
        new_classes_per_round=new_per_round,
        class_members=class_members,
        canonical_forms_per_class=canonicals_per_class,
    )


def find_smallest_written_collision(
    states: Iterable[State],
) -> tuple[State, State] | None:
    """Find the smallest pair of distinct written states that have identical local records."""
    by_rec: dict[tuple[int, frozenset[LocalRecord]], list[State]] = {}
    for s in states:
        by_rec.setdefault((s.n, record_set(s)), []).append(s)

    for (n, rec), group in sorted(by_rec.items(), key=lambda item: (item[0][0], len(item[1]))):
        for i in range(len(group)):
            for j in range(i + 1, len(group)):
                if not same_written(group[i], group[j]):
                    return (group[i], group[j])
    return None


def find_smallest_free_collision(
    states: Iterable[State],
) -> tuple[State, State] | None:
    """Find the smallest pair of states that have identical local records but different canonical forms."""
    by_rec: dict[tuple[int, frozenset[LocalRecord]], list[State]] = {}
    for s in states:
        by_rec.setdefault((s.n, record_set(s)), []).append(s)

    for (n, rec), group in sorted(by_rec.items(), key=lambda item: (item[0][0], len(item[1]))):
        for i in range(len(group)):
            for j in range(i + 1, len(group)):
                if canonical(group[i]) != canonical(group[j]):
                    return (group[i], group[j])
    return None

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/test_derivation.py`
- sha256: `2a9840c8c3c4f39860d2708c22b5aefddaf59c7e87d09c29af50e3018ab45159`
- words: 1264

```python
"""Unit tests for Problem 07 (Two-Term Readings) Derivation.

Covers:
- Extraction of 0-, 1-, and 2-term sub-readings.
- Equivalence relation properties: reflexivity, symmetry, transitivity.
- Collapsing of distinct written states (e.g. arb and bra at n=2).
- Collapsing of non-isomorphic states (e.g. 2 edges vs 4 edges at n=3).
- Partition hierarchy at bound 3: Written (69) > FREE canonical (20) > Multiset (14) > Set (8).
- Hypothesis resolution: Local reading equivalence strictly differs from both written equality
  and FREE rewriting.
- Falsifier refutation: The partition does NOT agree with either parent equivalence.
- Step congruence failure: Demonstration that the step transition relation does not descend
  to the quotient.
- Exploration under quotient.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

# Ensure derivation directory is on sys.path
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

# Ensure repo code/ directory is on sys.path
ROOT = Path(__file__).resolve().parents[4]
if str(ROOT / "code") not in sys.path:  # pragma: no cover
    sys.path.insert(0, str(ROOT / "code"))

from model import (  # noqa: E402
    check_step_congruence,
    explore_quotient,
    extract_records,
    find_smallest_free_collision,
    find_smallest_written_collision,
    record_multiset,
    record_set,
    same_local,
    same_local_multiset,
)
import evidence  # noqa: E402
from xry.state import Sameness, State, canonical, given  # noqa: E402
from eighteenth.explore import explore_written  # noqa: E402
from eighteenth.writing import same_written  # noqa: E402


def test_extract_records_basic() -> None:
    """Test record extraction on elementary states."""
    # 0 terms
    s0 = State(0, 0)
    recs0 = extract_records(s0)
    assert recs0 == [(0, ())]
    assert record_set(s0) == frozenset({(0, ())})

    # 1 term, no loops
    s1 = State(1, 0)
    recs1 = extract_records(s1)
    assert recs1 == [(0, ()), (1, ())]
    assert record_set(s1) == frozenset({(0, ()), (1, ())})

    # 1 term with self-loop (illegal state)
    s1_loop = State.of(1, [(0, 0)])
    recs1_loop = extract_records(s1_loop)
    assert recs1_loop == [(0, ()), (1, ((0, 0),))]
    assert (1, ((0, 0),)) in record_set(s1_loop)

    # 2 terms, 1 edge (arb)
    s2 = State.of(2, [(0, 1)])
    recs2 = extract_records(s2)
    # Total count: 1 (0-term) + 2 (1-term) + 2 (2-term) = 5
    assert len(recs2) == 5
    assert (0, ()) in recs2
    assert (1, ()) in recs2
    assert (2, ((0, 1),)) in recs2
    assert (2, ((1, 0),)) in recs2


def test_extract_records_count_formula() -> None:
    """Every state of n terms generates exactly 1 + n + n*(n-1) = 1 + n^2 records."""
    for n in range(4):
        s = State(n, 0)
        recs = extract_records(s)
        assert len(recs) == 1 + n * n


def test_equivalence_relation_properties() -> None:
    """Local reading equality is an equivalence relation (reflexive, symmetric, transitive)."""
    start = given(False, Sameness.FREE)
    expl = explore_written(start, bound=3, rounds=8)
    sample_states = list(expl.depth.keys())[:15]

    # Reflexivity: s ~ s
    for s in sample_states:
        assert same_local(s, s)
        assert same_local_multiset(s, s)

    # Symmetry: s1 ~ s2 <=> s2 ~ s1
    for s1 in sample_states:
        for s2 in sample_states:
            assert same_local(s1, s2) == same_local(s2, s1)
            assert same_local_multiset(s1, s2) == same_local_multiset(s2, s1)

    # Transitivity: s1 ~ s2 and s2 ~ s3 => s1 ~ s3
    for s1 in sample_states:
        for s2 in sample_states:
            for s3 in sample_states:
                if same_local(s1, s2) and same_local(s2, s3):
                    assert same_local(s1, s3)
                if same_local_multiset(s1, s2) and same_local_multiset(s2, s3):
                    assert same_local_multiset(s1, s3)


def test_smallest_written_collision() -> None:
    """At n=2, arb and bra have identical local records but are distinct written states."""
    s_arb = State.of(2, [(0, 1)])
    s_bra = State.of(2, [(1, 0)])

    assert not same_written(s_arb, s_bra)
    assert same_local(s_arb, s_bra)
    assert same_local_multiset(s_arb, s_bra)

    # Automated search identifies this pair
    pair = find_smallest_written_collision([s_arb, s_bra])
    assert pair is not None
    assert set(pair) == {s_arb, s_bra}


def test_smallest_free_collision() -> None:
    """At n=3, non-isomorphic states have identical local record sets."""
    # State A: 3 terms, 1 2-cycle and 1 isolated vertex (2 assertions)
    s_a = State.of(3, [(0, 1), (1, 0)])
    # State B: 3 terms, 2 2-cycles (4 assertions)
    s_b = State.of(3, [(0, 1), (1, 0), (0, 2), (2, 0)])

    assert canonical(s_a) != canonical(s_b)
    assert s_a.m != s_b.m
    assert same_local(s_a, s_b)

    # Both record sets contain: 0-term, 1-term, 2-term non-edge, 2-term 2-cycle
    expected_records = frozenset({
        (0, ()),
        (1, ()),
        (2, ()),
        (2, ((0, 1), (1, 0))),
    })
    assert record_set(s_a) == expected_records
    assert record_set(s_b) == expected_records

    # Automated search finds a non-isomorphic colliding pair at n=3
    start = given(False, Sameness.FREE)
    expl = explore_written(start, bound=3, rounds=12)
    pair = find_smallest_free_collision(expl.depth.keys())
    assert pair is not None
    s1, s2 = pair
    assert canonical(s1) != canonical(s2)
    assert same_local(s1, s2)


def test_partition_hierarchy_bound_3() -> None:
    """Verify the strict coarseness hierarchy at bound 3:
    Written (69) > FREE canonical (20) > Multiset local (14) > Set local (8).
    """
    start = given(False, Sameness.FREE)
    expl = explore_written(start, bound=3, rounds=12)
    states = list(expl.depth.keys())
    assert len(states) == 69

    written_classes = len({s for s in states})
    assert written_classes == 69

    canonical_classes = len({canonical(s) for s in states})
    assert canonical_classes == 20

    multiset_classes = len({record_multiset(s) for s in states})
    assert multiset_classes == 14

    set_classes = len({record_set(s) for s in states})
    assert set_classes == 8

    # Strict hierarchy
    assert written_classes > canonical_classes > multiset_classes > set_classes


def test_anchored_partition_bound_3() -> None:
    """On anchored states at bound 3:
    137 written states, 109 canonical classes, 8 local record set classes.
    """
    start = given(False, Sameness.ANCHORED)
    expl = explore_written(start, bound=3, rounds=12)
    states = list(expl.depth.keys())
    assert len(states) == 137

    canonical_classes = len({canonical(s) for s in states})
    assert canonical_classes == 109

    set_classes = len({record_set(s) for s in states})
    assert set_classes == 8


def test_hypothesis_resolution() -> None:
    """Hypothesis 'Sameness by local readings differs from both written equality and
    FREE rewriting' is confirmed; Falsifier 'The bounded partitions agree with one
    of the parent's two equivalences' is refuted.
    """
    start = given(False, Sameness.FREE)
    expl = explore_written(start, bound=3, rounds=12)
    states = list(expl.depth.keys())

    written_count = len(states)
    canonical_count = len({canonical(s) for s in states})
    local_count = len({record_set(s) for s in states})

    # The local readings partition has 8 classes, while written has 69 and canonical has 20
    assert local_count != written_count
    assert local_count != canonical_count
    assert local_count == 8
    assert written_count == 69
    assert canonical_count == 20


def test_step_congruence_fails() -> None:
    """The one-step transition system does NOT descend to equivalence classes."""
    start = given(False, Sameness.FREE)
    expl = explore_written(start, bound=3, rounds=12)

    congruent, failures = check_step_congruence(expl.depth.keys(), max_terms=3)
    assert not congruent
    assert len(failures) > 0

    # Inspect the first failure
    first = failures[0]
    assert same_local(first.state_a, first.state_b)
    assert first.reachable_classes_a != first.reachable_classes_b


def test_explore_quotient() -> None:
    """Quotient exploration tracks round-by-round class discovery."""
    start = given(False, Sameness.FREE)
    q_expl = explore_quotient(start, bound=3, rounds=12)

    assert q_expl.total_written_states == 69
    assert q_expl.distinct_quotient_classes == 8
    # Classes are discovered in early rounds
    assert sum(q_expl.new_classes_per_round) == 8
    assert len(q_expl.class_members) == 8
    assert len(q_expl.canonical_forms_per_class) == 8

    # Some quotient classes contain multiple distinct canonical forms
    collapsing_classes = [
        rec for rec, canons in q_expl.canonical_forms_per_class.items() if len(canons) > 1
    ]
    assert len(collapsing_classes) > 0


def test_edge_cases_and_empty_pool() -> None:
    """Check collision searches on singletons or states with no collisions."""
    # Empty pool
    assert find_smallest_written_collision([]) is None
    assert find_smallest_free_collision([]) is None

    # Singleton pool
    s = State.of(2, [(0, 1)])
    assert find_smallest_written_collision([s]) is None
    assert find_smallest_free_collision([s]) is None

    # Pool with no FREE collisions (e.g. only s_arb and s_bra, which are isomorphic)
    s_arb = State.of(2, [(0, 1)])
    s_bra = State.of(2, [(1, 0)])
    assert find_smallest_free_collision([s_arb, s_bra]) is None


def test_evidence_data_and_cli(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Test evidence generation and CLI verification."""
    data = evidence.generate_evidence_data()
    assert data["problem"] == "07-two-term-readings"
    hyp_res = data["hypothesis_resolution"]
    assert isinstance(hyp_res, dict)
    assert hyp_res["hypothesis_confirmed"] is True

    # Test main() generating file to temporary location
    fake_evidence_file = tmp_path / "evidence.json"
    monkeypatch.setattr(evidence, "EVIDENCE_FILE", fake_evidence_file)

    # First run without --check writes the file
    exit_code = evidence.main([])
    assert exit_code == 0
    assert fake_evidence_file.exists()

    # Second run with --check passes byte-identically
    exit_code_check = evidence.main(["--check"])
    assert exit_code_check == 0

    # Corrupt the file to test check failure
    fake_evidence_file.write_text("{\"corrupted\": true}\n", encoding="utf-8")
    exit_code_fail = evidence.main(["--check"])
    assert exit_code_fail == 1

    # Remove the file to test missing file check failure
    fake_evidence_file.unlink()
    exit_code_missing = evidence.main(["--check"])
    assert exit_code_missing == 1


```
