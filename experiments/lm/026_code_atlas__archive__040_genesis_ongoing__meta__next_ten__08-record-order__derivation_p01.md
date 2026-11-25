# code bundle for atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation

Part 1. Unique sources: 5.

## `atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation/Derivation.lean.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation/Derivation.lean`
- sha256: `ed661ff84f4b291f6fc65fb773dd6f7ba0ed98c1343aa4d6dd54780580c1827a`
- words: 729

```lean
/-
  Derivation for Problem 08: Record-order.

  Seed change from sixteenth:
  "Recorded leftovers are kept in the order they arise. Only the most recently
   recorded leftover may be admitted, adding the assertion `xry` or the assertion `xsy`;
   an unadmitted leftover is not an assertion."

  Formal targets:
  1. Ordered record definition (chronological sequence of leftover pairs).
  2. Count projection (forgetting order yields sixteenth's multiset count).
  3. Admissible last-element step (only the most recent leftover may be admitted).
  4. Minimal witness showing identical count projections but strictly different next-step admissions.
  5. Refutation of the falsifier ("all bounded results are classified by the old count alone").

  Integrity check: Zero sorry, zero admit, zero declared axioms.
-/

/-- An ordered pair representing the endpoints of a relation or leftover. -/
def Pair := Nat × Nat
deriving DecidableEq, Repr

/-- An ordered record of unadmitted leftovers kept in the order they arose (oldest to newest). -/
abbrev OrderedRecord := List Pair

/-- Count occurrences of a specific pair in an ordered record. -/
def countPair (p : Pair) : OrderedRecord → Nat
  | [] => 0
  | q :: rest => (if p = q then 1 else 0) + countPair p rest

/-- Projection to sixteenth's counted record: computes multiplicity of each pair. -/
def toCount (rec : OrderedRecord) (p : Pair) : Nat :=
  countPair p rec

/-- The most recently recorded leftover is the last element of the sequence. -/
def mostRecentLeftover : OrderedRecord → Option Pair
  | [] => none
  | xs => xs.getLast?

/--
  Admissibility condition:
  "Only the most recently recorded leftover may be admitted, adding the assertion `xry`
   or the assertion `xsy`; an unadmitted leftover is not an assertion."
-/
def isAdmissible (rec : OrderedRecord) (p : Pair) : Prop :=
  mostRecentLeftover rec = some p

/-- Admitting the most recent leftover pops it from the record. -/
def admitTop : OrderedRecord → OrderedRecord
  | [] => []
  | xs => xs.dropLast

/-- Recording a new leftover appends it to the end of the sequence. -/
def recordLeftover (rec : OrderedRecord) (p : Pair) : OrderedRecord :=
  rec ++ [p]

/-
  Witness instances:
  Two histories on 2 terms with identical leftover occurrences:
  witness1 has (0,0) recorded first, then (0,1).
  witness2 has (0,1) recorded first, then (0,0).
-/
def witness1 : OrderedRecord := [(0, 0), (0, 1)]
def witness2 : OrderedRecord := [(0, 1), (0, 0)]

/-- Both witness records have identical count projections for all pairs. -/
theorem witness_count_eq (p : Pair) : toCount witness1 p = toCount witness2 p := by
  dsimp [toCount, countPair, witness1, witness2]
  split <;> split <;> rfl

/-- In witness1, (0, 1) is admissible because it is the most recently recorded leftover. -/
theorem witness1_admissible : isAdmissible witness1 (0, 1) := by
  dsimp [isAdmissible, mostRecentLeftover, witness1]
  rfl

/-- In witness1, (0, 0) is NOT admissible because it is not the most recent leftover. -/
theorem witness1_not_admissible_other : ¬ isAdmissible witness1 (0, 0) := by
  dsimp [isAdmissible, mostRecentLeftover, witness1]
  intro h
  cases h

/-- In witness2, (0, 0) is admissible because it is the most recently recorded leftover. -/
theorem witness2_admissible : isAdmissible witness2 (0, 0) := by
  dsimp [isAdmissible, mostRecentLeftover, witness2]
  rfl

/-- In witness2, (0, 1) is NOT admissible because it is not the most recent leftover. -/
theorem witness2_not_admissible_other : ¬ isAdmissible witness2 (0, 1) := by
  dsimp [isAdmissible, mostRecentLeftover, witness2]
  intro h
  cases h

/--
  The admission sets of witness1 and witness2 are not equivalent.
  Thus, order-sensitive feedback restricts and alters the next admissible steps.
-/
theorem witness_different_admissions :
    ¬ (∀ p : Pair, isAdmissible witness1 p ↔ isAdmissible witness2 p) := by
  intro h
  have h_iff := h (0, 1)
  have h_w1 := witness1_admissible
  have h_w2_adm := h_iff.mp h_w1
  exact witness2_not_admissible_other h_w2_adm

/--
  Main Resolution Theorem:
  There exist two reachable records that have identical sixteenth count projections,
  yet have non-isomorphic next admissible transitions.
  This refutes the falsifier ("all bounded results are classified by the old count alone")
  and confirms the hypothesis ("order-sensitive feedback changes admission paths").
-/
theorem falsifier_refuted :
    ∃ (r1 r2 : OrderedRecord),
      (∀ p : Pair, toCount r1 p = toCount r2 p) ∧
      ¬ (∀ p : Pair, isAdmissible r1 p ↔ isAdmissible r2 p) := by
  exists witness1
  exists witness2
  exact ⟨witness_count_eq, witness_different_admissions⟩

#print axioms witness_count_eq
#print axioms witness1_admissible
#print axioms witness1_not_admissible_other
#print axioms witness2_admissible
#print axioms witness2_not_admissible_other
#print axioms witness_different_admissions
#print axioms falsifier_refuted

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation/evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation/evidence.py`
- sha256: `76506edb50f6a2ef0e0b5c460e6d117ff48f33a06db54c3207783b191bc25f9c`
- words: 846

```python
"""Deterministic evidence generation and verification script for Problem 08 (record-order).

Produces:
1. `summary.json`: Exploration counts, round-by-round statistics, quotient comparison.
2. `witness.json`: Minimal quotient witness states (witness1 and witness2), showing
   identical sixteenth counts, identical sixteenth canonical forms, distinct ordered
   canonical forms, and disjoint next-step admission sets.
3. `branches.json`: Two reachability paths from empty state demonstrating how leftover
   order diverges despite identical term and assertion histories.

Supports `--check` to verify byte-identical regeneration against committed evidence.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import tempfile
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[4]
if str(REPO_ROOT / "code") not in sys.path:  # pragma: no cover - direct script invocation
    sys.path.insert(0, str(REPO_ROOT / "code"))
if str(REPO_ROOT) not in sys.path:  # pragma: no cover - direct script invocation
    sys.path.insert(0, str(REPO_ROOT))

# Ensure model is imported cleanly
MODEL_PATH = Path(__file__).resolve().parent / "model.py"
import importlib.util
spec = importlib.util.spec_from_file_location("model", MODEL_PATH)
assert spec is not None and spec.loader is not None
model = importlib.util.module_from_spec(spec)
sys.modules["model"] = model
spec.loader.exec_module(model)

Change = model.Change
ChangeKind = model.ChangeKind
OrderedState = model.OrderedState
add_assertion = model.add_assertion
add_term = model.add_term
canonical = model.canonical
canonical16 = model.canonical16
changes = model.changes
compare_quotients = model.compare_quotients
empty_state = model.empty_state
explore = model.explore
find_minimal_quotient_witness = model.find_minimal_quotient_witness
make_state = model.make_state
perform = model.perform
remove_assertion = model.remove_assertion
same = model.same


def generate_evidence_data() -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    """Generate all evidence dictionaries deterministically."""
    # 1. Bounded exploration: terms <= 2, rounds = 6
    expl = explore(empty_state(), bound=2, rounds=6)
    q_comp = compare_quotients(expl.depth.keys())

    # Format split classes for JSON serialization
    split_info = []
    for s16_state, ordered_list in q_comp["split_classes"].items():
        split_info.append({
            "sixteenth_key": s16_state.key(),
            "sixteenth_n": s16_state.n,
            "ordered_count": len(ordered_list),
            "ordered_keys": [st.key() for st in ordered_list],
            "ordered_records": [list(st.record) for st in ordered_list],
        })

    summary_data = {
        "problem": "08-record-order",
        "seed_sentence": "Recorded leftovers are kept in the order they arise. Only the most recently recorded leftover may be admitted, adding the assertion xry or the assertion xsy; an unadmitted leftover is not an assertion.",
        "bound_terms": 2,
        "rounds": 6,
        "new_per_round": expl.new_per_round,
        "attempts_per_round": expl.attempts_per_round,
        "admissions_per_round": expl.admissions_per_round,
        "total_ordered_results": q_comp["total_ordered"],
        "total_sixteenth_results": q_comp["total_sixteenth"],
        "num_split_classes": q_comp["num_split_classes"],
        "split_classes": split_info,
        "frontier_size": len(expl.frontier),
    }

    # 2. Minimal quotient witness
    w1, w2 = find_minimal_quotient_witness()
    s16_1 = canonical16(w1.to_sixteenth_state())
    s16_2 = canonical16(w2.to_sixteenth_state())
    adm1 = [c.written() for c in changes(w1) if c.admits]
    adm2 = [c.written() for c in changes(w2) if c.admits]

    witness_data = {
        "witness1": {
            "key": w1.key(),
            "n": w1.n,
            "r": list(w1.r),
            "s": list(w1.s),
            "record": list(w1.record),
            "top_leftover": list(w1.top_leftover) if w1.top_leftover else None,
            "sixteenth_counts": list(w1.to_sixteenth_counts()),
            "admissions": adm1,
            "depth_reached": expl.depth.get(w1),
        },
        "witness2": {
            "key": w2.key(),
            "n": w2.n,
            "r": list(w2.r),
            "s": list(w2.s),
            "record": list(w2.record),
            "top_leftover": list(w2.top_leftover) if w2.top_leftover else None,
            "sixteenth_counts": list(w2.to_sixteenth_counts()),
            "admissions": adm2,
            "depth_reached": expl.depth.get(w2),
        },
        "comparison": {
            "ordered_same": same(w1, w2),
            "sixteenth_same": s16_1 == s16_2,
            "counts_identical": w1.to_sixteenth_counts() == w2.to_sixteenth_counts(),
            "admissions_disjoint": bool(set(adm1).isdisjoint(set(adm2))),
        },
        "conclusion": "Hypothesis validated: Order-sensitive feedback changes the result quotient and admission paths. Falsifier refuted: results are not classified by old count alone.",
    }

    # 3. Two reachability paths demonstrating branching
    # Path 1: Empty -> add t0 -> add t1 -> add 0r0 -> add 0r1 -> rem 0r0 -> rem 0r1 => record ((0,0), (0,1))
    # Path 2: Empty -> add t0 -> add t1 -> add 0r0 -> add 0r1 -> rem 0r1 -> rem 0r0 => record ((0,1), (0,0))
    p0 = empty_state()
    p1 = add_term(p0)
    p2 = add_term(p1)
    p3 = add_assertion(p2, "r", 0, 0)
    p4 = add_assertion(p3, "r", 0, 1)

    branch1_step5 = remove_assertion(p4, "r", 0, 0)
    branch1_step6 = remove_assertion(branch1_step5, "r", 0, 1)

    branch2_step5 = remove_assertion(p4, "r", 0, 1)
    branch2_step6 = remove_assertion(branch2_step5, "r", 0, 0)

    branch_data = {
        "common_prefix": [
            "add term (0)",
            "add term (1)",
            "add assertion 0r0",
            "add assertion 0r1",
        ],
        "branch1": {
            "step5": "remove 0r0 -> leaves 0ℓ0",
            "step6": "remove 0r1 -> leaves 0ℓ1",
            "final_record": list(branch1_step6.record),
            "final_top": list(branch1_step6.top_leftover) if branch1_step6.top_leftover else None,
            "next_admissible": [c.written() for c in changes(branch1_step6) if c.admits],
            "matches_witness1": canonical(branch1_step6) == w1,
        },
        "branch2": {
            "step5": "remove 0r1 -> leaves 0ℓ1",
            "step6": "remove 0r0 -> leaves 0ℓ0",
            "final_record": list(branch2_step6.record),
            "final_top": list(branch2_step6.top_leftover) if branch2_step6.top_leftover else None,
            "next_admissible": [c.written() for c in changes(branch2_step6) if c.admits],
            "matches_witness2": canonical(branch2_step6) == w2,
        },
    }

    return summary_data, witness_data, branch_data


def write_evidence(out_dir: Path) -> None:
    """Write evidence files formatted deterministically with newlines."""
    out_dir.mkdir(parents=True, exist_ok=True)
    summary_data, witness_data, branch_data = generate_evidence_data()

    (out_dir / "summary.json").write_text(
        json.dumps(summary_data, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    (out_dir / "witness.json").write_text(
        json.dumps(witness_data, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    (out_dir / "branches.json").write_text(
        json.dumps(branch_data, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )


def check_evidence(target_dir: Path) -> bool:
    """Regenerate evidence into a temporary directory and verify byte-for-byte equality."""
    with tempfile.TemporaryDirectory() as tmp_str:
        tmp_dir = Path(tmp_str)
        write_evidence(tmp_dir)

        expected_files = ["summary.json", "witness.json", "branches.json"]
        for fname in expected_files:
            target_file = target_dir / fname
            if not target_file.exists():
                print(f"ERROR: Missing expected file: {target_file}")
                return False
            actual_bytes = target_file.read_bytes()
            generated_bytes = (tmp_dir / fname).read_bytes()
            if actual_bytes != generated_bytes:
                print(f"ERROR: Byte mismatch in {fname}")
                return False
        print("Byte-identical check passed for all evidence files.")
        return True


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    default_dir = Path(__file__).resolve().parent / "evidence"
    parser.add_argument("--out", type=Path, default=default_dir, help="Output directory")
    parser.add_argument("--check", action="store_true", help="Check byte-identical regeneration")
    args = parser.parse_args()

    if args.check:
        ok = check_evidence(args.out)
        return 0 if ok else 1

    write_evidence(args.out)
    print(f"Evidence successfully written to {args.out}")
    return 0


if __name__ == "__main__":  # pragma: no cover - CLI checked separately
    sys.exit(main())

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation/model.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation/model.py`
- sha256: `09330f0f7b558ad7c29da5063ccf0fbd6ae42c545143bde0f4dc839fa48f9c5c`
- words: 2457

```python
"""Typed Python model for Problem 08 (record-order).

Seed change from sixteenth:
    "Recorded leftovers are kept in the order they arise. Only the most
    recently recorded leftover may be admitted, adding the assertion `xry`
    or the assertion `xsy`; an unadmitted leftover is not an assertion."

Key structural properties:
1. Ordered leftover record: unadmitted leftovers form a chronological sequence (LIFO stack).
2. LIFO admission: only the top/most recent leftover `record[-1]` is admissible into `r` or `s`.
3. Renaming / Sameness: two results are the same iff their terms differ only by a permutation.
   A permutation renames term endpoints in assertions and in the leftover sequence,
   preserving sequence order.
4. Quotient refinement: forgetting sequence order projects to sixteenth's counted record.
   States with identical sixteenth counts can have different sequence orders and distinct
   canonical forms, refining the result quotient and constraining admission paths.
"""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass
from enum import Enum
import itertools
from math import comb
from typing import Any

from ninth.state import DState
from sixteenth.state import MState, RState, canonical16


class ChangeKind(Enum):
    """The four kinds of change given by the seed."""

    IDENTIFY = "identify"
    REMOVE = "remove"
    ADD_TERM = "add_term"
    ADD_ASSERTION = "add_assertion"


RELATIONS: tuple[str, str] = ("r", "s")


@dataclass(frozen=True)
class Change:
    """A change under the record-order seed.

    `admits` indicates an assertion added by admitting the most recently recorded leftover.
    """

    kind: ChangeKind
    rel: str = ""
    x: int = -1
    y: int = -1
    admits: bool = False

    def __post_init__(self) -> None:
        if self.kind in (ChangeKind.REMOVE, ChangeKind.ADD_ASSERTION) and self.rel not in RELATIONS:
            raise ValueError(f"relation must be 'r' or 's', got {self.rel!r}")
        if self.kind in (ChangeKind.IDENTIFY, ChangeKind.ADD_TERM) and self.rel:
            raise ValueError("identifications and term additions name no relation")
        if self.admits and self.kind is not ChangeKind.ADD_ASSERTION:
            raise ValueError("only an assertion addition can be an admission")

    @property
    def additions(self) -> tuple[int, int]:
        """(terms, assertions) added by this change."""
        if self.kind is ChangeKind.ADD_TERM:
            return (1, 0)
        if self.kind is ChangeKind.ADD_ASSERTION:
            return (0, 1)
        return (0, 0)

    def written(self) -> str:
        """Human-readable representation of this change."""
        if self.kind is ChangeKind.IDENTIFY:
            return f"identify {self.x} and {self.y}"
        if self.kind is ChangeKind.REMOVE:
            return f"remove {self.x}{self.rel}{self.y}"
        if self.kind is ChangeKind.ADD_TERM:
            return "add term"
        if self.admits:
            return f"admit top leftover {self.x}ℓ{self.y} into {self.rel}"
        return f"add {self.x}{self.rel}{self.y}"


@dataclass(frozen=True)
class OrderedState:
    """A state carrying two relations and an ordered sequence of unadmitted leftovers."""

    n: int
    r: tuple[int, ...]
    s: tuple[int, ...]
    record: tuple[tuple[int, int], ...] = ()

    def __post_init__(self) -> None:
        if self.n < 0:
            raise ValueError("term count cannot be negative")
        expected_len = self.n * self.n
        if len(self.r) != expected_len or len(self.s) != expected_len:
            raise ValueError(f"relation vectors must have length n^2 = {expected_len}")
        if any(m < 0 for m in self.r + self.s):
            raise ValueError("assertion multiplicities cannot be negative")
        for x, y in self.record:
            if not (0 <= x < self.n and 0 <= y < self.n):
                raise ValueError(f"leftover ({x}, {y}) out of range for n = {self.n}")

    @property
    def size(self) -> int:
        """The ninth size: terms plus sum of asserted relations (record excluded)."""
        return self.n + sum(self.r) + sum(self.s)

    @property
    def record_len(self) -> int:
        """Number of unadmitted leftovers currently in the stack."""
        return len(self.record)

    @property
    def has_leftover(self) -> bool:
        """True if there is at least one unadmitted leftover."""
        return len(self.record) > 0

    @property
    def top_leftover(self) -> tuple[int, int] | None:
        """The most recently recorded leftover (top of LIFO stack)."""
        return self.record[-1] if self.record else None

    def mult_of(self, rel: str, x: int, y: int) -> int:
        """Multiplicity of assertion x(rel)y."""
        if rel not in RELATIONS:
            raise ValueError(f"invalid relation: {rel}")
        if not (0 <= x < self.n and 0 <= y < self.n):
            return 0
        idx = x * self.n + y
        return self.r[idx] if rel == "r" else self.s[idx]

    def to_sixteenth_counts(self) -> tuple[int, ...]:
        """Project the ordered leftover sequence to a multiset count vector of length n^2."""
        counts = [0] * (self.n * self.n)
        for x, y in self.record:
            counts[x * self.n + y] += 1
        return tuple(counts)

    def to_sixteenth_state(self) -> RState:
        """Project to sixteenth's RState (forgetting order)."""
        dstate = DState(self.n, self.r, self.s)
        mstate = MState(self.n, self.to_sixteenth_counts())
        return RState(dstate, mstate)

    def key(self) -> str:
        """Compact canonical string identifier."""
        r_str = "".join(str(v) for v in self.r)
        s_str = "".join(str(v) for v in self.s)
        rec_str = ".".join(f"{x}-{y}" for x, y in self.record)
        return f"{self.n}#r:{r_str}#s:{s_str}#rec:{rec_str}"

    def written(self) -> str:
        """Notation describing terms, assertions, and ordered leftover sequence."""
        if self.n == 0:
            return "empty state"
        terms = " ".join(f"t{i}" for i in range(self.n))
        r_asserts = [f"{x}r{y}" + (f"({self.r[x*self.n+y]})" if self.r[x*self.n+y] > 1 else "")
                     for x in range(self.n) for y in range(self.n) if self.r[x*self.n+y] > 0]
        s_asserts = [f"{x}s{y}" + (f"({self.s[x*self.n+y]})" if self.s[x*self.n+y] > 1 else "")
                     for x in range(self.n) for y in range(self.n) if self.s[x*self.n+y] > 0]
        rec_parts = [f"{x}ℓ{y}" for x, y in self.record]
        asserts = " ".join(r_asserts + s_asserts) or "no assertions"
        rec = " ".join(rec_parts) if rec_parts else "none"
        return f"terms: [{terms}]; assertions: [{asserts}]; stack (bottom->top): [{rec}]"


def empty_state() -> OrderedState:
    """The initial state: no terms, no assertions, no recorded leftovers."""
    return OrderedState(0, (), (), ())


def make_state(
    n: int,
    r_pairs: Iterable[tuple[int, int]] = (),
    s_pairs: Iterable[tuple[int, int]] = (),
    record: Iterable[tuple[int, int]] = (),
) -> OrderedState:
    """Convenience constructor from lists of pairs."""
    r_vec = [0] * (n * n)
    s_vec = [0] * (n * n)
    for x, y in r_pairs:
        if not (0 <= x < n and 0 <= y < n):
            raise ValueError(f"pair ({x}, {y}) out of bounds for n={n}")
        r_vec[x * n + y] += 1
    for x, y in s_pairs:
        if not (0 <= x < n and 0 <= y < n):
            raise ValueError(f"pair ({x}, {y}) out of bounds for n={n}")
        s_vec[x * n + y] += 1
    rec_tuple = tuple(record)
    for x, y in rec_tuple:
        if not (0 <= x < n and 0 <= y < n):
            raise ValueError(f"leftover ({x}, {y}) out of bounds for n={n}")
    return OrderedState(n, tuple(r_vec), tuple(s_vec), rec_tuple)


def add_term(st: OrderedState) -> OrderedState:
    """Add a new term. Existing relations and record are preserved on terms 0..n-1."""
    n = st.n
    new_n = n + 1
    new_r = [0] * (new_n * new_n)
    new_s = [0] * (new_n * new_n)
    for x in range(n):
        for y in range(n):
            new_r[x * new_n + y] = st.r[x * n + y]
            new_s[x * new_n + y] = st.s[x * n + y]
    return OrderedState(new_n, tuple(new_r), tuple(new_s), st.record)


def add_assertion(st: OrderedState, rel: str, x: int, y: int) -> OrderedState:
    """Directly add assertion x(rel)y. Leftover record is unchanged."""
    if not (0 <= x < st.n and 0 <= y < st.n):
        raise ValueError(f"terms ({x}, {y}) out of bounds for n={st.n}")
    if rel not in RELATIONS:
        raise ValueError(f"invalid relation: {rel}")
    idx = x * st.n + y
    if rel == "r":
        new_r = list(st.r)
        new_r[idx] += 1
        return OrderedState(st.n, tuple(new_r), st.s, st.record)
    else:
        new_s = list(st.s)
        new_s[idx] += 1
        return OrderedState(st.n, st.r, tuple(new_s), st.record)


def remove_assertion(st: OrderedState, rel: str, x: int, y: int) -> OrderedState:
    """Remove assertion x(rel)y and append (x, y) to the leftover record."""
    if not (0 <= x < st.n and 0 <= y < st.n):
        raise ValueError(f"terms ({x}, {y}) out of bounds for n={st.n}")
    if rel not in RELATIONS:
        raise ValueError(f"invalid relation: {rel}")
    idx = x * st.n + y
    if rel == "r":
        if st.r[idx] == 0:
            raise ValueError(f"cannot remove non-asserted pair ({x}, {y}) in r")
        new_r = list(st.r)
        new_r[idx] -= 1
        return OrderedState(st.n, tuple(new_r), st.s, st.record + ((x, y),))
    else:
        if st.s[idx] == 0:
            raise ValueError(f"cannot remove non-asserted pair ({x}, {y}) in s")
        new_s = list(st.s)
        new_s[idx] -= 1
        return OrderedState(st.n, st.r, tuple(new_s), st.record + ((x, y),))


def admit_top(st: OrderedState, rel: str) -> OrderedState:
    """Admit the most recently recorded leftover (top of stack) into `rel`.

    Removes the last leftover from record and adds the assertion into `rel`.
    """
    if not st.record:
        raise ValueError("no leftover available to admit")
    if rel not in RELATIONS:
        raise ValueError(f"invalid relation: {rel}")
    x, y = st.record[-1]
    popped_record = st.record[:-1]
    idx = x * st.n + y
    if rel == "r":
        new_r = list(st.r)
        new_r[idx] += 1
        return OrderedState(st.n, tuple(new_r), st.s, popped_record)
    else:
        new_s = list(st.s)
        new_s[idx] += 1
        return OrderedState(st.n, st.r, tuple(new_s), popped_record)


def identify_terms(st: OrderedState, u: int, v: int) -> OrderedState:
    """Identify terms u and v where 0 <= u < v < n.

    Replaces v by u in assertions and in the leftover record, shifting terms > v down by 1.
    The order of leftovers in the record is preserved.
    """
    if not (0 <= u < v < st.n):
        raise ValueError(f"invalid identification pair: {u}, {v} for n={st.n}")

    def remap(t: int) -> int:
        if t == v:
            return u
        return t - 1 if t > v else t

    new_n = st.n - 1
    new_r = [0] * (new_n * new_n)
    new_s = [0] * (new_n * new_n)
    n = st.n
    for x in range(n):
        for y in range(n):
            nx = remap(x)
            ny = remap(y)
            new_r[nx * new_n + ny] += st.r[x * n + y]
            new_s[nx * new_n + ny] += st.s[x * n + y]

    new_record = tuple((remap(x), remap(y)) for x, y in st.record)
    return OrderedState(new_n, tuple(new_r), tuple(new_s), new_record)


def perform(st: OrderedState, change: Change) -> OrderedState:
    """Apply a change to `st`."""
    if change.kind is ChangeKind.IDENTIFY:
        return identify_terms(st, change.x, change.y)
    if change.kind is ChangeKind.REMOVE:
        return remove_assertion(st, change.rel, change.x, change.y)
    if change.kind is ChangeKind.ADD_TERM:
        return add_term(st)
    if change.admits:
        return admit_top(st, change.rel)
    return add_assertion(st, change.rel, change.x, change.y)


def rewrite(st: OrderedState, p: Sequence[int]) -> OrderedState:
    """Permute term names according to bijection p: range(n) -> range(n).

    p[i] is the new name of term i.
    Assertions and the ordered leftover sequence have their endpoints renamed.
    The leftover sequence order is unchanged.
    """
    n = st.n
    if len(p) != n:
        raise ValueError("permutation length must match n")
    new_r = [0] * (n * n)
    new_s = [0] * (n * n)
    for x in range(n):
        for y in range(n):
            new_r[p[x] * n + p[y]] = st.r[x * n + y]
            new_s[p[x] * n + p[y]] = st.s[x * n + y]
    new_rec = tuple((p[x], p[y]) for x, y in st.record)
    return OrderedState(n, tuple(new_r), tuple(new_s), new_rec)


_CANONICAL_CACHE: dict[OrderedState, OrderedState] = {}


def canonical(st: OrderedState) -> OrderedState:
    """The canonical (least) writing of `st` under all permutations of its terms."""
    if st in _CANONICAL_CACHE:
        return _CANONICAL_CACHE[st]
    if st.n <= 1:
        _CANONICAL_CACHE[st] = st
        return st

    n = st.n
    best: tuple[tuple[int, ...], tuple[int, ...], tuple[tuple[int, int], ...]] | None = None
    best_state: OrderedState | None = None

    for p in itertools.permutations(range(n)):
        cand = rewrite(st, p)
        rep = (cand.r, cand.s, cand.record)
        if best is None or rep < best:
            best = rep
            best_state = cand

    assert best_state is not None
    _CANONICAL_CACHE[st] = best_state
    return best_state


def same(a: OrderedState, b: OrderedState) -> bool:
    """Check if states a and b differ only in how their terms are written."""
    return a.n == b.n and canonical(a) == canonical(b)


def clear_canonical_cache() -> None:
    """Clear the canonicalization cache."""
    _CANONICAL_CACHE.clear()


def changes(st: OrderedState) -> tuple[Change, ...]:
    """Enumerate every legal change on `st`, fewest additions first.

    Order:
    1. Identifications: (0 additions)
    2. Removals: in r, then s (0 additions)
    3. Add term: (1 addition: 1 term)
    4. Direct additions: in r, then s (1 addition: 1 assertion)
    5. Admissions: admit top leftover into r, then s (1 addition: 1 assertion)
    """
    out: list[Change] = []
    n = st.n

    # 1. Identifications
    for x in range(n):
        for y in range(x + 1, n):
            out.append(Change(ChangeKind.IDENTIFY, "", x, y))

    # 2. Removals
    for x in range(n):
        for y in range(n):
            if st.r[x * n + y] > 0:
                out.append(Change(ChangeKind.REMOVE, "r", x, y))
    for x in range(n):
        for y in range(n):
            if st.s[x * n + y] > 0:
                out.append(Change(ChangeKind.REMOVE, "s", x, y))

    # 3. Add term
    out.append(Change(ChangeKind.ADD_TERM))

    # 4. Direct additions
    for x in range(n):
        for y in range(n):
            out.append(Change(ChangeKind.ADD_ASSERTION, "r", x, y, False))
    for x in range(n):
        for y in range(n):
            out.append(Change(ChangeKind.ADD_ASSERTION, "s", x, y, False))

    # 5. Admissions: ONLY the most recently recorded leftover (top of stack)
    if st.record:
        top_x, top_y = st.record[-1]
        out.append(Change(ChangeKind.ADD_ASSERTION, "r", top_x, top_y, True))
        out.append(Change(ChangeKind.ADD_ASSERTION, "s", top_x, top_y, True))

    return tuple(out)


def attempt_counts(st: OrderedState) -> tuple[int, int, int]:
    """Count (total_changes, direct_additions, admissions).

    Total = C(n, 2) + asserted_r + asserted_s + 1 + 2*n^2 + (2 if record else 0).
    """
    n = st.n
    distinct_r = sum(1 for v in st.r if v > 0)
    distinct_s = sum(1 for v in st.s if v > 0)
    adm_count = 2 if st.record else 0
    direct_adds = 1 + 2 * n * n
    total = comb(n, 2) + distinct_r + distinct_s + direct_adds + adm_count
    return total, direct_adds, adm_count


@dataclass
class ExplorationResult:
    """Summary of exploration from empty state."""

    start: OrderedState
    bound: int
    rounds: int
    depth: dict[OrderedState, int]
    new_per_round: list[int]
    attempts_per_round: list[int]
    admissions_per_round: list[int]
    frontier: list[tuple[OrderedState, Change]]


def explore(start: OrderedState, bound: int, rounds: int = 6) -> ExplorationResult:
    """Breadth-first exploration from `start`, bounding term count to `bound`."""
    root = canonical(start)
    depth: dict[OrderedState, int] = {root: 0}
    wave = [root]
    new_per_round = [1]
    attempts_per_round = [0]
    admissions_per_round = [0]
    frontier: list[tuple[OrderedState, Change]] = []
    total_attempts = 0
    total_admissions = 0

    for _ in range(1, rounds + 1):
        found: list[OrderedState] = []
        for st in wave:
            for ch in changes(st):
                total_attempts += 1
                if ch.admits:
                    total_admissions += 1
                out = perform(st, ch)
                if out.n > bound:
                    frontier.append((st, ch))
                else:
                    c_out = canonical(out)
                    if c_out not in depth:
                        depth[c_out] = len(new_per_round)
                        found.append(c_out)
        attempts_per_round.append(total_attempts)
        admissions_per_round.append(total_admissions)
        # Canonical sort for deterministic progression
        wave = sorted(found, key=lambda s: (s.n, s.r, s.s, s.record))
        new_per_round.append(len(wave))

    return ExplorationResult(
        start=root,
        bound=bound,
        rounds=rounds,
        depth=depth,
        new_per_round=new_per_round,
        attempts_per_round=attempts_per_round,
        admissions_per_round=admissions_per_round,
        frontier=frontier,
    )


def compare_quotients(ordered_states: Iterable[OrderedState]) -> dict[str, Any]:
    """Compare the ordered state quotient with sixteenth's quotient.

    Groups ordered canonical states by their sixteenth canonical form.
    Returns:
    - total_ordered: number of distinct ordered canonical states
    - total_sixteenth: number of distinct sixteenth canonical states
    - split_classes: mapping of sixteenth canonical states to the list of distinct
      ordered states that project to them
    - num_split_classes: count of sixteenth states having > 1 ordered preimage
    """
    groups: dict[RState, list[OrderedState]] = defaultdict(list)
    for st in ordered_states:
        c_st = canonical(st)
        sixteenth_equiv = canonical16(c_st.to_sixteenth_state())
        groups[sixteenth_equiv].append(c_st)

    # Filter to split classes
    splits = {k: v for k, v in groups.items() if len(v) > 1}

    return {
        "total_ordered": len(list(ordered_states)),
        "total_sixteenth": len(groups),
        "split_classes": splits,
        "num_split_classes": len(splits),
    }


def find_minimal_quotient_witness() -> tuple[OrderedState, OrderedState]:
    """Return the minimal pair of reachable states demonstrating quotient refinement.

    Both states have:
    - 2 terms
    - 0 assertions
    - 2 recorded leftovers: (0, 0) and (0, 1)
    - State A record: ((0, 0), (0, 1)) -> top is (0, 1)
    - State B record: ((0, 1), (0, 0)) -> top is (0, 0)
    They have identical sixteenth count projection {(0,0):1, (0,1):1},
    identical sixteenth canonical forms, but distinct ordered canonical forms
    and disjoint admissible admission pairs.
    """
    st_a = make_state(2, (), (), record=((0, 0), (0, 1)))
    st_b = make_state(2, (), (), record=((0, 1), (0, 0)))
    return canonical(st_a), canonical(st_b)

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation/test_derivation.py`
- sha256: `542763fce8487a21a4ffa1bdf3928162f7e67dc0b394a7de8bd5c320a844f1e2`
- words: 1411

```python
"""Tests for Problem 08 derivation (record-order).

Verifies:
1. LIFO admission stack order and blocking of earlier leftovers.
2. Reachability branching producing states with identical sixteenth counts but different order.
3. Term identification remapping endpoints across the ordered sequence.
4. Projection to sixteenth's counted record and quotient refinement.
5. Exploration, change enumeration, and gate compliance.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path
import sys
import pytest

# Dynamically load model.py from the current directory
MODEL_PATH = Path(__file__).resolve().parent / "model.py"
spec = importlib.util.spec_from_file_location("model", MODEL_PATH)
assert spec is not None and spec.loader is not None
model = importlib.util.module_from_spec(spec)
sys.modules["model"] = model
spec.loader.exec_module(model)

Change = model.Change
ChangeKind = model.ChangeKind
OrderedState = model.OrderedState
add_assertion = model.add_assertion
add_term = model.add_term
admit_top = model.admit_top
attempt_counts = model.attempt_counts
canonical = model.canonical
canonical16 = model.canonical16
changes = model.changes
clear_canonical_cache = model.clear_canonical_cache
compare_quotients = model.compare_quotients
empty_state = model.empty_state
explore = model.explore
find_minimal_quotient_witness = model.find_minimal_quotient_witness
identify_terms = model.identify_terms
make_state = model.make_state
perform = model.perform
remove_assertion = model.remove_assertion
rewrite = model.rewrite
same = model.same


def test_empty_and_basic_state() -> None:
    st = empty_state()
    assert st.n == 0
    assert st.size == 0
    assert st.record_len == 0
    assert not st.has_leftover
    assert st.top_leftover is None
    assert st.written() == "empty state"
    assert st.to_sixteenth_counts() == ()

    # Validation errors
    with pytest.raises(ValueError, match="term count cannot be negative"):
        OrderedState(-1, (), (), ())
    with pytest.raises(ValueError, match="relation vectors must have length"):
        OrderedState(1, (0,), (0, 0), ())
    with pytest.raises(ValueError, match="multiplicities cannot be negative"):
        OrderedState(1, (-1,), (0,), ())
    with pytest.raises(ValueError, match="multiplicities cannot be negative"):
        OrderedState(1, (0,), (-1,), ())
    with pytest.raises(ValueError, match="out of range"):
        OrderedState(1, (0,), (0,), ((0, 1),))


def test_make_state_and_properties() -> None:
    st = make_state(2, r_pairs=[(0, 1), (0, 1)], s_pairs=[(1, 0)], record=[(0, 0), (1, 1)])
    assert st.n == 2
    assert st.size == 2 + 2 + 1  # 2 terms + 2 in r + 1 in s
    assert st.record_len == 2
    assert st.has_leftover
    assert st.top_leftover == (1, 1)
    assert st.mult_of("r", 0, 1) == 2
    assert st.mult_of("s", 1, 0) == 1
    assert st.mult_of("r", 1, 0) == 0
    assert st.mult_of("r", 9, 9) == 0  # out of bounds returns 0
    with pytest.raises(ValueError, match="invalid relation"):
        st.mult_of("q", 0, 1)
    assert "0r1(2)" in st.written()
    assert "1s0" in st.written()
    assert "0ℓ0 1ℓ1" in st.written()
    assert st.key() == "2#r:0200#s:0010#rec:0-0.1-1"

    # Validation errors in make_state
    with pytest.raises(ValueError, match="out of bounds"):
        make_state(2, r_pairs=[(2, 0)])
    with pytest.raises(ValueError, match="out of bounds"):
        make_state(2, s_pairs=[(0, 2)])
    with pytest.raises(ValueError, match="out of bounds"):
        make_state(2, record=[(0, 2)])


def test_changes_dataclass() -> None:
    c_term = Change(ChangeKind.ADD_TERM)
    assert c_term.additions == (1, 0)
    assert c_term.written() == "add term"

    c_add = Change(ChangeKind.ADD_ASSERTION, "r", 0, 1, False)
    assert c_add.additions == (0, 1)
    assert c_add.written() == "add 0r1"

    c_adm = Change(ChangeKind.ADD_ASSERTION, "s", 0, 1, True)
    assert c_adm.additions == (0, 1)
    assert c_adm.written() == "admit top leftover 0ℓ1 into s"

    c_id = Change(ChangeKind.IDENTIFY, "", 0, 1)
    assert c_id.additions == (0, 0)
    assert c_id.written() == "identify 0 and 1"

    c_rem = Change(ChangeKind.REMOVE, "s", 0, 0)
    assert c_rem.additions == (0, 0)
    assert c_rem.written() == "remove 0s0"

    with pytest.raises(ValueError, match="relation must be 'r' or 's'"):
        Change(ChangeKind.REMOVE, "invalid", 0, 0)
    with pytest.raises(ValueError, match="identifications and term additions name no relation"):
        Change(ChangeKind.ADD_TERM, "r")
    with pytest.raises(ValueError, match="only an assertion addition can be an admission"):
        Change(ChangeKind.REMOVE, "r", 0, 0, admits=True)


def test_transitions_add_remove_admit() -> None:
    s0 = empty_state()
    s1 = add_term(s0)
    assert s1.n == 1
    s2 = add_term(s1)
    assert s2.n == 2

    # Add assertion
    s3 = add_assertion(s2, "r", 0, 1)
    assert s3.mult_of("r", 0, 1) == 1
    s4 = add_assertion(s3, "s", 0, 1)
    assert s4.mult_of("s", 0, 1) == 1

    # Remove assertion
    s5 = remove_assertion(s4, "r", 0, 1)
    assert s5.mult_of("r", 0, 1) == 0
    assert s5.record == ((0, 1),)

    s6 = remove_assertion(s5, "s", 0, 1)
    assert s6.mult_of("s", 0, 1) == 0
    assert s6.record == ((0, 1), (0, 1))

    # Error handling
    with pytest.raises(ValueError, match="out of bounds"):
        add_assertion(s2, "r", 5, 0)
    with pytest.raises(ValueError, match="invalid relation"):
        add_assertion(s2, "x", 0, 0)
    with pytest.raises(ValueError, match="cannot remove non-asserted pair"):
        remove_assertion(s2, "r", 0, 1)
    with pytest.raises(ValueError, match="cannot remove non-asserted pair"):
        remove_assertion(s2, "s", 0, 1)
    with pytest.raises(ValueError, match="out of bounds"):
        remove_assertion(s2, "r", 9, 0)
    with pytest.raises(ValueError, match="invalid relation"):
        remove_assertion(s2, "z", 0, 0)

    # Admit top
    s7 = admit_top(s6, "r")
    assert s7.mult_of("r", 0, 1) == 1
    assert s7.record == ((0, 1),)

    s8 = admit_top(s7, "s")
    assert s8.mult_of("s", 0, 1) == 1
    assert s8.record == ()

    with pytest.raises(ValueError, match="no leftover available to admit"):
        admit_top(s8, "r")
    with pytest.raises(ValueError, match="invalid relation"):
        admit_top(s6, "x")


def test_lifo_admission_blocking() -> None:
    """Verify that earlier recorded leftovers cannot be admitted until later ones are admitted."""
    s = make_state(2)
    s = add_assertion(s, "r", 0, 0)
    s = add_assertion(s, "r", 0, 1)

    # Remove 0r0 first, then 0r1
    s = remove_assertion(s, "r", 0, 0)  # leaves (0, 0)
    s = remove_assertion(s, "r", 0, 1)  # leaves (0, 1)
    assert s.record == ((0, 0), (0, 1))

    # The available admission changes from changes(s)
    ch_list = changes(s)
    admissions = [c for c in ch_list if c.admits]
    assert len(admissions) == 2
    # Both admissions must admit (0, 1), not (0, 0)
    assert all((c.x, c.y) == (0, 1) for c in admissions)

    # Admitting into r pops (0, 1) and enables (0, 0)
    s_next = perform(s, admissions[0])
    assert s_next.record == ((0, 0),)
    next_admissions = [c for c in changes(s_next) if c.admits]
    assert len(next_admissions) == 2
    assert all((c.x, c.y) == (0, 0) for c in next_admissions)


def test_identify_preserves_leftover_order_and_remaps() -> None:
    s = make_state(3, record=[(0, 2), (2, 1), (1, 0)])
    # Identify 1 and 2
    s_id = identify_terms(s, 1, 2)
    assert s_id.n == 2
    # In original: (0, 2), (2, 1), (1, 0)
    # term 2 maps to 1, term 1 stays 1, term 0 stays 0
    # Expected remapped record: ((0, 1), (1, 1), (1, 0))
    assert s_id.record == ((0, 1), (1, 1), (1, 0))

    # Error handling
    with pytest.raises(ValueError, match="invalid identification pair"):
        identify_terms(s, 2, 1)
    with pytest.raises(ValueError, match="invalid identification pair"):
        identify_terms(s, 0, 5)


def test_rewrite_and_canonical() -> None:
    clear_canonical_cache()
    s = make_state(2, r_pairs=[(0, 1)], record=[(1, 0)])
    # Permutation (1, 0) swaps term 0 and term 1
    s_swapped = rewrite(s, (1, 0))
    assert s_swapped.mult_of("r", 1, 0) == 1
    assert s_swapped.record == ((0, 1),)

    assert same(s, s_swapped)
    assert canonical(s) == canonical(s_swapped)

    with pytest.raises(ValueError, match="permutation length must match n"):
        rewrite(s, (0,))


def test_minimal_quotient_witness() -> None:
    """Validate the minimal witness that refutes the falsifier."""
    w1, w2 = find_minimal_quotient_witness()
    assert w1.n == 2 and w2.n == 2
    assert w1.record == ((0, 0), (0, 1))
    assert w2.record == ((0, 1), (0, 0))

    # In the ordered model, they are distinct results
    assert not same(w1, w2)

    # In sixteenth, they project to the same counted state
    assert w1.to_sixteenth_counts() == (1, 1, 0, 0)
    assert w2.to_sixteenth_counts() == (1, 1, 0, 0)
    s16_1 = w1.to_sixteenth_state()
    s16_2 = w2.to_sixteenth_state()
    assert canonical16(s16_1) == canonical16(s16_2)

    # Admissible sets are strictly disjoint
    adm_w1 = {(c.x, c.y) for c in changes(w1) if c.admits}
    adm_w2 = {(c.x, c.y) for c in changes(w2) if c.admits}
    assert adm_w1 == {(0, 1)}
    assert adm_w2 == {(0, 0)}
    assert adm_w1.isdisjoint(adm_w2)


def test_attempt_counts_and_order() -> None:
    s = make_state(2, r_pairs=[(0, 0)], record=[(0, 1)])
    total, direct, adm = attempt_counts(s)
    ch = changes(s)
    assert len(ch) == total
    assert sum(1 for c in ch if c.kind in (ChangeKind.ADD_TERM, ChangeKind.ADD_ASSERTION) and not c.admits) == direct
    assert sum(1 for c in ch if c.admits) == adm == 2

    # Empty state counts
    s_empty = empty_state()
    tot_e, dir_e, adm_e = attempt_counts(s_empty)
    assert tot_e == 1
    assert dir_e == 1
    assert adm_e == 0
    assert len(changes(s_empty)) == 1


def test_exploration_and_quotient_comparison() -> None:
    start = empty_state()
    res = explore(start, bound=2, rounds=6)
    assert len(res.new_per_round) == 7
    assert res.new_per_round[0] == 1  # empty state
    assert res.new_per_round[1] == 1  # 1 term
    assert sum(res.new_per_round) == len(res.depth)
    assert len(res.frontier) > 0  # adding 3rd term leaves bound=2

    # Compare quotients
    comp = compare_quotients(res.depth.keys())
    assert comp["total_ordered"] == len(res.depth)
    assert comp["total_sixteenth"] < comp["total_ordered"]
    assert comp["num_split_classes"] > 0

    # Ensure minimal witness states are present in explored set
    w1, w2 = find_minimal_quotient_witness()
    assert w1 in res.depth
    assert w2 in res.depth
    assert res.depth[w1] == 6
    assert res.depth[w2] == 6


def test_evidence_generation_and_check(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    EVIDENCE_PATH = Path(__file__).resolve().parent / "evidence.py"
    spec_ev = importlib.util.spec_from_file_location("evidence", EVIDENCE_PATH)
    assert spec_ev is not None and spec_ev.loader is not None
    evidence = importlib.util.module_from_spec(spec_ev)
    sys.modules["evidence"] = evidence
    spec_ev.loader.exec_module(evidence)

    # Test generation
    s_data, w_data, b_data = evidence.generate_evidence_data()
    assert s_data["problem"] == "08-record-order"
    assert w_data["comparison"]["counts_identical"]
    assert b_data["branch1"]["matches_witness1"]
    assert b_data["branch2"]["matches_witness2"]

    # Test write_evidence and check_evidence
    evidence.write_evidence(tmp_path)
    assert evidence.check_evidence(tmp_path)

    # Test check failure on missing file
    (tmp_path / "summary.json").unlink()
    assert not evidence.check_evidence(tmp_path)

    # Test check failure on byte mismatch
    evidence.write_evidence(tmp_path)
    (tmp_path / "summary.json").write_bytes(b"corrupted data")
    assert not evidence.check_evidence(tmp_path)

    # Test main CLI
    ev_dir = Path(__file__).resolve().parent / "evidence"
    monkeypatch.setattr(sys, "argv", ["evidence.py", "--check", "--out", str(ev_dir)])
    assert evidence.main() == 0

    monkeypatch.setattr(sys, "argv", ["evidence.py", "--out", str(tmp_path)])
    assert evidence.main() == 0

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation/__init__.py.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/08-record-order/derivation/__init__.py`
- sha256: `baa287f4ec8df4f9fae3696913dd57c3abb6112757d0dc1200e7172ff9f623bb`
- words: 5

```python
"""Problem 08 derivation package: record-order."""

```
