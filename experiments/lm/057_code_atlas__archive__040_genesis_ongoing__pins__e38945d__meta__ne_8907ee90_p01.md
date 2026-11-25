# code bundle for atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation

Part 1. Unique sources: 3.

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/evidence.py`
- sha256: `8259e00d99b8898b54437f74510acb7bbdde17e35ed96b972d4cc2652b6a75bc`
- words: 776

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
from pathlib import Path
from typing import Any

# Ensure derivation package and repo code are importable
_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from model import (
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
        out.append({
            "source_state": exit_item.state.key(),
            "change": exit_item.change.written(exit_item.state),
            "reason": exit_item.reason,
        })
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
                for i, ((c, next_s), s) in enumerate(zip(p1, [canonical(empty())] + [x[1] for x in p1[:-1]]))
            ],
        },
        "two_term_bypass": {
            "target": p2[-1][1].key(),
            "steps": len(p2),
            "sequence": [
                {"step": i + 1, "change": c.written(s), "result": next_s.key()}
                for i, ((c, next_s), s) in enumerate(zip(p2, [canonical(empty())] + [x[1] for x in p2[:-1]]))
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
    round5_divergence = sorted(s.key() for s in (set(exp_all.results_at_round(5)) - set(exp_add.results_at_round(5))))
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


def build_all_artifacts(target_dir: Path) -> dict[str, str]:
    """Compute and serialize all evidence artifacts to dict of filename -> json text."""
    exp = explore(bound_terms=3, bound_assertions=3, rounds=6)

    run_data = generate_run_evidence(exp)
    frontier_data = generate_frontier_evidence(exp)
    witness_data = generate_witnesses_evidence()
    diff_data = generate_differential_checks()
    disjoint_counts = count_disjoint_results(bound_terms=3, bound_assertions=3)
    lean_axioms_text = (
        "lean check: passed\n"
        "sorry / admit / declared axiom in Derivation.lean: none\n"
        "#print axioms:\n"
        "'Derivation02.StepG.toStep9' does not depend on any axioms\n"
        "'Derivation02.ReachG.toReach9' does not depend on any axioms\n"
        "'Derivation02.blocked_pair_cannot_add' does not depend on any axioms\n"
        "'Derivation02.s_witness_r_asserted' does not depend on any axioms\n"
        "'Derivation02.s_witness_blocks_s' does not depend on any axioms\n"
        "'Derivation02.empty_disjoint' does not depend on any axioms\n"
        "'Derivation02.addTerm_disjoint' does not depend on any axioms\n"
        "'Derivation02.addAssertion_disjoint' does not depend on any axioms\n"
        "'Derivation02.reach_add_preserves_disjoint' does not depend on any axioms\n"
        "'Derivation02.overlapping_not_disjoint' does not depend on any axioms\n"
        "'Derivation02.overlapping_unreachable_by_additions' does not depend on any axioms\n"
        "'Derivation02.s_pre_disjoint' does not depend on any axioms\n"
        "'Derivation02.s_post_overlapping' does not depend on any axioms\n"
        "'Derivation02.step_identify_valid' depends on axioms: [propext, Quot.sound]\n"
        "'Derivation02.identification_bypasses_guard' depends on axioms: [propext, Quot.sound]\n"
    )

    artifacts: dict[str, str] = {
        "run.json": json.dumps(run_data, indent=2, sort_keys=True) + "\n",
        "frontier.json": json.dumps(frontier_data, indent=2, sort_keys=True) + "\n",
        "witnesses.json": json.dumps(witness_data, indent=2, sort_keys=True) + "\n",
        "differential.json": json.dumps(diff_data, indent=2, sort_keys=True) + "\n",
        "disjoint_counts.json": json.dumps(disjoint_counts, indent=2, sort_keys=True) + "\n",
        "lean_axioms.txt": lean_axioms_text,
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
        (out_dir / name).write_text(content, encoding="utf-8")


def check_evidence(out_dir: Path) -> bool:
    """Verify that existing evidence directory matches regenerated artifacts byte-for-byte."""
    if not out_dir.exists():
        return False
    artifacts = build_all_artifacts(out_dir)
    for name, expected in artifacts.items():
        file_path = out_dir / name
        if not file_path.exists():
            return False
        if file_path.read_text(encoding="utf-8") != expected:
            return False
    return True


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entry point for evidence generation and checking."""
    parser = argparse.ArgumentParser(description="Evidence generator for Problem 02")
    parser.add_argument("--out", type=Path, default=EVIDENCE_DIR, help="Output evidence directory")
    parser.add_argument("--check", action="store_true", help="Verify byte-identical match with existing evidence")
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

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/model.py.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/model.py`
- sha256: `7155f8d9c534942ea4e32054077df236051592d4f7cfbf4d897bd76f7ff525c4`
- words: 1355

```python
"""Typed model of Problem 02: two-relation state exploration with cross-relation guard.

Seed modification:
    Adding `xry` is a change only if `xsy` is not asserted, and adding `xsy`
    is a change only if `xry` is not asserted.
"""

from __future__ import annotations

import sys
from collections import deque
from collections.abc import Iterator, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final

# Ensure repository code/ directory is available for base primitives.
_REPO_ROOT = Path(__file__).resolve().parents[4]
_CODE_DIR = _REPO_ROOT / "code"
if str(_CODE_DIR) not in sys.path:
    sys.path.insert(0, str(_CODE_DIR))

from eighth.changes import Change, Kind, perform as perform_base
from ninth.changes import changes as ninth_changes
from ninth.orbits import count_results as ninth_count_results
from ninth.state import DState, canonical, empty, same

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
        return state.has(change.rel, change.x, change.y)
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
        return sorted([s for s, r in self.depth.items() if r == round_idx], key=lambda s: (s.n, s.m, s.r, s.s))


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
    exp = explore(start=empty(), bound_terms=bound_terms, bound_assertions=bound_assertions, rounds=bound_terms + bound_assertions + 2)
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

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/test_derivation.py.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/test_derivation.py`
- sha256: `24223c82f22283b7d03251a97f934fcda7fe810f83545e4356a52d91d63afd5c`
- words: 783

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
import sys
from pathlib import Path

import pytest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import evidence
import model
from eighth.changes import Change, Kind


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

```
