# code bundle for loose/atlas/archive/040_genesis_ongoing

Part 2. Unique sources: 171.

## `atlas/archive/040_genesis_ongoing/research/twentythird/scratch_check.py.md`

- original: `atlas/archive/040_genesis_ongoing/research/twentythird/scratch_check.py`
- sha256: `f73e8be03b8ef0e9ceb93e9cc8a8531260a4c9175064c2f4c34ccd9075eac918`
- words: 606

```python
"""Scratch checks of the twenty-third seed's arithmetic (not evidence).

Run from the repository root: `python research/twentythird/scratch_check.py`.
"""

from __future__ import annotations

import itertools
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code"))

Table = tuple[int, ...]


def shift(n: int, e: Table, g: tuple[int, ...]) -> Table:
    return tuple(e[x * n + y] + g[x] - g[y] for x in range(n) for y in range(n))


def weight(e: Table) -> int:
    return sum(abs(v) for v in e)


def descent(n: int, e: Table) -> tuple[int, ...]:
    g = [0] * n
    cur = weight(e)
    while True:
        best = None
        for mask in range(1, (1 << n) - 1):
            h = tuple(g[x] + ((mask >> x) & 1) for x in range(n))
            w = weight(shift(n, e, h))
            if w < cur:
                best = (w, h)
                break
        if best is None:
            return tuple(g)
        cur, g = best[0], list(best[1])


def brute(n: int, e: Table, box: int) -> int:
    best = weight(e)
    for rest in itertools.product(range(-box, box + 1), repeat=n - 1):
        g = (0, *rest)
        best = min(best, weight(shift(n, e, g)))
    return best


def three_closed(e: Table) -> int:
    n = 3
    loops = sum(abs(e[x * n + x]) for x in range(3))
    pairs = [(0, 1), (1, 2), (2, 0)]
    s = [e[x * n + y] + e[y * n + x] for x, y in pairs]
    t = sum(e[x * n + y] for x, y in pairs)
    p = sum(max(v, 0) for v in s)
    q = sum(max(-v, 0) for v in s)
    dist = max(0, t - p, -q - t)
    return loops + sum(abs(v) for v in s) + 2 * dist


def main() -> None:
    rng = random.Random(1)
    for n in (2, 3, 4):
        for _ in range(300):
            e = tuple(rng.randint(-3, 3) for _ in range(n * n))
            d = weight(shift(n, e, descent(n, e)))
            m = max(abs(v) for v in e)
            b = brute(n, e, (n - 1) * m + 1)
            assert d == b, (n, e, d, b)
            if n == 3:
                assert d == three_closed(e), (e, d, three_closed(e))
            if n == 2:
                assert d == abs(e[0]) + abs(e[3]) + abs(e[1] + e[2])
    print("descent == search, closed forms agree")
    # four-term witness: no single term (raise x or raise all but x) lowers, but some set does
    n = 4
    off = [(x, y) for x in range(n) for y in range(n) if x != y]
    found = None
    for total in range(1, 6):
        for support in itertools.combinations(range(len(off)), total):
            # multiplicity one on each chosen pair, every sign
            for signs in itertools.product((1, -1), repeat=total):
                e = [0] * 16
                for (i, sg) in zip(support, signs):
                    x, y = off[i]
                    e[x * n + y] = sg
                et = tuple(e)
                w = weight(et)
                single = [1 << x for x in range(n)] + [((1 << n) - 1) ^ (1 << x) for x in range(n)]
                if any(weight(shift(n, et, tuple((m >> x) & 1 for x in range(n)))) < w for m in single):
                    continue
                if weight(shift(n, et, descent(n, et))) < w:
                    found = et
                    break
            if found:
                break
        if found:
            break
    print("smallest four-term witness (multiplicities one):", found, "weight", weight(found) if found else None)
    # two-term counts
    for t in range(0, 8):
        pts = set()
        for d0 in range(-t, t + 1):
            for d1 in range(-t, t + 1):
                for s in range(-t, t + 1):
                    if abs(d0) + abs(d1) + abs(s) == t:
                        pts.add(min((d0, d1, s), (d1, d0, s)))
        want = 1 if t == 0 else 2 * t * t + t + 1
        assert len(pts) == want, (t, len(pts), want)
    print("two-term counts 2t^2+t+1")


if __name__ == "__main__":
    main()

```

## `atlas/archive/040_genesis_ongoing/research/twentythird/try_audit.py.md`

- original: `atlas/archive/040_genesis_ongoing/research/twentythird/try_audit.py`
- sha256: `ba9681a5f1200b9ce98749f43948073f6853888871ee412d2988a0a562ae9bdd`
- words: 78

```python
"""Scratch: run the audit and print the non-empty disagreement lists (not evidence)."""

from __future__ import annotations

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code"))

from twentythird.evidence import audit  # noqa: E402


def main() -> None:
    args = [int(a) for a in sys.argv[1:]] or [2, 4, 4]
    t0 = time.time()
    check = audit(*args)
    print("clean", check.clean(), round(time.time() - t0, 1), "s")
    for name, items in check.as_dict().items():
        if items:
            print(name, len(items), items[:5])


if __name__ == "__main__":
    main()

```

## `atlas/archive/040_genesis_ongoing/research/twentythird/try_counts.py.md`

- original: `atlas/archive/040_genesis_ongoing/research/twentythird/try_counts.py`
- sha256: `a559c7377673b00d350657844f7451abd9ddff9ffc190900a2aeb4fd44af9f2e`
- words: 273

```python
"""Scratch: the counts against each other and against the grouped exploration (not evidence)."""

from __future__ import annotations

import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code"))

from twentythird.cost import cost, cost_closed, fewest_states, search_fewest, fewest  # noqa: E402
from twentythird.explore import explore  # noqa: E402
from twentythird.orbits import (  # noqa: E402
    counts_within,
    listing_counts,
    three_term_counts,
    two_term_count,
    two_term_count_by_points,
)


def main() -> None:
    for t in range(8):
        assert two_term_count(t) == two_term_count_by_points(t), t
    print("two-term closed form = listing of points")
    print("two terms listing", listing_counts(2, 6), [two_term_count(t) for t in range(7)])
    t0 = time.time()
    print("three terms", three_term_counts(5), listing_counts(3, 5), round(time.time() - t0, 1))
    for bound, rounds in ((5, 8), (3, 10), (2, 24)):
        t0 = time.time()
        g = explore(bound, rounds)
        t1 = time.time()
        got: dict[str, int] = {}
        bad = 0
        for k, r in g.round_of.items():
            rep = g.representative(k)
            c = cost(rep)
            if c != r:
                bad += 1
            key = f"{k[0]}/{r - k[0]}"
            got[key] = got.get(key, 0) + 1
            cc = cost_closed(rep)
            if cc is not None and cc != c:
                bad += 1
            if len(fewest_states(rep)) < len(g.fewest_members(k)):
                bad += 1
        t2 = time.time()
        want = counts_within(bound, rounds)
        t3 = time.time()
        print(bound, rounds, "results", len(g.round_of), "states", len(g.plain.depth), "bad", bad,
              "counts equal", got == want, "times", round(t1 - t0, 1), round(t2 - t1, 1), round(t3 - t2, 1))
        if got != want:
            for key in sorted(set(got) | set(want)):
                if got.get(key) != want.get(key):
                    print("  ", key, got.get(key), want.get(key))
    g = explore(5, 8)
    small = [g.representative(k) for k in g.round_of if k[0] <= 3]
    t0 = time.time()
    print("search agrees", all(search_fewest(s) == fewest(s) for s in small), len(small), round(time.time() - t0, 1))


if __name__ == "__main__":
    main()

```

## `atlas/archive/040_genesis_ongoing/tests/test_axiom_citations.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_axiom_citations.py`
- sha256: `3d52e20736afb6bd41b49094703591d40c8b6b4febb766d633cea3a0a1749d5a`
- words: 290

```python
"""The citation/report gate bites on a missing Lean-generated receipt."""

from __future__ import annotations

import shutil
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "ci"))

import check_axiom_citations as gate  # noqa: E402


def test_citation_report_gate_is_clean() -> None:
    assert gate.main([]) == 0


def test_missing_cited_report_line_bites_and_restoration_passes(tmp_path: Path) -> None:
    lean = tmp_path / "lean4" / "Second" / "Proof.lean"
    paper = tmp_path / "paper" / "second" / "paper.md"
    ledger = tmp_path / "paper" / "second" / "claim_ledger.md"
    report = tmp_path / "evidence" / "second" / "lean_axioms.txt"
    for path in (lean, paper, ledger, report):
        path.parent.mkdir(parents=True, exist_ok=True)
    lean.write_text("namespace Seed.Second\n@[simp] theorem witness : True := by trivial\nend Seed.Second\n", encoding="utf-8")
    paper.write_text("The proof is `Seed.Second.witness`.\n", encoding="utf-8")
    ledger.write_text("| D1 | witnessed | derived | `Seed.Second.witness` |\n", encoding="utf-8")
    good = "'Seed.Second.witness' does not depend on any axioms\n"
    report.write_text(good, encoding="utf-8")
    assert gate.check(tmp_path, ("second",)) == []
    report.write_text("'Seed.Second.other' does not depend on any axioms\n", encoding="utf-8")
    assert gate.check(tmp_path, ("second",)) == [
        "second: Seed.Second.witness absent from own axiom report"
    ]
    report.write_text(good, encoding="utf-8")
    assert gate.check(tmp_path, ("second",)) == []


def test_real_second_parent_citation_report_line_bites(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Remove F003's actual Reach.legal receipt, then restore it."""
    for source, dest in (
        (REPO / "paper" / "second" / "paper.md", tmp_path / "paper" / "second" / "paper.md"),
        (REPO / "paper" / "second" / "claim_ledger.md", tmp_path / "paper" / "second" / "claim_ledger.md"),
        (REPO / "evidence" / "second" / "lean_axioms.txt", tmp_path / "evidence" / "second" / "lean_axioms.txt"),
    ):
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
    monkeypatch.setattr(gate, "declarations", lambda _root: {"Reach.legal"})
    report = tmp_path / "evidence" / "second" / "lean_axioms.txt"
    good = report.read_text(encoding="utf-8")
    line = next(row for row in good.splitlines(keepends=True) if row.startswith("'Seed.Reach.legal' "))
    assert gate.check(tmp_path, ("second",)) == []
    report.write_text(good.replace(line, "", 1), encoding="utf-8")
    assert gate.check(tmp_path, ("second",)) == [
        "second: Reach.legal absent from own axiom report"
    ]
    report.write_text(good, encoding="utf-8")
    assert gate.check(tmp_path, ("second",)) == []

```

## `atlas/archive/040_genesis_ongoing/tests/test_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_changes.py`
- sha256: `a992ce214ae010dde5b3a82a50ac25818fc786f8144b7b39c4c777de4c708afb`
- words: 823

```python
from __future__ import annotations

from collections.abc import Iterator

import pytest

from xry.changes import (
    AnswerKind,
    Change,
    Kind,
    answers,
    changes,
    identification_map,
    is_build_of,
    obstruction,
    one_term_builds,
    perform,
)
from xry.state import Sameness, State, canonical, given


def legal_states(upto: int) -> Iterator[State]:
    """Every legal state with 1..upto terms, in every writing, names on 0 and 1 % n."""
    for n in range(1, upto + 1):
        for mask in range(1 << (n * n)):
            state = State(n, mask, (0, 1 % n))
            if state.legal:
                yield state


def test_every_change_is_listed_fewest_additions_first() -> None:
    s = State.of(3, [(0, 1), (1, 2)])
    listed = changes(s)
    kinds = [c.kind for c in listed]
    assert kinds == sorted(kinds, key=list(Kind).index)
    assert len(listed) == 3 + 2 + 1 + (9 - 2)
    assert [sum(c.additions) for c in listed] == sorted(sum(c.additions) for c in listed)
    assert Change(Kind.ADD_TERM).additions == (1, 0)
    assert Change(Kind.ADD_ASSERTION, 0, 2).additions == (0, 1)
    assert Change(Kind.REMOVE, 0, 1).additions == (0, 0)


def test_changes_in_words() -> None:
    s = given(True, Sameness.ANCHORED)
    assert Change(Kind.IDENTIFY, 0, 1).written(s) == "identify a and b"
    assert Change(Kind.REMOVE, 1, 0).written(s) == "remove bra"
    assert Change(Kind.ADD_ASSERTION, 0, 0).written(s) == "add ara"
    assert Change(Kind.ADD_TERM).written(s) == "add a term"


def test_identifying_replaces_both_by_one_term_in_every_assertion() -> None:
    assert identification_map(4, 1, 2) == (0, 1, 1, 2)
    s = State.of(4, [(0, 1), (2, 3), (3, 0)], (2, 3))
    out = perform(s, Change(Kind.IDENTIFY, 1, 2))
    assert out.n == 3 and out.pairs == ((0, 1), (1, 2), (2, 0)) and out.names == (1, 2)
    free = perform(State.of(3, [(0, 2)]), Change(Kind.IDENTIFY, 0, 1))
    assert free.pairs == ((0, 1),) and free.names is None
    for bad in ((1, 1), (2, 1), (0, 4), (-1, 2)):
        with pytest.raises(ValueError):
            identification_map(4, *bad)


def test_the_other_three_kinds() -> None:
    s = given(False, Sameness.ANCHORED)
    assert perform(s, Change(Kind.ADD_TERM)) == State.of(3, [(0, 1)], (0, 1))
    assert perform(s, Change(Kind.REMOVE, 0, 1)) == State.of(2, [], (0, 1))
    assert perform(s, Change(Kind.ADD_ASSERTION, 1, 0)) == given(True, Sameness.ANCHORED)
    assert not perform(s, Change(Kind.ADD_ASSERTION, 1, 1)).legal


def test_nothing_else_is_a_change() -> None:
    s = given(False, Sameness.FREE)
    with pytest.raises(ValueError):
        perform(s, Change(Kind.REMOVE, 1, 0))
    with pytest.raises(ValueError):
        perform(s, Change(Kind.ADD_ASSERTION, 0, 1))
    with pytest.raises(ValueError):
        perform(s, Change(Kind.ADD_ASSERTION, 0, 2))
    with pytest.raises(ValueError):
        perform(s, Change(Kind.REMOVE, -1, 0))


def test_obstructed_exactly_when_some_xrx_would_be_asserted() -> None:
    seen = 0
    for state in legal_states(3):
        for change in changes(state):
            blocked = bool(obstruction(state, change))
            assert blocked == (not perform(state, change).legal)
            if change.kind in (Kind.REMOVE, Kind.ADD_TERM):
                assert not blocked
            seen += blocked
    assert seen > 0


def test_obstruction_names_the_assertions_in_the_way() -> None:
    both = given(True, Sameness.FREE)
    assert obstruction(both, Change(Kind.IDENTIFY, 0, 1)) == ((0, 1), (1, 0))
    assert obstruction(given(False, Sameness.FREE), Change(Kind.IDENTIFY, 0, 1)) == ((0, 1),)
    assert obstruction(both, Change(Kind.ADD_ASSERTION, 1, 1)) == ((1, 1),)
    assert obstruction(both, Change(Kind.ADD_TERM)) == ()


def test_answers_to_an_obstructed_identification() -> None:
    s = State.of(3, [(0, 1), (1, 0), (1, 2)], (0, 1))
    change = Change(Kind.IDENTIFY, 0, 1)
    refuse, remove, build = answers(s, change)
    assert refuse.kind is AnswerKind.REFUSE and refuse.result == s and refuse.performed == 0
    assert remove.kind is AnswerKind.REMOVE_OBSTRUCTION and remove.completes
    assert [c.kind for c in remove.further] == [Kind.REMOVE, Kind.REMOVE]
    assert remove.performed == 3
    assert remove.result == State.of(2, [(0, 1)], (0, 0))
    assert build.kind is AnswerKind.BUILD and build.result == s and build.performed == 0
    assert is_build_of(build.result, s, change)


def test_answers_to_adding_xrx() -> None:
    s = given(False, Sameness.ANCHORED)
    change = Change(Kind.ADD_ASSERTION, 0, 0)
    got = answers(s, change)
    assert [a.kind for a in got] == [AnswerKind.REFUSE, AnswerKind.BUILD, AnswerKind.BUILD]
    assert all(a.result.legal for a in got)
    for build in got[1:]:
        assert build.performed == 2 and not build.completes
        assert is_build_of(build.result, s, change)
    assert got[1].result.pairs == ((0, 1), (0, 2))
    assert got[2].result.pairs == ((0, 1), (2, 0))
    with pytest.raises(ValueError):
        answers(s, Change(Kind.ADD_TERM))


def test_removing_the_obstruction_first_or_last_gives_the_same_result() -> None:
    for state in legal_states(3):
        for change in changes(state):
            if change.kind is not Kind.IDENTIFY or not obstruction(state, change):
                continue
            removed_first = answers(state, change)[1].result
            forced = perform(state, change)
            (x,) = forced.loops
            removed_last = perform(forced, Change(Kind.REMOVE, x, x))
            assert removed_first == removed_last


def test_every_build_with_one_added_term() -> None:
    s = State.of(3, [(0, 1), (2, 0)], (0, 1))
    builds = one_term_builds(s, 0)
    assert len(builds) == 3 * 2**2 == len(set(builds))
    change = Change(Kind.ADD_ASSERTION, 0, 0)
    assert all(is_build_of(b, s, change) for b in builds)
    fewest = min(b.m for b in builds)
    assert fewest == s.m + 1
    assert {canonical(b) for b in builds if b.m == fewest} == {
        canonical(a.result) for a in answers(s, change)[1:]
    }
    with pytest.raises(ValueError):
        one_term_builds(s, 3)


def test_what_is_not_a_build() -> None:
    s = given(False, Sameness.ANCHORED)
    add = Change(Kind.ADD_ASSERTION, 0, 0)
    ident = Change(Kind.IDENTIFY, 0, 1)
    good = State.of(3, [(0, 1), (0, 2)], (0, 1))
    assert is_build_of(good, s, add)
    assert not is_build_of(State.of(3, [(0, 1), (0, 2), (2, 2)], (0, 1)), s, add)  # not legal
    assert not is_build_of(good, s, Change(Kind.ADD_TERM))  # nothing was obstructed
    assert not is_build_of(s, s, add)  # no term added
    assert not is_build_of(good, s, ident)  # an identification is answered with no addition
    assert not is_build_of(State.of(3, [(0, 1), (0, 2)], (1, 0)), s, add)  # names moved
    assert not is_build_of(State.of(3, [(0, 2)], (0, 1)), s, add)  # arb was dropped
    assert not is_build_of(State.of(3, [(0, 1), (1, 2)], (0, 1)), s, add)  # wrong image
    assert not is_build_of(State.of(3, [(0, 1)], (0, 1)), s, add)  # xrx is not the image of anything
    assert is_build_of(s, s, ident)

```

## `atlas/archive/040_genesis_ongoing/tests/test_cost.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_cost.py`
- sha256: `d10cf17fa54e3846b06027df700d2f8efb9423860dea5e361287e795f4741fc9`
- words: 293

```python
from __future__ import annotations

import pytest

from xry.cost import (
    cost,
    cost_anchored,
    cost_free,
    cost_free_by_placement,
    destroyed,
    given_size,
    has_two_way,
)
from xry.state import Sameness, State, given


def test_what_is_given_costs_nothing() -> None:
    for sameness in Sameness:
        for bra in (False, True):
            assert cost(given(bra, sameness), bra) == 0
    assert given_size(False) == 3 and given_size(True) == 4


def test_destroyed_givens() -> None:
    with pytest.raises(ValueError):
        destroyed(State.of(2, [(0, 1)]), False)
    arb = State.of(2, [(0, 1)], (0, 1))
    bra = State.of(2, [(1, 0)], (0, 1))
    none = State.of(2, [], (0, 1))
    both = State.of(2, [(0, 1), (1, 0)], (0, 1))
    one = State.of(1, [], (0, 0))
    assert [destroyed(s, False) for s in (arb, bra, none, both, one)] == [0, 1, 1, 0, 2]
    assert [destroyed(s, True) for s in (arb, bra, none, both, one)] == [1, 1, 2, 0, 3]


def test_each_destroyed_given_costs_two() -> None:
    assert cost_anchored(State.of(2, [], (0, 1)), False) == 1
    assert cost_anchored(State.of(2, [(1, 0)], (0, 1)), False) == 2
    assert cost_anchored(State.of(1, [], (0, 0)), False) == 2
    assert cost_anchored(State.of(1, [], (0, 0)), True) == 3
    assert cost_anchored(State.of(2, [], (0, 1)), True) == 2
    assert cost_anchored(State.of(3, [(0, 1), (1, 2)], (0, 1)), False) == 2


def test_free_cost_is_the_best_placement_of_the_names() -> None:
    for n in (1, 2, 3):
        for mask in range(1 << (n * n)):
            state = State(n, mask)
            if not state.legal:
                continue
            for bra in (False, True):
                assert cost_free(state, bra) == cost_free_by_placement(state, bra)
                assert cost(state, bra) == cost_free(state, bra)


def test_free_cost_cases() -> None:
    assert cost_free(State.of(1, []), False) == 2 and cost_free(State.of(1, []), True) == 3
    assert cost_free(State.of(3, []), False) == 2 and cost_free(State.of(3, []), True) == 3
    path = State.of(3, [(0, 1), (1, 2)])
    assert cost_free(path, False) == 2 and cost_free(path, True) == 3
    assert has_two_way(State.of(2, [(0, 1), (1, 0)])) and not has_two_way(path)
    with pytest.raises(ValueError):
        cost_free(State(0, 0), False)
    with pytest.raises(ValueError):
        cost_free_by_placement(State(0, 0), False)

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighteenth.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighteenth.py`
- sha256: `8c8469605fb51b463718c06a0a945b7126b7663deb79417f80416aa7ebebb571`
- words: 554

```python
"""The eighteenth sameness keeps each writing."""

from __future__ import annotations

from pathlib import Path

import pytest

from eighteenth import evidence, explore, writing
from eighteenth.evidence import audit, write_all
from eighteenth.explore import answer_other_writing, explore_written
from eighteenth.writing import (
    aut_size,
    letter_supply,
    orbit,
    orbit_size,
    orbit_splits_factorial,
    same_written,
)
from xry.explore import explore as explore_base
from xry.state import Sameness, State, canonical, given, rewrite


def test_the_swap_of_what_is_given_is_another_writing() -> None:
    start = given(False, Sameness.ANCHORED)
    swapped = rewrite(start, (1, 0))
    assert swapped in orbit(start)
    assert not same_written(start, swapped)
    assert orbit_size(start) == 2 and aut_size(start) == 1
    assert orbit_splits_factorial(start)
    bare = State(start.n, start.mask, None)
    swapped_bare = State(swapped.n, swapped.mask, None)
    assert canonical(bare) == canonical(swapped_bare)


def test_letter_supply_counts_injections() -> None:
    assert letter_supply(2, 1, 25) == 25 * 24
    assert letter_supply(3, 1, 25) == 25 * 24 * 23
    with pytest.raises(ValueError):
        letter_supply(3, 1, 2)
    with pytest.raises(ValueError):
        letter_supply(1, 0, 2)


def test_written_exploration_keeps_more_than_the_base() -> None:
    start = given(False, Sameness.ANCHORED)
    written = explore_written(start, 3, 12)
    base = explore_base(start, 3, 12)
    assert len(written.depth) == 137
    assert len(base.depth) == 109
    assert len({canonical(state) for state in written.depth}) == 109
    classes: dict[State, int] = {}
    for state in written.depth:
        classes[canonical(state)] = classes.get(canonical(state), 0) + 1
    assert sum(1 for count in classes.values() if count > 1) == 28
    assert answer_other_writing(written) == []
    assert written.new_per_round[-1] == 0
    free = explore_written(given(False, Sameness.FREE), 3, 12)
    anchored_bra = explore_written(given(True, Sameness.ANCHORED), 3, 12)
    assert set(written.depth) == set(anchored_bra.depth)
    assert len(free.depth) == 69


def test_audit_records_a_collapse_a_bad_count_and_a_short_round(monkeypatch: pytest.MonkeyPatch) -> None:
    start = given(False, Sameness.ANCHORED)
    other = rewrite(start, (1, 0))
    depth = explore_written(start, 2, 4).depth
    clean = audit(depth, False, start, other)
    assert clean == evidence.WritingCheck([], [], [])
    monkeypatch.setattr(evidence, "same_written", lambda _left, _right: True)
    assert f"{start.key()} = {other.key()}" in audit(depth, False, start, other).writings_called_the_same
    monkeypatch.undo()
    # The base's sameness would call the two writings one result; the key does not.
    monkeypatch.setattr(evidence, "same_written", lambda left, right: canonical(left) == canonical(right))
    assert audit(depth, False, start, other).writings_called_the_same
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "orbit_splits_factorial", lambda _state: False)
    assert start.key() in audit(depth, False, start, other).orbit_formula_fails
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "cost", lambda _state, _bra: 99)
    assert start.key() in audit(depth, False, start, other).rounds_below_the_base_cost


def test_base_count_is_the_same_for_every_writing() -> None:
    start = given(True, Sameness.FREE)
    for state in explore_written(start, 3, 12).depth:
        counts = {evidence.base_count(writing, True) for writing in orbit(state)}
        assert counts == {evidence.base_count(state, True)}


def test_letter_supply_grows_with_every_letter() -> None:
    assert evidence.letter_supply_grows(3, 1)
    assert evidence.letter_supply_grows(1, 1, 1)
    assert not evidence.letter_supply_grows(0, 1, 1)


def test_explore_rejects_a_bad_start_and_an_illegal_outcome(monkeypatch: pytest.MonkeyPatch) -> None:
    start = given(False, Sameness.ANCHORED)
    with pytest.raises(ValueError):
        explore_written(State.of(1, [(0, 0)], (0, 0)), 3, 1)
    with pytest.raises(ValueError):
        explore_written(start, 1, 1)

    def illegal(state: State, change: object) -> State:
        del change
        return State.of(state.n, [(0, 0)], state.names)

    monkeypatch.setattr(explore, "perform", illegal)
    with pytest.raises(RuntimeError):
        explore_written(start, 3, 1)


def test_write_and_check(tmp_path: Path) -> None:
    summary = write_all(tmp_path, 3, 12)
    assert summary["given_orbit"] == 2
    assert summary["anchored_closures_equal_for_both_bra"] is True
    assert summary["free_closures_equal_for_both_bra"] is True
    runs = summary["runs"]
    assert isinstance(runs, list)
    for run in runs:
        assert run["writings_called_the_same"] == run["orbit_formula_fails"] == []
        assert run["rounds_below_the_base_cost"] == []
        assert run["sample_letter_supply_grows"] is True
    excess = [(run["rounds_above_the_base_cost"], run["greatest_excess_over_the_base_cost"]) for run in runs]
    assert excess == [(0, 0), (32, 2), (0, 0), (29, 4)]
    from eighteenth.__main__ import main

    assert main(["--out", str(tmp_path), "--check", "--bound", "3", "--rounds", "12"]) == 0
    assert main(["--out", str(tmp_path / "missing"), "--check"]) == 1


def test_main_writes_and_reports_a_difference(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    from eighteenth.__main__ import main

    out = tmp_path / "eighteenth"
    assert main(["--out", str(out), "--bound", "2", "--rounds", "4"]) == 0
    assert f"wrote {out}" in capsys.readouterr().out
    assert main(["--out", str(out), "--check", "--bound", "2", "--rounds", "4"]) == 0
    (out / "summary.json").write_text("{}\n", encoding="utf-8")
    assert main(["--out", str(out), "--check", "--bound", "2", "--rounds", "4"]) == 1

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighteenth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighteenth_leanreport.py`
- sha256: `3fa75224a8b0a36b727ebfe818242115303abdc14180364add89416452849a65`
- words: 276

```python
"""The eighteenth axiom report refuses a bad build and writes a good one."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from eighteenth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Eighteenth.t' does not depend on any axioms\r\n\r\n'Seed.Eighteenth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Eighteenth").mkdir(parents=True)
    (root / "Eighteenth" / "Writing.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        del cwd
        if list(cmd) == ["lake", "build", "Eighteenth"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Eighteenth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build Eighteenth: passed\n")
    assert "#print axioms (Eighteenth/Axioms.lean):\n'Seed.Eighteenth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Eighteenth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        del cwd
        if list(cmd) == ["lake", "build", "Eighteenth"]:
            return 0, "ok\n"
        return 0, "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "eighteenth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighth_changes.py`
- sha256: `7629c2a15feffe3fc8a7b0cd55637d036d0cebaf553e227602b32d25f2966869`
- words: 302

```python
from __future__ import annotations

from itertools import product
from math import comb

import pytest

from eighth.changes import KINDS, Change, Kind, attempt_counts, changes, is_change, makes_some_loop, perform
from eighth.state import DState, given
from sixth.changes import attempt_counts as attempt_counts_part
from xry.state import Sameness


def test_the_changes_of_what_is_given() -> None:
    g = given(False, Sameness.ANCHORED)
    listed = changes(g)
    assert [c.written(g) for c in listed] == [
        "identify a and b", "remove arb", "add a term",
        "add ara", "add arb", "add bra", "add brb", "add asa", "add asb", "add bsa", "add bsb",
    ]  # fmt: skip
    assert attempt_counts(g) == (11, 3, 2) and len(KINDS) == 4 and all(is_change(c) for c in listed)
    assert Change(Kind.ADD_TERM).additions == (1, 0) and Change(Kind.ADD_ASSERTION, "s", 0, 0).additions == (0, 1)
    assert Change(Kind.IDENTIFY, "", 0, 1).additions == (0, 0)
    assert Change(Kind.REMOVE, "s", 0, 1).part().kind is Kind.REMOVE
    with pytest.raises(ValueError):
        Change(Kind.REMOVE, "", 0, 1)
    with pytest.raises(ValueError):
        Change(Kind.ADD_TERM, "r")
    assert perform(g, Change(Kind.ADD_ASSERTION, "s", 0, 1)) == DState.of(2, [(0, 1)], [(0, 1)], (0, 1))
    assert perform(g, Change(Kind.ADD_TERM)) == DState.of(3, [(0, 1)], [], (0, 1))
    assert perform(g, Change(Kind.IDENTIFY, "", 0, 1)) == DState.of(1, [(0, 0)], [], (0, 0))
    assert perform(g, Change(Kind.REMOVE, "r", 0, 1)) == DState.of(2, [], [], (0, 1))
    assert perform(g, Change(Kind.ADD_ASSERTION, "r", 1, 0)) == given(True, Sameness.ANCHORED)


@pytest.mark.parametrize("n", [1, 2])
def test_attempt_counts_agree_with_the_list_and_the_sixths(n: int) -> None:
    for r in product(range(2), repeat=n * n):
        for s in product(range(2), repeat=n * n):
            state = DState(n, r, s)
            listed = changes(state)
            total, xrx, xsx = attempt_counts(state)
            assert len(listed) == comb(n, 2) + state.distinct + 1 + 2 * n * n == total
            assert xrx == attempt_counts_part(state.r_part())[1] and xsx == attempt_counts_part(state.s_part())[1]
            assert sum(1 for c in listed if makes_some_loop(state, c, "r")) == xrx
            assert sum(1 for c in listed if makes_some_loop(state, c, "s")) == xsx
            for c in listed:
                out = perform(state, c)
                assert abs(out.size - state.size) == 1 and out.n >= 1

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighth_cost_reach.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighth_cost_reach.py`
- sha256: `f0667776ec8945af049a53762159667af1684c7279737e8029302ae837fb401f`
- words: 442

```python
from __future__ import annotations

from itertools import product

import pytest

from eighth.changes import Change, Kind, changes, perform
from eighth.cost import cost, cost_free_by_placement, destroyed, given_size, raises_by_one
from eighth.explore import explore
from eighth.reach import mutual, reach_graph, reachable, reachable_by_search, reachable_in_graph, reachable_part
from eighth.state import DState, canonical, given
from sixth.cost import cost as cost_part
from xry.state import Sameness


def test_the_cost_is_the_sixths_on_r_plus_the_s_total() -> None:
    g = given(False, Sameness.ANCHORED)
    assert cost(g, False) == 0 and given_size(False) == 3 and destroyed(g, False) == 0
    with_s = DState.of(2, [(0, 1)], [(0, 1), (1, 1), (0, 0)], (0, 1))
    assert cost(with_s, False) == 3 == (cost_part(with_s.r_part(), False) or 0) + 3
    merged = DState.of(1, [(0, 0)], [(0, 0)], (0, 0))
    assert cost(merged, False) == 2 and cost(merged, True) == 3 and destroyed(merged, False) == 1
    assert cost(DState(0, (), ()), False) is None and cost_free_by_placement(DState(0, (), ()), False) is None
    free = DState.of(2, [(0, 1)], [(1, 0)])
    assert cost(free, False) == 1 == cost_free_by_placement(free, False) and destroyed(free, False) == 0


def test_the_free_closed_form_equals_the_best_placement() -> None:
    for n in (1, 2):
        for r in product(range(2), repeat=n * n):
            for s in product(range(2), repeat=n * n):
                state = DState(n, r, s)
                for bra in (False, True):
                    assert cost(state, bra) == cost_free_by_placement(state, bra)


def test_which_changes_raise_the_cost_by_one() -> None:
    for bra in (False, True):
        for state in explore(given(bra, Sameness.ANCHORED), 3, 3).depth:
            for change in changes(state):
                out = perform(state, change)
                assert raises_by_one(state, change, bra) == (cost(out, bra) == (cost(state, bra) or 0) + 1)
    g = given(False, Sameness.ANCHORED)
    assert raises_by_one(g, Change(Kind.ADD_ASSERTION, "s", 0, 0), False)
    assert not raises_by_one(DState.of(2, [(0, 1)], [(0, 1)], (0, 1)), Change(Kind.REMOVE, "s", 0, 1), False)
    assert not raises_by_one(g, Change(Kind.REMOVE, "r", 0, 1), False) is False  # a given asserted once: raises


def test_the_criterion_is_the_names_on_the_r_part() -> None:
    g = given(False, Sameness.ANCHORED)
    with_s = DState.of(2, [(0, 1)], [(1, 1)], (0, 1))
    merged = DState.of(1, [], [(0, 0)], (0, 0))
    assert reachable(g, with_s) and reachable(with_s, g) and mutual(g, with_s)
    assert reachable(g, merged) and not reachable(merged, g) and not mutual(g, merged)
    assert reachable(merged, DState.of(1, [(0, 0)], [], (0, 0)))
    assert reachable_part(g.r_part(), with_s.r_part())
    free = given(False, Sameness.FREE)
    assert reachable(free, DState.of(1, [], [(0, 0)])) and reachable(DState.of(1, [], [(0, 0)]), free)


@pytest.mark.parametrize(("sameness", "bra"), [(s, b) for s in Sameness for b in (False, True)])
def test_the_criterion_agrees_with_a_search(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 2, 3
    expl = explore(given(bra, sameness), bound, rounds)
    wide = explore(given(bra, sameness), bound, rounds + 3)
    graph = reach_graph(wide)
    states = sorted(expl.depth, key=lambda s: s.key())
    for s in states:
        found = reachable_in_graph(graph, s) & set(states)
        assert {t for t in states if reachable(s, t)} == found
    start = canonical(given(bra, sameness))
    assert start in reachable_by_search(start, 2, 2)
    if not bra:
        assert canonical(DState.of(2, [(0, 1)], [(0, 1)], start.names)) in reachable_by_search(start, 2, 1)

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighth_evidence.py`
- sha256: `b455c0889dcb9b6212656f4073e6ce4770b799b89dd26083082774c0e660280a`
- words: 1543

```python
from __future__ import annotations

import csv
import json
from pathlib import Path

import pytest

from eighth import __main__ as cli
from eighth import evidence
from eighth.changes import Change, Kind, attempt_counts, changes
from eighth.evidence import (
    Plan,
    check_changes,
    check_free_cost,
    compare_with_sixth,
    run_tag,
    two_term_multinomial,
    write_all,
    write_census,
    write_counts,
    write_given,
    write_reach,
    write_run,
)
from eighth.explore import attempt, count_shortest_sequences, explore, performed
from eighth.orbits import count_free
from eighth.state import DState, canonical, given
from sixth.explore import count_shortest_sequences as count_shortest_sequences_sixth
from sixth.explore import explore as explore_sixth
from sixth.state import MState
from sixth.state import canonical as canonical_sixth
from sixth.state import given as given_sixth
from xry.state import Sameness

SMALL = Plan(
    free_bound=3,
    anchored_bound=3,
    rounds=4,
    census_bound=4,
    deep_bound=3,
    deep_rounds=5,
    two_term_rounds=6,
    log_bound=2,
    log_rounds=2,
    reach_bound=2,
    reach_rounds=3,
    reach_extra=3,
    layers_upto=4,
    count_upto=2,
    count_total_upto=4,
)


def test_plan() -> None:
    assert Plan().bound(Sameness.FREE) == 4 and Plan().bound(Sameness.ANCHORED) == 3 and Plan().rounds == 5
    assert Plan().runs(Sameness.FREE) == ((4, 5), (3, 6), (2, 8)) and SMALL.runs(Sameness.ANCHORED) == ((3, 4), (3, 5), (2, 6))
    assert run_tag(Sameness.FREE, True, 3, 4) == "bound3_rounds4_free_with_bra"


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    reach = summary["reachability"]
    census = summary["anchored_census"]
    assert isinstance(runs, dict) and isinstance(reach, dict) and isinstance(census, dict)
    assert len(runs) == 12 and len(reach) == 4 and len(census) == 2
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["attempts_obstructed"] == 0 and run["changes_making_some_xsx_asserted"] > 0
        assert int(str(run["results_asserting_nothing_with_s"])) < int(str(run["results"])) and int(str(run["results_asserting_nothing_with_r"])) > 0
        assert run["changes_lowering"]["total_s"] > 0 and run["changes_lowering"]["no_xsx"] > 0
        assert run["results_with_a_two_change_cycle"] == run["results"] and run["changes_keeping_the_round"] == 0
        assert run["results_asserting_nothing_with_s"] == run["sixth_derivation_results"]
        assert run["statements_holding_in_every_result"] == ["at_least_one_term_r", "at_least_one_term_s"]
        for name in ("nothing_in_s", "nothing_in_r", "some_pair_in_both", "relations_agree", "no_xrx_r", "no_xrx_s", "something_asserted_s"):
            assert name in run["statements_that_do_not_follow"], (tag, name)
        if "anchored" in tag:
            assert run["results_with_the_names_one_term"] > 0
            assert run["results_that_reach_what_is_given"] == run["results"] - run["results_with_the_names_one_term"]
        else:
            assert run["results_that_reach_what_is_given"] == run["results"]
    for tag, pairs in reach.items():
        assert cli.reach_ok(pairs), tag
        assert pairs["ordered_pairs_with_the_same_r_part"] == pairs["of_which_reachable_both_ways"] > 0
        if "anchored" in tag:
            assert pairs["ordered_pairs_unreachable"] > 0
        else:
            assert pairs["ordered_pairs_unreachable"] == 0
    for count in census.values():
        assert cli.census_ok(count) and count["bound_on_terms"] == 4 and count["rounds"] == 4
    two = runs["anchored/without_bra/bound2_rounds6"]
    assert two["results"] == 4436 and two["two_term_rounds_equal_closed_form"] is True
    assert two["two_term_sequences_equal_multinomial"] is True
    assert runs["anchored/with_bra/bound2_rounds6"]["results"] == 5478
    assert runs["free/without_bra/bound2_rounds6"]["two_term_rounds_equal_closed_form"] is None
    main = runs["anchored/without_bra/bound3_rounds4"]
    assert main["results"] == 2194 and main["rounds_agreeing_with_unbounded_formula"] == [True, True]
    assert runs["free/without_bra/bound3_rounds4"]["results"] == 1429 and runs["free/with_bra/bound3_rounds4"]["results"] == 1259
    assert runs["anchored/with_bra/bound3_rounds4"]["results"] == 2533
    assert cli.shared_ok(summary) and summary["free_cost_closed_form_mismatches"] == []
    assert summary["given"] == {"attempts_not_performed": 0, "beginnings_whose_loop_counts_differ_from_formula": 0}
    counts = summary["independent_counts"]
    assert isinstance(counts, dict) and counts["product_equals_count_for_one_term"] and counts["count_exceeds_product_for_two_or_more_terms"]
    assert counts["totals"]["free"] == [15, 255] and counts["totals"]["product"] == [15, 179]

    names = {p.name for p in tmp_path.iterdir()}
    for tag in ("free_without_bra", "free_with_bra", "anchored_without_bra", "anchored_with_bra"):
        for run_ in ("bound3_rounds4", "bound3_rounds5", "bound2_rounds6"):
            for stem in ("results", "added", "frontier", "rounds", "follows"):
                assert f"{stem}_{run_}_{tag}.csv" in names
        assert f"reach_bound2_rounds3_{tag}.csv" in names and f"attempts_bound2_rounds2_{tag}.jsonl" in names
    assert {"given.json", "counts.csv", "summary.json", "MANIFEST.sha256"} <= names

    with (tmp_path / "results_bound3_rounds4_anchored_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    assert len(rows) == 2194 and rows[0]["state"] == "2:01:0-1*1|" and rows[0]["round_first_reached"] == "0"
    assert all(row["fewest_changes_by_formula"] == row["round_first_reached"] for row in rows)
    assert all(int(row["fewest_changes_by_formula"]) == int(row["fewest_changes_of_the_r_part_sixth_seed"]) + int(row["assertions_in_s"]) for row in rows)
    assert all((row["shortest_sequences_sixth_seed"] == "") == (row["nothing_in_s"] == "0") for row in rows)
    assert all((row["fewest_classes_s"] == "") == (row["asserts_no_xsx"] == "0") for row in rows)
    with (tmp_path / "attempts_bound2_rounds2_anchored_without_bra.jsonl").open(encoding="utf-8") as handle:
        records = [json.loads(line) for line in handle]
    assert records[0]["change"] == "identify a and b" and records[0]["relation"] is None and records[0]["makes_some_xrx_asserted"]
    asb = next(r for r in records if r["change"] == "add asb")
    assert asb["relation"] == "s" and asb["changes_a_multiplicity_to"] == 1 and not asb["makes_some_xsx_asserted"]
    asa = next(r for r in records if r["change"] == "add asa")
    assert asa["makes_some_xsx_asserted"] and not asa["makes_some_xrx_asserted"]
    with (tmp_path / "counts.csv").open(encoding="utf-8", newline="") as handle:
        count_rows = list(csv.DictReader(handle))
    assert count_rows[6]["terms"] == "2" and count_rows[6]["total_multiplicity"] == "1"
    assert count_rows[6]["results free"] == "4" and count_rows[6]["product of the single-relation counts"] == "4"
    assert count_rows[7]["results free"] == "20" and count_rows[7]["product of the single-relation counts"] == "16"
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    block = given_doc["anchored/without_bra"]
    assert block["changes"] == 11 and block["of_which_in_s"] == 4 and block["of_which_make_some_xsx_asserted"] == 2
    assert block["adding_asb_gives"] == "terms a b; asserted arb asb" and block["cost_of_adding_asb"] == 1
    assert block["cost_of_adding_asa"] == 1 and block["cost_of_identifying_a_and_b"] == 1
    assert block["asb_given_instead_reaches_it"] and block["it_reaches_asb_given_instead"]
    assert block["reaches_the_one_term_state"] and not block["the_one_term_state_reaches_it"]


def test_check_changes_reports_disagreements(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, 3)
    edges = check_changes(expl, False)
    assert edges.checked > 0 and not edges.cost_raised_by_more_than_one and not edges.cost_rule_disagreements
    assert not edges.names_told_apart_again and edges.round_raised > edges.round_lowered > 0 == edges.round_kept
    assert edges.xrx_made > 0 and edges.xsx_made > 0
    free = check_changes(explore(given(False, Sameness.FREE), 3, 3), False)
    assert free.checked > 0 and not free.cost_rule_disagreements
    monkeypatch.setattr(evidence, "names_stay_merged", lambda s, o: False)
    assert check_changes(expl, False).names_told_apart_again
    monkeypatch.setattr(evidence, "cost_rises_by_at_most_one", lambda state, out, bra: False)
    assert check_changes(expl, False).cost_raised_by_more_than_one
    monkeypatch.setattr(evidence, "raises_by_one", lambda state, change, bra: True)
    assert check_changes(expl, False).cost_rule_disagreements


def test_check_changes_counts_a_change_that_keeps_the_round() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, 3)
    state, _change, out = next(iter(performed(expl)))
    expl.depth[out] = expl.depth[state]
    assert check_changes(expl, False).round_kept > 0


def test_compare_with_sixth_notices_a_difference() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, 3)
    sixth = explore_sixth(given_sixth(False, Sameness.ANCHORED), 3, 3)
    sequences = count_shortest_sequences(expl)
    sixth_sequences = count_shortest_sequences_sixth(sixth)
    good = compare_with_sixth(expl, sixth, sequences, sixth_sequences)
    assert good["same_results_and_rounds_as_sixth_derivation"] and good["same_shortest_sequence_counts_as_sixth_derivation"]
    assert int(str(good["results_whose_r_part_is_what_is_given"])) > 1
    sequences[expl.start] = 5
    bad = compare_with_sixth(expl, sixth, sequences, sixth_sequences)
    assert bad["same_results_and_rounds_as_sixth_derivation"] and not bad["same_shortest_sequence_counts_as_sixth_derivation"]
    sixth.depth[canonical_sixth(MState.of(3, [], (0, 1)))] = 99
    assert not compare_with_sixth(expl, sixth, sequences, sixth_sequences)["same_results_and_rounds_as_sixth_derivation"]


def test_free_cost_check_reports_a_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    checked, mismatches = check_free_cost(2, 1)
    assert checked > 0 and mismatches == []
    monkeypatch.setattr(evidence, "cost", lambda state, bra: -1)
    checked, mismatches = check_free_cost(1, 1)
    assert len(mismatches) == checked


def test_two_term_multinomial_check_can_fail(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    expl = explore(given(False, Sameness.FREE), 2, 3)
    assert two_term_multinomial(expl, count_shortest_sequences(expl), False) is None
    monkeypatch.setattr(evidence, "count_shortest_sequences", lambda expl: {state: 1 for state in expl.depth})
    run = write_run(tmp_path, Sameness.ANCHORED, False, 2, 3, SMALL)
    assert run["two_term_sequences_equal_multinomial"] is False and not cli.run_ok(run)


def test_reach_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable_in_graph", lambda graph, s: {s})
    got = write_reach(tmp_path, Sameness.FREE, False, SMALL)
    assert not got["criterion_agrees_with_search"] and got["disagreements"] and not cli.reach_ok(got)


def test_counts_notice_a_product_that_matches(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "product_count", lambda n, d: count_free(n, d))
    counts = write_counts(tmp_path, SMALL)
    assert counts["count_exceeds_product_for_two_or_more_terms"] is False and counts["product_equals_count_for_one_term"] is True
    monkeypatch.setattr(evidence, "product_count", lambda n, d: [0] * (d + 1))
    counts = write_counts(tmp_path, SMALL)
    assert counts["product_equals_count_for_one_term"] is False


def test_given_notices_a_loop_count_off_the_formula(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    real = attempt_counts
    monkeypatch.setattr(evidence, "attempt_counts", lambda state: (real(state)[0], real(state)[1] + 1, real(state)[2]))
    assert write_given(tmp_path)["beginnings_whose_loop_counts_differ_from_formula"] == 4


def test_given_relation_counts_follow_the_change_list(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    write_given(tmp_path)
    original = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    for bra in (False, True):
        row = original[f"anchored/{'with_bra' if bra else 'without_bra'}"]
        assert row["of_which_in_r"] == 1 + int(bra) + 4
        assert row["of_which_in_s"] == 4

    real_changes = changes
    monkeypatch.setattr(
        evidence,
        "changes",
        lambda state: tuple(
            c for c in real_changes(state)
            if not (c.kind is Kind.ADD_ASSERTION and c.rel == "r" and c.x == 0 and c.y == 0)
        ),
    )
    write_given(tmp_path)
    altered = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    for bra in (False, True):
        label = f"anchored/{'with_bra' if bra else 'without_bra'}"
        assert altered[label]["of_which_in_r"] == original[label]["of_which_in_r"] - 1
        assert altered[label]["of_which_in_s"] == original[label]["of_which_in_s"]


def test_write_run_and_census_alone(tmp_path: Path) -> None:
    run = write_run(tmp_path, Sameness.FREE, True, 3, 3, SMALL)
    assert cli.run_ok(run) and run["results"] == 262
    census = write_census(Sameness.ANCHORED, True, 3, 3)
    assert cli.census_ok(census) and census["results"] == 491 and census["results_asserting_nothing_with_s"] == 144


def test_the_checks_fail_when_a_number_is_wrong() -> None:
    good: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "rounds_agreeing_with_unbounded_formula": [True],
        "two_term_rounds_equal_closed_form": None,
        "same_results_and_rounds_as_sixth_derivation": True,
        "same_shortest_sequence_counts_as_sixth_derivation": True,
        "results_asserting_nothing_with_s": 3,
        "results": 7,
        "attempts_equal_formula": True,
        "xrx_making_equal_sixth_formula": True,
        "xsx_making_equal_sixth_formula": True,
        "cost_raised_by_more_than_one": [],
        "cost_rule_disagreements": [],
        "names_told_apart_again": [],
        "changes_keeping_the_round": 0,
        "frontier_entries_are_1_per_state_with_N_terms": True,
        "results_with_a_two_change_cycle": 7,
        "two_term_sequences_equal_multinomial": None,
        "results_that_reach_what_is_given": 5,
        "statements_holding_in_every_result": ["at_least_one_term_r", "at_least_one_term_s"],
    }
    assert cli.run_ok(good)
    for key, wrong in (
        ("explored_equals_independent_count", False),
        ("rounds_agreeing_with_unbounded_formula", [True, False]),
        ("results_asserting_nothing_with_s", 7),
        ("xsx_making_equal_sixth_formula", False),
        ("changes_keeping_the_round", 1),
        ("results_with_a_two_change_cycle", 6),
        ("results_that_reach_what_is_given", 1),
        ("statements_holding_in_every_result", []),
        ("cost_rule_disagreements", ["x"]),
    ):
        assert not cli.run_ok({**good, key: wrong}), key
    reach: dict[str, object] = {
        "criterion_agrees_with_search": True,
        "ordered_pairs": 4,
        "unordered_pairs_reachable_both_ways": 1,
        "ordered_pairs_with_the_same_r_part": 2,
        "of_which_reachable_both_ways": 2,
    }
    assert cli.reach_ok(reach) and not cli.reach_ok({**reach, "of_which_reachable_both_ways": 1})
    census: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "same_results_and_rounds_as_sixth_derivation": True,
        "same_shortest_sequence_counts_as_sixth_derivation": True,
    }
    assert cli.census_ok(census) and not cli.census_ok({**census, "same_shortest_sequence_counts_as_sixth_derivation": False})
    summary: dict[str, object] = {
        "free_cost_closed_form_mismatches": [],
        "given": {"attempts_not_performed": 0, "beginnings_whose_loop_counts_differ_from_formula": 0},
        "independent_counts": {"product_equals_count_for_one_term": True, "count_exceeds_product_for_two_or_more_terms": True},
    }
    assert cli.shared_ok(summary)
    assert not cli.shared_ok({**summary, "independent_counts": {"product_equals_count_for_one_term": False, "count_exceeds_product_for_two_or_more_terms": True}})
    assert not cli.shared_ok({**summary, "given": {"attempts_not_performed": 1, "beginnings_whose_loop_counts_differ_from_formula": 0}})


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        "--out", str(tmp_path), "--free-bound", "2", "--anchored-bound", "2", "--rounds", "3",
        "--census-bound", "3", "--deep-bound", "2", "--deep-rounds", "3", "--two-term-rounds", "3",
        "--log-bound", "2", "--log-rounds", "1", "--reach-bound", "2", "--reach-rounds", "2",
        "--reach-extra", "2", "--layers-upto", "3", "--count-upto", "2", "--count-total-upto", "3",
    ]  # fmt: skip
    assert cli.main(args) == 0
    out = capsys.readouterr().out
    assert "checks pass" in out and "FAIL" not in out
    assert cli.main([*args, "--check"]) == 0
    assert "matches a fresh regeneration" in capsys.readouterr().out
    (tmp_path / "counts.csv").write_text("changed\n", encoding="utf-8")
    assert cli.main([*args, "--check"]) == 1
    assert "DIFFERS FROM" in capsys.readouterr().out


def test_a_failing_check_is_reported(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "run_ok", lambda run: False)
    args = [
        "--out", str(tmp_path), "--free-bound", "2", "--anchored-bound", "2", "--rounds", "1",
        "--census-bound", "0", "--deep-bound", "2", "--deep-rounds", "1", "--two-term-rounds", "1",
        "--log-bound", "2", "--log-rounds", "1", "--reach-bound", "2", "--reach-rounds", "1",
        "--reach-extra", "1", "--layers-upto", "1", "--count-upto", "1", "--count-total-upto", "1",
    ]  # fmt: skip
    assert cli.main(args) == 1
    assert "FAIL" in capsys.readouterr().out


def test_attempt_record_of_each_kind() -> None:
    s = given(False, Sameness.ANCHORED)
    rec = evidence.attempt_record(attempt(s, Change(Kind.ADD_TERM), 3), 1)
    assert rec["adds"] == [1, 0] and rec["changes_a_multiplicity_to"] is None and rec["relation"] is None
    beyond = evidence.attempt_record(attempt(s, Change(Kind.ADD_TERM), 2), 1)
    assert beyond["beyond_bound"] and beyond["outcome"] is None
    removal = evidence.attempt_record(attempt(s, Change(Kind.REMOVE, "r", 0, 1), 2), 1)
    assert removal["changes_a_multiplicity_to"] == 0 and removal["relation"] == "r"
    with_s = DState.of(2, [(0, 1)], [(0, 0)], (0, 1))
    loop = evidence.attempt_record(attempt(with_s, Change(Kind.ADD_ASSERTION, "s", 0, 0), 2), 1)
    assert loop["changes_a_multiplicity_to"] == 2 and not loop["makes_some_xsx_asserted"]

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighth_explore.py`
- sha256: `1c8136b6c594d50b5afa176b913db26fc25990007bc15b630fe51409f32a8e23`
- words: 487

```python
from __future__ import annotations

import pytest

from eighth.changes import Change, Kind, attempt_counts
from eighth.cost import cost
from eighth.explore import Exploration, attempt, count_shortest_sequences, cycle, explore, order, performed, sequences_exact
from eighth.orbits import layer_counts, two_term_round_count
from eighth.state import DState, canonical, given
from sixth.explore import count_shortest_sequences as count_shortest_sequences_sixth
from sixth.explore import explore as explore_sixth
from sixth.state import given as given_sixth
from xry.state import Sameness

COMBOS = [(s, bra) for s in Sameness for bra in (False, True)]


def test_explore_needs_a_start_with_a_term_within_the_bound() -> None:
    with pytest.raises(ValueError):
        explore(DState(0, (), ()), 3)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 1)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 3, rounds=-1)
    none = explore(given(False, Sameness.FREE), 3, rounds=0)
    assert len(none.depth) == 1 and none.awaiting == [none.start] and none.last_new_round == 0
    one = explore(given(False, Sameness.ANCHORED), 3, rounds=1, keep_log=True)
    assert one.new_per_round == [1, 11] and one.attempts_per_round == [0, 11]
    assert one.xrx_per_round == [0, 3] and one.xsx_per_round == [0, 2] and len(one.log) == 11


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_every_result_is_reached_at_its_cost_and_the_sixths_are_those_with_nothing_in_s(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 3, 4
    expl = explore(given(bra, sameness), bound, rounds)
    assert all(state.n >= 1 and canonical(state) == state for state in expl.depth)
    assert all(cost(state, bra) == r for state, r in expl.depth.items())
    assert sum(expl.new_per_round) == len(expl.depth) and expl.last_new_round == rounds
    assert expl.awaiting == sorted(expl.awaiting, key=order)
    assert expl.new_per_round[: bound - 1] == layer_counts(sameness, bra, bound - 2)
    assert any(not state.nothing_in_s for state in expl.depth) and any(not state.legal_s for state in expl.depth)
    sixth = explore_sixth(given_sixth(bra, sameness), bound, rounds)
    assert {s.r_part(): r for s, r in expl.depth.items() if s.nothing_in_s} == sixth.depth
    sequences = count_shortest_sequences(expl)
    sixth_sequences = count_shortest_sequences_sixth(sixth)
    assert all(sequences[s] == sixth_sequences[s.r_part()] for s in expl.depth if s.nothing_in_s)
    assert all(sequences_exact(expl, s, bra) for s in expl.depth if s.n < bound)
    for state, change, out in performed(expl):
        assert expl.depth[out] <= expl.depth[state] + 1
    assert all(cycle(s) is not None for s in expl.depth)


def test_two_terms_all_rounds() -> None:
    for bra in (False, True):
        two = explore(given(bra, Sameness.ANCHORED), 2, 7)
        assert two.new_per_round == [two_term_round_count(bra, r) for r in range(8)]
    assert [two_term_round_count(False, r) for r in range(6)] == [1, 10, 47, 161, 462, 1156]
    assert [two_term_round_count(True, r) for r in range(6)] == [1, 11, 55, 196, 569, 1430]
    with pytest.raises(ValueError):
        two_term_round_count(False, -1)


def test_attempts_and_sequence_checks() -> None:
    s = given(False, Sameness.ANCHORED)
    rec = attempt(s, Change(Kind.ADD_TERM), 2)
    assert rec.beyond and rec.outcome is None and not rec.xrx and not rec.xsx
    loop = attempt(s, Change(Kind.ADD_ASSERTION, "s", 0, 0), 2)
    assert loop.xsx and not loop.xrx and loop.outcome == DState.of(2, [(0, 1)], [(0, 0)], (0, 1))
    expl = explore(s, 2, 3)
    expl.depth[DState.of(2, [(0, 1)], [(0, 1)], (0, 1))] = 3
    with pytest.raises(ValueError, match="more than one"):
        count_shortest_sequences(expl)
    assert cycle(DState(0, (), ())) is None and cycle(DState.of(1, [], [])) is not None
    free = explore(given(False, Sameness.FREE), 2, 3)
    assert all(sequences_exact(free, st, False) for st in free.depth if st.n < 2)
    assert any(not sequences_exact(free, st, False) for st in free.depth)  # a merged placement can be optimal
    hollow = Exploration(
        start=s, bound=2, rounds=3, depth={s: 0}, new_per_round=[1], attempts_per_round=[0], xrx_per_round=[0], xsx_per_round=[0]
    )
    assert hollow.awaiting == [] and hollow.last_new_round == 0
    assert attempt_counts(s)[0] == 11

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighth_follows_invariants.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighth_follows_invariants.py`
- sha256: `aa3b0fcd7088242d69e84ae0aaa9491f401ea5e0fd471d8e23bf36ef19677b91`
- words: 314

```python
from __future__ import annotations

from eighth.changes import changes, perform
from eighth.explore import explore
from eighth.follows import JOINT, nothing_in_s, on_part, relations_agree, statements, verdict, verdicts
from eighth.invariants import cost_rises_by_at_most_one, fewest_classes, lowered, names_stay_merged
from eighth.state import DState, given
from fourth.follows import UNNAMED
from xry.state import Sameness


def test_statements_on_each_part_and_jointly() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, 4)
    found = verdicts(expl)
    assert len(found) == len(statements(True)) == 2 * (4 + 1 + 11 + 1 + 1 + 4) + len(JOINT) == 50
    by_name = {v.statement: v for v in found}
    assert [v.statement for v in found if v.follows_within_bound] == ["at_least_one_term_r", "at_least_one_term_s"]
    assert by_name["nothing_in_s"].in_given and by_name["nothing_in_s"].fails_round == 1
    assert by_name["arb_asserted_r"].in_given and not by_name["arb_asserted_s"].in_given
    assert by_name["arb_asserted_s"].wording == "In `s`: `asb` is asserted."
    assert by_name["no_xrx_s"].wording == "In `s`: No `xsx` is asserted."
    assert by_name["relations_agree"].holds_round == 1 and by_name["some_pair_in_both"].holds_round == 1
    assert by_name["nothing_in_r"].holds_round == 1 and by_name["s_within_r"].in_given and not by_name["r_within_s"].in_given
    free = verdicts(explore(given(True, Sameness.FREE), 2, 3))
    assert len(free) == len(statements(False)) == 2 * (11 + 1 + 1 + 4) + len(JOINT) == 40
    lifted = on_part(UNNAMED[0], "s")
    assert lifted.__name__ == "both_ways_always_s" and lifted(DState.of(2, [(0, 1)], [(0, 1), (1, 0)]))
    assert nothing_in_s(given(False, Sameness.FREE)) and relations_agree(DState.of(2, [(0, 1)], [(0, 1)]))
    single = verdict(explore(given(False, Sameness.FREE), 2, 0), nothing_in_s)
    assert single.follows_within_bound and not single.independent


def test_what_a_change_keeps_and_what_it_does_not() -> None:
    g = given(False, Sameness.ANCHORED)
    with_s = DState.of(2, [(0, 1)], [(0, 1)], (0, 1))
    assert cost_rises_by_at_most_one(g, with_s, False) and not cost_rises_by_at_most_one(g, DState(0, (), ()), False)
    assert names_stay_merged(g, with_s) and not names_stay_merged(DState.of(1, [], [], (0, 0)), g)
    assert fewest_classes(with_s.s_part()) == 2
    assert lowered(with_s, g) == ("total_s", "a_multiplicity", "size", "fewest_classes_s")
    assert lowered(with_s, DState.of(1, [(0, 0)], [(0, 0)], (0, 0))) == ("terms", "size", "no_xrx", "no_xsx")
    assert lowered(DState.of(2, [(0, 1)], [(0, 1)], (0, 1)), DState.of(2, [], [], (0, 1))) == (
        "total_r", "total_s", "a_multiplicity", "size", "fewest_classes_r", "fewest_classes_s",
    )  # fmt: skip
    for state in explore(g, 2, 3).depth:
        for change in changes(state):
            out = perform(state, change)
            assert cost_rises_by_at_most_one(state, out, False) and names_stay_merged(state, out)

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighth_launchers.py`
- sha256: `cb74c37309aa58081c94325efc4de010a939e195ddacd3f61caa0b6017006072`
- words: 80

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

#: A flag unique to each launcher's own command line.
UNIQUE_FLAG = {"generate_eighth.py": "--reach-extra", "lean_report_eighth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_eighth.py", "lean_report_eighth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "eighth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighth_leanreport.py`
- sha256: `e044658913320559867c2d17ab6b126eba5ce2cf6669b7fe652331ad6355681e`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from eighth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Eighth.t' does not depend on any axioms\r\n\r\n'Seed.Eighth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Eighth").mkdir(parents=True)
    (root / "Eighth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Eighth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Eighth/Axioms.lean):\n'Seed.Eighth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Eighth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "eighth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighth_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighth_orbits.py`
- sha256: `2d55015969d72eb234bd329fc553742b4862fbda708fc736943c346533b4c6d3`
- words: 501

```python
from __future__ import annotations

from itertools import product

import pytest

from eighth.cost import destroyed
from eighth.explore import explore
from eighth.orbits import (
    NAMED_KINDS,
    count_free,
    count_named,
    counts_by_lost,
    counts_upto,
    counts_within,
    layer_counts,
    lost_of_kind,
    product_count,
    two_term_round_count,
)
from eighth.state import DState, canonical, given
from sixth.orbits import count_free as count_free_part
from xry.state import Sameness


def brute_free(n: int, total: int) -> int:
    seen: set[DState] = set()
    for r in product(range(total + 1), repeat=n * n):
        rest = total - sum(r)
        if rest < 0:
            continue
        for s in product(range(rest + 1), repeat=n * n):
            if sum(s) == rest:
                seen.add(canonical(DState(n, r, s)))
    return len(seen)


def kind_of(state: DState) -> str:
    assert state.names is not None
    a, b = state.names
    part = state.r_part()
    if a == b:
        k = part.mult_of(a, a)
        return ("one term, crc not asserted", "one term, crc once", "one term, crc twice or more")[min(k, 2)]
    if part.has(a, b) and part.has(b, a):
        return "arb and bra"
    if part.has(a, b):
        return "arb only"
    if part.has(b, a):
        return "bra only"
    return "neither"


def brute_named(n: int, total: int) -> dict[str, int]:
    seen: dict[str, set[DState]] = {kind: set() for kind in NAMED_KINDS}
    for r in product(range(total + 1), repeat=n * n):
        rest = total - sum(r)
        if rest < 0:
            continue
        for s in product(range(rest + 1), repeat=n * n):
            if sum(s) != rest:
                continue
            for a in range(n):
                for b in range(n):
                    state = canonical(DState(n, r, s, (a, b)))
                    seen[kind_of(state)].add(state)
    return {kind: len(v) for kind, v in seen.items()}


@pytest.mark.parametrize(("n", "total"), [(1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)])
def test_counts_agree_with_listing_every_writing(n: int, total: int) -> None:
    assert count_free(n, total)[total] == brute_free(n, total)
    named = count_named(n, max(total, 2))  # the sixth's capped helper wants a degree of at least two
    assert {kind: named[kind][total] for kind in NAMED_KINDS} == brute_named(n, total)


def test_the_count_is_not_a_product_beyond_one_term() -> None:
    assert count_free(1, 4) == product_count(1, 4) == [1, 2, 3, 4, 5]
    assert count_free(2, 4) == [1, 4, 20, 60, 170] and product_count(2, 4) == [1, 4, 16, 44, 114]
    assert count_free(2, 2)[2] == 20 > product_count(2, 2)[2] == 16
    assert count_free_part(2, 4) == [1, 2, 6, 10, 19]
    assert lost_of_kind(False, "neither") == 1
    capped = count_named(2, 3, cap=0)
    assert capped["one term, crc once"] == [0, 0, 0, 0] and capped["one term, crc not asserted"] == [1, 6, 21, 56]


def test_counts_by_lost_and_layers_certify_an_exploration() -> None:
    for sameness in Sameness:
        for bra in (False, True):
            expl = explore(given(bra, sameness), 3, 4)
            by: dict[str, int] = {}
            for s in expl.depth:
                key = f"{s.n}/{s.m}/{destroyed(s, bra)}"
                by[key] = by.get(key, 0) + 1
            assert by == counts_within(sameness, bra, 3, 4)
            assert expl.new_per_round[:2] == layer_counts(sameness, bra, 1)
            assert sum(counts_upto(sameness, bra, 2, 3)) == sum(sum(v) for v in counts_by_lost(sameness, bra, 2, 3).values())
    assert layer_counts(Sameness.ANCHORED, False, 4) == [1, 11, 67, 372, 2096]
    assert layer_counts(Sameness.FREE, False, 4) == [1, 11, 57, 277, 1345]
    one = counts_by_lost(Sameness.FREE, True, 1, 3, cap=1)
    assert sum(sum(v) for v in one.values()) == 1 + 2 + 2 + 2  # t_r at most 1
    assert sum(two_term_round_count(False, r) for r in range(5)) == sum(counts_within(Sameness.ANCHORED, False, 2, 4).values())

```

## `atlas/archive/040_genesis_ongoing/tests/test_eighth_state.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eighth_state.py`
- sha256: `90a40965c015862cf8f8454f418f0e698b654f00cc0c6deab50cad8d15f15d06`
- words: 445

```python
from __future__ import annotations

import pytest

from eighth.state import (
    GIVEN_ASSERTIONS,
    GIVEN_TERMS,
    RELATIONS,
    DState,
    MState,
    added,
    canonical,
    forget_canonical_forms,
    given,
    identify,
    names_one_term,
    of_r,
    pair,
    remove,
    rewrite,
    same,
)
from xry.state import Sameness


def test_a_two_relation_state_and_its_parts() -> None:
    s = DState.of(2, [(0, 1), (0, 1)], [(1, 0), (0, 0)], (0, 1))
    assert s.r_part() == MState.of(2, [(0, 1), (0, 1)], (0, 1)) and s.s_part() == MState.of(2, [(1, 0), (0, 0)], (0, 1))
    assert s.part("r") == s.r_part() and s.part("s") == s.s_part()
    assert s.total_r == 2 and s.total_s == 2 and s.m == 4 and s.size == 6 and s.distinct == 3 and s.most == 2
    assert s.mult_of("r", 0, 1) == 2 and s.has("s", 0, 0) and not s.has("s", 0, 1)
    assert s.legal_r and not s.legal_s and not s.simple and not s.nothing_in_s
    assert s.key() == "2:01:0-1*2|0-0*1.1-0*1" and s.written() == "terms a b; asserted arb(2) asa bsa"
    assert RELATIONS == ("r", "s") and (GIVEN_TERMS, GIVEN_ASSERTIONS) == (2, 1)
    assert added(s) == (0, 3)
    with pytest.raises(ValueError):
        s.part("t")
    with pytest.raises(ValueError):
        DState(2, (0,) * 4, (0,) * 3)
    with pytest.raises(ValueError):
        DState(1, (-1,), (0,))
    with pytest.raises(ValueError):
        DState(1, (0,), (0,), (0, 1))
    with pytest.raises(ValueError):
        DState(-1, (), ())
    with pytest.raises(ValueError):
        pair(MState.of(2, []), MState.of(1, []))
    with pytest.raises(ValueError):
        pair(MState.of(2, [], (0, 1)), MState.of(2, []))
    merged = DState.of(1, [(0, 0)], [(0, 0), (0, 0)], (0, 0))
    assert names_one_term(merged) and merged.written() == "terms a (a and b are one term); asserted ara asa(2)"
    assert not names_one_term(given(False, Sameness.FREE))


def test_what_is_given_and_the_embedding() -> None:
    g = given(False, Sameness.ANCHORED)
    assert g == of_r(MState.of(2, [(0, 1)], (0, 1))) and g.nothing_in_s and g.written() == "terms a b; asserted arb"
    assert given(True, Sameness.FREE) == DState.of(2, [(0, 1), (1, 0)]) and given(True, Sameness.FREE).names is None
    assert of_r(MState.of(1, [(0, 0)])).s == (0,)


def test_sameness_rewrites_both_relations_at_once() -> None:
    s = DState.of(2, [(0, 1)], [(1, 1)])
    t = DState.of(2, [(1, 0)], [(0, 0)])
    u = DState.of(2, [(1, 0)], [(1, 1)])
    assert same(s, t) and not same(s, u)  # the parts of s and u are the same up to separate rewritings only
    assert canonical(s) == canonical(t) and canonical(s) != canonical(u)
    assert rewrite(s, (1, 0)) == t
    assert not same(s, DState.of(3, [(0, 1)], [(1, 1)])) and not same(s, DState.of(2, [(0, 1)], [(1, 1)], (0, 1)))
    assert canonical(DState.of(2, [(1, 1)], [], (1, 0))) == DState.of(2, [(0, 0)], [], (0, 1))
    assert forget_canonical_forms() >= 1 and forget_canonical_forms() == 0


def test_removal_and_identification_act_on_the_named_relation() -> None:
    s = DState.of(2, [(0, 1)], [(0, 1), (1, 0)], (0, 1))
    assert remove(s, "s", 0, 1) == DState.of(2, [(0, 1)], [(1, 0)], (0, 1))
    assert remove(s, "r", 0, 1) == DState.of(2, [], [(0, 1), (1, 0)], (0, 1))
    with pytest.raises(ValueError):
        remove(s, "t", 0, 1)
    with pytest.raises(ValueError):
        remove(s, "r", 1, 0)
    assert identify(s, 0, 1) == DState.of(1, [(0, 0)], [(0, 0), (0, 0)], (0, 0))

```

## `atlas/archive/040_genesis_ongoing/tests/test_eleventh_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eleventh_changes.py`
- sha256: `1271492a44ba154dbeb341bfaf60e5ee49279fe46b15b2b4400b317fb7378440`
- words: 124

```python
from __future__ import annotations

import pytest

from ninth.changes import Change, Kind, first_changes
from ninth.state import DState, empty
from eleventh.changes import labeled_of, perform
from eleventh.state import Labeled, added, has_term, labeled_start, written
from eleventh.writing import terms_after_writing


def test_empty_has_one_change_and_one_writing() -> None:
    assert first_changes() == (Change(Kind.ADD_TERM),)
    assert not has_term(empty()) and added(empty()) == (0, 0)
    assert written(empty()) == "no terms; asserted nothing"
    assert labeled_start() == Labeled(empty(), ())
    assert labeled_of(empty()) == (Labeled(empty(), ()),)


def test_identify_drops_a_term_writing_does_not() -> None:
    between = DState.of(2, [(0, 1)], [])
    merged = perform(between, Change(Kind.IDENTIFY, "", 0, 1))
    assert merged.n == 1
    assert terms_after_writing(between, (0, 0)) == 2
    labs = labeled_of(DState.of(2, [], []))
    assert {lab.writing for lab in labs} == {(0, 0), (0, 1)}
    assert labs[0].n == 2 and labs[0].size == 2
    with pytest.raises(ValueError, match="every term"):
        Labeled(between, (0,))

```

## `atlas/archive/040_genesis_ongoing/tests/test_eleventh_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eleventh_evidence.py`
- sha256: `313a28d170e43a0dc4b7fccb39a3a0362024d6934100786dac254d080b8a6501`
- words: 896

```python
from __future__ import annotations

import json
from pathlib import Path

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from eleventh import __main__ as cli
from eleventh import evidence
from eleventh.evidence import (
    Plan,
    compare_with_ninth,
    labeled_ok,
    ninth_ok,
    run_tag,
    write_all,
    write_given,
    write_labeled,
    write_run,
    writings_ok,
)
from eleventh.explore import LabeledExploration, explore, explore_labeled
from eleventh.invariants import check_writings
from eleventh.writing import determines

SMALL = Plan(
    bound=3,
    rounds=4,
    deep_bound=2,
    deep_rounds=3,
    two_term_rounds=4,
    log_bound=2,
    log_rounds=2,
    labeled_bound=2,
    labeled_rounds=4,
)


def test_plan() -> None:
    assert Plan().bound == 3 and Plan().rounds == 6 and Plan().labeled_bound == 2
    assert Plan().runs() == ((3, 6), (3, 5), (2, 8)) and SMALL.runs() == ((3, 4), (2, 3), (2, 4))
    assert run_tag(3, 4) == "bound3_rounds4"


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    labeled = summary["labeled"]
    given = summary["given"]
    assert isinstance(runs, dict) and isinstance(labeled, dict) and isinstance(given, dict)
    assert given["r_collision_not_s"] and given["identify_drops_a_term"]
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["results_that_reach_what_is_given"] == 1
        if run["rounds"] >= 4:
            assert "collides" not in run["writing_statements_holding_of_every_writing"]
    assert labeled_ok(labeled)
    names = {p.name for p in tmp_path.iterdir()}
    assert "given.json" in names and "labeled.json" in names and "summary.json" in names
    assert "attempts_bound2_rounds2.jsonl" in names
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given_doc["two_term_between_collide_determines_s"]
    assert not given_doc["two_term_between_collide_determines_r"]
    assert given_doc["identify_drops_a_term"] and given_doc["collide_keeps_two_terms"]
    assert given_doc["collision_forbids_coarser"]
    two = runs["bound2_rounds4"]
    assert two["two_term_rounds_equal_closed_form"] is True
    assert two["writings"]["colliding"] >= 1


def test_check_writings_reports_disagreements(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 4)
    edges = check_writings(expl)
    assert edges.checked > 0 and not edges.injective_not_determining
    assert not edges.coarser_of_collision_determines
    assert not edges.identify_kept_both_terms and not edges.collide_dropped_a_term
    assert edges.injective_writings and edges.determining and edges.colliding and edges.r_not_s
    monkeypatch.setattr("eleventh.invariants.determines", lambda _s, _w: False)
    forced = check_writings(expl)
    assert forced.injective_not_determining
    monkeypatch.setattr("eleventh.invariants.determines", lambda _s, w: w != (0, 1))
    forced_coarse = check_writings(expl)
    assert forced_coarse.coarser_of_collision_determines
    monkeypatch.setattr("eleventh.invariants.determines", determines)
    monkeypatch.setattr("eleventh.invariants.perform", lambda _s, _c: DState.of(2, [], []))
    forced_id = check_writings(expl)
    assert forced_id.identify_kept_both_terms
    monkeypatch.setattr("eleventh.invariants.terms_after_writing", lambda _s, _w: 0)
    forced_w = check_writings(expl)
    assert forced_w.collide_dropped_a_term


def test_compare_with_ninth_notices(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 3)
    good = compare_with_ninth(expl)
    assert ninth_ok(good) and good["same_results"]
    real = explore_ninth

    def drop_empty(start: DState, bound: int, rounds: int, keep_log: bool = False) -> object:
        got = real(start, bound, rounds, keep_log=keep_log)
        got.depth = {s: r for s, r in got.depth.items() if s.n != 0}
        return got

    monkeypatch.setattr(evidence, "explore_ninth", drop_empty)
    bad = compare_with_ninth(expl)
    assert not ninth_ok(bad) and bad["missing_results"] == [] and bad["extra_results"]
    real_seq = evidence.count_shortest_sequences

    def bump(expl_):  # type: ignore[no-untyped-def]
        got = real_seq(expl_)
        first = next(iter(got))
        got = dict(got)
        got[first] = got[first] + 1
        return got

    monkeypatch.setattr(evidence, "count_shortest_sequences", bump)
    monkeypatch.setattr(evidence, "explore_ninth", real)
    seq = compare_with_ninth(expl)
    assert seq["sequence_disagreements"]
    monkeypatch.setattr(evidence, "count_shortest_sequences", real_seq)
    # A shifted round or a lost result is refused by the sequence count itself,
    # so it is held at the unshifted count to reach the round and result checks.
    shifted = explore(empty(), 2, 3)
    fair = real_seq(shifted)
    monkeypatch.setattr(evidence, "count_shortest_sequences", lambda _e: fair)
    one = next(s for s in shifted.depth if s.n == 1)
    shifted.depth[one] += 1
    moved = compare_with_ninth(shifted)
    assert not ninth_ok(moved) and moved["round_disagreements"] == [one.key()]
    expl2 = explore(empty(), 2, 3)
    gone = next(s for s in list(expl2.depth) if s.n == 0)
    expl2.depth.pop(gone)
    lost = compare_with_ninth(expl2)
    assert not ninth_ok(lost) and lost["missing_results"] == [gone.key()]
    assert not lost["explored_equals_independent_count"]


def test_labeled_of_merges_automorphic_writings_at_three_terms() -> None:
    from eleventh.changes import labeled_of
    from eleventh.writing import orbit_count_burnside, writings

    bare_three = DState.of(3, [], [])
    labeled = labeled_of(bare_three)
    writings_seen = {lab.writing for lab in labeled}
    # The five writings of three terms are all-same, all-distinct, and three
    # "one pair shares a letter" writings; under the bare state's full symmetry
    # those three are one orbit, so five writings give three labeled results.
    assert len(labeled) == len(writings_seen) == orbit_count_burnside(bare_three) == 3
    assert len(writings(3)) == 5
    assert (0, 0, 1) in writings_seen and (0, 1, 0) not in writings_seen and (0, 1, 1) not in writings_seen
    # At two terms every writing is its own orbit, so nothing merges there.
    for state in (DState.of(2, [], []), DState.of(2, [(0, 1)], []), DState.of(2, [(0, 0)], [(1, 1)])):
        assert len(labeled_of(state)) == orbit_count_burnside(state) == len(writings(2)) == 2


def test_labeled_and_writings_ok_can_fail() -> None:
    assert not labeled_ok(
        {
            "more_results_than_the_ninth": False,
            "labeled_equals_orbit_count": True,
            "labeled_cost_equals_size": True,
            "two_term_empty_apart_cost": 2,
            "two_term_empty_size": 2,
            "two_term_empty_collide_cost": 2,
            "apart_and_collide_are_two_results": True,
        }
    )
    assert not writings_ok(
        {
            "split_agrees": False,
            "checked": 1,
            "injective_not_determining": [],
            "coarser_of_collision_determines": [],
            "identify_kept_both_terms": [],
            "collide_dropped_a_term": [],
        }
    )


def test_write_run_two_term_formula_can_fail(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "two_term_round_count", lambda _r: -1)
    run = write_run(tmp_path, 2, 3, SMALL)
    assert run["two_term_rounds_equal_closed_form"] is False
    assert not cli.run_ok(run)
    deep = write_run(tmp_path, 3, 3, SMALL)
    assert deep["two_term_rounds_equal_closed_form"] is None


def test_shallow_count_and_read_written(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    shallow = explore(empty(), 3, 1)
    block = compare_with_ninth(shallow)
    assert block["explored_equals_independent_count"]
    written = evidence._read_written({"r": {(0, 1): 1}, "s": {}})
    assert written == {"r": {"0,1": 1}, "s": {}}
    assert evidence._read_written(None) is None
    real = explore_labeled

    def bump(bound: int, rounds: int) -> LabeledExploration:
        expl = real(bound, rounds)
        first = next(iter(expl.depth))
        expl.depth[first] = expl.depth[first] + 10
        return expl

    monkeypatch.setattr(evidence, "explore_labeled", bump)
    doc = write_labeled(tmp_path, 2, 2)
    count = doc["labeled_cost_failure_count"]
    assert isinstance(count, int) and count >= 1
    assert not labeled_ok(doc)


def test_write_labeled_and_given(tmp_path: Path) -> None:
    given = write_given(tmp_path)
    labeled = write_labeled(tmp_path, 2, 4)
    assert given["r_collision_not_s"]
    assert labeled_ok(labeled)
    assert (tmp_path / "given.json").is_file() and (tmp_path / "labeled.json").is_file()


def test_main_writes_and_checks(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out = tmp_path / "evidence" / "eleventh"
    argv = [
        "--out",
        str(out),
        "--bound",
        "2",
        "--rounds",
        "4",
        "--deep-bound",
        "2",
        "--deep-rounds",
        "3",
        "--two-term-rounds",
        "4",
        "--log-bound",
        "2",
        "--log-rounds",
        "2",
        "--labeled-bound",
        "2",
        "--labeled-rounds",
        "4",
    ]
    assert cli.main(argv) == 0
    assert "pass" in capsys.readouterr().out
    assert cli.main(argv + ["--check"]) == 0
    assert "identical" in capsys.readouterr().out
    (out / "given.json").write_text("{}\n", encoding="utf-8")
    assert cli.main(argv + ["--check"]) == 1
    assert "check:" in capsys.readouterr().out

```

## `atlas/archive/040_genesis_ongoing/tests/test_eleventh_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eleventh_explore.py`
- sha256: `eff7d41dd583e973326bc81186e9a623c45c8b87672674a2835e8fada5ff4761`
- words: 160

```python
from __future__ import annotations

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from eleventh.cost import cost, labeled_cost
from eleventh.explore import explore, explore_labeled, labeled_determines, labeled_order, writings_of
from eleventh.reach import labeled_reachable
from eleventh.state import Labeled


def test_explore_matches_the_ninth() -> None:
    eleventh = explore(empty(), 2, 4)
    ninth = explore_ninth(empty(), 2, 4)
    assert eleventh.depth == ninth.depth
    assert eleventh.new_per_round == ninth.new_per_round
    assert eleventh.last_new_round == 4
    with_log = explore(empty(), 2, 4, keep_log=True)
    assert with_log.log
    assert with_log.awaiting
    assert writings_of(DState.of(2, [], [])) == ((0, 0), (0, 1))


def test_labeled_has_more_results_and_cost_is_the_size() -> None:
    expl = explore_labeled(2, 4)
    ninth = explore_ninth(empty(), 2, 4)
    assert len(expl.depth) > len(ninth.depth)
    two = DState.of(2, [], [])
    apart = Labeled(two, (0, 1))
    collide = Labeled(two, (0, 0))
    assert labeled_cost(expl, apart) == cost(two) == 2
    assert labeled_cost(expl, collide) == 2
    assert labeled_reachable(expl, expl.start, collide)
    assert labeled_order(apart)[-1] == (0, 1)
    assert labeled_determines(apart) and not labeled_determines(Labeled(DState.of(2, [(0, 1)], []), (0, 0)))
    with pytest.raises(ValueError, match="at least one term"):
        explore_labeled(0, 1)
    with pytest.raises(ValueError, match="not negative"):
        explore_labeled(2, -1)

```

## `atlas/archive/040_genesis_ongoing/tests/test_eleventh_follows.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eleventh_follows.py`
- sha256: `94f6bac6f10e57578bcaa0d3f97af8c823f6d8a64718713e0796a83b6598c069`
- words: 104

```python
from __future__ import annotations

from ninth.state import DState, empty
from eleventh.explore import explore
from eleventh.follows import (
    collides,
    collides_r_only,
    determines_both,
    is_injective,
    verdicts,
    writing_verdicts,
)


def test_writing_statements_do_not_follow() -> None:
    expl = explore(empty(), 2, 4)
    found = writing_verdicts(expl)
    names = {v.name for v in found}
    assert names == {"injective", "determines", "collides", "collides_r_only"}
    assert all(v.holds_at is not None and v.fails_at is not None and not v.follows for v in found)
    between = DState.of(2, [(0, 1)], [])
    assert is_injective((0, 1)) and not is_injective((0, 0))
    assert determines_both(between, (0, 1)) and collides(between, (0, 0))
    assert collides_r_only(between, (0, 0))
    state_v = verdicts(expl)
    assert state_v and any(not v.follows_within_bound for v in state_v)

```

## `atlas/archive/040_genesis_ongoing/tests/test_eleventh_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eleventh_launchers.py`
- sha256: `d4def0a523ee555909e9201ab91eb279239c796c4f9ec133eb6ec69fdbe612a3`
- words: 70

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

UNIQUE_FLAG = {"generate_eleventh.py": "--labeled-rounds", "lean_report_eleventh.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_eleventh.py", "lean_report_eleventh.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "eleventh" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_eleventh_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eleventh_leanreport.py`
- sha256: `61dd4015eac0c14cf29c88f71d007490bd06f2a4106b670d8b5db38d87b417ee`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from eleventh import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Eleventh.t' does not depend on any axioms\r\n\r\n'Seed.Eleventh.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Eleventh").mkdir(parents=True)
    (root / "Eleventh" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Eleventh/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Eleventh/Axioms.lean):\n'Seed.Eleventh.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Eleventh/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "eleventh"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_eleventh_writing.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_eleventh_writing.py`
- sha256: `efbf17fc6f01cd1bad2a99c81614f0a2322c398a1d073f7395368c7c055df636`
- words: 244

```python
from __future__ import annotations

import pytest

from ninth.state import DState, empty
from eleventh.writing import (
    bell,
    coarser_than,
    determines,
    determines_rel,
    injective,
    read_from,
    terms_after_writing,
    writings,
)


def test_writings_and_bell() -> None:
    assert writings(0) == ((),)
    assert writings(1) == ((0,),)
    assert writings(2) == ((0, 0), (0, 1))
    assert bell(0) == 1 and bell(1) == 1 and bell(2) == 2 and bell(3) == 5
    assert injective((0, 1)) and not injective((0, 0))
    with pytest.raises(ValueError, match="not negative"):
        writings(-1)


def test_empty_and_injective_determine() -> None:
    assert determines(empty(), ())
    one = DState.of(1, [], [])
    assert determines(one, (0,)) and read_from(one, (0,)) is not None
    two = DState.of(2, [], [])
    assert determines(two, (0, 1)) and determines(two, (0, 0))
    between = DState.of(2, [(0, 1)], [])
    assert determines(between, (0, 1))
    assert not determines(between, (0, 0))
    assert not determines_rel(between, (0, 0), "r")
    assert determines_rel(between, (0, 0), "s")
    assert read_from(between, (0, 0)) is None
    read = read_from(between, (0, 1))
    assert read is not None and read["r"][(0, 1)] == 1


def test_coarser_and_collision_forbids() -> None:
    three = DState.of(3, [(0, 1)], [])
    partial = (0, 0, 1)
    collapsed = (0, 0, 0)
    apart = (0, 1, 2)
    assert coarser_than(partial, collapsed) and coarser_than(apart, partial)
    assert not coarser_than(collapsed, apart)
    assert not determines(three, partial) and not determines(three, collapsed)
    assert determines(three, apart)
    with pytest.raises(ValueError, match="same length"):
        coarser_than((0, 1), (0,))


def test_terms_after_writing_is_not_identifying() -> None:
    between = DState.of(2, [(0, 1)], [])
    assert terms_after_writing(between, (0, 0)) == 2
    with pytest.raises(ValueError, match="every term"):
        terms_after_writing(between, (0,))
    with pytest.raises(ValueError, match="every term"):
        determines_rel(between, (0,), "r")
    with pytest.raises(ValueError, match="r or with s"):
        determines_rel(between, (0, 1), "t")

```

## `atlas/archive/040_genesis_ongoing/tests/test_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_evidence.py`
- sha256: `9ec16d013717caf0ce3f57d183d69ccf225cc6ccc67de7907e9f68701381e49a`
- words: 906

```python
from __future__ import annotations

import csv
import hashlib
import json
from pathlib import Path

import pytest

from xry import __main__ as cli
from xry import evidence
from xry.evidence import (
    Plan,
    added_rows,
    alternative,
    check_free_cost,
    compare_evidence,
    states_on_given_terms,
    write_all,
    write_manifest,
)
from xry.explore import explore
from xry.state import Sameness, given

SMALL = Plan(free_bound=3, anchored_bound=3, log_bound=2, rounds=14, layers_upto=4, count_upto=3)


def test_exactly_two_states_on_the_given_terms() -> None:
    found = states_on_given_terms()
    assert [s.written() for s in found] == [
        "terms a b; asserted arb",
        "terms a b; asserted arb bra",
    ]


def test_plan_and_names() -> None:
    assert Plan().bound(Sameness.FREE) == 5 and Plan().bound(Sameness.ANCHORED) == 4
    assert alternative(True) == "with_bra" and alternative(False) == "without_bra"


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    assert isinstance(runs, dict) and len(runs) == 4
    for run in runs.values():
        assert run["explored_equals_independent_count"]
        assert run["round_equals_cost_formula_for_every_result"]
        assert all(run["rounds_agreeing_with_unbounded_formula"])
        assert run["answers_reaching_something_new"] == []
        assert run["frontier_entries_are_1_plus_2N_per_state_with_N_terms"]
        assert run["frontier_entries"] == run["frontier_states"] * 7
        assert run["frontier_attempts"] == run["frontier_states"] * 4
        assert "bra_asserted" not in run["statements_holding_in_every_result"]
        assert "no_xrx" in run["statements_holding_in_every_result"]
    assert "bra_asserted" in runs["anchored/without_bra"]["statements_that_do_not_follow"]
    assert summary["given"] == {"states_on_given_terms": 2, "listed_builds_that_are_not_builds": 0}
    assert summary["free_cost_closed_form_mismatches"] == []
    assert summary["independent_counts"] == {
        "free": [1, 3, 16],
        "free_one_way": [1, 2, 7],
        "anchored": [1, 8, 100],
    }

    names = {p.name for p in tmp_path.iterdir()}
    for tag in ("free_without_bra", "free_with_bra", "anchored_without_bra", "anchored_with_bra"):
        for stem in ("results", "added", "frontier", "rounds", "follows"):
            assert f"{stem}_{tag}.csv" in names
        assert f"attempts_bound2_{tag}.jsonl" in names
    assert {"given.json", "counts.csv", "summary.json", "MANIFEST.sha256"} <= names

    with (tmp_path / "rounds_free_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        rounds = list(csv.DictReader(handle))
    assert len(rounds) == SMALL.rounds + 1
    assert [row["new_results_within_bound"] for row in rounds[:3]] == ["1", "3", "6"]
    assert rounds[3]["new_results_without_bound_by_formula"] == "11"
    assert rounds[5]["new_results_without_bound_by_formula"] == ""

    with (tmp_path / "frontier_anchored_with_bra.csv").open(encoding="utf-8", newline="") as handle:
        frontier = list(csv.DictReader(handle))
    assert len(frontier) == 100
    assert {(r["leaves_by_the_change"], r["leaves_by_a_build"]) for r in frontier} == {("1", "6")}

    doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    root = doc["anchored/without_bra"]
    assert root["state"] == "terms a b; asserted arb"
    first = root["attempts"][0]
    assert first["change"] == "identify a and b" and first["obstruction"] == ["arb"]
    assert [a["answer"] for a in first["answers"]] == [
        "refused",
        "remove the obstruction",
        "build structure",
    ]
    assert first["answers"][1]["further"] == ["remove arb"]
    add_ara = next(a for a in root["attempts"] if a["change"] == "add ara")
    assert add_ara["answers"][1]["further"] == ["add a term", "add arc"]
    assert root["builds_with_one_added_term"]["add ara"]["one_term_builds"] == 6
    on_one = doc["builds_answering_xrx_on_one_term"]
    assert on_one["one_term_builds"] == [
        "terms a b; asserted arb",
        "terms a b; asserted bra",
        "terms a b; asserted arb bra",
    ]
    assert on_one["up_to_free_sameness"] == [
        "terms a b; asserted arb",
        "terms a b; asserted arb bra",
    ]
    assert on_one["these_are_the_alternatives_for_what_is_given"] is True

    log = (tmp_path / "attempts_bound2_free_with_bra.jsonl").read_text(encoding="utf-8")
    assert all(json.loads(line)["round"] >= 1 for line in log.splitlines())


def test_evidence_is_regenerable(tmp_path: Path) -> None:
    write_all(tmp_path / "one", SMALL)
    write_all(tmp_path / "two", SMALL)
    one = (tmp_path / "one" / "MANIFEST.sha256").read_text(encoding="utf-8")
    assert one == (tmp_path / "two" / "MANIFEST.sha256").read_text(encoding="utf-8")
    for line in one.splitlines():
        digest, name = line.split("  ")
        assert hashlib.sha256((tmp_path / "one" / name).read_bytes()).hexdigest() == digest
    assert b"\r" not in (tmp_path / "one" / "summary.json").read_bytes()
    assert b"\r" not in (tmp_path / "one" / "counts.csv").read_bytes()


def test_manifest_skips_itself_and_folders(tmp_path: Path) -> None:
    (tmp_path / "x.txt").write_text("x", encoding="utf-8")
    (tmp_path / "sub").mkdir()
    assert write_manifest(tmp_path) == 1
    assert write_manifest(tmp_path) == 1


def test_added_rows_put_fewest_additions_first() -> None:
    rows = added_rows(explore(given(False, Sameness.FREE), 3, rounds=14))
    totals = [max(t, 0) + max(a, 0) for t, a, *_ in rows]
    assert totals == sorted(totals)
    assert [0, 0, 1, 0, 0] in rows
    assert sum(row[2] for row in rows) == 1 + 3 + 16


def test_free_cost_check_counts_both_alternatives() -> None:
    assert check_free_cost(3) == (2 * (1 + 3 + 16), [])


def test_free_cost_check_reports_a_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "cost_free", lambda state, bra: -1)
    checked, mismatches = check_free_cost(2)
    assert checked == 2 * (1 + 3) and len(mismatches) == checked
    assert mismatches[0].startswith("without_bra/")


def test_a_listed_build_that_is_not_a_build_is_counted(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(evidence, "is_build_of", lambda build, state, change: False)
    assert evidence.write_given(tmp_path)["listed_builds_that_are_not_builds"] == 72


def test_fewer_rounds_than_the_bound_needs(tmp_path: Path) -> None:
    few = Plan(free_bound=4, anchored_bound=3, log_bound=2, rounds=1, layers_upto=4, count_upto=2)
    run = evidence.write_run(tmp_path, Sameness.FREE, False, few)
    assert run["rounds_agreeing_with_unbounded_formula"] == [True, True]


def test_compare_evidence(tmp_path: Path) -> None:
    one, two = tmp_path / "one", tmp_path / "two"
    for folder in (one, two):
        folder.mkdir()
        (folder / "a.csv").write_text("x\n", encoding="utf-8")
        write_manifest(folder)
    assert compare_evidence(one, two) == []
    (one / "lean_axioms.txt").write_text("report\n", encoding="utf-8")
    write_manifest(one)
    assert compare_evidence(one, two) == []
    (one / "a.csv").write_text("y\n", encoding="utf-8")
    (one / "stale.jsonl").write_text("", encoding="utf-8")
    (two / "new.csv").write_text("", encoding="utf-8")
    (two / "MANIFEST.sha256").unlink()
    assert compare_evidence(one, two) == [
        f"only in {one}: stale.jsonl",
        "only in the regeneration: new.csv",
        "differs: a.csv",
        "differs: MANIFEST.sha256 (lean_axioms.txt line left out)",
    ]


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        "--out", str(tmp_path), "--free-bound", "3", "--anchored-bound", "3",
        "--log-bound", "2", "--rounds", "14", "--layers-upto", "4", "--count-upto", "3",
    ]  # fmt: skip
    assert cli.main(args) == 0
    out = capsys.readouterr().out
    assert out.count("checks pass") == 5 and "FAIL" not in out
    assert cli.main([*args, "--check"]) == 0
    assert "matches a fresh regeneration" in capsys.readouterr().out
    (tmp_path / "counts.csv").write_text("edited\n", encoding="utf-8")
    assert cli.main([*args, "--check"]) == 1
    out = capsys.readouterr().out
    assert "differs: counts.csv" in out and "DIFFERS FROM a fresh regeneration" in out


def test_an_empty_comparison_does_not_pass() -> None:
    run: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "rounds_agreeing_with_unbounded_formula": [],
        "answers_reaching_something_new": [],
        "frontier_entries_are_1_plus_2N_per_state_with_N_terms": True,
    }
    assert not cli.run_ok(run)
    run["rounds_agreeing_with_unbounded_formula"] = [True]
    assert cli.run_ok(run)


def test_command_line_fails_when_a_check_fails(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    bad = {
        "results": 1,
        "explored_equals_independent_count": False,
        "round_equals_cost_formula_for_every_result": True,
        "rounds_agreeing_with_unbounded_formula": [True],
        "answers_reaching_something_new": [],
        "frontier_entries_are_1_plus_2N_per_state_with_N_terms": True,
    }
    shared: dict[str, object] = {
        "given": {"listed_builds_that_are_not_builds": 0},
        "free_cost_closed_form_mismatches": [],
    }
    monkeypatch.setattr(
        cli, "write_all", lambda out, plan: {"runs": {"free/without_bra": bad}, **shared}
    )
    assert cli.main(["--out", str(tmp_path)]) == 1
    assert "free/without_bra: 1 results, checks FAIL" in capsys.readouterr().out
    bad["explored_equals_independent_count"] = True
    shared["free_cost_closed_form_mismatches"] = ["x"]
    assert cli.main(["--out", str(tmp_path)]) == 1
    assert "given and free cost: checks FAIL" in capsys.readouterr().out

```

## `atlas/archive/040_genesis_ongoing/tests/test_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_explore.py`
- sha256: `88d78f0c7c7d8636c6de010d56425229db62258749682eca6ccbf418ab36e683`
- words: 565

```python
from __future__ import annotations

import pytest

from xry.changes import Change, Kind, changes
from xry.cost import cost
from xry.explore import Exploration, attempt, check_answers, explore, order, rigid
from xry.orbits import count_states, layer_counts
from xry.state import Sameness, State, canonical, given

COMBOS = [(s, bra) for s in Sameness for bra in (False, True)]


def test_explore_needs_a_legal_start_within_the_bound() -> None:
    with pytest.raises(ValueError):
        explore(State.of(1, [(0, 0)]), 3)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 1)


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_everything_within_the_bound_is_reached_at_its_cost(sameness: Sameness, bra: bool) -> None:
    bound = 3
    expl = explore(given(bra, sameness), bound, rounds=30)
    for n in range(1, bound + 1):
        explored = [0] * (n * (n - 1) + 1)
        for state in expl.depth:
            if state.n == n:
                explored[state.m] += 1
        assert explored == count_states(sameness, n)
    assert all(state.legal and canonical(state) == state for state in expl.depth)
    assert all(cost(state, bra) == r for state, r in expl.depth.items())
    assert expl.depth[expl.start] == 0
    assert sum(expl.new_per_round) == len(expl.depth)
    assert expl.new_per_round[expl.last_new_round] > 0
    assert not any(expl.new_per_round[expl.last_new_round + 1 :])


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_early_rounds_agree_with_the_count_without_bound(sameness: Sameness, bra: bool) -> None:
    bound = 4 if sameness is Sameness.FREE else 3
    expl = explore(given(bra, sameness), bound, rounds=bound)
    exact = layer_counts(sameness, bra, bound)
    assert expl.new_per_round[: bound - 1] == exact[: bound - 1]
    assert expl.new_per_round[bound - 1] < exact[bound - 1]


def test_the_frontier_is_exactly_the_attempts_that_leave_the_bound() -> None:
    bound = 3
    expl = explore(given(False, Sameness.ANCHORED), bound, rounds=30)
    full = [s for s in expl.depth if s.n == bound]
    assert {leave.state for leave in expl.frontier} == set(full)
    assert len(expl.frontier) == len(full) * (1 + 2 * bound)
    by_change = [leave for leave in expl.frontier if leave.by == "the change"]
    assert all(leave.change.kind is Kind.ADD_TERM for leave in by_change)
    assert len(by_change) == len(full)


def test_attempts_are_counted_round_by_round_and_logged() -> None:
    expl = explore(given(True, Sameness.FREE), 3, rounds=20, keep_log=True)
    assert expl.attempts_per_round[0] == 0
    assert expl.attempts_per_round[1] == len(changes(expl.start)) == 6
    assert expl.obstructed_per_round[1] == 3
    assert expl.attempts_per_round == sorted(expl.attempts_per_round)
    assert len(expl.log) == expl.attempts_per_round[-1]
    assert len(expl.log) == sum(len(changes(s)) for s in expl.depth)
    first = expl.log[0]
    assert first.change == Change(Kind.IDENTIFY, 0, 1) and first.answers and first.outcome is None
    beyond = [rec for rec in expl.log if rec.beyond]
    assert beyond and all(rec.change.kind is Kind.ADD_TERM for rec in beyond)


def test_one_attempt() -> None:
    s = given(False, Sameness.FREE)
    assert attempt(s, Change(Kind.ADD_TERM), 2).beyond
    ok = attempt(s, Change(Kind.ADD_TERM), 3)
    assert ok.outcome == canonical(State.of(3, [(0, 1)])) and not ok.answers
    blocked = attempt(s, Change(Kind.ADD_ASSERTION, 1, 1), 3)
    assert blocked.obstruction == ((1, 1),) and len(blocked.answers) == 3


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_answers_reach_nothing_new(sameness: Sameness, bra: bool) -> None:
    expl = explore(given(bra, sameness), 3, rounds=30)
    check = check_answers(expl)
    assert check.failures == ()
    assert check.obstructed > 0 and check.answers_within > 0 and check.answers_beyond > 0


def test_check_answers_reports_what_is_missing() -> None:
    start = canonical(given(False, Sameness.FREE))
    hollow = Exploration(
        start=start,
        bound=3,
        rounds=0,
        depth={start: 0},
        new_per_round=[1],
        attempts_per_round=[0],
        obstructed_per_round=[0],
        frontier=[],
    )
    check = check_answers(hollow)
    assert check.failures and all("/" in f for f in check.failures)
    late = explore(start, 3, rounds=30)
    late.depth[canonical(State.of(1, []))] = 99
    assert any("remove the obstruction" in f for f in check_answers(late).failures)


def test_bound_four_anchored() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 4)
    assert len(expl.depth) == 1 + 8 + 100 + 2864
    assert expl.last_new_round == 17
    assert all(cost(state, False) == r for state, r in expl.depth.items())


def test_rigid_means_every_identification_is_obstructed() -> None:
    assert rigid(given(False, Sameness.FREE)) and rigid(given(True, Sameness.FREE))
    assert not rigid(State.of(1, []))
    assert not rigid(State.of(2, []))
    assert not rigid(State.of(3, [(0, 1), (1, 2)]))
    assert rigid(State.of(3, [(0, 1), (1, 2), (2, 0)]))


def test_order_is_total_on_states() -> None:
    assert order(State.of(2, [])) < order(State.of(2, [(0, 1)])) < order(State.of(3, []))
    assert order(State(2, 0, (0, 1))) != order(State(2, 0, (1, 0)))

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_admission.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_admission.py`
- sha256: `4627bbb262c4363fd646255e0880e748c11b2469716bd1b442a4ab392762ec9f`
- words: 146

```python
from __future__ import annotations

import pytest

from ninth.changes import Change, Kind, first_changes
from ninth.state import DState, empty
from fifteenth.admission import (
    Admission,
    admission_is_a_kind,
    admission_of_reaching,
    admitted_record,
    can_admit,
    not_admitted_record,
    other_relation,
)


def test_reaching_does_not_admit_and_is_neither_xry_nor_xsy() -> None:
    first = first_changes()[0]
    record = admission_of_reaching(empty())
    assert record == not_admitted_record() and str(record) == "not-admitted"
    assert not record.is_assertion() and not record.is_change()
    assert not record.is_xry() and not record.is_xsy()
    assert not record.is_of_relation("r") and not record.is_of_relation("s")
    assert can_admit(empty()) and can_admit(DState.of(1, [], []))
    assert not admission_is_a_kind(record)
    admitted = admitted_record()
    assert admitted.written() == "admitted"
    assert not admitted.is_xry() and not admitted.is_xsy() and not admitted.is_assertion()
    assert Admission(True).admitted and not Admission(False).admitted
    del first


def test_other_relation() -> None:
    assert other_relation("r") == "s" and other_relation("s") == "r"
    with pytest.raises(ValueError, match="r or with s"):
        other_relation("t")


def test_r_and_s_results_share_the_admission_record() -> None:
    r_only = DState.of(2, [(0, 1)], [])
    s_only = DState.of(2, [], [(0, 1)])
    assert admission_of_reaching(r_only) == admission_of_reaching(s_only) == not_admitted_record()
    ident = Change(Kind.IDENTIFY, "", 0, 1)
    del ident

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_changes.py`
- sha256: `2f1b1a1de4d507a3807b02e54c16203552fba9f88010db0f2c1db70ef368795c`
- words: 178

```python
from __future__ import annotations

from ninth.changes import Change, Kind, changes
from ninth.state import DState, empty
from fifteenth.changes import admission_counts, admission_of_outcome, tagged_admit, tagged_perform
from fifteenth.admission import admitted_record, not_admitted_record
from fifteenth.state import Tagged, added, has_term, tagged_start, written


def test_empty_has_one_change_that_does_not_admit() -> None:
    total, admitted, refused = admission_counts(empty())
    assert total == 1 == refused and admitted == 0
    assert not has_term(empty()) and added(empty()) == (0, 0)
    assert written(empty()) == "no terms; asserted nothing"
    assert tagged_start() == Tagged(empty(), not_admitted_record())


def test_admission_counts_never_admit() -> None:
    between = DState.of(2, [(0, 1)], [])
    total, admitted, refused = admission_counts(between)
    assert total == admitted + refused and admitted == 0 and refused == total
    writing = admission_of_outcome(between, Change(Kind.IDENTIFY, "", 0, 1))
    assert writing == not_admitted_record()


def test_tagged_perform_does_not_admit_and_admit_is_not_a_change() -> None:
    start = tagged_start()
    nxt = tagged_perform(start, Change(Kind.ADD_TERM))
    assert nxt.state == DState.of(1, [], []) and nxt.admission == not_admitted_record()
    admitted = tagged_admit(nxt)
    assert admitted.state == nxt.state and admitted.admission == admitted_record()
    two = Tagged(DState.of(2, [(0, 1)], []), admitted_record())
    merged = tagged_perform(two, Change(Kind.IDENTIFY, "", 0, 1))
    assert merged.admission == not_admitted_record() and merged.state.n == 1
    assert any(c.kind is Kind.IDENTIFY for c in changes(DState.of(2, [], [])))

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_evidence.py`
- sha256: `235a82b19b909ad61084490d9d8887f43970cdab8eed972e92da9e4f679de478`
- words: 828

```python
from __future__ import annotations

import json
from pathlib import Path

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from fifteenth import __main__ as cli
from fifteenth import evidence
from fifteenth.admission import admitted_record, not_admitted_record
from fifteenth.changes import admission_counts
from fifteenth.evidence import (
    Plan,
    admissions_ok,
    compare_with_ninth,
    ninth_ok,
    run_tag,
    tagged_ok,
    write_all,
    write_given,
    write_run,
    write_tagged,
)
from fifteenth.explore import explore
from fifteenth.invariants import check_admissions

SMALL = Plan(
    bound=3,
    rounds=4,
    deep_bound=2,
    deep_rounds=3,
    two_term_rounds=4,
    log_bound=2,
    log_rounds=2,
    tagged_bound=2,
    tagged_rounds=4,
)


def test_plan() -> None:
    assert Plan().bound == 3 and Plan().rounds == 6 and Plan().tagged_bound == 2
    assert Plan().runs() == ((3, 6), (3, 5), (2, 8)) and SMALL.runs() == ((3, 4), (2, 3), (2, 4))
    assert run_tag(3, 4) == "bound3_rounds4"


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    tagged = summary["tagged"]
    given = summary["given"]
    assert isinstance(runs, dict) and isinstance(tagged, dict) and isinstance(given, dict)
    assert given["r_and_s_same_admission"] and given["admission_not_assertion"] and given["reaching_does_not_admit"]
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["results_that_reach_what_is_given"] == 1
        assert "is_admitted" not in run["admission_statements_holding_of_every_result"]
        assert "is_not_admitted" in run["admission_statements_holding_of_every_result"]
    assert tagged_ok(tagged)
    assert tagged["one_term_not_admitted_cost"] == 1
    admitted_cost = tagged["one_term_admitted_cost"]
    assert admitted_cost is not None and int(str(admitted_cost)) > 1
    names = {p.name for p in tmp_path.iterdir()}
    assert "given.json" in names and "tagged.json" in names and "summary.json" in names
    assert "attempts_bound2_rounds2.jsonl" in names
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given_doc["the_first_change_does_not_admit"]
    assert given_doc["r_and_s_same_admission"]
    two = runs["bound2_rounds4"]
    assert two["two_term_rounds_equal_closed_form"] is True
    assert two["admissions"]["reaching_never_admits"] is True


def test_check_admissions_reports_disagreements(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 4)
    edges = check_admissions(expl)
    assert edges.checked > 0 and not edges.reaching_admits and not edges.cannot_admit
    assert not edges.assertion_records and not edges.kind_records
    assert not edges.of_relation and not edges.cross_relation_disagree
    assert edges.not_admitted == edges.checked and edges.admitted == 0
    monkeypatch.setattr("fifteenth.explore.admission_of_reaching", lambda _s: admitted_record())
    forced = check_admissions(expl)
    assert forced.reaching_admits
    monkeypatch.setattr("fifteenth.explore.admission_of_reaching", evidence.admission_of_reaching)
    # A relation-dependent record makes an asymmetric result disagree with its
    # r/s exchange, so the cross-relation check fires.
    from fifteenth.admission import admitted_record as _adm, not_admitted_record as _nadm

    monkeypatch.setattr(
        "fifteenth.invariants.admission_of_reaching",
        lambda s: _adm() if s.total_r > s.total_s else _nadm(),
    )
    assert check_admissions(expl).cross_relation_disagree
    monkeypatch.setattr("fifteenth.invariants.admission_of_reaching", evidence.admission_of_reaching)
    monkeypatch.setattr("fifteenth.invariants.can_admit", lambda _s: False)
    assert check_admissions(expl).cannot_admit
    monkeypatch.setattr("fifteenth.invariants.can_admit", lambda _s: True)
    monkeypatch.setattr("fifteenth.admission.Admission.is_assertion", lambda self: True)
    assert check_admissions(expl).assertion_records
    monkeypatch.setattr("fifteenth.admission.Admission.is_assertion", lambda self: False)
    monkeypatch.setattr("fifteenth.invariants.admission_is_a_kind", lambda _r: True)
    assert check_admissions(expl).kind_records
    monkeypatch.setattr("fifteenth.invariants.admission_is_a_kind", lambda _r: False)
    monkeypatch.setattr("fifteenth.admission.Admission.is_of_relation", lambda self, rel: True)
    assert check_admissions(expl).of_relation


def test_admission_counts_can_count_admitted(monkeypatch: pytest.MonkeyPatch) -> None:
    total, admitted, refused = admission_counts(empty())
    assert total == 1 and admitted == 0 and refused == 1
    monkeypatch.setattr("fifteenth.changes.admission_of_reaching", lambda _s: admitted_record())
    total, admitted, refused = admission_counts(empty())
    assert admitted == 1 and refused == 0


def test_compare_with_ninth_notices(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 3)
    good = compare_with_ninth(expl)
    assert ninth_ok(good) and good["same_results"]
    real = explore_ninth

    def drop_empty(start: DState, bound: int, rounds: int, keep_log: bool = False) -> object:
        got = real(start, bound, rounds, keep_log=keep_log)
        got.depth = {s: r for s, r in got.depth.items() if s.n != 0}
        return got

    monkeypatch.setattr(evidence, "explore_ninth", drop_empty)
    bad = compare_with_ninth(expl)
    assert not ninth_ok(bad) and bad["missing_results"] == [] and bad["extra_results"]
    real_seq = evidence.count_shortest_sequences

    def bump(expl_):  # type: ignore[no-untyped-def]
        got = real_seq(expl_)
        first = next(iter(got))
        got = dict(got)
        got[first] = got[first] + 1
        return got

    monkeypatch.setattr(evidence, "count_shortest_sequences", bump)
    monkeypatch.setattr(evidence, "explore_ninth", real)
    seq = compare_with_ninth(expl)
    assert seq["sequence_disagreements"]
    monkeypatch.setattr(evidence, "count_shortest_sequences", real_seq)
    shallow = explore(empty(), 3, 1)
    assert compare_with_ninth(shallow)["explored_equals_independent_count"]
    expl2 = explore(empty(), 2, 3)
    gone = next(s for s in list(expl2.depth) if s.n == 0)
    expl2.depth.pop(gone)
    lost = compare_with_ninth(expl2)
    assert not ninth_ok(lost) and lost["missing_results"] == [gone.key()]
    assert not lost["explored_equals_independent_count"]
    fake = dict(good)
    fake["round_disagreements"] = ["shifted"]
    assert not ninth_ok(fake)


def test_tagged_and_admissions_ok_can_fail() -> None:
    assert not tagged_ok(
        {
            "more_results_than_the_ninth": False,
            "tagged_cost_exceeds_size": True,
            "one_term_not_admitted_cost": 1,
            "one_term_size": 1,
            "one_term_admitted_cost": 2,
        }
    )
    assert not tagged_ok(
        {
            "more_results_than_the_ninth": True,
            "tagged_cost_exceeds_size": True,
            "one_term_not_admitted_cost": 1,
            "one_term_size": 1,
            "one_term_admitted_cost": None,
        }
    )
    assert not tagged_ok(
        {
            "more_results_than_the_ninth": True,
            "tagged_cost_exceeds_size": True,
            "one_term_not_admitted_cost": 1,
            "one_term_size": 1,
            "one_term_admitted_cost": 1,
        }
    )
    assert not admissions_ok(
        {
            "split_agrees": False,
            "checked": 1,
            "reaching_never_admits": True,
            "reaching_admits": [],
            "cannot_admit": [],
            "assertion_records": [],
            "kind_records": [],
            "of_relation": [],
            "cross_relation_disagree": [],
        }
    )
    assert not admissions_ok(
        {
            "split_agrees": True,
            "checked": 1,
            "reaching_never_admits": False,
            "reaching_admits": [],
            "cannot_admit": [],
            "assertion_records": [],
            "kind_records": [],
            "of_relation": [],
            "cross_relation_disagree": [],
        }
    )
    assert admissions_ok({"checked": 0})


def test_write_run_two_term_formula_can_fail(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "two_term_round_count", lambda _r: -1)
    run = write_run(tmp_path, 2, 3, SMALL)
    assert run["two_term_rounds_equal_closed_form"] is False
    assert not cli.run_ok(run)
    deep = write_run(tmp_path, 3, 3, SMALL)
    assert deep["two_term_rounds_equal_closed_form"] is None


def test_write_tagged_and_given(tmp_path: Path) -> None:
    given = write_given(tmp_path)
    tagged = write_tagged(tmp_path, 2, 4)
    assert given["r_and_s_same_admission"]
    assert tagged_ok(tagged)
    assert (tmp_path / "given.json").is_file() and (tmp_path / "tagged.json").is_file()
    assert not_admitted_record().written() == "not-admitted"


def test_given_admission_availability_uses_the_model(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    write_given(tmp_path)
    original = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert original["can_admit_empty"] and original["can_admit_one"]
    monkeypatch.setattr(evidence, "can_admit", lambda state: state.n == 0)
    write_given(tmp_path)
    altered = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert altered["can_admit_empty"] and not altered["can_admit_one"]


def test_main_writes_and_checks(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out = tmp_path / "evidence" / "fifteenth"
    argv = [
        "--out",
        str(out),
        "--bound",
        "2",
        "--rounds",
        "4",
        "--deep-bound",
        "2",
        "--deep-rounds",
        "3",
        "--two-term-rounds",
        "4",
        "--log-bound",
        "2",
        "--log-rounds",
        "2",
        "--tagged-bound",
        "2",
        "--tagged-rounds",
        "4",
    ]
    assert cli.main(argv) == 0
    capsys.readouterr()
    assert cli.main(argv + ["--check"]) == 0
    out2 = capsys.readouterr().out
    assert "check: identical" in out2
    (out / "given.json").write_text("{}", encoding="utf-8")
    assert cli.main(argv + ["--check"]) == 1

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_explore.py`
- sha256: `06c48cc0acb3c00f0d2a7fcea4de1c3ee630855698d6af8bc023f66e52661e28`
- words: 186

```python
from __future__ import annotations

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from fifteenth.admission import admitted_record, not_admitted_record
from fifteenth.cost import cost, tagged_cost
from fifteenth.explore import explore, explore_tagged, admission_performed, tagged_order, tagged_performed
from fifteenth.reach import tagged_reachable
from fifteenth.state import Tagged


def test_explore_matches_the_ninth() -> None:
    fifteenth = explore(empty(), 2, 4)
    ninth = explore_ninth(empty(), 2, 4)
    assert fifteenth.depth == ninth.depth
    assert fifteenth.new_per_round == ninth.new_per_round
    assert fifteenth.last_new_round == 4
    records = {record.written() for _s, _c, _o, record in admission_performed(fifteenth)}
    assert records == {"not-admitted"}
    with_log = explore(empty(), 2, 4, keep_log=True)
    assert with_log.log and with_log.log[0].admission == not_admitted_record()
    assert with_log.admission_per_round[1]["not-admitted"] >= 1
    assert with_log.admission_per_round[1]["admitted"] == 0
    assert with_log.awaiting


def test_tagged_has_more_results_and_a_cost_that_is_not_the_size() -> None:
    expl = explore_tagged(2, 4)
    ninth = explore_ninth(empty(), 2, 4)
    assert len(expl.depth) > len(ninth.depth)
    one = DState.of(1, [], [])
    nothing = Tagged(one, not_admitted_record())
    admitted = Tagged(one, admitted_record())
    assert tagged_cost(expl, nothing) == cost(one) == 1
    found = tagged_cost(expl, admitted)
    assert found is not None and found > 1
    assert tagged_reachable(expl, expl.start, admitted)
    assert tagged_order(nothing)[-1] == "not-admitted"
    steps = list(tagged_performed(expl))
    assert steps and steps[0][0] == expl.start
    with pytest.raises(ValueError, match="at least one term"):
        explore_tagged(0, 1)
    with pytest.raises(ValueError, match="not negative"):
        explore_tagged(2, -1)

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_follows.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_follows.py`
- sha256: `5bf8b951b9713dd90f7eb2a2ba6b1030f1927e6a4895da5989ba42b087bd7597`
- words: 117

```python
from __future__ import annotations

from ninth.state import empty
from fifteenth.admission import admitted_record, not_admitted_record
from fifteenth.explore import explore
from fifteenth.follows import (
    can_be_admitted,
    is_admitted,
    is_assertion_record,
    is_not_admitted,
    admission_verdicts,
    verdicts,
)


def test_admission_statements() -> None:
    expl = explore(empty(), 2, 4)
    found = admission_verdicts(expl)
    names = {v.name for v in found}
    assert names == {"is_not_admitted", "is_admitted", "is_assertion_record", "can_be_admitted"}
    by_name = {v.name: v for v in found}
    assert by_name["is_not_admitted"].follows and by_name["can_be_admitted"].follows
    assert not by_name["is_admitted"].follows and not by_name["is_assertion_record"].follows
    assert by_name["is_admitted"].holds_at is None and by_name["is_admitted"].fails_at is not None
    assert by_name["is_assertion_record"].holds_at is None and by_name["is_assertion_record"].fails_at is not None
    assert is_not_admitted(not_admitted_record()) and not is_not_admitted(admitted_record())
    assert is_admitted(admitted_record()) and not is_admitted(not_admitted_record())
    assert not is_assertion_record(not_admitted_record()) and can_be_admitted(admitted_record())
    state_v = verdicts(expl)
    assert state_v and any(not v.follows_within_bound for v in state_v)

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_launchers.py`
- sha256: `cb13adaeca08d75a43c17659abf155c76de97d3e068b2e035326eececd9648d9`
- words: 70

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

UNIQUE_FLAG = {"generate_fifteenth.py": "--tagged-rounds", "lean_report_fifteenth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_fifteenth.py", "lean_report_fifteenth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "fifteenth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifteenth_leanreport.py`
- sha256: `88adca1ba7cf6e01eb5bfe9d61d869d745997a2656dc0a16920953dc5a6d4d78`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from fifteenth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Fifteenth.t' does not depend on any axioms\r\n\r\n'Seed.Fifteenth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Fifteenth").mkdir(parents=True)
    (root / "Fifteenth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Fifteenth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Fifteenth/Axioms.lean):\n'Seed.Fifteenth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Fifteenth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "fifteenth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifth_changes.py`
- sha256: `bb511dc09db8652a049ef316a6af74c410d70cec90c69c3fe0dd4d9c3c3b0b8d`
- words: 930

```python
from __future__ import annotations

from collections.abc import Iterator
from itertools import product
from math import comb

import pytest

from fifth.changes import (
    KINDS,
    REMOVAL_IS_REFUSAL,
    Answer,
    AnswerKind,
    Change,
    Kind,
    answers,
    attempt_counts,
    changes,
    is_build_of,
    is_change,
    obstruction,
    obstruction_counted,
    one_term_builds,
    perform,
)
from fifth.state import MState, given
from fourth.changes import changes as changes_fourth
from xry.state import Sameness


def legal_states(upto: int, most: int = 2) -> Iterator[MState]:
    """Every legal state with 1..upto terms and no multiplicity above `most`, names on 0 and 1 % n."""
    for n in range(1, upto + 1):
        for mult in product(range(most + 1), repeat=n * n):
            state = MState(n, mult, (0, 1 % n))
            if state.legal:
                yield state


def test_four_kinds_in_the_seeds_order() -> None:
    assert KINDS == (Kind.IDENTIFY, Kind.REMOVE, Kind.ADD_TERM, Kind.ADD_ASSERTION)
    assert all(is_change(Change(kind, 0, 1)) for kind in KINDS)
    assert "refusal" in REMOVAL_IS_REFUSAL
    assert Change(Kind.ADD_TERM).additions == (1, 0) and Change(Kind.ADD_ASSERTION, 0, 1).additions == (0, 1)
    assert Change(Kind.REMOVE, 0, 1).additions == (0, 0) == Change(Kind.IDENTIFY, 0, 1).additions
    g = given(False, Sameness.ANCHORED)
    assert Change(Kind.ADD_TERM).written(g) == "add a term"
    assert Change(Kind.ADD_ASSERTION, 1, 0).written(g) == "add bra"
    assert Change(Kind.REMOVE, 0, 1).written(g) == "remove arb"
    assert Change(Kind.IDENTIFY, 0, 1).written(g) == "identify a and b"


def test_the_list_of_changes_and_its_counts() -> None:
    seen = 0
    for state in legal_states(3):
        listed = changes(state)
        kinds = [c.kind for c in listed]
        assert kinds == sorted(kinds, key=list(Kind).index)
        additions = [sum(c.additions) for c in listed]
        assert additions == sorted(additions)
        attempts, obstructed = attempt_counts(state)
        n = state.n
        assert len(listed) == attempts == comb(n, 2) + state.distinct + 1 + n * n
        assert sum(1 for c in listed if obstruction(state, c)) == obstructed
        assert sum(1 for c in listed if c.kind is Kind.REMOVE) == state.distinct
        assert [c for c in listed if c.kind is Kind.REMOVE] == [Change(Kind.REMOVE, x, y) for x, y in state.pairs]
        # The fourth derivation's changes are the additions of this list.
        ours = [(c.kind, c.x, c.y) for c in listed if c.kind in (Kind.ADD_TERM, Kind.ADD_ASSERTION)]
        assert ours == [(c.kind, c.x, c.y) for c in changes_fourth(state)]
        seen += 1
    assert seen > 100
    g = given(False, Sameness.ANCHORED)
    assert len(changes(g)) == 7 and attempt_counts(g) == (7, 3)
    assert attempt_counts(given(True, Sameness.ANCHORED)) == (8, 3)
    assert attempt_counts(MState.of(2, [], (0, 1))) == (6, 2)


def test_perform_each_kind() -> None:
    s = given(True, Sameness.ANCHORED)
    assert perform(s, Change(Kind.ADD_TERM)) == MState.of(3, [(0, 1), (1, 0)], (0, 1))
    assert perform(s, Change(Kind.ADD_ASSERTION, 0, 1)) == MState.of(2, [(0, 1), (0, 1), (1, 0)], (0, 1))
    assert perform(s, Change(Kind.REMOVE, 1, 0)) == given(False, Sameness.ANCHORED)
    assert perform(s, Change(Kind.IDENTIFY, 0, 1)) == MState.of(1, [(0, 0), (0, 0)], (0, 0))
    assert not perform(s, Change(Kind.IDENTIFY, 0, 1)).legal
    assert not perform(s, Change(Kind.ADD_ASSERTION, 1, 1)).legal
    with pytest.raises(ValueError):
        perform(s, Change(Kind.REMOVE, 0, 0))
    three = MState.of(3, [(0, 1), (2, 1)], (0, 1))
    assert perform(three, Change(Kind.IDENTIFY, 0, 2)) == MState.of(2, [(0, 1), (0, 1)], (0, 1))
    assert perform(three, Change(Kind.IDENTIFY, 1, 2)) == MState.of(2, [(0, 1), (1, 1)], (0, 1))


def test_obstructed_exactly_when_xrx_would_be_asserted() -> None:
    seen = 0
    for state in legal_states(3):
        for change in changes(state):
            blocked = bool(obstruction(state, change))
            assert blocked == (not perform(state, change).legal)
            if change.kind is Kind.IDENTIFY:
                assert blocked == state.related(change.x, change.y)
                assert set(obstruction(state, change)) <= {(change.x, change.y), (change.y, change.x)}
            elif change.kind is Kind.ADD_ASSERTION:
                assert blocked == (change.x == change.y)
            else:
                assert not blocked
            counted = obstruction_counted(state, change)
            assert [(x, y) for x, y, _ in counted] == list(obstruction(state, change))
            assert all(k == (1 if change.kind is Kind.ADD_ASSERTION else state.mult_of(x, y)) for x, y, k in counted)
            seen += blocked
    assert seen > 0


def test_answers_to_an_obstructed_identification() -> None:
    s = MState.of(2, [(0, 1), (0, 1), (1, 0)], (0, 1))
    change = Change(Kind.IDENTIFY, 0, 1)
    got = answers(s, change)
    assert [a.kind for a in got] == [AnswerKind.REFUSE, AnswerKind.REMOVE_OBSTRUCTION, AnswerKind.BUILD]
    refuse, removal, build = got
    assert refuse.result == s and refuse.performed == 0
    assert removal.completes and removal.performed == 4
    assert [c.kind for c in removal.further] == [Kind.REMOVE] * 3
    assert removal.result == MState.of(1, [], (0, 0)) and removal.result.legal
    assert build.result == s and build.performed == 0 and not build.completes
    assert is_build_of(build.result, s, change)
    assert obstruction_counted(s, change) == ((0, 1, 2), (1, 0, 1))
    one_way = answers(given(False, Sameness.FREE), change)
    assert one_way[1].performed == 2 and one_way[1].result == MState.of(1, [])


def test_answers_to_adding_xrx_are_the_fourth_derivations() -> None:
    s = given(False, Sameness.ANCHORED)
    change = Change(Kind.ADD_ASSERTION, 0, 0)
    got = answers(s, change)
    assert [a.kind for a in got] == [AnswerKind.REFUSE, AnswerKind.BUILD, AnswerKind.BUILD]
    assert all(a.result.legal for a in got) and got[0].result == s
    for build in got[1:]:
        assert build.performed == 2 and not build.completes
        assert [c.kind for c in build.further] == [Kind.ADD_TERM, Kind.ADD_ASSERTION]
        assert is_build_of(build.result, s, change)
    assert got[1].result.pairs == ((0, 1), (0, 2)) and got[2].result.pairs == ((0, 1), (2, 0))
    assert [b.result for b in got[1:]] == list(one_term_builds(s, 0))
    with pytest.raises(ValueError):
        answers(s, Change(Kind.ADD_TERM))
    with pytest.raises(ValueError):
        answers(s, Change(Kind.REMOVE, 0, 1))
    with pytest.raises(ValueError):
        answers(MState.of(2, [], (0, 1)), Change(Kind.IDENTIFY, 0, 1))
    assert Answer(AnswerKind.REFUSE, (Change(Kind.ADD_TERM),), True, s).performed == 2


def test_is_build_of() -> None:
    s = MState.of(3, [(0, 1), (1, 2)], (0, 1))
    add = Change(Kind.ADD_ASSERTION, 2, 2)
    assert all(is_build_of(b, s, add) for b in one_term_builds(s, 2))
    assert not is_build_of(MState.of(3, [(0, 1), (1, 2), (2, 2)], (0, 1)), s, add)  # illegal
    assert not is_build_of(s, s, Change(Kind.ADD_ASSERTION, 0, 2))  # unobstructed
    ident = Change(Kind.IDENTIFY, 0, 2)
    assert not obstruction(s, ident)
    assert not is_build_of(s, s, ident)  # unobstructed
    blocked = Change(Kind.IDENTIFY, 1, 2)
    assert is_build_of(s, s, blocked)
    assert not is_build_of(MState.of(4, [(0, 1), (1, 2)], (0, 1)), s, blocked)  # a term added
    assert not is_build_of(MState.of(3, [(0, 1), (1, 2)], (1, 0)), s, blocked)  # names moved
    assert not is_build_of(MState.of(3, [(0, 1)], (0, 1)), s, blocked)  # an assertion missing
    assert not is_build_of(MState.of(3, [(0, 1), (1, 2), (0, 2)], (0, 1)), s, blocked)  # something else added
    assert not is_build_of(MState.of(3, [(0, 1), (1, 2)], (0, 1)), s, Change(Kind.REMOVE, 0, 1))

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifth_cost_reach.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifth_cost_reach.py`
- sha256: `1a57ff6018e08a83d4921723186d7cd5c4a3e578947cbf590e6c4608bfaf7094`
- words: 826

```python
from __future__ import annotations

from itertools import product

import pytest

from fifth.changes import Change, Kind, changes, obstruction, perform
from fifth.cost import (
    contains_given,
    cost,
    cost_anchored,
    cost_free,
    cost_free_by_placement,
    given_size,
    has_two_way,
    lost,
    lost_free,
    raises_by_one,
)
from fifth.explore import explore, performed
from fifth.reach import (
    contains,
    embedding,
    mutual,
    reach_graph,
    reachable,
    reachable_by_search,
    reachable_fourth,
    reachable_in_graph,
)
from fifth.state import MState, canonical, given
from xry.state import Sameness

ARB = given(False, Sameness.ANCHORED)
BOTH = given(True, Sameness.ANCHORED)
EMPTY = MState.of(2, [], (0, 1))
ONE = MState.of(1, [], (0, 0))
MERGED = MState.of(2, [(0, 1)], (0, 0))


def test_destroyed_givens() -> None:
    with pytest.raises(ValueError):
        lost(given(False, Sameness.FREE), False)
    assert lost(ARB, False) == 0 and lost(ARB, True) == 1
    assert lost(BOTH, True) == 0 and lost(EMPTY, False) == 1 and lost(EMPTY, True) == 2
    assert lost(ONE, False) == 2 and lost(ONE, True) == 3 and lost(MERGED, True) == 3
    assert lost(MState.of(2, [(1, 0)], (0, 1)), True) == 1
    assert lost_free(MState.of(1, []), False) == 2 and lost_free(MState.of(3, []), True) == 2
    assert lost_free(MState.of(2, [(0, 1)]), True) == 1 and lost_free(MState.of(2, [(0, 1), (1, 0)]), True) == 0
    assert lost_free(MState.of(2, [(0, 1), (0, 1)]), False) == 0


def test_cost_in_closed_form() -> None:
    assert given_size(False) == 3 and given_size(True) == 4
    assert contains_given(ARB, False) and has_two_way(BOTH)
    assert cost_anchored(ARB, False) == 0 and cost_anchored(BOTH, True) == 0
    assert cost_anchored(BOTH, False) == 1 and cost_anchored(ARB, True) == 1  # remove bra
    assert cost_anchored(EMPTY, False) == 1 and cost_anchored(EMPTY, True) == 2
    assert cost_anchored(ONE, False) == 2 and cost_anchored(ONE, True) == 3
    assert cost_anchored(MERGED, False) == 4  # remove arb, identify, add the term, add arc
    assert cost_anchored(MState.of(2, [(0, 1), (1, 1)], (0, 1)), False) is None
    assert cost_anchored(MState(0, (), None), False) is None
    assert cost_free(MState.of(1, []), False) == 2 and cost_free(MState.of(2, []), False) == 1
    assert cost_free(MState.of(2, [(0, 1)]), True) == 1 and cost_free(MState.of(3, [(1, 2), (2, 1)]), True) == 1
    assert cost_free(MState.of(2, [(0, 1), (0, 1), (0, 1)]), False) == 2
    assert cost_free(MState.of(2, [(0, 0)]), False) is None and cost_free_by_placement(MState.of(2, [(0, 0)]), False) is None
    assert cost(ONE, False) == 2 and cost(MState(2, EMPTY.mult), False) == 1
    for bra in (False, True):
        for n in (1, 2, 3):
            for mult in product(range(3), repeat=n * n):
                state = MState(n, mult)
                assert cost_free(state, bra) == cost_free_by_placement(state, bra)


def test_which_changes_raise_the_cost_by_one() -> None:
    with pytest.raises(ValueError):
        raises_by_one(given(False, Sameness.FREE), Change(Kind.ADD_TERM), False)
    assert raises_by_one(ARB, Change(Kind.ADD_TERM), False)
    assert raises_by_one(ARB, Change(Kind.ADD_ASSERTION, 0, 1), False)  # arb twice
    assert raises_by_one(ARB, Change(Kind.ADD_ASSERTION, 1, 0), False)  # bra, not given
    assert not raises_by_one(ARB, Change(Kind.ADD_ASSERTION, 1, 0), True)  # restores bra
    assert raises_by_one(ARB, Change(Kind.REMOVE, 0, 1), False)  # destroys arb
    assert not raises_by_one(MState.of(2, [(0, 1), (0, 1)], (0, 1)), Change(Kind.REMOVE, 0, 1), False)
    assert raises_by_one(EMPTY, Change(Kind.IDENTIFY, 0, 1), False)
    assert not raises_by_one(MState.of(3, [], (0, 1)), Change(Kind.IDENTIFY, 0, 2), False)
    assert not raises_by_one(MState.of(2, [], (0, 0)), Change(Kind.IDENTIFY, 0, 1), False)
    assert not raises_by_one(MERGED, Change(Kind.REMOVE, 0, 1), False)
    for bra in (False, True):
        expl = explore(given(bra, Sameness.ANCHORED), 3, 6)
        for state, change, out in performed(expl):
            assert raises_by_one(state, change, bra) == (cost(out, bra) == expl.depth[state] + 1)


def test_reachability_is_decided_by_the_names() -> None:
    with pytest.raises(ValueError):
        reachable(given(False, Sameness.FREE), ARB)
    assert reachable(ARB, BOTH) and reachable(BOTH, ARB) and mutual(ARB, BOTH)
    assert reachable(ARB, EMPTY) and reachable(EMPTY, ARB) and reachable(ARB, ONE) and reachable(ARB, MERGED)
    assert not reachable(ONE, ARB) and not reachable(MERGED, EMPTY) and reachable(ONE, MERGED) and reachable(MERGED, ONE)
    assert not mutual(ARB, ONE)
    assert not reachable(ARB, MState.of(2, [(0, 0)], (0, 1)))  # illegal target
    assert not reachable(MState.of(2, [(0, 0)], (0, 1)), ARB)
    free = given(False, Sameness.FREE)
    assert reachable(free, MState.of(1, [])) and reachable(MState.of(1, []), free)
    assert not reachable(free, MState(0, ()))
    assert contains(ARB, BOTH) and embedding(ARB, BOTH) == (0, 1) and reachable_fourth(ARB, BOTH)


def test_search_within_a_bound() -> None:
    assert reachable_by_search(ARB, 2, 0) == {canonical(ARB)}
    one = reachable_by_search(ARB, 2, 1)
    assert canonical(EMPTY) in one and canonical(BOTH) in one and len(one) == 4
    assert canonical(ONE) in reachable_by_search(ARB, 2, 2)
    assert canonical(ARB) in reachable_by_search(ONE, 3, 5) or not reachable(ONE, ARB)


@pytest.mark.parametrize(("sameness", "bra"), [(Sameness.FREE, False), (Sameness.ANCHORED, True), (Sameness.ANCHORED, False)])
def test_criterion_agrees_with_the_graph_search(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 3, 4
    expl = explore(given(bra, sameness), bound, rounds)
    graph = reach_graph(explore(given(bra, sameness), bound, rounds + 3))
    results = set(expl.depth)
    assert results <= set(graph)
    for s in results:
        found = reachable_in_graph(graph, s) & results
        assert found == {t for t in results if reachable(s, t)}
        assert s in found
    if sameness is Sameness.FREE:
        assert all(reachable(s, t) for s in results for t in results)
    else:
        merged = [s for s in results if s.names is not None and s.names[0] == s.names[1]]
        apart = [s for s in results if s not in merged]
        assert merged and apart
        assert all(not reachable(s, t) for s in merged for t in apart)
        assert all(reachable(s, t) for s in apart for t in results)
        assert all(reachable(s, t) for s in merged for t in merged)


def test_the_graph_only_holds_performed_changes_among_results() -> None:
    expl = explore(ARB, 2, 3)
    graph = reach_graph(expl)
    for state, outs in graph.items():
        for out in outs:
            assert out in expl.depth
            assert any(
                not obstruction(state, c) and canonical(perform(state, c)) == out for c in changes(state)
            )
        assert len(set(outs)) == len(outs)
    assert graph[canonical(ARB)]

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifth_evidence.py`
- sha256: `18cdda970364808a340dedbc0885cdf240fb7a0d24a6434bd947f93a70cb00a2`
- words: 1600

```python
from __future__ import annotations

import csv
import json
from pathlib import Path

import pytest

from fifth import __main__ as cli
from fifth import evidence
from fifth.changes import REMOVAL_IS_REFUSAL, Change, Kind
from fifth.evidence import (
    Plan,
    check_changes,
    check_free_cost,
    compare_with_fourth,
    destroyed,
    run_tag,
    two_term_round_count,
    write_all,
    write_census,
    write_given,
    write_reach,
    write_run,
)
from fifth.explore import Exploration, attempt, count_shortest_sequences, explore, performed
from fifth.state import MState, canonical, given
from fourth.explore import explore as explore_fourth
from xry.state import Sameness

SMALL = Plan(
    free_bound=3,
    anchored_bound=3,
    rounds=4,
    census_bound=4,
    deep_bound=3,
    deep_rounds=5,
    two_term_rounds=6,
    log_bound=2,
    log_rounds=3,
    reach_bound=3,
    reach_rounds=4,
    reach_extra=3,
    layers_upto=4,
    count_upto=3,
    count_total_upto=5,
)


def test_plan() -> None:
    assert Plan().bound(Sameness.FREE) == 5 and Plan().bound(Sameness.ANCHORED) == 4
    assert Plan().rounds == 8 and Plan().two_term_rounds == 100 and Plan().census_bound == 5
    assert Plan().runs(Sameness.FREE) == ((5, 8), (3, 12), (2, 100))
    assert SMALL.runs(Sameness.ANCHORED) == ((3, 4), (3, 5), (2, 6))
    assert run_tag(Sameness.FREE, True, 3, 4) == "bound3_rounds4_free_with_bra"
    assert [two_term_round_count(False, r) for r in range(6)] == [1, 3, 5, 6, 8, 10]
    assert [two_term_round_count(True, r) for r in range(6)] == [1, 4, 6, 7, 8, 10]


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    reach = summary["reachability"]
    census = summary["anchored_census"]
    assert isinstance(runs, dict) and isinstance(reach, dict) and isinstance(census, dict)
    assert len(runs) == 12 and len(reach) == 4 and len(census) == 2
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["answers_removing_the_obstruction"] > 0
        assert run["changes_checked"] > 0
        assert run["changes_lowering_the_round"] > 0 and run["changes_keeping_the_round"] == 0
        assert run["changes_lowering"]["terms"] > 0 and run["changes_lowering"]["a_multiplicity"] > 0
        assert run["results_with_fewer_terms_or_assertions_than_given"] > 0
        assert run["results_with_a_two_change_cycle"] == run["results"]
        assert run["results_that_reach_what_is_given"] > 1
        assert run["results_with_exact_sequence_count"] <= run["results"]
        assert run["results_containing_what_is_given"] == run["fourth_derivation_results"] < run["results"]
        assert run["statements_holding_in_every_result"] == ["at_least_one_term", "no_xrx"]
        for name in ("something_asserted", "nothing_twice", "nothing_asserted", "at_least_two_terms"):
            assert name in run["statements_that_do_not_follow"], (tag, name)
        if "anchored" in tag:
            assert "arb_asserted" in run["statements_that_do_not_follow"]
            assert run["results_with_the_names_one_term"] > 0
            assert "names_merged" in run["statements_that_do_not_follow"]
            assert run["results_that_reach_what_is_given"] == run["results"] - run["results_with_the_names_one_term"]
        else:
            assert run["results_that_reach_what_is_given"] == run["results"]
    for tag, pairs in reach.items():
        assert cli.reach_ok(pairs), tag
        assert pairs["disagreements"] == [] and pairs["reachable_under_the_fourth_seed_but_not_the_fifth"] == 0
        assert pairs["of_which_reachable_under_the_fifth_seed"] > pairs["of_which_reachable_under_the_fourth_seed"]
        if "anchored" in tag:
            assert pairs["ordered_pairs_unreachable"] > 0
        else:
            assert pairs["ordered_pairs_unreachable"] == 0
    for count in census.values():
        assert cli.census_ok(count) and count["bound_on_terms"] == 4 and count["rounds"] == 4
    two = runs["anchored/without_bra/bound2_rounds6"]
    assert two["results"] == sum(two_term_round_count(False, r) for r in range(7)) == 45
    assert two["two_term_rounds_equal_closed_form"] is True and two["two_term_sequences_equal_binomial"] is True
    assert runs["free/without_bra/bound2_rounds6"]["two_term_rounds_equal_closed_form"] is None
    assert runs["free/without_bra/bound2_rounds6"]["two_term_sequences_equal_binomial"] is None
    main = runs["anchored/without_bra/bound3_rounds4"]
    assert main["results"] == 129 and main["rounds_agreeing_with_unbounded_formula"] == [True, True]
    assert main["results_by_destroyed_givens"] == {"0": 99, "1": 25, "2": 5}
    assert main["frontier_entries"] == main["frontier_states"] * 7
    assert summary["given"] == {"listed_builds_that_are_not_builds": 0}
    assert summary["free_cost_closed_form_mismatches"] == []
    counts = summary["independent_counts"]
    assert isinstance(counts, dict) and counts["fourth_counts_are_the_lost_zero_part"] is True
    assert counts["totals"] == {"free": [1, 12, 83], "anchored": [1, 42, 698]}

    names = {p.name for p in tmp_path.iterdir()}
    for tag in ("free_without_bra", "free_with_bra", "anchored_without_bra", "anchored_with_bra"):
        for run_ in ("bound3_rounds4", "bound3_rounds5", "bound2_rounds6"):
            for stem in ("results", "added", "frontier", "rounds", "follows"):
                assert f"{stem}_{run_}_{tag}.csv" in names
        assert f"reach_bound3_rounds4_{tag}.csv" in names
        assert f"attempts_bound2_rounds3_{tag}.jsonl" in names
    assert {"given.json", "counts.csv", "summary.json", "MANIFEST.sha256"} <= names

    with (tmp_path / "results_bound3_rounds4_anchored_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    assert len(rows) == 129 and rows[0]["state"] == "2:01:0-1*1" and rows[0]["round_first_reached"] == "0"
    assert all(row["fewest_changes_by_formula"] == row["round_first_reached"] for row in rows)
    assert {row["destroyed_givens"] for row in rows} == {"0", "1", "2"}
    assert sum(int(row["names_one_term"]) for row in rows) == 5
    assert all(row["reaches_what_is_given"] == str(1 - int(row["names_one_term"])) for row in rows)
    with (tmp_path / "attempts_bound2_rounds3_anchored_without_bra.jsonl").open(encoding="utf-8") as handle:
        records = [json.loads(line) for line in handle]
    first = records[0]
    assert first["change"] == "identify a and b" and first["obstruction"] == ["arb"] and first["kind"] == "identify two terms"
    assert [a["answer"] for a in first["answers"]] == ["refused", "remove the obstruction", "build structure"]
    assert first["answers"][1]["further"] == ["remove arb"] and first["answers"][1]["changes_performed"] == 2
    assert first["remove_the_obstruction"] is None
    loop = next(r for r in records if r["change"] == "add ara")
    assert loop["remove_the_obstruction"] == REMOVAL_IS_REFUSAL and loop["obstruction"] == ["ara"]
    removal = next(r for r in records if r["change"] == "remove arb")
    assert removal["changes_a_multiplicity_to"] == 0 and removal["outcome"] == "2:01:"
    twice = next(r for r in records if r["change"] == "add arb")
    assert twice["changes_a_multiplicity_to"] == 2
    counted = next(r for r in records if r["obstruction"] and "(" in r["obstruction"][0])
    assert counted["kind"] == "identify two terms"
    with (tmp_path / "reach_bound3_rounds4_anchored_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        reach_rows = list(csv.DictReader(handle))
    assert all(row["criterion_agrees_with_search"] == "1" for row in reach_rows)
    assert any(row["fourth_results_it_reached_under_the_fourth_seed"] == "" for row in reach_rows)
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    block = given_doc["anchored/without_bra"]
    assert block["changes"] == 7 and block["of_which_obstructed"] == 3
    assert block["reaches_the_other_beginning"] and block["the_other_beginning_reaches_it"]
    assert block["reaches_the_one_term_state"] and not block["the_one_term_state_reaches_it"]
    assert block["arb_asserted_twice_reaches_what_is_given"] and block["nothing_asserted_reaches_what_is_given"]
    assert block["cost_of_nothing_asserted"] == 1 and block["cost_of_the_one_term_state"] == 2
    assert given_doc["free/with_bra"]["the_one_term_state_reaches_it"]


def test_destroyed_under_both_readings() -> None:
    assert destroyed(MState.of(2, [], (0, 1)), False) == 1 and destroyed(MState.of(2, []), False) == 1
    assert destroyed(MState.of(1, [], (0, 0)), True) == 3 and destroyed(MState.of(1, []), True) == 3


def test_check_changes_reports_disagreements() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, 4)
    edges = check_changes(expl, False)
    assert edges.checked > 0 and not edges.cost_raised_by_more_than_one and not edges.cost_rule_disagreements
    assert not edges.names_told_apart_again and edges.round_raised > edges.round_lowered > 0 == edges.round_kept
    assert set(edges.lowering) == {"a_multiplicity", "fewest_classes", "size", "terms", "total_multiplicity"}
    free = check_changes(explore(given(False, Sameness.FREE), 3, 4), False)
    assert free.checked > 0 and not free.cost_rule_disagreements
    other = check_changes(expl, True)  # the potential and the rule are about changes, not the beginning
    assert not other.cost_rule_disagreements and not other.cost_raised_by_more_than_one


def test_check_changes_sees_names_told_apart(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(given(False, Sameness.ANCHORED), 2, 3)
    monkeypatch.setattr(evidence, "names_stay_merged", lambda s, o: False)
    assert check_changes(expl, False).names_told_apart_again


def test_check_changes_reports_cost_disagreements(monkeypatch: pytest.MonkeyPatch) -> None:
    # The cost invariant and the per-change rule always hold, so their failure
    # branches never fire on correct code; force each to prove the check bites.
    expl = explore(given(False, Sameness.ANCHORED), 3, 4)
    monkeypatch.setattr(evidence, "cost_rises_by_at_most_one", lambda state, out, bra: False)
    assert check_changes(expl, False).cost_raised_by_more_than_one
    monkeypatch.setattr(evidence, "raises_by_one", lambda state, change, bra: True)
    assert check_changes(expl, False).cost_rule_disagreements


def test_check_changes_counts_a_change_that_keeps_the_round() -> None:
    # A change never keeps the round (the cost moves by exactly one); force one
    # edge to, so the step == 0 branch is exercised.
    expl = explore(given(False, Sameness.ANCHORED), 3, 4)
    state, _change, out = next(iter(performed(expl)))
    expl.depth[out] = expl.depth[state]
    assert check_changes(expl, False).round_kept > 0


def test_compare_with_fourth_notices_a_difference() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, 4)
    fourth = explore_fourth(given(False, Sameness.ANCHORED), 3, 4)
    sequences = count_shortest_sequences(expl)
    good = compare_with_fourth(expl, fourth, sequences, False)
    assert good["same_results_and_rounds_as_fourth_derivation"] and good["same_shortest_sequence_counts_as_fourth_derivation"]
    sequences[expl.start] = 5
    bad = compare_with_fourth(expl, fourth, sequences, False)
    assert bad["same_results_and_rounds_as_fourth_derivation"] and not bad["same_shortest_sequence_counts_as_fourth_derivation"]
    fourth.depth[canonical(MState.of(3, [], (0, 1)))] = 99  # not a result of the fourth seed
    assert not compare_with_fourth(expl, fourth, sequences, False)["same_results_and_rounds_as_fourth_derivation"]


def test_free_cost_check_reports_a_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    checked, mismatches = check_free_cost(2, 1)
    assert checked > 0 and mismatches == []
    monkeypatch.setattr(evidence, "cost_free", lambda state, bra: -1)
    checked, mismatches = check_free_cost(2, 1)
    assert len(mismatches) == checked


def test_two_term_binomial_check_can_fail(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    # Force the shortest-sequence counts to a wrong constant so the binomial
    # identity fails, proving the check is not vacuous.
    monkeypatch.setattr(evidence, "count_shortest_sequences", lambda expl: {state: 1 for state in expl.depth})
    run = write_run(tmp_path, Sameness.ANCHORED, False, 2, 3, SMALL)
    assert run["two_term_sequences_equal_binomial"] is False and not cli.run_ok(run)


def test_reach_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # Starve the graph search so it finds only the state itself; the names
    # criterion then reaches pairs the search does not, proving the
    # agreement check bites.
    monkeypatch.setattr(evidence, "reachable_in_graph", lambda graph, s: {s})
    got = write_reach(tmp_path, Sameness.FREE, False, SMALL)
    assert not got["criterion_agrees_with_search"] and got["disagreements"]
    assert not cli.reach_ok(got)


def test_write_run_and_census_and_given_and_reach_alone(tmp_path: Path) -> None:
    run = write_run(tmp_path, Sameness.FREE, True, 3, 3, SMALL)
    assert cli.run_ok(run) and run["results"] == 33
    census = write_census(Sameness.ANCHORED, True, 3, 3)
    assert cli.census_ok(census) and census["results"] != 0
    assert write_given(tmp_path) == {"listed_builds_that_are_not_builds": 0}
    reach = write_reach(tmp_path, Sameness.ANCHORED, False, Plan(reach_bound=2, reach_rounds=3, reach_extra=2))
    assert cli.reach_ok(reach) and reach["results_with_the_names_one_term"] != 0


def test_the_checks_fail_when_a_number_is_wrong() -> None:
    good: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "rounds_agreeing_with_unbounded_formula": [True],
        "two_term_rounds_equal_closed_form": None,
        "same_results_and_rounds_as_fourth_derivation": True,
        "same_shortest_sequence_counts_as_fourth_derivation": True,
        "attempts_equal_formula": True,
        "obstructed_equal_formula": True,
        "answers_reaching_something_new": [],
        "answers_removing_the_obstruction": 3,
        "cost_raised_by_more_than_one": [],
        "cost_rule_disagreements": [],
        "names_told_apart_again": [],
        "frontier_entries_are_1_plus_2N_per_state_with_N_terms": True,
        "results_with_a_two_change_cycle": 7,
        "results": 7,
        "two_term_sequences_equal_binomial": None,
        "results_that_reach_what_is_given": 5,
    }
    assert cli.run_ok(good)
    for key, wrong in (
        ("explored_equals_independent_count", False),
        ("rounds_agreeing_with_unbounded_formula", [True, False]),
        ("answers_removing_the_obstruction", 0),
        ("results_with_a_two_change_cycle", 6),
        ("results_that_reach_what_is_given", 1),
        ("cost_rule_disagreements", ["x"]),
    ):
        assert not cli.run_ok({**good, key: wrong}), key
    reach: dict[str, object] = {
        "criterion_agrees_with_search": True,
        "ordered_pairs": 4,
        "unordered_pairs_reachable_both_ways": 1,
        "fourth_reachability_implies_fifth": True,
        "ordered_pairs_of_fourth_results": 1,
    }
    assert cli.reach_ok(reach) and not cli.reach_ok({**reach, "unordered_pairs_reachable_both_ways": 0})
    census: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "same_results_and_rounds_as_fourth_derivation": True,
        "same_shortest_sequence_counts_as_fourth_derivation": True,
    }
    assert cli.census_ok(census) and not cli.census_ok({**census, "round_equals_cost_formula_for_every_result": False})
    summary: dict[str, object] = {
        "free_cost_closed_form_mismatches": [],
        "given": {"listed_builds_that_are_not_builds": 0},
        "independent_counts": {"fourth_counts_are_the_lost_zero_part": True},
    }
    assert cli.shared_ok(summary)
    assert not cli.shared_ok({**summary, "independent_counts": {"fourth_counts_are_the_lost_zero_part": False}})


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        "--out", str(tmp_path), "--free-bound", "2", "--anchored-bound", "2", "--rounds", "2",
        "--census-bound", "3", "--deep-bound", "2", "--deep-rounds", "3", "--two-term-rounds", "3",
        "--log-bound", "2", "--log-rounds", "2", "--reach-bound", "2", "--reach-rounds", "2",
        "--reach-extra", "2", "--layers-upto", "3", "--count-upto", "2", "--count-total-upto", "3",
    ]  # fmt: skip
    assert cli.main(args) == 0
    out = capsys.readouterr().out
    assert "checks pass" in out and "FAIL" not in out
    assert cli.main([*args, "--check"]) == 0
    assert "matches a fresh regeneration" in capsys.readouterr().out
    (tmp_path / "counts.csv").write_text("changed\n", encoding="utf-8")
    assert cli.main([*args, "--check"]) == 1
    assert "DIFFERS FROM" in capsys.readouterr().out


def test_a_failing_check_is_reported(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "run_ok", lambda run: False)
    args = [
        "--out", str(tmp_path), "--free-bound", "2", "--anchored-bound", "2", "--rounds", "1",
        "--census-bound", "0", "--deep-bound", "2", "--deep-rounds", "1", "--two-term-rounds", "1",
        "--log-bound", "2", "--log-rounds", "1", "--reach-bound", "2", "--reach-rounds", "1",
        "--reach-extra", "1", "--layers-upto", "1", "--count-upto", "1", "--count-total-upto", "1",
    ]  # fmt: skip
    assert cli.main(args) == 1
    assert "FAIL" in capsys.readouterr().out


def test_attempt_record_of_an_unobstructed_change() -> None:
    s = given(False, Sameness.ANCHORED)
    rec = evidence.attempt_record(attempt(s, Change(Kind.ADD_TERM), 3), 1)
    assert rec["adds"] == [1, 0] and rec["changes_a_multiplicity_to"] is None and rec["answers"] == []
    beyond = evidence.attempt_record(attempt(s, Change(Kind.ADD_TERM), 2), 1)
    assert beyond["beyond_bound"] and beyond["outcome"] is None


def test_exploration_awaiting_and_two_term_binomial_without_names() -> None:
    expl = explore(given(False, Sameness.FREE), 2, 3)
    assert evidence._two_term_binomial(expl, count_shortest_sequences(expl), False) is None
    hollow = Exploration(
        start=expl.start, bound=2, rounds=3, depth={expl.start: 0}, new_per_round=[1],
        attempts_per_round=[0], obstructed_per_round=[0], frontier=[],
    )  # fmt: skip
    assert hollow.awaiting == []

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifth_explore.py`
- sha256: `2aa26585dfcdb5c58e41c9770cbc78028eee537d37e2bdf90f8299597690890a`
- words: 1195

```python
from __future__ import annotations

from math import comb

import pytest

from fifth import explore as module
from fifth.changes import Answer, AnswerKind, Change, Kind, attempt_counts, changes
from fifth.cost import cost, lost
from fifth.explore import (
    Exploration,
    attempt,
    check_answers,
    count_shortest_sequences,
    cycle,
    explore,
    order,
    performed,
    removal_answers,
    sequences_exact,
)
from fifth.orbits import layer_counts
from fifth.state import MState, canonical, given
from fourth.explore import count_sequences as count_sequences_fourth
from fourth.explore import explore as explore_fourth
from xry.state import Sameness

COMBOS = [(s, bra) for s in Sameness for bra in (False, True)]


def test_explore_needs_a_legal_start_within_the_bound() -> None:
    with pytest.raises(ValueError):
        explore(MState.of(1, [(0, 0)]), 3)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 1)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 3, rounds=-1)
    none = explore(given(False, Sameness.FREE), 3, rounds=0)
    assert len(none.depth) == 1 and none.awaiting == [none.start] and none.last_new_round == 0


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_every_result_is_reached_at_its_cost(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 3, 6
    expl = explore(given(bra, sameness), bound, rounds)
    assert all(state.legal and state.n >= 1 and canonical(state) == state for state in expl.depth)
    assert all(cost(state, bra) == r for state, r in expl.depth.items())
    assert expl.depth[expl.start] == 0
    assert sum(expl.new_per_round) == len(expl.depth)
    assert expl.last_new_round == rounds
    assert {s for s in expl.awaiting} == {s for s, r in expl.depth.items() if r == rounds}
    assert expl.awaiting == sorted(expl.awaiting, key=order)
    assert any(state.n == 1 for state in expl.depth)
    assert any(state.m == 0 for state in expl.depth)
    if sameness is Sameness.ANCHORED:
        assert any(state.names == (0, 0) for state in expl.depth)
        assert expl.depth[canonical(MState.of(1, [], (0, 0)))] == 2 + int(bra)
    assert expl.new_per_round == layer_counts(sameness, bra, bound - 2)[: bound - 1] + expl.new_per_round[bound - 1 :]


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_the_results_containing_what_is_given_are_the_fourth_derivations(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 3, 6
    ours = explore(given(bra, sameness), bound, rounds)
    theirs = explore_fourth(given(bra, sameness), bound, rounds)
    size0 = 3 + int(bra)
    kept = {s: r for s, r in ours.depth.items() if r == s.size - size0}
    assert kept == theirs.depth
    sequences = count_shortest_sequences(ours)
    their_sequences = count_sequences_fourth(theirs)
    assert all(sequences[s] == their_sequences[s] for s in kept)
    assert len(ours.depth) > len(theirs.depth)


def test_two_terms_all_rounds() -> None:
    for bra in (False, True):
        expl = explore(given(bra, Sameness.ANCHORED), 2, rounds=30)
        head = [1, 4, 6, 7] if bra else [1, 3, 5]
        assert expl.new_per_round == head + [2 * r for r in range(len(head), 31)]
        assert len(expl.frontier) == sum(1 + 2 * 2 for s, r in expl.depth.items() if s.n == 2 and r < 30)
        sequences = count_shortest_sequences(expl)
        for state, count in sequences.items():
            if state.n == 2 and lost(state, bra) == 0:
                a, b = state.names if state.names is not None else (0, 1)
                i, j = state.mult_of(a, b) - 1, state.mult_of(b, a) - int(bra)
                assert count == comb(i + j, i)
            assert sequences_exact(expl, state) == (state.n < 2 or state.names != (0, 0))
        assert sequences[canonical(MState.of(2, [], (0, 1)))] == 1 + int(bra)  # remove arb, remove bra: either order
        assert sequences[canonical(MState.of(1, [], (0, 0)))] == 1 + int(bra)
    free = explore(given(False, Sameness.FREE), 2, rounds=30)
    assert free.new_per_round[:7] == [1, 3, 3, 3, 3, 4, 4]


def test_attempts_are_counted_round_by_round_and_logged() -> None:
    expl = explore(given(True, Sameness.FREE), 3, rounds=4, keep_log=True)
    assert expl.attempts_per_round[0] == 0
    assert expl.attempts_per_round[1] == len(changes(expl.start)) == 8
    assert expl.obstructed_per_round[1] == 3
    assert expl.attempts_per_round == sorted(expl.attempts_per_round)
    assert len(expl.log) == expl.attempts_per_round[-1]
    tried = [s for s, r in expl.depth.items() if r < 4]
    assert len(expl.log) == sum(len(changes(s)) for s in tried)
    assert expl.attempts_per_round[-1] == sum(attempt_counts(s)[0] for s in tried)
    assert expl.obstructed_per_round[-1] == sum(attempt_counts(s)[1] for s in tried)
    first = expl.log[0]
    assert first.change == Change(Kind.IDENTIFY, 0, 1) and first.obstruction and first.outcome is None
    assert [a.kind for a in first.answers] == [AnswerKind.REFUSE, AnswerKind.REMOVE_OBSTRUCTION, AnswerKind.BUILD]
    beyond = [rec for rec in expl.log if rec.beyond]
    assert beyond and all(rec.change.kind is Kind.ADD_TERM for rec in beyond)
    assert removal_answers(expl) > 0


def test_one_attempt() -> None:
    s = given(False, Sameness.FREE)
    assert attempt(s, Change(Kind.ADD_TERM), 2).beyond
    ok = attempt(s, Change(Kind.REMOVE, 0, 1), 3)
    assert ok.outcome == canonical(MState.of(2, [])) and not ok.answers and not ok.beyond
    blocked = attempt(s, Change(Kind.IDENTIFY, 0, 1), 3)
    assert blocked.obstruction == ((0, 1),) and len(blocked.answers) == 3
    assert blocked.answers[1].result == MState.of(1, [])


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_answers_reach_nothing_new(sameness: Sameness, bra: bool) -> None:
    expl = explore(given(bra, sameness), 3, rounds=6)
    check = check_answers(expl)
    assert check.failures == ()
    assert check.obstructed > 0 and check.answers_within > 0 and check.answers_beyond > 0


def test_check_answers_reports_what_is_missing() -> None:
    start = canonical(given(False, Sameness.FREE))
    hollow = Exploration(
        start=start, bound=3, rounds=3, depth={start: 0}, new_per_round=[1],
        attempts_per_round=[0], obstructed_per_round=[0], frontier=[],
    )  # fmt: skip
    check = check_answers(hollow)
    assert check.failures and all("/" in f for f in check.failures)
    late = explore(start, 3, rounds=6)
    late.depth[canonical(MState.of(3, [(0, 1), (0, 2)]))] = 99
    assert any("build structure" in f for f in check_answers(late).failures)
    late.depth[canonical(MState.of(1, []))] = 99
    assert any("remove the obstruction" in f for f in check_answers(late).failures)


def test_removal_answers_are_counted(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(given(False, Sameness.FREE), 2, rounds=3)
    assert removal_answers(expl) == sum(
        1 for s in expl.depth for c in changes(s) if c.kind is Kind.IDENTIFY and s.related(c.x, c.y)
    )

    def fake(state: MState, change: Change) -> tuple[Answer, ...]:
        return (Answer(AnswerKind.REFUSE, (), False, state),)

    monkeypatch.setattr(module, "answers", fake)
    assert removal_answers(expl) == 0


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_changes_move_the_round_by_an_odd_amount(sameness: Sameness, bra: bool) -> None:
    rounds = 6
    expl = explore(given(bra, sameness), 3, rounds)
    edges = list(performed(expl))
    steps = {expl.depth[out] - expl.depth[state] for state, _, out in edges}
    assert {-1, 1} <= steps <= {-5, -3, -1, 1}
    assert all(step % 2 == 1 for step in steps)  # the cost changes by an odd amount: no change keeps the round
    if sameness is Sameness.ANCHORED:
        assert -3 in steps  # an identification that makes a given asserted again
    tried = [s for s, r in expl.depth.items() if r < rounds]
    assert len(edges) == sum(attempt_counts(s)[0] - attempt_counts(s)[1] - int(s.n == 3) for s in tried)


def test_shortest_sequences_and_their_exactness() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, rounds=6)
    seqs = count_shortest_sequences(expl)
    assert seqs[expl.start] == 1
    assert seqs[canonical(MState.of(2, [(0, 1), (1, 0)], (0, 1)))] == 1
    assert seqs[canonical(MState.of(2, [(0, 1), (0, 1), (1, 0)], (0, 1)))] == 2
    assert seqs[canonical(MState.of(3, [(0, 1), (1, 0)], (0, 1)))] == 2
    assert seqs[canonical(MState.of(2, [], (0, 1)))] == 1  # remove arb
    assert seqs[canonical(MState.of(3, [], (0, 1)))] == 2  # remove then add a term, or the reverse
    assert seqs[canonical(MState.of(1, [], (0, 0)))] == 1  # remove arb, identify
    assert seqs[canonical(MState.of(2, [], (0, 0)))] == 3  # a term before, between, or after
    assert all(count >= 1 for count in seqs.values())
    assert sequences_exact(expl, canonical(MState.of(2, [], (0, 0))))
    assert not sequences_exact(expl, canonical(MState.of(3, [], (0, 0))))
    assert sequences_exact(expl, canonical(MState.of(3, [], (0, 1))))
    free = explore(given(False, Sameness.FREE), 3, rounds=6)
    assert all(sequences_exact(free, s) for s in free.depth)


def test_sequence_count_refuses_a_change_that_raises_the_round_by_more_than_one() -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=4)
    expl.depth[canonical(MState.of(3, [(0, 1)]))] = 3
    with pytest.raises(ValueError, match="more than one"):
        count_shortest_sequences(expl)
    short = explore(given(False, Sameness.FREE), 3, rounds=2)
    del short.depth[canonical(MState.of(3, [(0, 1)]))]
    with pytest.raises(ValueError, match="more than one"):
        count_shortest_sequences(short)


def test_every_result_has_a_two_change_cycle() -> None:
    assert cycle(MState(0, ())) is None
    one = cycle(MState.of(1, [], (0, 0)))
    assert one is not None and one[0].kind is Kind.ADD_TERM and one[1].kind is Kind.IDENTIFY
    two = cycle(given(True, Sameness.FREE))
    assert two is not None and two[0].kind is Kind.ADD_ASSERTION and two[1].kind is Kind.REMOVE
    expl = explore(given(False, Sameness.ANCHORED), 3, rounds=5)
    assert all(cycle(s) is not None for s in expl.depth)


def test_bound_four_anchored_eight_rounds() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 4, rounds=8)
    assert len(expl.depth) == 14061
    assert expl.new_per_round == [1, 4, 13, 40, 129, 400, 1195, 3370, 8909]
    assert all(cost(state, False) == r for state, r in expl.depth.items())

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifth_follows_invariants.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifth_follows_invariants.py`
- sha256: `eef9dac1919ec79520af8d0f70517e16eae90ca8d2b32e2590eb5f5d4b85fed8`
- words: 434

```python
from __future__ import annotations

import pytest

from fifth.changes import Change, Kind, perform
from fifth.explore import explore, performed
from fifth.follows import COUNTED, EXTRA_NAMED, EXTRA_UNNAMED, NAMED, UNNAMED, names_merged, nothing_asserted, verdict, verdicts
from fifth.invariants import cost_rises_by_at_most_one, fewest_classes, lowered, names_stay_merged, never_decreases
from fifth.state import MState, given
from xry.state import Sameness


def test_the_statements() -> None:
    assert [s.__name__ for s in NAMED] == ["bra_asserted", "arb_asserted", "names_apart", "arb_once"]
    assert len(UNNAMED) == 11 and len(COUNTED) == 4
    assert [s.__name__ for s in EXTRA_NAMED] == ["names_merged"] and [s.__name__ for s in EXTRA_UNNAMED] == ["nothing_asserted"]
    assert names_merged(MState.of(2, [], (0, 0))) and not names_merged(given(False, Sameness.ANCHORED))
    with pytest.raises(ValueError):
        names_merged(given(False, Sameness.FREE))
    assert nothing_asserted(MState.of(2, [])) and not nothing_asserted(given(False, Sameness.FREE))


def test_verdicts_on_an_exploration() -> None:
    for bra in (False, True):
        expl = explore(given(bra, Sameness.ANCHORED), 3, rounds=5)
        found = {v.statement: v for v in verdicts(expl)}
        for name in ("no_xrx", "at_least_one_term"):
            assert found[name].follows_within_bound and not found[name].independent
        for name in (
            "arb_asserted", "names_apart", "something_asserted", "at_least_two_terms", "bra_asserted",
            "exactly_two_terms", "nothing_twice", "something_twice", "arb_once", "names_merged",
            "nothing_asserted", "passes_on", "both_ways_never",
        ):  # fmt: skip
            assert found[name].independent, name
        assert found["arb_asserted"].in_given and found["arb_asserted"].fails_round == 1
        assert found["names_apart"].fails_round == 2 + int(bra)
        assert found["names_merged"].holds_round == 2 + int(bra)
        assert found["nothing_asserted"].holds_round == 1 + int(bra)
    free = {v.statement: v for v in verdicts(explore(given(True, Sameness.FREE), 3, rounds=4))}
    assert "bra_asserted" not in free and "names_merged" not in free and "nothing_asserted" in free
    one = verdict(explore(given(False, Sameness.FREE), 2, rounds=0), nothing_asserted)
    assert one.fails_round == 0 and one.holds_round is None and not one.in_given and one.wording


def test_cost_rises_by_at_most_one_and_names_stay_merged() -> None:
    for sameness in Sameness:
        for bra in (False, True):
            expl = explore(given(bra, sameness), 3, rounds=5)
            for state, change, out in performed(expl):
                assert cost_rises_by_at_most_one(state, out, bra)
                assert names_stay_merged(state, out)
    s = given(False, Sameness.ANCHORED)
    assert not cost_rises_by_at_most_one(s, MState.of(4, [(0, 1)], (0, 1)), False)
    assert not cost_rises_by_at_most_one(s, MState.of(2, [(0, 0)], (0, 1)), False)  # illegal
    assert not names_stay_merged(MState.of(2, [], (0, 0)), s)
    assert names_stay_merged(s, MState.of(2, [], (0, 0))) and names_stay_merged(s, s)


def test_what_a_change_can_lower() -> None:
    s = MState.of(3, [(0, 1), (0, 1), (1, 2)], (0, 1))
    assert lowered(s, perform(s, Change(Kind.ADD_TERM))) == ()
    assert lowered(s, perform(s, Change(Kind.REMOVE, 0, 1))) == ("total_multiplicity", "a_multiplicity", "size")
    assert lowered(s, perform(s, Change(Kind.REMOVE, 1, 2))) == ("total_multiplicity", "a_multiplicity", "size")
    tri = MState.of(3, [(0, 1), (1, 2), (2, 0)], (0, 1))
    assert lowered(tri, perform(tri, Change(Kind.REMOVE, 1, 2))) == ("total_multiplicity", "a_multiplicity", "size", "fewest_classes")
    assert lowered(s, perform(s, Change(Kind.IDENTIFY, 0, 2))) == ("terms", "size")
    assert lowered(s, perform(s, Change(Kind.IDENTIFY, 1, 2))) == ("terms", "size")  # illegal outcome: classes not compared
    assert never_decreases(s, perform(s, Change(Kind.ADD_TERM))) and not never_decreases(s, perform(s, Change(Kind.REMOVE, 0, 1)))
    assert fewest_classes(s) == 2
    expl = explore(given(False, Sameness.ANCHORED), 3, rounds=5)
    seen: set[str] = set()
    for state, change, out in performed(expl):
        seen |= set(lowered(state, perform(state, change)))
    assert seen == {"terms", "total_multiplicity", "a_multiplicity", "size", "fewest_classes"}

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifth_launchers.py`
- sha256: `5a33e9a1669b6b56c666e3b897009403ff0af87a7fd262cc989a1bd1b6090f2f`
- words: 80

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

#: A flag unique to each launcher's own command line.
UNIQUE_FLAG = {"generate_fifth.py": "--reach-extra", "lean_report_fifth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_fifth.py", "lean_report_fifth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "fifth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifth_leanreport.py`
- sha256: `bf6ef059ccc074efda47ca9458aa478e7c738df5fe9e01dcfdb357786812ff54`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from fifth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Fifth.t' does not depend on any axioms\r\n\r\n'Seed.Fifth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Fifth").mkdir(parents=True)
    (root / "Fifth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Fifth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Fifth/Axioms.lean):\n'Seed.Fifth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Fifth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "fifth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifth_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifth_orbits.py`
- sha256: `447d0d521e9a08b1a69a65412383aadbaffde1c3023dad568ce02aa347c6545d`
- words: 642

```python
from __future__ import annotations

from itertools import product

import pytest

from fifth.explore import explore
from fifth.orbits import (
    NAMED_KINDS,
    _averaged,
    count_free_all,
    count_named,
    count_one_way,
    counts_by_lost,
    counts_upto,
    counts_upto_fourth,
    layer_counts,
    lost_of_kind,
)
from fifth.state import MState, canonical, given
from xry.orbits import count_free as count_free_simple
from xry.orbits import count_named as count_named_simple
from xry.orbits import count_one_way as count_one_way_simple
from xry.state import Sameness


def brute_named(n: int, total: int) -> dict[str, int]:
    """Legal states with `n` terms and total `total`, by how the names stand, by listing every writing."""
    cells = [(x, y) for x in range(n) for y in range(n) if x != y]
    seen: dict[str, set[MState]] = {kind: set() for kind in NAMED_KINDS}
    for split in product(range(total + 1), repeat=len(cells)):
        if sum(split) != total:
            continue
        mult = [0] * (n * n)
        for (x, y), k in zip(cells, split):
            mult[x * n + y] = k
        for a in range(n):
            for b in range(n):
                state = MState(n, tuple(mult), (a, b))
                if a == b:
                    kind = "a and b one term"
                elif state.has(a, b) and state.has(b, a):
                    kind = "arb and bra"
                elif state.has(a, b):
                    kind = "arb only"
                elif state.has(b, a):
                    kind = "bra only"
                else:
                    kind = "neither"
                seen[kind].add(canonical(state))
    return {kind: len(v) for kind, v in seen.items()}


def brute_free(n: int, total: int, one_way: bool) -> int:
    cells = [(x, y) for x in range(n) for y in range(n) if x != y]
    seen: set[MState] = set()
    for split in product(range(total + 1), repeat=len(cells)):
        if sum(split) != total:
            continue
        mult = [0] * (n * n)
        for (x, y), k in zip(cells, split):
            mult[x * n + y] = k
        state = MState(n, tuple(mult))
        if one_way and any(state.has(y, x) for x, y in state.pairs):
            continue
        seen.add(canonical(state))
    return len(seen)


def test_counts_agree_with_listing() -> None:
    for n, upto in ((1, 3), (2, 5), (3, 3)):
        named = count_named(n, upto)
        free_all = count_free_all(n, upto)
        one_way = count_one_way(n, upto)
        for t in range(upto + 1):
            assert {kind: named[kind][t] for kind in NAMED_KINDS} == brute_named(n, t), (n, t)
            assert free_all[t] == brute_free(n, t, False) and one_way[t] == brute_free(n, t, True)


def test_the_states_asserting_nothing_twice_are_the_first_derivations_counts() -> None:
    for n in range(1, 5):
        named = count_named(n, 14)
        simple = count_named_simple(n)
        assert all(named[kind][t] >= c for kind in NAMED_KINDS for t, c in enumerate(simple[kind]))
        assert count_free_all(n, 14)[: n * (n - 1) + 1] >= count_free_simple(n)
        assert count_one_way(n, 14)[: n * (n - 1) + 1] >= count_one_way_simple(n)
    assert count_named(2, 3)["arb only"] == [0, 1, 1, 1]
    assert count_named(2, 3)["arb and bra"] == [0, 0, 1, 2]
    assert count_named(2, 3)["a and b one term"] == [1, 2, 3, 4]
    assert count_named(1, 2) == {"a and b one term": [1, 0, 0], "neither": [0, 0, 0], "arb only": [0, 0, 0], "bra only": [0, 0, 0], "arb and bra": [0, 0, 0]}


def test_the_fourth_derivations_counts_are_the_lost_zero_part() -> None:
    for sameness in Sameness:
        for bra in (False, True):
            for n in range(1, 5):
                by_lost = counts_by_lost(sameness, bra, n, 8)
                assert by_lost.get(0, [0] * 9) == counts_upto_fourth(sameness, bra, n, 8)
                assert counts_upto(sameness, bra, n, 8) == [sum(v[t] for v in by_lost.values()) for t in range(9)]
                assert set(by_lost) <= {0, 1, 2, 3}
    assert lost_of_kind(False, "neither") == 1 and lost_of_kind(True, "a and b one term") == 3
    assert counts_by_lost(Sameness.FREE, False, 1, 3) == {2: [1, 0, 0, 0]}
    assert counts_by_lost(Sameness.FREE, True, 1, 3) == {3: [1, 0, 0, 0]}
    assert counts_by_lost(Sameness.FREE, False, 2, 3) == {1: [1, 0, 0, 0], 0: [0, 1, 2, 2]}
    assert counts_by_lost(Sameness.FREE, True, 2, 3) == {2: [1, 0, 0, 0], 1: [0, 1, 1, 1], 0: [0, 0, 1, 1]}


def test_layer_counts_agree_with_the_exploration() -> None:
    for sameness in Sameness:
        for bra in (False, True):
            layers = layer_counts(sameness, bra, 5)
            assert layers[0] == 1
            expl = explore(given(bra, sameness), 7, rounds=3)
            assert expl.new_per_round == layers[:4]
    assert layer_counts(Sameness.ANCHORED, False, 3) == [1, 4, 13, 41]
    assert layer_counts(Sameness.FREE, False, 2) == [1, 4, 10]


def test_averaging_refuses_a_fraction() -> None:
    with pytest.raises(ArithmeticError):
        _averaged([1], 2)

```

## `atlas/archive/040_genesis_ongoing/tests/test_fifth_state.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fifth_state.py`
- sha256: `18de8430723c624dc3312e66c178904174f1de3ce1d6f1c26903e2455db20f54`
- words: 270

```python
from __future__ import annotations

import pytest

from fifth.state import (
    GIVEN_ASSERTIONS,
    GIVEN_TERMS,
    MState,
    canonical,
    forget_canonical_forms,
    given,
    identification_map,
    identify,
    names_one_term,
    remove,
    same,
)
from fourth.state import MState as MStateFourth
from fourth.state import canonical as canonical_fourth
from xry.state import Sameness


def test_the_state_is_the_fourth_derivations() -> None:
    assert MState is MStateFourth and canonical is canonical_fourth
    assert (GIVEN_TERMS, GIVEN_ASSERTIONS) == (2, 1)
    assert given(False, Sameness.ANCHORED) == MState.of(2, [(0, 1)], (0, 1))
    assert given(True, Sameness.FREE) == MState.of(2, [(0, 1), (1, 0)])


def test_remove_lowers_by_one() -> None:
    s = MState.of(2, [(0, 1), (0, 1), (1, 0)], (0, 1))
    assert remove(s, 0, 1) == MState.of(2, [(0, 1), (1, 0)], (0, 1))
    assert remove(remove(s, 0, 1), 0, 1) == MState.of(2, [(1, 0)], (0, 1))
    assert remove(s, 1, 0) == MState.of(2, [(0, 1), (0, 1)], (0, 1))
    with pytest.raises(ValueError):
        remove(remove(s, 1, 0), 1, 0)  # not asserted
    with pytest.raises(ValueError):
        remove(s, 0, 2)  # no such term


def test_identify_adds_up_multiplicities_and_carries_the_names() -> None:
    s = MState.of(3, [(0, 2), (0, 2), (1, 2), (2, 0)], (0, 1))
    merged = identify(s, 0, 1)
    assert merged == MState.of(2, [(0, 1), (0, 1), (0, 1), (1, 0)], (0, 0))
    assert names_one_term(merged) and not names_one_term(s)
    assert identify(MState.of(3, [(0, 1)], (0, 2)), 1, 2) == MState.of(2, [(0, 1)], (0, 1))
    assert identify(MState.of(2, [(0, 1)]), 0, 1) == MState.of(1, [(0, 0)])  # illegal outcome
    assert not identify(MState.of(2, [(0, 1)]), 0, 1).legal
    with pytest.raises(ValueError):
        identify(s, 1, 0)  # written x < y
    assert identification_map(3, 0, 1) == (0, 0, 1)
    assert not names_one_term(MState.of(2, [(0, 1)]))


def test_the_cache_of_least_writings_can_be_emptied() -> None:
    canonical(MState.of(2, [(1, 0)], (1, 0)))
    assert forget_canonical_forms() >= 1
    assert forget_canonical_forms() == 0
    assert same(MState.of(2, [(1, 0)], (1, 0)), MState.of(2, [(0, 1)], (0, 1)))

```

## `atlas/archive/040_genesis_ongoing/tests/test_follows.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_follows.py`
- sha256: `3d5584e454b172f3038227c63448fb83b70282beadf911e4e577065772ac607d`
- words: 295

```python
from __future__ import annotations

import pytest

from xry import follows as f
from xry.explore import explore
from xry.state import Sameness, State, given


def test_statements_about_a_and_b() -> None:
    a = given(False, Sameness.ANCHORED)
    b = given(True, Sameness.ANCHORED)
    one = State.of(1, [], (0, 0))
    assert f.arb_asserted(a) and not f.bra_asserted(a) and f.names_apart(a)
    assert f.arb_asserted(b) and f.bra_asserted(b)
    assert not f.arb_asserted(one) and not f.bra_asserted(one) and not f.names_apart(one)
    with pytest.raises(ValueError):
        f.bra_asserted(given(True, Sameness.FREE))


def test_statements_about_the_asserting() -> None:
    edge = State.of(2, [(0, 1)])
    both = State.of(2, [(0, 1), (1, 0)])
    path = State.of(3, [(0, 1), (1, 2)])
    closed = State.of(3, [(0, 1), (1, 2), (0, 2)])
    assert not f.both_ways_always(edge) and f.both_ways_always(both)
    assert f.both_ways_never(edge) and not f.both_ways_never(both)
    assert f.passes_on(edge) and not f.passes_on(path) and f.passes_on(closed)
    assert not f.passes_on(both)  # arb and bra would pass on to ara
    assert f.any_two_related(edge) and not f.any_two_related(path) and f.any_two_related(closed)
    assert f.every_term_first(both) and not f.every_term_first(edge)
    assert f.every_term_mentioned(path) and not f.every_term_mentioned(State.of(3, [(0, 1)]))
    assert f.exactly_two_terms(edge) and not f.exactly_two_terms(path)
    assert f.something_asserted(edge) and not f.something_asserted(State.of(2, []))
    assert f.at_least_one_term(State.of(1, [])) and not f.at_least_one_term(State(0, 0))
    assert f.no_xrx(edge) and not f.no_xrx(State.of(1, [(0, 0)]))


def test_bra_does_not_follow_and_neither_does_its_denial() -> None:
    for bra in (False, True):
        expl = explore(given(bra, Sameness.ANCHORED), 3, rounds=30)
        found = {v.statement: v for v in f.verdicts(expl)}
        v = found["bra_asserted"]
        assert v.independent and v.in_given == bra and not v.follows_within_bound
        assert {v.holds_round, v.fails_round} == {0, 1}
        assert found["no_xrx"].follows_within_bound and not found["no_xrx"].independent
        assert found["at_least_one_term"].follows_within_bound
        for name in ("arb_asserted", "names_apart", "passes_on", "both_ways_never"):
            assert found[name].independent
        assert found["bra_asserted"].wording == "`bra` is asserted."


def test_free_explorations_skip_the_statements_that_need_names() -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=30)
    names = [v.statement for v in f.verdicts(expl)]
    assert "bra_asserted" not in names and "passes_on" in names


def test_a_statement_that_never_holds() -> None:
    expl = explore(given(False, Sameness.FREE), 2, rounds=5)
    v = f.verdict(expl, lambda state: state.n > 5)
    assert v.holds_at is None and v.holds_round is None and not v.independent
    assert v.fails_round == 0 and v.wording == ""

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_changes.py`
- sha256: `0a293b9b2d42100ecfd2ed770ab48c675591508f7f5dd3e7266df2319b323783`
- words: 198

```python
from __future__ import annotations

from ninth.changes import Change, Kind, changes
from ninth.state import DState, empty
from fourteenth.changes import leftover_counts, leftover_of_outcome, tagged_perform
from fourteenth.leftover import leftover_merge, leftover_merge_survivor, leftover_nothing
from fourteenth.state import Tagged, added, has_term, tagged_start, written


def test_empty_has_one_change_leaving_nothing() -> None:
    total, nothing, pair, merge = leftover_counts(empty())
    assert total == 1 == nothing and pair == 0 == merge
    assert not has_term(empty()) and added(empty()) == (0, 0)
    assert written(empty()) == "no terms; asserted nothing"
    assert tagged_start() == Tagged(empty(), leftover_nothing())


def test_leftover_counts_split_kinds() -> None:
    between = DState.of(2, [(0, 1)], [])
    total, nothing, pair, merge = leftover_counts(between)
    assert total == nothing + pair + merge and pair >= 1 and merge >= 1 and nothing >= 1
    writing = leftover_of_outcome(between, Change(Kind.IDENTIFY, "", 0, 1))
    assert writing == leftover_merge(0, 1)


def test_tagged_perform_records_the_incoming_leftover() -> None:
    start = tagged_start()
    nxt = tagged_perform(start, Change(Kind.ADD_TERM))
    assert nxt.state == DState.of(1, [], []) and nxt.leftover == leftover_nothing()
    two = Tagged(DState.of(2, [(0, 1)], []), leftover_nothing())
    merged = tagged_perform(two, Change(Kind.IDENTIFY, "", 0, 1))
    # The canonical tag keeps the surviving term alone (the other is gone).
    assert merged.leftover == leftover_merge_survivor(0) and merged.state.n == 1
    assert leftover_counts(DState.of(2, [(0, 1)], []))[3] >= 1
    assert any(c.kind is Kind.IDENTIFY for c in changes(DState.of(2, [], [])))

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_evidence.py`
- sha256: `3262110db5f144202b0584ea9b51f6fd280553e37a775b65fd1109a72aba7751`
- words: 711

```python
from __future__ import annotations

import json
from pathlib import Path

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from fourteenth import __main__ as cli
from fourteenth import evidence
from fourteenth.evidence import (
    Plan,
    compare_with_ninth,
    leftovers_ok,
    ninth_ok,
    run_tag,
    tagged_ok,
    write_all,
    write_given,
    write_run,
    write_tagged,
)
from fourteenth.explore import explore
from fourteenth.invariants import check_leftovers
from fourteenth.leftover import leftover_merge, leftover_nothing, leftover_pair

SMALL = Plan(
    bound=3,
    rounds=4,
    deep_bound=2,
    deep_rounds=3,
    two_term_rounds=4,
    log_bound=2,
    log_rounds=2,
    tagged_bound=2,
    tagged_rounds=4,
)


def test_plan() -> None:
    assert Plan().bound == 3 and Plan().rounds == 6 and Plan().tagged_bound == 2
    assert Plan().runs() == ((3, 6), (3, 5), (2, 8)) and SMALL.runs() == ((3, 4), (2, 3), (2, 4))
    assert run_tag(3, 4) == "bound3_rounds4"


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    tagged = summary["tagged"]
    given = summary["given"]
    assert isinstance(runs, dict) and isinstance(tagged, dict) and isinstance(given, dict)
    assert given["r_and_s_same_leftover"] and given["leftover_not_assertion"] and given["leftover_not_answer"]
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["results_that_reach_what_is_given"] == 1
        if run["rounds"] >= 4:
            assert "leaves_nothing" not in run["leftover_statements_holding_of_every_change"]
    assert tagged_ok(tagged)
    assert tagged["one_term_nothing_cost"] == 1
    pair_cost = tagged["one_term_pair_cost"]
    assert pair_cost is not None and int(str(pair_cost)) > 1
    names = {p.name for p in tmp_path.iterdir()}
    assert "given.json" in names and "tagged.json" in names and "summary.json" in names
    assert "attempts_bound2_rounds2.jsonl" in names
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given_doc["the_first_change_leaves_nothing"]
    assert given_doc["r_and_s_same_leftover"]
    assert given_doc["pair_written_uses_neither_r_nor_s"]
    two = runs["bound2_rounds4"]
    assert two["two_term_rounds_equal_closed_form"] is True
    assert two["leftovers"]["three_kinds_inhabited"] is True


def test_check_leftovers_reports_disagreements(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 4)
    edges = check_leftovers(expl)
    assert edges.checked > 0 and not edges.additions_not_nothing and not edges.removals_not_pair
    assert not edges.identify_not_merge and not edges.assertion_writings
    assert not edges.answer_writings and not edges.clearing_kind and not edges.cross_relation_disagree
    assert edges.nothing and edges.pair and edges.merge
    monkeypatch.setattr("fourteenth.explore.leftover_of", lambda _s, _c: leftover_merge(0, 1))
    forced_add = check_leftovers(expl)
    assert forced_add.additions_not_nothing and forced_add.removals_not_pair
    monkeypatch.setattr("fourteenth.explore.leftover_of", lambda _s, _c: leftover_nothing())
    forced = check_leftovers(expl)
    assert forced.removals_not_pair and forced.identify_not_merge
    monkeypatch.setattr("fourteenth.explore.leftover_of", evidence.leftover_of)
    # Make the leftover relation-dependent, so a removal in `s` disagrees with
    # the removal in `r` of the same pair (the cross-relation check fires only
    # where both removals are legal changes).
    monkeypatch.setattr(
        "fourteenth.invariants.leftover_of",
        lambda s, c: leftover_pair(9, 9) if c.rel == "s" else evidence.leftover_of(s, c),
    )
    forced_cross = check_leftovers(expl)
    assert forced_cross.cross_relation_disagree
    monkeypatch.setattr("fourteenth.invariants.leftover_of", evidence.leftover_of)
    monkeypatch.setattr("fourteenth.leftover.LeftWriting.is_assertion", lambda self: True)
    assert check_leftovers(expl).assertion_writings
    monkeypatch.setattr("fourteenth.leftover.LeftWriting.is_assertion", lambda self: False)
    monkeypatch.setattr("fourteenth.leftover.LeftWriting.is_answer", lambda self: True)
    assert check_leftovers(expl).answer_writings
    monkeypatch.setattr("fourteenth.leftover.LeftWriting.is_answer", lambda self: False)
    monkeypatch.setattr("fourteenth.invariants.clearing_is_a_kind", lambda _w: True)
    assert check_leftovers(expl).clearing_kind


def test_compare_with_ninth_notices(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 3)
    good = compare_with_ninth(expl)
    assert ninth_ok(good) and good["same_results"]
    real = explore_ninth

    def drop_empty(start: DState, bound: int, rounds: int, keep_log: bool = False) -> object:
        got = real(start, bound, rounds, keep_log=keep_log)
        got.depth = {s: r for s, r in got.depth.items() if s.n != 0}
        return got

    monkeypatch.setattr(evidence, "explore_ninth", drop_empty)
    bad = compare_with_ninth(expl)
    assert not ninth_ok(bad) and bad["missing_results"] == [] and bad["extra_results"]
    real_seq = evidence.count_shortest_sequences

    def bump(expl_):  # type: ignore[no-untyped-def]
        got = real_seq(expl_)
        first = next(iter(got))
        got = dict(got)
        got[first] = got[first] + 1
        return got

    monkeypatch.setattr(evidence, "count_shortest_sequences", bump)
    monkeypatch.setattr(evidence, "explore_ninth", real)
    seq = compare_with_ninth(expl)
    assert seq["sequence_disagreements"]
    monkeypatch.setattr(evidence, "count_shortest_sequences", real_seq)
    shallow = explore(empty(), 3, 1)
    assert compare_with_ninth(shallow)["explored_equals_independent_count"]
    expl2 = explore(empty(), 2, 3)
    gone = next(s for s in list(expl2.depth) if s.n == 0)
    expl2.depth.pop(gone)
    ninth_depth = explore_ninth(empty(), 2, 3).depth
    assert gone not in expl2.depth and gone in ninth_depth
    fake = dict(good)
    fake["round_disagreements"] = ["shifted"]
    assert not ninth_ok(fake)


def test_tagged_and_leftovers_ok_can_fail() -> None:
    assert not tagged_ok(
        {
            "more_results_than_the_ninth": False,
            "tagged_cost_exceeds_size": True,
            "one_term_nothing_cost": 1,
            "one_term_size": 1,
            "one_term_pair_cost": 3,
        }
    )
    assert not leftovers_ok(
        {
            "split_agrees": False,
            "checked": 1,
            "additions_not_nothing": [],
            "removals_not_pair": [],
            "identify_not_merge": [],
            "assertion_writings": [],
            "answer_writings": [],
            "clearing_kind": [],
            "cross_relation_disagree": [],
        }
    )
    assert leftovers_ok({"checked": 0})


def test_write_run_two_term_formula_can_fail(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "two_term_round_count", lambda _r: -1)
    run = write_run(tmp_path, 2, 3, SMALL)
    assert run["two_term_rounds_equal_closed_form"] is False
    assert not cli.run_ok(run)
    deep = write_run(tmp_path, 3, 3, SMALL)
    assert deep["two_term_rounds_equal_closed_form"] is None


def test_write_tagged_and_given(tmp_path: Path) -> None:
    given = write_given(tmp_path)
    tagged = write_tagged(tmp_path, 2, 4)
    assert given["r_and_s_same_leftover"]
    assert tagged_ok(tagged)
    assert (tmp_path / "given.json").is_file() and (tmp_path / "tagged.json").is_file()


def test_main_writes_and_checks(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out = tmp_path / "evidence" / "fourteenth"
    argv = [
        "--out",
        str(out),
        "--bound",
        "2",
        "--rounds",
        "4",
        "--deep-bound",
        "2",
        "--deep-rounds",
        "3",
        "--two-term-rounds",
        "4",
        "--log-bound",
        "2",
        "--log-rounds",
        "2",
        "--tagged-bound",
        "2",
        "--tagged-rounds",
        "4",
    ]
    assert cli.main(argv) == 0
    capsys.readouterr()
    assert cli.main(argv + ["--check"]) == 0
    out2 = capsys.readouterr().out
    assert "check: identical" in out2
    (out / "given.json").write_text("{}", encoding="utf-8")
    assert cli.main(argv + ["--check"]) == 1

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_explore.py`
- sha256: `8012f640a1913f95ccb99eceb360053d7bbdb30fc49f053f9ebcd3e179b58de8`
- words: 202

```python
from __future__ import annotations

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from fourteenth.cost import cost, tagged_cost
from fourteenth.explore import explore, explore_tagged, leftover_performed, tagged_order, tagged_performed
from fourteenth.leftover import leftover_nothing, leftover_pair
from fourteenth.reach import tagged_reachable
from fourteenth.state import Tagged


def test_explore_matches_the_ninth() -> None:
    fourteenth = explore(empty(), 2, 4)
    ninth = explore_ninth(empty(), 2, 4)
    assert fourteenth.depth == ninth.depth
    assert fourteenth.new_per_round == ninth.new_per_round
    assert fourteenth.last_new_round == 4
    kinds = {writing.kind for _s, _c, _o, writing in leftover_performed(fourteenth)}
    assert kinds == {"nothing", "pair", "merge"}
    with_log = explore(empty(), 2, 4, keep_log=True)
    assert with_log.log and with_log.log[0].leftover == leftover_nothing()
    assert with_log.leftover_per_round[1]["nothing"] >= 1
    assert with_log.leftover_per_round[3]["pair"] + with_log.leftover_per_round[4]["pair"] >= 1
    assert with_log.leftover_per_round[4]["merge"] >= 1
    assert with_log.awaiting


def test_tagged_has_more_results_and_a_cost_that_is_not_the_size() -> None:
    expl = explore_tagged(2, 4)
    ninth = explore_ninth(empty(), 2, 4)
    assert len(expl.depth) > len(ninth.depth)
    one = DState.of(1, [], [])
    nothing = Tagged(one, leftover_nothing())
    pair = Tagged(one, leftover_pair(0, 0))
    assert tagged_cost(expl, nothing) == cost(one) == 1
    found = tagged_cost(expl, pair)
    assert found is not None and found > 1
    assert tagged_reachable(expl, expl.start, pair)
    assert tagged_cost(expl, Tagged(one, leftover_pair(0, 1))) is None
    assert tagged_order(nothing)[-1] == "nothing"
    steps = list(tagged_performed(expl))
    assert steps and steps[0][0] == expl.start
    with pytest.raises(ValueError, match="at least one term"):
        explore_tagged(0, 1)
    with pytest.raises(ValueError, match="not negative"):
        explore_tagged(2, -1)

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_follows.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_follows.py`
- sha256: `5c8b71bcb394211782a40d381e4e28ef709bdf0aabf61c72f0d6c369a7a31f8d`
- words: 137

```python
from __future__ import annotations

from ninth.state import empty
from fourteenth.explore import explore
from fourteenth.follows import (
    is_assertion_writing,
    leaves_merge,
    leaves_nothing,
    leaves_pair,
    leftover_verdicts,
    verdicts,
)
from fourteenth.leftover import leftover_merge, leftover_nothing, leftover_pair


def test_leftover_statements_do_not_follow() -> None:
    expl = explore(empty(), 2, 4)
    found = leftover_verdicts(expl)
    names = {v.name for v in found}
    assert names == {"leaves_nothing", "leaves_pair", "leaves_merge", "is_assertion_writing"}
    by_name = {v.name: v for v in found}
    assert all(not v.follows for v in found)
    assert by_name["leaves_nothing"].holds_at is not None and by_name["leaves_nothing"].fails_at is not None
    assert by_name["leaves_pair"].holds_at is not None and by_name["leaves_pair"].fails_at is not None
    assert by_name["leaves_merge"].holds_at is not None and by_name["leaves_merge"].fails_at is not None
    assert by_name["is_assertion_writing"].holds_at is None and by_name["is_assertion_writing"].fails_at is not None
    assert leaves_nothing(leftover_nothing()) and not leaves_nothing(leftover_pair(0, 0))
    assert leaves_pair(leftover_pair(0, 1)) and leaves_merge(leftover_merge(0, 1))
    assert not is_assertion_writing(leftover_pair(0, 1))
    state_v = verdicts(expl)
    assert state_v and any(not v.follows_within_bound for v in state_v)

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_launchers.py`
- sha256: `4f1f439b003c977f87f510b6ea3ecd5781a54eb2bb9bb3d499a7391ee318318d`
- words: 70

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

UNIQUE_FLAG = {"generate_fourteenth.py": "--tagged-rounds", "lean_report_fourteenth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_fourteenth.py", "lean_report_fourteenth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "fourteenth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_leanreport.py`
- sha256: `6d122d7d91624fcf66d100df70ca409534c0c348025826d1e46f73699a812adf`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from fourteenth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Fourteenth.t' does not depend on any axioms\r\n\r\n'Seed.Fourteenth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Fourteenth").mkdir(parents=True)
    (root / "Fourteenth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Fourteenth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Fourteenth/Axioms.lean):\n'Seed.Fourteenth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Fourteenth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "fourteenth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_leftover.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourteenth_leftover.py`
- sha256: `b615c9080d193c7b32ad6e408d30bf9f31458f69a7b4480c88c894e3cd2b1f31`
- words: 217

```python
from __future__ import annotations

import pytest

from ninth.changes import Change, Kind, changes, first_changes
from ninth.state import DState, empty
from fourteenth.leftover import (
    LeftWriting,
    clearing_is_a_kind,
    leftover_merge,
    leftover_nothing,
    leftover_of,
    leftover_pair,
    other_relation,
)


def test_writings_are_neither_xry_nor_xsy() -> None:
    first = first_changes()[0]
    nothing = leftover_of(empty(), first)
    assert nothing == leftover_nothing() and str(nothing) == "nothing"
    assert not nothing.is_assertion() and not nothing.is_answer()
    assert not nothing.is_xry() and not nothing.is_xsy()
    ara = DState.of(1, [(0, 0)], [])
    remove_r = Change(Kind.REMOVE, "r", 0, 0)
    remove_s = Change(Kind.REMOVE, "s", 0, 0)
    pair_r = leftover_of(ara, remove_r)
    pair_s = leftover_of(DState.of(1, [], [(0, 0)]), remove_s)
    assert pair_r == leftover_pair(0, 0) == pair_s
    assert pair_r.written() == "0ℓ0"
    assert not pair_r.is_assertion() and not pair_r.is_xry() and not pair_r.is_xsy()
    two = DState.of(2, [], [])
    ident = Change(Kind.IDENTIFY, "", 0, 1)
    merge = leftover_of(two, ident)
    assert merge == leftover_merge(0, 1) and merge.written() == "0∼1"
    assert not merge.is_assertion() and not clearing_is_a_kind(merge)


def test_additions_leave_nothing() -> None:
    one = DState.of(1, [], [])
    for change in changes(one):
        if change.kind in (Kind.ADD_TERM, Kind.ADD_ASSERTION):
            writing = leftover_of(one, change)
            assert writing.kind == "nothing"
            assert not writing.is_xry() and not writing.is_xsy()


def test_other_relation() -> None:
    assert other_relation("r") == "s" and other_relation("s") == "r"
    with pytest.raises(ValueError, match="r or with s"):
        other_relation("t")


def test_pair_is_xry_false_on_pair_kind() -> None:
    pair = leftover_pair(1, 2)
    assert pair.kind == "pair" and "r" not in pair.written() and "s" not in pair.written()
    assert LeftWriting("nothing").written() == "nothing"

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourth_changes.py`
- sha256: `72b6162222f383e09ae9245c27a0dd0cb1b8b7631190cefe2487ff97d5ed69dc`
- words: 1069

```python
from __future__ import annotations

from collections.abc import Iterator
from itertools import product

import pytest

from fourth.changes import (
    KINDS,
    REMOVAL_IMPOSSIBLE,
    Answer,
    AnswerKind,
    Change,
    Kind,
    answers,
    attempt_counts,
    changes,
    image,
    is_build_of,
    is_change,
    obstruction,
    one_term_builds,
    perform,
)
from fourth.state import MState, given, of_state, support
from third.changes import answers as answers_third
from third.changes import changes as changes_third
from xry.changes import Change as ChangeThird
from xry.state import Sameness, State


def legal_states(upto: int, most: int = 2) -> Iterator[MState]:
    """Every legal state with 1..upto terms and no multiplicity above `most`, names on 0 and 1 % n."""
    for n in range(1, upto + 1):
        for mult in product(range(most + 1), repeat=n * n):
            state = MState(n, mult, (0, 1 % n))
            if state.legal:
                yield state


def test_two_kinds_in_the_seeds_order() -> None:
    assert KINDS == (Kind.ADD_TERM, Kind.ADD_ASSERTION)
    assert not is_change(Change(Kind.REMOVE, 0, 1))
    assert not is_change(Change(Kind.IDENTIFY, 0, 1))
    assert all(is_change(Change(kind, 0, 1)) for kind in KINDS)
    assert "lowers a multiplicity" in REMOVAL_IMPOSSIBLE and "refusal" in REMOVAL_IMPOSSIBLE
    assert Change(Kind.ADD_TERM).additions == (1, 0) and Change(Kind.ADD_ASSERTION, 0, 1).additions == (0, 1)
    g = given(False, Sameness.ANCHORED)
    assert Change(Kind.ADD_TERM).written(g) == "add a term"
    assert Change(Kind.ADD_ASSERTION, 1, 0).written(g) == "add bra"


def test_every_pair_is_a_change_and_the_third_derivations_list_is_the_new_pairs() -> None:
    seen = 0
    for state in legal_states(3, most=1):
        listed = changes(state)
        assert listed[0] == Change(Kind.ADD_TERM)
        assert all(sum(c.additions) == 1 and is_change(c) for c in listed)
        kinds = [c.kind for c in listed]
        assert kinds == sorted(kinds, key=list(Kind).index)
        attempts, obstructed = attempt_counts(state)
        assert len(listed) == attempts == 1 + state.n * state.n
        assert sum(1 for c in listed if obstruction(state, c)) == obstructed == state.n
        third = changes_third(support(state))
        kept = tuple(c for c in listed if c.kind is Kind.ADD_TERM or not state.has(c.x, c.y))
        assert [(c.kind, c.x, c.y) for c in kept] == [(c.kind, c.x, c.y) for c in third]
        seen += 1
    assert seen == 1 + 4 + 64
    twice = MState.of(2, [(0, 1), (0, 1)])
    assert len(changes(twice)) == 5 == len(changes(given(True, Sameness.FREE)))


def test_perform() -> None:
    s = given(False, Sameness.FREE)
    with pytest.raises(ValueError):
        perform(s, Change(Kind.REMOVE, 0, 1))
    with pytest.raises(ValueError):
        perform(s, Change(Kind.IDENTIFY, 0, 1))
    with pytest.raises(ValueError):
        perform(s, Change(Kind.ADD_ASSERTION, 0, 2))
    assert perform(s, Change(Kind.ADD_TERM)) == MState.of(3, [(0, 1)])
    assert perform(s, Change(Kind.ADD_ASSERTION, 1, 0)) == given(True, Sameness.FREE)
    assert perform(s, Change(Kind.ADD_ASSERTION, 0, 1)) == MState.of(2, [(0, 1), (0, 1)])
    assert not perform(s, Change(Kind.ADD_ASSERTION, 0, 0)).legal
    big = MState.of(3, [(0, 1), (0, 1), (2, 1)], (0, 1))
    grown = perform(big, Change(Kind.ADD_TERM))
    assert grown == MState.of(4, [(0, 1), (0, 1), (2, 1)], (0, 1)) and grown.names == (0, 1)


def test_obstructed_exactly_when_xrx_is_added() -> None:
    seen = 0
    for state in legal_states(3):
        for change in changes(state):
            blocked = bool(obstruction(state, change))
            assert blocked == (not perform(state, change).legal)
            assert blocked == (change.kind is Kind.ADD_ASSERTION and change.x == change.y)
            if blocked:
                assert obstruction(state, change) == ((change.x, change.x),)
            seen += blocked
    assert seen > 0


def test_answers_to_adding_xrx() -> None:
    s = given(False, Sameness.ANCHORED)
    change = Change(Kind.ADD_ASSERTION, 0, 0)
    got = answers(s, change)
    assert [a.kind for a in got] == [AnswerKind.REFUSE, AnswerKind.BUILD, AnswerKind.BUILD]
    assert all(a.result.legal for a in got)
    refuse = got[0]
    assert refuse.result == s and refuse.performed == 0 and not refuse.completes
    for build in got[1:]:
        assert build.performed == 2 and not build.completes
        assert [c.kind for c in build.further] == [Kind.ADD_TERM, Kind.ADD_ASSERTION]
        assert is_build_of(build.result, s, change)
    assert got[1].result.pairs == ((0, 1), (0, 2))
    assert got[2].result.pairs == ((0, 1), (2, 0))
    twice = MState.of(2, [(0, 1), (0, 1)], (0, 1))
    assert answers(twice, change)[1].result == MState.of(3, [(0, 1), (0, 1), (0, 2)], (0, 1))
    assert Answer(AnswerKind.REFUSE, (Change(Kind.ADD_TERM),), True, s).performed == 2


def test_only_an_obstructed_change_of_the_seed_is_answered() -> None:
    s = given(False, Sameness.ANCHORED)
    with pytest.raises(ValueError):
        answers(s, Change(Kind.ADD_TERM))
    with pytest.raises(ValueError):
        answers(s, Change(Kind.ADD_ASSERTION, 1, 0))
    with pytest.raises(ValueError):
        answers(s, Change(Kind.ADD_ASSERTION, 0, 1))
    with pytest.raises(ValueError):
        answers(s, Change(Kind.IDENTIFY, 0, 1))


def test_no_answer_removes_the_obstruction() -> None:
    for state in legal_states(3, most=1):
        for change in changes(state):
            if obstruction(state, change):
                kinds = [a.kind for a in answers(state, change)]
                assert AnswerKind.REMOVE_OBSTRUCTION not in kinds
                assert kinds == [AnswerKind.REFUSE, AnswerKind.BUILD, AnswerKind.BUILD]


def test_image_adds_up_multiplicities() -> None:
    built = MState.of(3, [(0, 1), (0, 2), (2, 1)], (0, 1))
    assert image(built, (0, 1, 0), 2, (0, 1)) == MState.of(2, [(0, 1), (0, 0), (0, 1)], (0, 1))
    assert image(built, (0, 1, 2), 3, (0, 1)) == built


def test_exactly_two_builds_add_one_term() -> None:
    with pytest.raises(ValueError):
        one_term_builds(given(False, Sameness.ANCHORED), 2)
    for state in [given(False, Sameness.ANCHORED), MState.of(2, [(0, 1), (0, 1), (1, 0)], (0, 1)), given(True, Sameness.FREE)]:
        for x in range(state.n):
            change = Change(Kind.ADD_ASSERTION, x, x)
            two = one_term_builds(state, x)
            assert len(two) == 2 and all(is_build_of(b, state, change) for b in two)
            assert two[0].mult_of(x, state.n) == 1 and two[1].mult_of(state.n, x) == 1
            # Every other candidate with one added term and multiplicities at most 2 is not a build.
            n = state.n + 1
            found = []
            for extra in product(range(3), repeat=2 * state.n + 1):
                mult = list(perform(state, Change(Kind.ADD_TERM)).mult)
                cells = [(u, n - 1) for u in range(state.n)] + [(n - 1, v) for v in range(state.n)] + [(n - 1, n - 1)]
                for (u, v), k in zip(cells, extra):
                    mult[u * n + v] = k
                cand = MState(n, tuple(mult), state.names)
                if is_build_of(cand, state, change):
                    found.append(cand)
            assert sorted(found, key=lambda s: s.mult) == sorted(two, key=lambda s: s.mult)


def test_is_build_of_refuses_what_is_not_a_build() -> None:
    s = given(False, Sameness.ANCHORED)
    change = Change(Kind.ADD_ASSERTION, 0, 0)
    good = one_term_builds(s, 0)[0]
    assert is_build_of(good, s, change)
    assert not is_build_of(MState.of(3, [(0, 1), (0, 0)], (0, 1)), s, change)  # illegal
    assert not is_build_of(good, s, Change(Kind.ADD_ASSERTION, 0, 1))  # unobstructed
    assert not is_build_of(MState.of(2, [(0, 1)], (0, 1)), s, change)  # no added term
    assert not is_build_of(MState.of(3, [(0, 1), (0, 2)], (1, 0)), s, change)  # names moved
    assert not is_build_of(MState.of(3, [(0, 1), (0, 1), (0, 2)], (0, 1)), s, change)  # arb raised
    assert not is_build_of(MState.of(3, [(0, 1), (0, 2), (2, 0)], (0, 1)), s, change)  # xrx twice
    assert not is_build_of(MState.of(3, [(0, 1), (0, 2), (2, 1)], (0, 1)), s, change)  # a copy of arb
    assert not is_build_of(MState.of(3, [(0, 1)], (0, 1)), s, change)  # nothing stands for xrx
    two = MState.of(4, [(0, 1), (0, 2), (3, 1)], (0, 1))
    assert not is_build_of(two, s, change)
    assert is_build_of(MState.of(4, [(0, 1), (0, 2)], (0, 1)), s, change)  # two added terms, one used


def test_the_third_derivations_answers_are_the_answers_on_simple_states() -> None:
    for state in legal_states(3, most=1):
        for change in changes(state):
            if not obstruction(state, change):
                continue
            ours = answers(state, change)
            theirs = answers_third(support(state), ChangeThird(change.kind, change.x, change.y))
            assert [a.kind for a in ours] == [a.kind for a in theirs]
            assert [support(a.result) for a in ours] == [a.result for a in theirs]
            assert [of_state(a.result) for a in theirs] == [a.result for a in ours]
    assert State.of(2, [(0, 1)]) == support(given(False, Sameness.FREE))

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourth_cost_reach.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourth_cost_reach.py`
- sha256: `2e82122d38336776341408de0b69e4edf8c1b601e1385d0405e8f05924ebc2a4`
- words: 784

```python
from __future__ import annotations

from itertools import product

import pytest

from fourth.cost import (
    contains_given,
    cost,
    cost_anchored,
    cost_free,
    cost_free_by_placement,
    given_size,
    has_two_way,
)
from fourth.explore import explore
from fourth.reach import contains, embedding, embeds, reachable, reachable_by_search
from fourth.state import MState, canonical, given, support
from third.reach import reachable as reachable_third
from xry.state import Sameness
from xry.state import canonical as canonical_support

ARB = given(False, Sameness.ANCHORED)
BOTH = given(True, Sameness.ANCHORED)
TWICE = MState.of(2, [(0, 1), (0, 1)], (0, 1))


def test_cost_in_closed_form() -> None:
    with pytest.raises(ValueError):
        contains_given(given(False, Sameness.FREE), False)
    assert contains_given(ARB, False) and not contains_given(ARB, True)
    assert contains_given(BOTH, True) and contains_given(TWICE, False)
    assert not contains_given(MState.of(2, [(0, 1)], (0, 0)), False)
    assert has_two_way(BOTH) and not has_two_way(TWICE)
    assert given_size(False) == 3 and given_size(True) == 4
    assert cost_anchored(TWICE, False) == 1 and cost_anchored(TWICE, True) is None
    assert cost_anchored(MState.of(2, [(0, 1), (1, 1)], (0, 1)), False) is None
    assert cost_free(MState.of(2, [(0, 1), (0, 1), (0, 1)]), False) == 2
    assert cost_free(MState.of(2, [(0, 1), (0, 1)]), True) is None
    assert cost_free(MState.of(3, [(1, 2), (2, 1), (2, 1)]), True) == 2
    assert cost_free(MState.of(3, []), False) is None
    assert cost_free(MState.of(2, [(0, 0), (0, 1)]), False) is None
    assert cost(TWICE, False) == 1 and cost(MState(2, TWICE.mult), False) == 1
    for bra in (False, True):
        for n in (1, 2, 3):
            for mult in product(range(3), repeat=n * n):
                state = MState(n, mult)
                assert cost_free(state, bra) == cost_free_by_placement(state, bra)


def test_contains_as_written() -> None:
    star = MState.of(3, [(0, 1), (0, 2)], (0, 1))
    assert contains(ARB, star) and not contains(star, ARB)
    assert contains(ARB, ARB) and contains(ARB, BOTH) and not contains(BOTH, ARB)
    assert contains(ARB, TWICE) and not contains(TWICE, ARB)
    assert not contains(ARB, MState.of(3, [(0, 1), (0, 2)]))  # names on one side only
    assert not contains(ARB, MState.of(3, [(0, 1), (0, 2)], (1, 0)))  # names moved
    assert not contains(ARB, MState.of(3, [(1, 0), (0, 2)], (0, 1)))  # arb missing
    assert contains(given(False, Sameness.FREE), MState.of(3, [(0, 1), (2, 0)]))


def test_embeds() -> None:
    star = MState.of(3, [(0, 1), (0, 2)], (0, 1))
    assert embeds((0, 1), ARB, star)
    assert not embeds((0,), ARB, star)  # wrong length
    assert not embeds((0, 0), MState.of(2, [], (0, 0)), MState.of(1, [], (0, 0)))  # not one-to-one
    assert not embeds((0, 3), ARB, star)  # out of range
    assert not embeds((1, 0), ARB, star)  # names not carried
    assert not embeds((0, 1), ARB, MState.of(3, [(0, 1), (0, 2)]))  # names on one side only
    assert not embeds((0, 1), given(False, Sameness.FREE), star)
    assert not embeds((0, 1), TWICE, ARB)  # a multiplicity falls short
    assert embeds((0, 1), ARB, TWICE)
    free = MState.of(2, [(0, 1)])
    assert embeds((2, 0), free, MState.of(3, [(2, 0)])) and not embeds((0, 0), free, MState.of(2, [(0, 0)]))


def test_embedding_needs_names_on_both_sides_or_neither() -> None:
    with pytest.raises(ValueError):
        embedding(given(False, Sameness.FREE), ARB)


def test_embedding_examples() -> None:
    assert embedding(ARB, MState.of(3, [(0, 1)], (0, 1))) == (0, 1)
    assert embedding(ARB, BOTH) == (0, 1) and embedding(ARB, TWICE) == (0, 1)
    assert embedding(BOTH, ARB) is None and embedding(TWICE, ARB) is None
    assert embedding(TWICE, BOTH) is None and embedding(BOTH, TWICE) is None
    assert embedding(ARB, MState.of(1, [], (0, 0))) is None
    assert embedding(MState.of(1, [], (0, 0)), ARB) is None
    assert embedding(MState.of(2, [], (0, 0)), MState.of(2, [], (0, 1))) is None  # a = b on one side
    assert embedding(MState.of(1, [(0, 0)]), MState.of(2, [(0, 1), (1, 0)])) is None  # xrx never carried
    free = MState.of(3, [(0, 1), (1, 2), (1, 2)])
    around = MState.of(3, [(1, 0), (0, 2), (0, 2), (2, 1)])
    q = embedding(free, around)
    assert q is not None and embeds(q, free, around)
    assert embedding(free, MState.of(3, [(1, 0), (0, 2), (2, 1)])) is None  # one multiplicity short
    assert embedding(free, MState.of(3, [(0, 1)])) is None


def test_what_is_given_is_never_returned_to() -> None:
    star = MState.of(3, [(0, 1), (0, 2)], (0, 1))
    assert reachable(ARB, star) and not reachable(star, ARB)
    assert reachable(ARB, BOTH) and not reachable(BOTH, ARB)
    assert reachable(ARB, TWICE) and not reachable(TWICE, ARB)
    more = MState.of(2, [(0, 1), (0, 1), (1, 0), (1, 0)], (0, 1))
    assert reachable(TWICE, more) and reachable(BOTH, more) and not reachable(more, TWICE)


def test_search_stays_within_the_bound() -> None:
    assert reachable_by_search(ARB, 2, 0) == {canonical(ARB)}
    assert reachable_by_search(ARB, 2, 1) == {canonical(ARB), canonical(BOTH), canonical(TWICE)}
    assert len(reachable_by_search(ARB, 2, 10)) == sum(r + 1 for r in range(11))
    assert len(reachable_by_search(ARB, 3, 3)) == len(explore(ARB, 3, 3).depth)


@pytest.mark.parametrize(("sameness", "bra"), [(Sameness.FREE, False), (Sameness.ANCHORED, True)])
def test_embeddings_agree_with_the_search_and_are_one_way(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 3, 4
    expl = explore(given(bra, sameness), bound, rounds)
    results = set(expl.depth)
    for s in results:
        found = reachable_by_search(s, bound, rounds - expl.depth[s])
        assert found <= results
        assert found == {t for t in results if reachable(s, t)}
        assert canonical(s) in found
        for t in found:
            if t != s:
                assert not reachable(t, s)
            if s.simple and t.simple:
                assert reachable_third(canonical_support(support(s)), canonical_support(support(t)))


def test_reachable_states_contain_what_is_given() -> None:
    for t in explore(ARB, 3, 5).depth:
        q = embedding(ARB, t)
        assert q is not None and q[0] != q[1] and t.has(q[0], q[1])

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourth_evidence.py`
- sha256: `85a70b57a7c43ad478e96d489b086dbcd3377671c72ae349ec53599556bda7df`
- words: 1896

```python
from __future__ import annotations

import csv
import json
from pathlib import Path

import pytest

from fourth import __main__ as cli
from fourth import evidence
from fourth.changes import REMOVAL_IMPOSSIBLE
from fourth.evidence import (
    Plan,
    check_changes,
    check_free_cost,
    compare_with_third,
    run_tag,
    write_all,
    write_census,
    write_given,
    write_reach,
    write_run,
)
from fourth.explore import Exploration, count_sequences, explore
from fourth.orbits import counts_upto
from fourth.state import MState, canonical, given
from third.explore import explore as explore_third
from xry.state import Sameness
from xry.state import given as given_third

SMALL = Plan(
    free_bound=3,
    anchored_bound=3,
    rounds=4,
    census_bound=4,
    deep_bound=3,
    deep_rounds=5,
    two_term_rounds=6,
    log_bound=2,
    log_rounds=3,
    reach_bound=3,
    reach_rounds=4,
    layers_upto=4,
    count_upto=3,
    count_total_upto=5,
)


def test_plan() -> None:
    assert Plan().bound(Sameness.FREE) == 5 and Plan().bound(Sameness.ANCHORED) == 4
    assert Plan().rounds == 8 and Plan().two_term_rounds == 100 and Plan().census_bound == 5
    assert Plan().runs(Sameness.FREE) == ((5, 8), (3, 12), (2, 100))
    assert SMALL.runs(Sameness.ANCHORED) == ((3, 4), (3, 5), (2, 6))
    assert run_tag(Sameness.FREE, True, 3, 4) == "bound3_rounds4_free_with_bra"


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    reach = summary["reachability"]
    census = summary["anchored_census"]
    assert isinstance(runs, dict) and isinstance(reach, dict) and isinstance(census, dict)
    assert len(runs) == 12 and len(reach) == 4 and len(census) == 2
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["answers_removing_the_obstruction"] == 0
        assert run["changes_checked"] > 0
        assert run["results_that_reach_what_is_given"] == 1
        assert run["results_reached_by_one_sequence"] >= 1
        assert run["sequences_of_changes_total"] > run["results"]
        assert run["results_of_the_last_round_whose_changes_await"] > 0
        for name in ("no_xrx", "at_least_two_terms", "something_asserted"):
            assert name in run["statements_holding_in_every_result"]
        for name in ("nothing_twice", "something_twice", "same_multiplicity"):
            assert name in run["statements_that_do_not_follow"]
        assert run["results_asserting_nothing_twice"] == run["third_derivation_results"]
    for tag, pairs in reach.items():
        assert cli.reach_ok(pairs), tag
        assert pairs["unordered_pairs_reachable_both_ways"] == 0
        assert pairs["pairs_reachable_with_a_multiplicity_above_one"] > 0
        assert pairs["third_derivation_disagreements"] == []
        assert pairs["rows_written"] == pairs["ordered_pairs_reachable"] + pairs["ordered_pairs_asserting_nothing_twice"] - pairs["of_which_reachable"]
        assert pairs["rows_written"] < pairs["ordered_pairs"]
    for count in census.values():
        assert cli.census_ok(count) and count["bound_on_terms"] == 4 and count["rounds"] == 4
    two = runs["anchored/without_bra/bound2_rounds6"]
    assert two["results"] == 28 and two["frontier_entries"] == 5 * 21 and two["changes_awaiting"] == 5 * 7
    assert two["sequences_of_changes_total"] == 2**7 - 1 and two["two_term_sequences_equal_binomial"] is True
    assert runs["free/without_bra/bound2_rounds6"]["two_term_sequences_equal_binomial"] is None
    main = runs["anchored/without_bra/bound3_rounds4"]
    assert main["results"] == 15 + 84 and main["results_by_terms"] == {"2": 15, "3": 84}
    assert main["rounds_agreeing_with_unbounded_formula"] == [True, True]
    assert main["frontier_states"] == 84 - 56 and main["frontier_entries"] == (84 - 56) * 7
    assert main["results_of_the_last_round_whose_changes_await"] == 5 + 56
    assert "arb_asserted" in main["statements_holding_in_every_result"]
    assert "bra_asserted" in main["statements_that_do_not_follow"]
    assert "arb_once" in main["statements_that_do_not_follow"]
    assert "bra_asserted" in runs["anchored/with_bra/bound3_rounds4"]["statements_holding_in_every_result"]
    assert runs["free/without_bra/bound3_rounds4"]["sequences_of_changes_total"] == main["sequences_of_changes_total"]
    assert summary["given"] == {
        "states_on_given_terms_asserting_nothing_twice": 2,
        "states_on_given_terms_with_no_multiplicity_above_3": 12,
        "listed_builds_that_are_not_builds": 0,
    }
    assert summary["free_cost_closed_form_mismatches"] == []
    assert summary["independent_counts"] == {
        "free/without_bra": [0, 11, 82],
        "free/with_bra": [0, 6, 41],
        "anchored/without_bra": [0, 15, 210],
        "anchored/with_bra": [0, 10, 84],
    }

    names = {p.name for p in tmp_path.iterdir()}
    for tag in ("free_without_bra", "free_with_bra", "anchored_without_bra", "anchored_with_bra"):
        for run_ in ("bound3_rounds4", "bound3_rounds5", "bound2_rounds6"):
            for stem in ("results", "added", "frontier", "rounds", "follows"):
                assert f"{stem}_{run_}_{tag}.csv" in names
        assert f"reach_bound3_rounds4_{tag}.csv" in names
        assert f"attempts_bound2_rounds3_{tag}.jsonl" in names
    assert {"given.json", "counts.csv", "summary.json", "MANIFEST.sha256"} <= names

    with (tmp_path / "rounds_bound3_rounds4_free_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        rounds = list(csv.DictReader(handle))
    assert len(rounds) == 5
    assert [row["new_results_within_bound"] for row in rounds[:3]] == ["1", "3", "7"]  # one result of round 2 has 4 terms
    assert [row["new_results_asserting_nothing_twice"] for row in rounds[:3]] == ["1", "2", "4"]
    assert [row["new_results_third_derivation"] for row in rounds[:3]] == ["1", "2", "4"]
    assert rounds[2]["new_results_without_bound_by_formula"] == "8"
    assert rounds[4]["new_results_without_bound_by_formula"] == "54"
    assert rounds[1]["changes_attempted_so_far"] == "5" and rounds[1]["of_which_obstructed"] == "2"

    with (tmp_path / "frontier_bound3_rounds4_anchored_with_bra.csv").open(encoding="utf-8", newline="") as handle:
        frontier = list(csv.DictReader(handle))
    assert len(frontier) == 84 - 56
    assert {(r["leaves_by_the_change"], r["leaves_by_a_build"]) for r in frontier} == {("1", "6")}

    with (tmp_path / "results_bound3_rounds4_anchored_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        results = list(csv.DictReader(handle))
    assert len(results) == 99
    assert all(r["round_first_reached"] == r["fewest_changes_by_formula"] for r in results)
    assert [r["reaches_what_is_given"] for r in results] == ["1"] + ["0"] * 98
    assert results[0]["sequences_of_changes"] == "1" and results[0]["changes"] == "5"
    assert results[0]["obstructed_additions"] == "2" and results[0]["fewest_classes"] == "2"
    assert results[0]["changes_attempted"] == "1" and results[-1]["changes_attempted"] == "0"
    assert min(int(r["terms_added_to_given"]) for r in results) == 0
    assert all(int(r["changes"]) == 1 + int(r["terms"]) ** 2 for r in results)
    assert all(int(r["assertions_asserted"]) <= int(r["assertions_counted"]) for r in results)
    simple = len(explore_third(given_third(False, Sameness.ANCHORED), 3, 4).depth)
    assert sum(int(r["asserts_nothing_twice"]) for r in results) == simple == 28
    twice = next(r for r in results if r["written"] == "terms a b; asserted arb(2)")
    assert twice["largest_multiplicity"] == "2" and twice["asserts_nothing_twice"] == "0"
    assert twice["round_first_reached"] == "1" and twice["assertions_added_to_given"] == "1"

    with (tmp_path / "counts.csv").open(encoding="utf-8", newline="") as handle:
        counts = list(csv.DictReader(handle))
    assert len(counts) == 3 * 6
    row = next(r for r in counts if r["terms"] == "2" and r["total_multiplicity"] == "3")
    assert row["results anchored/without_bra"] == "3" and row["asserting nothing twice anchored/without_bra"] == "0"
    row = next(r for r in counts if r["terms"] == "2" and r["total_multiplicity"] == "2")
    assert row["results anchored/without_bra"] == "2" and row["asserting nothing twice anchored/without_bra"] == "1"

    doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert doc["count_asserting_nothing_twice"] == 2 and doc["count_with_no_multiplicity_above_3"] == 12
    assert doc["count_without_a_bound_on_multiplicity"] == "infinite"
    root = doc["anchored/without_bra"]
    assert root["state"] == "terms a b; asserted arb"
    assert root["changes"] == 5 and root["of_which_obstructed"] == 2
    assert [a["change"] for a in root["attempts"]] == ["add a term", "add ara", "add arb", "add bra", "add brb"]
    add_ara = root["attempts"][1]
    assert add_ara["obstruction"] == ["ara"] and add_ara["remove_the_obstruction"] == REMOVAL_IMPOSSIBLE
    assert [a["answer"] for a in add_ara["answers"]] == ["refused", "build structure", "build structure"]
    assert add_ara["answers"][1]["further"] == ["add a term", "add arc"]
    assert add_ara["raises_a_multiplicity_to"] == 1
    add_arb = root["attempts"][2]
    assert add_arb["raises_a_multiplicity_to"] == 2 and add_arb["outcome"] == "2:01:0-1*2"
    assert root["attempts"][0]["remove_the_obstruction"] is None
    assert root["attempts"][0]["raises_a_multiplicity_to"] is None
    assert root["builds_with_one_added_term"]["add ara"]["one_term_builds"] == 2
    assert root["reaches_the_other_beginning"] and not root["reaches_the_one_term_state"]
    assert root["reaches_arb_asserted_twice"] and not root["arb_asserted_twice_reaches_what_is_given"]
    assert not doc["anchored/with_bra"]["reaches_the_other_beginning"]
    assert doc["free/without_bra"]["reaches_the_other_beginning"]
    assert not doc["free/with_bra"]["reaches_the_other_beginning"]
    assert doc["free/with_bra"]["reaches_arb_asserted_twice"]


def test_evidence_is_regenerable(tmp_path: Path) -> None:
    write_all(tmp_path / "one", SMALL)
    write_all(tmp_path / "two", SMALL)
    one = (tmp_path / "one" / "MANIFEST.sha256").read_text(encoding="utf-8")
    assert one == (tmp_path / "two" / "MANIFEST.sha256").read_text(encoding="utf-8")
    assert b"\r" not in (tmp_path / "one" / "summary.json").read_bytes()


def test_free_cost_check() -> None:
    checked, mismatches = check_free_cost(2, 2)
    assert mismatches == [] and checked == 2 * (1 + 6)
    assert check_free_cost(1, 3)[0] == 2


def test_free_cost_check_reports_a_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    # The closed form and the best-placement form always agree, so the mismatch
    # branch never fires on correct code; force a disagreement to prove the
    # check is not vacuous (as the first and second derivations do).
    monkeypatch.setattr(evidence, "cost_free", lambda state, bra: -1)
    checked, mismatches = check_free_cost(2, 2)
    assert checked == 2 * (1 + 6) and len(mismatches) == checked
    assert mismatches[0].startswith("without_bra/")


def test_independent_count_skips_terms_beyond_the_size_bound() -> None:
    # `_counted` skips a term count whose least size already exceeds the rounds
    # bound (degree < 0); with no rounds, four terms is beyond size(given) = 3.
    assert 4 not in evidence._counted(Sameness.FREE, False, 4, 0)


def test_free_count_of_no_terms_is_empty() -> None:
    # `_free` returns all zeros for zero terms (no state on no terms).
    assert counts_upto(Sameness.FREE, False, 0, 3) == [0, 0, 0, 0]


def test_a_listed_build_that_is_not_a_build_is_counted(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(evidence, "is_build_of", lambda build, state, change: False)
    assert write_given(tmp_path)["listed_builds_that_are_not_builds"] == 4 * 2 * 2


def test_check_changes_reports_every_kind_of_failure(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=4)
    check = check_changes(expl)
    assert check.checked > 0
    assert check.round_not_raised_by_one == () and check.counts_lowered_by == ()
    assert check.fewest_classes_lowered_by == ()
    monkeypatch.setattr(evidence, "fewest_classes", lambda state: -state.m)
    assert check_changes(expl).fewest_classes_lowered_by
    monkeypatch.setattr(evidence, "never_decreases", lambda state, out: False)
    lowered = check_changes(expl).counts_lowered_by
    assert lowered and " / add " in lowered[0]
    expl.depth[canonical(MState.of(3, [(0, 1)]))] = 3
    assert check_changes(expl).round_not_raised_by_one


def test_compare_with_third_notices_a_difference() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, rounds=4)
    third = explore_third(given_third(False, Sameness.ANCHORED), 3, rounds=4)
    sequences = count_sequences(expl)
    got = compare_with_third(expl, third, sequences)
    assert got[cli.SAME_RESULTS] and got[cli.SAME_SEQUENCES]
    assert got["results_asserting_nothing_twice"] == got["third_derivation_results"] == len(third.depth)
    twisted = dict(sequences)
    twisted[expl.start] = 2
    got = compare_with_third(expl, third, twisted)
    assert got[cli.SAME_RESULTS] and not got[cli.SAME_SEQUENCES]
    shorter = explore_third(given_third(False, Sameness.ANCHORED), 3, rounds=3)
    got = compare_with_third(expl, shorter, sequences)
    assert not got[cli.SAME_RESULTS] and not got[cli.SAME_SEQUENCES]


def test_two_term_binomial_check_can_fail(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    def broken(expl: object) -> dict[MState, int]:
        assert isinstance(expl, Exploration)
        return {state: 1 for state in expl.depth}

    monkeypatch.setattr(evidence, "count_sequences", broken)
    run = write_run(tmp_path, Sameness.ANCHORED, False, 2, 3, SMALL)
    assert run["two_term_sequences_equal_binomial"] is False and not cli.run_ok(run)


def test_reach_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable_by_search", lambda s, bound, rounds: set())
    got = write_reach(tmp_path, Sameness.FREE, False, SMALL)
    assert not got["embedding_agrees_with_search"] and got["disagreements"]
    stray = MState.of(1, [])
    monkeypatch.setattr(evidence, "reachable_by_search", lambda s, bound, rounds: {stray})
    got = write_reach(tmp_path, Sameness.FREE, False, SMALL)
    assert "not a result" in str(got["disagreements"])


def test_reach_compares_with_the_third_derivation(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable_third", lambda s, t: False)
    got = write_reach(tmp_path, Sameness.FREE, True, SMALL)
    assert not got["third_derivation_agrees_on_every_pair_asserting_nothing_twice"]
    disagreements = got["third_derivation_disagreements"]
    assert isinstance(disagreements, list) and len(disagreements) == got["of_which_reachable"]
    assert not cli.reach_ok(got)


def test_mutual_reachability_would_be_counted(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable", lambda s, t: True)
    got = write_reach(tmp_path, Sameness.ANCHORED, False, SMALL)
    both = got["unordered_pairs_reachable_both_ways"]
    assert isinstance(both, int) and both > 0
    assert not cli.reach_ok(got)


def test_fewer_rounds_than_the_bound_needs(tmp_path: Path) -> None:
    run = write_run(tmp_path, Sameness.FREE, False, 4, 1, SMALL)
    assert run["rounds_agreeing_with_unbounded_formula"] == [True, True]
    assert run["attempts_equal_formula_1_plus_n_squared"]
    assert run["obstructed_equal_formula_n"]
    assert run["changes_checked"] == 3 and run["sequences_of_changes_total"] == 1 + 3
    assert run["frontier_states"] == 0 and run["results_of_the_last_round_whose_changes_await"] == 3
    assert cli.run_ok(run)


def test_census_can_be_turned_off(tmp_path: Path) -> None:
    plan = Plan(
        free_bound=2, anchored_bound=2, rounds=3, census_bound=0, deep_bound=2, deep_rounds=2,
        two_term_rounds=3, log_bound=2, log_rounds=2, reach_bound=2, reach_rounds=2,
        layers_upto=2, count_upto=2, count_total_upto=3,
    )  # fmt: skip
    assert write_all(tmp_path, plan)["anchored_census"] == {}
    count = write_census(Sameness.ANCHORED, True, 3, 3)
    assert count["results"] == 10 + 28 and count["frontier_states"] == 1 + 6
    assert count["results_of_the_last_round_whose_changes_await"] == 4 + 21
    assert count[cli.SAME_RESULTS] and count[cli.SAME_SEQUENCES] and count["third_derivation_results"] == 1 + 1 + 4 + 6


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        "--out", str(tmp_path), "--free-bound", "3", "--anchored-bound", "3", "--rounds", "4",
        "--census-bound", "4", "--deep-bound", "3", "--deep-rounds", "5", "--two-term-rounds", "6",
        "--log-bound", "2", "--log-rounds", "3", "--reach-bound", "3", "--reach-rounds", "4",
        "--layers-upto", "4", "--count-upto", "3", "--count-total-upto", "5",
    ]  # fmt: skip
    assert cli.main(args) == 0
    out = capsys.readouterr().out
    assert out.count("checks pass") == 12 + 4 + 2 + 1 and "FAIL" not in out
    assert "census at bound 4: 150 results" in out
    assert cli.main([*args, "--check"]) == 0
    assert "matches a fresh regeneration" in capsys.readouterr().out
    (tmp_path / "counts.csv").write_text("edited\n", encoding="utf-8")
    assert cli.main([*args, "--check"]) == 1
    out = capsys.readouterr().out
    assert "differs: counts.csv" in out and "DIFFERS FROM a fresh regeneration" in out


GOOD_RUN: dict[str, object] = {
    "results": 1,
    "explored_equals_independent_count": True,
    "round_equals_cost_formula_for_every_result": True,
    "rounds_agreeing_with_unbounded_formula": [True],
    cli.SAME_RESULTS: True,
    cli.SAME_SEQUENCES: True,
    "additions_never_negative": True,
    "attempts_equal_formula_1_plus_n_squared": True,
    "obstructed_equal_formula_n": True,
    "answers_reaching_something_new": [],
    "answers_removing_the_obstruction": 0,
    "round_not_raised_by_one": [],
    "counts_lowered_by": [],
    "fewest_classes_lowered_by": [],
    "frontier_entries_are_1_plus_2N_per_state_with_N_terms": True,
    "two_term_sequences_equal_binomial": None,
    "results_that_reach_what_is_given": 1,
}

GOOD_REACH: dict[str, object] = {
    "embedding_agrees_with_search": True,
    "ordered_pairs": 1,
    "unordered_pairs_reachable_both_ways": 0,
    "third_derivation_agrees_on_every_pair_asserting_nothing_twice": True,
    "ordered_pairs_asserting_nothing_twice": 1,
}


def test_every_check_is_needed() -> None:
    assert cli.run_ok(GOOD_RUN)
    for key, bad in [
        ("rounds_agreeing_with_unbounded_formula", []),
        ("rounds_agreeing_with_unbounded_formula", [True, False]),
        (cli.SAME_RESULTS, False),
        (cli.SAME_SEQUENCES, False),
        ("round_not_raised_by_one", ["x"]),
        ("counts_lowered_by", ["x"]),
        ("results_that_reach_what_is_given", 2),
        ("attempts_equal_formula_1_plus_n_squared", False),
        ("two_term_sequences_equal_binomial", False),
    ]:
        assert not cli.run_ok({**GOOD_RUN, key: bad}), key
    assert cli.reach_ok(GOOD_REACH)
    for key, bad in [
        ("ordered_pairs", 0),
        ("unordered_pairs_reachable_both_ways", 1),
        ("third_derivation_agrees_on_every_pair_asserting_nothing_twice", False),
        ("ordered_pairs_asserting_nothing_twice", 0),
        ("embedding_agrees_with_search", False),
    ]:
        assert not cli.reach_ok({**GOOD_REACH, key: bad}), key
    census: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        cli.SAME_RESULTS: True,
        cli.SAME_SEQUENCES: True,
    }
    assert cli.census_ok(census)
    assert not cli.census_ok({**census, cli.SAME_SEQUENCES: False})


def test_command_line_fails_when_a_check_fails(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    bad = {**GOOD_RUN, "explored_equals_independent_count": False}
    reach = {"free/without_bra": dict(GOOD_REACH)}
    census: dict[str, object] = {
        "anchored/without_bra": {
            "bound_on_terms": 4,
            "results": 1,
            "explored_equals_independent_count": False,
            "round_equals_cost_formula_for_every_result": True,
            cli.SAME_RESULTS: True,
            cli.SAME_SEQUENCES: True,
        }
    }
    shared: dict[str, object] = {
        "given": {"listed_builds_that_are_not_builds": 0},
        "free_cost_closed_form_mismatches": [],
    }
    monkeypatch.setattr(
        cli,
        "write_all",
        lambda out, plan: {
            "runs": {"free/without_bra/bound3_rounds4": bad},
            "reachability": reach,
            "anchored_census": census,
            **shared,
        },
    )
    assert cli.main(["--out", str(tmp_path)]) == 1
    out = capsys.readouterr().out
    assert "free/without_bra/bound3_rounds4: 1 results, checks FAIL" in out
    assert "census at bound 4: 1 results, checks FAIL" in out
    bad["explored_equals_independent_count"] = True
    census.clear()
    reach["free/without_bra"]["ordered_pairs"] = 0
    assert cli.main(["--out", str(tmp_path)]) == 1
    assert "reachability: 0 pairs, checks FAIL" in capsys.readouterr().out
    reach["free/without_bra"]["ordered_pairs"] = 1
    shared["free_cost_closed_form_mismatches"] = ["x"]
    assert cli.main(["--out", str(tmp_path)]) == 1
    assert "given and free cost: checks FAIL" in capsys.readouterr().out

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourth_explore.py`
- sha256: `e4b7d037292fac5ff91321d306fae5a3025c4eabbf06c2e4e4675b8f7209b763`
- words: 1278

```python
from __future__ import annotations

from math import comb

import pytest

from fourth import explore as module
from fourth.changes import Answer, AnswerKind, Change, Kind, attempt_counts, changes
from fourth.cost import contains_given, cost
from fourth.explore import (
    Exploration,
    attempt,
    check_answers,
    count_sequences,
    explore,
    order,
    performed,
    removal_answers,
)
from fourth.orbits import counts_upto, layer_counts
from fourth.state import MState, canonical, given, support
from third.explore import count_sequences as count_sequences_third
from third.explore import explore as explore_third
from xry.state import Sameness
from xry.state import canonical as canonical_support
from xry.state import given as given_third

COMBOS = [(s, bra) for s in Sameness for bra in (False, True)]


def test_explore_needs_a_legal_start_within_the_bound() -> None:
    with pytest.raises(ValueError):
        explore(MState.of(1, [(0, 0)]), 3)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 1)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 3, rounds=-1)
    none = explore(given(False, Sameness.FREE), 3, rounds=0)
    assert len(none.depth) == 1 and none.awaiting == [none.start] and none.last_new_round == 0


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_everything_within_the_bound_is_reached_at_its_cost(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 3, 7
    expl = explore(given(bra, sameness), bound, rounds)
    size0 = 3 + int(bra)
    for n in range(1, bound + 1):
        exact = counts_upto(sameness, bra, n, size0 + rounds - n)
        for t, count in enumerate(exact):
            if n + t - size0 <= rounds:
                assert sum(1 for s in expl.depth if s.n == n and s.m == t) == count
    assert all(state.legal and canonical(state) == state for state in expl.depth)
    assert all(cost(state, bra) == r for state, r in expl.depth.items())
    assert all(r == state.size - size0 for state, r in expl.depth.items())
    if sameness is Sameness.ANCHORED:
        assert all(contains_given(state, bra) for state in expl.depth)
    assert all(state.n >= 2 and state.m >= 1 for state in expl.depth)
    assert expl.depth[expl.start] == 0
    assert sum(expl.new_per_round) == len(expl.depth)
    assert expl.last_new_round == rounds
    assert {s for s in expl.awaiting} == {s for s, r in expl.depth.items() if r == rounds}
    assert expl.awaiting == sorted(expl.awaiting, key=order)


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_the_results_asserting_nothing_twice_are_the_third_derivations(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 3, 7
    ours = explore(given(bra, sameness), bound, rounds)
    theirs = explore_third(given_third(bra, sameness), bound, rounds)
    simple = {canonical_support(support(s)): r for s, r in ours.depth.items() if s.simple}
    assert simple == theirs.depth
    sequences = count_sequences(ours)
    their_sequences = count_sequences_third(theirs)
    assert all(sequences[s] == their_sequences[canonical_support(support(s))] for s in ours.depth if s.simple)
    assert ours.attempts_per_round[1] == theirs.attempts_per_round[1] + ours.start.distinct
    assert len(ours.depth) > len(theirs.depth)


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_early_rounds_agree_with_the_count_without_bound(sameness: Sameness, bra: bool) -> None:
    bound = 4
    expl = explore(given(bra, sameness), bound, rounds=bound)
    exact = layer_counts(sameness, bra, bound)
    assert expl.new_per_round[: bound - 1] == exact[: bound - 1]
    assert expl.new_per_round[bound - 1] < exact[bound - 1]


def test_the_frontier_is_exactly_the_attempts_that_leave_the_bound_on_terms() -> None:
    bound, rounds = 3, 5
    expl = explore(given(False, Sameness.ANCHORED), bound, rounds)
    full = [s for s, r in expl.depth.items() if s.n == bound and r < rounds]
    assert {leave.state for leave in expl.frontier} == set(full)
    assert len(expl.frontier) == len(full) * (1 + 2 * bound)
    by_change = [leave for leave in expl.frontier if leave.by == "the change"]
    assert all(leave.change.kind is Kind.ADD_TERM for leave in by_change)
    assert len(by_change) == len(full)


def test_two_terms_all_rounds() -> None:
    for bra in (False, True):
        expl = explore(given(bra, Sameness.ANCHORED), 2, rounds=100)
        assert expl.new_per_round == [r + 1 for r in range(101)] and len(expl.depth) == 5151
        assert expl.attempts_per_round[-1] == 5 * (5151 - 101)
        assert expl.obstructed_per_round[-1] == 2 * (5151 - 101)
        assert len(expl.frontier) == 5 * (5151 - 101)
        sequences = count_sequences(expl)
        for state, count in sequences.items():
            a, b = state.names if state.names is not None else (0, 1)
            i, j = state.mult_of(a, b) - 1, state.mult_of(b, a) - int(bra)
            assert count == comb(i + j, i)
        assert sum(sequences.values()) == 2**101 - 1
    free = explore(given(False, Sameness.FREE), 2, rounds=100)
    assert free.new_per_round == [(r + 1) // 2 + 1 for r in range(101)]
    free_bra = explore(given(True, Sameness.FREE), 2, rounds=100)
    assert free_bra.new_per_round == [r // 2 + 1 for r in range(101)]


def test_attempts_are_counted_round_by_round_and_logged() -> None:
    expl = explore(given(True, Sameness.FREE), 3, rounds=4, keep_log=True)
    assert expl.attempts_per_round[0] == 0
    assert expl.attempts_per_round[1] == len(changes(expl.start)) == 5
    assert expl.obstructed_per_round[1] == 2
    assert expl.attempts_per_round == sorted(expl.attempts_per_round)
    assert len(expl.log) == expl.attempts_per_round[-1]
    tried = [s for s, r in expl.depth.items() if r < 4]
    assert len(expl.log) == sum(len(changes(s)) for s in tried)
    assert expl.attempts_per_round[-1] == sum(attempt_counts(s)[0] for s in tried)
    assert expl.obstructed_per_round[-1] == sum(attempt_counts(s)[1] for s in tried)
    first = expl.log[0]
    assert first.change == Change(Kind.ADD_TERM) and first.outcome is not None
    blocked = next(rec for rec in expl.log if rec.obstruction)
    assert [a.kind for a in blocked.answers] == [AnswerKind.REFUSE, AnswerKind.BUILD, AnswerKind.BUILD]
    beyond = [rec for rec in expl.log if rec.beyond]
    assert beyond and all(rec.change.kind is Kind.ADD_TERM for rec in beyond)


def test_one_attempt() -> None:
    s = given(False, Sameness.FREE)
    assert attempt(s, Change(Kind.ADD_TERM), 2).beyond
    ok = attempt(s, Change(Kind.ADD_TERM), 3)
    assert ok.outcome == canonical(MState.of(3, [(0, 1)])) and not ok.answers
    again = attempt(s, Change(Kind.ADD_ASSERTION, 0, 1), 3)
    assert again.outcome == canonical(MState.of(2, [(0, 1), (0, 1)])) and not again.beyond
    blocked = attempt(s, Change(Kind.ADD_ASSERTION, 1, 1), 3)
    assert blocked.obstruction == ((1, 1),) and len(blocked.answers) == 3


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_answers_reach_nothing_new(sameness: Sameness, bra: bool) -> None:
    expl = explore(given(bra, sameness), 3, rounds=6)
    check = check_answers(expl)
    assert check.failures == ()
    assert check.obstructed > 0 and check.answers_within > 0 and check.answers_beyond > 0
    assert removal_answers(expl) == 0


def test_check_answers_reports_what_is_missing() -> None:
    start = canonical(given(False, Sameness.FREE))
    hollow = Exploration(
        start=start,
        bound=3,
        rounds=3,
        depth={start: 0},
        new_per_round=[1],
        attempts_per_round=[0],
        obstructed_per_round=[0],
        frontier=[],
    )
    check = check_answers(hollow)
    assert check.failures and all("/" in f for f in check.failures)
    late = explore(start, 3, rounds=6)
    late.depth[canonical(MState.of(3, [(0, 1), (0, 2)]))] = 99
    assert any("build structure" in f for f in check_answers(late).failures)
    short = explore(start, 3, rounds=1)
    assert check_answers(short).answers_within == 2 and check_answers(short).answers_beyond == 4  # refusals within


def test_removal_answers_would_be_counted(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(given(False, Sameness.FREE), 2, rounds=3)

    def fake(state: MState, change: Change) -> tuple[Answer, ...]:
        return (Answer(AnswerKind.REMOVE_OBSTRUCTION, (), True, state),)

    monkeypatch.setattr(module, "answers", fake)
    assert removal_answers(expl) > 0


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_every_change_raises_the_round_by_one(sameness: Sameness, bra: bool) -> None:
    rounds = 5
    expl = explore(given(bra, sameness), 3, rounds)
    edges = list(performed(expl))
    assert edges
    assert all(expl.depth[out] == expl.depth[state] + 1 for state, _, out in edges)
    assert all(out.size == state.size + 1 for state, _, out in edges)
    tried = [s for s, r in expl.depth.items() if r < rounds]
    assert len(edges) == sum(attempt_counts(s)[0] - attempt_counts(s)[1] - int(s.n == 3) for s in tried)


def test_sequences_are_counted_and_the_witnesses_differ() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, rounds=6)
    seqs = count_sequences(expl)
    assert seqs[expl.start] == 1
    both = canonical(MState.of(2, [(0, 1), (1, 0)], (0, 1)))
    assert seqs[both] == 1
    twice = canonical(MState.of(2, [(0, 1), (0, 1)], (0, 1)))
    assert seqs[twice] == 1
    twice_and_back = canonical(MState.of(2, [(0, 1), (0, 1), (1, 0)], (0, 1)))
    assert seqs[twice_and_back] == 2  # `arb` then `bra`, or `bra` then `arb`
    three = canonical(MState.of(3, [(0, 1), (1, 0)], (0, 1)))
    assert seqs[three] == 2  # add the term then `bra`, or `bra` then the term
    star = canonical(MState.of(3, [(0, 1), (0, 2)], (0, 1)))
    assert seqs[star] == 1  # the term must come before `arc`
    assert all(count >= 1 for count in seqs.values())
    simple = sum(c for s, c in seqs.items() if s.simple)
    assert simple == 393  # the third derivation's total at bound 3 (all its results have round at most 6)
    free = count_sequences(explore(given(False, Sameness.FREE), 3, rounds=6))
    assert sum(free.values()) == sum(seqs.values())
    with_bra = count_sequences(explore(given(True, Sameness.ANCHORED), 3, rounds=5))
    assert sum(c for s, c in with_bra.items() if s.simple) == 66


def test_sequence_count_refuses_a_change_that_does_not_raise_the_round() -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=4)
    expl.depth[canonical(MState.of(3, [(0, 1)]))] = 3
    with pytest.raises(ValueError, match="does not raise the round by one"):
        count_sequences(expl)


def test_bound_four_anchored_eight_rounds() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 4, rounds=8)
    by_terms = {n: sum(1 for s in expl.depth if s.n == n) for n in (2, 3, 4)}
    assert by_terms[2] == sum(r + 1 for r in range(9))
    assert by_terms[3] == sum(comb(r + 4, 5) for r in range(1, 9))
    assert by_terms[4] == sum(counts_upto(Sameness.ANCHORED, False, 4, 7)[t] for t in range(8))
    assert all(cost(state, False) == r for state, r in expl.depth.items())

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourth_follows_invariants.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourth_follows_invariants.py`
- sha256: `e6b14f825a2c4d833b3ba1954d36ccad7f8fa617caa167dad11986164b2139f0`
- words: 503

```python
from __future__ import annotations

import pytest

from fourth.changes import Change, Kind, perform
from fourth.explore import explore
from fourth.follows import (
    COUNTED,
    NAMED,
    UNNAMED,
    arb_once,
    both_ways_equal,
    lifted,
    nothing_twice,
    same_multiplicity,
    something_twice,
    verdict,
    verdicts,
)
from fourth.invariants import fewest_classes, never_decreases
from fourth.state import MState, given
from second.invariants import fewest_classes as fewest_classes_support
from xry.follows import bra_asserted
from xry.state import Sameness, State


def test_lifted_statements_keep_their_name_and_wording() -> None:
    on_counted = lifted(bra_asserted)
    assert on_counted.__name__ == "bra_asserted" and on_counted.__doc__ == bra_asserted.__doc__
    assert on_counted(MState.of(2, [(0, 1), (1, 0), (1, 0)], (0, 1)))
    assert not on_counted(MState.of(2, [(0, 1), (0, 1)], (0, 1)))
    assert [s.__name__ for s in NAMED] == ["bra_asserted", "arb_asserted", "names_apart", "arb_once"]
    assert len(UNNAMED) == 11 and UNNAMED[-1].__name__ == "at_least_two_terms"
    assert [s.__name__ for s in COUNTED] == [
        "nothing_twice", "something_twice", "same_multiplicity", "both_ways_equal"
    ]  # fmt: skip


def test_counted_statements() -> None:
    once = given(False, Sameness.ANCHORED)
    twice = MState.of(2, [(0, 1), (0, 1)], (0, 1))
    mixed = MState.of(2, [(0, 1), (0, 1), (1, 0)], (0, 1))
    assert nothing_twice(once) and not nothing_twice(twice)
    assert something_twice(twice) and not something_twice(once)
    assert arb_once(once) and not arb_once(twice) and not arb_once(MState.of(2, [(0, 1)], (0, 0)))
    with pytest.raises(ValueError):
        arb_once(given(False, Sameness.FREE))
    assert same_multiplicity(once) and same_multiplicity(twice) and not same_multiplicity(mixed)
    assert same_multiplicity(MState.of(2, [])) and same_multiplicity(MState.of(2, [(0, 1), (0, 1), (1, 0), (1, 0)]))
    assert both_ways_equal(once) and both_ways_equal(twice) and not both_ways_equal(mixed)
    assert both_ways_equal(given(True, Sameness.ANCHORED))


def test_verdicts_on_an_exploration() -> None:
    for bra in (False, True):
        expl = explore(given(bra, Sameness.ANCHORED), 3, rounds=4)
        found = {v.statement: v for v in verdicts(expl)}
        for name in ("arb_asserted", "names_apart", "something_asserted", "at_least_two_terms", "no_xrx"):
            assert found[name].follows_within_bound and not found[name].independent
        assert found["bra_asserted"].follows_within_bound == bra
        for name in ("exactly_two_terms", "any_two_related", "every_term_mentioned", "nothing_twice",
                     "something_twice", "arb_once", "same_multiplicity", "both_ways_equal"):
            assert found[name].independent, name
        assert found["passes_on"].independent == (not bra)
        assert found["nothing_twice"].in_given and found["nothing_twice"].fails_round == 1
        assert found["arb_once"].in_given and found["arb_once"].fails_round == 1
        assert not found["something_twice"].in_given and found["something_twice"].holds_round == 1
    free = {v.statement: v for v in verdicts(explore(given(True, Sameness.FREE), 3, rounds=4))}
    assert "bra_asserted" not in free and "arb_once" not in free
    assert free["both_ways_never"].holds_at is None and free["nothing_twice"].independent
    one = verdict(explore(given(False, Sameness.FREE), 2, rounds=0), nothing_twice)
    assert one.follows_within_bound and one.holds_round == 0 and one.fails_round is None and one.wording


def test_fewest_classes_is_the_supports() -> None:
    for state in [
        given(False, Sameness.ANCHORED),
        MState.of(2, [(0, 1), (0, 1), (1, 0)], (0, 1)),
        MState.of(3, [(0, 1), (1, 2), (2, 0), (2, 0)], (0, 1)),
        MState.of(3, [(0, 1), (0, 1), (0, 2)]),
    ]:
        assert fewest_classes(state) == fewest_classes_support(State.of(state.n, state.pairs, state.names))
    assert fewest_classes(MState.of(3, [(0, 1), (1, 2), (2, 0), (2, 0)], (0, 1))) == 3
    assert fewest_classes(MState.of(3, [(0, 1), (0, 1), (0, 2)])) == 2
    with pytest.raises(ValueError):
        fewest_classes(MState.of(1, [(0, 0)]))


def test_never_decreases() -> None:
    s = MState.of(2, [(0, 1), (0, 1)], (0, 1))
    assert never_decreases(s, perform(s, Change(Kind.ADD_TERM)))
    assert never_decreases(s, perform(s, Change(Kind.ADD_ASSERTION, 0, 1)))
    assert never_decreases(s, perform(s, Change(Kind.ADD_ASSERTION, 1, 0)))
    assert not never_decreases(s, MState.of(2, [(0, 1)], (0, 1)))  # a multiplicity lowered
    assert not never_decreases(s, MState.of(2, [(0, 1), (0, 1), (1, 0), (1, 0)], (0, 1)))  # size up by two
    assert not never_decreases(s, MState.of(1, [], (0, 0)))  # fewer terms
    assert not never_decreases(s, s)  # size unchanged
    assert not never_decreases(s, MState.of(2, [(0, 1), (1, 0), (1, 0)], (0, 1)))  # arb lowered, size up by one

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourth_launchers.py`
- sha256: `8431bd56184b07ae9537068a4843a22b4496281d060193348420dd22867ab644`
- words: 92

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

#: A flag unique to each launcher's own command line: `--deep-bound` belongs
#: to the evidence generator, `--lean` to the axiom-report writer.
UNIQUE_FLAG = {"generate_fourth.py": "--deep-bound", "lean_report_fourth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_fourth.py", "lean_report_fourth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "fourth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourth_leanreport.py`
- sha256: `d0ff72ac447c566cf3a8fd59da77641efed4b3dc0f927e15a4ce49b57f4e6c64`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from fourth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Fourth.t' does not depend on any axioms\r\n\r\n'Seed.Fourth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Fourth").mkdir(parents=True)
    (root / "Fourth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Fourth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Fourth/Axioms.lean):\n'Seed.Fourth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Fourth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "fourth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourth_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourth_orbits.py`
- sha256: `27dd44a7ac0951ee690f33d914717f7db9cc4b2b251133c4045d6de2750b7c42`
- words: 543

```python
from __future__ import annotations

from itertools import product

import pytest

from fourth.cost import cost_free, has_two_way
from fourth.explore import explore
from fourth.orbits import count_results, count_simple, counts_upto, layer_counts, series
from fourth.orbits import _averaged
from fourth.state import MState, canonical, given
from second.orbits import count_results as count_results_third
from xry.state import Sameness


def brute(sameness: Sameness, bra: bool, n: int, total: int) -> int:
    """Results with `n` terms and total multiplicity `total`, by listing every writing."""
    if n < 2 and sameness is Sameness.ANCHORED:
        return 0
    cells = [(x, y) for x in range(n) for y in range(n) if x != y]
    seen: set[MState] = set()
    for split in product(range(total + 1), repeat=len(cells)):
        if sum(split) != total:
            continue
        mult = [0] * (n * n)
        for (x, y), k in zip(cells, split):
            mult[x * n + y] = k
        if sameness is Sameness.ANCHORED:
            state = MState(n, tuple(mult), (0, 1))
            if not state.has(0, 1) or (bra and not state.has(1, 0)):
                continue
        else:
            state = MState(n, tuple(mult))
            if not (has_two_way(state) if bra else state.m > 0):
                continue
        seen.add(canonical(state))
    return len(seen)


@pytest.mark.parametrize("sameness", list(Sameness))
@pytest.mark.parametrize("bra", [False, True])
def test_counts_agree_with_listing(sameness: Sameness, bra: bool) -> None:
    for n, upto in ((1, 3), (2, 6), (3, 4), (4, 3)):
        counted = counts_upto(sameness, bra, n, upto)
        assert counted == [brute(sameness, bra, n, t) for t in range(upto + 1)]
        assert count_results(sameness, bra, n, upto) == counted[upto]


def test_two_term_counts_in_closed_form() -> None:
    upto = 12
    assert counts_upto(Sameness.ANCHORED, False, 2, upto) == [t for t in range(upto + 1)]
    assert counts_upto(Sameness.ANCHORED, True, 2, upto) == [max(t - 1, 0) for t in range(upto + 1)]
    assert counts_upto(Sameness.FREE, False, 2, upto) == [0] + [t // 2 + 1 for t in range(1, upto + 1)]
    assert counts_upto(Sameness.FREE, True, 2, upto) == [0, 0] + [(t - 2) // 2 + 1 for t in range(2, upto + 1)]


def test_the_results_asserting_nothing_twice_are_the_third_derivations_counts() -> None:
    for sameness in Sameness:
        for bra in (False, True):
            for n in range(1, 5):
                simple = count_simple(sameness, bra, n, 14)
                assert simple[: n * (n - 1) + 1] == count_results_third(sameness, bra, n)
                assert simple[n * (n - 1) + 1 :] == [0] * (14 - n * (n - 1))
                assert all(s <= c for s, c in zip(simple, counts_upto(sameness, bra, n, 14)))
    assert count_simple(Sameness.FREE, False, 3, 2) == [0, 1, 4]


def test_layer_counts_agree_with_the_exploration() -> None:
    for sameness in Sameness:
        for bra in (False, True):
            layers = layer_counts(sameness, bra, 5)
            assert layers[0] == 1
            expl = explore(given(bra, sameness), 7, rounds=3)
            assert expl.new_per_round == layers[:4]
    assert layer_counts(Sameness.ANCHORED, False, 3) == [1, 3, 10, 33]
    assert layer_counts(Sameness.FREE, False, 2) == [1, 3, 8]


def test_series() -> None:
    assert series({}, 4) == [1, 0, 0, 0, 0]
    assert series({1: 1}, 4) == [1, 1, 1, 1, 1]
    assert series({1: 2}, 4) == [1, 2, 3, 4, 5]
    assert series({2: 1}, 5) == [1, 0, 1, 0, 1, 0]
    assert series({2: 1}, 6, both_ways_excluded=True) == [1, 0, 2, 0, 2, 0, 2]
    assert series({1: 1, 2: 1}, 4) == [1, 1, 2, 2, 3]
    with pytest.raises(ArithmeticError):
        _averaged([1], 2)


def test_free_counts_are_the_free_cost_results() -> None:
    for bra in (False, True):
        seen: set[MState] = set()
        for mult in product(range(4), repeat=4):
            state = MState(2, mult)
            if state.legal and cost_free(state, bra) is not None and state.m <= 3:
                seen.add(canonical(state))
        assert len(seen) == sum(counts_upto(Sameness.FREE, bra, 2, 3))

```

## `atlas/archive/040_genesis_ongoing/tests/test_fourth_state.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_fourth_state.py`
- sha256: `e46ff1de7d7ec650b752917f6b68a49ccb4d39adf06adcfc50c10c02cff0d5fb`
- words: 709

```python
from __future__ import annotations

from itertools import permutations

import pytest

from fourth.state import (
    GIVEN_ASSERTIONS,
    GIVEN_TERMS,
    MState,
    added,
    canonical,
    given,
    of_state,
    rewrite,
    same,
    support,
)
from xry.state import Sameness, State
from xry.state import canonical as canonical_support


def test_a_state_is_checked() -> None:
    with pytest.raises(ValueError):
        MState(-1, ())
    with pytest.raises(ValueError):
        MState(2, (0, 1, 0))
    with pytest.raises(ValueError):
        MState(2, (0, -1, 0, 0))
    with pytest.raises(ValueError):
        MState(2, (0, 1, 0, 0), (0, 2))
    with pytest.raises(ValueError):
        MState.of(2, [(0, 2)])
    assert MState(0, ()).size == 0 and MState(0, ()).most == 0


def test_multiplicities_are_counted() -> None:
    s = MState.of(3, [(0, 1), (0, 1), (1, 2)], (0, 1))
    assert s.mult == (0, 2, 0, 0, 0, 1, 0, 0, 0)
    assert s.mult_of(0, 1) == 2 and s.mult_of(1, 0) == 0
    assert s.has(0, 1) and s.has(1, 2) and not s.has(2, 1)
    assert s.pairs == ((0, 1), (1, 2)) and s.counted == ((0, 1, 2), (1, 2, 1))
    assert s.m == 3 and s.distinct == 2 and s.size == 6 and s.most == 2
    assert s.legal and not s.simple and s.loops == ()
    assert s.related(2, 1) and s.related(1, 2) and not s.related(0, 2)
    loop = MState.of(2, [(1, 1), (1, 1)])
    assert loop.loops == (1,) and not loop.legal and not loop.simple
    assert MState.of(2, [(0, 1)]).simple and MState.of(1, []).simple


def test_writing() -> None:
    s = MState.of(3, [(0, 1), (0, 1), (2, 0)], (0, 1))
    assert s.key() == "3:01:0-1*2.2-0*1"
    assert s.term_writing() == ("a", "b", "c")
    assert s.written() == "terms a b c; asserted arb(2) cra"
    assert MState.of(2, [], (0, 0)).written() == "terms a c (a and b are one term); asserted nothing"
    assert MState.of(3, [(2, 1)], (1, 0)).written() == "terms b a c; asserted cra"
    free = MState.of(2, [(1, 0)])
    assert free.key() == "2::1-0*1" and free.written() == "terms a b; asserted bra"
    assert MState.of(3, [], (1, 1)).term_writing() == ("c", "a", "d")


def test_support_and_indicator() -> None:
    s = MState.of(3, [(0, 1), (0, 1), (2, 0)], (0, 1))
    assert support(s) == State.of(3, [(0, 1), (2, 0)], (0, 1))
    assert of_state(support(s)) == MState.of(3, [(0, 1), (2, 0)], (0, 1))
    simple = MState.of(3, [(0, 1), (2, 0)])
    assert of_state(support(simple)) == simple
    assert support(of_state(State.of(2, [(0, 1), (1, 0)]))) == State.of(2, [(0, 1), (1, 0)])


def test_rewrite() -> None:
    s = MState.of(3, [(0, 1), (0, 1), (1, 2)], (0, 1))
    t = rewrite(s, (2, 0, 1))
    assert t == MState.of(3, [(2, 0), (2, 0), (0, 1)], (2, 0))
    assert rewrite(t, (1, 2, 0)) == s
    with pytest.raises(ValueError):
        rewrite(s, (0, 0, 1))
    assert rewrite(MState.of(2, [(0, 1)]), (1, 0)) == MState.of(2, [(1, 0)])


def test_canonical_is_the_least_writing_and_equal_exactly_for_same_states() -> None:
    s = MState.of(3, [(0, 1), (0, 1), (1, 2)], (0, 1))
    for p in permutations(range(3)):
        t = rewrite(s, p)
        assert canonical(t) == canonical(s) and same(s, t)
        assert canonical(t) == min((rewrite(t, q) for q in permutations(range(3))), key=lambda u: (u.names, u.mult))
    free = MState(3, s.mult)
    assert canonical(free).names is None
    assert all(canonical(rewrite(free, p)) == canonical(free) for p in permutations(range(3)))
    assert canonical(s) is canonical(s)  # cached
    assert canonical(s).names == (0, 1) and canonical(MState.of(2, [(1, 0)], (1, 0))) == MState.of(2, [(0, 1)], (0, 1))
    assert not same(s, free) and not same(s, MState.of(2, [(0, 1)], (0, 1)))
    assert not same(s, MState.of(3, [(0, 1), (1, 2)], (0, 1)))  # a multiplicity differs
    swapped = MState.of(2, [(0, 1), (0, 1), (1, 0)], (0, 1))
    assert same(swapped, MState.of(2, [(1, 0), (1, 0), (0, 1)], (1, 0)))
    assert not same(swapped, MState.of(2, [(1, 0), (1, 0), (0, 1)], (0, 1)))  # names kept: bra twice differs
    assert same(MState(2, swapped.mult), MState.of(2, [(1, 0), (1, 0), (0, 1)]))  # any rewriting


def test_canonical_agrees_with_the_support_on_simple_states() -> None:
    for n in range(1, 4):
        for mask in range(1 << (n * n)):
            state = State(n, mask, (0, 1 % n))
            simple = of_state(state)
            assert canonical_support(support(canonical(simple))) == canonical_support(state)
            assert same(simple, of_state(canonical_support(state)))
            free = State(n, mask)
            assert canonical_support(support(canonical(of_state(free)))) == canonical_support(free)


def test_what_is_given() -> None:
    assert given(False, Sameness.ANCHORED) == MState.of(2, [(0, 1)], (0, 1))
    assert given(True, Sameness.ANCHORED) == MState.of(2, [(0, 1), (1, 0)], (0, 1))
    assert given(False, Sameness.FREE) == MState.of(2, [(0, 1)])
    assert given(True, Sameness.FREE).names is None and given(True, Sameness.FREE).m == 2
    for bra in (False, True):
        g = given(bra, Sameness.ANCHORED)
        assert g.legal and g.simple and g.mult_of(0, 1) == 1 and g.mult_of(1, 0) == int(bra)
        assert added(g) == (0, int(bra))
    assert (GIVEN_TERMS, GIVEN_ASSERTIONS) == (2, 1)
    assert added(MState.of(3, [(0, 1), (0, 1), (0, 1)], (0, 1))) == (1, 2)
    assert added(MState.of(1, [], (0, 0))) == (-1, -1)

```

## `atlas/archive/040_genesis_ongoing/tests/test_gate.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_gate.py`
- sha256: `c258914acb534d5bf8ff274680567064a9d6abf0ffc810da664cd20c59756544`
- words: 437

```python
from __future__ import annotations

import json
from collections.abc import Mapping
from pathlib import Path

import pytest

from xry import gate


def write(tmp_path: Path, lines: int, branches: int, files: Mapping[str, object] | None = None) -> Path:
    report: dict[str, object] = {
        "totals": {
            "covered_lines": lines,
            "num_statements": 100,
            "covered_branches": branches,
            "num_branches": 100,
        }
    }
    if files is not None:
        report["files"] = files
    path = tmp_path / "coverage.json"
    path.write_text(json.dumps(report), encoding="utf-8")
    return path


def file_entry(missing_lines: list[int], missing_branches: list[list[int]] | None = None) -> dict[str, object]:
    """A coverage-JSON per-file record with the given misses (branches as [from, to] pairs)."""
    branches = missing_branches or []
    return {
        "summary": {"missing_lines": len(missing_lines), "missing_branches": len(branches)},
        "missing_lines": missing_lines,
        "missing_branches": branches,
    }


def test_rates() -> None:
    totals = {"covered_lines": 3, "num_statements": 4, "covered_branches": 1, "num_branches": 2}
    assert gate.rates(totals) == (75.0, 50.0)
    empty = {"covered_lines": 0, "num_statements": 0, "covered_branches": 0, "num_branches": 0}
    assert gate.rates(empty) == (0.0, 0.0)


@pytest.mark.parametrize(
    ("lines", "branches", "code"), [(95, 95, 0), (100, 94, 1), (94, 100, 1), (100, 100, 0)]
)
def test_both_rates_must_pass(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], lines: int, branches: int, code: int
) -> None:
    assert gate.main([str(write(tmp_path, lines, branches))]) == code
    assert "branch coverage" in capsys.readouterr().out


# -- the meta-gate: every evidence module is fully covered -------------------
# A dead differential-check branch in an `evidence.py` is an uncovered line;
# it slipped past the 95% floor in three successive derivations. These prove
# the gate now catches exactly that, so the injection discipline is enforced
# and not merely remembered.


def test_uncovered_evidence_names_only_evidence_modules() -> None:
    report = {
        "files": {
            "code/fifth/evidence.py": file_entry([678]),  # a dead check branch
            "code/fifth/reach.py": file_entry([1, 2, 3]),  # not an evidence module
            "code/fourth/evidence.py": file_entry([]),  # fully covered
        }
    }
    found = gate.uncovered_evidence(report)
    assert set(found) == {"code/fifth/evidence.py"}
    assert "678" in found["code/fifth/evidence.py"]


def test_uncovered_evidence_catches_a_partial_branch() -> None:
    # Line run but a branch of it never taken: 0 missing lines, 1 missing branch.
    report = {"files": {"code/sixth/evidence.py": file_entry([], [[376, 377]])}}
    found = gate.uncovered_evidence(report)
    assert set(found) == {"code/sixth/evidence.py"}
    assert "[376, 377]" in found["code/sixth/evidence.py"]


def test_uncovered_evidence_normalises_windows_paths() -> None:
    report = {"files": {"code\\fourth\\evidence.py": file_entry([723])}}
    assert set(gate.uncovered_evidence(report)) == {"code/fourth/evidence.py"}


def test_main_fails_when_an_evidence_module_is_not_fully_covered(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    files = {"code/fifth/evidence.py": file_entry([452, 678])}
    assert gate.main([str(write(tmp_path, 100, 100, files))]) == 1  # rates pass, evidence does not
    out = capsys.readouterr().out
    assert "evidence not fully covered" in out and "code/fifth/evidence.py" in out
    assert "injection test" in out


def test_main_passes_when_evidence_is_clean_though_other_files_are_not(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    files = {
        "code/fifth/evidence.py": file_entry([]),
        "code/fifth/explore.py": file_entry([10, 11]),  # a non-evidence miss does not fail this gate
    }
    assert gate.main([str(write(tmp_path, 100, 100, files))]) == 0
    assert "evidence not fully covered" not in capsys.readouterr().out


def test_main_without_a_files_section_still_reads_the_rates(tmp_path: Path) -> None:
    assert gate.main([str(write(tmp_path, 100, 100))]) == 0

```

## `atlas/archive/040_genesis_ongoing/tests/test_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_launchers.py`
- sha256: `96ac5ed0817e568b5f326a935fee7837500e53142a1120c07e5dd45d2ac14138`
- words: 53

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"


@pytest.mark.parametrize("name", ["generate.py", "lean_report.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    assert "--out" in capsys.readouterr().out

```

## `atlas/archive/040_genesis_ongoing/tests/test_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_leanreport.py`
- sha256: `308e4f76cc8b4db725ec7e2050b16d568605e3a19c2e7c31369a04c0ef848d67`
- words: 439

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from xry import leanreport

AXIOMS = "'Seed.given_distinct' does not depend on any axioms\r\n\r\n'Seed.x' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "H3V7N5QF").mkdir(parents=True)
    (root / "H3V7N5QF" / "Basic.lean").write_text(body, encoding="utf-8")
    hidden = root / ".lake" / "packages"
    hidden.mkdir(parents=True)
    (hidden / "Dep.lean").write_text("axiom choice : False\nsorry\n", encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0) -> leanreport.Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, "Build completed successfully.\n"
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "'Seed.given_distinct' does not depend on any axioms\n'Seed.x' depends" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))


def test_forbidden_words(tmp_path: Path) -> None:
    body = (
        "-- sorry, this comment is fine\n"
        "/- admit nothing,\n   axiom in a comment -/\n"
        "theorem t : True := by\n  sorry\n"
        "axiom bad : False\n"
        "  private axiom worse : False\n"
        "theorem axiomatic : True := trivial\n"
    )
    root = lean_dir(tmp_path, body)
    assert leanreport.forbidden(root) == [
        "H3V7N5QF/Basic.lean: sorry",
        "H3V7N5QF/Basic.lean: axiom",
        "H3V7N5QF/Basic.lean: private axiom",
    ]
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(root, runner())


@pytest.mark.parametrize(
    "line",
    [
        "@[simp] axiom bad : (1 : Nat) = 2",
        "noncomputable axiom bad : Nat",
        "private noncomputable axiom bad : False",
        "open Nat in axiom bad : False",
        "theorem t : False := sorryAx False false",
    ],
)
def test_forbidden_sees_attributes_modifiers_and_sorryax(tmp_path: Path, line: str) -> None:
    assert leanreport.forbidden(lean_dir(tmp_path, line + "\n"))


def test_nonstandard_axioms() -> None:
    assert leanreport.nonstandard(AXIOMS) == []
    ok = "'Seed.t' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert leanreport.nonstandard(ok) == []
    user = "'Seed.t' depends on axioms: [propext, Seed.cheat]"
    sorry = "'Seed.u' depends on axioms: [sorryAx]"
    stray = "info: downloading component 'lean'"
    assert leanreport.nonstandard("\n".join([ok, user, sorry, stray])) == [user, sorry, stray]


def run_with(build_out: str, axioms: str) -> leanreport.Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, build_out if list(cmd) == ["lake", "build"] else axioms

    return run


def test_report_refuses_sorry_and_nonstandard_axioms(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    warned = "warning: H3V7N5QF/X.lean:1:8: declaration uses `sorry`\nBuild completed successfully.\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, run_with(warned, AXIOMS))
    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, run_with("ok\n", "'Seed.u' depends on axioms: [sorryAx]\n"))


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_live_round_axiom_policy.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_live_round_axiom_policy.py`
- sha256: `a10c8864db3cc52531ba1c1ef2d2badf9454238714896f62ab4dde64171798cf`
- words: 182

```python
"""Current round report policy through real wrappers, with Lake intercepted."""

from __future__ import annotations

import importlib
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parents[1] / "code"
ROUNDS = ("twentysecond", "twentythird", "twentyfourth", "twentyfifth")
TOOLCHAIN = "+leanprover/lean4:v4.35.0"


@pytest.fixture(params=ROUNDS, ids=ROUNDS)
def round_report(request, monkeypatch):
    monkeypatch.syspath_prepend(str(CODE))
    module = importlib.import_module(f"{request.param}.leanreport")
    assert Path(module.__file__).resolve() == (CODE / request.param / "leanreport.py").resolve()
    return module


def _report_dependency(module, lean_dir: Path, axiom: str):
    (lean_dir / "Fixture.lean").write_text(
        "theorem fixture : True := by trivial\n", encoding="utf-8"
    )
    census = f"'Fixture.result' depends on axioms: [{axiom}]\n"
    calls = []

    def recorded_runner(command, cwd):
        assert Path(cwd) == lean_dir
        assert command[0] == "lake"
        calls.append(tuple(command))
        if "build" in command:
            return 0, "Build completed successfully.\n"
        assert command[-1] == module.AXIOMS_FILE
        return 0, census

    text = module.report(lean_dir, runner=recorded_runner)
    return text, calls


def test_live_round_accepts_classical_choice(round_report, tmp_path):
    text, calls = _report_dependency(round_report, tmp_path, "Classical.choice")
    assert "'Fixture.result' depends on axioms: [Classical.choice]" in text
    assert len(calls) == 2


@pytest.mark.parametrize("axiom", ("sorryAx", "Fixture.injectedAxiom"))
def test_live_round_rejects_nonstandard_axioms(round_report, tmp_path, axiom):
    with pytest.raises(RuntimeError, match="axiom") as caught:
        _report_dependency(round_report, tmp_path, axiom)
    assert axiom in str(caught.value)


def test_live_round_uses_active_toolchain(round_report, tmp_path):
    _text, calls = _report_dependency(round_report, tmp_path, "Quot.sound")
    assert calls == [
        ("lake", TOOLCHAIN, "build", round_report.AXIOMS_FILE.split("/", 1)[0]),
        ("lake", TOOLCHAIN, "env", "lean", round_report.AXIOMS_FILE),
    ]

```

## `atlas/archive/040_genesis_ongoing/tests/test_mutation_bite.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_mutation_bite.py`
- sha256: `b0c94e24d08249da47d8863a7c01b3402d54e1f93a2f4602eeace989b4004a77`
- words: 388

```python
"""The dynamic mutation-bite gate (`ci/check_mutation_bite.py`).

No hosted CI, so this test IS the gate: every disagreement field of every
derivation's check dataclass must bite under its registered mutation, and the
panel must cover every field.  The gate is injection-proven three ways: a
reconstructed vacuous check does not bite (and is reported), removing a bite
case is reported as an uncovered field, and the whole panel is green on the
repository.  A gate is proved by biting, not by being green
(`ci/OEWAS_GATES.md`).
"""

from __future__ import annotations

import sys
from contextlib import contextmanager
from pathlib import Path
from typing import Any, Iterator

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "ci"))
sys.path.insert(0, str(REPO / "code"))

import check_mutation_bite as cmb  # noqa: E402


def test_gate_is_clean() -> None:
    assert cmb.main([]) == 0


def test_every_field_is_covered_and_bites() -> None:
    for panel in cmb.panels():
        assert cmb.check_panel(panel) == [], panel.derivation


def test_panel_covers_exactly_the_disagreement_fields() -> None:
    for panel in cmb.panels():
        fields = cmb.disagreement_fields(panel.check_class)
        assert set(panel.cases) == set(fields), panel.derivation


def test_removing_a_bite_case_is_reported_as_uncovered() -> None:
    panel = next(p for p in cmb.panels() if p.derivation == "fifteenth")
    dropped = dict(panel.cases)
    del dropped["cross_relation_disagree"]
    crippled = cmb.Panel(panel.derivation, panel.check_class, panel.signals, dropped)
    problems = cmb.check_panel(crippled)
    assert any("cross_relation_disagree" in p and "uncovered" in p for p in problems)


def test_gate_catches_a_vacuous_check() -> None:
    """A vacuous cross-relation check -- comparing a result's admission record
    with a copy of itself -- does not bite under the mutation, and the panel
    reports it."""
    import fifteenth.explore as fexplore
    import fifteenth.invariants as finv
    from fifteenth.admission import Admission
    from fifteenth.explore import admission_performed, explore
    from fifteenth.invariants import AdmissionCheck
    from ninth.state import DState, empty

    def vacuous_signals() -> frozenset[str]:
        out = AdmissionCheck()
        for _state, _change, arrived, record in admission_performed(explore(empty(), 2, 4)):
            out.checked += 1
            if getattr(finv, "admission_of_reaching")(arrived) != record:  # a value vs a copy of itself
                out.cross_relation_disagree.append("x")
        return cmb._nonempty_lists(out)

    def relation_dependent() -> Any:
        def wrong(s: Any) -> Admission:
            return Admission(True) if isinstance(s, DState) and s.total_r > s.total_s else Admission(False)

        return cmb.everywhere("fifteenth", "admission_of_reaching", wrong)

    del fexplore  # loaded so patch_everywhere sees its binding
    panel = cmb.Panel("probe", AdmissionCheck, vacuous_signals, {"cross_relation_disagree": relation_dependent})
    problems = cmb.check_panel(panel)
    assert any("cross_relation_disagree" in p and "does not bite" in p for p in problems)


def test_repaired_check_bites_where_the_vacuous_one_does_not() -> None:
    fifteenth = next(p for p in cmb.panels() if p.derivation == "fifteenth")
    # the real fifteenth panel's cross-relation field bites (compares against the swap)
    problems = [p for p in cmb.check_panel(fifteenth) if "cross_relation_disagree" in p]
    assert problems == []

```

## `atlas/archive/040_genesis_ongoing/tests/test_nineteenth.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_nineteenth.py`
- sha256: `60e3c296c0b321eca75caa8583e1223d7d8f94b0cb9fefefada87e6280954d60`
- words: 602

```python
"""Identification rewrites one assertion and does not erase a term."""

from __future__ import annotations

from pathlib import Path
from typing import cast

import pytest

from nineteenth import evidence
from nineteenth.changes import between_the_two, obstructed, other_changes, partials, perform_partial
from nineteenth.evidence import audit, write_all
from nineteenth.explore import PartialExploration, explore_partial
from xry.changes import Change, Kind, changes, perform
from xry.state import Sameness, State, given


def test_one_sided_rewrite_keeps_the_terms_and_a_cooccurrence_is_a_loop() -> None:
    state = State.of(3, [(0, 2)], (0, 1))
    one_sided = [item for item in partials(state) if item.u == 0 and item.v == 1]
    assert len(one_sided) == 1
    assert one_sided[0].survivor == 1
    assert not between_the_two(one_sided[0])
    outcome = perform_partial(state, one_sided[0])
    assert outcome.n == state.n and outcome.has(1, 2) and not outcome.has(0, 2) and outcome.legal
    assert [item for item in partials(state, True) if item.u == 0 and item.v == 1] == []
    assert partials(state, True)
    both = [item for item in partials(state) if {item.u, item.v} == {0, 2}]
    assert both and all(between_the_two(item) and obstructed(state, item) for item in both)
    start = given(False, Sameness.ANCHORED)
    assert partials(start, True) == partials(start)
    assert all(obstructed(start, item) for item in partials(start))
    assert all(change.kind is not Kind.IDENTIFY for change in other_changes(start))
    assert any(change.kind is Kind.IDENTIFY for change in changes(start))
    assert perform(start, Change(Kind.IDENTIFY, 0, 1)).n == 1


def test_exploration_refuses_a_loop_and_records_a_performed_rewrite() -> None:
    start = given(False, Sameness.ANCHORED)
    with pytest.raises(ValueError, match="xrx"):
        explore_partial(State.of(1, [(0, 0)], (0, 0)), 3, 1)
    with pytest.raises(ValueError, match="bound"):
        explore_partial(start, 1, 1)
    logged = explore_partial(start, 3, 3, keep_log=True)
    assert logged.new_per_round[0] == 1
    assert logged.log
    assert any(line.startswith("obstructed ") for line in logged.log)
    assert logged.min_terms == 2


def test_the_two_readings_agree_inside_two_terms() -> None:
    clean = audit(False, Sameness.ANCHORED, 2, 2)
    assert clean.sets_differ == []
    assert clean.extra_beyond_base == []
    assert clean.term_dropped == []
    assert clean.cooccur_performed == []
    assert clean.obstruction_not_between == []
    assert clean.removal_answer_outside == []


def test_audit_records_each_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    real = explore_partial

    def plant(
        start: State, bound: int, rounds: int = 12, cooccur_only: bool = False, keep_log: bool = False
    ) -> PartialExploration:
        del keep_log
        exp = real(start, bound, rounds, cooccur_only, False)
        exp.depth = dict(exp.depth)
        if cooccur_only:
            exp.depth[State.of(2, [(1, 0)], (1, 0))] = 1
            exp.performed_partials = 1
        else:
            exp.depth[State.of(1, [], (0, 0))] = 1
            exp.depth[State.of(3, [], (0, 1))] = 1
        return exp

    monkeypatch.setattr(evidence, "explore_partial", plant)
    planted = audit(False, Sameness.ANCHORED, 2, 2)
    assert planted.sets_differ
    assert planted.extra_beyond_base
    assert planted.term_dropped
    assert planted.cooccur_performed == ["cooccur performed"]
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "obstructed", lambda _state, _partial: False)
    assert audit(False, Sameness.ANCHORED, 2, 2).obstruction_not_between
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "canonical", lambda _state: State.of(3, [], (0, 0)))
    assert audit(False, Sameness.ANCHORED, 2, 2).removal_answer_outside


def test_write_and_check(tmp_path: Path) -> None:
    summary = write_all(tmp_path, 3, 12)
    assert summary["anchored_closures_equal_for_both_bra"] is True
    assert summary["free_closures_equal_for_both_bra"] is True
    runs = {
        (row["bra"], row["sameness"]): row
        for row in cast(list[dict[str, object]], summary["runs"])
    }
    anchored = runs[(False, "anchored")]
    assert anchored["partial_results"] == 68
    assert anchored["base_results"] == 109
    assert anchored["missing"] == 41
    assert anchored["missing_names_one_term"] == 41
    assert anchored["missing_one_term_count"] == 1
    assert anchored["extra"] == 0
    assert anchored["min_terms"] == 2
    assert anchored["performed_partials"] == 384
    assert anchored["obstructed_partials"] == 392
    assert anchored["cooccur_performed"] == 0
    assert anchored["frontier"] == 64
    assert anchored["new_per_round"] == [1, 3, 9, 20, 22, 11, 2, 0]
    assert anchored["sets_differ"] == []
    free = runs[(False, "free")]
    assert free["partial_results"] == 19
    assert free["base_results"] == 20
    assert free["missing"] == 1
    assert free["missing_one_term_count"] == 1
    assert free["performed_partials"] == 96
    assert free["frontier"] == 16
    assert free["new_per_round"] == [1, 3, 5, 4, 4, 1, 1, 0]
    assert runs[(True, "anchored")]["partial_results"] == 68
    assert runs[(True, "anchored")]["new_per_round"] == [1, 3, 11, 29, 20, 4, 0]
    assert runs[(True, "free")]["partial_results"] == 19
    assert runs[(True, "free")]["new_per_round"] == [1, 2, 5, 9, 1, 1, 0]
    from nineteenth.__main__ import main

    small = tmp_path / "small"
    write_all(small, 2, 2)
    assert main(["--out", str(small), "--check", "--bound", "2", "--rounds", "2"]) == 0
    (small / "summary.json").write_text("{}\n", encoding="utf-8", newline="\n")
    assert main(["--out", str(small), "--check", "--bound", "2", "--rounds", "2"]) == 1
    assert main(["--out", str(tmp_path / "missing"), "--check"]) == 1

```

## `atlas/archive/040_genesis_ongoing/tests/test_nineteenth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_nineteenth_leanreport.py`
- sha256: `5da1b44934ed6fe8ed8d4c7faaa20f82b656695226364482eeaebda51a99c8f4`
- words: 276

```python
"""The nineteenth axiom report refuses a bad build and writes a good one."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from nineteenth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Nineteenth.t' does not depend on any axioms\r\n\r\n'Seed.Nineteenth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Nineteenth").mkdir(parents=True)
    (root / "Nineteenth" / "Partial.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        del cwd
        if list(cmd) == ["lake", "build", "Nineteenth"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Nineteenth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build Nineteenth: passed\n")
    assert "#print axioms (Nineteenth/Axioms.lean):\n'Seed.Nineteenth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Nineteenth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        del cwd
        if list(cmd) == ["lake", "build", "Nineteenth"]:
            return 0, "ok\n"
        return 0, "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "nineteenth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_ninth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_ninth_changes.py`
- sha256: `b07e4e502eaae8c96bfa16c63329cfb41288ff0a46edae7e00afa2293de98ff4`
- words: 325

```python
from __future__ import annotations

from itertools import product
from math import comb

import pytest

from eighth.changes import changes as changes_eighth
from eighth.changes import perform as perform_eighth
from ninth.changes import (
    KINDS,
    Change,
    Kind,
    attempt_counts,
    changes,
    first_changes,
    is_addition,
    is_change,
    makes_some_loop,
    perform,
)
from ninth.state import DState, empty


def test_the_changes_are_the_eighths_and_the_first_change_adds_a_term() -> None:
    assert changes is changes_eighth and perform is perform_eighth and len(KINDS) == 4
    first = first_changes()
    assert first == (Change(Kind.ADD_TERM),) and is_addition(first[0]) and is_change(first[0])
    assert perform(empty(), first[0]) == DState.of(1, [], [])
    assert attempt_counts(empty()) == (1, 1, 0, 0)
    one = DState.of(1, [], [])
    assert [c.written(one) for c in changes(one)] == ["add a term", "add ara", "add asa"]
    assert not is_addition(Change(Kind.REMOVE, "r", 0, 0)) and not is_addition(Change(Kind.IDENTIFY, "", 0, 1))
    assert Change(Kind.ADD_TERM).additions == (1, 0) and Change(Kind.ADD_ASSERTION, "s", 0, 0).additions == (0, 1)


@pytest.mark.parametrize("n", [0, 1, 2])
def test_attempt_counts_agree_with_the_list(n: int) -> None:
    for r in product(range(2), repeat=n * n):
        for s in product(range(2), repeat=n * n):
            state = DState(n, r, s)
            listed = changes(state)
            total, additions, xrx, xsx = attempt_counts(state)
            assert len(listed) == comb(n, 2) + state.distinct + 1 + 2 * n * n == total
            assert sum(1 for c in listed if is_addition(c)) == 1 + 2 * n * n == additions
            assert sum(1 for c in listed if makes_some_loop(state, c, "r")) == xrx
            assert sum(1 for c in listed if makes_some_loop(state, c, "s")) == xsx
            assert all(is_change(c) for c in listed)
            for c in listed:
                out = perform(state, c)
                assert out.n >= 1
                assert abs(out.size - state.size) == 1
                assert is_addition(c) == (out.size == state.size + 1)


def test_loops_and_identifications_act_on_both_relations() -> None:
    s = DState.of(2, [(0, 1)], [(1, 0)])
    assert makes_some_loop(s, Change(Kind.ADD_ASSERTION, "r", 0, 0), "r")
    assert makes_some_loop(s, Change(Kind.IDENTIFY, "", 0, 1), "r")
    assert makes_some_loop(s, Change(Kind.IDENTIFY, "", 0, 1), "s")
    assert not makes_some_loop(s, Change(Kind.ADD_ASSERTION, "s", 0, 1), "s")
    assert not makes_some_loop(DState.of(1, [(0, 0)], []), Change(Kind.ADD_ASSERTION, "r", 0, 0), "r")
    merged = perform(s, Change(Kind.IDENTIFY, "", 0, 1))
    assert merged == DState.of(1, [(0, 0)], [(0, 0)])

```

## `atlas/archive/040_genesis_ongoing/tests/test_ninth_cost_reach.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_ninth_cost_reach.py`
- sha256: `0fd88e9167710edc51cc4280031a630cb2dff9d49d94cf73259570889dac12cd`
- words: 403

```python
from __future__ import annotations

import pytest

from ninth.changes import Change, Kind, changes, perform
from ninth.cost import GIVEN_SIZE, cost, cost_eighth, cost_part, part_costs, raises_by_one
from ninth.explore import explore
from ninth.reach import mutual, reach_graph, reachable, reachable_by_search, reachable_eighth, reachable_in_graph, reachable_on_part
from ninth.state import DState, canonical, empty, swap


def test_the_cost_is_the_size_and_only_additions_raise_it() -> None:
    assert GIVEN_SIZE == 0 and cost(empty()) == 0 and cost(DState.of(1, [], [])) == 1
    assert cost(DState.of(2, [(0, 1), (0, 1)], [(1, 1)])) == 5
    with pytest.raises(ValueError):
        cost(DState.of(1, [], [], (0, 0)))
    s = DState.of(2, [(0, 1)], [])
    for change in changes(s):
        assert raises_by_one(s, change) == (cost(perform(s, change)) == cost(s) + 1)
    assert raises_by_one(empty(), Change(Kind.ADD_TERM))
    one = DState.of(1, [], [])
    cost_r, cost_s = part_costs(one)
    assert cost_r == cost_part(one.r_part()) == 1 and cost_s == 1
    assert cost_r + one.total_s == cost(one) == cost_s + one.total_r
    assert sum(part_costs(one)) == cost(one) + one.n


def test_the_eighth_seeds_cost_is_cited_and_differs() -> None:
    one = DState.of(1, [], [])
    assert cost_eighth(one, False) == 2 and cost_eighth(one, True) == 3 and cost(one) == 1
    ara, asa = DState.of(1, [(0, 0)], []), DState.of(1, [], [(0, 0)])
    assert cost(ara) == cost(asa) == 2 and cost_eighth(ara, False) == 1 and cost_eighth(asa, False) == 3
    arb = DState.of(2, [(0, 1)], [])
    assert cost_eighth(arb, False) == 0 and cost(arb) == 3
    with pytest.raises(ValueError):
        cost_eighth(empty(), False)
    for state in explore(empty(), 3, 5).depth:
        if state.n >= 1:
            assert cost_eighth(state, False) != cost(state)
            cr, cs = part_costs(state)
            assert cr + state.total_s == cost(state) == cs + state.total_r
            assert cr + cs == cost(state) + state.n


def test_the_criterion_a_term_decides() -> None:
    start, one, two = empty(), DState.of(1, [], []), DState.of(2, [(0, 0)], [(1, 0)])
    assert reachable(start, start) and reachable(start, one) and reachable(start, two)
    assert reachable(one, two) and reachable(two, one) and mutual(one, two)
    assert not reachable(one, start) and not reachable(two, start) and not mutual(start, one)
    assert reachable_on_part(start, one, "r") and reachable_on_part(start, one, "s")
    assert reachable_eighth(one, two) and reachable_eighth(two, one)
    assert reachable_on_part(one, two, "r") == reachable(one, two)
    with pytest.raises(ValueError):
        reachable(DState.of(1, [], [], (0, 0)), one)


def test_the_criterion_agrees_with_a_search() -> None:
    bound, rounds = 3, 5
    expl = explore(start := empty(), bound, rounds)
    wide = explore(start, bound, rounds + 2)
    graph = reach_graph(wide)
    states = sorted(expl.depth, key=lambda s: s.key())
    for s in states:
        found = reachable_in_graph(graph, s) & set(states)
        assert {t for t in states if reachable(s, t)} == found
    one = DState.of(1, [], [])
    assert reachable_by_search(one, 2, 6) >= {canonical(DState.of(2, [(0, 1)], [])), one, canonical(swap(DState.of(1, [(0, 0)], [])))}
    assert empty() not in reachable_by_search(one, 2, 6)
    assert empty() in reachable_by_search(empty(), 2, 2)

```

## `atlas/archive/040_genesis_ongoing/tests/test_ninth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_ninth_evidence.py`
- sha256: `7ec97af0ecd59955a5640d4b5fabaa6cb25c1765bd8a54583ebf88e559a0dd25`
- words: 2293

```python
from __future__ import annotations

import csv
import json
from pathlib import Path

import pytest

from eighth.orbits import count_free
from ninth import __main__ as cli
from ninth import evidence
from ninth.changes import Change, Kind
from ninth.evidence import (
    Plan,
    check_changes,
    compare_with_eighth,
    compare_with_seventh,
    eighth_ok,
    one_term_binomial,
    run_tag,
    seventh_ok,
    write_all,
    write_census,
    write_counts,
    write_given,
    write_reach,
    write_run,
)
from ninth.explore import Attempt, Exploration, attempt, count_shortest_sequences, explore, performed
from ninth.state import DState, canonical, empty

SMALL = Plan(
    bound=3,
    rounds=5,
    census_bound=4,
    census_rounds=5,
    deep_bound=3,
    deep_rounds=6,
    two_term_rounds=7,
    log_bound=2,
    log_rounds=3,
    reach_bound=3,
    reach_rounds=5,
    reach_extra=2,
    layers_upto=4,
    count_upto=3,
    count_total_upto=5,
)


def test_plan() -> None:
    assert Plan().bound == 5 and Plan().rounds == 8 and Plan().census_bound == 6 and Plan().two_term_rounds == 12
    assert Plan().runs() == ((5, 8), (3, 9), (2, 12)) and SMALL.runs() == ((3, 5), (3, 6), (2, 7))
    assert run_tag(3, 4) == "bound3_rounds4" and evidence.EIGHTH_ROUNDS_FEWER == 4


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    reach = summary["reachability"]
    census = summary["census"]
    assert isinstance(runs, dict) and isinstance(reach, dict) and isinstance(census, dict)
    assert list(runs) == ["bound3_rounds5", "bound3_rounds6", "bound2_rounds7"] and list(census) == ["bound4_rounds5"]
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["attempts_obstructed"] == 0 and run["changes_making_some_xsx_asserted"] > 0
        assert run["results_with_a_term"] == run["results"] - 1 == run["results_with_a_two_change_cycle"]
        assert run["changes_lowering_the_round"] > 0 and run["changes_keeping_the_round"] == 0
        assert set(run["changes_lowering"]) == {
            "a_multiplicity",
            "fewest_classes_r",
            "fewest_classes_s",
            "no_xrx",
            "no_xsx",
            "size",
            "terms",
            "total_r",
            "total_s",
        }
        assert run["results_that_reach_what_is_given"] == 1 and run["results_reached_from_what_is_given"] == run["results"]
        assert run["statements_holding_in_every_result"] == []
        for name in (
            "no_xrx_r",
            "no_xrx_s",
            "some_xrx_r",
            "something_asserted_s",
            "at_least_one_term_r",
            "nothing_at_all",
            "nothing_in_s",
            "unchanged_by_exchange",
        ):
            assert name in run["statements_that_do_not_follow"], (tag, name)
        assert run["frontier_entries"] == run["frontier_states"] > 0
        assert run["results_with_exact_sequence_count"] == run["results"] and run["one_term_results_follow_the_binomial"]
        assert run["one_term_results_with_more_than_one_shortest_sequence"] > 0
        seventh = run["seventh_derivation"]
        assert isinstance(seventh, dict) and seventh_ok(seventh)
        eighth = run["eighth_derivation"]
        assert isinstance(eighth, dict) and set(eighth) == {"without_bra", "with_bra"}
        for block in eighth.values():
            assert eighth_ok(block) and block["eighth_results_any_rewriting"] > 0 and block["eighth_results_names_forgotten"] > 0
    two = runs["bound2_rounds7"]
    assert two["results"] == 680 and two["two_term_rounds_equal_closed_form"] is True
    assert two["results_by_terms"] == {"0": 1, "1": 28, "2": 651}
    assert runs["bound3_rounds5"]["two_term_rounds_equal_closed_form"] is None
    main = runs["bound3_rounds5"]
    assert main["results"] == 140 and main["rounds_agreeing_with_unbounded_formula"] == [True, True, True, True]
    assert main["the_first_round_is_the_one_term_state_alone"] is True
    deep = runs["bound3_rounds6"]
    assert deep["results"] == 518 and deep["rounds_agreeing_with_unbounded_formula"] == [True, True, True, True]
    assert cli.reach_ok(reach) and reach["disagreements"] == [] and reach["seventh_criterion_disagreements"] == []
    assert reach["eighth_criterion_disagreements"] == []
    assert reach["ordered_pairs_unreachable"] == reach["results"] - 1 == reach["results_with_a_term"]
    assert reach["results_that_reach_what_is_given"] == 1
    for count in census.values():
        assert cli.census_ok(count) and count["bound_on_terms"] == 4 and count["rounds"] == 5 and count["results"] == 145
    assert cli.shared_ok(summary)
    assert summary["given"] == {"changes_on_the_empty_state": 1, "of_which_add_a_term": 1, "attempts_not_performed": 0}
    counts = summary["independent_counts"]
    assert isinstance(counts, dict) and counts["two_term_closed_form_mismatches"] == []
    assert counts["eighth_counts_by_destroyed_givens_add_up_to_these"] is True
    assert counts["product_equals_count_for_at_most_one_term"] and counts["count_exceeds_product_for_two_or_more_terms"]
    assert counts["totals_by_terms"] == [1, 21, 651, 5715]
    assert summary["attempts_in_full_log"] == 22

    names = {p.name for p in tmp_path.iterdir()}
    for run_ in ("bound3_rounds5", "bound3_rounds6", "bound2_rounds7"):
        for stem in ("results", "added", "frontier", "rounds", "follows"):
            assert f"{stem}_{run_}.csv" in names
    assert {"reach_bound3_rounds5.csv", "attempts_bound2_rounds3.jsonl", "given.json", "counts.csv", "summary.json", "MANIFEST.sha256"} <= names

    with (tmp_path / "results_bound3_rounds5.csv").open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    assert len(rows) == 140 and rows[0]["state"] == "0::|" and rows[0]["written"] == "no terms; asserted nothing"
    assert rows[0]["round_first_reached"] == "0" and rows[0]["is_a_result_of_the_eighth_seed"] == "0"
    assert rows[0]["eighth_seed_cost_without_bra"] == "" and rows[0]["reaches_what_is_given"] == "1"
    assert rows[1]["written"] == "terms a; asserted nothing" and rows[1]["round_first_reached"] == "1"
    assert rows[1]["eighth_seed_cost_without_bra"] == "2" and rows[1]["eighth_seed_cost_with_bra"] == "3"
    assert all(row["fewest_changes_by_formula"] == row["round_first_reached"] for row in rows)
    assert all(row["reaches_what_is_given"] == str(1 - int(row["has_a_term"])) for row in rows)
    assert all(row["reached_from_what_is_given"] == "1" for row in rows)
    assert all((row["fewest_classes_r"] == "") == (row["asserts_no_xrx"] == "0") for row in rows)
    assert all((row["fewest_classes_s"] == "") == (row["asserts_no_xsx"] == "0") for row in rows)
    assert all(row["shortest_sequences_exact_within_bound"] == "1" for row in rows)
    assert all(int(row["seventh_seed_cost_of_the_r_part"]) + int(row["assertions_in_s"]) == int(row["fewest_changes_by_formula"]) for row in rows)
    with (tmp_path / "attempts_bound2_rounds3.jsonl").open(encoding="utf-8") as handle:
        records = [json.loads(line) for line in handle]
    first = records[0]
    assert first["state"] == "0::|" and first["change"] == "add a term" and first["kind"] == "add a term" and first["performed"]
    assert first["outcome"] == "1::|" and first["adds"] == [1, 0] and first["changes_a_multiplicity_to"] is None
    loop = next(r for r in records if r["change"] == "add ara")
    assert loop["makes_some_xrx_asserted"] and loop["changes_a_multiplicity_to"] == 1 and loop["relation"] == "r"
    loop_s = next(r for r in records if r["change"] == "add asa")
    assert loop_s["makes_some_xsx_asserted"] and not loop_s["makes_some_xrx_asserted"] and loop_s["relation"] == "s"
    removal = next(r for r in records if r["change"].startswith("remove"))
    assert removal["changes_a_multiplicity_to"] == 0
    assert any(r["beyond_bound"] and r["outcome"] is None for r in records)
    assert all("obstruction" not in r and "answers" not in r for r in records)
    with (tmp_path / "reach_bound3_rounds5.csv").open(encoding="utf-8", newline="") as handle:
        reach_rows = list(csv.DictReader(handle))
    assert all(row["criterion_agrees_with_search"] == "1" for row in reach_rows)
    assert reach_rows[0]["has_a_term"] == "0" and reach_rows[0]["results_reaching_it"] == "1"
    with (tmp_path / "rounds_bound2_rounds7.csv").open(encoding="utf-8", newline="") as handle:
        round_rows = list(csv.DictReader(handle))
    assert [r["new_results_with_two_terms_by_closed_form"] for r in round_rows] == ["1", "1", "3", "7", "24", "65", "176", "403"]
    assert [r["new_results_without_bound_by_formula"] for r in round_rows][:5] == ["1", "1", "3", "8", "29"]
    assert round_rows[5]["new_results_without_bound_by_formula"] == ""
    with (tmp_path / "counts.csv").open(encoding="utf-8", newline="") as handle:
        count_rows = list(csv.DictReader(handle))
    assert count_rows[0] == {
        "terms": "0",
        "total_multiplicity": "0",
        "results": "1",
        "seventh seed results (one relation; the results asserting nothing with s)": "1",
        "product of the seventh seed counts": "1",
        "results whose relations agree everywhere": "1",
        "results by the two-term closed form": "",
    }
    two_one = next(r for r in count_rows if r["terms"] == "2" and r["total_multiplicity"] == "1")
    assert two_one["results"] == two_one["product of the seventh seed counts"] == two_one["results by the two-term closed form"] == "4"
    two_two = next(r for r in count_rows if r["terms"] == "2" and r["total_multiplicity"] == "2")
    assert two_two["results"] == "20" and two_two["product of the seventh seed counts"] == "16"
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given_doc["changes"] == ["add a term"] and given_doc["the_first_change_can_only_add_a_term"]
    assert given_doc["results_after_one_change"] == ["terms a; asserted nothing"]
    assert given_doc["reaches_the_one_term_state"] and not given_doc["the_one_term_state_reaches_it"]
    assert not given_doc["reaches_itself_in_two_changes"] and given_doc["cost_of_the_one_term_state"] == 1
    assert given_doc["the_eighth_seeds_beginnings_seen_from_here"]["without_bra"] == {
        "state": "terms a b; asserted arb",
        "cost_here": 3,
        "cost_under_the_eighth_seed": 0,
    }
    assert given_doc["the_one_term_state_under_the_eighth_seed"] == {"without_bra": 2, "with_bra": 3}
    assert given_doc["ara_once_under_the_eighth_seed"] == 1 and given_doc["asa_once_under_the_eighth_seed"] == 3
    assert given_doc["the_exchange_keeps_the_cost_here_and_not_under_the_eighth_seed"]
    assert given_doc["asa_is_the_exchange_of_ara"]


def test_write_run_with_zero_rounds_and_census_off(tmp_path: Path) -> None:
    run = write_run(tmp_path, 2, 0, SMALL)
    assert run["results"] == 1 and run["the_first_round_is_the_one_term_state_alone"] is None
    assert run["rounds_agreeing_with_unbounded_formula"] == [True] and run["changes_checked"] == 0
    assert not cli.run_ok(run)
    summary = write_all(
        tmp_path,
        Plan(
            bound=2,
            rounds=2,
            census_bound=0,
            deep_bound=2,
            deep_rounds=2,
            two_term_rounds=2,
            log_bound=2,
            log_rounds=1,
            reach_bound=2,
            reach_rounds=2,
            reach_extra=1,
            layers_upto=2,
            count_upto=2,
            count_total_upto=2,
        ),
    )
    assert summary["census"] == {}


def test_check_changes_reports_every_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 3, 4)
    edges = check_changes(expl)
    assert edges.checked > 0 and not edges.cost_raised_by_more_than_one and not edges.size_not_moved_by_one
    assert not edges.cost_rule_disagreements and not edges.term_lost
    assert edges.round_raised > edges.round_lowered > 0 == edges.round_kept and edges.xrx_made > 0 and edges.xsx_made > 0
    big = DState.of(1, [(0, 0)] * 5, [(0, 0)] * 5)
    monkeypatch.setattr(evidence, "perform", lambda state, change: big)
    forced = check_changes(expl)
    assert forced.cost_raised_by_more_than_one and forced.size_not_moved_by_one and forced.cost_rule_disagreements
    monkeypatch.setattr(evidence, "term_stays", lambda s, o: False)
    assert check_changes(expl).term_lost


def test_check_changes_counts_a_change_that_keeps_the_round() -> None:
    expl = explore(empty(), 3, 4)
    state, _change, out = next(iter(performed(expl)))
    expl.depth[out] = expl.depth[state]
    assert check_changes(expl).round_kept > 0


def test_one_term_binomial_can_fail() -> None:
    expl = explore(empty(), 2, 4)
    sequences = count_shortest_sequences(expl)
    assert one_term_binomial(expl, sequences)
    sequences[DState.of(1, [], [])] = 2
    assert not one_term_binomial(expl, sequences)


def test_compare_with_seventh_notices_every_difference() -> None:
    expl = explore(empty(), 3, 5)
    sequences = count_shortest_sequences(expl)
    good = compare_with_seventh(expl, sequences)
    assert seventh_ok(good) and good["results_asserting_nothing_with_s"] == good["seventh_results"]
    ara = DState.of(1, [(0, 0)], [])
    sequences[ara] += 1
    seq_off = compare_with_seventh(expl, sequences)
    assert seq_off["results_asserting_nothing_with_s_are_the_seventh_results_at_the_same_rounds"]
    assert not seq_off["same_shortest_sequence_counts_as_seventh_on_nothing_in_s"]
    assert not seventh_ok(seq_off)
    sequences[ara] -= 1
    asa = DState.of(1, [], [(0, 0)])
    sequences[asa] += 1
    s_off = compare_with_seventh(expl, sequences)
    assert not s_off["same_shortest_sequence_counts_as_seventh_on_nothing_in_r"]
    sequences[asa] -= 1
    del expl.depth[ara]
    missing = compare_with_seventh(expl, sequences)
    assert not missing["results_asserting_nothing_with_s_are_the_seventh_results_at_the_same_rounds"]
    expl = explore(empty(), 3, 5)
    sequences = count_shortest_sequences(expl)
    del expl.depth[asa]
    no_exchange = compare_with_seventh(expl, sequences)
    assert not no_exchange["every_exchange_is_a_result"] and not seventh_ok(no_exchange)
    expl = explore(empty(), 3, 5)
    sequences = count_shortest_sequences(expl)
    expl.depth[asa] = 99
    round_off = compare_with_seventh(expl, sequences)
    assert round_off["every_exchange_is_a_result"]
    assert not round_off["every_exchange_has_the_same_round_and_sequence_count"]


def test_compare_with_eighth_notices_every_difference(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 3, 6)
    good = compare_with_eighth(expl, False)
    assert eighth_ok(good) and good["eighth_rounds"] == 2 and good["results_with_a_term_of_small_size"] == 1
    with_bra = compare_with_eighth(expl, True)
    assert eighth_ok(with_bra) and with_bra["results_with_a_term_of_small_size"] == 0
    with pytest.raises(ValueError):
        compare_with_eighth(explore(empty(), 1, 3), False)
    shallow = explore(empty(), 2, 3)
    assert compare_with_eighth(shallow, True)["eighth_rounds"] == 0
    del expl.depth[canonical(DState.of(2, [(0, 1)], []))]
    bad = compare_with_eighth(expl, False)
    assert not bad["same_results_as_eighth_derivation_any_rewriting"] and not eighth_ok(bad)
    monkeypatch.setattr(evidence, "cost_eighth", lambda s, b: 0)
    worse = compare_with_eighth(explore(empty(), 3, 6), False)
    assert not worse["eighth_round_is_its_cost_formula_on_every_shared_result"] and not eighth_ok(worse)
    monkeypatch.setattr(evidence, "forget_names", lambda s: DState.of(1, [(0, 0)] * 9, []))
    off = compare_with_eighth(explore(empty(), 3, 6), False)
    assert not off["eighth_results_names_forgotten_are_results"]
    assert not off["results_with_a_term_of_small_size_are_eighth_results_names_forgotten"]
    assert not eighth_ok(off)


def test_reach_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable_in_graph", lambda graph, s: {s})
    got = write_reach(tmp_path, SMALL)
    assert not got["criterion_agrees_with_search"] and got["disagreements"] and not cli.reach_ok(got)


def test_reach_reports_a_disagreement_with_the_seventh(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable_on_part", lambda s, t, rel: False)
    got = write_reach(tmp_path, Plan(reach_bound=2, reach_rounds=3, reach_extra=1))
    assert not got["seventh_criterion_on_either_part_agrees_on_every_pair"] and got["seventh_criterion_disagreements"]
    assert not cli.reach_ok(got)


def test_reach_reports_a_disagreement_with_the_eighth(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable_eighth", lambda s, t: False)
    got = write_reach(tmp_path, Plan(reach_bound=2, reach_rounds=3, reach_extra=1))
    assert not got["eighth_criterion_agrees_on_results_with_a_term"] and got["eighth_criterion_disagreements"]
    assert not cli.reach_ok(got)


def test_counts_notice_a_wrong_closed_form_or_a_product_that_matches(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "two_term_count", lambda t: 0)
    counts = write_counts(tmp_path, SMALL)
    assert counts["two_term_closed_form_mismatches"] == [f"2/{t}" for t in range(6)]
    monkeypatch.setattr(evidence, "counts_upto_eighth", lambda s, b, n, d: [])
    assert write_counts(tmp_path, SMALL)["eighth_counts_by_destroyed_givens_add_up_to_these"] is False
    monkeypatch.setattr(evidence, "product_count", lambda n, d: count_free(n, d))
    matched = write_counts(tmp_path, SMALL)
    assert matched["product_equals_count_for_at_most_one_term"] is True
    assert matched["count_exceeds_product_for_two_or_more_terms"] is False
    monkeypatch.setattr(evidence, "product_count", lambda n, d: [0] * (d + 1))
    assert write_counts(tmp_path, SMALL)["product_equals_count_for_at_most_one_term"] is False


def test_given_notices_an_attempt_not_performed_or_another_first_change(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(evidence, "first_changes", lambda: (Change(Kind.ADD_TERM), Change(Kind.ADD_TERM)))
    given = write_given(tmp_path)
    assert given["changes_on_the_empty_state"] == 2 and given["of_which_add_a_term"] == 2
    assert not json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))["the_first_change_can_only_add_a_term"]
    def with_unperformed(start: DState, bound: int, rounds: int = 100, keep_log: bool = False) -> Exploration:
        expl = explore(start, bound, rounds, keep_log)
        expl.log.append(Attempt(empty(), Change(Kind.ADD_TERM), None, False, False, False))
        return expl

    monkeypatch.setattr(evidence, "explore", with_unperformed)
    monkeypatch.setattr(evidence, "first_changes", lambda: (Change(Kind.ADD_TERM),))
    assert write_given(tmp_path)["attempts_not_performed"] == 1


def test_write_run_records_disagreements(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "cost", lambda s: -1)
    run = write_run(tmp_path, 2, 2, SMALL)
    assert run["cost_formula_mismatches"] and not run["round_equals_cost_formula_for_every_result"]
    monkeypatch.setattr(evidence, "part_costs", lambda s: (0, 0))
    parts = write_run(tmp_path, 2, 2, SMALL)
    assert parts["cost_part_mismatches"] and parts["part_sum_mismatches"]
    monkeypatch.setattr(evidence, "two_term_round_count", lambda r: 0)
    closed = write_run(tmp_path, 2, 2, SMALL)
    assert closed["two_term_rounds_equal_closed_form"] is False and not cli.run_ok(closed)
    monkeypatch.setattr(evidence, "agreeing_within", lambda b, r: -1)
    agree = write_run(tmp_path, 2, 2, SMALL)
    assert agree["relations_agreeing_equal_closed_form"] is False
    monkeypatch.setattr(evidence, "one_term_binomial", lambda e, s: False)
    assert write_run(tmp_path, 2, 2, SMALL)["one_term_results_follow_the_binomial"] is False


def test_write_run_notices_a_doubled_frontier(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    def doubled_frontier(start: DState, bound: int, rounds: int = 100, keep_log: bool = False) -> Exploration:
        expl = explore(start, bound, rounds, keep_log)
        if expl.frontier:
            expl.frontier.append(expl.frontier[0])
        return expl

    monkeypatch.setattr(evidence, "explore", doubled_frontier)
    run = write_run(tmp_path, 2, 3, SMALL)
    assert run["frontier_entries_are_1_per_state_with_N_terms"] is False


def test_write_census_alone() -> None:
    census = write_census(3, 4)
    assert cli.census_ok(census) and census["results"] == 41 and int(str(census["results_asserting_some_xrx"])) > 0
    assert census["frontier_entries"] == census["frontier_states"] and int(str(census["results_of_the_last_round_whose_changes_await"])) > 0


def test_the_checks_fail_when_a_number_is_wrong() -> None:
    seventh: dict[str, object] = {
        "results_asserting_nothing_with_s_are_the_seventh_results_at_the_same_rounds": True,
        "results_asserting_nothing_with_r_are_the_seventh_results_at_the_same_rounds": True,
        "same_shortest_sequence_counts_as_seventh_on_nothing_in_s": True,
        "same_shortest_sequence_counts_as_seventh_on_nothing_in_r": True,
        "every_exchange_is_a_result": True,
        "every_exchange_has_the_same_round_and_sequence_count": True,
    }
    eighth: dict[str, object] = {
        "same_results_as_eighth_derivation_any_rewriting": True,
        "eighth_round_is_its_cost_formula_on_every_shared_result": True,
        "eighth_results_names_forgotten_are_results": True,
        "results_with_a_term_of_small_size_are_eighth_results_names_forgotten": True,
    }
    good: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "cost_is_the_seventh_cost_of_either_part_plus_the_other_total": True,
        "sum_of_the_part_costs_exceeds_the_cost_by_the_terms": True,
        "relations_agreeing_equal_closed_form": True,
        "rounds_agreeing_with_unbounded_formula": [True],
        "two_term_rounds_equal_closed_form": None,
        "the_first_round_is_the_one_term_state_alone": True,
        "attempts_equal_formula": True,
        "xrx_making_equal_eighth_formula": True,
        "xsx_making_equal_eighth_formula": True,
        "cost_raised_by_more_than_one": [],
        "size_not_moved_by_one": [],
        "cost_rule_disagreements": [],
        "term_lost": [],
        "changes_keeping_the_round": 0,
        "frontier_entries_are_1_per_state_with_N_terms": True,
        "results_with_a_two_change_cycle": 6,
        "results_with_a_term": 6,
        "results": 7,
        "results_with_exact_sequence_count": 7,
        "one_term_results_follow_the_binomial": True,
        "results_that_reach_what_is_given": 1,
        "results_reached_from_what_is_given": 7,
        "statements_holding_in_every_result": [],
        "seventh_derivation": seventh,
        "eighth_derivation": {"without_bra": eighth, "with_bra": eighth},
    }
    assert cli.run_ok(good)
    for key, wrong in (
        ("explored_equals_independent_count", False),
        ("rounds_agreeing_with_unbounded_formula", [True, False]),
        ("the_first_round_is_the_one_term_state_alone", False),
        ("changes_keeping_the_round", 1),
        ("results_with_a_two_change_cycle", 5),
        ("results_that_reach_what_is_given", 2),
        ("statements_holding_in_every_result", ["at_least_one_term_r"]),
        ("size_not_moved_by_one", ["x"]),
        ("cost_is_the_seventh_cost_of_either_part_plus_the_other_total", False),
        ("sum_of_the_part_costs_exceeds_the_cost_by_the_terms", False),
        ("seventh_derivation", {**seventh, "every_exchange_is_a_result": False}),
        ("eighth_derivation", {"without_bra": {**eighth, "eighth_results_names_forgotten_are_results": False}, "with_bra": eighth}),
    ):
        assert not cli.run_ok({**good, key: wrong}), key
    reach: dict[str, object] = {
        "criterion_agrees_with_search": True,
        "ordered_pairs": 4,
        "unordered_pairs_reachable_both_ways": 1,
        "results_that_reach_what_is_given": 1,
        "seventh_criterion_on_either_part_agrees_on_every_pair": True,
        "eighth_criterion_agrees_on_results_with_a_term": True,
        "ordered_pairs_of_results_with_a_term": 1,
    }
    assert cli.reach_ok(reach) and not cli.reach_ok({**reach, "results_that_reach_what_is_given": 2})
    assert not cli.reach_ok({**reach, "eighth_criterion_agrees_on_results_with_a_term": False})
    census: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "one_term_results_follow_the_binomial": True,
        "seventh_derivation": seventh,
        "eighth_derivation": {"without_bra": eighth},
    }
    assert cli.census_ok(census) and not cli.census_ok({**census, "round_equals_cost_formula_for_every_result": False})
    summary: dict[str, object] = {
        "given": {"changes_on_the_empty_state": 1, "of_which_add_a_term": 1, "attempts_not_performed": 0},
        "independent_counts": {
            "two_term_closed_form_mismatches": [],
            "eighth_counts_by_destroyed_givens_add_up_to_these": True,
            "product_equals_count_for_at_most_one_term": True,
            "count_exceeds_product_for_two_or_more_terms": True,
        },
    }
    assert cli.shared_ok(summary)
    assert not cli.shared_ok(
        {**summary, "given": {"changes_on_the_empty_state": 2, "of_which_add_a_term": 1, "attempts_not_performed": 0}}
    )
    assert not cli.shared_ok(
        {
            **summary,
            "independent_counts": {
                "two_term_closed_form_mismatches": ["2/3"],
                "eighth_counts_by_destroyed_givens_add_up_to_these": True,
                "product_equals_count_for_at_most_one_term": True,
                "count_exceeds_product_for_two_or_more_terms": True,
            },
        }
    )
    assert not cli.shared_ok(
        {
            **summary,
            "independent_counts": {
                "two_term_closed_form_mismatches": [],
                "eighth_counts_by_destroyed_givens_add_up_to_these": True,
                "product_equals_count_for_at_most_one_term": True,
                "count_exceeds_product_for_two_or_more_terms": False,
            },
        }
    )


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        "--out", str(tmp_path), "--bound", "2", "--rounds", "5", "--census-bound", "3", "--census-rounds", "4",
        "--deep-bound", "2", "--deep-rounds", "5", "--two-term-rounds", "5", "--log-bound", "2", "--log-rounds", "2",
        "--reach-bound", "2", "--reach-rounds", "3", "--reach-extra", "2", "--layers-upto", "3",
        "--count-upto", "2", "--count-total-upto", "3",
    ]  # fmt: skip
    assert cli.main(args) == 0
    out = capsys.readouterr().out
    assert "checks pass" in out and "FAIL" not in out and "census bound3_rounds4" in out
    assert cli.main([*args, "--check"]) == 0
    assert "matches a fresh regeneration" in capsys.readouterr().out
    (tmp_path / "counts.csv").write_text("changed\n", encoding="utf-8")
    assert cli.main([*args, "--check"]) == 1
    assert "DIFFERS FROM" in capsys.readouterr().out


def test_a_failing_check_is_reported(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "run_ok", lambda run: False)
    args = [
        "--out", str(tmp_path), "--bound", "2", "--rounds", "2", "--census-bound", "0", "--deep-bound", "2",
        "--deep-rounds", "2", "--two-term-rounds", "2", "--log-bound", "2", "--log-rounds", "1", "--reach-bound", "2",
        "--reach-rounds", "2", "--reach-extra", "1", "--layers-upto", "2", "--count-upto", "1", "--count-total-upto", "1",
    ]  # fmt: skip
    assert cli.main(args) == 1
    assert "FAIL" in capsys.readouterr().out


def test_attempt_record_of_each_kind() -> None:
    s = DState.of(2, [(0, 1)], [])
    rec = evidence.attempt_record(attempt(s, Change(Kind.ADD_TERM), 3), 1)
    assert rec["adds"] == [1, 0] and rec["changes_a_multiplicity_to"] is None and rec["performed"] and rec["kind"] == "add a term"
    beyond = evidence.attempt_record(attempt(s, Change(Kind.ADD_TERM), 2), 1)
    assert beyond["beyond_bound"] and beyond["outcome"] is None
    removal = evidence.attempt_record(attempt(s, Change(Kind.REMOVE, "r", 0, 1), 2), 1)
    assert removal["changes_a_multiplicity_to"] == 0 and removal["outcome"] == canonical(DState.of(2, [], [])).key()
    added = evidence.attempt_record(attempt(s, Change(Kind.ADD_ASSERTION, "s", 0, 1), 2), 1)
    assert added["changes_a_multiplicity_to"] == 1 and added["relation"] == "s"
    merge = evidence.attempt_record(attempt(s, Change(Kind.IDENTIFY, "", 0, 1), 2), 1)
    assert merge["makes_some_xrx_asserted"] and merge["changes_a_multiplicity_to"] is None
    start = evidence.attempt_record(attempt(empty(), Change(Kind.ADD_TERM), 2), 1)
    assert start["written"] == "no terms; asserted nothing" and start["outcome"] == "1::|"

```

## `atlas/archive/040_genesis_ongoing/tests/test_ninth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_ninth_explore.py`
- sha256: `d8460c949ea63ae3933585ab5815c5da8d2ea62b4f0536dee981ce601a479c61`
- words: 572

```python
from __future__ import annotations

import pytest

from ninth.changes import Change, Kind, attempt_counts, is_addition
from ninth.cost import cost
from ninth.explore import Exploration, attempt, count_shortest_sequences, cycle, explore, order, performed, sequences_exact
from ninth.orbits import layer_counts, one_term_sequences, two_term_round_count
from ninth.state import DState, canonical, empty


def test_explore_starts_from_the_empty_state_and_refuses_what_it_should() -> None:
    with pytest.raises(ValueError):
        explore(DState.of(2, [(0, 1)], [], (0, 1)), 3)
    with pytest.raises(ValueError):
        explore(DState.of(3, [], []), 2)
    with pytest.raises(ValueError):
        explore(empty(), 0)
    with pytest.raises(ValueError):
        explore(empty(), 3, rounds=-1)
    none = explore(empty(), 3, rounds=0)
    assert len(none.depth) == 1 and none.awaiting == [none.start] and none.last_new_round == 0
    one = explore(empty(), 3, rounds=1)
    assert one.new_per_round == [1, 1] and one.depth[DState.of(1, [], [])] == 1
    assert one.attempts_per_round == [0, 1] and one.xrx_per_round == [0, 0] and one.xsx_per_round == [0, 0]
    later = explore(DState.of(1, [(0, 0)], []), 2, rounds=1)
    assert len(later.depth) >= 2


def test_every_result_is_reached_at_its_size_and_the_counts_are_the_closed_forms() -> None:
    bound, rounds = 3, 6
    expl = explore(empty(), bound, rounds)
    assert all(state.names is None and canonical(state) == state for state in expl.depth)
    assert all(cost(state) == r for state, r in expl.depth.items())
    assert expl.depth[expl.start] == 0 and expl.start == empty()
    assert sum(expl.new_per_round) == len(expl.depth) == 518
    assert expl.last_new_round == rounds
    assert {s for s in expl.awaiting} == {s for s, r in expl.depth.items() if r == rounds}
    assert expl.awaiting == sorted(expl.awaiting, key=order)
    assert any(not state.legal_r for state in expl.depth) and any(not state.legal_s for state in expl.depth)
    assert expl.new_per_round[: bound + 1] == layer_counts(bound)
    assert expl.new_per_round == [1, 1, 3, 8, 28, 99, 378]
    two = explore(empty(), 2, 8)
    assert two.new_per_round == [two_term_round_count(r) for r in range(9)]
    assert all(rec.change.kind is Kind.ADD_TERM for rec in two.frontier)
    assert {leave.state for leave in two.frontier} == {s for s, r in two.depth.items() if s.n == 2 and r < 8}


def test_the_log_records_every_attempt_and_the_first_change() -> None:
    expl = explore(empty(), 2, 2, keep_log=True)
    assert expl.log[0].change == Change(Kind.ADD_TERM) and expl.log[0].outcome == DState.of(1, [], [])
    assert expl.attempts_per_round[-1] == sum(attempt_counts(s)[0] for s, r in expl.depth.items() if r < 2)
    rec = attempt(DState.of(2, [], []), Change(Kind.ADD_TERM), 2)
    assert rec.beyond and rec.outcome is None and not rec.xrx and not rec.xsx
    loop = attempt(DState.of(1, [], []), Change(Kind.ADD_ASSERTION, "r", 0, 0), 2)
    assert loop.xrx and not loop.xsx and loop.outcome == DState.of(1, [(0, 0)], [])
    loop_s = attempt(DState.of(1, [], []), Change(Kind.ADD_ASSERTION, "s", 0, 0), 2)
    assert loop_s.xsx and not loop_s.xrx


def test_shortest_sequences_are_additions_only_and_exact() -> None:
    expl = explore(empty(), 3, 5)
    sequences = count_shortest_sequences(expl)
    assert sequences[expl.start] == 1 and sequences[DState.of(1, [], [])] == 1
    ara = DState.of(1, [(0, 0)], [])
    asa = DState.of(1, [], [(0, 0)])
    both = DState.of(1, [(0, 0)], [(0, 0)])
    assert sequences[ara] == sequences[asa] == 1
    assert sequences[both] == one_term_sequences(1, 1) == 2
    assert all(sequences[s] == one_term_sequences(s.r[0], s.s[0]) for s in expl.depth if s.n == 1)
    assert all(sequences[s] >= 1 for s in expl.depth)
    assert all(sequences_exact(expl, s) for s in expl.depth)
    assert not sequences_exact(expl, DState.of(expl.bound + 1, [], []))
    for state, change, out in performed(expl):
        assert expl.depth[out] <= expl.depth[state] + 1
        assert (expl.depth[out] == expl.depth[state] + 1) == is_addition(change)
    assert all(expl.depth[s] < 5 for s, _c, _o in performed(expl))


def test_count_shortest_sequences_checks_the_rounds() -> None:
    expl = explore(empty(), 2, 3)
    expl.depth[DState.of(1, [], [])] = 3
    with pytest.raises(ValueError, match="more than one"):
        count_shortest_sequences(expl)
    expl = explore(empty(), 2, 3)
    two = canonical(DState.of(2, [], []))
    expl.depth[two] = 0
    expl.depth[DState.of(1, [], [])] = 1
    with pytest.raises(ValueError, match="no addition"):
        count_shortest_sequences(expl)


def test_cycles_and_hollow_explorations() -> None:
    assert cycle(empty()) is None
    assert cycle(DState.of(1, [], [])) is not None and cycle(DState.of(2, [(0, 0)], [])) is not None
    hollow = Exploration(
        start=empty(),
        bound=2,
        rounds=3,
        depth={empty(): 0},
        new_per_round=[1],
        attempts_per_round=[0],
        xrx_per_round=[0],
        xsx_per_round=[0],
    )
    assert hollow.awaiting == [] and hollow.last_new_round == 0

```

## `atlas/archive/040_genesis_ongoing/tests/test_ninth_follows_invariants.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_ninth_follows_invariants.py`
- sha256: `0e91f01ff044eb23cbf40a178418af354ddb480f1f8aed29c0e0a3bfc0e5ec67`
- words: 269

```python
from __future__ import annotations

from ninth.changes import changes, perform
from ninth.explore import explore
from ninth.follows import STATEMENTS, nothing_at_all, unchanged_by_exchange, verdict, verdicts
from ninth.invariants import fewest_classes, lowered, size_moves_by_one, term_stays
from ninth.state import DState, empty, swap


def test_no_statement_holds_in_every_result() -> None:
    expl = explore(empty(), 3, 5)
    found = verdicts(expl)
    assert len(found) == len(STATEMENTS) == 42
    assert all(v.independent and not v.follows_within_bound for v in found)
    by_name = {v.statement: v for v in found}
    assert by_name["nothing_at_all"].in_given and by_name["nothing_at_all"].holds_at == empty()
    assert by_name["nothing_at_all"].fails_round == 1 and by_name["nothing_at_all"].holds_round == 0
    assert not by_name["at_least_one_term_r"].in_given and by_name["at_least_one_term_r"].fails_at == empty()
    assert by_name["at_least_one_term_r"].holds_round == 1
    assert by_name["nothing_in_s"].fails_round == 2 and by_name["nothing_in_r"].fails_round == 2
    assert by_name["unchanged_by_exchange"].holds_round == 0 and by_name["unchanged_by_exchange"].fails_round == 2
    assert by_name["some_pair_in_both"].holds_round == 3
    assert by_name["no_xrx_s"].wording == "In `s`: No `xsx` is asserted."
    assert nothing_at_all(empty()) and not nothing_at_all(DState.of(1, [], []))
    assert unchanged_by_exchange(empty()) and not unchanged_by_exchange(DState.of(1, [(0, 0)], []))
    assert unchanged_by_exchange(DState.of(1, [(0, 0)], [(0, 0)])) and swap(DState.of(1, [(0, 0)], [])) == DState.of(1, [], [(0, 0)])
    single = verdict(explore(empty(), 2, 0), nothing_at_all)
    assert single.follows_within_bound and not single.independent and single.fails_at is None


def test_what_a_change_keeps_and_what_it_does_not() -> None:
    assert size_moves_by_one(empty(), DState.of(1, [], [])) and not size_moves_by_one(empty(), empty())
    assert term_stays(empty(), empty()) and term_stays(DState.of(1, [], []), DState.of(2, [], []))
    assert not term_stays(DState.of(1, [], []), empty())
    assert fewest_classes(empty().r_part()) == 0 and fewest_classes(DState.of(2, [(0, 1)], []).r_part()) == 2
    assert lowered(empty(), DState.of(1, [], [])) == ()
    two = DState.of(2, [(0, 1)], [(0, 1)])
    assert lowered(two, DState.of(1, [(0, 0)], [(0, 0)])) == ("terms", "size", "no_xrx", "no_xsx")
    assert lowered(two, DState.of(2, [], [])) == (
        "total_r",
        "total_s",
        "a_multiplicity",
        "size",
        "fewest_classes_r",
        "fewest_classes_s",
    )
    for state in explore(empty(), 3, 4).depth:
        for change in changes(state):
            out = perform(state, change)
            assert size_moves_by_one(state, out) and term_stays(state, out)

```

## `atlas/archive/040_genesis_ongoing/tests/test_ninth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_ninth_launchers.py`
- sha256: `a2a8e9d9b54a219cb160fbfe22736ebd112ecac708cf54cec800a0f440817bca`
- words: 70

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

UNIQUE_FLAG = {"generate_ninth.py": "--reach-extra", "lean_report_ninth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_ninth.py", "lean_report_ninth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "ninth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_ninth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_ninth_leanreport.py`
- sha256: `843d5164ef5af1ba099d08a0c1939539dcda809069842a69cb7d5668c3bf0b7b`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from ninth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Ninth.t' does not depend on any axioms\r\n\r\n'Seed.Ninth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Ninth").mkdir(parents=True)
    (root / "Ninth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Ninth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Ninth/Axioms.lean):\n'Seed.Ninth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Ninth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "ninth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_ninth_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_ninth_orbits.py`
- sha256: `344fddc263fc29a83cef4add4670c27cc86db619ae4213876ad1fba92146bf46`
- words: 382

```python
from __future__ import annotations

from itertools import product
from math import comb

import pytest

from ninth.explore import explore
from ninth.orbits import (
    agreeing_count,
    agreeing_within,
    count_results,
    count_results_part,
    counts_within,
    layer_counts,
    one_term_count,
    one_term_sequences,
    product_count,
    two_term_count,
    two_term_round_count,
)
from ninth.state import DState, canonical, empty


def brute(n: int, total: int) -> int:
    """Well-formed two-relation states with `n` terms and total multiplicity `total`, reduced by rewriting."""
    seen: set[DState] = set()
    slots = n * n
    for r in product(range(total + 1), repeat=slots):
        rest = total - sum(r)
        if rest < 0:
            continue
        for s in product(range(rest + 1), repeat=slots):
            if sum(s) == rest:
                seen.add(canonical(DState(n, r, s)))
    return len(seen)


@pytest.mark.parametrize(("n", "total"), [(0, 0), (0, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 1)])
def test_counts_agree_with_listing_every_writing(n: int, total: int) -> None:
    assert count_results(n, total)[total] == brute(n, total)


def test_the_empty_state_and_the_closed_forms() -> None:
    assert count_results(0, 4) == [1, 0, 0, 0, 0] and count_results(1, 4) == [1, 2, 3, 4, 5]
    assert count_results(2, 6) == [1, 4, 20, 60, 170, 396, 868] == [two_term_count(t) for t in range(7)]
    assert all(two_term_count(t) == brute(2, t) for t in range(4))
    assert two_term_count(2) == (comb(9, 7) + comb(4, 3)) // 2 == 20
    assert [two_term_round_count(r) for r in range(8)] == [1, 1, 3, 7, 24, 65, 176, 403]
    assert [one_term_count(t) for t in range(4)] == [1, 2, 3, 4]
    assert one_term_sequences(2, 3) == comb(5, 2) == 10
    assert agreeing_count(2, 0) == 1 and agreeing_count(2, 1) == 0 and agreeing_count(2, 2) == count_results_part(2, 1)[1]
    assert product_count(0, 2) == count_results(0, 2)
    assert product_count(1, 4) == count_results(1, 4)
    assert count_results(2, 2)[2] == 20 > product_count(2, 2)[2] == 16
    with pytest.raises(ValueError):
        count_results(-1, 2)
    with pytest.raises(ValueError):
        count_results(1, -1)
    with pytest.raises(ValueError):
        two_term_count(-1)
    with pytest.raises(ValueError):
        two_term_round_count(-1)
    with pytest.raises(ValueError):
        one_term_count(-1)
    with pytest.raises(ValueError):
        one_term_sequences(-1, 0)
    with pytest.raises(ValueError):
        agreeing_count(-1, 0)


def test_layer_counts_and_counts_within_certify_an_exploration() -> None:
    assert layer_counts(6) == [1, 1, 3, 8, 29, 104, 420]
    expl = explore(empty(), 3, 6)
    by_key: dict[str, int] = {}
    for s in expl.depth:
        by_key[f"{s.n}/{s.m}"] = by_key.get(f"{s.n}/{s.m}", 0) + 1
    assert by_key == counts_within(3, 6)
    assert sum(counts_within(3, 6).values()) == 518
    assert counts_within(5, 2) == {"0/0": 1, "1/0": 1, "1/1": 2, "2/0": 1}
    assert expl.new_per_round[:4] == layer_counts(3)
    two = explore(empty(), 2, 7)
    assert sum(two.new_per_round) == sum(counts_within(2, 7).values()) == sum(two_term_round_count(r) for r in range(8))
    assert agreeing_within(2, 4) == sum(agreeing_count(n, t) for n in range(3) for t in range(5 - n))

```

## `atlas/archive/040_genesis_ongoing/tests/test_ninth_state.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_ninth_state.py`
- sha256: `d15d2ddc9514447fce458b4b382a6f2452c9c6288ffbb1fa86226ed2dda232b0`
- words: 337

```python
from __future__ import annotations

import pytest

from eighth.state import DState as DStateEighth
from eighth.state import canonical as canonical_eighth
from eighth.state import identify as identify_eighth
from ninth.state import (
    RELATIONS,
    DState,
    MState,
    added,
    canonical,
    empty,
    forget_canonical_forms,
    forget_names,
    has_term,
    identify,
    name_terms,
    nothing_in,
    of_r,
    of_s,
    remove,
    rewrite,
    same,
    swap,
    written,
)


def test_the_state_is_the_eighths_without_names() -> None:
    assert DState is DStateEighth and canonical is canonical_eighth and identify is identify_eighth
    start = empty()
    assert start == DState(0, (), ()) and start.n == 0 and start.m == 0 and start.size == 0 and start.names is None
    assert canonical(start) == start and rewrite(start, ()) == start
    assert not has_term(start) and has_term(DState.of(1, [], []))
    assert added(start) == (0, 0) and added(DState.of(2, [(0, 1), (0, 1)], [(1, 1)])) == (2, 3)
    assert written(start) == "no terms; asserted nothing"
    assert written(DState.of(2, [(0, 1)], [])) == "terms a b; asserted arb"
    assert start.key() == "0::|" and start.legal_r and start.legal_s and start.simple
    assert nothing_in(start, "r") and nothing_in(start, "s") and RELATIONS == ("r", "s")


def test_the_two_readings_of_sameness_coincide_without_names() -> None:
    s = DState.of(2, [(1, 1)], [(1, 0)])
    t = DState.of(2, [(0, 0)], [(0, 1)])
    assert same(s, t) and canonical(s) == canonical(t)
    assert remove(DState.of(1, [(0, 0)], []), "r", 0, 0) == DState.of(1, [], [])
    assert identify(DState.of(2, [(0, 1)], [(1, 0), (1, 1)]), 0, 1) == DState.of(1, [(0, 0)], [(0, 0)] * 2)


def test_the_maps_to_and_from_the_eighth_and_the_exchange() -> None:
    named = DState.of(2, [(0, 1)], [(1, 0)], (0, 1))
    assert forget_names(named) == DState.of(2, [(0, 1)], [(1, 0)]) and forget_names(forget_names(named)).names is None
    assert name_terms(DState.of(2, [(0, 1)], []), 1) == DState.of(2, [(0, 1)], [], (1, 1))
    assert forget_names(name_terms(DState.of(1, [(0, 0)], []), 0)) == DState.of(1, [(0, 0)], [])
    ara = DState.of(1, [(0, 0)], [])
    asa = DState.of(1, [], [(0, 0)])
    assert swap(ara) == asa and swap(swap(ara)) == ara and same(swap(asa), ara)
    part = MState.of(2, [(0, 1)])
    assert of_r(part).nothing_in_s and of_s(part).total_r == 0 and of_s(part).s_part() == part
    assert of_s(MState(0, ())).n == 0
    with pytest.raises(ValueError):
        name_terms(named, 0)
    with pytest.raises(ValueError):
        name_terms(empty(), 0)
    with pytest.raises(ValueError):
        name_terms(DState.of(1, [], []), 1)


def test_the_cache_of_least_writings_can_be_emptied() -> None:
    canonical(DState.of(2, [(1, 1)], []))
    assert forget_canonical_forms() >= 1
    assert forget_canonical_forms() == 0

```

## `atlas/archive/040_genesis_ongoing/tests/test_oewas_gates.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_oewas_gates.py`
- sha256: `029be6cbc2895d976fd55327c72817f24bbcd654f76dc27ebc7988dff86e0457`
- words: 625

```python
"""The two OEWAS anti-skill gates (`ci/check_definitional_citations.py`,
`ci/check_vacuous_checks.py`).

The repository has no hosted CI, so these tests ARE the gates: `python -m
pytest` runs each over the tree and fails on a hit.  Each gate is also
injection-proven here -- it must FIRE on the exact defect it exists to catch
and stay quiet on the repaired form -- because a gate is proved by biting, not
by being green (`ci/OEWAS_GATES.md`).
"""

from __future__ import annotations

import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "ci"))

import check_definitional_citations as cdc  # noqa: E402
import check_vacuous_checks as cvc  # noqa: E402


# --- the gates are green on the repository -------------------------------


def test_definitional_citation_gate_is_clean() -> None:
    assert cdc.main([]) == 0


def test_vacuous_check_gate_is_clean() -> None:
    assert cvc.main([]) == 0


# --- gate 1 (vacuous self-comparison) bites and recovers ------------------

_VACUOUS = '''
def admission_performed(expl):
    for state, change, out in performed(expl):
        yield state, change, out, admission_of_reaching(out)

def check(expl):
    hits = []
    for state, change, arrived, record in admission_performed(expl):
        other = admission_of_reaching(arrived)
        if other != record:
            hits.append(1)
    return hits
'''

_REPAIRED = '''
def admission_performed(expl):
    for state, change, out in performed(expl):
        yield state, change, out, admission_of_reaching(out)

def check(expl):
    hits = []
    for state, change, arrived, record in admission_performed(expl):
        if admission_of_reaching(arrived) != admission_of_reaching(swap(arrived)):
            hits.append(1)
    return hits
'''


def test_vacuous_gate_flags_generator_routed_self_comparison() -> None:
    hits = cvc.scan_source(_VACUOUS, "probe.py")
    assert len(hits) == 1
    # both sides canonicalize to the generator-namespace expression.
    assert hits[0].canonical == "admission_of_reaching(out)"


def test_vacuous_gate_passes_the_repaired_form() -> None:
    assert cvc.scan_source(_REPAIRED, "probe.py") == []


def test_vacuous_gate_respects_the_exemption_comment() -> None:
    src = "def f(x):\n    return x != x  # vacuous-ok: NaN test\n"
    assert cvc.scan_source(src, "probe.py") == []
    assert len(cvc.scan_source("def f(x):\n    return x != x\n", "probe.py")) == 1


def test_vacuous_gate_ignores_an_independent_comparison() -> None:
    src = "def f(a, b):\n    return len(a) != len(b)\n"
    assert cvc.scan_source(src, "probe.py") == []


# --- gate 2 (definitional citation) bites and recovers --------------------


def _resolve(thms: cdc.Theorems, name: str, lib: str) -> cdc.Theorem:
    thm = thms.resolve(name, lib)
    assert thm is not None
    return thm


def _theorems(**defs: str) -> cdc.Theorems:
    """Build a Theorems index from `name -> lean source` snippets, all in one library."""
    by_lib: dict[str, dict[str, cdc.Theorem]] = {"Probe": {}}
    flat: dict[str, cdc.Theorem] = {}
    for name, src in defs.items():
        statement, proof = cdc._split_signature(src)
        thm = cdc.Theorem(name, statement, proof, "lean4/Probe/X.lean", 1)
        by_lib["Probe"][name] = thm
        flat[name] = thm
    return cdc.Theorems(by_lib, flat)


def _row(status: str, evidence: str, statement: str = "the record is not a third multiplicity") -> cdc.Row:
    return cdc.Row("paper/probe/claim_ledger.md", 1, "D1", statement, status, evidence)


def test_definitional_gate_flags_a_self_equality_citation() -> None:
    thms = _theorems(swap_keeps="theorem swap_keeps : reaching = reaching := rfl")
    row = _row("derived", "Lean `swap_keeps`")
    assert cdc.vacuous_reason(row, _resolve(thms, "swap_keeps", "Probe"), thms) is not None


def test_definitional_gate_flags_a_notion_mismatch() -> None:
    # a rfl theorem about `proj`, cited for a claim about the record notion.
    thms = _theorems(
        no_third_rel="theorem no_third_rel (s : NDSt) :\n    (s.proj false).M = s.M false :=\n  rfl"
    )
    row = cdc.Row("paper/probe/claim_ledger.md", 1, "D1", "the record is not a third multiplicity", "derived", "Lean `no_third_rel`")
    row_probe = cdc.Row(row.file.replace("probe", "twelfth"), 1, "D1", row.statement, row.status, row.evidence)
    # twelfth's record notion is "record"; the theorem never says it.
    assert cdc.vacuous_reason(row_probe, _resolve(thms, "no_third_rel", "Twelfth"), thms) is not None


def test_definitional_gate_accepts_a_disclosed_row() -> None:
    thms = _theorems(swap_keeps="theorem swap_keeps : reaching = reaching := rfl")
    disclosed = _row("chosen (by construction)", "Lean `swap_keeps` (definitional)")
    assert cdc.vacuous_reason(disclosed, _resolve(thms, "swap_keeps", "Probe"), thms) is not None
    # find_hits skips it because the row disclosed the weakness.
    hits = cdc.find_hits([], thms)  # no ledger files -> no hits regardless
    assert hits == []


def test_definitional_gate_accepts_a_substantive_reflexivity() -> None:
    # a rfl proof whose statement NAMES the notion is fair (definitional but honest).
    thms = _theorems(
        leftover_addTerm="theorem leftover_addTerm (s) :\n    leftoverOf s (s.addTerm t) = nothing :=\n  rfl"
    )
    row = cdc.Row("paper/tenth/claim_ledger.md", 1, "D3", "leftover of an addition is nothing", "derived", "Lean `leftover_addTerm`")
    assert cdc.vacuous_reason(row, _resolve(thms, "leftover_addTerm", "Tenth"), thms) is None

```

## `atlas/archive/040_genesis_ongoing/tests/test_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_orbits.py`
- sha256: `613527f2aeb24d9eb7ebc1828994ba184dfa97a8587855b8d5436a094ca86997`
- words: 497

```python
from __future__ import annotations

from math import factorial

import pytest

from xry.cost import has_two_way
from xry.orbits import (
    NAMED_KINDS,
    _averaged,
    class_size,
    count_free,
    count_named,
    count_one_way,
    count_states,
    expand,
    layer_counts,
    pair_cycles,
    partitions,
)
from xry.state import Sameness, State, canonical


def test_partitions_and_class_sizes() -> None:
    assert [len(list(partitions(n))) for n in range(7)] == [1, 1, 2, 3, 5, 7, 11]
    assert list(partitions(3)) == [(3,), (2, 1), (1, 1, 1)]
    for n in range(1, 7):
        assert sum(class_size(p) for p in partitions(n)) == factorial(n)
    assert class_size((2, 2, 1)) == 15


def test_pair_cycles_cover_every_pair() -> None:
    for n in range(1, 7):
        for parts in partitions(n):
            both = pair_cycles(parts, False)
            assert sum(length * count for length, count in both.items()) == n * (n - 1)
    assert pair_cycles((2,), True) == {}  # the one pair is turned around
    assert pair_cycles((3,), True) == {3: 1}
    assert pair_cycles((2, 1), True) == {2: 1}


def test_expand() -> None:
    assert expand({}, 1, 3) == [1, 0, 0, 0]
    assert expand({1: 2}, 1, 3) == [1, 2, 1, 0]
    assert expand({2: 2}, 2, 5) == [1, 0, 4, 0, 4, 0]
    assert expand({1: 3, 2: 1}, 1, 2) == [1, 3, 4]
    assert expand({1: 0}, 1, 1) == [1, 0]


def test_totals() -> None:
    assert [sum(count_free(n)) for n in range(1, 6)] == [1, 3, 16, 218, 9608]
    assert [sum(count_one_way(n)) for n in range(1, 6)] == [1, 2, 7, 42, 582]
    assert [sum(count_states(Sameness.ANCHORED, n)) for n in range(1, 5)] == [1, 8, 100, 2864]
    assert count_states(Sameness.FREE, 3) == count_free(3) == [1, 1, 4, 4, 4, 1, 1]
    assert count_free(4, degree=3) == count_free(4)[:4]
    with pytest.raises(ArithmeticError):
        _averaged([1], 2)


def brute(n: int, named: bool) -> dict[tuple[str, int], int]:
    """Count states by listing every writing and keeping the least ones."""
    out: dict[tuple[str, int], int] = {}
    placements: list[tuple[int, int] | None] = [None]
    if named:
        placements = [(a, b) for a in range(n) for b in range(n)]
    for mask in range(1 << (n * n)):
        for names in placements:
            state = State(n, mask, names)
            if not state.legal or canonical(state) != state:
                continue
            if names is None:
                kind = "one way" if not has_two_way(state) else "some both ways"
            elif names[0] == names[1]:
                kind = NAMED_KINDS[0]
            else:
                ab, ba = state.has(*names), state.has(names[1], names[0])
                kind = NAMED_KINDS[1 + ab + 2 * ba]
            out[kind, state.m] = out.get((kind, state.m), 0) + 1
    return out


@pytest.mark.parametrize("n", [1, 2, 3])
def test_counts_agree_with_listing(n: int) -> None:
    free = brute(n, named=False)
    one_way = count_one_way(n)
    every = count_free(n)
    for m in range(n * (n - 1) + 1):
        assert free.get(("one way", m), 0) == one_way[m]
        assert free.get(("some both ways", m), 0) == every[m] - one_way[m]
    named = brute(n, named=True)
    counted = count_named(n)
    for kind in NAMED_KINDS:
        for m in range(n * (n - 1) + 1):
            assert named.get((kind, m), 0) == counted[kind][m]


def test_layer_counts_start_with_what_is_given() -> None:
    assert layer_counts(Sameness.FREE, False, 3) == [1, 3, 7, 11]
    assert layer_counts(Sameness.FREE, True, 3) == [1, 2, 5, 14]
    assert layer_counts(Sameness.ANCHORED, False, 3) == [1, 3, 9, 24]
    assert layer_counts(Sameness.ANCHORED, True, 3) == [1, 3, 8, 24]
    assert layer_counts(Sameness.FREE, False, 0) == [1]

```

## `atlas/archive/040_genesis_ongoing/tests/test_prose_watchlist.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_prose_watchlist.py`
- sha256: `7ccbb1611941da9728b1e7381004c9876bb7cfd611e665b61e48f214eadcd94e`
- words: 952

```python
"""The prose watchlist census (``ci/check_prose_watchlist.py``).

The repository has no hosted CI, so this test IS the gate: `python -m pytest`
runs the census over the tracked tree and fails if an outside-theory term
appears anywhere its pin does not already record it. These tests use NEUTRAL
probe words only; the real watched terms live as digests in
``ci/prose_watchlist.json`` and must not be written here as prose, which is the
whole point of storing them as digests.
"""

from __future__ import annotations

import hashlib
import subprocess
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "ci"))

import check_prose_watchlist as cpw  # noqa: E402


def _watched(*terms: str) -> dict[str, str]:
    return {cpw.digest(t): "probe" for t in terms}


# -- normalization, tokenization, stemming ------------------------------


def test_normalize_strips_case_and_combining_marks() -> None:
    assert cpw.normalize("AepFel") == "aepfel"
    assert cpw.normalize("Zopf") == "zopf"
    assert cpw.normalize(cpw.normalize("Eclair")) == cpw.normalize("Eclair")


def test_digest_is_sha256_of_normalized_form() -> None:
    want = hashlib.sha256(b"zopf").hexdigest()
    assert cpw.digest("ZOPF") == want and cpw.digest("zopf") == want


def test_tokens_skip_identifiers_and_split_on_hyphen() -> None:
    # snake_case and digit-bearing names are single \w runs (no \b inside),
    # so they yield nothing; a hyphen is a separator; camelCase lowercases.
    assert cpw.tokens("alpha_beta gammaDelta eps-iota k9x") == [
        "gammadelta",
        "eps",
        "iota",
    ]


def test_stems_offer_singular_forms() -> None:
    assert cpw.stems("zzboxes") == ["zzboxes", "zzbox", "zzboxe"]
    assert cpw.stems("zzprobes") == ["zzprobes", "zzprobe"]
    assert cpw.stems("zzprobe") == ["zzprobe"]
    assert cpw.stems("abs") == ["abs"]


def test_es_strip_does_not_reach_a_three_letter_stem_through_a_vowel() -> None:
    # a word like "zopes" must not be es-stripped to a watched "zop".
    assert cpw.scan_text("zopes zope", _watched("zop")) == []
    assert len(cpw.scan_text("zops zop", _watched("zop"))) == 2


# -- scanning, census, comparison ---------------------------------------


def test_scan_finds_unigrams_and_bigrams_whole_word() -> None:
    watched = _watched("zzalpha", "zz beta")
    hits = cpw.scan_text("a zzalpha here\nzzalphas and zz beta too", watched)
    surfaces = sorted(h.surface for h in hits)
    assert surfaces == ["zz beta", "zzalpha", "zzalphas"]
    # a watched word inside an identifier is not split, so it does not hit.
    assert cpw.scan_text("x_zzalpha_y zzalpha9", watched) == []


def test_census_counts_per_file_per_digest() -> None:
    hits = {"a.md": cpw.scan_text("zzalpha zzalpha", _watched("zzalpha"))}
    census = cpw.census_of(hits)
    assert list(census["a.md"].values()) == [2]


def test_compare_fails_in_both_directions() -> None:
    d = cpw.digest("zzalpha")
    assert cpw.compare({"a.md": {d: 1}}, {"a.md": {d: 2}})[0].startswith("FAIL: NEW HIT")
    assert cpw.compare({"a.md": {d: 2}}, {"a.md": {d: 1}})[0].startswith("FAIL: STALE PIN")
    assert cpw.compare({"a.md": {d: 1}}, {"a.md": {d: 1}}) == []


def test_probe_reports_watched_status() -> None:
    watched = _watched("zzalpha")
    assert "WATCHED" in cpw.probe(["zzalpha"], watched)[0]
    assert "not watched" in cpw.probe(["zzbeta"], watched)[0]


def test_in_scope_counts_prompts_and_excludes_the_json() -> None:
    # since the author's ruling of 2026-09-25 the prompt/ tree is counted.
    assert cpw.in_scope("prompt/second/seed_prompt.md")
    assert cpw.in_scope("prompt/third/prompt.md")
    assert not cpw.in_scope(cpw.WATCHLIST_REL)
    assert cpw.in_scope("paper/second/paper.md")


def test_a_watched_word_in_a_prompt_is_counted(tmp_path: Path) -> None:
    # injection for the scope change: the same probe word is found in a prompt.
    rel = "prompt/probe/prompt.md"
    (tmp_path / "prompt" / "probe").mkdir(parents=True)
    (tmp_path / rel).write_text("line one\nuses zebrafinch here\n", encoding="utf-8")
    hits = cpw.scan_repo(tmp_path, _watched("zebrafinch"), files=[rel])
    assert [h.line for h in hits[rel]] == [2]


def _git(repo: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=repo, check=True, capture_output=True)


def _sparse_repo(tmp_path: Path) -> Path:
    """A two-file repository with `kept/a.md` present and `gone/b.md` marked
    skip-worktree and absent, as a sparse checkout leaves it."""
    repo = tmp_path / "r"
    (repo / "kept").mkdir(parents=True)
    (repo / "gone").mkdir()
    (repo / "kept" / "a.md").write_text("zebrafinch\n", encoding="utf-8")
    (repo / "gone" / "b.md").write_text("zebrafinch zebrafinch\n", encoding="utf-8")
    _git(repo, "init", "-q")
    _git(repo, "add", "-A")
    _git(repo, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "t")
    _git(repo, "update-index", "--skip-worktree", "gone/b.md")
    (repo / "gone" / "b.md").unlink()
    return repo


def test_a_sparse_checkout_sets_aside_the_pins_it_does_not_hold(tmp_path: Path) -> None:
    repo = _sparse_repo(tmp_path)
    assert cpw.sparse_files(repo) == {"gone/b.md"}
    d = cpw.digest("zebrafinch")
    data: dict[str, object] = {
        "watched": {d: "probe"},
        "baseline": {"kept/a.md": {d: 1}, "gone/b.md": {d: 2}},
    }
    code, messages, _ = cpw.run(repo, data)
    assert code == 0, messages
    assert "1 pinned files lie outside this checkout" in messages[0]
    # a new hit in the part that is held still fails.
    (repo / "kept" / "a.md").write_text("zebrafinch zebrafinch\n", encoding="utf-8")
    code, messages, _ = cpw.run(repo, data)
    assert code == 1 and "NEW HIT: kept/a.md" in messages[0]


def test_regen_refuses_in_a_sparse_checkout(tmp_path: Path) -> None:
    repo = _sparse_repo(tmp_path)
    path = repo / "w.json"
    data: dict[str, object] = {"watched": {cpw.digest("zebrafinch"): "probe"}, "baseline": {}}
    out = cpw.regen(repo, path, data)
    assert out[0].startswith("regen: refused")
    assert not path.exists()


def test_load_rejects_malformed_watchlist(tmp_path: Path) -> None:
    bad = tmp_path / "w.json"
    bad.write_text('{"watched": {}, "baseline": {}}', encoding="utf-8")
    with pytest.raises(ValueError):
        cpw.load(bad)
    bad.write_text('{"watched": {"nothex": "t"}, "baseline": {}}', encoding="utf-8")
    with pytest.raises(ValueError):
        cpw.load(bad)


# -- the gate itself: the tracked tree obeys the pin --------------------


def test_the_tracked_tree_matches_its_pin() -> None:
    data = cpw.load(REPO / cpw.WATCHLIST_REL)
    code, messages, _ = cpw.run(REPO, data)
    assert code == 0, "\n".join(messages)


def test_an_outside_term_outside_its_pin_is_caught() -> None:
    # the gate must fail when a watched term appears where the pin has none.
    data = cpw.load(REPO / cpw.WATCHLIST_REL)
    watched = data["watched"]
    assert isinstance(watched, dict)
    some_digest = next(iter(watched))
    forged = {"paper/second/change_log.md": [cpw.Hit(1, "probe", some_digest)]}
    failures = cpw.compare(
        data["baseline"],  # type: ignore[arg-type]
        cpw.census_of(forged),
        forged,
    )
    assert any("NEW HIT" in f and "change_log.md" in f for f in failures)


def _repo_with(tmp_path: Path, files: dict[str, str]) -> Path:
    repo = tmp_path / "s"
    for rel, text in files.items():
        (repo / rel).parent.mkdir(parents=True, exist_ok=True)
        (repo / rel).write_text(text, encoding="utf-8")
    _git(repo, "init", "-q")
    _git(repo, "add", "-A")
    _git(repo, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "t")
    return repo


def test_a_snapshot_without_the_review_area_sets_its_pins_aside(tmp_path: Path) -> None:
    # a snapshot clone holds no file under meta/: those pins are not read.
    repo = _repo_with(tmp_path, {"kept/a.md": "zebrafinch\n"})
    assert cpw.omitted_prefixes(cpw.tracked_files(repo)) == ("meta/",)
    d = cpw.digest("zebrafinch")
    data: dict[str, object] = {
        "watched": {d: "probe"},
        "baseline": {"kept/a.md": {d: 1}, "meta/x.md": {d: 3}},
    }
    code, messages, _ = cpw.run(repo, data)
    assert code == 0, messages
    assert "1 pinned files lie outside this checkout" in messages[0]
    assert cpw.regen(repo, repo / "w.json", data)[0].startswith("regen: refused")


def test_a_pin_under_a_partly_tracked_review_area_is_still_checked(tmp_path: Path) -> None:
    # injection: with meta/ present, a pinned meta file that is gone still fails.
    repo = _repo_with(tmp_path, {"meta/y.md": "plain\n"})
    assert cpw.omitted_prefixes(cpw.tracked_files(repo)) == ()
    d = cpw.digest("zebrafinch")
    data: dict[str, object] = {"watched": {d: "probe"}, "baseline": {"meta/x.md": {d: 3}}}
    code, messages, _ = cpw.run(repo, data)
    assert code == 1 and "STALE PIN: meta/x.md" in messages[0]

```

## `atlas/archive/040_genesis_ongoing/tests/test_second_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_second_changes.py`
- sha256: `45d5e8a5541a59f915a1097fa6b36f5ce1dddda3a61862a77aeb77586237d3ca`
- words: 474

```python
from __future__ import annotations

from collections.abc import Iterator

import pytest

from second.changes import (
    KINDS,
    REMOVAL_IMPOSSIBLE,
    answers,
    changes,
    is_build_of,
    is_change,
    obstruction,
    perform,
)
from xry.changes import AnswerKind, Change, Kind
from xry.changes import changes as changes_first
from xry.state import Sameness, State, given


def legal_states(upto: int) -> Iterator[State]:
    """Every legal state with 1..upto terms, in every writing, names on 0 and 1 % n."""
    for n in range(1, upto + 1):
        for mask in range(1 << (n * n)):
            state = State(n, mask, (0, 1 % n))
            if state.legal:
                yield state


def test_three_kinds_in_the_seeds_order() -> None:
    assert KINDS == (Kind.IDENTIFY, Kind.ADD_TERM, Kind.ADD_ASSERTION)
    assert not is_change(Change(Kind.REMOVE, 0, 1))
    assert all(is_change(Change(kind, 0, 1)) for kind in KINDS)
    assert "un-asserts" in REMOVAL_IMPOSSIBLE


def test_changes_are_the_first_derivations_without_removals() -> None:
    seen = 0
    for state in legal_states(3):
        listed = changes(state)
        assert listed == tuple(c for c in changes_first(state) if c.kind is not Kind.REMOVE)
        kinds = [c.kind for c in listed]
        assert kinds == sorted(kinds, key=list(Kind).index)
        assert [sum(c.additions) for c in listed] == sorted(sum(c.additions) for c in listed)
        assert all(is_change(c) for c in listed)
        seen += 1
    assert seen == 1 + 4 + 64
    s = State.of(3, [(0, 1), (1, 2)])
    assert len(changes(s)) == 3 + 1 + (9 - 2)


def test_perform_refuses_a_removal() -> None:
    s = given(False, Sameness.FREE)
    with pytest.raises(ValueError):
        perform(s, Change(Kind.REMOVE, 0, 1))
    assert perform(s, Change(Kind.ADD_TERM)) == State.of(3, [(0, 1)])
    assert perform(s, Change(Kind.ADD_ASSERTION, 1, 0)) == given(True, Sameness.FREE)
    assert perform(s, Change(Kind.IDENTIFY, 0, 1)) == State.of(1, [(0, 0)])


def test_obstructed_exactly_when_some_xrx_would_be_asserted() -> None:
    seen = 0
    for state in legal_states(3):
        for change in changes(state):
            blocked = bool(obstruction(state, change))
            assert blocked == (not perform(state, change).legal)
            if change.kind is Kind.ADD_TERM:
                assert not blocked
            if change.kind is Kind.ADD_ASSERTION:
                assert blocked == (change.x == change.y)
            if change.kind is Kind.IDENTIFY:
                assert blocked == state.related(change.x, change.y)
            seen += blocked
    assert seen > 0


def test_answers_to_an_obstructed_identification() -> None:
    s = State.of(3, [(0, 1), (1, 0), (1, 2)], (0, 1))
    change = Change(Kind.IDENTIFY, 0, 1)
    got = answers(s, change)
    assert [a.kind for a in got] == [AnswerKind.REFUSE, AnswerKind.BUILD]
    refuse, build = got
    assert refuse.result == s and refuse.performed == 0 and not refuse.completes
    assert build.result == s and build.performed == 0 and not build.completes
    assert is_build_of(build.result, s, change)


def test_answers_to_adding_xrx() -> None:
    s = given(False, Sameness.ANCHORED)
    change = Change(Kind.ADD_ASSERTION, 0, 0)
    got = answers(s, change)
    assert [a.kind for a in got] == [AnswerKind.REFUSE, AnswerKind.BUILD, AnswerKind.BUILD]
    assert all(a.result.legal for a in got)
    for build in got[1:]:
        assert build.performed == 2 and not build.completes
        assert [c.kind for c in build.further] == [Kind.ADD_TERM, Kind.ADD_ASSERTION]
        assert is_build_of(build.result, s, change)
    assert got[1].result.pairs == ((0, 1), (0, 2))
    assert got[2].result.pairs == ((0, 1), (2, 0))


def test_only_an_obstructed_change_of_the_seed_is_answered() -> None:
    s = given(False, Sameness.ANCHORED)
    with pytest.raises(ValueError):
        answers(s, Change(Kind.ADD_TERM))
    with pytest.raises(ValueError):
        answers(s, Change(Kind.REMOVE, 0, 1))


def test_no_answer_removes_the_obstruction() -> None:
    for state in legal_states(3):
        for change in changes(state):
            if obstruction(state, change):
                assert all(a.kind is not AnswerKind.REMOVE_OBSTRUCTION for a in answers(state, change))

```

## `atlas/archive/040_genesis_ongoing/tests/test_second_cost.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_second_cost.py`
- sha256: `3e67c73fbc1c429db1b66dd1b80fa683c0728cea815c2dda6dc74abdacc98cb5`
- words: 644

```python
from __future__ import annotations

import pytest

from second.cost import (
    contains_given,
    cost,
    cost_anchored,
    cost_free,
    cost_free_by_placement,
    given_size,
    has_two_way,
)
from xry.state import Sameness, State, given


def test_what_is_given_costs_nothing() -> None:
    for sameness in Sameness:
        for bra in (False, True):
            assert cost(given(bra, sameness), bra) == 0
    assert given_size(False) == 3 and given_size(True) == 4


def test_contains_given() -> None:
    with pytest.raises(ValueError):
        contains_given(State.of(2, [(0, 1)]), False)
    arb = State.of(2, [(0, 1)], (0, 1))
    bra = State.of(2, [(1, 0)], (0, 1))
    none = State.of(2, [], (0, 1))
    both = State.of(2, [(0, 1), (1, 0)], (0, 1))
    one = State.of(1, [], (0, 0))
    assert [contains_given(s, False) for s in (arb, bra, none, both, one)] == [
        True, False, False, True, False,
    ]  # fmt: skip
    assert [contains_given(s, True) for s in (arb, bra, none, both, one)] == [
        False, False, False, True, False,
    ]  # fmt: skip


def test_cost_is_the_size_difference_or_unreachable() -> None:
    star = State.of(3, [(0, 1), (0, 2)], (0, 1))
    assert cost_anchored(star, False) == 2 and cost_anchored(star, True) is None
    both = State.of(2, [(0, 1), (1, 0)], (0, 1))
    assert cost_anchored(both, False) == 1 and cost_anchored(both, True) == 0
    assert cost_anchored(State.of(1, [], (0, 0)), False) is None
    assert cost_anchored(State.of(2, [(1, 0)], (0, 1)), False) is None
    assert cost_anchored(State.of(4, [(0, 1)], (0, 1)), False) == 2


def test_free_cost_cases() -> None:
    assert cost_free(State.of(1, []), False) is None
    assert cost_free(State.of(3, []), False) is None
    path = State.of(3, [(0, 1), (1, 2)])
    assert cost_free(path, False) == 2 and cost_free(path, True) is None
    both = State.of(2, [(0, 1), (1, 0)])
    assert cost_free(both, False) == 1 and cost_free(both, True) == 0
    assert cost_free_by_placement(State.of(2, []), False) is None


def test_free_cost_is_the_best_placement_of_the_names() -> None:
    for n in (1, 2, 3):
        for mask in range(1 << (n * n)):
            state = State(n, mask)
            if not state.legal:
                continue
            for bra in (False, True):
                assert cost_free(state, bra) == cost_free_by_placement(state, bra)


def test_illegal_states_are_unreachable() -> None:
    """A state asserting some `xrx` is never a result, so every cost is `None`.

    Without the legality guard the reachability tests ("contains what is given"
    / "has an assertion") admit self-loops and give a finite, even negative,
    size difference; the two FREE formulas then need not agree either.
    """
    loop = State(1, 1)  # `ara` only: a self-loop, illegal
    assert not loop.legal
    assert cost_free(loop, False) is None and cost_free(loop, True) is None
    assert cost_free_by_placement(loop, False) is None
    assert cost(loop, False) is None
    mixed = State(2, 3)  # `arb` and the self-loop `ara`: illegal, yet contains `arb`
    assert not mixed.legal
    for bra in (False, True):
        assert cost_free(mixed, bra) is None
        assert cost_free(mixed, bra) == cost_free_by_placement(mixed, bra)
    named = State(2, 3, (0, 1))  # the same with names: illegal, so `None`, not 1
    assert cost_anchored(named, False) is None and cost(named, False) is None


def _is_result(state: State, bra: bool) -> bool:
    """Whether `state` is reachable from what is given, stated independently of
    the cost functions: a result is legal and, with names, contains what is
    given; without names, asserts something (with `bra`, a pair both ways)."""
    if not state.legal:
        return False
    if state.names is not None:
        return contains_given(state, bra)
    return has_two_way(state) if bra else state.m > 0


def test_cost_is_none_exactly_off_the_result_set() -> None:
    """Property: over every state -- legal and illegal, both name readings, up
    to a small bound -- `cost` is `None` exactly when the state is not a result,
    and otherwise the non-negative size difference. This exercises the illegal
    states that `check_free_cost` skips, so the legality guard cannot silently
    regress."""
    checked = illegal = 0
    for bra in (False, True):
        for n in range(1, 4):
            for mask in range(1 << (n * n)):
                for names in (None, (0, 0), (0, 1 % n)):
                    state = State(n, mask, names)
                    illegal += not state.legal
                    got = cost(state, bra)
                    if _is_result(state, bra):
                        assert got == state.n + state.m - given_size(bra)
                        assert got is not None and got >= 0
                    else:
                        assert got is None
                    checked += 1
    assert checked > 0 and illegal > 0

```

## `atlas/archive/040_genesis_ongoing/tests/test_second_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_second_evidence.py`
- sha256: `645e566457ea8c2675c1f18eef2351841f90ea7a8c92138ff03b2df5a262bd58`
- words: 1105

```python
from __future__ import annotations

import csv
import json
from pathlib import Path

import pytest

from second import __main__ as cli
from second import evidence
from second.changes import REMOVAL_IMPOSSIBLE
from second.evidence import (
    Plan,
    check_classes,
    check_free_cost,
    write_all,
    write_census,
    write_given,
    write_reach,
    write_run,
)
from second.explore import explore
from xry.state import Sameness, State, given

SMALL = Plan(
    free_bound=3,
    anchored_bound=3,
    census_bound=4,
    log_bound=2,
    reach_bound=3,
    rounds=14,
    layers_upto=4,
    count_upto=3,
)


def test_plan() -> None:
    assert Plan().bound(Sameness.FREE) == 5 and Plan().bound(Sameness.ANCHORED) == 4
    assert Plan().census_bound == 5 and Plan().reach_bound == 3


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    reach = summary["reachability"]
    census = summary["anchored_census"]
    assert isinstance(runs, dict) and isinstance(reach, dict) and isinstance(census, dict)
    assert len(runs) == 4 and len(reach) == 4 and len(census) == 2
    for tag, run in runs.items():
        assert cli.run_ok(run)
        assert run["frontier_entries"] == run["frontier_states"] * 7
        assert run["frontier_attempts"] == run["frontier_states"] * 4
        assert run["answers_removing_the_obstruction"] == 0
        assert run["fewest_classes_checked_on"] > 0
        assert run["results_that_reach_what_is_given"] > 1
        for name in ("no_xrx", "at_least_two_terms", "something_asserted"):
            assert name in run["statements_holding_in_every_result"]
        assert cli.reach_ok(reach[tag])
        assert reach[tag]["unordered_pairs_reachable_both_ways"] > 0
    for count in census.values():
        assert cli.census_ok(count) and count["bound_on_terms"] == 4
    assert census["anchored/without_bra"]["results"] == 2 + 32 + 1056
    anchored = runs["anchored/without_bra"]
    assert "arb_asserted" in anchored["statements_holding_in_every_result"]
    assert "bra_asserted" in anchored["statements_that_do_not_follow"]
    assert "bra_asserted" in runs["anchored/with_bra"]["statements_holding_in_every_result"]
    assert summary["given"] == {"states_on_given_terms": 2, "listed_builds_that_are_not_builds": 0}
    assert summary["free_cost_closed_form_mismatches"] == []
    assert summary["independent_counts"] == {
        "free/without_bra": [0, 2, 15],
        "free/with_bra": [0, 1, 9],
        "anchored/without_bra": [0, 2, 32],
        "anchored/with_bra": [0, 1, 16],
    }

    names = {p.name for p in tmp_path.iterdir()}
    for tag in ("free_without_bra", "free_with_bra", "anchored_without_bra", "anchored_with_bra"):
        for stem in ("results", "added", "frontier", "rounds", "follows", "reach_bound3"):
            assert f"{stem}_{tag}.csv" in names
        assert f"attempts_bound2_{tag}.jsonl" in names
    assert {"given.json", "counts.csv", "summary.json", "MANIFEST.sha256"} <= names

    with (tmp_path / "rounds_free_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        rounds = list(csv.DictReader(handle))
    assert len(rounds) == SMALL.rounds + 1
    assert [row["new_results_within_bound"] for row in rounds[:3]] == ["1", "2", "4"]
    assert [row["new_results_by_additions_alone"] for row in rounds[:3]] == ["1", "2", "4"]
    assert rounds[2]["new_results_without_bound_by_formula"] == "5"
    assert rounds[5]["new_results_without_bound_by_formula"] == ""

    with (tmp_path / "frontier_anchored_with_bra.csv").open(encoding="utf-8", newline="") as handle:
        frontier = list(csv.DictReader(handle))
    assert len(frontier) == 16
    assert {(r["leaves_by_the_change"], r["leaves_by_a_build"]) for r in frontier} == {("1", "6")}

    with (tmp_path / "results_anchored_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        results = list(csv.DictReader(handle))
    assert len(results) == 2 + 32
    assert all(r["round_first_reached"] == r["fewest_changes_by_formula"] for r in results)
    assert {r["reaches_what_is_given"] for r in results} == {"0", "1"}
    assert results[0]["fewest_classes"] == "2" and min(int(r["terms_added_to_given"]) for r in results) == 0

    doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    root = doc["anchored/without_bra"]
    assert root["state"] == "terms a b; asserted arb"
    assert [a["change"] for a in root["attempts"]] == [
        "identify a and b", "add a term", "add ara", "add bra", "add brb",
    ]  # fmt: skip
    first = root["attempts"][0]
    assert first["obstruction"] == ["arb"] and first["remove_the_obstruction"] == REMOVAL_IMPOSSIBLE
    assert [a["answer"] for a in first["answers"]] == ["refused", "build structure"]
    assert root["attempts"][1]["remove_the_obstruction"] is None
    add_ara = next(a for a in root["attempts"] if a["change"] == "add ara")
    assert add_ara["answers"][1]["further"] == ["add a term", "add arc"]
    assert root["builds_with_one_added_term"]["add ara"]["one_term_builds"] == 6
    assert root["reaches_the_other_beginning"] and not root["reaches_the_one_term_state"]
    assert not doc["anchored/with_bra"]["reaches_the_other_beginning"]
    assert doc["free/without_bra"]["reaches_the_other_beginning"]
    assert not doc["free/with_bra"]["reaches_the_other_beginning"]

    log = (tmp_path / "attempts_bound2_free_with_bra.jsonl").read_text(encoding="utf-8")
    lines = [json.loads(line) for line in log.splitlines()]
    assert all(line["round"] >= 1 for line in lines)
    assert all(
        (line["remove_the_obstruction"] == REMOVAL_IMPOSSIBLE) == bool(line["obstruction"])
        for line in lines
    )

    with (tmp_path / "reach_bound3_anchored_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        pairs = list(csv.DictReader(handle))
    assert len(pairs) == 34 * 34
    start = next(p for p in pairs if p["from"] == p["to"] == "2:01:0-1")
    assert start["reachable"] == "1" and start["carrying_map"] == "0 1"


def test_evidence_is_regenerable(tmp_path: Path) -> None:
    write_all(tmp_path / "one", SMALL)
    write_all(tmp_path / "two", SMALL)
    one = (tmp_path / "one" / "MANIFEST.sha256").read_text(encoding="utf-8")
    assert one == (tmp_path / "two" / "MANIFEST.sha256").read_text(encoding="utf-8")
    assert b"\r" not in (tmp_path / "one" / "summary.json").read_bytes()


def test_free_cost_check_counts_every_state_once() -> None:
    assert check_free_cost(3) == (2 * (1 + 3 + 16), [])


def test_free_cost_check_reports_a_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "cost_free", lambda state, bra: -1)
    checked, mismatches = check_free_cost(2)
    assert checked == 2 * (1 + 3) and len(mismatches) == checked
    assert mismatches[0].startswith("without_bra/")


def test_a_listed_build_that_is_not_a_build_is_counted(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(evidence, "is_build_of", lambda build, state, change: False)
    assert write_given(tmp_path)["listed_builds_that_are_not_builds"] == 72


def test_check_classes_reports_a_drop(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=14)
    checked, lowered = check_classes(expl)
    assert checked > 0 and lowered == []
    monkeypatch.setattr(evidence, "fewest_classes", lambda state: -state.m)
    _, lowered = check_classes(expl)
    assert lowered and " / add " in lowered[0]


def test_reach_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable_by_search", lambda s, bound: set())
    got = write_reach(tmp_path, Sameness.FREE, False, SMALL)
    assert not got["carrying_map_agrees_with_search"] and got["disagreements"]
    stray = State.of(1, [])
    monkeypatch.setattr(evidence, "reachable_by_search", lambda s, bound: {stray})
    got = write_reach(tmp_path, Sameness.FREE, False, SMALL)
    assert "not a result" in str(got["disagreements"])


def test_fewer_rounds_than_the_bound_needs(tmp_path: Path) -> None:
    few = Plan(free_bound=4, anchored_bound=3, census_bound=0, log_bound=2, rounds=1, layers_upto=4, count_upto=2)
    run = write_run(tmp_path, Sameness.FREE, False, few)
    assert run["rounds_agreeing_with_unbounded_formula"] == [True, True]


def test_census_can_be_turned_off(tmp_path: Path) -> None:
    plan = Plan(free_bound=2, anchored_bound=2, census_bound=0, log_bound=2, reach_bound=2, rounds=3, layers_upto=2, count_upto=2)
    assert write_all(tmp_path, plan)["anchored_census"] == {}
    count = write_census(Sameness.ANCHORED, True, 3, 10)
    assert count["results"] == 1 + 16 and count["frontier_states"] == 16 and count["frontier_entries"] == 16 * 7


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        "--out", str(tmp_path), "--free-bound", "3", "--anchored-bound", "3", "--census-bound", "4",
        "--log-bound", "2", "--reach-bound", "3", "--rounds", "14", "--layers-upto", "4", "--count-upto", "3",
    ]  # fmt: skip
    assert cli.main(args) == 0
    out = capsys.readouterr().out
    assert out.count("checks pass") == 4 + 2 + 1 and "FAIL" not in out
    assert "census at bound 4: 1090 results" in out
    assert cli.main([*args, "--check"]) == 0
    assert "matches a fresh regeneration" in capsys.readouterr().out
    (tmp_path / "counts.csv").write_text("edited\n", encoding="utf-8")
    assert cli.main([*args, "--check"]) == 1
    out = capsys.readouterr().out
    assert "differs: counts.csv" in out and "DIFFERS FROM a fresh regeneration" in out


def test_an_empty_comparison_does_not_pass() -> None:
    run: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "rounds_agreeing_with_unbounded_formula": [],
        "additions_alone_reach_the_same_results_in_the_same_rounds": True,
        "additions_never_negative": True,
        "answers_reaching_something_new": [],
        "answers_removing_the_obstruction": 0,
        "fewest_classes_lowered_by": [],
        "frontier_entries_are_1_plus_2N_per_state_with_N_terms": True,
    }
    assert not cli.run_ok(run)
    run["rounds_agreeing_with_unbounded_formula"] = [True]
    assert cli.run_ok(run)
    assert not cli.reach_ok({"carrying_map_agrees_with_search": True, "ordered_pairs": 0})
    assert cli.reach_ok({"carrying_map_agrees_with_search": True, "ordered_pairs": 1})
    assert not cli.census_ok(
        {"explored_equals_independent_count": True, "round_equals_cost_formula_for_every_result": False}
    )


def test_command_line_fails_when_a_check_fails(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    bad: dict[str, object] = {
        "results": 1,
        "explored_equals_independent_count": False,
        "round_equals_cost_formula_for_every_result": True,
        "rounds_agreeing_with_unbounded_formula": [True],
        "additions_alone_reach_the_same_results_in_the_same_rounds": True,
        "additions_never_negative": True,
        "answers_reaching_something_new": [],
        "answers_removing_the_obstruction": 0,
        "fewest_classes_lowered_by": [],
        "frontier_entries_are_1_plus_2N_per_state_with_N_terms": True,
    }
    reach = {"free/without_bra": {"carrying_map_agrees_with_search": True, "ordered_pairs": 1}}
    census: dict[str, object] = {
        "anchored/without_bra": {
            "bound_on_terms": 4,
            "results": 1,
            "explored_equals_independent_count": False,
            "round_equals_cost_formula_for_every_result": True,
        }
    }
    shared: dict[str, object] = {
        "given": {"listed_builds_that_are_not_builds": 0},
        "free_cost_closed_form_mismatches": [],
    }
    monkeypatch.setattr(
        cli,
        "write_all",
        lambda out, plan: {
            "runs": {"free/without_bra": bad},
            "reachability": reach,
            "anchored_census": census,
            **shared,
        },
    )
    assert cli.main(["--out", str(tmp_path)]) == 1
    out = capsys.readouterr().out
    assert "free/without_bra: 1 results, checks FAIL" in out
    assert "census at bound 4: 1 results, checks FAIL" in out
    bad["explored_equals_independent_count"] = True
    census.clear()
    shared["free_cost_closed_form_mismatches"] = ["x"]
    assert cli.main(["--out", str(tmp_path)]) == 1
    assert "given and free cost: checks FAIL" in capsys.readouterr().out

```

## `atlas/archive/040_genesis_ongoing/tests/test_second_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_second_explore.py`
- sha256: `8737f98677d4201d483237fdcb9dacb6451f004310c8159c1ecd68fcb2f9b5cd`
- words: 641

```python
from __future__ import annotations

import pytest

from second import explore as module
from second.changes import Answer, AnswerKind, Change, Kind, changes
from second.cost import contains_given, cost
from second.explore import (
    Exploration,
    attempt,
    check_answers,
    explore,
    removal_answers,
    rigid,
)
from second.orbits import count_results, layer_counts
from xry.state import Sameness, State, canonical, given

COMBOS = [(s, bra) for s in Sameness for bra in (False, True)]


def test_explore_needs_a_legal_start_within_the_bound() -> None:
    with pytest.raises(ValueError):
        explore(State.of(1, [(0, 0)]), 3)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 1)


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_everything_within_the_bound_is_reached_at_its_cost(sameness: Sameness, bra: bool) -> None:
    bound = 3
    expl = explore(given(bra, sameness), bound, rounds=30)
    for n in range(1, bound + 1):
        explored = [0] * (n * (n - 1) + 1)
        for state in expl.depth:
            if state.n == n:
                explored[state.m] += 1
        assert explored == count_results(sameness, bra, n)
    assert all(state.legal and canonical(state) == state for state in expl.depth)
    assert all(cost(state, bra) == r for state, r in expl.depth.items())
    if sameness is Sameness.ANCHORED:
        assert all(contains_given(state, bra) for state in expl.depth)
    assert all(state.n >= 2 and state.m >= 1 for state in expl.depth)
    assert expl.depth[expl.start] == 0
    assert sum(expl.new_per_round) == len(expl.depth)
    assert expl.new_per_round[expl.last_new_round] > 0
    assert not any(expl.new_per_round[expl.last_new_round + 1 :])


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_early_rounds_agree_with_the_count_without_bound(sameness: Sameness, bra: bool) -> None:
    bound = 4 if sameness is Sameness.FREE else 3
    expl = explore(given(bra, sameness), bound, rounds=bound)
    exact = layer_counts(sameness, bra, bound)
    assert expl.new_per_round[: bound - 1] == exact[: bound - 1]
    assert expl.new_per_round[bound - 1] < exact[bound - 1]


def test_the_frontier_is_exactly_the_attempts_that_leave_the_bound() -> None:
    bound = 3
    expl = explore(given(False, Sameness.ANCHORED), bound, rounds=30)
    full = [s for s in expl.depth if s.n == bound]
    assert {leave.state for leave in expl.frontier} == set(full)
    assert len(expl.frontier) == len(full) * (1 + 2 * bound)
    by_change = [leave for leave in expl.frontier if leave.by == "the change"]
    assert all(leave.change.kind is Kind.ADD_TERM for leave in by_change)
    assert len(by_change) == len(full)


def test_attempts_are_counted_round_by_round_and_logged() -> None:
    expl = explore(given(True, Sameness.FREE), 3, rounds=20, keep_log=True)
    assert expl.attempts_per_round[0] == 0
    assert expl.attempts_per_round[1] == len(changes(expl.start)) == 4
    assert expl.obstructed_per_round[1] == 3
    assert expl.attempts_per_round == sorted(expl.attempts_per_round)
    assert len(expl.log) == expl.attempts_per_round[-1]
    assert len(expl.log) == sum(len(changes(s)) for s in expl.depth)
    first = expl.log[0]
    assert first.change == Change(Kind.IDENTIFY, 0, 1) and first.outcome is None
    assert [a.kind for a in first.answers] == [AnswerKind.REFUSE, AnswerKind.BUILD]
    beyond = [rec for rec in expl.log if rec.beyond]
    assert beyond and all(rec.change.kind is Kind.ADD_TERM for rec in beyond)


def test_one_attempt() -> None:
    s = given(False, Sameness.FREE)
    assert attempt(s, Change(Kind.ADD_TERM), 2).beyond
    ok = attempt(s, Change(Kind.ADD_TERM), 3)
    assert ok.outcome == canonical(State.of(3, [(0, 1)])) and not ok.answers
    blocked = attempt(s, Change(Kind.ADD_ASSERTION, 1, 1), 3)
    assert blocked.obstruction == ((1, 1),) and len(blocked.answers) == 3
    assert len(attempt(s, Change(Kind.IDENTIFY, 0, 1), 3).answers) == 2


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_answers_reach_nothing_new(sameness: Sameness, bra: bool) -> None:
    expl = explore(given(bra, sameness), 3, rounds=30)
    check = check_answers(expl)
    assert check.failures == ()
    assert check.obstructed > 0 and check.answers_within > 0 and check.answers_beyond > 0
    assert removal_answers(expl) == 0


def test_check_answers_reports_what_is_missing() -> None:
    start = canonical(given(False, Sameness.FREE))
    hollow = Exploration(
        start=start,
        bound=3,
        rounds=0,
        depth={start: 0},
        new_per_round=[1],
        attempts_per_round=[0],
        obstructed_per_round=[0],
        frontier=[],
    )
    check = check_answers(hollow)
    assert check.failures and all("/" in f for f in check.failures)
    late = explore(start, 3, rounds=30)
    late.depth[canonical(State.of(3, [(0, 1), (0, 2)]))] = 99
    assert any("build structure" in f for f in check_answers(late).failures)


def test_removal_answers_would_be_counted(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(given(False, Sameness.FREE), 2, rounds=5)

    def fake(state: State, change: Change) -> tuple[Answer, ...]:
        return (Answer(AnswerKind.REMOVE_OBSTRUCTION, (), True, state),)

    monkeypatch.setattr(module, "answers", fake)
    assert removal_answers(expl) > 0


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_additions_alone_reach_the_same_results_in_the_same_rounds(
    sameness: Sameness, bra: bool
) -> None:
    every = explore(given(bra, sameness), 3, rounds=30)
    alone = explore(given(bra, sameness), 3, rounds=30, additions_only=True)
    assert alone.depth == every.depth
    assert alone.attempts_per_round[-1] < every.attempts_per_round[-1]
    assert not alone.log


def test_bound_four_anchored() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 4)
    assert len(expl.depth) == 2 + 32 + 1056
    assert expl.last_new_round == 13
    assert all(cost(state, False) == r for state, r in expl.depth.items())


def test_rigid_is_inherited() -> None:
    assert rigid(given(False, Sameness.FREE)) and not rigid(State.of(3, [(0, 1)]))

```

## `atlas/archive/040_genesis_ongoing/tests/test_second_follows.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_second_follows.py`
- sha256: `2f5dbdf09cd1ede777687974e4511eb0b92812c3f9c62ee372136f698c4d2390`
- words: 155

```python
from __future__ import annotations

from second.explore import explore
from second.follows import at_least_two_terms, verdicts
from xry.state import Sameness, State, given


def test_at_least_two_terms() -> None:
    assert at_least_two_terms(State.of(2, [])) and not at_least_two_terms(State.of(1, []))


def test_what_is_given_survives_under_the_second_seed() -> None:
    for bra in (False, True):
        expl = explore(given(bra, Sameness.ANCHORED), 3, rounds=30)
        found = {v.statement: v for v in verdicts(expl)}
        for name in ("arb_asserted", "names_apart", "something_asserted", "at_least_two_terms", "no_xrx"):
            assert found[name].follows_within_bound and not found[name].independent
        assert found["bra_asserted"].follows_within_bound == bra
        assert found["bra_asserted"].in_given == bra
        for name in ("exactly_two_terms", "any_two_related", "every_term_mentioned"):
            assert found[name].independent
        # With `bra` asserted, passing on would force `ara`; it holds in no result.
        assert found["passes_on"].independent == (not bra)
        assert (found["passes_on"].holds_at is None) == bra
        assert found["at_least_two_terms"].wording == "There are at least two terms."


def test_free_explorations_skip_the_statements_that_need_names() -> None:
    expl = explore(given(True, Sameness.FREE), 3, rounds=30)
    found = {v.statement: v for v in verdicts(expl)}
    assert "bra_asserted" not in found and "passes_on" in found
    assert found["at_least_two_terms"].follows_within_bound
    assert found["something_asserted"].follows_within_bound
    assert found["both_ways_never"].fails_round == 0 and found["both_ways_never"].holds_at is None

```

## `atlas/archive/040_genesis_ongoing/tests/test_second_invariants.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_second_invariants.py`
- sha256: `2922598bd54acd1e6d94c0a8d96326fe0f415279c1277dd7ea7575d7ce03f88f`
- words: 164

```python
from __future__ import annotations

import pytest

from second.changes import changes, obstruction, perform
from second.explore import explore
from second.invariants import fewest_classes
from xry.state import Sameness, State, canonical, given


def test_fewest_classes() -> None:
    assert fewest_classes(State(0, 0)) == 0
    assert fewest_classes(State.of(1, [])) == 1
    assert fewest_classes(State.of(3, [])) == 1
    assert fewest_classes(State.of(2, [(0, 1)])) == 2
    assert fewest_classes(State.of(2, [(0, 1), (1, 0)])) == 2
    assert fewest_classes(State.of(3, [(0, 1), (1, 2)])) == 2
    assert fewest_classes(State.of(3, [(0, 1), (1, 2), (2, 0)])) == 3
    assert fewest_classes(State.of(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) == 4
    assert fewest_classes(State.of(4, [(0, 1), (1, 2), (2, 3), (3, 0)])) == 2
    with pytest.raises(ValueError):
        fewest_classes(State.of(1, [(0, 0)]))


def test_never_decreases_along_a_change_and_can_rise() -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=30)
    rose = 0
    for state in expl.depth:
        before = fewest_classes(state)
        for change in changes(state):
            if obstruction(state, change):
                continue
            out = perform(state, change)
            if out.n > 3:
                continue
            after = fewest_classes(canonical(out))
            assert after >= before
            rose += after > before
    assert rose > 0

```

## `atlas/archive/040_genesis_ongoing/tests/test_second_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_second_launchers.py`
- sha256: `042015aea250fda6394e7fb510b132107cd7cf47d3fa89706a4f3f4110829a55`
- words: 108

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

#: A flag unique to each launcher's own command line: `--census-bound` belongs
#: to the evidence generator, `--lean` to the axiom-report writer.  Asserting it
#: catches a launcher wired to the other's `main` (which `--out` alone cannot,
#: since both print it).
UNIQUE_FLAG = {"generate_second.py": "--census-bound", "lean_report_second.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_second.py", "lean_report_second.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_second_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_second_leanreport.py`
- sha256: `d4defcb8fa43c4ec2176b557f809b94eea84392a5e583f5592d7189308d91732`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from second import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Second.t' does not depend on any axioms\r\n\r\n'Seed.Second.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Second").mkdir(parents=True)
    (root / "Second" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Second/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Second/Axioms.lean):\n'Seed.Second.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Second/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "second"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_second_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_second_orbits.py`
- sha256: `3635f7e399bf6791c4772bcb55489cc0d7ad40bbcfed7df0e695d3a77b08ea29`
- words: 312

```python
from __future__ import annotations

import pytest

from second.cost import contains_given
from second.explore import explore
from second.orbits import count_results, layer_counts
from xry.cost import has_two_way
from xry.state import Sameness, State, canonical, given

COMBOS = [(s, bra) for s in Sameness for bra in (False, True)]


def brute(sameness: Sameness, bra: bool, n: int) -> list[int]:
    """Count results by listing every writing and keeping the least ones."""
    out = [0] * (n * (n - 1) + 1)
    placements: list[tuple[int, int] | None] = [None]
    if sameness is Sameness.ANCHORED:
        placements = [(a, b) for a in range(n) for b in range(n)]
    for mask in range(1 << (n * n)):
        for names in placements:
            state = State(n, mask, names)
            if not state.legal or canonical(state) != state:
                continue
            if names is None:
                keep = has_two_way(state) if bra else state.m > 0
            else:
                keep = contains_given(state, bra)
            out[state.m] += keep
    return out


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
@pytest.mark.parametrize("n", [1, 2, 3])
def test_counts_agree_with_listing(sameness: Sameness, bra: bool, n: int) -> None:
    assert count_results(sameness, bra, n) == brute(sameness, bra, n)


def test_totals() -> None:
    assert [sum(count_results(Sameness.ANCHORED, False, n)) for n in range(1, 5)] == [0, 2, 32, 1056]
    assert [sum(count_results(Sameness.ANCHORED, True, n)) for n in range(1, 5)] == [0, 1, 16, 528]
    assert [sum(count_results(Sameness.FREE, False, n)) for n in range(1, 6)] == [0, 2, 15, 217, 9607]
    assert [sum(count_results(Sameness.FREE, True, n)) for n in range(1, 6)] == [0, 1, 9, 176, 9026]
    assert count_results(Sameness.FREE, False, 4, degree=2) == count_results(Sameness.FREE, False, 4)[:3]
    assert count_results(Sameness.ANCHORED, True, 3, degree=2) == [0, 0, 1]


def test_layer_counts_start_with_what_is_given() -> None:
    assert layer_counts(Sameness.ANCHORED, False, 2) == [1, 2, 6]
    assert layer_counts(Sameness.FREE, False, 2) == [1, 2, 5]
    assert layer_counts(Sameness.ANCHORED, True, 1) == [1, 1]
    assert layer_counts(Sameness.FREE, True, 0) == [1]


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_layer_counts_agree_with_an_exploration(sameness: Sameness, bra: bool) -> None:
    bound = 4
    expl = explore(given(bra, sameness), bound, rounds=bound)
    assert layer_counts(sameness, bra, bound - 2) == expl.new_per_round[: bound - 1]

```

## `atlas/archive/040_genesis_ongoing/tests/test_second_reach.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_second_reach.py`
- sha256: `bc292d2ebc07ed2b69e9f407bb9077c999085f46ec2126820fd162b15c8a60a9`
- words: 403

```python
from __future__ import annotations

import pytest

from second.explore import explore
from second.reach import carries, carrying_map, reachable, reachable_by_search
from xry.state import Sameness, State, canonical, given

ARB = given(False, Sameness.ANCHORED)
BOTH = given(True, Sameness.ANCHORED)


def test_carries() -> None:
    star = State.of(3, [(0, 1), (0, 2)], (0, 1))
    assert carries((0, 1), ARB, star)
    assert not carries((0,), ARB, star)  # wrong length
    assert not carries((0, 3), ARB, star)  # not a term
    assert not carries((0, 2), ARB, star)  # names not carried
    assert not carries((1, 0), ARB, star)  # arb not carried
    assert not carries((0, 1), ARB, State.of(3, [(0, 1), (0, 2)]))  # names on one side only
    assert carries((1, 0), given(False, Sameness.FREE), State.of(2, [(1, 0)]))


def test_carrying_map_needs_names_on_both_sides_or_neither() -> None:
    with pytest.raises(ValueError):
        carrying_map(given(False, Sameness.FREE), ARB)


def test_carrying_map_examples() -> None:
    assert carrying_map(ARB, State.of(3, [(0, 1)], (0, 1))) == (0, 1)
    assert carrying_map(ARB, BOTH) == (0, 1)
    assert carrying_map(BOTH, ARB) is None
    assert carrying_map(ARB, State.of(1, [], (0, 0))) is None
    assert carrying_map(State.of(1, [], (0, 0)), ARB) is None
    three = State.of(3, [(0, 1), (1, 2), (2, 0)], (0, 1))
    six = State.of(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], (0, 1))
    four = State.of(4, [(0, 1), (1, 2), (2, 3), (3, 0)], (0, 1))
    assert carrying_map(six, three) == (0, 1, 2, 0, 1, 2)
    assert carrying_map(three, six) is None
    assert carrying_map(four, three) is None and carrying_map(three, four) is None
    free = State.of(3, [(0, 1), (1, 2)])
    assert carrying_map(free, State.of(2, [(0, 1), (1, 0)])) == (0, 1, 0)
    assert carrying_map(free, State.of(2, [(0, 1)])) is None


def test_what_is_given_can_be_left_and_returned_to() -> None:
    star = State.of(3, [(0, 1), (0, 2)], (0, 1))
    assert reachable(ARB, star) and reachable(star, ARB)
    assert reachable(ARB, BOTH) and not reachable(BOTH, ARB)
    square = State.of(4, [(0, 1), (1, 0), (0, 3), (3, 0), (2, 1), (1, 2), (2, 3), (3, 2)], (0, 1))
    assert reachable(BOTH, square) and reachable(square, BOTH)


def test_search_stays_within_the_bound() -> None:
    assert reachable_by_search(ARB, 2) == {ARB, BOTH}
    assert reachable_by_search(BOTH, 2) == {BOTH}
    assert len(reachable_by_search(ARB, 3)) == 2 + 32


@pytest.mark.parametrize(("sameness", "bra"), [(Sameness.FREE, False), (Sameness.ANCHORED, True)])
def test_carrying_maps_agree_with_the_search(sameness: Sameness, bra: bool) -> None:
    bound = 3
    results = set(explore(given(bra, sameness), bound, rounds=30).depth)
    for s in results:
        found = reachable_by_search(s, bound)
        assert found <= results
        assert found == {t for t in results if reachable(s, t)}
        assert canonical(s) in found


def test_reachable_states_contain_what_is_given() -> None:
    for t in explore(ARB, 3, rounds=30).depth:
        q = carrying_map(ARB, t)
        assert q is not None and q[0] != q[1] and t.has(q[0], q[1])

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventeenth_core.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventeenth_core.py`
- sha256: `82befa8e8995fa71b1d84a6e9847de949750ba9136e57fd3b85352388c05797a`
- words: 575

```python
from __future__ import annotations

from pathlib import Path

import pytest

from xry.changes import Answer, AnswerKind, Change, Kind
from xry.cost import cost
from xry.explore import explore
from xry.state import Sameness, State, canonical, given

from seventeenth.explore import (
    Closure,
    added_loop,
    by_cost,
    closure,
    closure_perform,
    closure_unobstructed,
    identified,
    loopfree_states,
    loopy_witness,
    with_loop,
    with_other_loop,
)
from seventeenth.loop import has_xrx, obstructed_m1, outcome_has_xrx, readings_agree


def test_has_xrx_and_the_two_readings() -> None:
    start = given(False, Sameness.ANCHORED)
    assert not has_xrx(start)
    assert readings_agree(start)
    assert has_xrx(added_loop(False, Sameness.ANCHORED))
    state, change = loopy_witness()
    assert has_xrx(state)
    assert not obstructed_m1(state, change)
    assert outcome_has_xrx(state, change)
    assert not readings_agree(state)
    assert readings_agree(given(True, Sameness.FREE))


def test_replace_matches_the_base_and_has_no_loop() -> None:
    for bra in (False, True):
        for sameness in Sameness:
            start = given(bra, sameness)
            base = explore(start, 2, 4)
            own = closure_unobstructed(start, 2, 4)
            assert own.depth == base.depth
            assert all(not has_xrx(state) for state in own.depth)
            assert by_cost(2, 4, bra, sameness) == set(own.depth)


def test_perform_reaches_the_witnesses_and_the_formula_does_not_bound_them() -> None:
    for bra in (False, True):
        for sameness in Sameness:
            start = given(bra, sameness)
            reached = closure_perform(start, 2, 4)
            witness = identified(bra, sameness)
            assert has_xrx(witness)
            assert reached.depth[witness] == 1
            assert cost(witness, bra) > 1
            assert with_loop(bra, sameness) in reached.depth
            # Adding `ara` to what is given is the `ara` beginning itself.
            assert added_loop(bra, sameness) == with_loop(bra, sameness)
            assert with_other_loop(bra, sameness) in reached.depth
            assert has_xrx(with_other_loop(bra, sameness))
            assert with_loop(bra, sameness) not in closure_unobstructed(start, 2, 4).depth
            assert with_other_loop(bra, sameness) not in closure_unobstructed(start, 2, 4).depth


def test_remove_first_matches_perform_first() -> None:
    from seventeenth.evidence import _remove_first_differs, _refusal_changes

    for bra in (False, True):
        for sameness in Sameness:
            assert not _remove_first_differs(bra, sameness)
            assert not _refusal_changes(bra, sameness)


def test_closure_rejects_a_bound_below_the_start_and_logs() -> None:
    start = given(False, Sameness.ANCHORED)
    with pytest.raises(ValueError):
        closure(start, 1, 1, enter_obstructed=True)
    with pytest.raises(ValueError):
        closure(start, 2, -1, enter_obstructed=False)
    logged = closure_perform(start, 2, 1, keep_log=True)
    assert logged.log
    assert any(record.obstructed and record.entered for record in logged.log)
    replaced = closure_unobstructed(start, 2, 1, keep_log=True)
    assert any(record.obstructed and not record.entered for record in replaced.log)
    assert any("terms" in line for line in replaced.frontier)


def test_closure_reports_what_the_round_bound_left_unexpanded() -> None:
    start = given(False, Sameness.FREE)
    cut = closure_unobstructed(start, 2, 1)
    assert cut.unexpanded
    assert set(cut.unexpanded) == {state.key() for state, depth in cut.depth.items() if depth == 1}
    assert closure_unobstructed(start, 2, 20).unexpanded == ()
    assert closure_perform(start, 2, 0).unexpanded == (canonical(start).key(),)


def test_loopfree_enumeration_skips_the_diagonal() -> None:
    states = loopfree_states(2, Sameness.FREE)
    assert states
    assert all(not has_xrx(state) for state in states)
    with pytest.raises(ValueError):
        loopfree_states(0, Sameness.FREE)
    anchored = loopfree_states(1, Sameness.ANCHORED)
    assert anchored == {canonical(State.of(1, [], (0, 0)))}


def test_one_term_loop_is_not_loopfree() -> None:
    loop = identified(False, Sameness.FREE)
    assert loop.n == 1 and has_xrx(loop)
    assert loop not in loopfree_states(1, Sameness.FREE)


def test_answer_patches_are_visible(monkeypatch: pytest.MonkeyPatch) -> None:
    """The two branches of the answer checks, driven without the whole report."""
    from seventeenth import evidence

    def no_remove(state: State, change: Change) -> tuple[Answer, ...]:
        del change
        return (Answer(AnswerKind.REFUSE, (), False, state),)

    monkeypatch.setattr(evidence, "answers", no_remove)
    assert evidence._remove_first_differs(False, Sameness.ANCHORED)

    def bad_remove(state: State, change: Change) -> tuple[Answer, ...]:
        del change
        return (
            Answer(AnswerKind.REMOVE_OBSTRUCTION, (), True, state),
            Answer(AnswerKind.REFUSE, (), False, state),
        )

    monkeypatch.setattr(evidence, "answers", bad_remove)
    assert evidence._remove_first_differs(False, Sameness.ANCHORED)
    assert not evidence._refusal_changes(False, Sameness.ANCHORED)

    def bad_refuse(state: State, change: Change) -> tuple[Answer, ...]:
        del change
        return (Answer(AnswerKind.REFUSE, (), True, state),)

    monkeypatch.setattr(evidence, "answers", bad_refuse)
    assert evidence._refusal_changes(False, Sameness.ANCHORED)

    def two_refuses(state: State, change: Change) -> tuple[Answer, ...]:
        del change
        return (Answer(AnswerKind.REFUSE, (), False, state), Answer(AnswerKind.REFUSE, (), False, state))

    monkeypatch.setattr(evidence, "answers", two_refuses)
    assert evidence._refusal_changes(False, Sameness.ANCHORED)

    other = State.of(2, [], (0, 1))

    def moved(state: State, change: Change) -> tuple[Answer, ...]:
        del state, change
        return (Answer(AnswerKind.REFUSE, (), False, other),)

    monkeypatch.setattr(evidence, "answers", moved)
    assert evidence._refusal_changes(False, Sameness.ANCHORED)


def test_identify_is_a_real_change() -> None:
    start = given(False, Sameness.ANCHORED)
    out = closure_perform(start, 2, 1)
    assert Change(Kind.IDENTIFY, 0, 1).kind is Kind.IDENTIFY
    assert any(state.n == 1 for state in out.depth)
    assert Closure(depth={}, frontier=()).frontier == ()

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventeenth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventeenth_evidence.py`
- sha256: `dfdf9889c42e8846ed29ac25cbcd546578bfc4fbf43223f0efe4576f3d20d455`
- words: 545

```python
from __future__ import annotations

import dataclasses
import json
from pathlib import Path

import pytest

from xry.changes import Answer, AnswerKind, Change
from xry.state import Sameness, State

import run_seventeenth
from seventeenth import __main__ as cli
from seventeenth import evidence
from seventeenth.evidence import (
    RESULT_HEADER,
    LoopCheck,
    Plan,
    check_bounds,
    disagreements,
    passes,
    write_all,
)
from seventeenth.explore import Closure, closure_unobstructed, with_loop
from seventeenth.loop import obstructed_m1


SMALL = Plan(bound=2, rounds=4, log_bound=2, log_rounds=2)


def test_check_bounds_passes_and_records_both_readings() -> None:
    report = check_bounds(2, 4)
    assert passes(report)
    assert report.replace_results > 0
    assert report.perform_results > report.replace_results
    assert not report.replace_has_xrx
    assert len(report.by_run) == 4
    assert len(report.unexpanded_by_run) == 4
    assert report.frontier


def test_passes_rejects_a_disagreement() -> None:
    blank = check_bounds(2, 1)
    # rounds 1 still passes; a hand-filled list does not
    assert passes(blank)
    # One round leaves every round-1 result unexpanded: those are frontier too.
    assert any(item.endswith("|rounds") for item in blank.frontier)
    names = list(disagreements(blank))
    assert len(names) == 12
    for name in names:
        broken = dataclasses.replace(blank)
        setattr(broken, name, ["x"])
        assert not passes(broken), name
    failed = LoopCheck(
        ["x"],
        [],
        [],
        [],
        [],
        [],
        [],
        [],
        [],
        [],
        [],
        [],
        0,
        0,
    )
    assert not passes(failed)


def test_write_all_round_trip(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    assert summary["passes"] is True
    text = (tmp_path / "summary.json").read_text(encoding="utf-8")
    assert json.loads(text)["passes"] is True
    log = (tmp_path / "attempts_bound2_rounds2.jsonl").read_text(encoding="utf-8")
    assert "replace" in log and "perform" in log
    unexpanded = summary["unexpanded_by_run"]
    assert isinstance(unexpanded, list) and len(unexpanded) == 4
    rows = (tmp_path / "results_bound2_rounds4.csv").read_text(encoding="utf-8").splitlines()
    assert rows[0] == ",".join(RESULT_HEADER)
    readings = {row.split(",")[1] for row in rows[1:]}
    assert readings == {"replace", "perform"}
    assert any(row.endswith(",1") for row in rows[1:]) and any(row.endswith(",0") for row in rows[1:])
    again = write_all(tmp_path)
    assert again["bound"] == Plan.bound and again["passes"] is True
    assert run_seventeenth.__name__ == "run_seventeenth"


def test_main_writes_and_checks(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    out = tmp_path / "evidence"
    assert cli.main(["--out", str(out), "--bound", "2", "--rounds", "3"]) == 0
    assert cli.main(["--out", str(out), "--bound", "2", "--rounds", "3", "--check"]) == 0
    (out / "summary.json").write_text("{}\n", encoding="utf-8")
    assert cli.main(["--out", str(out), "--bound", "2", "--rounds", "3", "--check"]) == 1
    monkeypatch.setattr(evidence, "check_bounds", lambda bound, rounds: _bad())
    assert cli.main(["--out", str(out), "--bound", "2", "--rounds", "2"]) == 1


def _bad() -> LoopCheck:
    good = check_bounds(2, 2)
    return LoopCheck(
        ["loop"],
        good.replace_not_base,
        good.replace_cost_mismatch,
        good.replace_not_formula,
        good.perform_misses_witness,
        good.perform_cost_not_above,
        good.m_disagree_loopfree,
        good.m_agree_on_loop,
        good.remove_first_differs,
        good.refusal_changes_something,
        good.loop_beginning_in_replace,
        good.loop_beginning_not_in_perform,
        good.replace_results,
        good.perform_results,
    )


def test_injections_fire_each_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "has_xrx", lambda state: True)
    assert check_bounds(2, 2).replace_has_xrx
    monkeypatch.undo()

    monkeypatch.setattr(
        evidence,
        "closure_unobstructed",
        lambda start, bound, rounds, keep_log=False: Closure(depth={}, frontier=()),
    )
    assert check_bounds(2, 2).replace_not_base
    monkeypatch.undo()

    monkeypatch.setattr(evidence, "cost", lambda state, bra: -1)
    assert check_bounds(2, 2).replace_cost_mismatch
    monkeypatch.undo()

    monkeypatch.setattr(evidence, "by_cost", lambda bound, rounds, bra, sameness: set())
    assert check_bounds(2, 2).replace_not_formula
    monkeypatch.undo()

    def only_start(start: State, bound: int, rounds: int, keep_log: bool = False) -> Closure:
        del bound, rounds, keep_log
        return Closure(depth={start: 0}, frontier=())

    monkeypatch.setattr(evidence, "closure_perform", only_start)
    missed = check_bounds(2, 2)
    assert missed.perform_misses_witness
    assert missed.loop_beginning_not_in_perform
    monkeypatch.undo()

    monkeypatch.setattr(evidence, "cost", lambda state, bra: 0)
    assert check_bounds(2, 2).perform_cost_not_above
    monkeypatch.undo()

    monkeypatch.setattr(evidence, "outcome_has_xrx", lambda state, change: True)
    assert check_bounds(2, 2).m_disagree_loopfree
    monkeypatch.undo()

    monkeypatch.setattr(evidence, "outcome_has_xrx", lambda state, change: obstructed_m1(state, change))
    assert check_bounds(2, 2).m_agree_on_loop
    monkeypatch.undo()

    def bad_remove(state: State, change: object) -> tuple[Answer, ...]:
        del change
        return (Answer(AnswerKind.REMOVE_OBSTRUCTION, (), True, state),)

    monkeypatch.setattr(evidence, "answers", bad_remove)
    assert check_bounds(2, 2).remove_first_differs
    monkeypatch.undo()

    def bad_refuse(state: State, change: Change) -> tuple[Answer, ...]:
        del change
        return ()

    monkeypatch.setattr(evidence, "answers", bad_refuse)
    assert check_bounds(2, 2).refusal_changes_something
    monkeypatch.undo()

    real = closure_unobstructed

    def extra(start: State, bound: int, rounds: int, keep_log: bool = False) -> Closure:
        got = real(start, bound, rounds, keep_log)
        got.depth[with_loop(False, Sameness.ANCHORED)] = 1
        return got

    monkeypatch.setattr(evidence, "closure_unobstructed", extra)
    assert check_bounds(2, 2).loop_beginning_in_replace
    monkeypatch.undo()



```

## `atlas/archive/040_genesis_ongoing/tests/test_seventeenth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventeenth_leanreport.py`
- sha256: `5fc43efa2c5a956ad16fb4e51d67a3a7c963e6ba4d21dfe381aeedb43d59799a`
- words: 363

```python
from __future__ import annotations

import re
from collections.abc import Sequence
from pathlib import Path

import pytest

import lean_report_seventeenth
from seventeenth import leanreport
from xry.leanreport import Runner

REPO = Path(__file__).resolve().parents[1]

AXIOMS ="'Seed.Seventeenth.t' does not depend on any axioms\r\n\r\n'Seed.Seventeenth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Seventeenth").mkdir(parents=True)
    (root / "Seventeenth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert lean_report_seventeenth.main is leanreport.main
    assert leanreport.AXIOMS_FILE == "Seventeenth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Seventeenth/Axioms.lean):\n'Seed.Seventeenth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Seventeenth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_every_cited_seventeenth_theorem_is_reported() -> None:
    """Each theorem of `lean4/Seventeenth/` that the ledger or the paper cites
    has its `#print axioms` line in the committed `lean_axioms.txt`."""
    lean = "\n".join(
        path.read_text(encoding="utf-8") for path in sorted((REPO / "lean4" / "Seventeenth").glob("*.lean"))
    )
    theorems = set(re.findall(r"(?m)^theorem\s+([\w.']+)", lean))
    cited: set[str] = set()
    for doc in ("claim_ledger.md", "paper.md"):
        text = (REPO / "paper" / "seventeenth" / doc).read_text(encoding="utf-8")
        cited.update(re.findall(r"`([\w.']+)`", text))
    report = (REPO / "evidence" / "seventeenth" / "lean_axioms.txt").read_text(encoding="utf-8")
    printed = set(re.findall(r"'Seed\.Seventeenth\.([\w.']+)'", report))
    assert theorems & cited, "no cited theorem found: the census is empty"
    assert not sorted((theorems & cited) - printed), sorted((theorems & cited) - printed)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "seventeenth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventh_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventh_changes.py`
- sha256: `0ec680903a23b9a1e013b5a1b4da38f83d02ad5b657f26f5474817dc0fb2e75b`
- words: 245

```python
from __future__ import annotations

from itertools import product
from math import comb

import pytest

from fifth.changes import changes as changes_fifth
from fifth.changes import perform as perform_fifth
from seventh.changes import (
    KINDS,
    Change,
    Kind,
    attempt_counts,
    changes,
    first_changes,
    is_addition,
    is_change,
    makes_some_xrx,
    perform,
    related_pairs,
)
from seventh.state import MState, empty


def test_the_changes_are_the_fifths_and_the_first_change_adds_a_term() -> None:
    assert changes is changes_fifth and perform is perform_fifth and len(KINDS) == 4
    first = first_changes()
    assert first == (Change(Kind.ADD_TERM),) and is_addition(first[0]) and is_change(first[0])
    assert perform(empty(), first[0]) == MState.of(1, [])
    assert attempt_counts(empty()) == (1, 1)
    assert [c.written(MState.of(1, [])) for c in changes(MState.of(1, []))] == ["add a term", "add ara"]
    assert not is_addition(Change(Kind.REMOVE, 0, 0)) and not is_addition(Change(Kind.IDENTIFY, 0, 1))


@pytest.mark.parametrize("n", [0, 1, 2, 3])
def test_attempt_counts_agree_with_the_list(n: int) -> None:
    for mult in product(range(2), repeat=n * n):
        state = MState(n, mult)
        listed = changes(state)
        assert len(listed) == comb(n, 2) + state.distinct + 1 + n * n == attempt_counts(state)[0]
        assert sum(1 for c in listed if is_addition(c)) == 1 + n * n == attempt_counts(state)[1]
        assert all(is_change(c) for c in listed)
        for c in listed:
            out = perform(state, c)
            assert out.n >= 1  # every change on any state leaves a state with a term
            assert abs(out.size - state.size) == 1
            assert is_addition(c) == (out.size == state.size + 1)


def test_makes_some_xrx_and_related_pairs_survive_without_names() -> None:
    s = MState.of(2, [(0, 1)])
    assert makes_some_xrx(s, Change(Kind.ADD_ASSERTION, 0, 0)) and makes_some_xrx(s, Change(Kind.IDENTIFY, 0, 1))
    assert not makes_some_xrx(s, Change(Kind.ADD_ASSERTION, 1, 0)) and related_pairs(s) == 1
    assert not makes_some_xrx(MState.of(1, [(0, 0)]), Change(Kind.ADD_ASSERTION, 0, 0))

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventh_cost_reach.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventh_cost_reach.py`
- sha256: `4134848822b8bd959c44057b04e1b164580feec9af6a6c285131048c8e6af655`
- words: 305

```python
from __future__ import annotations

import pytest

from seventh.changes import Change, Kind, changes, perform
from seventh.cost import GIVEN_SIZE, cost, cost_sixth, cost_sixth_free, raises_by_one
from seventh.explore import explore
from seventh.reach import mutual, reach_graph, reachable, reachable_by_search, reachable_in_graph, reachable_sixth
from seventh.state import MState, canonical, empty


def test_the_cost_is_the_size_and_only_additions_raise_it() -> None:
    assert GIVEN_SIZE == 0 and cost(empty()) == 0 and cost(MState.of(1, [])) == 1
    assert cost(MState.of(2, [(0, 1), (0, 1), (1, 1)])) == 5
    with pytest.raises(ValueError):
        cost(MState.of(1, [], (0, 0)))
    s = MState.of(2, [(0, 1)])
    for change in changes(s):
        assert raises_by_one(s, change) == (cost(perform(s, change)) == cost(s) + 1)
    assert raises_by_one(empty(), Change(Kind.ADD_TERM))


def test_the_sixth_seeds_cost_is_cited_and_differs() -> None:
    one = MState.of(1, [])
    assert cost_sixth(one, False) == 2 and cost_sixth(one, True) == 3 and cost(one) == 1
    arb = MState.of(2, [(0, 1)])
    assert cost_sixth(arb, False) == 0 and cost(arb) == 3
    assert cost_sixth_free(empty(), False) is None
    with pytest.raises(ValueError):
        cost_sixth(empty(), False)
    # Without `bra` the sixth's cost has the other parity: never the seventh's.
    for state in explore(empty(), 3, 6).depth:
        if state.n >= 1:
            assert cost_sixth(state, False) != cost(state)


def test_the_criterion_a_term_decides() -> None:
    start, one, two = empty(), MState.of(1, []), MState.of(2, [(0, 0), (1, 0)])
    assert reachable(start, start) and reachable(start, one) and reachable(start, two)
    assert reachable(one, two) and reachable(two, one) and mutual(one, two)
    assert not reachable(one, start) and not reachable(two, start) and not mutual(start, one)
    assert reachable_sixth(one, two) and reachable_sixth(two, one)
    with pytest.raises(ValueError):
        reachable(MState.of(1, [], (0, 0)), one)


def test_the_criterion_agrees_with_a_search() -> None:
    bound, rounds = 3, 5
    expl = explore(start := empty(), bound, rounds)
    wide = explore(start, bound, rounds + 2)
    graph = reach_graph(wide)
    states = sorted(expl.depth, key=lambda s: s.key())
    for s in states:
        found = reachable_in_graph(graph, s) & set(states)
        assert {t for t in states if reachable(s, t)} == found
    assert reachable_by_search(one := MState.of(1, []), 2, 6) >= {canonical(MState.of(2, [(0, 1)])), one}
    assert empty() not in reachable_by_search(one, 2, 6)
    assert empty() in reachable_by_search(empty(), 2, 2)

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventh_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventh_evidence.py`
- sha256: `094dd561f1bfad9b79c1bdaa051b329b76fe0431df0b8e71fee0ba80ad1d3884`
- words: 1823

```python
from __future__ import annotations

import csv
import json
from pathlib import Path

import pytest

from seventh import __main__ as cli
from seventh import evidence
from seventh.changes import Change, Kind
from seventh.evidence import (
    Plan,
    check_changes,
    compare_with_sixth,
    one_term_sequences,
    run_tag,
    sixth_ok,
    write_all,
    write_census,
    write_counts,
    write_given,
    write_reach,
    write_run,
)
from seventh.explore import attempt, count_shortest_sequences, explore, performed
from seventh.state import MState, canonical, empty

SMALL = Plan(
    bound=3,
    rounds=5,
    census_bound=4,
    census_rounds=5,
    deep_bound=3,
    deep_rounds=6,
    two_term_rounds=7,
    log_bound=2,
    log_rounds=3,
    reach_bound=3,
    reach_rounds=5,
    reach_extra=2,
    layers_upto=4,
    count_upto=3,
    count_total_upto=5,
)


def test_plan() -> None:
    assert Plan().bound == 5 and Plan().rounds == 11 and Plan().census_bound == 6 and Plan().two_term_rounds == 40
    assert Plan().runs() == ((5, 11), (3, 14), (2, 40)) and SMALL.runs() == ((3, 5), (3, 6), (2, 7))
    assert run_tag(3, 4) == "bound3_rounds4" and evidence.SIXTH_ROUNDS_FEWER == 4


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    reach = summary["reachability"]
    census = summary["census"]
    assert isinstance(runs, dict) and isinstance(reach, dict) and isinstance(census, dict)
    assert list(runs) == ["bound3_rounds5", "bound3_rounds6", "bound2_rounds7"] and list(census) == ["bound4_rounds5"]
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["attempts_obstructed"] == 0 and run["changes_making_some_xrx_asserted"] > 0
        assert run["results_with_a_term"] == run["results"] - 1 == run["results_with_a_two_change_cycle"]
        assert run["changes_lowering_the_round"] > 0 and run["changes_keeping_the_round"] == 0
        assert set(run["changes_lowering"]) == {"a_multiplicity", "fewest_classes", "size", "terms", "total_multiplicity", "no_xrx"}
        assert run["results_that_reach_what_is_given"] == 1 and run["results_reached_from_what_is_given"] == run["results"]
        assert run["statements_holding_in_every_result"] == []
        for name in ("no_xrx", "some_xrx", "something_asserted", "nothing_asserted", "at_least_one_term", "nothing_at_all"):
            assert name in run["statements_that_do_not_follow"], (tag, name)
        assert run["frontier_entries"] == run["frontier_states"] > 0
        assert run["results_with_exact_sequence_count"] == run["results"] and run["one_term_results_have_one_shortest_sequence"]
        sixth = run["sixth_derivation"]
        assert isinstance(sixth, dict) and set(sixth) == {"without_bra", "with_bra"}
        for block in sixth.values():
            assert sixth_ok(block) and block["sixth_results_any_rewriting"] > 0 and block["sixth_results_names_forgotten"] > 0
    two = runs["bound2_rounds7"]
    assert two["results"] == 74 and two["two_term_rounds_equal_closed_form"] is True
    assert two["results_by_terms"] == {"0": 1, "1": 7, "2": 66}
    assert runs["bound3_rounds5"]["two_term_rounds_equal_closed_form"] is None
    main = runs["bound3_rounds5"]
    assert main["results"] == 38 and main["rounds_agreeing_with_unbounded_formula"] == [True, True, True, True]
    assert main["the_first_round_is_the_one_term_state_alone"] is True
    deep = runs["bound3_rounds6"]
    assert deep["results"] == 89 and deep["rounds_agreeing_with_unbounded_formula"] == [True, True, True, True]
    assert cli.reach_ok(reach) and reach["disagreements"] == [] and reach["sixth_criterion_disagreements"] == []
    assert reach["ordered_pairs_unreachable"] == reach["results"] - 1 == reach["results_with_a_term"]
    assert reach["results_that_reach_what_is_given"] == 1
    for count in census.values():
        assert cli.census_ok(count) and count["bound_on_terms"] == 4 and count["rounds"] == 5 and count["results"] == 41
    assert cli.shared_ok(summary)
    assert summary["given"] == {"changes_on_the_empty_state": 1, "of_which_add_a_term": 1, "attempts_not_performed": 0}
    counts = summary["independent_counts"]
    assert isinstance(counts, dict) and counts["two_term_closed_form_mismatches"] == []
    assert counts["sixth_counts_by_destroyed_givens_add_up_to_these"] is True and counts["totals_by_terms"] == [1, 6, 66, 356]
    assert summary["attempts_in_full_log"] == 1 + 2 + (6 + 3)

    names = {p.name for p in tmp_path.iterdir()}
    for run_ in ("bound3_rounds5", "bound3_rounds6", "bound2_rounds7"):
        for stem in ("results", "added", "frontier", "rounds", "follows"):
            assert f"{stem}_{run_}.csv" in names
    assert {"reach_bound3_rounds5.csv", "attempts_bound2_rounds3.jsonl", "given.json", "counts.csv", "summary.json", "MANIFEST.sha256"} <= names

    with (tmp_path / "results_bound3_rounds5.csv").open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    assert len(rows) == 38 and rows[0]["state"] == "0::" and rows[0]["written"] == "no terms; asserted nothing"
    assert rows[0]["round_first_reached"] == "0" and rows[0]["is_a_result_of_the_sixth_seed"] == "0"
    assert rows[0]["sixth_seed_cost_without_bra"] == "" and rows[0]["reaches_what_is_given"] == "1"
    assert rows[1]["written"] == "terms a; asserted nothing" and rows[1]["round_first_reached"] == "1"
    assert rows[1]["sixth_seed_cost_without_bra"] == "2" and rows[1]["sixth_seed_cost_with_bra"] == "3"
    assert all(row["fewest_changes_by_formula"] == row["round_first_reached"] for row in rows)
    assert all(row["reaches_what_is_given"] == str(1 - int(row["has_a_term"])) for row in rows)
    assert all(row["reached_from_what_is_given"] == "1" for row in rows)
    assert all((row["fewest_classes"] == "") == (row["asserts_no_xrx"] == "0") for row in rows)
    assert all(row["shortest_sequences_exact_within_bound"] == "1" for row in rows)
    with (tmp_path / "attempts_bound2_rounds3.jsonl").open(encoding="utf-8") as handle:
        records = [json.loads(line) for line in handle]
    first = records[0]
    assert first["state"] == "0::" and first["change"] == "add a term" and first["kind"] == "add a term" and first["performed"]
    assert first["outcome"] == "1::" and first["adds"] == [1, 0] and first["changes_a_multiplicity_to"] is None
    loop = next(r for r in records if r["change"] == "add ara")
    assert loop["makes_some_xrx_asserted"] and loop["changes_a_multiplicity_to"] == 1
    removal = next(r for r in records if r["change"].startswith("remove"))
    assert removal["changes_a_multiplicity_to"] == 0
    assert any(r["beyond_bound"] and r["outcome"] is None for r in records)
    assert all("obstruction" not in r and "answers" not in r for r in records)
    with (tmp_path / "reach_bound3_rounds5.csv").open(encoding="utf-8", newline="") as handle:
        reach_rows = list(csv.DictReader(handle))
    assert all(row["criterion_agrees_with_search"] == "1" for row in reach_rows)
    assert reach_rows[0]["has_a_term"] == "0" and reach_rows[0]["results_reaching_it"] == "1"
    with (tmp_path / "rounds_bound2_rounds7.csv").open(encoding="utf-8", newline="") as handle:
        round_rows = list(csv.DictReader(handle))
    assert [r["new_results_with_two_terms_by_closed_form"] for r in round_rows] == ["1", "1", "2", "3", "7", "11", "20", "29"]
    assert [r["new_results_without_bound_by_formula"] for r in round_rows][:5] == ["1", "1", "2", "4", "10"]
    assert round_rows[5]["new_results_without_bound_by_formula"] == ""  # beyond layers_upto
    with (tmp_path / "counts.csv").open(encoding="utf-8", newline="") as handle:
        count_rows = list(csv.DictReader(handle))
    assert count_rows[0] == {"terms": "0", "total_multiplicity": "0", "results": "1", "results asserting no xrx": "1", "results by the two-term closed form": ""}
    assert any(r["terms"] == "2" and r["results by the two-term closed form"] == r["results"] != "" for r in count_rows)
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given_doc["changes"] == ["add a term"] and given_doc["the_first_change_can_only_add_a_term"]
    assert given_doc["results_after_one_change"] == ["terms a; asserted nothing"]
    assert given_doc["reaches_the_one_term_state"] and not given_doc["the_one_term_state_reaches_it"]
    assert not given_doc["reaches_itself_in_two_changes"] and given_doc["cost_of_the_one_term_state"] == 1
    assert given_doc["the_sixth_seeds_beginnings_seen_from_here"]["without_bra"] == {"state": "terms a b; asserted arb", "cost_here": 3, "cost_under_the_sixth_seed": 0}
    assert given_doc["the_one_term_state_under_the_sixth_seed"] == {"without_bra": 2, "with_bra": 3}
    assert given_doc["the_empty_state_under_the_sixth_seed"] is None


def test_write_run_with_zero_rounds_and_census_off(tmp_path: Path) -> None:
    run = write_run(tmp_path, 2, 0, SMALL)
    assert run["results"] == 1 and run["the_first_round_is_the_one_term_state_alone"] is None
    assert run["rounds_agreeing_with_unbounded_formula"] == [True] and run["changes_checked"] == 0
    assert not cli.run_ok(run)  # no result with a term, nothing checked: the checks do not pass vacuously
    summary = write_all(tmp_path, Plan(bound=2, rounds=2, census_bound=0, deep_bound=2, deep_rounds=2, two_term_rounds=2, log_bound=2, log_rounds=1, reach_bound=2, reach_rounds=2, reach_extra=1, layers_upto=2, count_upto=2, count_total_upto=2))
    assert summary["census"] == {}


def test_check_changes_reports_every_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 3, 4)
    edges = check_changes(expl)
    assert edges.checked > 0 and not edges.cost_raised_by_more_than_one and not edges.size_not_moved_by_one
    assert not edges.cost_rule_disagreements and not edges.term_lost
    assert edges.round_raised > edges.round_lowered > 0 == edges.round_kept and edges.xrx_made > 0
    # The cost invariant, the size step and the per-change rule always hold, so
    # their failure branches never fire on correct code; force each to prove the check bites.
    big = MState.of(1, [(0, 0)] * 5)
    monkeypatch.setattr(evidence, "perform", lambda state, change: big)
    forced = check_changes(expl)
    assert forced.cost_raised_by_more_than_one and forced.size_not_moved_by_one and forced.cost_rule_disagreements
    monkeypatch.setattr(evidence, "term_stays", lambda s, o: False)
    assert check_changes(expl).term_lost


def test_check_changes_counts_a_change_that_keeps_the_round() -> None:
    # A change never keeps the round (the size moves by one); force one edge to,
    # so the step == 0 branch is exercised.
    expl = explore(empty(), 3, 4)
    state, _change, out = next(iter(performed(expl)))
    expl.depth[out] = expl.depth[state]
    assert check_changes(expl).round_kept > 0


def test_one_term_sequences_can_fail() -> None:
    expl = explore(empty(), 2, 4)
    sequences = count_shortest_sequences(expl)
    assert one_term_sequences(expl, sequences)
    sequences[MState.of(1, [])] = 2
    assert not one_term_sequences(expl, sequences)


def test_compare_with_sixth_notices_every_difference(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 3, 6)
    good = compare_with_sixth(expl, False)
    assert sixth_ok(good) and good["sixth_rounds"] == 2 and good["results_with_a_term_of_small_size"] == 1
    assert good["results_where_the_sixth_cost_equals_the_cost"] == 0
    with_bra = compare_with_sixth(expl, True)
    assert sixth_ok(with_bra) and with_bra["results_with_a_term_of_small_size"] == 0
    with pytest.raises(ValueError):
        compare_with_sixth(explore(empty(), 1, 3), False)
    shallow = explore(empty(), 2, 3)
    assert compare_with_sixth(shallow, True)["sixth_rounds"] == 0
    # Drop a result the sixth has: the sets differ and the forgotten results are no longer all results.
    del expl.depth[MState.of(1, [])]
    bad = compare_with_sixth(expl, False)
    assert not bad["same_results_as_sixth_derivation_any_rewriting"] and not bad["sixth_results_names_forgotten_are_results"]
    assert not sixth_ok(bad)
    # Make every result cheap under the sixth's formula: the rounds no longer agree.
    monkeypatch.setattr(evidence, "cost_sixth", lambda s, b: 0)
    worse = compare_with_sixth(explore(empty(), 3, 6), False)
    assert not worse["sixth_round_is_its_cost_formula_on_every_shared_result"] and not sixth_ok(worse)
    # Forget the names into a state the seventh never explores: the small results are not among them.
    monkeypatch.setattr(evidence, "forget_names", lambda s: MState.of(1, [(0, 0)] * 9))
    off = compare_with_sixth(explore(empty(), 3, 6), False)
    assert not off["results_with_a_term_of_small_size_are_sixth_results_names_forgotten"] and not sixth_ok(off)


def test_reach_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # Starve the graph search so it finds only the state itself; the criterion
    # then reaches pairs the search does not, proving the agreement check bites.
    monkeypatch.setattr(evidence, "reachable_in_graph", lambda graph, s: {s})
    got = write_reach(tmp_path, SMALL)
    assert not got["criterion_agrees_with_search"] and got["disagreements"] and not cli.reach_ok(got)


def test_reach_reports_a_disagreement_with_the_sixth(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable_sixth", lambda s, t: False)
    got = write_reach(tmp_path, Plan(reach_bound=2, reach_rounds=3, reach_extra=1))
    assert not got["sixth_criterion_agrees_on_results_with_a_term"] and got["sixth_criterion_disagreements"]
    assert not cli.reach_ok(got)


def test_counts_notice_a_wrong_closed_form_or_a_difference_with_the_sixth(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "two_term_count", lambda t: 0)
    counts = write_counts(tmp_path, SMALL)
    assert counts["two_term_closed_form_mismatches"] == [f"2/{t}" for t in range(6)]
    monkeypatch.setattr(evidence, "counts_upto_sixth", lambda s, b, n, d: [])
    assert write_counts(tmp_path, SMALL)["sixth_counts_by_destroyed_givens_add_up_to_these"] is False


def test_given_notices_an_attempt_not_performed_or_another_first_change(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "first_changes", lambda: (Change(Kind.ADD_TERM), Change(Kind.ADD_TERM)))
    given = write_given(tmp_path)
    assert given["changes_on_the_empty_state"] == 2 and given["of_which_add_a_term"] == 2
    assert not json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))["the_first_change_can_only_add_a_term"]


def test_write_census_alone() -> None:
    census = write_census(3, 4)
    assert cli.census_ok(census) and census["results"] == 17 and census["results_asserting_some_xrx"] == 9
    assert census["frontier_entries"] == census["frontier_states"] and census["results_of_the_last_round_whose_changes_await"] == 9


def test_the_checks_fail_when_a_number_is_wrong() -> None:
    block: dict[str, object] = {
        "same_results_as_sixth_derivation_any_rewriting": True,
        "sixth_round_is_its_cost_formula_on_every_shared_result": True,
        "sixth_results_names_forgotten_are_results": True,
        "results_with_a_term_of_small_size_are_sixth_results_names_forgotten": True,
    }
    good: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "rounds_agreeing_with_unbounded_formula": [True],
        "two_term_rounds_equal_closed_form": None,
        "the_first_round_is_the_one_term_state_alone": True,
        "attempts_equal_formula": True,
        "xrx_making_equal_sixth_formula": True,
        "cost_raised_by_more_than_one": [],
        "size_not_moved_by_one": [],
        "cost_rule_disagreements": [],
        "term_lost": [],
        "changes_keeping_the_round": 0,
        "frontier_entries_are_1_per_state_with_N_terms": True,
        "results_with_a_two_change_cycle": 6,
        "results_with_a_term": 6,
        "results": 7,
        "results_with_exact_sequence_count": 7,
        "one_term_results_have_one_shortest_sequence": True,
        "results_that_reach_what_is_given": 1,
        "results_reached_from_what_is_given": 7,
        "statements_holding_in_every_result": [],
        "sixth_derivation": {"without_bra": block, "with_bra": block},
    }
    assert cli.run_ok(good)
    for key, wrong in (
        ("explored_equals_independent_count", False),
        ("rounds_agreeing_with_unbounded_formula", [True, False]),
        ("the_first_round_is_the_one_term_state_alone", False),
        ("changes_keeping_the_round", 1),
        ("results_with_a_two_change_cycle", 5),
        ("results_that_reach_what_is_given", 2),
        ("statements_holding_in_every_result", ["at_least_one_term"]),
        ("size_not_moved_by_one", ["x"]),
        ("sixth_derivation", {"without_bra": {**block, "sixth_results_names_forgotten_are_results": False}}),
    ):
        assert not cli.run_ok({**good, key: wrong}), key
    reach: dict[str, object] = {
        "criterion_agrees_with_search": True,
        "ordered_pairs": 4,
        "unordered_pairs_reachable_both_ways": 1,
        "results_that_reach_what_is_given": 1,
        "sixth_criterion_agrees_on_results_with_a_term": True,
        "ordered_pairs_of_results_with_a_term": 1,
    }
    assert cli.reach_ok(reach) and not cli.reach_ok({**reach, "results_that_reach_what_is_given": 2})
    census: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "sixth_derivation": {"without_bra": block},
    }
    assert cli.census_ok(census) and not cli.census_ok({**census, "round_equals_cost_formula_for_every_result": False})
    summary: dict[str, object] = {
        "given": {"changes_on_the_empty_state": 1, "of_which_add_a_term": 1, "attempts_not_performed": 0},
        "independent_counts": {"two_term_closed_form_mismatches": [], "sixth_counts_by_destroyed_givens_add_up_to_these": True},
    }
    assert cli.shared_ok(summary)
    assert not cli.shared_ok({**summary, "given": {"changes_on_the_empty_state": 2, "of_which_add_a_term": 1, "attempts_not_performed": 0}})
    assert not cli.shared_ok({**summary, "independent_counts": {"two_term_closed_form_mismatches": ["2/3"], "sixth_counts_by_destroyed_givens_add_up_to_these": True}})


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        "--out", str(tmp_path), "--bound", "2", "--rounds", "5", "--census-bound", "3", "--census-rounds", "4",
        "--deep-bound", "2", "--deep-rounds", "5", "--two-term-rounds", "5", "--log-bound", "2", "--log-rounds", "2",
        "--reach-bound", "2", "--reach-rounds", "3", "--reach-extra", "2", "--layers-upto", "3",
        "--count-upto", "2", "--count-total-upto", "3",
    ]  # fmt: skip
    assert cli.main(args) == 0
    out = capsys.readouterr().out
    assert "checks pass" in out and "FAIL" not in out and "census bound3_rounds4" in out
    assert cli.main([*args, "--check"]) == 0
    assert "matches a fresh regeneration" in capsys.readouterr().out
    (tmp_path / "counts.csv").write_text("changed\n", encoding="utf-8")
    assert cli.main([*args, "--check"]) == 1
    assert "DIFFERS FROM" in capsys.readouterr().out


def test_a_failing_check_is_reported(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "run_ok", lambda run: False)
    args = [
        "--out", str(tmp_path), "--bound", "2", "--rounds", "2", "--census-bound", "0", "--deep-bound", "2",
        "--deep-rounds", "2", "--two-term-rounds", "2", "--log-bound", "2", "--log-rounds", "1", "--reach-bound", "2",
        "--reach-rounds", "2", "--reach-extra", "1", "--layers-upto", "2", "--count-upto", "1", "--count-total-upto", "1",
    ]  # fmt: skip
    assert cli.main(args) == 1
    assert "FAIL" in capsys.readouterr().out


def test_attempt_record_of_each_kind() -> None:
    s = MState.of(2, [(0, 1)])
    rec = evidence.attempt_record(attempt(s, Change(Kind.ADD_TERM), 3), 1)
    assert rec["adds"] == [1, 0] and rec["changes_a_multiplicity_to"] is None and rec["performed"] and rec["kind"] == "add a term"
    beyond = evidence.attempt_record(attempt(s, Change(Kind.ADD_TERM), 2), 1)
    assert beyond["beyond_bound"] and beyond["outcome"] is None
    removal = evidence.attempt_record(attempt(s, Change(Kind.REMOVE, 0, 1), 2), 1)
    assert removal["changes_a_multiplicity_to"] == 0 and removal["outcome"] == canonical(MState.of(2, [])).key()
    merge = evidence.attempt_record(attempt(s, Change(Kind.IDENTIFY, 0, 1), 2), 1)
    assert merge["makes_some_xrx_asserted"] and merge["changes_a_multiplicity_to"] is None
    start = evidence.attempt_record(attempt(empty(), Change(Kind.ADD_TERM), 2), 1)
    assert start["written"] == "no terms; asserted nothing" and start["outcome"] == "1::"

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventh_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventh_explore.py`
- sha256: `3a33d792f5398f2f87bc5189caf1a354e0322328073f1e8c454ca2ef2dcb1afd`
- words: 580

```python
from __future__ import annotations

import pytest

from seventh.changes import Change, Kind, attempt_counts, is_addition
from seventh.cost import cost
from seventh.explore import Exploration, attempt, count_shortest_sequences, cycle, explore, order, performed, sequences_exact
from seventh.orbits import layer_counts, two_term_round_count
from seventh.state import MState, canonical, empty


def test_explore_starts_from_the_empty_state_and_refuses_what_it_should() -> None:
    with pytest.raises(ValueError):
        explore(MState.of(2, [(0, 1)], (0, 1)), 3)
    with pytest.raises(ValueError):
        explore(MState.of(3, []), 2)
    with pytest.raises(ValueError):
        explore(empty(), 0)
    with pytest.raises(ValueError):
        explore(empty(), 3, rounds=-1)
    none = explore(empty(), 3, rounds=0)
    assert len(none.depth) == 1 and none.awaiting == [none.start] and none.last_new_round == 0
    one = explore(empty(), 3, rounds=1)
    assert one.new_per_round == [1, 1] and one.depth[MState.of(1, [])] == 1
    assert one.attempts_per_round == [0, 1] and one.xrx_per_round == [0, 0]
    later = explore(MState.of(1, [(0, 0)]), 2, rounds=1)  # any well-formed state without names may start
    assert len(later.depth) == 4


def test_every_result_is_reached_at_its_size_and_the_counts_are_the_closed_forms() -> None:
    bound, rounds = 3, 6
    expl = explore(empty(), bound, rounds)
    assert all(state.names is None and canonical(state) == state for state in expl.depth)
    assert all(cost(state) == r for state, r in expl.depth.items())
    assert expl.depth[expl.start] == 0 and expl.start == empty()
    assert sum(expl.new_per_round) == len(expl.depth) == 89
    assert expl.last_new_round == rounds
    assert {s for s in expl.awaiting} == {s for s, r in expl.depth.items() if r == rounds}
    assert expl.awaiting == sorted(expl.awaiting, key=order)
    assert any(not state.legal for state in expl.depth) and any(state.n == 1 and not state.legal for state in expl.depth)
    # A result of round r has at most r terms: rounds 0 .. N are complete within N terms.
    assert expl.new_per_round[: bound + 1] == layer_counts(bound)
    assert expl.new_per_round == [1, 1, 2, 4, 9, 21, 51]  # round 4 lacks the four-term empty state
    two = explore(empty(), 2, 8)
    assert two.new_per_round == [two_term_round_count(r) for r in range(9)]
    assert all(rec.change.kind is Kind.ADD_TERM for rec in two.frontier)
    assert {leave.state for leave in two.frontier} == {s for s, r in two.depth.items() if s.n == 2 and r < 8}


def test_the_log_records_every_attempt_and_the_first_change() -> None:
    expl = explore(empty(), 2, 2, keep_log=True)
    assert len(expl.log) == 1 + 2 and expl.log[0].change == Change(Kind.ADD_TERM) and expl.log[0].outcome == MState.of(1, [])
    assert expl.attempts_per_round[-1] == sum(attempt_counts(s)[0] for s, r in expl.depth.items() if r < 2)
    rec = attempt(MState.of(2, []), Change(Kind.ADD_TERM), 2)
    assert rec.beyond and rec.outcome is None and not rec.xrx
    loop = attempt(MState.of(1, []), Change(Kind.ADD_ASSERTION, 0, 0), 2)
    assert loop.xrx and loop.outcome == MState.of(1, [(0, 0)])


def test_shortest_sequences_are_additions_only_and_exact() -> None:
    expl = explore(empty(), 3, 5)
    sequences = count_shortest_sequences(expl)
    assert sequences[expl.start] == 1 and sequences[MState.of(1, [])] == 1
    assert all(sequences[s] == 1 for s in expl.depth if s.n == 1)
    assert sequences[canonical(MState.of(2, [(0, 1)]))] == 2  # add arb, or add bra, on the two-term empty state
    assert sequences[canonical(MState.of(2, [(0, 1), (1, 0)]))] == 2
    assert all(sequences[s] >= 1 for s in expl.depth)
    assert all(sequences_exact(expl, s) for s in expl.depth)
    for state, change, out in performed(expl):
        assert expl.depth[out] <= expl.depth[state] + 1
        assert (expl.depth[out] == expl.depth[state] + 1) == is_addition(change)
    assert all(expl.depth[s] < 5 for s, _c, _o in performed(expl))


def test_count_shortest_sequences_checks_the_rounds() -> None:
    expl = explore(empty(), 2, 3)
    expl.depth[MState.of(1, [])] = 3  # the round of the one-term state is one, not three
    with pytest.raises(ValueError, match="more than one"):
        count_shortest_sequences(expl)
    expl = explore(empty(), 2, 3)
    two = canonical(MState.of(2, []))
    expl.depth[two] = 0
    expl.depth[MState.of(1, [])] = 1  # identify on the two-term state now "raises" the round: no addition
    with pytest.raises(ValueError, match="no addition"):
        count_shortest_sequences(expl)


def test_cycles_and_hollow_explorations() -> None:
    assert cycle(empty()) is None
    assert cycle(MState.of(1, [])) is not None and cycle(MState.of(2, [(0, 0)])) is not None
    hollow = Exploration(start=empty(), bound=2, rounds=3, depth={empty(): 0}, new_per_round=[1], attempts_per_round=[0], xrx_per_round=[0])
    assert hollow.awaiting == [] and hollow.last_new_round == 0

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventh_follows_invariants.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventh_follows_invariants.py`
- sha256: `ae2b1856179e3a807861d61721f79058d99be45470d960c6e06796aae52e0465`
- words: 221

```python
from __future__ import annotations

from seventh.changes import changes, perform
from seventh.explore import explore
from seventh.follows import STATEMENTS, nothing_at_all, verdict, verdicts
from seventh.invariants import fewest_classes, lowered, size_moves_by_one, term_stays
from seventh.state import MState, empty


def test_no_statement_holds_in_every_result() -> None:
    expl = explore(empty(), 3, 5)
    found = verdicts(expl)
    assert len(found) == len(STATEMENTS) == 18
    assert all(v.independent and not v.follows_within_bound for v in found)
    by_name = {v.statement: v for v in found}
    assert by_name["nothing_at_all"].in_given and by_name["nothing_at_all"].holds_at == empty()
    assert by_name["nothing_at_all"].fails_round == 1 and by_name["nothing_at_all"].holds_round == 0
    assert not by_name["at_least_one_term"].in_given and by_name["at_least_one_term"].fails_at == empty()
    assert by_name["at_least_one_term"].holds_round == 1
    assert by_name["no_xrx"].fails_round == 2 and by_name["some_xrx"].holds_round == 2
    assert by_name["nothing_asserted"].wording == "Nothing is asserted."
    assert nothing_at_all(empty()) and not nothing_at_all(MState.of(1, []))
    single = verdict(explore(empty(), 2, 0), nothing_at_all)
    assert single.follows_within_bound and not single.independent and single.fails_at is None


def test_what_a_change_keeps_and_what_it_does_not() -> None:
    assert size_moves_by_one(empty(), MState.of(1, [])) and not size_moves_by_one(empty(), empty())
    assert term_stays(empty(), empty()) and term_stays(MState.of(1, []), MState.of(2, []))
    assert not term_stays(MState.of(1, []), empty())
    assert fewest_classes(empty()) == 0 and fewest_classes(MState.of(2, [(0, 1)])) == 2
    assert lowered(empty(), MState.of(1, [])) == ()
    two = MState.of(2, [(0, 1)])
    assert lowered(two, MState.of(1, [(0, 0)])) == ("terms", "size", "no_xrx")  # fewest classes compared between states with no xrx only
    assert lowered(two, MState.of(2, [])) == ("total_multiplicity", "a_multiplicity", "size", "fewest_classes")
    for state in explore(empty(), 3, 4).depth:
        for change in changes(state):
            out = perform(state, change)
            assert size_moves_by_one(state, out) and term_stays(state, out)

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventh_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventh_launchers.py`
- sha256: `3ea96bd50eee5257ffbd9f07dc91ccb7992d70c860b94611962f4cc4b9c12cce`
- words: 80

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

#: A flag unique to each launcher's own command line.
UNIQUE_FLAG = {"generate_seventh.py": "--reach-extra", "lean_report_seventh.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_seventh.py", "lean_report_seventh.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "seventh" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventh_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventh_leanreport.py`
- sha256: `c26cd99093535e3ebbb6e74cbf38e943bfbddc540733ed6cba2602777bd2de5a`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from seventh import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Seventh.t' does not depend on any axioms\r\n\r\n'Seed.Seventh.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Seventh").mkdir(parents=True)
    (root / "Seventh" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Seventh/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Seventh/Axioms.lean):\n'Seed.Seventh.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Seventh/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "seventh"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventh_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventh_orbits.py`
- sha256: `534554518b0105d3322d6c9f8f05e2b45f6e0bf1a998bb9b8f99349fea1d9a97`
- words: 273

```python
from __future__ import annotations

from itertools import product
from math import comb

import pytest

from seventh.explore import explore
from seventh.orbits import count_results, counts_within, layer_counts, two_term_count, two_term_round_count
from seventh.state import MState, canonical, empty


def brute(n: int, total: int) -> int:
    """Well-formed states with `n` terms and total multiplicity `total`, listed and reduced by rewriting."""
    seen: set[MState] = set()
    for mult in product(range(total + 1), repeat=n * n):
        if sum(mult) == total:
            seen.add(canonical(MState(n, mult)))
    return len(seen)


@pytest.mark.parametrize(("n", "total"), [(0, 0), (0, 2), (1, 3), (2, 0), (2, 1), (2, 3), (2, 4), (3, 2), (3, 3)])
def test_counts_agree_with_listing_every_writing(n: int, total: int) -> None:
    assert count_results(n, total)[total] == brute(n, total)


def test_the_empty_state_and_the_closed_forms() -> None:
    assert count_results(0, 4) == [1, 0, 0, 0, 0] and count_results(1, 4) == [1] * 5
    assert count_results(2, 6) == [1, 2, 6, 10, 19, 28, 44] == [two_term_count(t) for t in range(7)]
    assert all(two_term_count(t) == brute(2, t) for t in range(6))
    assert two_term_count(4) == (comb(7, 3) + 3) // 2 == 19
    assert [two_term_round_count(r) for r in range(12)] == [1, 1, 2, 3, 7, 11, 20, 29, 45, 61, 86, 111]
    with pytest.raises(ValueError):
        count_results(-1, 2)
    with pytest.raises(ValueError):
        count_results(1, -1)
    with pytest.raises(ValueError):
        two_term_count(-1)
    with pytest.raises(ValueError):
        two_term_round_count(-1)


def test_layer_counts_and_counts_within_certify_an_exploration() -> None:
    assert layer_counts(6) == [1, 1, 2, 4, 10, 24, 65]
    expl = explore(empty(), 3, 6)
    by_key: dict[str, int] = {}
    for s in expl.depth:
        by_key[f"{s.n}/{s.m}"] = by_key.get(f"{s.n}/{s.m}", 0) + 1
    assert by_key == counts_within(3, 6)
    assert sum(counts_within(3, 6).values()) == 89 and counts_within(5, 2) == {"0/0": 1, "1/0": 1, "1/1": 1, "2/0": 1}
    assert expl.new_per_round[:4] == layer_counts(3)
    two = explore(empty(), 2, 9)
    assert sum(two.new_per_round) == sum(counts_within(2, 9).values()) == sum(two_term_round_count(r) for r in range(10))

```

## `atlas/archive/040_genesis_ongoing/tests/test_seventh_state.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_seventh_state.py`
- sha256: `a491045c5c5074b2ff8cb8c6807a4012356844ebbb46f2add6d7c0a5da17989b`
- words: 304

```python
from __future__ import annotations

import pytest

from fifth.state import identify as identify_fifth
from fourth.state import MState as MStateFourth
from fourth.state import canonical as canonical_fourth
from seventh.state import (
    MState,
    added,
    asserts_some_xrx,
    canonical,
    empty,
    forget_canonical_forms,
    forget_names,
    has_term,
    identify,
    largest_xrx,
    name_terms,
    remove,
    rewrite,
    same,
    support,
    written,
)


def test_the_state_is_the_fourth_derivations_without_names() -> None:
    assert MState is MStateFourth and canonical is canonical_fourth and identify is identify_fifth
    start = empty()
    assert start == MState(0, ()) and start.n == 0 and start.m == 0 and start.size == 0 and start.names is None
    assert canonical(start) == start and rewrite(start, ()) == start and support(start).n == 0
    assert not has_term(start) and has_term(MState.of(1, []))
    assert added(start) == (0, 0) and added(MState.of(2, [(0, 1), (0, 1), (1, 1)])) == (2, 3)
    assert written(start) == "no terms; asserted nothing"
    assert written(MState.of(2, [(0, 1)])) == "terms a b; asserted arb"
    assert start.key() == "0::" and start.legal and start.simple and not asserts_some_xrx(start)
    assert largest_xrx(start) == 0 and largest_xrx(MState.of(1, [(0, 0), (0, 0)])) == 2


def test_the_two_readings_of_sameness_coincide_without_names() -> None:
    # A rewriting keeps the names when there are none: every rewriting does, so
    # the least writing is the least over all rewritings.
    s = MState.of(2, [(1, 1), (1, 0)])
    assert same(s, MState.of(2, [(0, 0), (0, 1)])) and canonical(s) == MState.of(2, [(1, 0), (1, 1)])
    assert remove(MState.of(1, [(0, 0)]), 0, 0) == MState.of(1, [])
    assert identify(MState.of(2, [(0, 1), (1, 0), (1, 1)]), 0, 1) == MState.of(1, [(0, 0)] * 3)


def test_the_maps_to_and_from_the_sixth_seeds_states() -> None:
    named = MState.of(2, [(0, 1)], (0, 1))
    assert forget_names(named) == MState.of(2, [(0, 1)]) and forget_names(forget_names(named)).names is None
    assert name_terms(MState.of(2, [(0, 1)]), 1) == MState.of(2, [(0, 1)], (1, 1))
    assert forget_names(name_terms(MState.of(1, [(0, 0)]), 0)) == MState.of(1, [(0, 0)])
    with pytest.raises(ValueError):
        name_terms(named, 0)
    with pytest.raises(ValueError):
        name_terms(empty(), 0)
    with pytest.raises(ValueError):
        name_terms(MState.of(1, []), 1)


def test_the_cache_of_least_writings_can_be_emptied() -> None:
    canonical(MState.of(2, [(1, 1)]))
    assert forget_canonical_forms() >= 1
    assert forget_canonical_forms() == 0

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_changes.py`
- sha256: `18e76d5ca31e5d7b691a1ecf1b7bd5e4d53049c7b528767804ab5c8a63847431`
- words: 477

```python
from __future__ import annotations

import pytest

from fourteenth.leftover import leftover_merge, leftover_nothing, leftover_pair
from ninth.changes import Change as NinthChange
from ninth.changes import changes as changes_ninth
from sixteenth.changes import (
    KINDS,
    Change16,
    Kind,
    admissions_of,
    attempt_counts16,
    changes16,
    first_changes16,
    is_addition16,
    is_admission,
    is_direct_addition,
    perform16,
    raises_potential,
)
from sixteenth.leftover import admissible, admissions_of_writing, leftover_of16, other_relation, unadmitted_is_assertion
from sixteenth.state import RState, Reading, empty16


def test_change_shape() -> None:
    assert KINDS == (Kind.IDENTIFY, Kind.REMOVE, Kind.ADD_TERM, Kind.ADD_ASSERTION)
    with pytest.raises(ValueError, match="r or with s"):
        Change16(Kind.REMOVE, "t", 0, 0)
    with pytest.raises(ValueError, match="no relation"):
        Change16(Kind.ADD_TERM, "r")
    with pytest.raises(ValueError, match="only an assertion"):
        Change16(Kind.REMOVE, "r", 0, 0, True)
    admit = Change16(Kind.ADD_ASSERTION, "s", 0, 1, True)
    assert admit.additions == (0, 1) and admit.ninth() == NinthChange(Kind.ADD_ASSERTION, "s", 0, 1)
    assert Change16(Kind.ADD_TERM).additions == (1, 0) and Change16(Kind.IDENTIFY, "", 0, 1).additions == (0, 0)
    assert is_addition16(admit) and is_admission(admit) and not is_direct_addition(admit) and not raises_potential(admit)
    direct = Change16(Kind.ADD_ASSERTION, "r", 0, 0)
    assert is_direct_addition(direct) and raises_potential(direct) and raises_potential(Change16(Kind.REMOVE, "r", 0, 0))
    assert not raises_potential(Change16(Kind.IDENTIFY, "", 0, 1))
    rs = RState.of(2, [(0, 1)], [], [(0, 1)])
    assert admit.written(rs) == "admit aℓb into s" and direct.written(rs) == "add ara"


def test_changes_are_the_ninth_list_then_the_admissions() -> None:
    assert first_changes16() == (Change16(Kind.ADD_TERM),)
    rs = RState.of(2, [(0, 1)], [(1, 1)], [(0, 1), (1, 0)])
    listed = changes16(rs)
    ninth = changes_ninth(rs.state)
    assert [c.ninth() for c in listed[: len(ninth)]] == list(ninth)
    tail = listed[len(ninth) :]
    assert tail == admissions_of(0, 1)[:1] + admissions_of(1, 0)[:1] + admissions_of(0, 1)[1:] + admissions_of(1, 0)[1:]
    total, direct, admissions = attempt_counts16(rs)
    assert total == len(listed) and admissions == 4 and direct == 1 + 2 * 4
    assert attempt_counts16(empty16()) == (1, 1, 0)


def test_perform_each_kind() -> None:
    rs = RState.of(2, [(0, 1)], [], [(1, 0)])
    assert perform16(rs, Change16(Kind.ADD_TERM)).n == 3
    assert perform16(rs, Change16(Kind.ADD_ASSERTION, "s", 1, 1)).state.s == (0, 0, 0, 1)
    removed = perform16(rs, Change16(Kind.REMOVE, "r", 0, 1))
    assert removed.state.total_r == 0 and removed.recorded(0, 1) == 1 and removed.recorded(1, 0) == 1
    admitted = perform16(rs, Change16(Kind.ADD_ASSERTION, "r", 1, 0, True))
    assert admitted.state.r == (0, 1, 1, 0) and admitted.record_empty
    merged = perform16(rs, Change16(Kind.IDENTIFY, "", 0, 1))
    assert merged.n == 1 and merged.state.r == (1,) and merged.recorded(0, 0) == 1
    assert perform16(rs, Change16(Kind.IDENTIFY, "", 0, 1), Reading.DROP).record_empty
    assert perform16(RState.of(1, [(0, 0)], [], [(0, 0)]), Change16(Kind.REMOVE, "r", 0, 0), Reading.SET).recorded(0, 0) == 1


def test_leftover_writings_and_admissibility() -> None:
    rs = RState.of(2, [(0, 1)], [], [(1, 1)])
    assert leftover_of16(rs, Change16(Kind.ADD_TERM)) == leftover_nothing()
    assert leftover_of16(rs, Change16(Kind.REMOVE, "r", 0, 1)) == leftover_pair(0, 1)
    assert leftover_of16(rs, Change16(Kind.IDENTIFY, "", 0, 1)) == leftover_merge(0, 1)
    assert leftover_of16(rs, Change16(Kind.ADD_ASSERTION, "r", 1, 1, True)) == leftover_nothing()
    assert not admissible(leftover_pair(0, 1), rs) and admissible(leftover_pair(1, 1), rs)
    assert not admissible(leftover_merge(1, 1), rs) and not admissible(leftover_nothing(), rs)
    assert not admissible(leftover_pair(5, 5), rs)
    assert admissions_of_writing(leftover_pair(1, 1), rs) == admissions_of(1, 1)
    assert admissions_of_writing(leftover_pair(0, 1), rs) == ()
    assert not unadmitted_is_assertion(leftover_pair(0, 1))
    assert other_relation("r") == "s" and other_relation("s") == "r"
    # after the removal its own writing is admissible on the outcome
    out = perform16(rs, Change16(Kind.REMOVE, "r", 0, 1))
    assert admissible(leftover_pair(0, 1), out)

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_cost_reach.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_cost_reach.py`
- sha256: `73a33d058850ef9bad8af3ea7d01d9534ee578b365f8d088fd04bf63b7b6584d`
- words: 357

```python
from __future__ import annotations

from sixteenth.changes import Change16, Kind
from sixteenth.cost import GIVEN_POTENTIAL, cost16, cost_ninth, diag_mass, lowers_by_one, mass, potential, raises_by_one
from sixteenth.explore import explore16
from sixteenth.reach import (
    carries,
    carrying_maps,
    mass_ok,
    mutual16,
    reach_graph16,
    reachable16,
    reachable_by_search16,
    reachable_in_graph16,
    reachable_ninth,
)
from sixteenth.state import RState, empty16


def test_cost_is_the_potential() -> None:
    assert GIVEN_POTENTIAL == 0 and cost16(empty16()) == 0
    ara = RState.of(1, [(0, 0)])
    left = RState.of(1, [], [], [(0, 0)])
    assert cost16(ara) == 2 == cost_ninth(ara) and cost16(left) == 3 and cost_ninth(left) == 1
    assert potential(left) == 3 and mass(left) == 1 == mass(ara) and diag_mass(left) == 1
    off = RState.of(2, [(0, 1)], [], [(1, 0)])
    assert mass(off) == 2 and diag_mass(off) == 0
    remove = Change16(Kind.REMOVE, "r", 0, 0)
    admit = Change16(Kind.ADD_ASSERTION, "r", 0, 0, True)
    assert raises_by_one(ara, remove) and not lowers_by_one(ara, remove)
    assert lowers_by_one(left, admit) and not raises_by_one(left, admit)
    assert lowers_by_one(off, Change16(Kind.IDENTIFY, "", 0, 1)) and raises_by_one(off, Change16(Kind.ADD_TERM))


def test_criterion_on_the_headline_witnesses() -> None:
    one = RState.of(1, [])
    ara = RState.of(1, [(0, 0)])
    left = RState.of(1, [], [], [(0, 0)])
    assert reachable16(empty16(), one) and reachable16(empty16(), left) and not reachable16(one, empty16())
    assert reachable16(one, ara) and not reachable16(ara, one) and reachable_ninth(ara, one)
    assert reachable16(ara, left) and reachable16(left, ara) and mutual16(ara, left) and not mutual16(one, ara)
    assert mass_ok(one, ara) and not mass_ok(ara, one)
    assert carrying_maps(empty16(), one) == [()] and carrying_maps(ara, one) == []
    assert carrying_maps(one, ara) == [(0,)]
    # mass can only merge: an off-diagonal unit cannot become a diagonal one and back
    across = RState.of(2, [(0, 1)], [])
    diagonal = RState.of(2, [(0, 0)], [])
    assert reachable16(across, diagonal) and not reachable16(diagonal, across)
    # the two invariants hold and the criterion still refuses
    s = RState.of(2, [(0, 0), (0, 1)], [])
    t = RState.of(2, [(0, 0), (1, 1)], [])
    assert mass_ok(s, t) and not carries(s, t)


def test_criterion_agrees_with_search_on_a_small_bound() -> None:
    expl = explore16(empty16(), 2, 4)
    wide = explore16(empty16(), 2, 6)
    graph = reach_graph16(wide)
    states = list(expl.depth)
    for s in states:
        found = reachable_in_graph16(graph, s) & set(states)
        for t in states:
            assert reachable16(s, t) == (t in found)
            assert not reachable16(s, t) or reachable_ninth(s, t)
    seen = reachable_by_search16(RState.of(1, [(0, 0)]), 2, 3)
    assert RState.of(1, []) not in seen and RState.of(1, [], [(0, 0)]) in seen

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_evidence.py`
- sha256: `028f9a2ca09ec64eeae6cc317aff160e29a5fb9206bf4acdebf1231c2409c116`
- words: 1843

```python
from __future__ import annotations

import csv
import json
from pathlib import Path

import pytest

from sixteenth import __main__ as cli
from sixteenth import evidence
from sixteenth.changes import Change16, Kind
from sixteenth.evidence import (
    Plan,
    attempt_record,
    compare_with_ninth,
    ninth_ok,
    record_summary,
    records_ok,
    run_tag,
    write_all,
    write_alternatives,
    write_counts,
    write_given,
    write_log,
    write_reach,
    write_run,
)
from sixteenth.explore import attempt16, count_shortest_sequences16, explore16
from sixteenth.invariants import check_records
from sixteenth.reach import mass_ok, reachable16, reachable_ninth
from sixteenth.state import RState, add_assertion16, canonical16, empty16


def _block(doc: dict[str, object], key: str) -> dict[str, object]:
    """A nested block of a summary, typed."""
    inner = doc[key]
    assert isinstance(inner, dict)
    return inner

SMALL = Plan(
    bound=2,
    rounds=5,
    wide_bound=3,
    wide_rounds=5,
    two_term_rounds=5,
    log_bound=2,
    log_rounds=3,
    reach_bound=2,
    reach_rounds=3,
    reach_extra=2,
    alt_bound=2,
    alt_rounds=5,
    alt_reach_rounds=4,
    alt_reach_extra=2,
    layers_upto=4,
    count_upto=2,
    count_weight_upto=4,
)


def test_plan() -> None:
    assert Plan().bound == 3 and Plan().rounds == 8 and Plan().wide_bound == 4 and Plan().two_term_rounds == 10
    assert Plan().runs() == ((3, 8), (4, 7), (2, 10)) and SMALL.runs() == ((2, 5), (3, 5), (2, 5))
    assert run_tag(3, 4) == "bound3_rounds4"


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    reach = summary["reachability"]
    counts = summary["independent_counts"]
    given = summary["given"]
    alternatives = summary["alternatives"]
    assert isinstance(runs, dict) and isinstance(reach, dict) and isinstance(counts, dict)
    assert isinstance(given, dict) and isinstance(alternatives, dict)
    assert list(runs) == ["bound2_rounds5", "bound3_rounds5"]
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["admissions_attempted"] > 0 and run["results_with_a_record"] > 0
        assert run["frontier_entries"] == run["frontier_states"] > 0
        assert run["change_statements_holding_of_every_change"] == []
        assert "is_admission" in run["change_statements_that_do_not_follow"]
        assert "nothing_recorded" in run["statements_that_do_not_follow"]
    two = runs["bound2_rounds5"]
    assert two["results"] == 126 and two["two_term_rounds_equal_the_series"] is True
    assert two["results_by_terms"] == {"0": 1, "1": 22, "2": 103}
    assert two["rounds_agreeing_with_unbounded_series"] == [True, True, True]
    assert runs["bound3_rounds5"]["two_term_rounds_equal_the_series"] is None
    assert runs["bound3_rounds5"]["results"] == 167
    assert cli.reach_ok(reach) and reach["disagreements"] == []
    assert reach["ordered_pairs_this_seed_admits_and_the_ninth_refuses"] == []
    assert int(str(reach["ordered_pairs_the_ninth_admits_and_this_seed_refuses"])) > 0
    assert reach["results_that_reach_what_is_given"] == 1
    assert cli.counts_ok(counts) and counts["totals_by_terms"] == [1, 22, 351]
    assert counts["layers_without_bound"] == [1, 1, 3, 9, 33] and counts["ninth_layers_without_bound"] == [1, 1, 3, 8, 29]
    assert cli.given_ok(given)
    assert cli.alternatives_ok(alternatives)
    assert summary["attempts_in_full_log"] == 22

    names = {p.name for p in tmp_path.iterdir()}
    for run_ in ("bound2_rounds5", "bound3_rounds5"):
        for stem in ("results", "frontier", "rounds", "follows"):
            assert f"{stem}_{run_}.csv" in names
    assert {"reach_bound2_rounds3.csv", "attempts_bound2_rounds3.jsonl", "given.json", "counts.csv", "alternatives.json", "summary.json", "MANIFEST.sha256"} <= names

    with (tmp_path / "results_bound2_rounds5.csv").open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    assert len(rows) == 126 and rows[0]["state"] == "0::|#" and rows[0]["written"] == "no terms; asserted nothing; recorded nothing"
    assert rows[1]["written"] == "terms a; asserted nothing; recorded nothing" and rows[1]["round_first_reached"] == "1"
    assert all(row["fewest_changes_by_formula"] == row["round_first_reached"] for row in rows)
    assert all(row["reached_from_what_is_given"] == "1" for row in rows)
    assert all(row["shortest_sequences_exact_within_bound"] == "1" for row in rows)
    assert all((row["ninth_seed_cost_of_the_state"] == row["fewest_changes_by_formula"]) == (row["nothing_recorded"] == "1") for row in rows)
    recorded = next(row for row in rows if row["nothing_recorded"] == "0")
    assert recorded["round_first_reached"] == "3" and recorded["leftovers_recorded"] == "1"
    with (tmp_path / "attempts_bound2_rounds3.jsonl").open(encoding="utf-8") as handle:
        records = [json.loads(line) for line in handle]
    first = records[0]
    assert first["state"] == "0::|#" and first["change"] == "add a term" and first["leftover"] == "nothing" and first["performed"]
    assert first["outcome"] == "1::|#" and first["adds"] == [1, 0] and not first["admits_a_leftover"]
    assert first["leftover_admissible_on_the_outcome"] is False
    assert any(r["beyond_bound"] and r["outcome"] is None and r["leftover_admissible_on_the_outcome"] is None for r in records)
    with (tmp_path / "reach_bound2_rounds3.csv").open(encoding="utf-8", newline="") as handle:
        reach_rows = list(csv.DictReader(handle))
    assert all(row["criterion_agrees_with_search"] == "1" for row in reach_rows)
    assert reach_rows[0]["has_a_term"] == "0" and reach_rows[0]["results_reaching_it"] == "1"
    with (tmp_path / "rounds_bound2_rounds5.csv").open(encoding="utf-8", newline="") as handle:
        round_rows = list(csv.DictReader(handle))
    assert [r["new_results_with_at_most_two_terms_by_the_series"] for r in round_rows] == ["1", "1", "3", "8", "28", "85"]
    assert [r["new_results_with_one_term_by_closed_form"] for r in round_rows] == ["0", "1", "2", "4", "6", "9"]
    assert [r["new_results_of_the_ninth_seed_within_bound"] for r in round_rows] == ["1", "1", "3", "7", "24", "65"]
    assert round_rows[5]["new_results_without_bound_by_the_series"] == ""
    with (tmp_path / "counts.csv").open(encoding="utf-8", newline="") as handle:
        count_rows = list(csv.DictReader(handle))
    one_two = next(r for r in count_rows if r["terms"] == "1" and r["weight (both totals plus twice the record)"] == "2")
    assert one_two["results"] == "4" and one_two["results by the one-term closed form"] == "4"
    assert one_two["results with an empty record"] == one_two["ninth seed results (the same weight, no record)"] == "3"
    two_three = next(r for r in count_rows if r["terms"] == "2" and r["weight (both totals plus twice the record)"] == "3")
    assert two_three["results"] == "76" and two_three["product of the ninth count and the record count"] == "68"
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given_doc["changes"] == ["add a term"] and given_doc["the_first_change_can_only_add_a_term"]
    assert given_doc["same_relation"]["is_the_identity"] and given_doc["same_relation"]["after_removing_ara"] == "terms a; asserted nothing; recorded aℓa"
    assert given_doc["other_relation"]["after_admitting_into_s"] == "terms a; asserted asa; recorded nothing"
    assert given_doc["other_relation"]["after_adding_asa_directly"] == "terms a; asserted asa; recorded aℓa"
    assert given_doc["mass"]["ara_reaches_the_one_term_state_under_the_ninth_criterion"] and not given_doc["mass"]["ara_reaches_the_one_term_state_here"]
    assert given_doc["admission_costs_three"]["route_by_admission_add_term_add_remove_admit"] == [0, 1, 2, 3, 2]
    assert given_doc["cycles"]["the_ninth_add_then_remove_is_a_cycle_here"] is False
    assert given_doc["set_reading"]["is_the_identity_under_the_set_reading"] is False
    assert given_doc["set_reading"]["is_the_identity_under_the_count_reading"] is True
    assert given_doc["the_fourteenth_witness"]["leftover_of_removing_arb_admitted_into_s"] == "terms a b; asserted asb(2); recorded nothing"
    assert given_doc["exchange_keeps_the_record"] and given_doc["direct_additions_that_change_the_record"] == []
    alt_doc = json.loads((tmp_path / "alternatives.json").read_text(encoding="utf-8"))
    assert alt_doc["set"]["same_relation_identity_failures"] > 0 and alt_doc["drop"]["same_relation_identity_failures"] == 0
    assert alt_doc["set"]["first_identity_failure"] and alt_doc["drop"]["first_identity_failure"] is None
    assert alt_doc["drop"]["reachability"]["ninth_criterion_disagreements_with_search"] == 0
    assert alt_doc["count"]["results"] == alt_doc["drop"]["results"] > alt_doc["set"]["results"]


def test_write_run_with_zero_rounds(tmp_path: Path) -> None:
    run = write_run(tmp_path, 2, 0, SMALL)
    assert run["results"] == 1 and run["the_first_round_is_the_one_term_state_alone"] is None
    assert run["rounds_agreeing_with_unbounded_series"] == [True] and _block(run, "records")["checked"] == 0
    assert not cli.run_ok(run)


def test_write_run_beyond_the_layer_bound(tmp_path: Path) -> None:
    run = write_run(tmp_path, 2, 3, Plan(layers_upto=2))
    assert run["rounds_agreeing_with_unbounded_series"] == [True, True, True]


def test_compare_with_ninth_notices_every_difference() -> None:
    expl = explore16(empty16(), 2, 4)
    sequences = count_shortest_sequences16(expl)
    good = compare_with_ninth(expl, sequences)
    assert ninth_ok(good) and int(str(good["results_with_a_record"])) > 0
    ara = canonical16(RState.of(1, [(0, 0)]))
    sequences[ara] += 1
    seq_off = compare_with_ninth(expl, sequences)
    assert seq_off["empty_record_results_are_the_ninth_results"] and seq_off["sequence_disagreements"] and not ninth_ok(seq_off)
    sequences[ara] -= 1
    expl.depth[ara] = 9
    round_off = compare_with_ninth(expl, sequences)
    assert round_off["round_disagreements"] and not ninth_ok(round_off)
    del expl.depth[ara]
    del sequences[ara]
    missing = compare_with_ninth(expl, sequences)
    assert missing["missing_results"] and not ninth_ok(missing)
    stray = canonical16(RState.of(1, [(0, 0)] * 9))
    expl.depth[stray] = 4
    sequences[stray] = 1
    extra = compare_with_ninth(expl, sequences)
    assert extra["extra_results"] and not ninth_ok(extra)


def test_records_ok_and_summary() -> None:
    expl = explore16(empty16(), 2, 3)
    block = record_summary(check_records(expl))
    assert records_ok(block) and int(str(block["checked"])) > 0
    assert not records_ok({**block, "mass_fell": ["x"]})
    assert not records_ok({"checked": 0})


def test_write_run_records_disagreements(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "one_term_round_count", lambda k: -1)
    run = write_run(tmp_path, 2, 3, SMALL)
    assert run["one_term_closed_form_mismatches"] and not run["one_term_rounds_equal_closed_form"] and not cli.run_ok(run)
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "two_term_round_count16", lambda k: -1)
    run = write_run(tmp_path, 2, 3, SMALL)
    assert run["two_term_rounds_equal_the_series"] is False and not cli.run_ok(run)


def test_reach_reports_disagreements(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    plan = Plan(reach_bound=2, reach_rounds=4, reach_extra=2)
    honest = write_reach(tmp_path, plan)
    assert cli.reach_ok(honest)
    assert int(str(honest["ordered_pairs_the_two_mass_invariants_admit_and_the_criterion_refuses"])) > 0
    monkeypatch.setattr(evidence, "reachable_in_graph16", lambda graph, s: {s})
    got = write_reach(tmp_path, plan)
    assert not got["criterion_agrees_with_search"] and got["disagreements"] and not cli.reach_ok(got)
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "reachable_ninth", lambda s, t: False)
    got = write_reach(tmp_path, plan)
    assert got["ordered_pairs_this_seed_admits_and_the_ninth_refuses"] and not cli.reach_ok(got)
    assert got["ordered_pairs_the_ninth_admits_and_this_seed_refuses"] == 0


def test_mass_invariant_count_includes_pairs_the_ninth_refuses(tmp_path: Path) -> None:
    """The two mass invariants are mass and diagonal mass, not the ninth's criterion.

    A term with nothing asserted and nothing recorded has mass 0, so the
    invariants admit the empty state, and the carrying criterion refuses it
    because no map sends a term into no terms. The ninth's criterion refuses
    that pair too. The published count must still include it.
    """
    plan = Plan(reach_bound=2, reach_rounds=3, reach_extra=1)
    got = write_reach(tmp_path, plan)
    states = list(explore16(empty16(), plan.reach_bound, plan.reach_rounds).depth)
    expected = sum(1 for s in states for t in states if mass_ok(s, t) and not reachable16(s, t))
    ninth_filtered = sum(
        1
        for s in states
        for t in states
        if mass_ok(s, t) and reachable_ninth(s, t) and not reachable16(s, t)
    )
    assert expected > ninth_filtered
    assert got["ordered_pairs_the_two_mass_invariants_admit_and_the_criterion_refuses"] == expected


def test_counts_notice_a_wrong_closed_form_or_part(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "one_term_round_count", lambda k: 0)
    counts = write_counts(tmp_path, SMALL)
    assert counts["one_term_closed_form_mismatches"] and not cli.counts_ok(counts)
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "ninth_part", lambda n, d: ([0] * (d + 1), [1] * (d + 1)))
    counts = write_counts(tmp_path, SMALL)
    assert counts["empty_record_count_mismatches"] == ["0", "1", "2"] and not cli.counts_ok(counts)
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "product_count16", lambda n, d: [0] * (d + 1))
    counts = write_counts(tmp_path, SMALL)
    assert not counts["product_equals_count_for_at_most_one_term"] and not cli.counts_ok(counts)


def test_given_notices_a_broken_witness(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    good = write_given(tmp_path)
    assert cli.given_ok(good)
    monkeypatch.setattr(evidence, "first_changes16", lambda: (Change16(Kind.ADD_TERM), Change16(Kind.ADD_TERM)))
    assert not cli.given_ok(write_given(tmp_path))
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "admit16", add_assertion16)
    broken = write_given(tmp_path)
    assert not broken["same_relation_is_the_identity"] and not cli.given_ok(broken)
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "reachable16", lambda s, t: True)
    assert not cli.given_ok(write_given(tmp_path))


def test_alternatives_notice_a_wrong_reading(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    plan = Plan(alt_bound=2, alt_rounds=5, alt_reach_rounds=4, alt_reach_extra=2)
    good = write_alternatives(tmp_path, plan)
    assert cli.alternatives_ok(good)
    monkeypatch.setattr(evidence, "cost16", lambda rs: -1)
    got = write_alternatives(tmp_path, plan)
    assert not _block(got, "set")["round_equals_potential_for_every_result"] and _block(got, "set")["round_potential_mismatches"]
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "admit16", add_assertion16)
    got = write_alternatives(tmp_path, plan)
    assert int(str(_block(got, "drop")["same_relation_identity_failures"])) > 0 and not cli.alternatives_ok(got)


def test_write_log_and_attempt_record(tmp_path: Path) -> None:
    assert write_log(tmp_path, SMALL) == 22
    s = RState.of(2, [(0, 1)], [], [(1, 0)])
    rec = attempt_record(attempt16(s, Change16(Kind.ADD_ASSERTION, "s", 1, 0, True), 3), 1)
    assert rec["admits_a_leftover"] and rec["leftover"] == "nothing" and rec["relation"] == "s" and rec["adds"] == [0, 1]
    assert rec["leftover_admissible_on_the_outcome"] is False
    removal = attempt_record(attempt16(s, Change16(Kind.REMOVE, "r", 0, 1), 3), 1)
    assert removal["leftover"] == "0ℓ1" and removal["leftover_admissible_on_the_outcome"] is True


def test_the_checks_fail_when_a_number_is_wrong() -> None:
    ninth: dict[str, object] = {
        "empty_record_results_are_the_ninth_results": True,
        "extra_results": [],
        "missing_results": [],
        "round_disagreements": [],
        "sequence_disagreements": [],
    }
    records: dict[str, object] = {"checked": 5, **{name: [] for name in (
        "potential_not_moved_by_one", "direction_mismatch", "mass_fell", "diagonal_mass_fell",
        "same_relation_not_identity", "other_relation_same_as_start", "other_relation_same_as_direct",
        "admission_left_something", "writing_not_the_fourteenth", "unadmitted_asserted",
        "admissions_not_recorded", "round_not_potential",
    )}}  # fmt: skip
    good: dict[str, object] = {
        "explored_equals_independent_count": True,
        "rounds_agreeing_with_unbounded_series": [True, True],
        "one_term_rounds_equal_closed_form": True,
        "two_term_rounds_equal_the_series": None,
        "the_first_round_is_the_one_term_state_alone": True,
        "attempts_equal_formula": True,
        "admissions_equal_formula": True,
        "frontier_entries_are_1_per_state_with_N_terms": True,
        "records": records,
        "results_with_a_two_change_cycle": 6,
        "results_with_a_term": 6,
        "results": 7,
        "results_with_exact_sequence_count": 7,
        "results_that_reach_what_is_given": 1,
        "results_reached_from_what_is_given": 7,
        "ninth_derivation": ninth,
        "statements_holding_in_every_result": [],
    }
    assert cli.run_ok(good)
    for key, wrong in (
        ("explored_equals_independent_count", False),
        ("rounds_agreeing_with_unbounded_series", [True, False]),
        ("the_first_round_is_the_one_term_state_alone", False),
        ("results_with_a_two_change_cycle", 5),
        ("results_that_reach_what_is_given", 2),
        ("statements_holding_in_every_result", ["nothing_recorded"]),
        ("records", {**records, "mass_fell": ["x"]}),
        ("ninth_derivation", {**ninth, "missing_results": ["x"]}),
    ):
        assert not cli.run_ok({**good, key: wrong}), key
    reach: dict[str, object] = {
        "criterion_agrees_with_search": True,
        "ordered_pairs_this_seed_admits_and_the_ninth_refuses": [],
        "ordered_pairs_the_ninth_admits_and_this_seed_refuses": 3,
        "results_that_reach_what_is_given": 1,
    }
    assert cli.reach_ok(reach) and not cli.reach_ok({**reach, "ordered_pairs_the_ninth_admits_and_this_seed_refuses": 0})
    counts: dict[str, object] = {
        "empty_record_counts_are_the_ninth_counts": True,
        "one_term_closed_form_mismatches": [],
        "product_equals_count_for_at_most_one_term": True,
        "count_exceeds_product_for_two_or_more_terms": True,
    }
    assert cli.counts_ok(counts) and not cli.counts_ok({**counts, "count_exceeds_product_for_two_or_more_terms": False})
    given: dict[str, object] = {
        "changes_on_the_empty_state": 1,
        "of_which_add_a_term": 1,
        "same_relation_is_the_identity": True,
        "other_relation_is_new": True,
        "leftover_of_r_admitted_into_s": True,
        "ninth_criterion_fails_on_ara": True,
        "set_reading_breaks_the_identity": True,
        "direct_additions_that_change_the_record": 0,
    }
    assert cli.given_ok(given) and not cli.given_ok({**given, "other_relation_is_new": False})
    alt_reach = {"ninth_criterion_disagreements_with_search": 0, "carrying_criterion_disagreements_with_search": 4}
    alternatives: dict[str, object] = {
        "set": {"explored_equals_independent_count": True, "same_relation_identity_failures": 2, "reachability": {**alt_reach, "ninth_criterion_disagreements_with_search": 1, "carrying_criterion_disagreements_with_search": 1}},
        "drop": {"explored_equals_independent_count": True, "same_relation_identity_failures": 0, "reachability": alt_reach},
    }
    assert cli.alternatives_ok(alternatives)
    assert not cli.alternatives_ok({**alternatives, "drop": {**alternatives["drop"], "same_relation_identity_failures": 1}})  # type: ignore[dict-item]
    drop_agrees = {**alternatives["drop"], "reachability": {**alt_reach, "carrying_criterion_disagreements_with_search": 0}}  # type: ignore[dict-item]
    assert not cli.alternatives_ok({**alternatives, "drop": drop_agrees})


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        "--out", str(tmp_path), "--bound", "2", "--rounds", "5", "--wide-bound", "2", "--wide-rounds", "5",
        "--two-term-rounds", "5", "--log-bound", "2", "--log-rounds", "2", "--reach-bound", "2", "--reach-rounds", "3",
        "--reach-extra", "2", "--alt-bound", "2", "--alt-rounds", "5", "--alt-reach-rounds", "4", "--alt-reach-extra", "2",
        "--layers-upto", "3", "--count-upto", "2", "--count-weight-upto", "3",
    ]  # fmt: skip
    assert cli.main(args) == 0
    out = capsys.readouterr().out
    assert "checks pass" in out and "FAIL" not in out and "alternatives: checks pass" in out
    assert cli.main([*args, "--check"]) == 0
    assert "check: identical" in capsys.readouterr().out
    (tmp_path / "counts.csv").write_text("changed\n", encoding="utf-8")
    assert cli.main([*args, "--check"]) == 1
    assert "differs: counts.csv" in capsys.readouterr().out


def test_a_failing_check_is_reported(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "run_ok", lambda run: False)
    args = [
        "--out", str(tmp_path), "--bound", "2", "--rounds", "3", "--wide-bound", "2", "--wide-rounds", "3",
        "--two-term-rounds", "3", "--log-bound", "2", "--log-rounds", "1", "--reach-bound", "2", "--reach-rounds", "2",
        "--reach-extra", "1", "--alt-bound", "2", "--alt-rounds", "3", "--alt-reach-rounds", "2", "--alt-reach-extra", "1",
        "--layers-upto", "2", "--count-upto", "1", "--count-weight-upto", "2",
    ]  # fmt: skip
    assert cli.main(args) == 1
    assert "FAIL" in capsys.readouterr().out

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_explore.py`
- sha256: `fd2635a81b92d7d6e29235b99c2d38bf95c241ca270cd08e4b46daea252624b9`
- words: 506

```python
from __future__ import annotations

import pytest

from fourteenth.leftover import leftover_nothing
from ninth.explore import explore as explore_ninth
from ninth.state import empty
from sixteenth.changes import Change16, Kind
from sixteenth.explore import (
    Exit16,
    attempt16,
    count_shortest_sequences16,
    cycle16,
    explore16,
    order16,
    performed16,
    returns_in_two,
    sequences_exact16,
)
from sixteenth.state import RState, Reading, canonical16, empty16


def test_explore_small() -> None:
    expl = explore16(empty16(), 2, 6)
    assert len(expl.depth) == 386 and expl.new_per_round == [1, 1, 3, 8, 28, 85, 260]
    assert expl.last_new_round == 6 and expl.start == empty16() and expl.reading is Reading.COUNT
    assert expl.attempts_per_round[0] == 0 and expl.attempts_per_round[-1] > 0
    assert expl.admissions_per_round[-1] > 0 and expl.admissions_per_round[3] == 0
    assert expl.awaiting and all(expl.depth[s] == 6 for s in expl.awaiting)
    assert all(isinstance(e, Exit16) and e.change == Change16(Kind.ADD_TERM) for e in expl.frontier)
    assert {s.state for s in expl.depth if s.record_empty} == set(explore_ninth(empty(), 2, 6).depth)
    assert all(r == s.potential for s, r in expl.depth.items())
    with pytest.raises(ValueError, match="below the start"):
        explore16(RState.of(3, []), 2, 1)
    with pytest.raises(ValueError, match="at least one term"):
        explore16(empty16(), 0, 1)
    with pytest.raises(ValueError, match="not negative"):
        explore16(empty16(), 2, -1)


def test_log_and_attempts() -> None:
    expl = explore16(empty16(), 2, 3, keep_log=True)
    assert expl.log and expl.log[0].leftover == leftover_nothing() and expl.log[0].change == Change16(Kind.ADD_TERM)
    kinds = {rec.leftover.kind for rec in expl.log}
    assert kinds == {"nothing", "pair", "merge"}
    beyond = attempt16(RState.of(2, []), Change16(Kind.ADD_TERM), 2)
    assert beyond.beyond and beyond.outcome is None
    inside = attempt16(RState.of(1, [(0, 0)]), Change16(Kind.REMOVE, "r", 0, 0), 2)
    assert inside.outcome == canonical16(RState.of(1, [], [], [(0, 0)])) and inside.leftover.kind == "pair"


def test_performed_and_sequences() -> None:
    expl = explore16(empty16(), 2, 5)
    steps = list(performed16(expl))
    assert steps[0][0] == empty16() and steps[0][1] == Change16(Kind.ADD_TERM)
    assert all(expl.depth[s] < 5 for s, _c, _raw, _out in steps)
    assert all(canonical16(raw) == out for _s, _c, raw, out in steps)
    sequences = count_shortest_sequences16(expl)
    assert sequences[empty16()] == 1 and sequences[RState.of(1, [])] == 1
    assert sequences[canonical16(RState.of(1, [], [], [(0, 0)]))] == 2  # add ara or asa, then remove it
    assert all(sequences_exact16(expl, s) for s in expl.depth)
    assert all(c >= 1 for c in sequences.values())


def test_sequences_refuse_a_broken_exploration(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore16(empty16(), 2, 3)
    one = RState.of(1, [])
    expl.depth[one] = 5
    with pytest.raises(ValueError, match="more than one"):
        count_shortest_sequences16(expl)
    expl = explore16(empty16(), 2, 3)
    # a change that raises the round while the rule says it does not raise the potential is refused
    monkeypatch.setattr("sixteenth.explore.raises_potential", lambda c: False)
    with pytest.raises(ValueError, match="does not raise the potential"):
        count_shortest_sequences16(expl)


def test_cycles() -> None:
    assert cycle16(empty16()) is None and not returns_in_two(empty16())
    one = RState.of(1, [])
    found = cycle16(one)
    assert found is not None and found[0] == Change16(Kind.ADD_TERM) and found[1].kind is Kind.IDENTIFY
    ara = RState.of(1, [(0, 0)])
    found = cycle16(ara)
    assert found is not None and found[0] == Change16(Kind.REMOVE, "r", 0, 0) and found[1].admits
    asa = RState.of(1, [], [(0, 0)])
    found = cycle16(asa)
    assert found is not None and found[0].rel == "s" and found[1].rel == "s"
    assert returns_in_two(one) and returns_in_two(ara) and returns_in_two(asa)
    assert returns_in_two(RState.of(2, [(0, 1)], [(1, 1)], [(0, 0)]))
    assert order16(one) == (1, (0,), (0,), (0,))


def test_unchosen_readings_explore() -> None:
    as_set = explore16(empty16(), 2, 5, reading=Reading.SET)
    drop = explore16(empty16(), 2, 5, reading=Reading.DROP)
    chosen = explore16(empty16(), 2, 5)
    assert len(as_set.depth) < len(chosen.depth) == len(drop.depth)
    assert as_set.reading is Reading.SET and drop.reading is Reading.DROP

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_follows_invariants.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_follows_invariants.py`
- sha256: `6fd3d96073d2700e3af6cab9fd0dd766de931261fb65c679aab970f85d704fab`
- words: 465

```python
from __future__ import annotations

import pytest

from fourteenth.leftover import leftover_nothing, leftover_pair
from sixteenth import invariants
from sixteenth.changes import Change16, Kind, changes16
from sixteenth.explore import explore16
from sixteenth import follows
from sixteenth.follows import (
    CHANGE_STATEMENTS,
    RECORD_STATEMENTS,
    STATEMENTS16,
    change_verdicts,
    every_recorded_pair_unasserted,
    is_admission,
    leaves_admissible,
    nothing_recorded,
    on_state,
    some_recorded_pair_asserted,
    something_recorded,
    verdicts16,
)
from sixteenth.invariants import RecordCheck, check_records
from sixteenth.state import RState, add_assertion16, admit16, empty16


def test_record_statements() -> None:
    plain = RState.of(1, [(0, 0)])
    recorded = RState.of(1, [(0, 0)], [], [(0, 0)])
    unasserted = RState.of(1, [], [], [(0, 0)])
    assert nothing_recorded(plain) and not something_recorded(plain) and every_recorded_pair_unasserted(plain)
    assert something_recorded(recorded) and some_recorded_pair_asserted(recorded) and not every_recorded_pair_unasserted(recorded)
    assert not some_recorded_pair_asserted(unasserted) and every_recorded_pair_unasserted(unasserted)
    assert len(RECORD_STATEMENTS) == 4 and len(STATEMENTS16) > 4
    assert "STATEMENTS16" in follows.__all__ and "STATEMENTS" not in follows.__all__
    read = on_state(lambda s: s.n == 1)
    assert read(plain) and not read(empty16())


def test_verdicts_on_states_and_changes() -> None:
    expl = explore16(empty16(), 2, 5)
    found = verdicts16(expl)
    assert found and all(not v.follows_within_bound for v in found)
    by_name = {v.statement: v for v in found}
    assert by_name["nothing_recorded"].in_given and by_name["nothing_recorded"].independent
    assert by_name["something_recorded"].holds_round == 3 and by_name["something_recorded"].fails_round == 0
    changes_found = change_verdicts(expl)
    names = [v.name for v in changes_found]
    assert names == [name for name, _ in CHANGE_STATEMENTS]
    by = {v.name: v for v in changes_found}
    assert all(not v.follows for v in changes_found)
    assert by["is_assertion_writing"].holds_at is None and by["is_assertion_writing"].fails_at is not None
    assert by["is_admission"].holds_at is not None and by["leaves_admissible"].holds_at is not None
    rs = RState.of(1, [(0, 0)])
    writing = leftover_pair(0, 0)
    assert leaves_admissible(rs, Change16(Kind.REMOVE, "r", 0, 0), writing)
    assert not leaves_admissible(rs, Change16(Kind.ADD_TERM), leftover_nothing())
    assert is_admission(rs, Change16(Kind.ADD_ASSERTION, "r", 0, 0, True), leftover_nothing())


def _nonempty(check: RecordCheck) -> set[str]:
    return {k for k, v in check.__dict__.items() if isinstance(v, list) and v}


def test_check_records_is_clean_and_every_field_bites(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore16(empty16(), 2, 4)
    clean = check_records(expl)
    assert clean.checked > 0 and clean.raised > clean.lowered > 0 and clean.admissions > 0
    assert _nonempty(clean) == set()

    monkeypatch.setattr(invariants, "potential", lambda rs: 0)
    assert {"potential_not_moved_by_one", "round_not_potential"} <= _nonempty(check_records(expl))
    monkeypatch.undo()
    monkeypatch.setattr(invariants, "raises_potential", lambda c: True)
    assert "direction_mismatch" in _nonempty(check_records(expl))
    monkeypatch.undo()
    monkeypatch.setattr(invariants, "mass", lambda rs: -(rs.state.m + rs.record_total))
    assert "mass_fell" in _nonempty(check_records(expl))
    monkeypatch.undo()
    monkeypatch.setattr(invariants, "diag_mass", lambda rs: -rs.diagonal_mass)
    assert "diagonal_mass_fell" in _nonempty(check_records(expl))
    monkeypatch.undo()
    monkeypatch.setattr(invariants, "admit16", add_assertion16)
    assert "same_relation_not_identity" in _nonempty(check_records(expl))
    monkeypatch.undo()
    monkeypatch.setattr(invariants, "canonical16", lambda rs: rs.n)
    assert "other_relation_same_as_start" in _nonempty(check_records(expl))
    monkeypatch.undo()
    monkeypatch.setattr(invariants, "add_assertion16", admit16)
    assert "other_relation_same_as_direct" in _nonempty(check_records(expl))
    monkeypatch.undo()
    monkeypatch.setattr(invariants, "leftover_of16", lambda s, c: leftover_pair(0, 0))
    assert {"admission_left_something", "writing_not_the_fourteenth"} <= _nonempty(check_records(expl))
    monkeypatch.undo()
    monkeypatch.setattr("fourteenth.leftover.LeftWriting.is_assertion", lambda self: True)
    assert "unadmitted_asserted" in _nonempty(check_records(expl))
    monkeypatch.undo()

    def extra(rs: RState) -> tuple[Change16, ...]:
        listed = changes16(rs)
        return (*listed, Change16(Kind.ADD_ASSERTION, "r", 0, 0, True)) if rs.n >= 1 else listed

    monkeypatch.setattr(invariants, "changes16", extra)
    assert "admissions_not_recorded" in _nonempty(check_records(expl))
    monkeypatch.undo()

    def missing(rs: RState) -> tuple[Change16, ...]:
        return tuple(c for c in changes16(rs) if not c.admits)

    monkeypatch.setattr(invariants, "changes16", missing)
    assert "admissions_not_recorded" in _nonempty(check_records(expl))
    monkeypatch.undo()

    def out_of_range(rs: RState) -> tuple[Change16, ...]:
        return (*changes16(rs), Change16(Kind.ADD_ASSERTION, "r", 7, 7, True))

    monkeypatch.setattr(invariants, "changes16", out_of_range)
    assert "admissions_not_recorded" in _nonempty(check_records(expl))

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_launchers.py`
- sha256: `bca2b13fabc4d9b3b0e1dd0c8962740a761081a9b67fbbea6e9860293741d0c7`
- words: 70

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

UNIQUE_FLAG = {"generate_sixteenth.py": "--alt-reach-extra", "lean_report_sixteenth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_sixteenth.py", "lean_report_sixteenth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "sixteenth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_leanreport.py`
- sha256: `78d45326094153a3ade1f18fb2a99e47aa8ef72fd4921b96911aecda6acef521`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from sixteenth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Sixteenth.t' does not depend on any axioms\r\n\r\n'Seed.Sixteenth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Sixteenth").mkdir(parents=True)
    (root / "Sixteenth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Sixteenth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Sixteenth/Axioms.lean):\n'Seed.Sixteenth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Sixteenth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "sixteenth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_orbits.py`
- sha256: `c45c6cadb28c0b6148273d99bf426d602eccb811dee42320a23a2ce6bb64517a`
- words: 250

```python
from __future__ import annotations

import pytest

from ninth.orbits import count_results as count_results_ninth
from sixteenth.explore import explore16
from sixteenth.orbits import (
    _averaged,
    count_results16,
    counts_within16,
    layer_counts16,
    ninth_part,
    one_term_round_count,
    product_count16,
    two_term_round_count16,
)
from sixteenth.state import Reading, empty16


def test_counts_match_the_exploration() -> None:
    expl = explore16(empty16(), 2, 6)
    by: dict[str, int] = {}
    for s, r in expl.depth.items():
        by[f"{s.n}/{r - s.n}"] = by.get(f"{s.n}/{r - s.n}", 0) + 1
    assert by == counts_within16(2, 6)
    assert counts_within16(2, 6)["2/4"] == 248 and counts_within16(3, 6)["3/3"] > 0
    as_set = explore16(empty16(), 2, 6, reading=Reading.SET)
    by_set: dict[str, int] = {}
    for s, r in as_set.depth.items():
        by_set[f"{s.n}/{r - s.n}"] = by_set.get(f"{s.n}/{r - s.n}", 0) + 1
    assert by_set == counts_within16(2, 6, Reading.SET)
    assert count_results16(2, 4, Reading.DROP) == count_results16(2, 4)


def test_record_free_part_is_the_ninth_count() -> None:
    for n in range(4):
        ours, theirs = ninth_part(n, 6)
        assert ours == theirs == count_results_ninth(n, 6)
    assert count_results16(0, 3) == [1, 0, 0, 0]
    assert layer_counts16(6) == [1, 1, 3, 9, 33, 126, 534]
    assert layer_counts16(4, None) == [1, 1, 3, 8, 29]


def test_closed_forms_and_the_product() -> None:
    assert [one_term_round_count(k) for k in range(7)] == [0, 1, 2, 4, 6, 9, 12]
    assert [count_results16(1, 5)[w] for w in range(6)] == [one_term_round_count(w + 1) for w in range(6)]
    assert [two_term_round_count16(k) for k in range(4)] == [1, 1, 3, 8]
    assert two_term_round_count16(6) == 260
    assert product_count16(1, 4) == count_results16(1, 4)
    assert product_count16(2, 4) == [1, 4, 22, 68, 216] and count_results16(2, 4) == [1, 4, 22, 76, 248]
    with pytest.raises(ValueError):
        one_term_round_count(-1)
    with pytest.raises(ValueError):
        two_term_round_count16(-1)
    with pytest.raises(ValueError):
        count_results16(-1, 2)
    with pytest.raises(ArithmeticError):
        _averaged([1], 2)

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_state.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixteenth_state.py`
- sha256: `75f0963a42ca2b4ffa0ed599663340eacdb3905cf8d0e37b5bb29af268f7c2db`
- words: 552

```python
from __future__ import annotations

import pytest

from fourth.state import MState
from ninth.state import DState, empty
from sixteenth.state import (
    RState,
    Reading,
    add_assertion16,
    add_term16,
    admit16,
    canonical16,
    empty16,
    forget_canonical_forms16,
    has_term16,
    identify16,
    of_ninth,
    remove16,
    rewrite16,
    same16,
    swap16,
    to_ninth,
    written16,
)


def test_empty_beginning() -> None:
    start = empty16()
    assert start.n == 0 and start.size == 0 and start.potential == 0 and start.mass == 0
    assert start.record_empty and start.recorded_pairs == () and start.diagonal_mass == 0
    assert written16(start) == "no terms; asserted nothing; recorded nothing"
    assert start.key() == "0::|#" and not has_term16(start)
    assert to_ninth(start) == empty() and of_ninth(empty()) == start


def test_state_shape_is_checked() -> None:
    with pytest.raises(ValueError, match="over the terms"):
        RState(DState.of(1, [], []), MState(2, (0,) * 4))
    with pytest.raises(ValueError, match="no names"):
        RState(DState.of(1, [], [], (0, 0)), MState(1, (0,)))
    with pytest.raises(ValueError, match="no names"):
        of_ninth(DState.of(1, [], [], (0, 0)))


def test_written_and_measures() -> None:
    rs = RState.of(2, [(0, 1)], [(1, 0)], [(0, 1), (0, 1), (1, 1)])
    assert written16(rs) == "terms a b; asserted arb bsa; recorded aℓb(2) bℓb"
    assert rs.size == 4 and rs.record_total == 3 and rs.potential == 10 and rs.mass == 5
    assert rs.diagonal_mass == 1 and rs.pair_mass(0, 1) == 3 and rs.pair_mass(1, 0) == 1
    assert rs.recorded(0, 1) == 2 and rs.has_leftover(1, 1) and not rs.has_leftover(0, 0)
    assert rs.recorded_pairs == ((0, 1), (1, 1)) and not rs.record_empty
    assert rs.key() == "2::0-1*1|1-0*1#0-1*2.1-1*1" and rs.written() == written16(rs)


def test_the_five_operations() -> None:
    one = RState.of(1, [])
    ara = add_assertion16(one, "r", 0, 0)
    assert ara == RState.of(1, [(0, 0)]) and ara.record_empty
    left = remove16(ara, "r", 0, 0)
    assert left == RState.of(1, [], [], [(0, 0)]) and left.potential == 3 and left.mass == 1
    assert admit16(left, "r", 0, 0) == ara
    assert admit16(left, "s", 0, 0) == RState.of(1, [], [(0, 0)])
    with pytest.raises(ValueError, match="recorded leftover"):
        admit16(ara, "r", 0, 0)
    two = add_term16(left)
    assert two.n == 2 and two.recorded(0, 0) == 1 and two.record.mult == (1, 0, 0, 0)
    merged = identify16(add_assertion16(two, "s", 0, 1), 0, 1)
    assert merged.n == 1 and merged.state.s == (1,) and merged.recorded(0, 0) == 1
    # the record of merged pairs adds up
    both = RState.of(2, [], [], [(0, 1), (1, 0), (1, 1)])
    assert identify16(both, 0, 1).recorded(0, 0) == 3
    assert identify16(both, 0, 1, Reading.DROP).recorded(0, 0) == 0
    kept = RState.of(3, [], [], [(2, 2), (0, 2)])
    dropped = identify16(kept, 0, 1, Reading.DROP)
    assert dropped.n == 2 and dropped.record.mult == (0, 0, 0, 1)


def test_set_reading_records_a_pair_once() -> None:
    twice = RState.of(1, [(0, 0), (0, 0)])
    once = remove16(twice, "r", 0, 0, Reading.SET)
    assert once.recorded(0, 0) == 1
    assert remove16(once, "r", 0, 0, Reading.SET).recorded(0, 0) == 1
    assert remove16(once, "r", 0, 0).recorded(0, 0) == 2


def test_sameness_rewrites_the_record_with_the_relations() -> None:
    a = RState.of(2, [(0, 1)], [], [(1, 1)])
    b = RState.of(2, [(1, 0)], [], [(0, 0)])
    assert same16(a, b) and canonical16(a) == canonical16(b)
    c = RState.of(2, [(0, 1)], [], [(0, 0)])
    assert not same16(a, c)
    assert not same16(a, RState.of(1, [(0, 0)], [], [(0, 0)]))
    assert rewrite16(a, (1, 0)) == b
    assert canonical16(a) is canonical16(a)
    assert forget_canonical_forms16() >= 1 and forget_canonical_forms16() == 0


def test_swap_keeps_the_record() -> None:
    rs = RState.of(2, [(0, 1)], [(1, 1)], [(0, 0)])
    exchanged = swap16(rs)
    assert exchanged.state.r == rs.state.s and exchanged.state.s == rs.state.r and exchanged.record == rs.record
    assert swap16(exchanged) == rs


def test_of_helper_builds_states() -> None:
    rs = RState.of(2, [(0, 1)], recorded=[(0, 1)])
    assert rs.state.total_r == 1 and rs.state.total_s == 0 and rs.recorded(0, 1) == 1
    assert has_term16(rs)

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixth_changes.py`
- sha256: `0e9dafbc158f287d82139798e88b5f7005572b082a08170f1cf5b31c9156ba97`
- words: 386

```python
from __future__ import annotations

from collections.abc import Iterator
from itertools import product
from math import comb

from fifth.changes import changes as changes_fifth
from fifth.changes import obstruction as obstruction_fifth
from fifth.changes import perform as perform_fifth
from sixth.changes import KINDS, Change, Kind, attempt_counts, changes, is_change, makes_some_xrx, perform, related_pairs
from sixth.state import MState, given
from xry.state import Sameness


def states(upto: int, most: int = 2) -> Iterator[MState]:
    """Every state with 1..upto terms and no multiplicity above `most`, names on 0 and 1 % n."""
    for n in range(1, upto + 1):
        for mult in product(range(most + 1), repeat=n * n):
            yield MState(n, mult, (0, 1 % n))


def test_the_four_kinds_and_the_list_are_the_fifths() -> None:
    assert KINDS == (Kind.IDENTIFY, Kind.REMOVE, Kind.ADD_TERM, Kind.ADD_ASSERTION)
    assert changes is changes_fifth and perform is perform_fifth
    assert all(is_change(Change(kind, 0, 1)) for kind in KINDS)
    g = given(False, Sameness.ANCHORED)
    assert Change(Kind.ADD_ASSERTION, 0, 0).written(g) == "add ara"
    assert Change(Kind.IDENTIFY, 0, 1).written(g) == "identify a and b"


def test_every_change_is_performed_and_counted() -> None:
    seen = 0
    for state in states(3):
        listed = changes(state)
        attempts, xrx = attempt_counts(state)
        n = state.n
        assert len(listed) == attempts == comb(n, 2) + state.distinct + 1 + n * n
        assert sum(1 for c in listed if makes_some_xrx(state, c)) == xrx
        if state.legal:
            assert xrx == n + related_pairs(state)
            assert all(makes_some_xrx(state, c) == bool(obstruction_fifth(state, c)) for c in listed)
        else:
            assert xrx == 0 and not any(makes_some_xrx(state, c) for c in listed)
        for c in listed:
            perform(state, c)  # never refused
        seen += 1
    assert seen > 100
    assert attempt_counts(given(False, Sameness.ANCHORED)) == (7, 3)
    assert attempt_counts(given(True, Sameness.ANCHORED)) == (8, 3)
    assert attempt_counts(MState.of(2, [(0, 1), (0, 0)], (0, 1))) == (8, 0)
    assert related_pairs(MState.of(3, [(0, 1), (1, 1)], (0, 1))) == 1


def test_perform_each_kind_with_nothing_forbidden() -> None:
    s = given(True, Sameness.ANCHORED)
    assert perform(s, Change(Kind.IDENTIFY, 0, 1)) == MState.of(1, [(0, 0), (0, 0)], (0, 0))
    assert perform(s, Change(Kind.ADD_ASSERTION, 0, 0)) == MState.of(2, [(0, 1), (1, 0), (0, 0)], (0, 1))
    loop = MState.of(2, [(0, 1), (0, 0), (1, 1)], (0, 1))
    assert perform(loop, Change(Kind.IDENTIFY, 0, 1)) == MState.of(1, [(0, 0)] * 3, (0, 0))
    assert perform(loop, Change(Kind.REMOVE, 1, 1)) == MState.of(2, [(0, 1), (0, 0)], (0, 1))
    assert perform(loop, Change(Kind.ADD_TERM)) == MState.of(3, [(0, 1), (0, 0), (1, 1)], (0, 1))
    assert makes_some_xrx(s, Change(Kind.IDENTIFY, 0, 1)) and makes_some_xrx(s, Change(Kind.ADD_ASSERTION, 1, 1))
    assert not makes_some_xrx(s, Change(Kind.ADD_ASSERTION, 0, 1)) and not makes_some_xrx(loop, Change(Kind.ADD_ASSERTION, 1, 1))

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixth_cost_reach.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixth_cost_reach.py`
- sha256: `f835d8592d7b47755831f1f9091799ad1afb77b5a2b58919abb1106f9d6b9984`
- words: 1011

```python
from __future__ import annotations

from itertools import product

import pytest

from sixth.changes import Change, Kind, changes, perform
from sixth.cost import (
    contains_given,
    cost,
    cost_anchored,
    cost_free,
    cost_free_by_placement,
    given_size,
    has_off_diagonal,
    has_two_way,
    lost,
    lost_apart_free,
    lost_fifth,
    lost_free,
    lost_merged_free,
    merged_optimal,
    raises_by_one,
)
from sixth.explore import explore, performed
from sixth.reach import mutual, reach_graph, reachable, reachable_by_search, reachable_fifth, reachable_in_graph
from sixth.state import MState, canonical, given
from xry.state import Sameness

ARB = given(False, Sameness.ANCHORED)
BOTH = given(True, Sameness.ANCHORED)
EMPTY = MState.of(2, [], (0, 1))
ONE = MState.of(1, [], (0, 0))
ARA = MState.of(1, [(0, 0)], (0, 0))
ARA2 = MState.of(1, [(0, 0), (0, 0)], (0, 0))
MERGED = MState.of(2, [(0, 1)], (0, 0))


def test_destroyed_givens_with_the_names_one_term_depend_on_crc() -> None:
    with pytest.raises(ValueError):
        lost(given(False, Sameness.FREE), False)
    assert lost(ARB, False) == 0 and lost(ARB, True) == 1
    assert lost(BOTH, True) == 0 and lost(EMPTY, False) == 1 and lost(EMPTY, True) == 2
    assert lost(ONE, False) == 2 and lost(ONE, True) == 3
    assert lost(ARA, False) == 1 and lost(ARA, True) == 2
    assert lost(ARA2, False) == 1 and lost(ARA2, True) == 1
    assert lost(MERGED, False) == 2 and lost(MState.of(2, [(0, 1), (1, 1)], (0, 0)), False) == 2
    # The fifth's formula agrees exactly where crc is not asserted at the named term.
    for state in (ARB, BOTH, EMPTY, ONE, MERGED, MState.of(2, [(0, 1), (1, 1)], (0, 1))):
        assert lost(state, True) == lost_fifth(state, True)
    assert lost_fifth(ARA, False) == 2 != lost(ARA, False)


def test_free_closed_form() -> None:
    assert not has_two_way(MState.of(2, [(1, 1)])) and has_two_way(MState.of(2, [(0, 1), (1, 0)]))
    assert has_off_diagonal(MState.of(2, [(0, 1)])) and not has_off_diagonal(MState.of(2, [(1, 1)]))
    assert lost_apart_free(MState.of(1, [(0, 0)]), False) is None
    assert lost_merged_free(MState.of(1, [(0, 0)]), False) == 1
    with pytest.raises(ValueError):
        lost_merged_free(MState(0, ()), False)
    assert lost_free(MState.of(1, [(0, 0)]), False) == 1 and lost_free(MState.of(1, [(0, 0)]), True) == 2
    assert lost_free(MState.of(2, [(0, 0), (0, 0)]), True) == 1 and lost_free(MState.of(2, []), True) == 2
    assert lost_free(MState.of(2, [(0, 1)]), False) == 0 and lost_free(MState.of(2, [(0, 1)]), True) == 1
    assert lost_free(MState.of(2, [(0, 1), (1, 0)]), True) == 0 and lost_free(MState.of(2, [(1, 1)]), False) == 1
    assert merged_optimal(MState.of(2, [(1, 1)]), False) and merged_optimal(MState.of(1, []), True)
    assert not merged_optimal(MState.of(2, [(0, 1)]), False)
    for bra in (False, True):
        for n in (1, 2, 3):
            for mult in product(range(3), repeat=n * n):
                state = MState(n, mult)
                assert cost_free(state, bra) == cost_free_by_placement(state, bra), (state, bra)


def test_cost_in_closed_form() -> None:
    assert given_size(False) == 3 and given_size(True) == 4
    assert contains_given(ARB, False)
    assert cost_anchored(ARB, False) == 0 and cost_anchored(BOTH, True) == 0
    assert cost_anchored(ARA, False) == 1 and cost_anchored(ARA2, True) == 1  # identify a and b
    assert cost_anchored(ONE, False) == 2 and cost_anchored(ONE, True) == 3
    assert cost_anchored(MState.of(2, [(0, 1), (0, 0)], (0, 1)), False) == 1  # add ara
    assert cost_anchored(MERGED, False) == 4 and cost_anchored(MState.of(2, [(0, 0)], (0, 0)), False) == 2
    assert cost_anchored(MState(0, (), None), False) is None and cost_free(MState(0, ()), True) is None
    assert cost_free_by_placement(MState(0, ()), False) is None
    assert cost_free(MState.of(2, [(0, 0), (0, 0)]), True) == 2  # identify, add a term
    assert cost(ARA, False) == 1 and cost(MState(2, EMPTY.mult), False) == 1


def test_which_changes_raise_the_cost_by_one() -> None:
    with pytest.raises(ValueError):
        raises_by_one(given(False, Sameness.FREE), Change(Kind.ADD_TERM), False)
    assert raises_by_one(ARB, Change(Kind.ADD_TERM), False)
    assert raises_by_one(ARB, Change(Kind.ADD_ASSERTION, 0, 0), False)  # ara
    assert not raises_by_one(ARB, Change(Kind.ADD_ASSERTION, 1, 0), True)  # restores bra
    assert raises_by_one(ARB, Change(Kind.REMOVE, 0, 1), False)
    assert raises_by_one(ARB, Change(Kind.IDENTIFY, 0, 1), False)  # S = 1 = p
    assert not raises_by_one(EMPTY, Change(Kind.IDENTIFY, 0, 1), True) or lost(EMPTY, True) == 2
    assert raises_by_one(EMPTY, Change(Kind.IDENTIFY, 0, 1), False)  # S = 0 = p
    assert not raises_by_one(MState.of(2, [(0, 0)], (0, 1)), Change(Kind.IDENTIFY, 0, 1), False)  # S = 1 > p = 0
    assert raises_by_one(ARA, Change(Kind.REMOVE, 0, 0), False) and not raises_by_one(ARA2, Change(Kind.REMOVE, 0, 0), False)
    assert not raises_by_one(ONE, Change(Kind.ADD_ASSERTION, 0, 0), False) and raises_by_one(ARA, Change(Kind.ADD_ASSERTION, 0, 0), False)
    assert not raises_by_one(MState.of(2, [(1, 1)], (0, 0)), Change(Kind.REMOVE, 1, 1), False)
    assert not raises_by_one(MState.of(3, [], (0, 1)), Change(Kind.IDENTIFY, 0, 2), False)
    assert not raises_by_one(MState.of(2, [], (0, 0)), Change(Kind.IDENTIFY, 0, 1), False)
    for bra in (False, True):
        expl = explore(given(bra, Sameness.ANCHORED), 3, 5)
        for state, change, out in performed(expl):
            assert raises_by_one(state, change, bra) == (cost(out, bra) == expl.depth[state] + 1), (state, change)


def test_reachability_is_decided_by_the_names() -> None:
    with pytest.raises(ValueError):
        reachable(given(False, Sameness.FREE), ARB)
    assert reachable(ARB, BOTH) and reachable(BOTH, ARB) and mutual(ARB, BOTH)
    assert reachable(ARB, ARA) and not reachable(ARA, ARB) and reachable(ARA, ONE) and reachable(ONE, ARA2)
    assert reachable(ARB, MState.of(2, [(0, 0), (1, 1)], (0, 1))) and reachable(MState.of(2, [(0, 0)], (0, 1)), ARB)
    assert not mutual(ARB, ARA)
    assert not reachable(MState(0, ()), given(False, Sameness.FREE))
    free = given(False, Sameness.FREE)
    assert reachable(free, MState.of(1, [(0, 0)])) and reachable(MState.of(1, [(0, 0)]), free)
    assert not reachable(free, MState(0, ()))
    assert reachable_fifth(ARB, BOTH) and not reachable_fifth(ONE, ARB)


def test_search_within_a_bound() -> None:
    assert reachable_by_search(ARB, 2, 0) == {canonical(ARB)}
    one = reachable_by_search(ARB, 2, 1)
    assert canonical(EMPTY) in one and canonical(ARA) in one and len(one) == 7
    assert canonical(ONE) in reachable_by_search(ARB, 2, 2)


@pytest.mark.parametrize(("sameness", "bra"), [(Sameness.FREE, False), (Sameness.ANCHORED, True), (Sameness.ANCHORED, False)])
def test_criterion_agrees_with_the_graph_search(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 3, 3
    expl = explore(given(bra, sameness), bound, rounds)
    graph = reach_graph(explore(given(bra, sameness), bound, rounds + 3))
    results = set(expl.depth)
    assert results <= set(graph)
    for s in results:
        found = reachable_in_graph(graph, s) & results
        assert found == {t for t in results if reachable(s, t)}
        assert s in found
    if sameness is Sameness.FREE:
        assert all(reachable(s, t) for s in results for t in results)
    else:
        merged = [s for s in results if s.names is not None and s.names[0] == s.names[1]]
        apart = [s for s in results if s not in merged]
        assert merged and apart and any(not s.legal for s in merged)
        assert all(not reachable(s, t) for s in merged for t in apart)
        assert all(reachable(s, t) for s in apart for t in results)
        assert all(reachable(s, t) for s in merged for t in merged)
    legal = [s for s in results if s.legal]
    assert all(reachable(s, t) == reachable_fifth(s, t) for s in legal for t in legal)


def test_the_graph_only_holds_changes_among_results() -> None:
    expl = explore(ARB, 2, 3)
    graph = reach_graph(expl)
    for state, outs in graph.items():
        for out in outs:
            assert out in expl.depth
            assert any(canonical(perform(state, c)) == out for c in changes(state))
        assert len(set(outs)) == len(outs)
    assert graph[canonical(ARB)]

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixth_evidence.py`
- sha256: `60d252182141b0948f423c9ef0bdc27565b1c5936b6d8d888b73c06b708f8dd3`
- words: 1917

```python
from __future__ import annotations

import csv
import json
from pathlib import Path

import pytest

from fifth.explore import count_shortest_sequences as count_shortest_sequences_fifth
from fifth.explore import explore as explore_fifth
from sixth import __main__ as cli
from sixth import evidence
from sixth.changes import Change, Kind, attempt_counts
from sixth.evidence import (
    Plan,
    check_changes,
    check_free_cost,
    compare_with_fifth,
    destroyed,
    destroyed_fifth,
    run_tag,
    two_term_round_count,
    write_all,
    write_census,
    write_counts,
    write_given,
    write_reach,
    write_run,
)
from sixth.explore import Exploration, attempt, count_shortest_sequences, explore, performed
from sixth.state import MState, canonical, given
from xry.state import Sameness

SMALL = Plan(
    free_bound=3,
    anchored_bound=3,
    rounds=4,
    census_bound=4,
    deep_bound=3,
    deep_rounds=5,
    two_term_rounds=6,
    log_bound=2,
    log_rounds=3,
    reach_bound=3,
    reach_rounds=4,
    reach_extra=3,
    layers_upto=4,
    count_upto=3,
    count_total_upto=5,
)


def test_plan() -> None:
    assert Plan().bound(Sameness.FREE) == 5 and Plan().bound(Sameness.ANCHORED) == 4
    assert Plan().rounds == 8 and Plan().two_term_rounds == 20 and Plan().census_bound == 5
    assert Plan().runs(Sameness.FREE) == ((5, 8), (3, 9), (2, 20))
    assert SMALL.runs(Sameness.ANCHORED) == ((3, 4), (3, 5), (2, 6))
    assert run_tag(Sameness.FREE, True, 3, 4) == "bound3_rounds4_free_with_bra"
    assert [two_term_round_count(False, r) for r in range(8)] == [1, 6, 16, 32, 59, 98, 151, 220]
    assert [two_term_round_count(True, r) for r in range(8)] == [1, 7, 20, 41, 73, 120, 183, 264]


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    reach = summary["reachability"]
    census = summary["anchored_census"]
    assert isinstance(runs, dict) and isinstance(reach, dict) and isinstance(census, dict)
    assert len(runs) == 12 and len(reach) == 4 and len(census) == 2
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["attempts_obstructed"] == 0 and run["changes_making_some_xrx_asserted"] > 0
        assert run["results_asserting_some_xrx"] > run["results_asserting_no_xrx"]
        assert run["changes_checked"] > 0
        assert run["changes_lowering_the_round"] > 0 and run["changes_keeping_the_round"] == 0
        assert run["changes_lowering"]["terms"] > 0 and run["changes_lowering"]["no_xrx"] > 0
        assert run["results_with_fewer_terms_or_assertions_than_given"] > 0
        assert run["results_with_a_two_change_cycle"] == run["results"]
        assert run["results_that_reach_what_is_given"] > 1
        assert run["results_with_exact_sequence_count"] <= run["results"]
        assert run["results_asserting_no_xrx"] == run["fifth_derivation_results"] < run["results"]
        assert run["fifth_results_with_more_shortest_sequences"] == run["fifth_results_with_the_names_one_term"] > 0
        assert run["fifth_destroyed_givens_differ_on"] > 0
        assert run["statements_holding_in_every_result"] == ["at_least_one_term"]
        for name in ("no_xrx", "some_xrx", "something_asserted", "nothing_twice", "nothing_asserted", "at_least_two_terms"):
            assert name in run["statements_that_do_not_follow"], (tag, name)
        if "anchored" in tag:
            assert "arb_asserted" in run["statements_that_do_not_follow"]
            assert run["results_with_the_names_one_term"] > 0
            assert run["fifth_destroyed_givens_differ_exactly_on_those"] is True
            assert run["fifth_destroyed_givens_differ_on"] == run["results_with_the_names_one_term_and_crc_asserted"]
            assert run["results_that_reach_what_is_given"] == run["results"] - run["results_with_the_names_one_term"]
        else:
            assert run["fifth_destroyed_givens_differ_exactly_on_those"] is None
            assert run["results_that_reach_what_is_given"] == run["results"]
    for tag, pairs in reach.items():
        assert cli.reach_ok(pairs), tag
        assert pairs["disagreements"] == [] and pairs["fifth_criterion_disagreements"] == []
        assert pairs["ordered_pairs_with_some_xrx"] > 0 and pairs["of_which_reachable"] > 0
        if "anchored" in tag:
            assert pairs["ordered_pairs_unreachable"] > 0
        else:
            assert pairs["ordered_pairs_unreachable"] == 0
    for count in census.values():
        assert cli.census_ok(count) and count["bound_on_terms"] == 4 and count["rounds"] == 4
    two = runs["anchored/without_bra/bound2_rounds6"]
    assert two["results"] == sum(two_term_round_count(False, r) for r in range(7)) == 363
    assert two["two_term_rounds_equal_closed_form"] is True and two["two_term_sequences_equal_multinomial"] is True
    assert runs["free/without_bra/bound2_rounds6"]["two_term_rounds_equal_closed_form"] is None
    assert runs["free/without_bra/bound2_rounds6"]["two_term_sequences_equal_multinomial"] is None
    main = runs["anchored/without_bra/bound3_rounds4"]
    assert main["results"] == 386 and main["rounds_agreeing_with_unbounded_formula"] == [True, True]
    assert main["results_by_destroyed_givens"] == {"0": 290, "1": 90, "2": 6}
    assert main["frontier_entries"] == main["frontier_states"]
    assert summary["given"] == {"attempts_not_performed": 0, "beginnings_whose_xrx_count_differs_from_formula": 0}
    assert summary["free_cost_closed_form_mismatches"] == []
    counts = summary["independent_counts"]
    assert isinstance(counts, dict) and counts["fifth_counts_are_the_xrx_free_part"] is True
    assert counts["totals"] == {"free": [6, 66, 356], "anchored": [6, 252, 3024]}

    names = {p.name for p in tmp_path.iterdir()}
    for tag in ("free_without_bra", "free_with_bra", "anchored_without_bra", "anchored_with_bra"):
        for run_ in ("bound3_rounds4", "bound3_rounds5", "bound2_rounds6"):
            for stem in ("results", "added", "frontier", "rounds", "follows"):
                assert f"{stem}_{run_}_{tag}.csv" in names
        assert f"reach_bound3_rounds4_{tag}.csv" in names
        assert f"attempts_bound2_rounds3_{tag}.jsonl" in names
    assert {"given.json", "counts.csv", "summary.json", "MANIFEST.sha256"} <= names

    with (tmp_path / "results_bound3_rounds4_anchored_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    assert len(rows) == 386 and rows[0]["state"] == "2:01:0-1*1" and rows[0]["round_first_reached"] == "0"
    assert all(row["fewest_changes_by_formula"] == row["round_first_reached"] for row in rows)
    assert {row["destroyed_givens"] for row in rows} == {"0", "1", "2"}
    assert all(row["reaches_what_is_given"] == str(1 - int(row["names_one_term"])) for row in rows)
    assert all((row["fewest_classes"] == "") == (row["asserts_no_xrx"] == "0") for row in rows)
    assert all((row["shortest_sequences_fifth_seed"] == "") == (row["asserts_no_xrx"] == "0") for row in rows)
    merged = next(row for row in rows if row["written"].startswith("terms a (a and b are one term); asserted ara"))
    assert merged["round_first_reached"] == "1" and merged["destroyed_givens"] == "1" and merged["destroyed_givens_fifth_formula"] == "2"
    with (tmp_path / "attempts_bound2_rounds3_anchored_without_bra.jsonl").open(encoding="utf-8") as handle:
        records = [json.loads(line) for line in handle]
    first = records[0]
    assert first["change"] == "identify a and b" and first["kind"] == "identify two terms" and first["performed"]
    assert first["makes_some_xrx_asserted"] and first["outcome"] == "1:00:0-0*1"
    loop = next(r for r in records if r["change"] == "add ara")
    assert loop["makes_some_xrx_asserted"] and loop["changes_a_multiplicity_to"] == 1 and loop["outcome"] is not None
    removal = next(r for r in records if r["change"] == "remove arb")
    assert removal["changes_a_multiplicity_to"] == 0 and removal["outcome"] == "2:01:"
    assert all("obstruction" not in r and "answers" not in r for r in records)
    with (tmp_path / "reach_bound3_rounds4_anchored_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        reach_rows = list(csv.DictReader(handle))
    assert all(row["criterion_agrees_with_search"] == "1" for row in reach_rows)
    assert any(row["is_a_result_of_the_fifth_seed"] == "0" and row["asserts_no_xrx"] == "0" for row in reach_rows)
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    block = given_doc["anchored/without_bra"]
    assert block["changes"] == 7 and block["of_which_make_some_xrx_asserted"] == 3 and block["of_which_obstructed"] == 0
    assert block["reaches_the_other_beginning"] and block["the_other_beginning_reaches_it"]
    assert block["reaches_the_one_term_state"] and not block["the_one_term_state_reaches_it"]
    assert block["identifying_a_and_b_gives"] == "terms a (a and b are one term); asserted ara"
    assert block["cost_of_identifying_a_and_b"] == 1 and block["fifth_formula_for_the_same_state"] == 3
    assert not block["identifying_a_and_b_reaches_what_is_given_back"]
    assert block["cost_of_adding_ara"] == 1 and block["cost_of_nothing_asserted"] == 1 and block["cost_of_the_one_term_state"] == 2
    assert given_doc["free/with_bra"]["the_one_term_state_reaches_it"]


def test_destroyed_under_both_readings() -> None:
    assert destroyed(MState.of(2, [], (0, 1)), False) == 1 and destroyed(MState.of(2, []), False) == 1
    assert destroyed(MState.of(1, [(0, 0)], (0, 0)), True) == 2 and destroyed(MState.of(1, [(0, 0)]), True) == 2
    assert destroyed_fifth(MState.of(1, [(0, 0)], (0, 0)), True) == 3 and destroyed_fifth(MState.of(1, []), True) == 3


def test_check_changes_reports_disagreements() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, 4)
    edges = check_changes(expl, False)
    assert edges.checked > 0 and not edges.cost_raised_by_more_than_one and not edges.cost_rule_disagreements
    assert not edges.names_told_apart_again and edges.round_raised > edges.round_lowered > 0 == edges.round_kept
    assert edges.xrx_made > 0
    assert set(edges.lowering) == {"a_multiplicity", "fewest_classes", "size", "terms", "total_multiplicity", "no_xrx"}
    free = check_changes(explore(given(False, Sameness.FREE), 3, 4), False)
    assert free.checked > 0 and not free.cost_rule_disagreements
    other = check_changes(expl, True)  # the potential and the rule are about changes, not the beginning
    assert not other.cost_rule_disagreements and not other.cost_raised_by_more_than_one


def test_check_changes_sees_names_told_apart(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(given(False, Sameness.ANCHORED), 2, 3)
    monkeypatch.setattr(evidence, "names_stay_merged", lambda s, o: False)
    assert check_changes(expl, False).names_told_apart_again


def test_check_changes_reports_cost_disagreements(monkeypatch: pytest.MonkeyPatch) -> None:
    # The cost invariant and the per-change rule always hold, so their failure
    # branches never fire on correct code; force each to prove the check bites.
    expl = explore(given(False, Sameness.ANCHORED), 3, 4)
    monkeypatch.setattr(evidence, "cost_rises_by_at_most_one", lambda state, out, bra: False)
    assert check_changes(expl, False).cost_raised_by_more_than_one
    monkeypatch.setattr(evidence, "raises_by_one", lambda state, change, bra: True)
    assert check_changes(expl, False).cost_rule_disagreements


def test_check_changes_counts_a_change_that_keeps_the_round() -> None:
    # A change never keeps the round (the cost moves by an odd amount); force
    # one edge to, so the step == 0 branch is exercised.
    expl = explore(given(False, Sameness.ANCHORED), 3, 4)
    state, _change, out = next(iter(performed(expl)))
    expl.depth[out] = expl.depth[state]
    assert check_changes(expl, False).round_kept > 0


def test_compare_with_fifth_notices_a_difference() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, 4)
    fifth = explore_fifth(given(False, Sameness.ANCHORED), 3, 4)
    sequences = count_shortest_sequences(expl)
    fifth_sequences = count_shortest_sequences_fifth(fifth)
    good = compare_with_fifth(expl, fifth, sequences, fifth_sequences)
    assert good["same_results_and_rounds_as_fifth_derivation"] and good["same_shortest_sequence_counts_on_fifth_results_with_names_apart"]
    assert good["fifth_results_with_fewer_shortest_sequences"] == 0
    assert good["fifth_results_with_more_shortest_sequences"] == good["fifth_results_with_the_names_one_term"] == 5
    sequences[expl.start] = 5
    bad = compare_with_fifth(expl, fifth, sequences, fifth_sequences)
    assert bad["same_results_and_rounds_as_fifth_derivation"] and not bad["same_shortest_sequence_counts_on_fifth_results_with_names_apart"]
    sequences[expl.start] = 0
    assert compare_with_fifth(expl, fifth, sequences, fifth_sequences)["fifth_results_with_fewer_shortest_sequences"] == 1
    fifth.depth[canonical(MState.of(3, [], (0, 1)))] = 99  # not a result at that round
    assert not compare_with_fifth(expl, fifth, sequences, fifth_sequences)["same_results_and_rounds_as_fifth_derivation"]


def test_free_cost_check_reports_a_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    checked, mismatches = check_free_cost(2, 1)
    assert checked > 0 and mismatches == []
    monkeypatch.setattr(evidence, "cost_free", lambda state, bra: -1)
    checked, mismatches = check_free_cost(2, 1)
    assert len(mismatches) == checked


def test_two_term_multinomial_check_can_fail(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    # Force the shortest-sequence counts to a wrong constant so the multinomial
    # identity fails, proving the check is not vacuous.
    monkeypatch.setattr(evidence, "count_shortest_sequences", lambda expl: {state: 1 for state in expl.depth})
    run = write_run(tmp_path, Sameness.ANCHORED, False, 2, 3, SMALL)
    assert run["two_term_sequences_equal_multinomial"] is False and not cli.run_ok(run)


def test_run_sees_the_fifths_destroyed_givens_differ_elsewhere(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    # Make the fifth's formula agree everywhere: the "differ exactly on those"
    # check must then fail, and so must the "same on every result asserting no xrx" one when it disagrees.
    monkeypatch.setattr(evidence, "destroyed_fifth", evidence.destroyed)
    run = write_run(tmp_path, Sameness.ANCHORED, False, 2, 3, SMALL)
    assert run["fifth_destroyed_givens_differ_exactly_on_those"] is False and not cli.run_ok(run)
    monkeypatch.setattr(evidence, "destroyed_fifth", lambda state, bra: -1)
    run = write_run(tmp_path, Sameness.ANCHORED, False, 2, 3, SMALL)
    assert run["fifth_destroyed_givens_agree_on_every_result_asserting_no_xrx"] is False


def test_reach_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # Starve the graph search so it finds only the state itself; the names
    # criterion then reaches pairs the search does not, proving the
    # agreement check bites.
    monkeypatch.setattr(evidence, "reachable_in_graph", lambda graph, s: {s})
    got = write_reach(tmp_path, Sameness.FREE, False, SMALL)
    assert not got["criterion_agrees_with_search"] and got["disagreements"]
    assert not cli.reach_ok(got)


def test_reach_reports_a_disagreement_with_the_fifth(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable_fifth", lambda s, t: False)
    got = write_reach(tmp_path, Sameness.ANCHORED, False, Plan(reach_bound=2, reach_rounds=2, reach_extra=2))
    assert not got["fifth_criterion_agrees_on_fifth_results"] and got["fifth_criterion_disagreements"]
    assert not cli.reach_ok(got)


def test_counts_notice_a_difference_with_the_fifth(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "counts_by_lost_fifth", lambda s, b, n, d: {})
    assert write_counts(tmp_path, SMALL)["fifth_counts_are_the_xrx_free_part"] is False


def test_given_notices_an_attempt_not_performed(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    real = attempt_counts
    monkeypatch.setattr(evidence, "attempt_counts", lambda state: (real(state)[0], real(state)[1] + 1))
    assert write_given(tmp_path)["beginnings_whose_xrx_count_differs_from_formula"] == 4


def test_write_run_and_census_and_given_and_reach_alone(tmp_path: Path) -> None:
    run = write_run(tmp_path, Sameness.FREE, True, 3, 3, SMALL)
    assert cli.run_ok(run) and run["results"] == 80
    census = write_census(Sameness.ANCHORED, True, 3, 3)
    assert cli.census_ok(census) and census["results"] != 0 and census["results_asserting_some_xrx"] != 0
    assert write_given(tmp_path) == {"attempts_not_performed": 0, "beginnings_whose_xrx_count_differs_from_formula": 0}
    reach = write_reach(tmp_path, Sameness.ANCHORED, False, Plan(reach_bound=2, reach_rounds=3, reach_extra=2))
    assert cli.reach_ok(reach) and reach["results_with_the_names_one_term"] != 0


def test_the_checks_fail_when_a_number_is_wrong() -> None:
    good: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "rounds_agreeing_with_unbounded_formula": [True],
        "two_term_rounds_equal_closed_form": None,
        "same_results_and_rounds_as_fifth_derivation": True,
        "same_shortest_sequence_counts_on_fifth_results_with_names_apart": True,
        "fifth_results_with_fewer_shortest_sequences": 0,
        "fifth_results_with_more_shortest_sequences": 2,
        "fifth_results_with_the_names_one_term": 2,
        "fifth_destroyed_givens_differ_exactly_on_those": True,
        "fifth_destroyed_givens_agree_on_every_result_asserting_no_xrx": True,
        "attempts_equal_formula": True,
        "xrx_making_equal_formula": True,
        "cost_raised_by_more_than_one": [],
        "cost_rule_disagreements": [],
        "names_told_apart_again": [],
        "changes_keeping_the_round": 0,
        "frontier_entries_are_1_per_state_with_N_terms": True,
        "results_with_a_two_change_cycle": 7,
        "results": 7,
        "two_term_sequences_equal_multinomial": None,
        "results_that_reach_what_is_given": 5,
        "results_asserting_some_xrx": 3,
    }
    assert cli.run_ok(good)
    for key, wrong in (
        ("explored_equals_independent_count", False),
        ("rounds_agreeing_with_unbounded_formula", [True, False]),
        ("fifth_results_with_more_shortest_sequences", 1),
        ("fifth_results_with_fewer_shortest_sequences", 1),
        ("changes_keeping_the_round", 1),
        ("results_with_a_two_change_cycle", 6),
        ("results_that_reach_what_is_given", 1),
        ("results_asserting_some_xrx", 0),
        ("cost_rule_disagreements", ["x"]),
    ):
        assert not cli.run_ok({**good, key: wrong}), key
    reach: dict[str, object] = {
        "criterion_agrees_with_search": True,
        "ordered_pairs": 4,
        "unordered_pairs_reachable_both_ways": 1,
        "fifth_criterion_agrees_on_fifth_results": True,
        "ordered_pairs_of_fifth_results": 1,
    }
    assert cli.reach_ok(reach) and not cli.reach_ok({**reach, "unordered_pairs_reachable_both_ways": 0})
    census: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        "same_results_and_rounds_as_fifth_derivation": True,
        "same_shortest_sequence_counts_on_fifth_results_with_names_apart": True,
        "fifth_results_with_fewer_shortest_sequences": 0,
    }
    assert cli.census_ok(census) and not cli.census_ok({**census, "round_equals_cost_formula_for_every_result": False})
    summary: dict[str, object] = {
        "free_cost_closed_form_mismatches": [],
        "given": {"attempts_not_performed": 0, "beginnings_whose_xrx_count_differs_from_formula": 0},
        "independent_counts": {"fifth_counts_are_the_xrx_free_part": True},
    }
    assert cli.shared_ok(summary)
    assert not cli.shared_ok({**summary, "independent_counts": {"fifth_counts_are_the_xrx_free_part": False}})
    assert not cli.shared_ok({**summary, "given": {"attempts_not_performed": 1, "beginnings_whose_xrx_count_differs_from_formula": 0}})


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        "--out", str(tmp_path), "--free-bound", "2", "--anchored-bound", "2", "--rounds", "2",
        "--census-bound", "3", "--deep-bound", "2", "--deep-rounds", "3", "--two-term-rounds", "3",
        "--log-bound", "2", "--log-rounds", "2", "--reach-bound", "2", "--reach-rounds", "2",
        "--reach-extra", "2", "--layers-upto", "3", "--count-upto", "2", "--count-total-upto", "3",
    ]  # fmt: skip
    assert cli.main(args) == 0
    out = capsys.readouterr().out
    assert "checks pass" in out and "FAIL" not in out
    assert cli.main([*args, "--check"]) == 0
    assert "matches a fresh regeneration" in capsys.readouterr().out
    (tmp_path / "counts.csv").write_text("changed\n", encoding="utf-8")
    assert cli.main([*args, "--check"]) == 1
    assert "DIFFERS FROM" in capsys.readouterr().out


def test_a_failing_check_is_reported(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "run_ok", lambda run: False)
    args = [
        "--out", str(tmp_path), "--free-bound", "2", "--anchored-bound", "2", "--rounds", "1",
        "--census-bound", "0", "--deep-bound", "2", "--deep-rounds", "1", "--two-term-rounds", "1",
        "--log-bound", "2", "--log-rounds", "1", "--reach-bound", "2", "--reach-rounds", "1",
        "--reach-extra", "1", "--layers-upto", "1", "--count-upto", "1", "--count-total-upto", "1",
    ]  # fmt: skip
    assert cli.main(args) == 1
    assert "FAIL" in capsys.readouterr().out


def test_attempt_record_of_each_kind() -> None:
    s = given(False, Sameness.ANCHORED)
    rec = evidence.attempt_record(attempt(s, Change(Kind.ADD_TERM), 3), 1)
    assert rec["adds"] == [1, 0] and rec["changes_a_multiplicity_to"] is None and rec["performed"]
    beyond = evidence.attempt_record(attempt(s, Change(Kind.ADD_TERM), 2), 1)
    assert beyond["beyond_bound"] and beyond["outcome"] is None
    loop = evidence.attempt_record(attempt(s, Change(Kind.ADD_ASSERTION, 0, 0), 2), 1)
    assert loop["makes_some_xrx_asserted"] and loop["changes_a_multiplicity_to"] == 1


def test_exploration_awaiting_and_two_term_multinomial_without_names() -> None:
    expl = explore(given(False, Sameness.FREE), 2, 3)
    assert evidence._two_term_multinomial(expl, count_shortest_sequences(expl), False) is None
    hollow = Exploration(
        start=expl.start, bound=2, rounds=3, depth={expl.start: 0}, new_per_round=[1],
        attempts_per_round=[0], xrx_per_round=[0],
    )  # fmt: skip
    assert hollow.awaiting == []

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixth_explore.py`
- sha256: `024ec0d4eb2eee99d85ad76e39d03da13aae2e7ef168ba7970ca3ea1ad763d21`
- words: 1144

```python
from __future__ import annotations

from math import factorial

import pytest

from fifth.explore import count_shortest_sequences as count_shortest_sequences_fifth
from fifth.explore import explore as explore_fifth
from sixth.changes import Change, Kind, attempt_counts, changes
from sixth.cost import cost, merged_optimal
from sixth.evidence import two_term_round_count
from sixth.explore import Exploration, attempt, count_shortest_sequences, cycle, explore, order, performed, sequences_exact
from sixth.orbits import layer_counts
from sixth.state import MState, canonical, given, names_one_term
from xry.state import Sameness

COMBOS = [(s, bra) for s in Sameness for bra in (False, True)]


def test_explore_needs_a_start_with_a_term_within_the_bound() -> None:
    with pytest.raises(ValueError):
        explore(MState(0, ()), 3)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 1)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 3, rounds=-1)
    none = explore(given(False, Sameness.FREE), 3, rounds=0)
    assert len(none.depth) == 1 and none.awaiting == [none.start] and none.last_new_round == 0
    loop = explore(MState.of(1, [(0, 0)]), 2, rounds=1)  # any well-formed state may start
    assert len(loop.depth) == 4


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_every_result_is_reached_at_its_cost(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 3, 5
    expl = explore(given(bra, sameness), bound, rounds)
    assert all(state.n >= 1 and canonical(state) == state for state in expl.depth)
    assert all(cost(state, bra) == r for state, r in expl.depth.items())
    assert expl.depth[expl.start] == 0
    assert sum(expl.new_per_round) == len(expl.depth)
    assert expl.last_new_round == rounds
    assert {s for s in expl.awaiting} == {s for s, r in expl.depth.items() if r == rounds}
    assert expl.awaiting == sorted(expl.awaiting, key=order)
    assert any(not state.legal for state in expl.depth)
    assert any(state.n == 1 and not state.legal for state in expl.depth)
    if sameness is Sameness.ANCHORED:
        assert any(state.names == (0, 0) for state in expl.depth)
        assert expl.depth[canonical(MState.of(1, [], (0, 0)))] == 2 + int(bra)
        assert expl.depth[canonical(MState.of(1, [(0, 0)] * (1 + int(bra)), (0, 0)))] == 1
    assert expl.new_per_round[: bound - 1] == layer_counts(sameness, bra, bound - 2)


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_the_results_asserting_no_xrx_are_the_fifth_derivations(sameness: Sameness, bra: bool) -> None:
    bound, rounds = 3, 5
    ours = explore(given(bra, sameness), bound, rounds)
    theirs = explore_fifth(given(bra, sameness), bound, rounds)
    legal = {s: r for s, r in ours.depth.items() if s.legal}
    assert legal == theirs.depth
    sequences = count_shortest_sequences(ours)
    their_sequences = count_shortest_sequences_fifth(theirs)
    for s in legal:
        apart = (not names_one_term(s)) if s.names is not None else s.n >= 2
        if apart:
            assert sequences[s] == their_sequences[s], s.written()
        else:
            assert sequences[s] > their_sequences[s], s.written()
    assert len(ours.depth) > 3 * len(theirs.depth)


def test_two_terms_all_rounds() -> None:
    for bra in (False, True):
        rounds = 12
        expl = explore(given(bra, Sameness.ANCHORED), 2, rounds=rounds)
        assert expl.new_per_round == [two_term_round_count(bra, r) for r in range(rounds + 1)]
        assert expl.new_per_round[:8] == ([1, 7, 20, 41, 73, 120, 183, 264] if bra else [1, 6, 16, 32, 59, 98, 151, 220])
        assert len(expl.frontier) == sum(1 for s, r in expl.depth.items() if s.n == 2 and r < rounds)
        sequences = count_shortest_sequences(expl)
        for state, count in sequences.items():
            if state.n == 2 and not names_one_term(state):
                a, b = (0, 1)
                items = []
                for x, y, is_given in ((a, b, True), (b, a, bra)):
                    k = state.mult_of(x, y)
                    items.append(k - 1 if is_given and k >= 1 else (1 if is_given else k))
                items += [state.mult_of(a, a), state.mult_of(b, b)]
                expected = factorial(sum(items))
                for k in items:
                    expected //= factorial(k)
                assert count == expected, state.written()
            assert sequences_exact(expl, state, bra) == (state.n < 2 or state.names != (0, 0))
        assert sequences[canonical(MState.of(1, [], (0, 0)))] == (5 if bra else 2)  # remove the givens then identify; identify between; identify first then remove crc
        assert sequences[canonical(MState.of(1, [(0, 0)] * (1 + int(bra)), (0, 0)))] == 1
    free = explore(given(False, Sameness.FREE), 2, rounds=6)
    assert free.new_per_round[:4] == [1, 6, 11, 19]
    assert not sequences_exact(free, canonical(MState.of(2, [(0, 0)])), False)  # `c d; crc`: a merged placement is optimal
    assert sequences_exact(free, canonical(MState.of(2, [(0, 1)])), False)
    assert merged_optimal(MState.of(2, [(0, 0)]), False) and not merged_optimal(MState.of(2, [(0, 1)]), False)


def test_attempts_are_counted_round_by_round_and_logged() -> None:
    expl = explore(given(True, Sameness.FREE), 3, rounds=4, keep_log=True)
    assert expl.attempts_per_round[0] == 0 and expl.xrx_per_round[0] == 0
    assert expl.attempts_per_round[1] == len(changes(expl.start)) == 8
    assert expl.xrx_per_round[1] == 3
    assert expl.attempts_per_round == sorted(expl.attempts_per_round)
    assert len(expl.log) == expl.attempts_per_round[-1]
    tried = [s for s, r in expl.depth.items() if r < 4]
    assert expl.attempts_per_round[-1] == sum(attempt_counts(s)[0] for s in tried)
    assert expl.xrx_per_round[-1] == sum(attempt_counts(s)[1] for s in tried)
    first = expl.log[0]
    assert first.change == Change(Kind.IDENTIFY, 0, 1) and first.xrx and first.outcome == canonical(MState.of(1, [(0, 0), (0, 0)]))
    beyond = [rec for rec in expl.log if rec.beyond]
    assert beyond and all(rec.change.kind is Kind.ADD_TERM for rec in beyond)
    assert all(rec.outcome is not None or rec.beyond for rec in expl.log)


def test_one_attempt() -> None:
    s = given(False, Sameness.ANCHORED)
    assert attempt(s, Change(Kind.ADD_TERM), 2).beyond
    ok = attempt(s, Change(Kind.REMOVE, 0, 1), 3)
    assert ok.outcome == canonical(MState.of(2, [], (0, 1))) and not ok.xrx and not ok.beyond
    loop = attempt(s, Change(Kind.ADD_ASSERTION, 1, 1), 3)
    assert loop.xrx and loop.outcome == canonical(MState.of(2, [(0, 1), (1, 1)], (0, 1)))
    merged = attempt(s, Change(Kind.IDENTIFY, 0, 1), 3)
    assert merged.xrx and merged.outcome == MState.of(1, [(0, 0)], (0, 0))


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_changes_move_the_round_by_an_odd_amount(sameness: Sameness, bra: bool) -> None:
    rounds = 5
    expl = explore(given(bra, sameness), 3, rounds)
    edges = list(performed(expl))
    steps = {expl.depth[out] - expl.depth[state] for state, _, out in edges}
    assert {-1, 1} <= steps <= {-5, -3, -1, 1}
    assert all(step % 2 == 1 for step in steps)
    if sameness is Sameness.ANCHORED:
        assert -3 in steps
    tried = [s for s, r in expl.depth.items() if r < rounds]
    assert len(edges) == sum(attempt_counts(s)[0] - int(s.n == 3) for s in tried)


def test_shortest_sequences_and_their_exactness() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, rounds=5)
    seqs = count_shortest_sequences(expl)
    assert seqs[expl.start] == 1
    assert seqs[canonical(MState.of(2, [(0, 1), (1, 0)], (0, 1)))] == 1
    assert seqs[canonical(MState.of(2, [(0, 1), (0, 0)], (0, 1)))] == 1  # add ara
    assert seqs[canonical(MState.of(1, [(0, 0)], (0, 0)))] == 1  # identify a and b
    assert seqs[canonical(MState.of(2, [], (0, 1)))] == 1  # remove arb
    assert seqs[canonical(MState.of(1, [], (0, 0)))] == 2  # remove arb, identify; or identify, remove ara
    assert seqs[canonical(MState.of(3, [], (0, 1)))] == 2
    assert seqs[canonical(MState.of(2, [], (0, 0)))] == 6  # the fifth's 3, and 3 more through `ara`
    assert all(count >= 1 for count in seqs.values())
    assert sequences_exact(expl, canonical(MState.of(2, [], (0, 0))), False)
    assert not sequences_exact(expl, canonical(MState.of(3, [], (0, 0))), False)
    assert sequences_exact(expl, canonical(MState.of(3, [], (0, 1))), False)
    free = explore(given(False, Sameness.FREE), 3, rounds=5)
    assert any(not sequences_exact(free, s, False) for s in free.depth if s.n == 3)
    assert all(sequences_exact(free, s, False) for s in free.depth if s.n < 3)


def test_sequence_count_refuses_a_change_that_raises_the_round_by_more_than_one() -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=4)
    expl.depth[canonical(MState.of(3, [(0, 1)]))] = 3
    with pytest.raises(ValueError, match="more than one"):
        count_shortest_sequences(expl)
    short = explore(given(False, Sameness.FREE), 3, rounds=2)
    del short.depth[canonical(MState.of(3, [(0, 1)]))]
    with pytest.raises(ValueError, match="more than one"):
        count_shortest_sequences(short)


def test_every_result_has_a_two_change_cycle() -> None:
    assert cycle(MState(0, ())) is None
    expl = explore(given(False, Sameness.ANCHORED), 3, rounds=4)
    assert all(cycle(s) is not None for s in expl.depth)
    hollow = Exploration(
        start=expl.start, bound=3, rounds=4, depth={expl.start: 0}, new_per_round=[1],
        attempts_per_round=[0], xrx_per_round=[0],
    )  # fmt: skip
    assert hollow.awaiting == [] and hollow.frontier == [] and hollow.log == []


def test_bound_three_anchored_six_rounds() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, rounds=6)
    assert len(expl.depth) == 3001
    assert expl.new_per_round == [1, 7, 26, 86, 266, 742, 1873]
    assert all(cost(state, False) == r for state, r in expl.depth.items())

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixth_follows_invariants.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixth_follows_invariants.py`
- sha256: `7082689ce07d89abeb96d868f700d039507919df95288b5bc1afc3e35ad73ceb`
- words: 453

```python
from __future__ import annotations

from sixth.changes import Change, Kind, perform
from sixth.explore import explore, performed
from sixth.follows import COUNTED, EXTRA_NAMED, EXTRA_SIXTH, EXTRA_UNNAMED, NAMED, UNNAMED, some_xrx, verdict, verdicts
from sixth.invariants import cost_rises_by_at_most_one, fewest_classes, lowered, names_stay_merged, never_decreases
from sixth.state import MState, given
from xry.state import Sameness


def test_the_statements() -> None:
    assert [s.__name__ for s in NAMED] == ["bra_asserted", "arb_asserted", "names_apart", "arb_once"]
    assert len(UNNAMED) == 11 and len(COUNTED) == 4
    assert [s.__name__ for s in EXTRA_NAMED] == ["names_merged"] and [s.__name__ for s in EXTRA_UNNAMED] == ["nothing_asserted"]
    assert [s.__name__ for s in EXTRA_SIXTH] == ["some_xrx"]
    assert some_xrx(MState.of(2, [(1, 1)])) and not some_xrx(given(False, Sameness.FREE))


def test_verdicts_on_an_exploration() -> None:
    for bra in (False, True):
        expl = explore(given(bra, Sameness.ANCHORED), 3, rounds=4)
        found = {v.statement: v for v in verdicts(expl)}
        assert found["at_least_one_term"].follows_within_bound and not found["at_least_one_term"].independent
        assert [v.statement for v in verdicts(expl) if v.follows_within_bound] == ["at_least_one_term"]
        for name in (
            "no_xrx", "some_xrx", "arb_asserted", "names_apart", "something_asserted", "at_least_two_terms",
            "bra_asserted", "exactly_two_terms", "nothing_twice", "something_twice", "arb_once", "names_merged",
            "nothing_asserted", "passes_on", "both_ways_never",
        ):  # fmt: skip
            assert found[name].independent, name
        assert found["no_xrx"].in_given and found["no_xrx"].fails_round == 1
        assert found["some_xrx"].holds_round == 1 and not found["some_xrx"].in_given
        assert found["names_merged"].holds_round == 1  # identify a and b, `ara` asserted
        assert found["names_apart"].fails_round == 1
    free = {v.statement: v for v in verdicts(explore(given(True, Sameness.FREE), 3, rounds=3))}
    assert "bra_asserted" not in free and "names_merged" not in free and "some_xrx" in free
    one = verdict(explore(given(False, Sameness.FREE), 2, rounds=0), some_xrx)
    assert one.fails_round == 0 and one.holds_round is None and not one.in_given and one.wording


def test_cost_rises_by_at_most_one_and_names_stay_merged() -> None:
    for sameness in Sameness:
        for bra in (False, True):
            expl = explore(given(bra, sameness), 3, rounds=4)
            for state, change, out in performed(expl):
                assert cost_rises_by_at_most_one(state, out, bra)
                assert names_stay_merged(state, out)
    s = given(False, Sameness.ANCHORED)
    assert not cost_rises_by_at_most_one(s, MState.of(4, [(0, 1)], (0, 1)), False)
    assert not cost_rises_by_at_most_one(s, MState(0, (), None), False)
    assert cost_rises_by_at_most_one(s, MState.of(1, [(0, 0)], (0, 0)), False)  # the identification now costs one
    assert not names_stay_merged(MState.of(2, [], (0, 0)), s)
    assert names_stay_merged(s, MState.of(2, [], (0, 0))) and names_stay_merged(s, s)


def test_what_a_change_can_lower() -> None:
    s = MState.of(3, [(0, 1), (0, 1), (1, 2)], (0, 1))
    assert lowered(s, perform(s, Change(Kind.ADD_TERM))) == ()
    assert lowered(s, perform(s, Change(Kind.REMOVE, 0, 1))) == ("total_multiplicity", "a_multiplicity", "size")
    assert lowered(s, perform(s, Change(Kind.ADD_ASSERTION, 2, 2))) == ("no_xrx",)
    assert lowered(s, perform(s, Change(Kind.IDENTIFY, 1, 2))) == ("terms", "size", "no_xrx")
    tri = MState.of(3, [(0, 1), (1, 2), (2, 0)], (0, 1))
    assert lowered(tri, perform(tri, Change(Kind.REMOVE, 1, 2))) == ("total_multiplicity", "a_multiplicity", "size", "fewest_classes")
    loop = MState.of(2, [(0, 1), (1, 1)], (0, 1))
    assert lowered(loop, perform(loop, Change(Kind.REMOVE, 1, 1))) == ("total_multiplicity", "a_multiplicity", "size")
    assert never_decreases(s, perform(s, Change(Kind.ADD_TERM))) and not never_decreases(s, perform(s, Change(Kind.REMOVE, 0, 1)))
    assert fewest_classes(s) == 2
    expl = explore(given(False, Sameness.ANCHORED), 3, rounds=4)
    seen: set[str] = set()
    for state, change, out in performed(expl):
        seen |= set(lowered(state, perform(state, change)))
    assert seen == {"terms", "total_multiplicity", "a_multiplicity", "size", "fewest_classes", "no_xrx"}

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixth_launchers.py`
- sha256: `e1ae5ebb7d1fd5b8373e2f7b48605c5aa4479770ab6d7fb49eb7033876c39c8b`
- words: 80

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

#: A flag unique to each launcher's own command line.
UNIQUE_FLAG = {"generate_sixth.py": "--reach-extra", "lean_report_sixth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_sixth.py", "lean_report_sixth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "sixth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixth_leanreport.py`
- sha256: `45559247630157e59428ea657bcda4266f33bb482638e51bf250c2f707ac12e8`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from sixth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Sixth.t' does not depend on any axioms\r\n\r\n'Seed.Sixth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Sixth").mkdir(parents=True)
    (root / "Sixth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Sixth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Sixth/Axioms.lean):\n'Seed.Sixth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Sixth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "sixth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixth_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixth_orbits.py`
- sha256: `f3a679c545ad7176fb889c06ce1513d8b9d5b794e2b5a4edc3a298998891c7e7`
- words: 815

```python
from __future__ import annotations

from itertools import product

import pytest

from fifth.orbits import count_free_all as count_free_fifth
from fifth.orbits import count_named as count_named_fifth
from sixth.explore import explore
from sixth.orbits import (
    APART_KINDS,
    MERGED_KINDS,
    NAMED_KINDS,
    _averaged,
    count_free,
    count_named,
    counts_by_lost,
    counts_by_lost_fifth,
    counts_upto,
    diag_cycles,
    layer_counts,
    lost_of_kind,
)
from sixth.state import MState, canonical, given
from xry.state import Sameness


def vectors(n: int, total: int) -> list[tuple[int, ...]]:
    """Every multiplicity vector on the `n²` pairs with the given total."""
    return [split for split in product(range(total + 1), repeat=n * n) if sum(split) == total]


def kind_of(state: MState) -> str:
    assert state.names is not None
    a, b = state.names
    if a == b:
        k = state.mult_of(a, a)
        return MERGED_KINDS[min(k, 2)]
    if state.has(a, b) and state.has(b, a):
        return "arb and bra"
    if state.has(a, b):
        return "arb only"
    if state.has(b, a):
        return "bra only"
    return "neither"


def brute_named(n: int, total: int, cap: int | None) -> dict[str, int]:
    seen: dict[str, set[MState]] = {kind: set() for kind in NAMED_KINDS}
    for mult in vectors(n, total):
        state = MState(n, mult)
        if cap is not None and any(state.mult_of(x, x) > cap for x in range(n)):
            continue
        for a in range(n):
            for b in range(n):
                named = MState(n, mult, (a, b))
                seen[kind_of(named)].add(canonical(named))
    return {kind: len(v) for kind, v in seen.items()}


def brute_free(n: int, total: int, one_way: bool = False, cap: int | None = None, off: bool = True) -> int:
    seen: set[MState] = set()
    for mult in vectors(n, total):
        state = MState(n, mult)
        pairs = state.pairs
        if one_way and any(x != y and state.has(y, x) for x, y in pairs):
            continue
        if cap is not None and any(state.mult_of(x, x) > cap for x in range(n)):
            continue
        if not off and any(x != y for x, y in pairs):
            continue
        seen.add(canonical(state))
    return len(seen)


def test_counts_agree_with_listing() -> None:
    for n, upto in ((1, 4), (2, 4), (3, 3)):
        for cap in (None, 0, 1, 2):  # cap>=2 exercises _at_least's capped "k or more" loop
            named = count_named(n, upto, cap)
            for t in range(upto + 1):
                assert {kind: named[kind][t] for kind in NAMED_KINDS} == brute_named(n, t, cap), (n, t, cap)
                assert count_free(n, upto, cap=cap)[t] == brute_free(n, t, cap=cap)
                assert count_free(n, upto, one_way=True, cap=cap)[t] == brute_free(n, t, one_way=True, cap=cap)
                assert count_free(n, upto, off=False, cap=cap)[t] == brute_free(n, t, off=False, cap=cap)
    assert diag_cycles((2, 1, 1)) == {2: 1, 1: 2}
    assert count_free(1, 3) == [1, 1, 1, 1] and count_free(1, 3, cap=1) == [1, 1, 0, 0]
    assert count_named(1, 2) == {
        "one term, crc not asserted": [1, 0, 0], "one term, crc once": [0, 1, 0], "one term, crc twice or more": [0, 0, 1],
        "neither": [0, 0, 0], "arb only": [0, 0, 0], "bra only": [0, 0, 0], "arb and bra": [0, 0, 0],
    }  # fmt: skip


def test_the_xrx_free_part_is_the_fifth_derivations_count() -> None:
    for n in range(1, 5):
        assert count_free(n, 8, cap=0) == count_free_fifth(n, 8)
        legal = count_named(n, 8, cap=0)
        theirs = count_named_fifth(n, 8)
        assert legal["one term, crc not asserted"] == theirs["a and b one term"]
        assert all(legal[kind] == theirs[kind] for kind in APART_KINDS)
        assert legal["one term, crc once"] == [0] * 9 == legal["one term, crc twice or more"]
        for sameness in Sameness:
            for bra in (False, True):
                ours = {k: v for k, v in counts_by_lost(sameness, bra, n, 8, cap=0).items() if any(v)}
                fifth = {k: v for k, v in counts_by_lost_fifth(sameness, bra, n, 8).items() if any(v)}
                assert ours == fifth, (sameness, bra, n)


def test_counts_by_destroyed_givens() -> None:
    assert lost_of_kind(False, "neither") == 1 and lost_of_kind(True, "one term, crc twice or more") == 1
    assert lost_of_kind(True, "one term, crc once") == 2 and lost_of_kind(False, "one term, crc once") == 1
    assert counts_by_lost(Sameness.FREE, False, 1, 3) == {2: [1, 0, 0, 0], 1: [0, 1, 1, 1]}
    assert counts_by_lost(Sameness.FREE, True, 1, 3) == {3: [1, 0, 0, 0], 2: [0, 1, 0, 0], 1: [0, 0, 1, 1]}
    two = counts_by_lost(Sameness.FREE, False, 2, 3)
    assert two[1] == [1, 1, 2, 2] and two[0][0] == 0 and sum(two[0]) + sum(two[1]) == sum(count_free(2, 3))
    both = counts_by_lost(Sameness.FREE, True, 2, 3)
    assert both[2] == [1, 1, 1, 0] and both[1][0] == 0 and both[0][:2] == [0, 0]
    for sameness in Sameness:
        for bra in (False, True):
            for n in range(1, 4):
                by_lost = counts_by_lost(sameness, bra, n, 6)
                assert counts_upto(sameness, bra, n, 6) == [sum(v[t] for v in by_lost.values()) for t in range(7)]
                assert set(by_lost) <= {0, 1, 2, 3}
                # Every state is counted exactly once: the total equals the count of all states.
                total = count_free(n, 6) if sameness is Sameness.FREE else [
                    sum(v[t] for v in count_named(n, 6).values()) for t in range(7)
                ]
                assert counts_upto(sameness, bra, n, 6) == total


def test_layer_counts_agree_with_the_exploration() -> None:
    for sameness in Sameness:
        for bra in (False, True):
            layers = layer_counts(sameness, bra, 4)
            assert layers[0] == 1
            expl = explore(given(bra, sameness), 5, rounds=3)
            assert expl.new_per_round == layers[:4], (sameness, bra)
    assert layer_counts(Sameness.ANCHORED, False, 1) == [1, 7]
    assert layer_counts(Sameness.FREE, False, 1) == [1, 7]


def test_averaging_refuses_a_fraction() -> None:
    with pytest.raises(ArithmeticError):
        _averaged([1], 2)

```

## `atlas/archive/040_genesis_ongoing/tests/test_sixth_state.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_sixth_state.py`
- sha256: `3b062e7162c1ee5118a64a67758aceda041a3ea485be00d89a3fa929a94d3124`
- words: 237

```python
from __future__ import annotations

import pytest

from fifth.state import MState as MStateFifth
from fifth.state import identify as identify_fifth
from fourth.state import MState as MStateFourth
from fourth.state import canonical as canonical_fourth
from sixth.state import (
    GIVEN_ASSERTIONS,
    GIVEN_TERMS,
    MState,
    asserts_some_xrx,
    canonical,
    forget_canonical_forms,
    given,
    identify,
    largest_xrx,
    named_xrx,
    names_one_term,
    remove,
    same,
)
from xry.state import Sameness


def test_the_state_is_the_fourth_derivations_and_the_operations_the_fifths() -> None:
    assert MState is MStateFourth is MStateFifth and canonical is canonical_fourth and identify is identify_fifth
    assert (GIVEN_TERMS, GIVEN_ASSERTIONS) == (2, 1)
    assert given(False, Sameness.ANCHORED) == MState.of(2, [(0, 1)], (0, 1))
    assert given(True, Sameness.FREE) == MState.of(2, [(0, 1), (1, 0)])


def test_xrx_is_a_pair_like_any_other() -> None:
    loop = MState.of(2, [(0, 1), (0, 0), (0, 0)], (0, 1))
    assert asserts_some_xrx(loop) and not loop.legal and largest_xrx(loop) == 2
    assert not asserts_some_xrx(given(False, Sameness.FREE)) and largest_xrx(given(False, Sameness.FREE)) == 0
    assert largest_xrx(MState(0, ())) == 0
    assert remove(loop, 0, 0) == MState.of(2, [(0, 1), (0, 0)], (0, 1))
    assert identify(MState.of(2, [(0, 1), (1, 0), (1, 1)], (0, 1)), 0, 1) == MState.of(1, [(0, 0)] * 3, (0, 0))
    assert same(MState.of(2, [(1, 1)]), MState.of(2, [(0, 0)]))
    assert canonical(MState.of(2, [(1, 1)], (1, 0))) == MState.of(2, [(0, 0)], (0, 1))


def test_the_xrx_at_the_named_term() -> None:
    merged = MState.of(2, [(0, 0), (0, 0), (1, 1)], (0, 0))
    assert names_one_term(merged) and named_xrx(merged) == 2
    assert named_xrx(MState.of(1, [], (0, 0))) == 0
    with pytest.raises(ValueError):
        named_xrx(given(False, Sameness.ANCHORED))
    with pytest.raises(ValueError):
        named_xrx(MState.of(1, [(0, 0)]))


def test_the_cache_of_least_writings_can_be_emptied() -> None:
    canonical(MState.of(2, [(1, 1)], (1, 0)))
    assert forget_canonical_forms() >= 1
    assert forget_canonical_forms() == 0

```

## `atlas/archive/040_genesis_ongoing/tests/test_state.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_state.py`
- sha256: `b04633c42b4acb54b7dca76187797a0311db14bbceb3a59382afc4f1ea792618`
- words: 424

```python
from __future__ import annotations

from itertools import permutations

import pytest

from xry.state import (
    LETTERS,
    Sameness,
    State,
    added,
    canonical,
    given,
    letter,
    rewrite,
    same,
)


def test_letters_leave_out_r() -> None:
    assert "r" not in LETTERS and len(LETTERS) == 25
    assert [letter(i) for i in (0, 1, 16, 17, 24)] == ["a", "b", "q", "s", "z"]
    assert letter(25) == "aa" and letter(26) == "ab" and letter(25 + 25 * 25) == "aaa"
    with pytest.raises(ValueError):
        letter(-1)


def test_letters_are_distinct() -> None:
    assert len({letter(i) for i in range(2000)}) == 2000


def test_state_rejects_what_is_not_there() -> None:
    with pytest.raises(ValueError):
        State(-1, 0)
    with pytest.raises(ValueError):
        State(2, 16)
    with pytest.raises(ValueError):
        State(2, -1)
    with pytest.raises(ValueError):
        State(2, 0, (0, 2))
    with pytest.raises(ValueError):
        State.of(2, [(0, 2)])


def test_reading_a_state() -> None:
    s = State.of(3, [(0, 1), (1, 0), (2, 2)], (0, 1))
    assert s.pairs == ((0, 1), (1, 0), (2, 2))
    assert s.m == 3
    assert s.has(0, 1) and not s.has(0, 2)
    assert s.related(1, 0) and not s.related(0, 2)
    assert s.loops == (2,) and not s.legal
    assert State.of(3, [(0, 1)]).legal
    assert s.key() == "3:01:0-1.1-0.2-2"
    assert State.of(2, []).key() == "2::"


def test_writing_a_state() -> None:
    assert given(False, Sameness.ANCHORED).written() == "terms a b; asserted arb"
    assert given(True, Sameness.FREE).written() == "terms a b; asserted arb bra"
    named = State.of(3, [(2, 0)], (2, 0))
    assert named.term_writing() == ("b", "c", "a")
    assert named.written() == "terms b c a; asserted arb"
    merged = State.of(2, [(1, 0)], (0, 0))
    assert merged.written() == "terms a c (a and b are one term); asserted cra"
    assert State.of(1, []).written() == "terms a; asserted nothing"


def test_canonical_is_the_same_for_every_rewriting() -> None:
    s = State.of(4, [(0, 1), (1, 2), (3, 1)], (2, 3))
    forms = {canonical(rewrite(s, p)) for p in permutations(range(4))}
    assert len(forms) == 1
    free = State.of(4, s.pairs)
    assert len({canonical(rewrite(free, p)) for p in permutations(range(4))}) == 1
    assert canonical(s) is canonical(s)  # the second call is a cache hit


def test_the_two_readings_of_sameness_differ() -> None:
    arb = State.of(2, [(0, 1)])
    bra = State.of(2, [(1, 0)])
    assert same(arb, bra)
    assert not same(State(2, arb.mask, (0, 1)), State(2, bra.mask, (0, 1)))
    assert same(State(2, arb.mask, (0, 1)), State(2, bra.mask, (1, 0)))
    assert not same(arb, State.of(3, [(0, 1)]))
    assert not same(arb, State(2, arb.mask, (0, 1)))


def test_no_terms_at_all_is_a_state_but_not_a_result() -> None:
    empty = State(0, 0)
    assert canonical(empty) == empty and empty.pairs == ()


def test_rewrite_needs_a_rewriting() -> None:
    with pytest.raises(ValueError):
        rewrite(State.of(2, []), (0, 0))


def test_what_is_given() -> None:
    a = given(False, Sameness.ANCHORED)
    b = given(True, Sameness.ANCHORED)
    assert a.names == (0, 1) and a.pairs == ((0, 1),)
    assert b.pairs == ((0, 1), (1, 0))
    assert given(False, Sameness.FREE).names is None
    assert added(a) == (0, 0) and added(b) == (0, 1)
    assert added(State.of(1, [])) == (-1, -1)

```

## `atlas/archive/040_genesis_ongoing/tests/test_tenth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_tenth_changes.py`
- sha256: `421526ff048f8bfe9085d79c79618c21e6a52d6c7a1e94600a5b56f2815b0895`
- words: 181

```python
from __future__ import annotations

import pytest

from ninth.changes import Change, Kind, changes
from ninth.state import DState, empty
from tenth.changes import leftover_counts, other_clears, tagged_perform
from tenth.leftover import LeftOver
from tenth.state import Tagged, added, has_term, tagged_start, written


def test_empty_has_one_change_leaving_nothing() -> None:
    total, nothing, clearable, uncleared = leftover_counts(empty())
    assert total == 1 == nothing and clearable == 0 == uncleared
    assert not has_term(empty()) and added(empty()) == (0, 0)
    assert written(empty()) == "no terms; asserted nothing"
    assert tagged_start() == Tagged(empty(), LeftOver.NOTHING_LEFT)


def test_other_clears_a_removal_is_false(monkeypatch: pytest.MonkeyPatch) -> None:
    ara = DState.of(1, [(0, 0)], [])
    remove = Change(Kind.REMOVE, "r", 0, 0)
    assert not other_clears(ara, remove)
    assert not other_clears(empty(), Change(Kind.ADD_TERM))
    both = DState.of(1, [(0, 0)], [(0, 0)])
    assert not other_clears(both, remove)
    monkeypatch.setattr("tenth.changes.same", lambda _a, _b: True)
    assert other_clears(ara, remove)


def test_tagged_perform_records_the_incoming_leftover() -> None:
    start = tagged_start()
    nxt = tagged_perform(start, Change(Kind.ADD_TERM))
    assert nxt.state == DState.of(1, [], []) and nxt.leftover is LeftOver.NOTHING_LEFT
    two = Tagged(DState.of(2, [(0, 1)], []), LeftOver.NOTHING_LEFT)
    merged = tagged_perform(two, Change(Kind.IDENTIFY, "", 0, 1))
    assert merged.leftover is LeftOver.UNCLEARED and merged.state.n == 1
    assert leftover_counts(DState.of(2, [(0, 1)], []))[3] >= 1
    assert any(c.kind is Kind.IDENTIFY for c in changes(DState.of(2, [], [])))

```

## `atlas/archive/040_genesis_ongoing/tests/test_tenth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_tenth_evidence.py`
- sha256: `51a9a68c22574742277c47d8f7c75dcc9c45de03b05048f553aa62cab6e93cd1`
- words: 852

```python
from __future__ import annotations

import json
from pathlib import Path

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from tenth import __main__ as cli
from tenth import evidence
from tenth.evidence import (
    Plan,
    compare_with_ninth,
    leftovers_ok,
    ninth_ok,
    run_tag,
    tagged_ok,
    write_all,
    write_given,
    write_run,
    write_tagged,
)
from tenth.explore import explore, leftover_performed
from tenth.invariants import check_leftovers
from tenth.leftover import LeftOver

SMALL = Plan(
    bound=3,
    rounds=4,
    deep_bound=2,
    deep_rounds=3,
    two_term_rounds=4,
    log_bound=2,
    log_rounds=2,
    tagged_bound=2,
    tagged_rounds=4,
)


def test_plan() -> None:
    assert Plan().bound == 3 and Plan().rounds == 6 and Plan().tagged_bound == 2
    assert Plan().runs() == ((3, 6), (3, 5), (2, 8)) and SMALL.runs() == ((3, 4), (2, 3), (2, 4))
    assert run_tag(3, 4) == "bound3_rounds4"


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    tagged = summary["tagged"]
    given = summary["given"]
    assert isinstance(runs, dict) and isinstance(tagged, dict) and isinstance(given, dict)
    assert given["three_outcomes_inhabited"] and given["leftover_of_the_first_change"] == "nothing left"
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["results_that_reach_what_is_given"] == 1
        if run["rounds"] >= 4:
            assert run["leftover_statements_holding_of_every_change"] == []
    assert tagged_ok(tagged)
    assert tagged["one_term_nothing_left_cost"] == 1 and tagged["one_term_clearable_cost"] == 3
    names = {p.name for p in tmp_path.iterdir()}
    assert "given.json" in names and "tagged.json" in names and "summary.json" in names
    assert "attempts_bound2_rounds2.jsonl" in names
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given_doc["the_first_change_leaves_nothing"]
    assert given_doc["two_term_empty_identify_leftover"] == "a leftover that a later change of the four kinds can clear"
    assert given_doc["two_term_between_identify_leftover"] == "a leftover that none of them can"
    assert not given_doc["other_relation_clears_a_removal"]
    two = runs["bound2_rounds4"]
    assert two["two_term_rounds_equal_closed_form"] is True
    assert two["leftovers"]["three_outcomes_inhabited"] is True


def test_check_leftovers_reports_disagreements(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 4)
    edges = check_leftovers(expl)
    assert edges.checked > 0 and not edges.additions_not_nothing and not edges.removals_not_clearable
    assert not edges.other_relation_cleared and not edges.identify_disagreements and not edges.clearing_failed
    assert edges.nothing_left and edges.clearable and edges.uncleared
    monkeypatch.setattr("tenth.explore.leftover_of", lambda _s, _c: LeftOver.UNCLEARED)
    forced_add = check_leftovers(expl)
    assert forced_add.additions_not_nothing and forced_add.removals_not_clearable
    monkeypatch.setattr("tenth.explore.leftover_of", lambda _s, _c: LeftOver.NOTHING_LEFT)
    forced = check_leftovers(expl)
    assert forced.removals_not_clearable and forced.identify_disagreements
    monkeypatch.setattr("tenth.invariants.other_clears", lambda _s, _c: True)
    monkeypatch.setattr("tenth.explore.leftover_of", lambda s, c: evidence.leftover_of(s, c))
    forced_other = check_leftovers(expl)
    assert forced_other.other_relation_cleared
    monkeypatch.setattr("tenth.invariants.clearing_change", lambda _c: None)
    assert check_leftovers(expl).clearing_failed


def test_compare_with_ninth_notices(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 3)
    good = compare_with_ninth(expl)
    assert ninth_ok(good) and good["same_results"]
    real = explore_ninth

    def drop_empty(start: DState, bound: int, rounds: int, keep_log: bool = False) -> object:
        got = real(start, bound, rounds, keep_log=keep_log)
        got.depth = {s: r for s, r in got.depth.items() if s.n != 0}
        return got

    monkeypatch.setattr(evidence, "explore_ninth", drop_empty)
    bad = compare_with_ninth(expl)
    assert not ninth_ok(bad) and bad["missing_results"] == [] and bad["extra_results"]
    real_seq = evidence.count_shortest_sequences

    def bump(expl_):  # type: ignore[no-untyped-def]
        got = real_seq(expl_)
        first = next(iter(got))
        got = dict(got)
        got[first] = got[first] + 1
        return got

    monkeypatch.setattr(evidence, "count_shortest_sequences", bump)
    monkeypatch.setattr(evidence, "explore_ninth", real)
    seq = compare_with_ninth(expl)
    assert seq["sequence_disagreements"]
    monkeypatch.setattr(evidence, "count_shortest_sequences", real_seq)
    shallow = explore(empty(), 3, 1)
    assert compare_with_ninth(shallow)["explored_equals_independent_count"]
    # A shifted round or a lost result is refused by the sequence count itself,
    # so the count is held at the unshifted exploration's to reach the round
    # and result comparisons.
    shifted = explore(empty(), 2, 3)
    fair = real_seq(shifted)
    monkeypatch.setattr(evidence, "count_shortest_sequences", lambda _e: fair)
    one = next(s for s in shifted.depth if s.n == 1)
    shifted.depth[one] += 1
    moved = compare_with_ninth(shifted)
    assert not ninth_ok(moved) and moved["round_disagreements"] == [one.key()]
    expl2 = explore(empty(), 2, 3)
    gone = next(s for s in list(expl2.depth) if s.n == 0)
    expl2.depth.pop(gone)
    lost = compare_with_ninth(expl2)
    assert not ninth_ok(lost) and lost["missing_results"] == [gone.key()]
    assert not lost["explored_equals_independent_count"]


def test_bare_criterion_agrees_with_the_search_and_catches_a_wrong_outcome(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from tenth.invariants import bare, bare_criterion
    from tenth.leftover import leftover_of, restores_in_one
    from tenth.changes import Change, Kind, changes

    loop_on_one = DState.of(2, [(1, 1)], [])
    ident = Change(Kind.IDENTIFY, "", 0, 1)
    assert bare(loop_on_one, 0) and not bare(loop_on_one, 1)
    assert bare_criterion(loop_on_one, ident) is LeftOver.CLEARABLE is leftover_of(loop_on_one, ident)
    two_loops = DState.of(2, [(0, 0)], [(1, 1)])
    assert bare_criterion(two_loops, ident) is LeftOver.UNCLEARED is leftover_of(two_loops, ident)
    expl = explore(empty(), 3, 4)
    seen = 0
    for state, change, _out, _left in leftover_performed(expl):
        if change.kind is Kind.IDENTIFY:
            seen += 1
            assert (bare_criterion(state, change) is LeftOver.CLEARABLE) == restores_in_one(state, change)
    assert seen > 0 and all(c.kind is not Kind.IDENTIFY for c in changes(empty()))
    flipped = {LeftOver.CLEARABLE: LeftOver.UNCLEARED, LeftOver.UNCLEARED: LeftOver.CLEARABLE}

    def wrong(state: DState, change: Change) -> LeftOver:
        right = leftover_of(state, change)
        return flipped.get(right, right) if change.kind is Kind.IDENTIFY else right

    monkeypatch.setattr("tenth.explore.leftover_of", wrong)
    assert check_leftovers(expl).identify_disagreements


def test_tagged_and_leftovers_ok_can_fail() -> None:
    assert not tagged_ok(
        {
            "more_results_than_the_ninth": False,
            "tagged_cost_exceeds_size": True,
            "one_term_nothing_left_cost": 1,
            "one_term_size": 1,
            "one_term_clearable_cost": 3,
        }
    )
    assert not leftovers_ok(
        {
            "split_agrees": False,
            "checked": 1,
            "additions_not_nothing": [],
            "removals_not_clearable": [],
            "other_relation_cleared": [],
            "identify_disagreements": [],
            "clearing_failed": [],
        }
    )


def test_write_run_two_term_formula_can_fail(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "two_term_round_count", lambda _r: -1)
    run = write_run(tmp_path, 2, 3, SMALL)
    assert run["two_term_rounds_equal_closed_form"] is False
    assert not cli.run_ok(run)
    deep = write_run(tmp_path, 3, 3, SMALL)
    assert deep["two_term_rounds_equal_closed_form"] is None


def test_write_tagged_and_given(tmp_path: Path) -> None:
    given = write_given(tmp_path)
    tagged = write_tagged(tmp_path, 2, 4)
    assert given["three_outcomes_inhabited"]
    assert tagged_ok(tagged)
    assert (tmp_path / "given.json").is_file() and (tmp_path / "tagged.json").is_file()


def test_main_writes_and_checks(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out = tmp_path / "evidence" / "tenth"
    argv = [
        "--out",
        str(out),
        "--bound",
        "2",
        "--rounds",
        "4",
        "--deep-bound",
        "2",
        "--deep-rounds",
        "3",
        "--two-term-rounds",
        "4",
        "--log-bound",
        "2",
        "--log-rounds",
        "2",
        "--tagged-bound",
        "2",
        "--tagged-rounds",
        "4",
    ]
    assert cli.main(argv) == 0
    assert "pass" in capsys.readouterr().out
    assert cli.main(argv + ["--check"]) == 0
    assert "identical" in capsys.readouterr().out
    (out / "given.json").write_text("{}\n", encoding="utf-8")
    assert cli.main(argv + ["--check"]) == 1
    assert "check:" in capsys.readouterr().out

```

## `atlas/archive/040_genesis_ongoing/tests/test_tenth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_tenth_explore.py`
- sha256: `f660d6175207566165725f91e4ff6393dc0dff8bef70d39ff1e444c65b26685e`
- words: 203

```python
from __future__ import annotations

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from tenth.cost import cost, tagged_cost
from tenth.explore import explore, explore_tagged, leftover_performed, tagged_order, tagged_performed
from tenth.leftover import LeftOver
from tenth.reach import tagged_reachable
from tenth.state import Tagged


def test_explore_matches_the_ninth() -> None:
    tenth = explore(empty(), 2, 4)
    ninth = explore_ninth(empty(), 2, 4)
    assert tenth.depth == ninth.depth
    assert tenth.new_per_round == ninth.new_per_round
    assert tenth.last_new_round == 4
    leftovers = {LeftOver.NOTHING_LEFT, LeftOver.CLEARABLE, LeftOver.UNCLEARED}
    seen = {leftover for _s, _c, _o, leftover in leftover_performed(tenth)}
    assert leftovers <= seen
    with_log = explore(empty(), 2, 4, keep_log=True)
    assert with_log.log and with_log.log[0].leftover is LeftOver.NOTHING_LEFT
    assert with_log.leftover_per_round[1]["nothing left"] >= 1
    assert with_log.leftover_per_round[3]["clearable"] + with_log.leftover_per_round[4]["clearable"] >= 1
    assert with_log.leftover_per_round[4]["uncleared"] >= 1
    assert with_log.awaiting


def test_tagged_has_more_results_and_a_cost_that_is_not_the_size() -> None:
    expl = explore_tagged(2, 4)
    ninth = explore_ninth(empty(), 2, 4)
    assert len(expl.depth) > len(ninth.depth)
    one = DState.of(1, [], [])
    nothing = Tagged(one, LeftOver.NOTHING_LEFT)
    clearable = Tagged(one, LeftOver.CLEARABLE)
    assert tagged_cost(expl, nothing) == cost(one) == 1
    found = tagged_cost(expl, clearable)
    assert found is not None and found > 1
    assert tagged_reachable(expl, expl.start, clearable)
    assert tagged_cost(expl, Tagged(one, LeftOver.UNCLEARED)) is None
    assert tagged_order(nothing)[-1] == LeftOver.NOTHING_LEFT.value
    steps = list(tagged_performed(expl))
    assert steps and steps[0][0] == expl.start
    with pytest.raises(ValueError, match="at least one term"):
        explore_tagged(0, 1)
    with pytest.raises(ValueError, match="not negative"):
        explore_tagged(2, -1)

```

## `atlas/archive/040_genesis_ongoing/tests/test_tenth_follows.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_tenth_follows.py`
- sha256: `3714ecfeb5e05f40288a71adbd804b0182866c8fea6dde1b5cde492fcc47fde3`
- words: 87

```python
from __future__ import annotations

from ninth.state import empty
from tenth.explore import explore
from tenth.follows import leftover_verdicts, leaves_clearable, leaves_nothing, leaves_uncleared, verdicts
from tenth.leftover import LeftOver


def test_leftover_statements_do_not_follow() -> None:
    expl = explore(empty(), 2, 4)
    found = leftover_verdicts(expl)
    names = {v.name for v in found}
    assert names == {"leaves_nothing", "leaves_clearable", "leaves_uncleared"}
    assert all(v.holds_at is not None and v.fails_at is not None and not v.follows for v in found)
    assert leaves_nothing(LeftOver.NOTHING_LEFT) and not leaves_nothing(LeftOver.CLEARABLE)
    assert leaves_clearable(LeftOver.CLEARABLE) and leaves_uncleared(LeftOver.UNCLEARED)
    state_v = verdicts(expl)
    assert state_v and any(not v.follows_within_bound for v in state_v)

```

## `atlas/archive/040_genesis_ongoing/tests/test_tenth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_tenth_launchers.py`
- sha256: `a1933acb80be756e99f69c79039ca927f7d8522efcfd76815e2cd912ec7f6356`
- words: 70

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

UNIQUE_FLAG = {"generate_tenth.py": "--tagged-rounds", "lean_report_tenth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_tenth.py", "lean_report_tenth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "tenth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_tenth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_tenth_leanreport.py`
- sha256: `842b2b84c3b96d51e80accb22d3281e373b7b982476222ff6f0f8205e4dc1caa`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from tenth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Tenth.t' does not depend on any axioms\r\n\r\n'Seed.Tenth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Tenth").mkdir(parents=True)
    (root / "Tenth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Tenth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Tenth/Axioms.lean):\n'Seed.Tenth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Tenth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "tenth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_tenth_leftover.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_tenth_leftover.py`
- sha256: `9814a73e7df7e287285bea72e246a5c419fefaf42945dd25cb1f9d4b1d65ca8d`
- words: 155

```python
from __future__ import annotations

import pytest

from ninth.changes import Change, Kind, changes, first_changes, perform
from ninth.state import DState, empty, same
from tenth.leftover import LeftOver, clearing_change, leftover_of, other_relation, restores_in_one


def test_three_outcomes_inhabited() -> None:
    first = first_changes()[0]
    assert leftover_of(empty(), first) is LeftOver.NOTHING_LEFT
    ara = DState.of(1, [(0, 0)], [])
    remove = Change(Kind.REMOVE, "r", 0, 0)
    assert leftover_of(ara, remove) is LeftOver.CLEARABLE
    later = clearing_change(remove)
    assert later is not None and same(perform(perform(ara, remove), later), ara)
    two = DState.of(2, [], [])
    ident = Change(Kind.IDENTIFY, "", 0, 1)
    assert leftover_of(two, ident) is LeftOver.CLEARABLE and restores_in_one(two, ident)
    between = DState.of(2, [(0, 1)], [])
    assert leftover_of(between, ident) is LeftOver.UNCLEARED and not restores_in_one(between, ident)
    assert str(LeftOver.NOTHING_LEFT) == "nothing left"
    assert clearing_change(first) is None


def test_additions_leave_nothing() -> None:
    one = DState.of(1, [], [])
    for change in changes(one):
        if change.kind in (Kind.ADD_TERM, Kind.ADD_ASSERTION):
            assert leftover_of(one, change) is LeftOver.NOTHING_LEFT


def test_other_relation() -> None:
    assert other_relation("r") == "s" and other_relation("s") == "r"
    with pytest.raises(ValueError, match="r or with s"):
        other_relation("t")

```

## `atlas/archive/040_genesis_ongoing/tests/test_third_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_third_changes.py`
- sha256: `31f8ae4e123fc9e41fa4b12648dc60b876e88e785d97c2fb52674a3c1e02a035`
- words: 467

```python
from __future__ import annotations

from collections.abc import Iterator

import pytest

from second.changes import changes as changes_second
from third.changes import (
    KINDS,
    REMOVAL_IMPOSSIBLE,
    answers,
    attempt_counts,
    changes,
    is_build_of,
    is_change,
    obstruction,
    perform,
)
from xry.changes import AnswerKind, Change, Kind
from xry.state import Sameness, State, given


def legal_states(upto: int) -> Iterator[State]:
    """Every legal state with 1..upto terms, in every writing, names on 0 and 1 % n."""
    for n in range(1, upto + 1):
        for mask in range(1 << (n * n)):
            state = State(n, mask, (0, 1 % n))
            if state.legal:
                yield state


def test_two_kinds_in_the_seeds_order() -> None:
    assert KINDS == (Kind.ADD_TERM, Kind.ADD_ASSERTION)
    assert not is_change(Change(Kind.REMOVE, 0, 1))
    assert not is_change(Change(Kind.IDENTIFY, 0, 1))
    assert all(is_change(Change(kind, 0, 1)) for kind in KINDS)
    assert "un-asserts" in REMOVAL_IMPOSSIBLE and "refusal" in REMOVAL_IMPOSSIBLE


def test_changes_are_the_second_derivations_without_identifications() -> None:
    seen = 0
    for state in legal_states(3):
        listed = changes(state)
        assert listed == tuple(c for c in changes_second(state) if c.kind is not Kind.IDENTIFY)
        kinds = [c.kind for c in listed]
        assert kinds == sorted(kinds, key=list(Kind).index)
        assert all(sum(c.additions) == 1 for c in listed)
        assert all(is_change(c) for c in listed)
        attempts, obstructed = attempt_counts(state)
        assert len(listed) == attempts == 1 + state.n * state.n - state.m
        assert sum(1 for c in listed if obstruction(state, c)) == obstructed == state.n
        seen += 1
    assert seen == 1 + 4 + 64
    s = State.of(3, [(0, 1), (1, 2)])
    assert len(changes(s)) == 1 + (9 - 2)


def test_perform_refuses_what_is_not_a_change() -> None:
    s = given(False, Sameness.FREE)
    with pytest.raises(ValueError):
        perform(s, Change(Kind.REMOVE, 0, 1))
    with pytest.raises(ValueError):
        perform(s, Change(Kind.IDENTIFY, 0, 1))
    assert perform(s, Change(Kind.ADD_TERM)) == State.of(3, [(0, 1)])
    assert perform(s, Change(Kind.ADD_ASSERTION, 1, 0)) == given(True, Sameness.FREE)
    assert not perform(s, Change(Kind.ADD_ASSERTION, 0, 0)).legal


def test_obstructed_exactly_when_xrx_is_added() -> None:
    seen = 0
    for state in legal_states(3):
        for change in changes(state):
            blocked = bool(obstruction(state, change))
            assert blocked == (not perform(state, change).legal)
            assert blocked == (change.kind is Kind.ADD_ASSERTION and change.x == change.y)
            if blocked:
                assert obstruction(state, change) == ((change.x, change.x),)
            seen += blocked
    assert seen > 0


def test_answers_to_adding_xrx() -> None:
    s = given(False, Sameness.ANCHORED)
    change = Change(Kind.ADD_ASSERTION, 0, 0)
    got = answers(s, change)
    assert [a.kind for a in got] == [AnswerKind.REFUSE, AnswerKind.BUILD, AnswerKind.BUILD]
    assert all(a.result.legal for a in got)
    refuse = got[0]
    assert refuse.result == s and refuse.performed == 0 and not refuse.completes
    for build in got[1:]:
        assert build.performed == 2 and not build.completes
        assert [c.kind for c in build.further] == [Kind.ADD_TERM, Kind.ADD_ASSERTION]
        assert is_build_of(build.result, s, change)
    assert got[1].result.pairs == ((0, 1), (0, 2))
    assert got[2].result.pairs == ((0, 1), (2, 0))


def test_only_an_obstructed_change_of_the_seed_is_answered() -> None:
    s = given(False, Sameness.ANCHORED)
    with pytest.raises(ValueError):
        answers(s, Change(Kind.ADD_TERM))
    with pytest.raises(ValueError):
        answers(s, Change(Kind.ADD_ASSERTION, 1, 0))
    with pytest.raises(ValueError):
        answers(s, Change(Kind.IDENTIFY, 0, 1))


def test_no_answer_removes_the_obstruction() -> None:
    for state in legal_states(3):
        for change in changes(state):
            if obstruction(state, change):
                kinds = [a.kind for a in answers(state, change)]
                assert AnswerKind.REMOVE_OBSTRUCTION not in kinds
                assert kinds == [AnswerKind.REFUSE, AnswerKind.BUILD, AnswerKind.BUILD]

```

## `atlas/archive/040_genesis_ongoing/tests/test_third_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_third_evidence.py`
- sha256: `58664b0eccde901d588d8d3f14fe77a1b520a2e21a136f3a3b88afe664f311bf`
- words: 1418

```python
from __future__ import annotations

import csv
import json
from pathlib import Path

import pytest

from third import __main__ as cli
from third import evidence
from third.changes import REMOVAL_IMPOSSIBLE
from third.evidence import (
    Plan,
    check_changes,
    check_free_cost,
    same_as_second,
    write_all,
    write_census,
    write_given,
    write_reach,
    write_run,
)
from third.explore import explore
from xry.state import Sameness, State, canonical, given

SMALL = Plan(
    free_bound=3,
    anchored_bound=3,
    census_bound=4,
    log_bound=2,
    reach_bound=3,
    rounds=14,
    layers_upto=4,
    count_upto=3,
)


def test_plan_is_the_second_derivations() -> None:
    assert Plan().bound(Sameness.FREE) == 5 and Plan().bound(Sameness.ANCHORED) == 4
    assert Plan().census_bound == 5 and Plan().reach_bound == 3 and Plan().log_bound == 3


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    reach = summary["reachability"]
    census = summary["anchored_census"]
    assert isinstance(runs, dict) and isinstance(reach, dict) and isinstance(census, dict)
    assert len(runs) == 4 and len(reach) == 4 and len(census) == 2
    for tag, run in runs.items():
        assert cli.run_ok(run)
        assert run["frontier_entries"] == run["frontier_states"] * 7
        assert run["frontier_attempts"] == run["frontier_states"] * 4
        assert run["answers_removing_the_obstruction"] == 0
        assert run["changes_checked"] > 0
        assert run["results_that_reach_what_is_given"] == 1
        assert run["results_reached_by_one_sequence"] >= 1
        assert run["sequences_of_changes_total"] > run["results"]
        for name in ("no_xrx", "at_least_two_terms", "something_asserted"):
            assert name in run["statements_holding_in_every_result"]
        assert cli.reach_ok(reach[tag])
        assert reach[tag]["unordered_pairs_reachable_both_ways"] == 0
        assert reach[tag]["pairs_reachable_under_second_seed_only"] > 0
        assert (
            reach[tag]["ordered_pairs_reachable"] + reach[tag]["pairs_reachable_under_second_seed_only"]
            == reach[tag]["ordered_pairs_reachable_under_second_seed"]
        )
    for count in census.values():
        assert cli.census_ok(count) and count["bound_on_terms"] == 4
    assert census["anchored/without_bra"]["results"] == 2 + 32 + 1056
    assert runs["free/without_bra"]["sequences_of_changes_total"] == runs["anchored/without_bra"]["sequences_of_changes_total"]
    anchored = runs["anchored/without_bra"]
    assert "arb_asserted" in anchored["statements_holding_in_every_result"]
    assert "bra_asserted" in anchored["statements_that_do_not_follow"]
    assert "bra_asserted" in runs["anchored/with_bra"]["statements_holding_in_every_result"]
    assert summary["given"] == {"states_on_given_terms": 2, "listed_builds_that_are_not_builds": 0}
    assert summary["free_cost_closed_form_mismatches"] == []
    assert summary["independent_counts"] == {
        "free/without_bra": [0, 2, 15],
        "free/with_bra": [0, 1, 9],
        "anchored/without_bra": [0, 2, 32],
        "anchored/with_bra": [0, 1, 16],
    }

    names = {p.name for p in tmp_path.iterdir()}
    for tag in ("free_without_bra", "free_with_bra", "anchored_without_bra", "anchored_with_bra"):
        for stem in ("results", "added", "frontier", "rounds", "follows", "reach_bound3"):
            assert f"{stem}_{tag}.csv" in names
        assert f"attempts_bound2_{tag}.jsonl" in names
    assert {"given.json", "counts.csv", "summary.json", "MANIFEST.sha256"} <= names

    with (tmp_path / "rounds_free_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        rounds = list(csv.DictReader(handle))
    assert len(rounds) == SMALL.rounds + 1
    assert [row["new_results_within_bound"] for row in rounds[:3]] == ["1", "2", "4"]
    assert [row["new_results_second_derivation_without_identifications"] for row in rounds[:3]] == ["1", "2", "4"]
    assert rounds[2]["new_results_without_bound_by_formula"] == "5"
    assert rounds[5]["new_results_without_bound_by_formula"] == ""
    assert rounds[1]["changes_attempted_so_far"] == "4" and rounds[1]["of_which_obstructed"] == "2"

    with (tmp_path / "frontier_anchored_with_bra.csv").open(encoding="utf-8", newline="") as handle:
        frontier = list(csv.DictReader(handle))
    assert len(frontier) == 16
    assert {(r["leaves_by_the_change"], r["leaves_by_a_build"]) for r in frontier} == {("1", "6")}

    with (tmp_path / "results_anchored_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        results = list(csv.DictReader(handle))
    assert len(results) == 2 + 32
    assert all(r["round_first_reached"] == r["fewest_changes_by_formula"] for r in results)
    assert [r["reaches_what_is_given"] for r in results] == ["1"] + ["0"] * 33
    assert results[0]["sequences_of_changes"] == "1" and results[0]["changes_attempted"] == "4"
    assert results[0]["obstructed_additions"] == "2" and results[0]["fewest_classes"] == "2"
    assert min(int(r["terms_added_to_given"]) for r in results) == 0
    assert all(int(r["changes_attempted"]) == 1 + int(r["terms"]) ** 2 - int(r["assertions"]) for r in results)

    doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    root = doc["anchored/without_bra"]
    assert root["state"] == "terms a b; asserted arb"
    assert root["changes"] == 4 and root["of_which_obstructed"] == 2
    assert [a["change"] for a in root["attempts"]] == ["add a term", "add ara", "add bra", "add brb"]
    add_ara = root["attempts"][1]
    assert add_ara["obstruction"] == ["ara"] and add_ara["remove_the_obstruction"] == REMOVAL_IMPOSSIBLE
    assert [a["answer"] for a in add_ara["answers"]] == ["refused", "build structure", "build structure"]
    assert add_ara["answers"][1]["further"] == ["add a term", "add arc"]
    assert root["attempts"][0]["remove_the_obstruction"] is None
    assert root["builds_with_one_added_term"]["add ara"]["one_term_builds"] == 6
    assert root["reaches_the_other_beginning"] and not root["reaches_the_one_term_state"]
    assert not doc["anchored/with_bra"]["reaches_the_other_beginning"]
    assert doc["free/without_bra"]["reaches_the_other_beginning"]
    assert not doc["free/with_bra"]["reaches_the_other_beginning"]
    assert doc["anchored/with_bra"]["changes"] == 3 and len(doc["anchored/with_bra"]["attempts"]) == 3

    log = (tmp_path / "attempts_bound2_free_with_bra.jsonl").read_text(encoding="utf-8")
    lines = [json.loads(line) for line in log.splitlines()]
    assert all(line["round"] >= 1 for line in lines)
    assert all(
        (line["remove_the_obstruction"] == REMOVAL_IMPOSSIBLE) == bool(line["obstruction"])
        for line in lines
    )
    assert not any("identify" in line["change"] for line in lines)

    with (tmp_path / "reach_bound3_anchored_without_bra.csv").open(encoding="utf-8", newline="") as handle:
        pairs = list(csv.DictReader(handle))
    assert len(pairs) == 34 * 34
    start = next(p for p in pairs if p["from"] == p["to"] == "2:01:0-1")
    assert start["reachable"] == "1" and start["embedding"] == "0 1"
    assert start["reachable_under_second_seed"] == "1"
    assert all(p["reachable_under_second_seed"] == "1" for p in pairs if p["reachable"] == "1")
    assert sum(1 for p in pairs if p["reachable"] == "1") == reach["anchored/without_bra"]["ordered_pairs_reachable"]


def test_evidence_is_regenerable(tmp_path: Path) -> None:
    write_all(tmp_path / "one", SMALL)
    write_all(tmp_path / "two", SMALL)
    one = (tmp_path / "one" / "MANIFEST.sha256").read_text(encoding="utf-8")
    assert one == (tmp_path / "two" / "MANIFEST.sha256").read_text(encoding="utf-8")
    assert b"\r" not in (tmp_path / "one" / "summary.json").read_bytes()


def test_free_cost_check_is_the_second_derivations() -> None:
    assert check_free_cost(3) == (2 * (1 + 3 + 16), [])


def test_a_listed_build_that_is_not_a_build_is_counted(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(evidence, "is_build_of", lambda build, state, change: False)
    assert write_given(tmp_path)["listed_builds_that_are_not_builds"] == 72


def test_check_changes_reports_every_kind_of_failure(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=14)
    check = check_changes(expl)
    assert check.checked > 0
    assert check.round_not_raised_by_one == () and check.counts_lowered_by == ()
    assert check.fewest_classes_lowered_by == ()
    monkeypatch.setattr(evidence, "fewest_classes", lambda state: -state.m)
    assert check_changes(expl).fewest_classes_lowered_by
    monkeypatch.setattr(evidence, "never_decreases", lambda state, out: False)
    lowered = check_changes(expl).counts_lowered_by
    assert lowered and " / add " in lowered[0]
    expl.depth[canonical(State.of(3, [(0, 1)]))] = 5
    assert check_changes(expl).round_not_raised_by_one


def test_same_as_second_compares_every_series() -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=14)
    other = explore(given(False, Sameness.FREE), 3, rounds=14)
    assert same_as_second(expl, other)
    other.attempts_per_round[-1] += 1
    assert not same_as_second(expl, other)


def test_reach_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable_by_search", lambda s, bound: set())
    got = write_reach(tmp_path, Sameness.FREE, False, SMALL)
    assert not got["embedding_agrees_with_search"] and got["disagreements"]
    stray = State.of(1, [])
    monkeypatch.setattr(evidence, "reachable_by_search", lambda s, bound: {stray})
    got = write_reach(tmp_path, Sameness.FREE, False, SMALL)
    assert "not a result" in str(got["disagreements"])


def test_reach_counts_pairs_the_second_seed_does_not_reach(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(evidence, "reachable_second", lambda s, t: False)
    got = write_reach(tmp_path, Sameness.FREE, True, SMALL)
    here = got["pairs_reachable_here_but_not_under_second_seed"]
    assert isinstance(here, int) and here > 0 and here == got["ordered_pairs_reachable"]
    assert got["ordered_pairs_reachable_under_second_seed"] == 0
    assert not cli.reach_ok(got)


def test_mutual_reachability_would_be_counted(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # No two distinct results are mutually reachable under this seed (Lean
    # `Reach2.antisymm`), so `unordered_pairs_reachable_both_ways` is 0 and the
    # `mutual` counter never fires on a real run.  Forcing `reachable` to report
    # a reverse makes the counter and the summary field rise, so the check that
    # reachability is one-way is not vacuous.
    monkeypatch.setattr(evidence, "reachable", lambda s, t: True)
    got = write_reach(tmp_path, Sameness.ANCHORED, False, SMALL)
    both = got["unordered_pairs_reachable_both_ways"]
    assert isinstance(both, int) and both > 0
    assert not cli.reach_ok(got)


def test_fewer_rounds_than_the_bound_needs(tmp_path: Path) -> None:
    few = Plan(free_bound=4, anchored_bound=3, census_bound=0, log_bound=2, rounds=1, layers_upto=4, count_upto=2)
    run = write_run(tmp_path, Sameness.FREE, False, few)
    assert run["rounds_agreeing_with_unbounded_formula"] == [True, True]
    assert run["attempts_equal_formula_1_plus_n_squared_minus_m"]
    assert run["obstructed_equal_formula_n"]
    assert run["changes_checked"] == 2 and run["sequences_of_changes_total"] == 1 + 2


def test_census_can_be_turned_off(tmp_path: Path) -> None:
    plan = Plan(free_bound=2, anchored_bound=2, census_bound=0, log_bound=2, reach_bound=2, rounds=3, layers_upto=2, count_upto=2)
    assert write_all(tmp_path, plan)["anchored_census"] == {}
    count = write_census(Sameness.ANCHORED, True, 3, 10)
    assert count["results"] == 1 + 16 and count["frontier_states"] == 16 and count["frontier_entries"] == 16 * 7
    assert count[cli.SAME_AS_SECOND]


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = [
        "--out", str(tmp_path), "--free-bound", "3", "--anchored-bound", "3", "--census-bound", "4",
        "--log-bound", "2", "--reach-bound", "3", "--rounds", "14", "--layers-upto", "4", "--count-upto", "3",
    ]  # fmt: skip
    assert cli.main(args) == 0
    out = capsys.readouterr().out
    assert out.count("checks pass") == 4 + 2 + 1 and "FAIL" not in out
    assert "census at bound 4: 1090 results" in out
    assert cli.main([*args, "--check"]) == 0
    assert "matches a fresh regeneration" in capsys.readouterr().out
    (tmp_path / "counts.csv").write_text("edited\n", encoding="utf-8")
    assert cli.main([*args, "--check"]) == 1
    out = capsys.readouterr().out
    assert "differs: counts.csv" in out and "DIFFERS FROM a fresh regeneration" in out


GOOD_RUN: dict[str, object] = {
    "results": 1,
    "explored_equals_independent_count": True,
    "round_equals_cost_formula_for_every_result": True,
    "rounds_agreeing_with_unbounded_formula": [True],
    cli.SAME_AS_SECOND: True,
    "additions_never_negative": True,
    "attempts_equal_formula_1_plus_n_squared_minus_m": True,
    "obstructed_equal_formula_n": True,
    "answers_reaching_something_new": [],
    "answers_removing_the_obstruction": 0,
    "round_not_raised_by_one": [],
    "counts_lowered_by": [],
    "fewest_classes_lowered_by": [],
    "frontier_entries_are_1_plus_2N_per_state_with_N_terms": True,
    "results_that_reach_what_is_given": 1,
}

GOOD_REACH: dict[str, object] = {
    "embedding_agrees_with_search": True,
    "ordered_pairs": 1,
    "unordered_pairs_reachable_both_ways": 0,
    "pairs_reachable_here_but_not_under_second_seed": 0,
}


def test_every_check_is_needed() -> None:
    assert cli.run_ok(GOOD_RUN)
    for key, bad in [
        ("rounds_agreeing_with_unbounded_formula", []),
        ("rounds_agreeing_with_unbounded_formula", [True, False]),
        (cli.SAME_AS_SECOND, False),
        ("round_not_raised_by_one", ["x"]),
        ("counts_lowered_by", ["x"]),
        ("results_that_reach_what_is_given", 2),
        ("attempts_equal_formula_1_plus_n_squared_minus_m", False),
    ]:
        assert not cli.run_ok({**GOOD_RUN, key: bad}), key
    assert cli.reach_ok(GOOD_REACH)
    for key, bad in [
        ("ordered_pairs", 0),
        ("unordered_pairs_reachable_both_ways", 1),
        ("pairs_reachable_here_but_not_under_second_seed", 1),
        ("embedding_agrees_with_search", False),
    ]:
        assert not cli.reach_ok({**GOOD_REACH, key: bad}), key
    census: dict[str, object] = {
        "explored_equals_independent_count": True,
        "round_equals_cost_formula_for_every_result": True,
        cli.SAME_AS_SECOND: True,
    }
    assert cli.census_ok(census)
    assert not cli.census_ok({**census, cli.SAME_AS_SECOND: False})


def test_command_line_fails_when_a_check_fails(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    bad = {**GOOD_RUN, "explored_equals_independent_count": False}
    reach = {"free/without_bra": dict(GOOD_REACH)}
    census: dict[str, object] = {
        "anchored/without_bra": {
            "bound_on_terms": 4,
            "results": 1,
            "explored_equals_independent_count": False,
            "round_equals_cost_formula_for_every_result": True,
            cli.SAME_AS_SECOND: True,
        }
    }
    shared: dict[str, object] = {
        "given": {"listed_builds_that_are_not_builds": 0},
        "free_cost_closed_form_mismatches": [],
    }
    monkeypatch.setattr(
        cli,
        "write_all",
        lambda out, plan: {
            "runs": {"free/without_bra": bad},
            "reachability": reach,
            "anchored_census": census,
            **shared,
        },
    )
    assert cli.main(["--out", str(tmp_path)]) == 1
    out = capsys.readouterr().out
    assert "free/without_bra: 1 results, checks FAIL" in out
    assert "census at bound 4: 1 results, checks FAIL" in out
    bad["explored_equals_independent_count"] = True
    census.clear()
    shared["free_cost_closed_form_mismatches"] = ["x"]
    assert cli.main(["--out", str(tmp_path)]) == 1
    assert "given and free cost: checks FAIL" in capsys.readouterr().out

```

## `atlas/archive/040_genesis_ongoing/tests/test_third_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_third_explore.py`
- sha256: `ee8cc1d6c2e297ab023357799df7d1a5bc6de9c36b50563a78f860c8fec660c1`
- words: 886

```python
from __future__ import annotations

import pytest

from second.explore import explore as explore_second
from third import explore as module
from third.changes import Answer, AnswerKind, Change, Kind, attempt_counts, changes
from third.cost import contains_given, cost
from third.explore import (
    Exploration,
    attempt,
    check_answers,
    count_sequences,
    explore,
    performed,
    removal_answers,
)
from third.orbits import count_results, layer_counts
from xry.state import Sameness, State, canonical, given

COMBOS = [(s, bra) for s in Sameness for bra in (False, True)]


def test_explore_needs_a_legal_start_within_the_bound() -> None:
    with pytest.raises(ValueError):
        explore(State.of(1, [(0, 0)]), 3)
    with pytest.raises(ValueError):
        explore(given(False, Sameness.FREE), 1)


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_everything_within_the_bound_is_reached_at_its_cost(sameness: Sameness, bra: bool) -> None:
    bound = 3
    expl = explore(given(bra, sameness), bound, rounds=30)
    for n in range(1, bound + 1):
        explored = [0] * (n * (n - 1) + 1)
        for state in expl.depth:
            if state.n == n:
                explored[state.m] += 1
        assert explored == count_results(sameness, bra, n)
    assert all(state.legal and canonical(state) == state for state in expl.depth)
    assert all(cost(state, bra) == r for state, r in expl.depth.items())
    if sameness is Sameness.ANCHORED:
        assert all(contains_given(state, bra) for state in expl.depth)
    assert all(state.n >= 2 and state.m >= 1 for state in expl.depth)
    assert expl.depth[expl.start] == 0
    assert sum(expl.new_per_round) == len(expl.depth)
    assert expl.new_per_round[expl.last_new_round] > 0
    assert not any(expl.new_per_round[expl.last_new_round + 1 :])


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_same_as_the_second_derivation_without_identifications(sameness: Sameness, bra: bool) -> None:
    bound = 4 if sameness is Sameness.FREE else 3
    ours = explore(given(bra, sameness), bound, rounds=30)
    theirs = explore_second(given(bra, sameness), bound, rounds=30, additions_only=True)
    assert ours.depth == theirs.depth
    assert ours.new_per_round == theirs.new_per_round
    assert ours.attempts_per_round == theirs.attempts_per_round
    assert ours.obstructed_per_round == theirs.obstructed_per_round
    assert ours.frontier == theirs.frontier


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_early_rounds_agree_with_the_count_without_bound(sameness: Sameness, bra: bool) -> None:
    bound = 4 if sameness is Sameness.FREE else 3
    expl = explore(given(bra, sameness), bound, rounds=bound)
    exact = layer_counts(sameness, bra, bound)
    assert expl.new_per_round[: bound - 1] == exact[: bound - 1]
    assert expl.new_per_round[bound - 1] < exact[bound - 1]


def test_the_frontier_is_exactly_the_attempts_that_leave_the_bound() -> None:
    bound = 3
    expl = explore(given(False, Sameness.ANCHORED), bound, rounds=30)
    full = [s for s in expl.depth if s.n == bound]
    assert {leave.state for leave in expl.frontier} == set(full)
    assert len(expl.frontier) == len(full) * (1 + 2 * bound)
    by_change = [leave for leave in expl.frontier if leave.by == "the change"]
    assert all(leave.change.kind is Kind.ADD_TERM for leave in by_change)
    assert len(by_change) == len(full)


def test_attempts_are_counted_round_by_round_and_logged() -> None:
    expl = explore(given(True, Sameness.FREE), 3, rounds=20, keep_log=True)
    assert expl.attempts_per_round[0] == 0
    assert expl.attempts_per_round[1] == len(changes(expl.start)) == 3
    assert expl.obstructed_per_round[1] == 2
    assert expl.attempts_per_round == sorted(expl.attempts_per_round)
    assert len(expl.log) == expl.attempts_per_round[-1]
    assert len(expl.log) == sum(len(changes(s)) for s in expl.depth)
    assert expl.attempts_per_round[-1] == sum(attempt_counts(s)[0] for s in expl.depth)
    assert expl.obstructed_per_round[-1] == sum(attempt_counts(s)[1] for s in expl.depth)
    first = expl.log[0]
    assert first.change == Change(Kind.ADD_TERM) and first.outcome is not None
    blocked = next(rec for rec in expl.log if rec.obstruction)
    assert [a.kind for a in blocked.answers] == [AnswerKind.REFUSE, AnswerKind.BUILD, AnswerKind.BUILD]
    beyond = [rec for rec in expl.log if rec.beyond]
    assert beyond and all(rec.change.kind is Kind.ADD_TERM for rec in beyond)


def test_one_attempt() -> None:
    s = given(False, Sameness.FREE)
    assert attempt(s, Change(Kind.ADD_TERM), 2).beyond
    ok = attempt(s, Change(Kind.ADD_TERM), 3)
    assert ok.outcome == canonical(State.of(3, [(0, 1)])) and not ok.answers
    blocked = attempt(s, Change(Kind.ADD_ASSERTION, 1, 1), 3)
    assert blocked.obstruction == ((1, 1),) and len(blocked.answers) == 3


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_answers_reach_nothing_new(sameness: Sameness, bra: bool) -> None:
    expl = explore(given(bra, sameness), 3, rounds=30)
    check = check_answers(expl)
    assert check.failures == ()
    assert check.obstructed > 0 and check.answers_within > 0 and check.answers_beyond > 0
    assert removal_answers(expl) == 0


def test_check_answers_reports_what_is_missing() -> None:
    start = canonical(given(False, Sameness.FREE))
    hollow = Exploration(
        start=start,
        bound=3,
        rounds=0,
        depth={start: 0},
        new_per_round=[1],
        attempts_per_round=[0],
        obstructed_per_round=[0],
        frontier=[],
    )
    check = check_answers(hollow)
    assert check.failures and all("/" in f for f in check.failures)
    late = explore(start, 3, rounds=30)
    late.depth[canonical(State.of(3, [(0, 1), (0, 2)]))] = 99
    assert any("build structure" in f for f in check_answers(late).failures)


def test_removal_answers_would_be_counted(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(given(False, Sameness.FREE), 2, rounds=5)

    def fake(state: State, change: Change) -> tuple[Answer, ...]:
        return (Answer(AnswerKind.REMOVE_OBSTRUCTION, (), True, state),)

    monkeypatch.setattr(module, "answers", fake)
    assert removal_answers(expl) > 0


@pytest.mark.parametrize(("sameness", "bra"), COMBOS)
def test_every_change_raises_the_round_by_one(sameness: Sameness, bra: bool) -> None:
    expl = explore(given(bra, sameness), 3, rounds=30)
    edges = list(performed(expl))
    assert edges
    assert all(expl.depth[out] == expl.depth[state] + 1 for state, _, out in edges)
    assert all(out.n + out.m == state.n + state.m + 1 for state, _, out in edges)
    assert len(edges) == sum(attempt_counts(s)[0] - attempt_counts(s)[1] for s in expl.depth if s.n < 3) + sum(
        attempt_counts(s)[0] - attempt_counts(s)[1] - 1 for s in expl.depth if s.n == 3
    )


def test_sequences_are_counted_and_the_witnesses_differ() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 3, rounds=30)
    seqs = count_sequences(expl)
    assert seqs[expl.start] == 1
    both = canonical(State.of(2, [(0, 1), (1, 0)], (0, 1)))
    assert seqs[both] == 1
    three = canonical(State.of(3, [(0, 1), (1, 0)], (0, 1)))
    assert seqs[three] == 2  # add the term then `bra`, or `bra` then the term
    star = canonical(State.of(3, [(0, 1), (0, 2)], (0, 1)))
    assert seqs[star] == 1  # the term must come before `arc`
    assert all(count >= 1 for count in seqs.values())
    free = count_sequences(explore(given(False, Sameness.FREE), 3, rounds=30))
    assert sum(free.values()) == sum(seqs.values()) == 393
    with_bra = count_sequences(explore(given(True, Sameness.ANCHORED), 3, rounds=30))
    free_bra = count_sequences(explore(given(True, Sameness.FREE), 3, rounds=30))
    assert sum(free_bra.values()) == sum(with_bra.values()) == 66


def test_sequence_count_refuses_a_change_that_does_not_raise_the_round() -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=30)
    expl.depth[canonical(State.of(3, [(0, 1)]))] = 5
    with pytest.raises(ValueError, match="does not raise the round by one"):
        count_sequences(expl)


def test_bound_four_anchored() -> None:
    expl = explore(given(False, Sameness.ANCHORED), 4)
    assert len(expl.depth) == 2 + 32 + 1056
    assert expl.last_new_round == 13
    assert all(cost(state, False) == r for state, r in expl.depth.items())

```

## `atlas/archive/040_genesis_ongoing/tests/test_third_invariants.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_third_invariants.py`
- sha256: `1354b5bd531698ff7adee377d60f8f5e851350505367460a5060d81d04e46adc`
- words: 166

```python
from __future__ import annotations

from third.changes import changes, obstruction, perform
from third.explore import explore
from third.invariants import fewest_classes, never_decreases
from xry.state import Sameness, State, canonical, given


def test_never_decreases() -> None:
    s = State.of(2, [(0, 1)])
    assert never_decreases(s, State.of(3, [(0, 1)]))
    assert never_decreases(s, State.of(2, [(0, 1), (1, 0)]))
    assert not never_decreases(s, s)  # size did not rise
    assert not never_decreases(s, State.of(1, [], None))  # a term gone
    assert not never_decreases(State.of(3, [(0, 1), (0, 2)]), State.of(4, [(0, 1)]))  # an assertion gone
    assert not never_decreases(s, State.of(4, [(0, 1)]))  # rose by two


def test_fewest_classes_is_the_second_derivations() -> None:
    assert fewest_classes(State.of(2, [(0, 1)])) == 2
    assert fewest_classes(State.of(3, [(0, 1), (1, 2), (2, 0)])) == 3


def test_nothing_decreases_along_a_change_and_classes_can_rise() -> None:
    expl = explore(given(False, Sameness.FREE), 3, rounds=30)
    rose = 0
    for state in expl.depth:
        before = fewest_classes(state)
        for change in changes(state):
            if obstruction(state, change):
                continue
            out = perform(state, change)
            if out.n > 3:
                continue
            assert never_decreases(state, out)
            after = fewest_classes(canonical(out))
            assert after >= before
            rose += after > before
    assert rose > 0

```

## `atlas/archive/040_genesis_ongoing/tests/test_third_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_third_launchers.py`
- sha256: `36429384d281053c34e48f47a0bd0d2d9b5b54022f8d59bbc2214cc69a01de3f`
- words: 92

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

#: A flag unique to each launcher's own command line: `--census-bound` belongs
#: to the evidence generator, `--lean` to the axiom-report writer.
UNIQUE_FLAG = {"generate_third.py": "--census-bound", "lean_report_third.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_third.py", "lean_report_third.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "third" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_third_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_third_leanreport.py`
- sha256: `877e2d9f46caf446e4451d56c46e397883887c5302dd3181326f3867d86bb997`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from third import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Third.t' does not depend on any axioms\r\n\r\n'Seed.Third.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Third").mkdir(parents=True)
    (root / "Third" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Third/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Third/Axioms.lean):\n'Seed.Third.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Third/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "third"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_third_reach.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_third_reach.py`
- sha256: `49745e6cac47ec4c316afcbdb5e14b092f5061e02f2f0e0caa671a9ee812a310`
- words: 522

```python
from __future__ import annotations

import pytest

from second.reach import reachable as reachable_second
from third.explore import explore
from third.reach import contains, embedding, embeds, reachable, reachable_by_search
from xry.state import Sameness, State, canonical, given

ARB = given(False, Sameness.ANCHORED)
BOTH = given(True, Sameness.ANCHORED)


def test_contains_as_written() -> None:
    star = State.of(3, [(0, 1), (0, 2)], (0, 1))
    assert contains(ARB, star) and not contains(star, ARB)
    assert contains(ARB, ARB) and contains(ARB, BOTH) and not contains(BOTH, ARB)
    assert not contains(ARB, State.of(3, [(0, 1), (0, 2)]))  # names on one side only
    assert not contains(ARB, State.of(3, [(0, 1), (0, 2)], (1, 0)))  # names moved
    assert not contains(ARB, State.of(3, [(1, 0), (0, 2)], (0, 1)))  # arb missing
    assert contains(given(False, Sameness.FREE), State.of(3, [(0, 1), (2, 0)]))


def test_embeds() -> None:
    star = State.of(3, [(0, 1), (0, 2)], (0, 1))
    assert embeds((0, 1), ARB, star)
    assert not embeds((0, 0), State.of(2, [], (0, 0)), State.of(1, [], (0, 0)))  # not one-to-one
    assert not embeds((1, 0), ARB, star)  # names not carried
    free = State.of(2, [(0, 1)])
    assert embeds((2, 0), free, State.of(3, [(2, 0)])) and not embeds((0, 0), free, State.of(2, [(0, 0)]))


def test_embedding_needs_names_on_both_sides_or_neither() -> None:
    with pytest.raises(ValueError):
        embedding(given(False, Sameness.FREE), ARB)


def test_embedding_examples() -> None:
    assert embedding(ARB, State.of(3, [(0, 1)], (0, 1))) == (0, 1)
    assert embedding(ARB, BOTH) == (0, 1)
    assert embedding(BOTH, ARB) is None
    assert embedding(ARB, State.of(1, [], (0, 0))) is None
    assert embedding(State.of(1, [], (0, 0)), ARB) is None
    assert embedding(State.of(2, [], (0, 0)), State.of(2, [], (0, 1))) is None  # a = b on one side
    three = State.of(3, [(0, 1), (1, 2), (2, 0)], (0, 1))
    six = State.of(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], (0, 1))
    assert embedding(six, three) is None  # the second seed carried it; no embedding
    assert reachable_second(six, three) and not reachable(six, three)
    assert embedding(three, six) is None
    free = State.of(3, [(0, 1), (1, 2)])
    assert embedding(free, State.of(2, [(0, 1), (1, 0)])) is None  # the second seed merged terms
    around = State.of(3, [(1, 0), (0, 2), (2, 1)])
    q = embedding(free, around)
    assert q is not None and embeds(q, free, around)
    assert embedding(free, State.of(3, [(0, 1)])) is None


def test_what_is_given_is_never_returned_to() -> None:
    star = State.of(3, [(0, 1), (0, 2)], (0, 1))
    assert reachable(ARB, star) and not reachable(star, ARB)
    assert reachable(ARB, BOTH) and not reachable(BOTH, ARB)
    square = State.of(4, [(0, 1), (1, 0), (0, 3), (3, 0), (2, 1), (1, 2), (2, 3), (3, 2)], (0, 1))
    assert reachable(BOTH, square) and not reachable(square, BOTH)
    assert reachable_second(square, BOTH)


def test_search_stays_within_the_bound() -> None:
    assert reachable_by_search(ARB, 2) == {ARB, BOTH}
    assert reachable_by_search(BOTH, 2) == {BOTH}
    assert len(reachable_by_search(ARB, 3)) == 2 + 32


@pytest.mark.parametrize(("sameness", "bra"), [(Sameness.FREE, False), (Sameness.ANCHORED, True)])
def test_embeddings_agree_with_the_search_and_are_one_way(sameness: Sameness, bra: bool) -> None:
    bound = 3
    results = set(explore(given(bra, sameness), bound, rounds=30).depth)
    for s in results:
        found = reachable_by_search(s, bound)
        assert found <= results
        assert found == {t for t in results if reachable(s, t)}
        assert canonical(s) in found
        for t in found:
            assert reachable_second(s, t)
            if t != s:
                assert not reachable(t, s)


def test_reachable_states_contain_what_is_given() -> None:
    for t in explore(ARB, 3, rounds=30).depth:
        q = embedding(ARB, t)
        assert q is not None and q[0] != q[1] and t.has(q[0], q[1])

```

## `atlas/archive/040_genesis_ongoing/tests/test_third_reused.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_third_reused.py`
- sha256: `f11eb331d6ec61910b5496e9f662acb5b5351b396c7a5af0d96c467384057049`
- words: 232

```python
"""The modules that re-export second-derivation functions still describe the third seed."""

from __future__ import annotations

from second import cost as cost_second
from second import follows as follows_second
from second import orbits as orbits_second
from third import cost, follows, orbits
from third.explore import explore
from xry.state import Sameness, State, given


def test_cost_is_the_second_derivations_closed_form() -> None:
    assert cost.cost is cost_second.cost and cost.cost_free is cost_second.cost_free
    for sameness in Sameness:
        for bra in (False, True):
            assert cost.cost(given(bra, sameness), bra) == 0
    assert cost.cost_anchored(State.of(3, [(0, 1), (0, 2)], (0, 1)), False) == 2
    assert cost.cost_free(State.of(3, []), False) is None
    assert cost.given_size(True) == 4 and cost.has_two_way(State.of(2, [(0, 1), (1, 0)]))
    assert cost.contains_given(State.of(2, [(0, 1)], (0, 1)), False)
    assert cost.cost_free_by_placement(State.of(2, [(0, 1)]), False) == 0


def test_counts_are_the_second_derivations() -> None:
    assert orbits.count_results is orbits_second.count_results
    assert orbits.layer_counts is orbits_second.layer_counts
    assert [sum(orbits.count_results(Sameness.ANCHORED, False, n)) for n in range(1, 5)] == [0, 2, 32, 1056]
    assert orbits.layer_counts(Sameness.FREE, False, 2) == [1, 2, 5]


def test_statements_are_the_second_derivations_and_hold_again() -> None:
    assert follows.verdicts is follows_second.verdicts
    assert follows.EXTRA == (follows.at_least_two_terms,)
    for bra in (False, True):
        expl = explore(given(bra, Sameness.ANCHORED), 3, rounds=30)
        found = {v.statement: v for v in follows.verdicts(expl)}
        for name in ("arb_asserted", "names_apart", "something_asserted", "at_least_two_terms", "no_xrx"):
            assert found[name].follows_within_bound and not found[name].independent
        assert found["bra_asserted"].follows_within_bound == bra
        for name in ("exactly_two_terms", "any_two_related", "every_term_mentioned"):
            assert found[name].independent
        assert found["passes_on"].independent == (not bra)
    free = {v.statement: v for v in follows.verdicts(explore(given(True, Sameness.FREE), 3, rounds=30))}
    assert "bra_asserted" not in free and free["both_ways_never"].holds_at is None

```

## `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_changes.py`
- sha256: `224ef7cd469fe3d0d253672b131f9603bcc5f61ecbde45e60b04f2cc20f715cd`
- words: 86

```python
from __future__ import annotations

from ninth.changes import Change, Kind, first_changes
from ninth.state import DState, empty
from thirteenth.changes import coarse_of_outcome
from thirteenth.coarse import coarse
from thirteenth.state import added, has_term, written


def test_empty_has_one_change() -> None:
    assert first_changes() == (Change(Kind.ADD_TERM),)
    assert not has_term(empty()) and added(empty()) == (0, 0)
    assert written(empty()) == "no terms; asserted nothing"
    assert coarse_of_outcome(empty(), Change(Kind.ADD_TERM)) == coarse(DState.of(1, [], []))


def test_add_assertion_coarser_ignores_the_relation() -> None:
    two = DState.of(2, [], [])
    add_r = Change(Kind.ADD_ASSERTION, "r", 0, 1)
    add_s = Change(Kind.ADD_ASSERTION, "s", 0, 1)
    assert coarse_of_outcome(two, add_r) == coarse_of_outcome(two, add_s)

```

## `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_coarse.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_coarse.py`
- sha256: `750ae323a935105a013172e0548af2d191179576fc824798b3c25073d6d137cc`
- words: 184

```python
from __future__ import annotations

import pytest

from ninth.changes import Change, Kind, perform
from ninth.state import DState, empty, same, swap
from thirteenth.coarse import (
    add_r_or_s_same_coarser,
    coarse,
    coarse_key,
    determines,
    same_coarser,
    splits,
    swap_keeps_coarse,
)


def test_empty_determines_and_between_does_not() -> None:
    two = DState.of(2, [], [])
    between = DState.of(2, [(0, 1)], [])
    swapped = swap(between)
    assert determines(empty()) and determines(two)
    assert splits(empty()) == 1 and splits(two) == 1
    assert not determines(between)
    assert splits(between) == 2
    assert same_coarser(between, swapped)
    assert not same(between, swapped)
    assert coarse(between) == coarse(swapped)
    assert coarse(between).size == between.size
    assert swap_keeps_coarse(between)
    assert add_r_or_s_same_coarser(two, 0, 1)
    added_r = perform(two, Change(Kind.ADD_ASSERTION, "r", 0, 1))
    added_s = perform(two, Change(Kind.ADD_ASSERTION, "s", 0, 1))
    assert same_coarser(added_r, added_s) and not same(added_r, added_s)
    assert coarse_key(between) == coarse_key(swapped)


def test_both_relations_and_errors() -> None:
    both = DState.of(2, [(0, 1)], [(0, 1)])
    assert splits(both) == 3
    assert determines(both) is False
    assert swap_keeps_coarse(both)
    assert coarse(both).mult[1] == 2
    one = DState.of(1, [(0, 0)], [])
    other = DState.of(1, [], [(0, 0)])
    assert same_coarser(one, other) and one != other
    assert splits(one) == 2
    three = DState.of(3, [(0, 1)], [(1, 2)])
    assert same_coarser(three, swap(three))
    assert not determines(three)
    with pytest.raises(TypeError, match="two-relation"):
        from thirteenth.changes import coarse_of_outcome

        coarse_of_outcome("no", Change(Kind.ADD_TERM))

```

## `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_evidence.py`
- sha256: `97c93ed160a58949d9050ff93c7121a17ac2f2bb394940ff7f4885cbf12a89a2`
- words: 712

```python
from __future__ import annotations

import json
from pathlib import Path

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from thirteenth import __main__ as cli
from thirteenth import evidence
from thirteenth.evidence import (
    Plan,
    coarse_ok,
    coarses_ok,
    compare_with_ninth,
    ninth_ok,
    run_tag,
    write_all,
    write_coarse,
    write_given,
    write_run,
)
from thirteenth.explore import CoarseExploration, explore, explore_coarse
from thirteenth.invariants import check_coarses
from thirteenth.coarse import determines, splits, swap_keeps_coarse

SMALL = Plan(
    bound=3,
    rounds=4,
    deep_bound=2,
    deep_rounds=3,
    two_term_rounds=4,
    log_bound=2,
    log_rounds=2,
    coarse_bound=2,
    coarse_rounds=5,
)


def test_plan() -> None:
    assert Plan().bound == 3 and Plan().rounds == 6 and Plan().coarse_bound == 2
    assert Plan().runs() == ((3, 6), (3, 5), (2, 8)) and SMALL.runs() == ((3, 4), (2, 3), (2, 4))
    assert run_tag(3, 4) == "bound3_rounds4"


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    coarse = summary["coarse"]
    given = summary["given"]
    assert isinstance(runs, dict) and isinstance(coarse, dict) and isinstance(given, dict)
    assert given["r_and_s_same_coarser"] and given["r_and_s_differ_finer"]
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["results_that_reach_what_is_given"] == 1
        if run["rounds"] >= 3:
            assert "determines_finer" not in run["coarse_statements_holding_of_every_result"]
    assert coarse_ok(coarse)
    names = {p.name for p in tmp_path.iterdir()}
    assert "given.json" in names and "coarse.json" in names and "summary.json" in names
    assert "attempts_bound2_rounds2.jsonl" in names
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given_doc["r_and_s_same_coarser"]
    assert not given_doc["two_term_between_determines"]
    assert given_doc["empty_determines"]
    two = runs["bound2_rounds4"]
    assert two["two_term_rounds_equal_closed_form"] is True
    assert two["coarses"]["not_determines_count"] >= 1


def test_check_coarses_reports_disagreements(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 4)
    edges = check_coarses(expl)
    assert edges.checked > 0 and not edges.not_sum and not edges.not_size
    assert not edges.not_swap and not edges.determines_when_asserted
    assert edges.determines_count and edges.not_determines_count
    monkeypatch.setattr("thirteenth.invariants.determines", lambda _s: True)
    forced = check_coarses(expl)
    assert forced.determines_when_asserted
    monkeypatch.setattr("thirteenth.invariants.determines", lambda _s: False)
    forced_empty = check_coarses(expl)
    assert forced_empty.not_determines_when_empty
    monkeypatch.setattr("thirteenth.invariants.determines", determines)
    monkeypatch.setattr("thirteenth.invariants.swap_keeps_coarse", lambda _s: False)
    forced_swap = check_coarses(expl)
    assert forced_swap.not_swap
    monkeypatch.setattr("thirteenth.invariants.swap_keeps_coarse", swap_keeps_coarse)
    monkeypatch.setattr("thirteenth.invariants.splits", lambda _s: -1)
    forced_splits = check_coarses(expl)
    assert forced_splits.splits_mismatch
    monkeypatch.setattr("thirteenth.invariants.splits", splits)
    monkeypatch.setattr("thirteenth.invariants.add_r_or_s_same_coarser", lambda *_a: False)
    monkeypatch.setattr("thirteenth.invariants.same_coarser", lambda *_a: False)
    forced_add = check_coarses(expl)
    assert forced_add.add_r_s_fail
    from fourth.state import MState
    from thirteenth.invariants import _splits_of

    monkeypatch.setattr(
        "thirteenth.invariants.coarse",
        lambda s: MState(s.n, (0,) * (s.n * s.n), None),
    )
    forced_sum = check_coarses(expl)
    assert forced_sum.not_sum
    assert _splits_of("no") == -1
    assert coarses_ok({"checked": 0})


def test_compare_with_ninth_notices(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 3)
    good = compare_with_ninth(expl)
    assert ninth_ok(good) and good["same_results"]
    real = explore_ninth

    def drop_empty(start: DState, bound: int, rounds: int, keep_log: bool = False) -> object:
        got = real(start, bound, rounds, keep_log=keep_log)
        got.depth = {s: r for s, r in got.depth.items() if s.n != 0}
        return got

    monkeypatch.setattr(evidence, "explore_ninth", drop_empty)
    bad = compare_with_ninth(expl)
    assert not ninth_ok(bad) and bad["missing_results"] == [] and bad["extra_results"]
    real_seq = evidence.count_shortest_sequences

    def bump(expl_):  # type: ignore[no-untyped-def]
        got = real_seq(expl_)
        first = next(iter(got))
        got = dict(got)
        got[first] = got[first] + 1
        return got

    monkeypatch.setattr(evidence, "count_shortest_sequences", bump)
    monkeypatch.setattr(evidence, "explore_ninth", real)
    seq = compare_with_ninth(expl)
    assert seq["sequence_disagreements"]
    monkeypatch.setattr(evidence, "count_shortest_sequences", real_seq)
    expl2 = explore(empty(), 2, 3)
    gone = next(s for s in list(expl2.depth) if s.n == 0)
    expl2.depth.pop(gone)
    ninth_depth = explore_ninth(empty(), 2, 3).depth
    assert gone not in expl2.depth and gone in ninth_depth


def test_coarse_and_coarses_ok_can_fail() -> None:
    assert not coarse_ok(
        {
            "fewer_results_than_the_ninth": False,
            "extra_results": 0,
            "between_and_swap_same_coarse": True,
            "between_and_swap_differ_finer": True,
            "one_term_coarse_cost": 1,
            "one_term_size": 1,
            "coarse_cost_failure_count": 0,
            "coarse_cost_equals_size": True,
            "explored_equals_seventh_count": True,
        }
    )
    assert not coarses_ok(
        {
            "split_agrees": False,
            "checked": 1,
            "not_sum": [],
            "not_size": [],
            "not_swap": [],
            "determines_when_asserted": [],
            "not_determines_when_empty": [],
            "splits_mismatch": [],
            "add_r_s_fail": [],
        }
    )


def test_write_run_two_term_formula_can_fail(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "two_term_round_count", lambda _r: -1)
    run = write_run(tmp_path, 2, 3, SMALL)
    assert run["two_term_rounds_equal_closed_form"] is False
    assert not cli.run_ok(run)
    deep = write_run(tmp_path, 3, 3, SMALL)
    assert deep["two_term_rounds_equal_closed_form"] is None


def test_shallow_count_and_coarse_cost_failure(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    shallow = explore(empty(), 3, 1)
    block = compare_with_ninth(shallow)
    assert block["explored_equals_independent_count"]
    real = explore_coarse

    def bump(bound: int, rounds: int) -> CoarseExploration:
        expl = real(bound, rounds)
        first = next(iter(expl.depth))
        expl.depth[first] = expl.depth[first] + 10
        return expl

    monkeypatch.setattr(evidence, "explore_coarse", bump)
    doc = write_coarse(tmp_path, 2, 2)
    count = doc["coarse_cost_failure_count"]
    assert isinstance(count, int) and count >= 1


def test_write_coarse_and_given(tmp_path: Path) -> None:
    given = write_given(tmp_path)
    coarse = write_coarse(tmp_path, 2, 5)
    assert given["r_and_s_same_coarser"]
    assert coarse_ok(coarse)
    assert (tmp_path / "given.json").is_file() and (tmp_path / "coarse.json").is_file()


def test_main_writes_and_checks(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out = tmp_path / "evidence" / "thirteenth"
    argv = [
        "--out",
        str(out),
        "--bound",
        "2",
        "--rounds",
        "3",
        "--deep-bound",
        "2",
        "--deep-rounds",
        "2",
        "--two-term-rounds",
        "3",
        "--log-bound",
        "2",
        "--log-rounds",
        "2",
        "--coarse-bound",
        "2",
        "--coarse-rounds",
        "4",
    ]
    assert cli.main(argv) == 0
    capsys.readouterr()
    assert cli.main(argv + ["--check"]) == 0
    out2 = capsys.readouterr().out
    assert "check: identical" in out2
    (out / "given.json").write_text("{}", encoding="utf-8")
    assert cli.main(argv + ["--check"]) == 1

```

## `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_explore.py`
- sha256: `7bb562a27bead3bbd3f0f334c66a0bfa07263d3a5b12b1546e985ebbd9bb91a8`
- words: 145

```python
from __future__ import annotations

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from thirteenth.cost import coarse_cost, cost
from thirteenth.explore import coarse_performed, explore, explore_coarse
from thirteenth.reach import coarse_reachable
from thirteenth.coarse import coarse


def test_explore_matches_the_ninth() -> None:
    thirteenth = explore(empty(), 2, 4)
    ninth = explore_ninth(empty(), 2, 4)
    assert thirteenth.depth == ninth.depth
    assert thirteenth.new_per_round == ninth.new_per_round
    assert thirteenth.last_new_round == 4
    with_log = explore(empty(), 2, 4, keep_log=True)
    assert with_log.log
    assert with_log.awaiting
    assert any(rec.coarser is not None for rec in with_log.log)


def test_coarse_has_fewer_results_and_cost_is_the_size() -> None:
    expl = explore_coarse(2, 5)
    ninth = explore_ninth(empty(), 2, 5)
    assert len(expl.depth) < len(ninth.depth)
    one = coarse(DState.of(1, [], []))
    assert coarse_cost(expl, one) == cost(DState.of(1, [], [])) == 1
    assert coarse_reachable(expl, expl.start, one)
    with pytest.raises(ValueError, match="at least one term"):
        explore_coarse(0, 1)
    with pytest.raises(ValueError, match="not negative"):
        explore_coarse(2, -1)
    small = explore_coarse(2, 2)
    steps = list(coarse_performed(small))
    assert steps
    beyond = list(coarse_performed(explore_coarse(2, 3)))
    assert beyond

```

## `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_follows.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_follows.py`
- sha256: `7bf7e2e4bb6a3756b4785bee6bc1a463b7ff4e36440bfb15b024a650e6b84d71`
- words: 283

```python
from __future__ import annotations

from ninth.state import DState, empty
from thirteenth.explore import explore
from thirteenth.follows import (
    both_relations,
    coarse_verdicts,
    determines_finer,
    unique_split,
    swap_same_coarse,
    verdicts,
)


def test_coarse_statements_do_not_follow() -> None:
    expl = explore(empty(), 2, 4)
    found = coarse_verdicts(expl)
    names = {v.name for v in found}
    assert names == {"determines_finer", "unique_split", "swap_same_coarse", "both_relations"}
    by_name = {v.name: v for v in found}
    assert by_name["determines_finer"].holds_at is not None and by_name["determines_finer"].fails_at is not None
    assert by_name["swap_same_coarse"].holds_at is not None
    assert not by_name["determines_finer"].follows
    two = DState.of(2, [], [])
    between = DState.of(2, [(0, 1)], [])
    both = DState.of(2, [(0, 1)], [(0, 1)])
    assert determines_finer(two) and unique_split(two)
    assert not determines_finer(between)
    assert swap_same_coarse(between)
    assert both_relations(both)
    state_v = verdicts(expl)
    assert state_v and any(not v.follows_within_bound for v in state_v)


def test_swap_same_coarse_excludes_a_result_equal_to_its_own_exchange() -> None:
    """A state whose exchange is the same result up to renaming is not a
    'different finer result with the same coarser writing', though its written
    r and s tuples differ (regression for the r != s test)."""
    from ninth.state import same, swap
    from thirteenth.coarse import same_coarser
    from thirteenth.invariants import check_coarses

    # r asserts 1 r 1, s asserts 0 s 0: exchanging and renaming term 0 <-> 1
    # gives the same result, so it is not a swap-collapse.
    self_sym = DState.of(2, [(1, 1)], [(0, 0)])
    assert self_sym.r != self_sym.s
    assert same(self_sym, swap(self_sym)) and same_coarser(self_sym, swap(self_sym))
    assert not swap_same_coarse(self_sym)
    # It reaches such a state within the bound and does not count it.
    expl = explore(empty(), 3, 6)
    assert any(same(s, swap(s)) and s.r != s.s for s in expl.depth)
    counted = sum(1 for s in expl.depth if swap_same_coarse(s))
    check = check_coarses(expl)
    assert check.swap_collapses == counted
    assert check.swap_collapses == sum(
        1 for s in expl.depth if not same(s, swap(s)) and same_coarser(s, swap(s))
    )

```

## `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_launchers.py`
- sha256: `b08cc179e0976ddefd5aee374c3f9f304d97355b908e9270552de6768b0d49ee`
- words: 70

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

UNIQUE_FLAG = {"generate_thirteenth.py": "--coarse-rounds", "lean_report_thirteenth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_thirteenth.py", "lean_report_thirteenth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "thirteenth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_thirteenth_leanreport.py`
- sha256: `6c01381ca281c0d8a3e3d2e84f30327a2a660bb206b2e40784d131f95a6803f4`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from thirteenth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Thirteenth.t' does not depend on any axioms\r\n\r\n'Seed.Thirteenth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Thirteenth").mkdir(parents=True)
    (root / "Thirteenth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Thirteenth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Thirteenth/Axioms.lean):\n'Seed.Thirteenth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Thirteenth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "thirteenth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_twelfth_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twelfth_changes.py`
- sha256: `22ed6629d5422fdd5cf7c49f641e9a8618bc47a447a17cda815fecb387cc1b6d`
- words: 130

```python
from __future__ import annotations

import pytest

from ninth.changes import Change, Kind, first_changes
from ninth.state import DState, empty
from twelfth.changes import record_of_change, recorded_perform
from twelfth.record import record_of
from twelfth.state import Recorded, added, has_term, recorded_start, written


def test_empty_has_one_change_and_no_record() -> None:
    assert first_changes() == (Change(Kind.ADD_TERM),)
    assert not has_term(empty()) and added(empty()) == (0, 0)
    assert written(empty()) == "no terms; asserted nothing"
    assert recorded_start() == Recorded(empty(), None)
    assert record_of_change(empty(), Change(Kind.ADD_TERM)) is None


def test_identify_attaches_a_record_other_kinds_keep_it() -> None:
    two = DState.of(2, [(0, 1)], [])
    ident = Change(Kind.IDENTIFY, "", 0, 1)
    rec = record_of(two, 0, 1)
    assert record_of_change(two, ident) == rec
    start = Recorded(two, None)
    after = recorded_perform(start, ident)
    assert after.n == 1 and after.record == rec and after.size == after.state.size
    kept = recorded_perform(after, Change(Kind.ADD_TERM))
    assert kept.n == 2 and kept.record == rec
    with pytest.raises(TypeError, match="two-relation"):
        record_of_change("no", ident)

```

## `atlas/archive/040_genesis_ongoing/tests/test_twelfth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twelfth_evidence.py`
- sha256: `e2b7b848503cc699de923cee5f3fa6c5be0f85e77de082e1d63f68181de8bf75`
- words: 679

```python
from __future__ import annotations

import json
from pathlib import Path

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from twelfth import __main__ as cli
from twelfth import evidence
from twelfth.evidence import (
    Plan,
    compare_with_ninth,
    ninth_ok,
    recorded_ok,
    records_ok,
    run_tag,
    write_all,
    write_given,
    write_recorded,
    write_run,
)
from twelfth.explore import RecordedExploration, explore, explore_recorded
from twelfth.invariants import check_records
from twelfth.record import record_determined_by_rel, restores_listed

SMALL = Plan(
    bound=3,
    rounds=4,
    deep_bound=2,
    deep_rounds=3,
    two_term_rounds=4,
    log_bound=2,
    log_rounds=2,
    recorded_bound=2,
    recorded_rounds=5,
)


def test_plan() -> None:
    assert Plan().bound == 3 and Plan().rounds == 6 and Plan().recorded_bound == 2
    assert Plan().runs() == ((3, 6), (3, 5), (2, 8)) and SMALL.runs() == ((3, 4), (2, 3), (2, 4))
    assert run_tag(3, 4) == "bound3_rounds4"


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    runs = summary["runs"]
    recorded = summary["recorded"]
    given = summary["given"]
    assert isinstance(runs, dict) and isinstance(recorded, dict) and isinstance(given, dict)
    assert given["r_record_not_s"] and given["identify_drops_a_term"]
    for tag, run in runs.items():
        assert cli.run_ok(run), tag
        assert run["results_that_reach_what_is_given"] == 1
        if run["rounds"] >= 4:
            assert "empty_record" not in run["record_statements_holding_of_every_identification"]
    assert recorded_ok(recorded)
    names = {p.name for p in tmp_path.iterdir()}
    assert "given.json" in names and "recorded.json" in names and "summary.json" in names
    assert "attempts_bound2_rounds2.jsonl" in names
    given_doc = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given_doc["r_record_not_s"]
    assert given_doc["two_term_empty_restored"]
    assert not given_doc["two_term_between_restored"]
    assert given_doc["identify_drops_a_term"]
    two = runs["bound2_rounds4"]
    assert two["two_term_rounds_equal_closed_form"] is True
    assert two["records"]["differs"] >= 1


def test_check_records_reports_disagreements(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 4)
    edges = check_records(expl)
    assert edges.checked > 0 and not edges.not_determined_by_rel
    assert not edges.nonempty_restored and not edges.empty_not_restored_isolated
    assert not edges.swap_mismatch
    assert edges.empty_records and edges.nonempty_records and edges.differs
    monkeypatch.setattr("twelfth.invariants.record_determined_by_rel", lambda *_a: False)
    forced = check_records(expl)
    assert forced.not_determined_by_rel
    monkeypatch.setattr("twelfth.invariants.record_determined_by_rel", record_determined_by_rel)
    monkeypatch.setattr("twelfth.invariants.restores_listed", lambda *_a: True)
    forced_rest = check_records(expl)
    assert forced_rest.nonempty_restored
    monkeypatch.setattr("twelfth.invariants.restores_listed", lambda *_a: False)
    forced_empty = check_records(expl)
    assert forced_empty.empty_not_restored_isolated
    monkeypatch.setattr("twelfth.invariants.restores_listed", restores_listed)
    monkeypatch.setattr("twelfth.invariants.swap", lambda s: s)
    forced_swap = check_records(expl)
    assert forced_swap.swap_mismatch


def test_compare_with_ninth_notices(monkeypatch: pytest.MonkeyPatch) -> None:
    expl = explore(empty(), 2, 3)
    good = compare_with_ninth(expl)
    assert ninth_ok(good) and good["same_results"]
    real = explore_ninth

    def drop_empty(start: DState, bound: int, rounds: int, keep_log: bool = False) -> object:
        got = real(start, bound, rounds, keep_log=keep_log)
        got.depth = {s: r for s, r in got.depth.items() if s.n != 0}
        return got

    monkeypatch.setattr(evidence, "explore_ninth", drop_empty)
    bad = compare_with_ninth(expl)
    assert not ninth_ok(bad) and bad["missing_results"] == [] and bad["extra_results"]
    real_seq = evidence.count_shortest_sequences

    def bump(expl_):  # type: ignore[no-untyped-def]
        got = real_seq(expl_)
        first = next(iter(got))
        got = dict(got)
        got[first] = got[first] + 1
        return got

    monkeypatch.setattr(evidence, "count_shortest_sequences", bump)
    monkeypatch.setattr(evidence, "explore_ninth", real)
    seq = compare_with_ninth(expl)
    assert seq["sequence_disagreements"]
    monkeypatch.setattr(evidence, "count_shortest_sequences", real_seq)
    shifted = explore(empty(), 2, 3)
    one = next(s for s in shifted.depth if s.n == 1)
    ninth_depth = explore_ninth(empty(), 2, 3).depth
    shifted.depth[one] += 1
    assert shifted.depth[one] != ninth_depth[one]
    expl2 = explore(empty(), 2, 3)
    gone = next(s for s in list(expl2.depth) if s.n == 0)
    expl2.depth.pop(gone)
    assert gone not in expl2.depth and gone in ninth_depth


def test_recorded_and_records_ok_can_fail() -> None:
    assert not recorded_ok(
        {
            "more_results_than_the_ninth": False,
            "plain_and_identified_are_two_results": True,
            "one_term_plain_cost": 1,
            "one_term_size": 1,
            "one_term_identified_cost": 3,
            "recorded_cost_failure_count": 1,
        }
    )
    assert not records_ok(
        {
            "split_agrees": False,
            "checked": 1,
            "not_determined_by_rel": [],
            "nonempty_restored": [],
            "empty_not_restored_isolated": [],
            "swap_mismatch": [],
        }
    )


def test_write_run_two_term_formula_can_fail(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "two_term_round_count", lambda _r: -1)
    run = write_run(tmp_path, 2, 3, SMALL)
    assert run["two_term_rounds_equal_closed_form"] is False
    assert not cli.run_ok(run)
    deep = write_run(tmp_path, 3, 3, SMALL)
    assert deep["two_term_rounds_equal_closed_form"] is None


def test_shallow_count_and_recorded_cost_failure(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    shallow = explore(empty(), 3, 1)
    block = compare_with_ninth(shallow)
    assert block["explored_equals_independent_count"]
    real = explore_recorded

    def bump(bound: int, rounds: int) -> RecordedExploration:
        expl = real(bound, rounds)
        first = next(iter(expl.depth))
        expl.depth[first] = expl.depth[first] + 10
        return expl

    monkeypatch.setattr(evidence, "explore_recorded", bump)
    doc = write_recorded(tmp_path, 2, 2)
    count = doc["recorded_cost_failure_count"]
    assert isinstance(count, int) and count >= 1


def test_write_recorded_and_given(tmp_path: Path) -> None:
    given = write_given(tmp_path)
    recorded = write_recorded(tmp_path, 2, 5)
    assert given["r_record_not_s"]
    assert recorded_ok(recorded)
    assert (tmp_path / "given.json").is_file() and (tmp_path / "recorded.json").is_file()


def test_main_writes_and_checks(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out = tmp_path / "evidence" / "twelfth"
    argv = [
        "--out",
        str(out),
        "--bound",
        "2",
        "--rounds",
        "3",
        "--deep-bound",
        "2",
        "--deep-rounds",
        "2",
        "--two-term-rounds",
        "3",
        "--log-bound",
        "2",
        "--log-rounds",
        "2",
        "--recorded-bound",
        "2",
        "--recorded-rounds",
        "4",
    ]
    assert cli.main(argv) == 0
    capsys.readouterr()
    assert cli.main(argv + ["--check"]) == 0
    out2 = capsys.readouterr().out
    assert "check: identical" in out2
    (out / "given.json").write_text("{}", encoding="utf-8")
    assert cli.main(argv + ["--check"]) == 1

```

## `atlas/archive/040_genesis_ongoing/tests/test_twelfth_explore.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twelfth_explore.py`
- sha256: `d058e9685e5ca7a5ef77f0ee2e3a55332590a81b5afd96922a3ae332b7a1a22a`
- words: 184

```python
from __future__ import annotations

import pytest

from ninth.explore import explore as explore_ninth
from ninth.state import DState, empty
from twelfth.cost import cost, recorded_cost
from twelfth.explore import explore, explore_recorded, recorded_order
from twelfth.reach import recorded_reachable
from twelfth.record import record_of
from twelfth.state import Recorded


def test_explore_matches_the_ninth() -> None:
    twelfth = explore(empty(), 2, 4)
    ninth = explore_ninth(empty(), 2, 4)
    assert twelfth.depth == ninth.depth
    assert twelfth.new_per_round == ninth.new_per_round
    assert twelfth.last_new_round == 4
    with_log = explore(empty(), 2, 4, keep_log=True)
    assert with_log.log
    assert with_log.awaiting
    assert any(rec.record is not None for rec in with_log.log)
    assert with_log.identifications_per_round[3] >= 1


def test_recorded_has_more_results_and_cost_is_not_always_the_size() -> None:
    expl = explore_recorded(2, 5)
    ninth = explore_ninth(empty(), 2, 5)
    assert len(expl.depth) > len(ninth.depth)
    one = DState.of(1, [], [])
    plain = Recorded(one, None)
    tagged = Recorded(one, record_of(DState.of(2, [], []), 0, 1))
    assert recorded_cost(expl, plain) == cost(one) == 1
    ident_cost = recorded_cost(expl, tagged)
    assert ident_cost is not None and ident_cost == 3
    assert recorded_reachable(expl, expl.start, tagged)
    assert recorded_order(plain)[-2] is False
    with pytest.raises(ValueError, match="at least one term"):
        explore_recorded(0, 1)
    with pytest.raises(ValueError, match="not negative"):
        explore_recorded(2, -1)
    from twelfth.explore import recorded_performed

    small = explore_recorded(2, 2)
    steps = list(recorded_performed(small))
    assert steps
    beyond = list(recorded_performed(explore_recorded(2, 3)))
    assert beyond


```

## `atlas/archive/040_genesis_ongoing/tests/test_twelfth_follows.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twelfth_follows.py`
- sha256: `42fb8cc3d015be32b539e97e9e865af392e97b242a60fba2d14c55ba9b901d71`
- words: 156

```python
from __future__ import annotations

from ninth.changes import Change, Kind
from ninth.state import DState, empty
from twelfth.explore import explore
from twelfth.follows import (
    differs,
    empty_record,
    nonempty_record,
    record_of_ident,
    record_verdicts,
    verdicts,
)
from twelfth.record import record_of


def test_record_statements_do_not_follow() -> None:
    expl = explore(empty(), 2, 4)
    found = record_verdicts(expl)
    names = {v.name for v in found}
    assert names == {"empty_record", "nonempty_record", "differs", "r_became_one", "restored", "determined"}
    by_name = {v.name: v for v in found}
    assert by_name["empty_record"].holds_at is not None and by_name["empty_record"].fails_at is not None
    assert by_name["nonempty_record"].holds_at is not None and by_name["nonempty_record"].fails_at is not None
    assert by_name["differs"].holds_at is not None and by_name["differs"].fails_at is not None
    assert not by_name["empty_record"].follows
    two = DState.of(2, [], [])
    between = DState.of(2, [(0, 1)], [])
    ident = Change(Kind.IDENTIFY, "", 0, 1)
    assert empty_record(two, ident, record_of(two, 0, 1))
    assert nonempty_record(between, ident, record_of(between, 0, 1))
    assert differs(between, ident, record_of(between, 0, 1))
    assert record_of_ident(between, ident) == record_of(between, 0, 1)
    state_v = verdicts(expl)
    assert state_v and any(not v.follows_within_bound for v in state_v)

```

## `atlas/archive/040_genesis_ongoing/tests/test_twelfth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twelfth_launchers.py`
- sha256: `77fdccff151d07021e479d59f3bca5ad9b2388dd0765c8063eb67e58ecb1b089`
- words: 70

```python
from __future__ import annotations

import runpy
import sys
from pathlib import Path

import pytest

CODE = Path(__file__).resolve().parent.parent / "code"

UNIQUE_FLAG = {"generate_twelfth.py": "--recorded-rounds", "lean_report_twelfth.py": "--lean"}


@pytest.mark.parametrize("name", ["generate_twelfth.py", "lean_report_twelfth.py"])
def test_launcher_reaches_its_command_line(
    name: str, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", [name, "--help"])
    with pytest.raises(SystemExit) as stop:
        runpy.run_path(str(CODE / name), run_name="__main__")
    assert stop.value.code == 0
    out = capsys.readouterr().out
    assert "--out" in out and UNIQUE_FLAG[name] in out
    assert "twelfth" in out

```

## `atlas/archive/040_genesis_ongoing/tests/test_twelfth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twelfth_leanreport.py`
- sha256: `82852d8545855b73b71625c97f98e2187f0321f9a10c7a2d54ece46ce5427144`
- words: 255

```python
from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from twelfth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Twelfth.t' does not depend on any axioms\r\n\r\n'Seed.Twelfth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Twelfth").mkdir(parents=True)
    (root / "Twelfth" / "Step.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        if list(cmd) == ["lake", "build"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Twelfth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build: passed\n")
    assert "#print axioms (Twelfth/Axioms.lean):\n'Seed.Twelfth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Twelfth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        return 0, "ok\n" if list(cmd) == ["lake", "build"] else "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "twelfth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_twelfth_record.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twelfth_record.py`
- sha256: `1d90618e63ea97d1180b014f78f34e0ac94b160be4f589f0c936f997d8ad3b2e`
- words: 251

```python
from __future__ import annotations

import pytest

from ninth.changes import Change, Kind, perform
from ninth.state import DState, empty, same
from twelfth.record import (
    IdentRecord,
    RelRecord,
    became_one,
    empty_rel,
    other_relation,
    record_determined_by_rel,
    record_of,
    record_rel,
    restores_listed,
    zero_relation,
)


def test_empty_and_between_records() -> None:
    two = DState.of(2, [], [])
    ident = Change(Kind.IDENTIFY, "", 0, 1)
    rec = record_of(two, 0, 1)
    assert rec.is_empty() and rec.r.is_empty() and rec.s.is_empty()
    assert empty_rel() == rec.r
    assert restores_listed(two, ident)
    assert same(perform(perform(two, ident), Change(Kind.ADD_TERM)), two)
    between = DState.of(2, [(0, 1)], [])
    rec_b = record_of(between, 0, 1)
    assert rec_b.r.loop == ("xy",) and rec_b.s.is_empty()
    assert rec_b.r != rec_b.s
    assert not restores_listed(between, ident)
    assert record_determined_by_rel(between, "r", 0, 1)
    assert record_determined_by_rel(between, "s", 0, 1)
    assert not became_one(rec_b.r) and not became_one(rec.r)
    both = DState.of(2, [(0, 1), (1, 0)], [])
    assert became_one(record_rel(both, "r", 0, 1))
    assert rec.swapped() == rec
    assert rec_b.swapped() == IdentRecord(rec_b.s, rec_b.r)
    js = rec.as_json()["r"]
    assert isinstance(js, dict) and js["loop"] == []


def test_other_term_groups_and_errors() -> None:
    three = DState.of(3, [(0, 2), (1, 2)], [(2, 0)])
    rec = record_of(three, 0, 1)
    assert rec.r.outgoing == ((True, True),)
    assert rec.s.incoming == ((True, False),)
    assert became_one(rec.r)
    assert other_relation("r") == "s" and other_relation("s") == "r"
    with pytest.raises(ValueError, match="r or with s"):
        other_relation("t")
    with pytest.raises(ValueError, match="r or with s"):
        zero_relation(three, "t")
    with pytest.raises(ValueError, match="r or with s"):
        record_rel(three, "t", 0, 1)
    with pytest.raises(ValueError, match="x < y"):
        record_of(three, 1, 0)
    assert restores_listed(empty(), Change(Kind.ADD_TERM)) is False
    z = zero_relation(three, "s")
    assert z.s == (0,) * 9 and z.r == three.r
    zr = zero_relation(three, "r")
    assert zr.r == (0,) * 9 and zr.s == three.s
    RelRecord((), (), ())

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentieth.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentieth.py`
- sha256: `47ea8d4efbf009bdc67ff36a1c8191d06c7c795326d1d907e9329731c5be56be`
- words: 565

```python
"""The round counts changes. Additions are a different ranking."""

from __future__ import annotations

from pathlib import Path
from typing import cast

import pytest

from twentieth import evidence
from twentieth.evidence import audit, witness, write_all
from twentieth.order import _bfs as real_bfs
from twentieth.order import additions_priority, changes_priority, rankings_differ
from xry.explore import explore
from xry.state import Sameness, State, given


def test_a_single_result_has_no_ranking_witness() -> None:
    start = given(False, Sameness.ANCHORED)
    assert rankings_differ({}) is None
    assert rankings_differ({start: 0}) is None
    assert witness({}) is None
    assert witness({start: 0}) is None
    with pytest.raises(ValueError, match="xrx"):
        real_bfs(State.of(1, [(0, 0)], (0, 0)), 3, 1, False)
    with pytest.raises(ValueError, match="bound"):
        real_bfs(start, 1, 1, True)
    with pytest.raises(ValueError, match="xrx"):
        additions_priority(State.of(1, [(0, 0)], (0, 0)), 3, 1)
    with pytest.raises(ValueError, match="bound"):
        additions_priority(start, 1, 1)
    assert set(additions_priority(start, 2, 0)) == {start}
    assert set(changes_priority(start, 2, 0)) == {start}
    finished = real_bfs(start, 2, 6, False)
    assert 1 <= len(finished) < 109


def test_listings_agree_inside_two_terms() -> None:
    clean = audit(False, 2, 4)
    assert clean.layer_mismatch == []
    assert clean.frontier_mismatch == []
    assert clean.additions_track_rounds == []
    assert clean.differs_from_base == []
    assert clean.o2_closure_differs == []


def test_both_rankings_run_to_the_base_closure() -> None:
    for bra in (False, True):
        for sameness in (Sameness.ANCHORED, Sameness.FREE):
            start = given(bra, sameness)
            closure = set(explore(start, 3, 12).depth)
            assert set(additions_priority(start, 3, evidence.UNCAPPED)) == closure
            assert set(changes_priority(start, 3, evidence.UNCAPPED)) == closure


def test_audit_records_each_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    def shorten(start: State, bound: int, rounds: int, by_additions: bool) -> dict[State, int]:
        depth = real_bfs(start, bound, rounds, by_additions)
        if by_additions:
            return {state: depth[state] for state in depth if state.n < bound}
        root = min(depth, key=lambda state: depth[state])
        return {root: 0}

    monkeypatch.setattr(evidence, "_bfs", shorten)
    broken = audit(False, 2, 2)
    assert broken.layer_mismatch
    assert broken.frontier_mismatch
    assert broken.differs_from_base
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "rankings_differ", lambda _depth: None)
    assert audit(False, 2, 2).additions_track_rounds == ["no witness"]
    monkeypatch.undo()

    def stop_early(start: State, bound: int, expansions: int) -> dict[State, int]:
        del expansions
        return additions_priority(start, bound, 1)

    monkeypatch.setattr(evidence, "additions_priority", stop_early)
    assert audit(False, 2, 2).o2_closure_differs


def test_write_and_check(tmp_path: Path) -> None:
    summary = write_all(tmp_path, 3, 12)
    runs = {
        (row["bra"], row["sameness"]): row
        for row in cast(list[dict[str, object]], summary["runs"])
    }
    without = runs[(False, "anchored")]
    assert without["results"] == 109
    assert without["frontier_exits"] == 700
    assert without["last_new_round"] == 10
    witness = cast(dict[str, object], without["witness"])
    assert witness["fewer_additions"] == "1:00:"
    assert witness["fewer_additions_added"] == [-1, -1]
    assert witness["fewer_additions_round"] == 2
    assert witness["sooner"] == "2:01:"
    assert witness["sooner_added"] == [0, -1]
    assert witness["sooner_round"] == 1
    with_bra = runs[(True, "anchored")]
    assert with_bra["results"] == 109
    assert with_bra["last_new_round"] == 11
    with_bra_witness = cast(dict[str, object], with_bra["witness"])
    assert with_bra_witness["fewer_additions_round"] == 3
    assert with_bra_witness["sooner_round"] == 2
    free = runs[(False, "free")]
    free_witness = cast(dict[str, object], free["witness"])
    assert free["results"] == 20
    assert free["frontier_exits"] == 112
    assert free_witness["fewer_additions"] == "1::"
    assert free_witness["fewer_additions_round"] == 2
    assert free_witness["sooner_round"] == 1
    true_free = cast(dict[str, object], runs[(True, "free")]["witness"])
    assert true_free["fewer_additions_round"] == 3
    assert true_free["sooner"] == "2::"
    capped = {row["bra"]: row for row in cast(list[dict[str, object]], summary["capped_by_round_2"])}
    assert capped[False]["expanded"] == 12
    assert capped[False]["leave"] == []
    assert len(cast(list[object], capped[False]["enter"])) == 17
    assert capped[True]["expanded"] == 11
    assert len(cast(list[object], capped[True]["leave"])) == 4
    assert len(cast(list[object], capped[True]["enter"])) == 18
    assert capped[True]["leave"] == [
        "3:01:0-1.0-2.1-0",
        "3:10:0-1.0-2.1-0",
        "3:01:0-1.1-0.2-0",
        "3:10:0-1.1-0.2-0",
    ]
    for bra, leave, enter in ((False, 5, 4), (True, 5, 3)):
        assert capped[bra]["o1_expansions_to_round_2"] == 4
        assert capped[bra]["o1_at_that_cap_is_round_2"] is True
        assert len(cast(list[object], capped[bra]["matched_leave"])) == leave
        assert len(cast(list[object], capped[bra]["matched_enter"])) == enter
    for row in runs.values():
        assert row["o2_closure_differs"] == []
    from twentieth.__main__ import main

    small = tmp_path / "small"
    write_all(small, 2, 2)
    assert main(["--out", str(small), "--check", "--bound", "2", "--rounds", "2"]) == 0
    (small / "summary.json").write_text("{}\n", encoding="utf-8", newline="\n")
    assert main(["--out", str(small), "--check", "--bound", "2", "--rounds", "2"]) == 1
    assert main(["--out", str(tmp_path / "missing"), "--check"]) == 1

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentieth_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentieth_leanreport.py`
- sha256: `2a7c25b28c6d2e467e16111019cb972cdfecc01496dbf50651f820bd47eb1f81`
- words: 276

```python
"""The twentieth axiom report refuses a bad build and writes a good one."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from twentieth import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Twentieth.t' does not depend on any axioms\r\n\r\n'Seed.Twentieth.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Twentieth").mkdir(parents=True)
    (root / "Twentieth" / "Order.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        del cwd
        if list(cmd) == ["lake", "build", "Twentieth"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Twentieth/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build Twentieth: passed\n")
    assert "#print axioms (Twentieth/Axioms.lean):\n'Seed.Twentieth.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Twentieth/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        del cwd
        if list(cmd) == ["lake", "build", "Twentieth"]:
            return 0, "ok\n"
        return 0, "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "twentieth"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfifth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfifth_evidence.py`
- sha256: `840c6e40743fa542293339e12ecd13d9a6a9bee0fd873853faa8937e39930a4d`
- words: 1237

```python
"""The evidence writer, and an injection test for every disagreement branch of every check."""

from __future__ import annotations

import json
from collections.abc import Iterable
from pathlib import Path
from typing import Any

import pytest

from twentythird.explore import explore as real_explore23
from twentythird.state import DState

from twentyfifth import evidence
from twentyfifth.embed import EmbedReport
from twentyfifth.evidence import (
    FillingCheck,
    Plan,
    audit,
    check_changes,
    check_counts,
    check_decide,
    check_embed,
    check_read_back,
    check_reach,
    check_readings,
    check_results,
    check_whether,
    mark_text,
    run_tag,
    write_all,
)
from twentyfifth.explore import Exploration, Grouped, explore
from twentyfifth.explore import explore as real_explore
from twentyfifth.explore import performed as real_performed
from twentyfifth.readings import ReadingRun
from twentyfifth.readings import explore_reading as real_reading
from twentyfifth.state import FState, Mark, result_mark

SMALL = Plan(
    bound=3,
    rounds=5,
    deep_bound=2,
    deep_rounds=4,
    two_term_rounds=5,
    log_bound=3,
    log_rounds=4,
    reach_bound=3,
    reach_rounds=4,
    readings_bound=3,
    readings_rounds=5,
    decide_terms=4,
    search_terms=3,
    unseen_terms=3,
    unseen_full_upto=4,
    keeping_terms=3,
    count_runs=((3, 5),),
)

TINY = Plan(readings_bound=3, readings_rounds=4, decide_terms=3, search_terms=3)


def test_plan_and_tag() -> None:
    assert Plan().runs() == ((5, 8), (3, 10), (2, 24))
    assert run_tag(3, 4) == "bound3_rounds4"
    assert mark_text((3, (0,) * 9, ((0, 1, 2),))) == "3:0,0,0,0,0,0,0,0,0|012"


def test_audit_is_clean() -> None:
    check = audit(3, 5)
    assert check.clean()
    assert set(check.as_dict()) == set(FillingCheck.__dataclass_fields__)
    assert audit(2, 3, SMALL).clean()


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    assert summary["every_check_clean"] is True
    names = {p.name for p in tmp_path.iterdir()}
    assert {"given.json", "summary.json", "counts.csv", "readings.json", "decide.csv", "unseen.csv"} <= names
    assert "results_bound3_rounds5.csv" in names and "reach_bound3_rounds4.csv" in names
    assert "attempts_bound3_rounds4.jsonl" in names and "records_bound3_rounds5.csv" in names
    given = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    witnesses = given["the_twentythird_record_does_not_show_which_terms"]
    assert [w["record"] for w in witnesses] == [[2, 1, 0], [2, 1, 0], [3, 1, 1], [3, 1, 1], [3, 1, 1]]
    assert [len(w["least_sets_keeping_it_from_nothing"][0]) for w in witnesses] == [1, 2, 1, 2, 3]
    assert given["a_loop_is_never_gone_along"] == {"state": given["a_loop_is_never_gone_along"]["state"],
                                                   "told": False, "the_result_asserting_nothing": False}
    assert given["a_two_way_sum_seen_one_way_round"]["balances_a_b_c"] is False
    assert given["a_two_way_sum_seen_one_way_round"]["balances_a_c_b"] is True
    assert given["blind_with_four_terms"]["blind"] is True and given["blind_with_four_terms"]["nothing"] is False
    assert given["identifying_two_terms_of_a_filled_triple"]["cost"] == 4
    assert given["identifying_two_terms_of_a_filled_triple"]["cost_after"] == 2
    assert given["the_map_back"]["on_a_b_c_filled_a_b_c"] is None
    runs = summary["runs"]
    assert isinstance(runs, dict)
    first = runs["bound3_rounds5"]
    assert first["map_back"]["first_result_answered_none"] == "terms a b c; asserted nothing; filled abc"
    assert first["the_twentythird_record"]["first_such_record"] == [2, 0, 1]


# --- helpers ------------------------------------------------------------------------------


def fake_grouped(members: Iterable[FState], r: int) -> Grouped:
    ms = tuple(members)
    mark = result_mark(ms[0])
    depth = {m: r for m in ms}
    return Grouped(Exploration(3, r, depth, [0] * (r + 1)), {mark: r}, {mark: ms})


# --- injections: each forces one disagreement and proves its branch fires ------------------


def test_round_not_cost(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "cost", lambda s: -1)
    check = FillingCheck()
    check_results(explore(3, 4), check, 3)
    assert check.round_not_cost


def test_record_mismatch(monkeypatch: pytest.MonkeyPatch) -> None:
    arc = DState.of(3, [(0, 1)], [(1, 0)])
    raised = DState.of(3, [(0, 1), (0, 1), (0, 2)], [(1, 0), (1, 0), (2, 0)])
    g = fake_grouped([FState(arc, ((0, 1, 2),)), FState(raised, ((0, 1, 2),))], 6)
    clean = FillingCheck()
    check_results(g, clean, 3)
    assert not clean.record_mismatch
    calls = [0]

    def flaky(fs: FState, t: tuple[int, int, int]) -> bool:
        calls[0] += 1
        return calls[0] % 2 == 0

    monkeypatch.setattr(evidence, "balances", flaky)
    check = FillingCheck()
    check_results(g, check, 3)
    assert check.record_mismatch


def test_told_mismatch_both_ways(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "told", lambda fs: True)
    check = FillingCheck()
    check_results(explore(3, 4), check, 3)
    assert check.told_mismatch
    monkeypatch.setattr(evidence, "record_differs_from_nothing", lambda fs: True)
    check = FillingCheck()
    check_results(explore(3, 4), check, 3)
    assert check.told_mismatch


def test_blind_mismatch_both_ways(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "blind_by_description", lambda s: False)
    check = FillingCheck()
    check_results(explore(3, 4), check, 3)
    assert check.blind_mismatch
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "told", lambda fs: True)
    check = FillingCheck()
    check_results(explore(3, 4), check, 3)
    assert check.blind_mismatch


def test_keeping_mismatch_three_ways(monkeypatch: pytest.MonkeyPatch) -> None:
    g = explore(3, 5)
    with monkeypatch.context() as m:
        m.setattr(evidence, "keeping_sets_by_restriction", lambda s: ((9,),))
        check = FillingCheck()
        check_results(g, check, 3)
        assert any(x.startswith("least sets") for x in check.keeping_mismatch)
        check = FillingCheck()
        check_results(g, check, -1)
        assert not check.keeping_mismatch
    with monkeypatch.context() as m:
        m.setattr(evidence, "nothing_certificate", lambda s: None)
        check = FillingCheck()
        check_results(g, check, 3)
        assert any(x.startswith("none exactly") for x in check.keeping_mismatch)
    with monkeypatch.context() as m:
        m.setattr(evidence, "keeping_sets", lambda s: ())
        check = FillingCheck()
        check_results(g, check, 0)
        assert any(x.startswith("an unbalanced") for x in check.keeping_mismatch)


def test_exchange_mismatch(monkeypatch: pytest.MonkeyPatch) -> None:
    def looped(fs: FState) -> FState:
        n = fs.n
        r = list(fs.state.r)
        if n:
            r[0] += 1
        return FState(DState(n, tuple(r), fs.state.s), fs.filled)

    monkeypatch.setattr(evidence, "swap25", looped)
    check = FillingCheck()
    check_results(explore(3, 4), check, 3)
    assert check.exchange_mismatch


def test_counts_and_two_terms(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "counts_within", lambda b, r: {})
    monkeypatch.setattr(evidence, "two_term_round_count", lambda r: -1)
    check = FillingCheck()
    check_counts(explore(3, 4), check)
    assert check.count_mismatch and check.two_term_mismatch


def test_plain_and_change_mismatches(monkeypatch: pytest.MonkeyPatch) -> None:
    g = explore(3, 4)
    with monkeypatch.context() as m:
        m.setattr(evidence, "psi", lambda fs: -1)
        check = FillingCheck()
        check_changes(g, check)
        assert check.plain_mismatch
    with monkeypatch.context() as m:
        m.setattr(evidence, "result_mark", lambda fs: result_mark(FState(DState(0, (), ()), ())))
        check = FillingCheck()
        check_changes(g, check)
        assert check.change_mismatch
    far = max(g.states.depth, key=lambda s: g.states.depth[s])

    def to_far(expl: Exploration) -> list[tuple[Any, Any, Any, Any]]:
        return [(fs, c, raw, far) for fs, c, raw, _ in real_performed(expl)]

    with monkeypatch.context() as m:
        m.setattr(evidence, "performed", to_far)
        check = FillingCheck()
        check_changes(g, check)
        assert any(x.startswith("from a state asserting the fewest") for x in check.change_mismatch)


def test_embed_mismatches(monkeypatch: pytest.MonkeyPatch) -> None:
    g = explore(3, 4)
    with monkeypatch.context() as m:
        m.setattr(evidence, "explore23", lambda b, r: real_explore23(b, max(r - 1, 0)))
        check = FillingCheck()
        check_embed(g, check)
        assert check.embed_mismatch
    with monkeypatch.context() as m:
        m.setattr(evidence, "compare_twentythird", lambda a, b: EmbedReport(1, 1, 0, 0, 0, 0))
        check = FillingCheck()
        check_embed(g, check)
        assert check.embed_mismatch == ["the map back does not return a mapped result"]
    with monkeypatch.context() as m:
        m.setattr(evidence, "seventh_pairs_merged", lambda: (False, True))
        check = FillingCheck()
        check_embed(g, check)
        assert check.embed_mismatch == ["an earlier pair kept apart"]


def test_read_back_mismatches(monkeypatch: pytest.MonkeyPatch) -> None:
    with monkeypatch.context() as m:
        m.setattr(evidence, "read_back", lambda fs: None)
        check = FillingCheck()
        check_read_back(explore(3, 4), check)
        assert check.read_back_mismatch
    with monkeypatch.context() as m:
        m.setattr(evidence, "smallest_none", lambda g: None)
        check = FillingCheck()
        block = check_read_back(explore(3, 4), check)
        assert check.read_back_mismatch and block["its_round"] is None
        check = FillingCheck()
        check_read_back(explore(2, 4), check)
        assert not check.read_back_mismatch


def test_reach_mismatch(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "reachable", lambda s, t: True)
    check = FillingCheck()
    check_reach(explore(2, 3), check)
    assert check.reach_mismatch


def test_whether_mismatch_and_its_shapes(monkeypatch: pytest.MonkeyPatch) -> None:
    check = FillingCheck()
    block, _ = check_whether(explore(2, 2), check)
    assert block["first_such_record"] is None and not check.whether_mismatch
    monkeypatch.setattr(evidence, "record", lambda fs: (fs.n, 0, 0))
    check = FillingCheck()
    check_whether(explore(3, 5), check)
    assert check.whether_mismatch


def test_decide_mismatches(monkeypatch: pytest.MonkeyPatch) -> None:
    with monkeypatch.context() as m:
        m.setattr(evidence, "decides", lambda n, sub: True)
        check = FillingCheck()
        check_decide(TINY, check)
        assert check.decide_mismatch
    with monkeypatch.context() as m:
        m.setattr(evidence, "undecided_witness", lambda n, sub: (0,) * (n * n))
        check = FillingCheck()
        check_decide(TINY, check)
        assert check.decide_mismatch
    with monkeypatch.context() as m:
        m.setattr(evidence, "_balanced_small", lambda n, sub: True)
        check = FillingCheck()
        check_decide(TINY, check)
        assert any(x.startswith("search") for x in check.decide_mismatch)


def test_readings_mismatches(monkeypatch: pytest.MonkeyPatch) -> None:
    with monkeypatch.context() as m:
        m.setattr(evidence, "explore", lambda b, r: real_explore(b, max(r - 1, 0)))
        check = FillingCheck()
        check_readings(SMALL, check)
        assert "the chosen reading, computed twice" in check.readings_mismatch
    with monkeypatch.context() as m:
        m.setattr(evidence, "i3_reach_failures", lambda run: (1, 1))
        check = FillingCheck()
        check_readings(SMALL, check)
        assert any(x.startswith("C-I3") for x in check.readings_mismatch)
    with monkeypatch.context() as m:
        m.setattr(ReadingRun, "cost", lambda self, mark: -1)
        check = FillingCheck()
        check_readings(SMALL, check)
        assert any(x.endswith("round against cost") for x in check.readings_mismatch)

    def short_drop(reading: Any, b: int, r: int) -> ReadingRun:
        return real_reading(reading, b, r - 1 if reading.identify == "drop" else r)

    with monkeypatch.context() as m:
        m.setattr(evidence, "explore_reading", short_drop)
        check = FillingCheck()
        check_readings(SMALL, check)
        assert any(x.endswith("not the chosen results") for x in check.readings_mismatch)
    with monkeypatch.context() as m:
        m.setattr(evidence, "explore23", lambda b, r: real_explore23(b, max(r - 1, 0)))
        check = FillingCheck()
        check_readings(SMALL, check)
        assert any(x.endswith("not the twenty-third's results") for x in check.readings_mismatch)
    check = FillingCheck()
    block = check_readings(TINY, check)
    assert check.readings_mismatch == ["C-I3: identifying keeps the triples left without three different terms"]
    assert "state" not in block["C-I3_witness"]  # type: ignore[operator]


def test_marks_used_by_the_helpers() -> None:
    mark: Mark = result_mark(FState(DState(3, (0,) * 9, (0,) * 9), ((0, 1, 2),)))
    assert mark_text(mark).endswith("|012")

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfifth_explore_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfifth_explore_orbits.py`
- sha256: `09ff96ca3e1b2e5e6e49f28109c7dd323e92ad47526cfe7e6d48313f3a5ca8c6`
- words: 319

```python
"""The exploration of states with filled triples, the results formed afterwards, and the independent count."""

from __future__ import annotations

import pytest

from twentythird.state import DState

from twentyfifth.cost import cost
from twentyfifth.explore import explore, explore_states, group, performed, shortest_sequences
from twentyfifth.orbits import classes, counts_within, fill_orbits, stabilizer
from twentyfifth.state import FState, Filling, empty25, result_mark


def test_exploration_refuses_bad_bounds() -> None:
    with pytest.raises(ValueError, match="at least one term"):
        explore_states(0, 3)
    with pytest.raises(ValueError, match="not negative"):
        explore_states(2, -1)


def test_small_exploration_and_grouping() -> None:
    g = explore(3, 5, keep_log=True)
    assert g.bound == 3 and g.rounds == 5
    assert all(cost(g.representative(m)) == r for m, r in g.round_of.items())
    one = result_mark(FState(DState(3, (0,) * 9, (0,) * 9), ((0, 1, 2),)))
    assert g.round_of[one] == 4
    assert g.ordered_marks()[0] == result_mark(empty25())
    assert all(g.fewest_members(m) for m in g.round_of)
    log = g.states.log
    assert any(a.beyond for a in log) and any(isinstance(a.change, Filling) for a in log)
    assert all((a.outcome is None) == a.beyond for a in log)
    assert g.states.frontier and all(fs.n == 3 for fs, _ in g.states.frontier)
    assert len(performed(g.states)) > 0
    seqs = shortest_sequences(g)
    assert seqs[result_mark(empty25())] == 1 and seqs[one] > 0
    assert group(g.states).round_of == g.round_of


def test_two_terms_are_the_twentythird_figures() -> None:
    g = explore(2, 8)
    per_round = [sum(1 for r in g.round_of.values() if r == k) for k in range(9)]
    assert per_round == [1, 1, 3, 6, 13, 24, 39, 58, 81]
    assert not any(m[2] for m in g.round_of)


def test_the_independent_count() -> None:
    g = explore(4, 6)
    explored: dict[str, int] = {}
    for (n, _, filled), r in g.round_of.items():
        label = f"{n}/{r - n - len(filled)}/{len(filled)}"
        explored[label] = explored.get(label, 0) + 1
    assert explored == counts_within(4, 6)
    assert classes(0, 2) == (((0, ()), 0, ()),)
    assert len(stabilizer(3, (0,) * 9)) == 6
    assert fill_orbits(3, stabilizer(3, (0,) * 9), 2) == [1, 1, 1]
    rotations: list[tuple[int, ...]] = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    assert fill_orbits(3, rotations, 2) == [1, 2, 1]
    with pytest.raises(ArithmeticError, match="whole number"):
        fill_orbits(3, [(0, 1, 2), (0, 2, 1), (1, 0, 2)], 1)

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfifth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfifth_launchers.py`
- sha256: `500224fe65f9cffb017259ff0221567ec6299c1bb6852145dc93d192919dfcd9`
- words: 386

```python
"""The launcher (`--check`) and the Lean report writer of the twenty-fifth derivation."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import lean_report_twentyfifth
import pytest
import run_twentyfifth
from twentyfifth import __main__ as cli
from twentyfifth import leanreport
from twentyfifth.evidence import Plan
from xry.leanreport import Runner

SMALL = Plan(
    bound=3,
    rounds=4,
    deep_bound=2,
    deep_rounds=3,
    two_term_rounds=3,
    log_bound=3,
    log_rounds=4,
    reach_bound=2,
    reach_rounds=2,
    readings_bound=3,
    readings_rounds=5,
    decide_terms=3,
    search_terms=3,
    unseen_terms=3,
    unseen_full_upto=3,
    keeping_terms=3,
)


def test_launchers_import() -> None:
    assert getattr(run_twentyfifth, "main") is cli.main
    assert getattr(lean_report_twentyfifth, "main") is leanreport.main


def test_write_then_check(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out = tmp_path / "ev"
    assert cli.main(["--out", str(out)], SMALL) == 0
    assert cli.main(["--out", str(out), "--check"], SMALL) == 0
    (out / "counts.csv").write_text("changed\n", encoding="utf-8")
    assert cli.main(["--out", str(out), "--check"], SMALL) == 1
    assert cli.main(["--out", str(tmp_path / "missing"), "--check"], SMALL) == 1
    assert "missing evidence directory" in capsys.readouterr().out


def test_write_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "write_all", lambda _out, _plan: {"every_check_clean": False})
    assert cli.main(["--out", str(tmp_path)], SMALL) == 1


def test_default_plan(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    seen: list[Plan] = []

    def fake(_out: Path, plan: Plan) -> dict[str, object]:
        seen.append(plan)
        return {"every_check_clean": True}

    monkeypatch.setattr(cli, "write_all", fake)
    assert cli.main(["--out", str(tmp_path)]) == 0
    assert seen == [Plan()]


GOOD = "'Twentyfifth.told_iff' depends on axioms: [propext, Quot.sound]\n'Twentyfifth.x' does not depend on any axioms\n"


def runner_for(build: tuple[int, str], axioms: tuple[int, str]) -> Runner:
    def runner(cmd: Sequence[str], _cwd: Path) -> tuple[int, str]:
        return build if "build" in cmd else axioms

    return runner


def test_report_passes(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    lean = tmp_path / "lean"
    lean.mkdir()
    (lean / "A.lean").write_text("theorem t : True := trivial -- no sorry here\n", encoding="utf-8")
    out = tmp_path / "out"
    assert leanreport.main(["--lean", str(lean), "--out", str(out)], runner_for((0, "ok"), (0, GOOD))) == 0
    text = (out / "lean_axioms.txt").read_text(encoding="utf-8")
    assert "axioms allowed: propext, Quot.sound, Classical.choice" in text and "told_iff" in text
    assert "lake build Twentyfifth" in text
    assert (out / "MANIFEST.sha256").is_file()
    assert "passed" in capsys.readouterr().out


@pytest.mark.parametrize(
    ("build", "axioms", "message"),
    [
        ((1, "boom"), (0, GOOD), "lake build failed"),
        ((0, "declaration uses 'sorry'"), (0, GOOD), "uses sorry"),
        ((0, "ok"), (1, "error"), "axiom report failed"),
        ((0, "ok"), (0, "'T.x' depends on axioms: [propext, Fixture.injectedAxiom, Quot.sound]\n"), "other than propext"),
    ],
)
def test_report_refuses(tmp_path: Path, build: tuple[int, str], axioms: tuple[int, str], message: str) -> None:
    with pytest.raises(RuntimeError, match=message):
        leanreport.report(tmp_path, runner_for(build, axioms))


def test_report_refuses_a_sorry_in_the_sources(tmp_path: Path) -> None:
    (tmp_path / "B.lean").write_text("theorem t : True := by sorry\n", encoding="utf-8")
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(tmp_path, runner_for((0, "ok"), (0, GOOD)))

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfifth_state_cost.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfifth_state_cost.py`
- sha256: `9c7261e3dafc96b77ca2b9e38e6366e4ce27b249eb34ea3c2cb3c6cc356200e0`
- words: 714

```python
"""Filled triples, the states carrying them, the five kinds of change, balance and the cost (twenty-fifth seed)."""

from __future__ import annotations

import pytest

from ninth.changes import Change, Kind
from twentythird.state import DState, raise_term

from twentyfifth.cost import cost, cost23, record
from twentyfifth.state import (
    FState,
    Filling,
    align,
    balance_record,
    balances,
    canonical_state,
    carry,
    changes,
    embed,
    empty25,
    forget_marks,
    is_addition,
    nothing_with,
    oriented_triples,
    perform,
    plain_state,
    rename_triples,
    result_mark,
    rewrite25,
    swap25,
    unbalanced,
    way_round,
    written25,
)

THREE = DState(3, (0,) * 9, (0,) * 9)


def test_way_round_starts_from_the_least_term() -> None:
    assert way_round(0, 1, 2) == (0, 1, 2)
    assert way_round(1, 2, 0) == (0, 1, 2)
    assert way_round(2, 0, 1) == (0, 1, 2)
    assert way_round(0, 2, 1) == (0, 2, 1)
    assert way_round(2, 1, 0) == (0, 2, 1)
    assert oriented_triples(3) == ((0, 1, 2), (0, 2, 1))
    assert len(oriented_triples(5)) == 20 and list(oriented_triples(4)) == sorted(oriented_triples(4))


@pytest.mark.parametrize(
    ("state", "filled", "message"),
    [
        (DState(3, (0,) * 9, (0,) * 9, (0, 1)), (), "no names"),
        (THREE, ((0, 1, 3),), "three different terms"),
        (THREE, ((0, 0, 1),), "three different terms"),
        (THREE, ((1, 2, 0),), "least term"),
        (THREE, ((0, 2, 1), (0, 1, 2)), "once each"),
        (THREE, ((0, 1, 2), (0, 1, 2)), "once each"),
    ],
)
def test_a_state_refuses_what_is_not_one(state: DState, filled: tuple[tuple[int, int, int], ...], message: str) -> None:
    with pytest.raises(ValueError, match=message):
        FState(state, filled)


def test_writing_and_the_empty_beginning() -> None:
    assert empty25().n == 0 and written25(empty25()) == "no terms; asserted nothing"
    fs = FState(DState.of(3, [(0, 1)], []), ((0, 1, 2),))
    assert written25(fs).endswith("; filled abc")
    assert written25(embed(THREE)) == "terms a b c; asserted nothing"
    assert fs.key().endswith("|012")
    assert Filling(0, 2, 1).written(THREE) == "fill a c b"


def test_the_five_kinds_of_change() -> None:
    fs = embed(THREE)
    kinds = changes(fs)
    fills = [c for c in kinds if isinstance(c, Filling)]
    assert [(c.x, c.y, c.z) for c in fills] == [(0, 1, 2), (0, 2, 1)]
    first_fill = kinds.index(fills[0])
    term = next(i for i, c in enumerate(kinds) if isinstance(c, Change) and c.kind is Kind.ADD_TERM)
    assert all(isinstance(c, Change) and c.kind in (Kind.IDENTIFY, Kind.REMOVE) for c in kinds[:first_fill])
    assert first_fill < term
    one = perform(fs, Filling(1, 2, 0))
    assert one.filled == ((0, 1, 2),)
    assert len([c for c in changes(one) if isinstance(c, Filling)]) == 1
    with pytest.raises(ValueError, match="not a change"):
        perform(one, Filling(2, 0, 1))
    assert not is_addition(Filling(0, 1, 2))
    assert is_addition(Change(Kind.ADD_TERM, "", -1, -1)) and not is_addition(Change(Kind.IDENTIFY, "", 0, 1))
    grown = perform(one, Change(Kind.ADD_TERM, "", -1, -1))
    assert grown.n == 4 and grown.filled == ((0, 1, 2),)
    added = perform(one, Change(Kind.ADD_ASSERTION, "r", 0, 1))
    assert added.state.r[1] == 1 and added.filled == ((0, 1, 2),)


def test_identifying_carries_drops_and_merges_the_filled_triples() -> None:
    assert carry(3, [(0, 1, 2)], 0, 1) == ()
    assert carry(4, [(0, 1, 2), (0, 1, 3)], 2, 3) == ((0, 1, 2),)
    assert carry(4, [(0, 1, 3)], 0, 2) == ((0, 1, 2),)
    fs = FState(DState(4, (0,) * 16, (0,) * 16), ((0, 1, 2), (0, 1, 3)))
    out = perform(fs, Change(Kind.IDENTIFY, "", 2, 3))
    assert out.n == 3 and out.filled == ((0, 1, 2),)


def test_marks_writings_and_alignment() -> None:
    a = FState(THREE, ((0, 1, 2),))
    b = FState(THREE, ((0, 2, 1),))
    assert result_mark(a) == result_mark(b)
    assert canonical_state(a) == canonical_state(b) == canonical_state(a)
    assert rename_triples([(0, 1, 2)], (0, 2, 1)) == ((0, 2, 1),)
    moved = rewrite25(FState(DState.of(3, [(0, 1)], []), ((0, 1, 2),)), (1, 0, 2))
    assert moved.state.r[3] == 1 and moved.filled == ((0, 2, 1),)
    raised = FState(raise_term(DState.of(3, [(0, 1)], []), 1), ((0, 1, 2),))
    assert result_mark(raised) == result_mark(FState(DState.of(3, [(0, 1)], []), ((0, 1, 2),)))
    back = align(b, a)
    assert back.filled == a.filled
    with pytest.raises(ValueError, match="not one result"):
        align(a, embed(THREE))
    assert plain_state(FState(DState.of(3, [(0, 1)], [(0, 1)]), ())).state == THREE
    assert forget_marks() > 0


def test_balance_and_the_record() -> None:
    arc = DState.of(3, [(0, 1)], [(1, 0)])
    fs = FState(arc, ((0, 1, 2), (0, 2, 1)))
    assert not balances(fs, (0, 1, 2)) and not balances(fs, (0, 2, 1))
    assert unbalanced(fs) == ((0, 1, 2), (0, 2, 1))
    assert balance_record(nothing_with(fs)) == (((0, 1, 2), True), ((0, 2, 1), True))
    arb = FState(DState.of(3, [(0, 1)], []), ((0, 1, 2), (0, 2, 1)))
    assert balance_record(arb) == (((0, 1, 2), False), ((0, 2, 1), True))
    assert swap25(arb).state.s == arb.state.r and swap25(arb).filled == arb.filled
    assert balance_record(swap25(arb)) == balance_record(arb)


def test_cost_is_the_twentythird_cost_plus_the_filled_triples() -> None:
    fs = FState(THREE, ((0, 1, 2),))
    assert cost23(THREE) == 3 and cost(fs) == 4
    merged = perform(fs, Change(Kind.IDENTIFY, "", 0, 1))
    assert cost(merged) == 2
    assert record(FState(DState.of(3, [(0, 1)], [(1, 2)]), ())) == (3, 1, 1)

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfifth_told_embed_reach.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfifth_told_embed_reach.py`
- sha256: `6c379287a67576e1f778557cd6ab3c23800907af2ed385a9d83c06b800ed7ee8`
- words: 899

```python
"""What filled triples tell, the twenty-third mapped in, reachability, the readings and the statements."""

from __future__ import annotations

from itertools import combinations

from ninth.changes import Change, Kind
from twentythird.explore import explore as explore23
from twentythird.state import DState, is_nothing, plain_of

from twentyfifth.embed import compare_twentythird, forget_fibres, read_back, read_back_of_mark
from twentyfifth.embed import seventh_pairs_merged, smallest_none
from twentyfifth.explore import explore
from twentyfifth.follows import FILLED, on_state, verdicts
from twentyfifth.reach import reachable, reached_by_search, search_graph
from twentyfifth.readings import CHOSEN, READINGS, Reading, balances_under, explore_reading, i3_reach_failures
from twentyfifth.state import FState, embed, empty25, oriented_triples, result_mark
from twentyfifth.told import (
    antisymmetric_rows,
    blind,
    blind_by_description,
    decides,
    keeping_sets,
    keeping_sets_by_restriction,
    rank,
    record_differs_from_nothing,
    restrict,
    told,
    undecided_witness,
    why_not_told,
)


def z(n: int) -> DState:
    return DState(n, (0,) * (n * n), (0,) * (n * n))


def test_told_and_why_not() -> None:
    arc = DState.of(3, [(0, 1)], [(1, 0)])
    assert told(FState(arc, ((0, 1, 2),))) and record_differs_from_nothing(FState(arc, ((0, 1, 2),)))
    assert why_not_told(FState(arc, ((0, 1, 2),))) == "told"
    assert why_not_told(FState(z(3), ((0, 1, 2),))) == "the result asserting nothing"
    assert why_not_told(FState(arc, ())) == "nothing filled"
    loop = DState.of(3, [(0, 0)], [])
    assert why_not_told(FState(loop, ((0, 1, 2), (0, 2, 1)))) == "differs from nothing only at loops"
    blind3 = DState.of(3, [(0, 1), (0, 2)], [(2, 1), (2, 0)])
    assert why_not_told(FState(blind3, ((0, 1, 2),))) == "blind: every sum around zero both ways round"
    two = DState.of(4, [(2, 3)], [(3, 2)])
    assert why_not_told(FState(two, ((0, 1, 2), (0, 1, 3)))) == "a sum around not zero only off the filled triples"
    assert not record_differs_from_nothing(FState(two, ((0, 1, 2), (0, 1, 3))))


def test_blind_and_its_description() -> None:
    blind3 = DState.of(3, [(0, 1), (0, 2)], [(2, 1), (2, 0)])
    blind4 = DState.of(4, [(1, 0), (2, 3)], [(0, 2), (3, 1)])
    assert blind(blind3) and blind_by_description(blind3) and not is_nothing(blind3)
    assert blind(blind4) and blind_by_description(blind4) and not is_nothing(blind4)
    assert blind(DState.of(2, [(0, 1)], [])) and blind_by_description(DState.of(2, [(0, 1)], []))
    five = DState.of(5, [(0, 0)], [])
    assert blind(five) and blind_by_description(five)
    assert not blind(DState.of(5, [(0, 1)], [])) and not blind_by_description(DState.of(5, [(0, 1)], []))
    assert not blind_by_description(DState.of(3, [(0, 1)], [(1, 0)]))
    assert not blind_by_description(DState.of(4, [(0, 1)], []))
    assert not told(FState(blind4, oriented_triples(4)))


def test_keeping_sets_by_sums_and_by_restriction() -> None:
    for state, want in (
        (DState.of(3, [(0, 0)], [(1, 1)]), ((0,), (1,))),
        (DState.of(3, [(0, 1)], [(1, 2)]), ((0, 1), (1, 2))),
        (DState.of(3, [(0, 1)], [(1, 0)]), ((0, 1, 2),)),
        (z(3), ()),
    ):
        assert keeping_sets(state) == want
        assert keeping_sets_by_restriction(state) == want
    assert keeping_sets_by_restriction(DState.of(3, [(0, 1)], [(1, 0)]), most=2) == ()
    assert restrict(DState.of(3, [(1, 2)], []), (1, 2)).r == (0, 1, 0, 0)


def test_rank_decides_and_witnesses() -> None:
    assert rank([[1, 2], [2, 4]]) == 1 and rank([[0, 1], [1, 0]]) == 2 and rank([]) == 0
    assert decides(2, []) and not decides(3, []) and decides(3, [(0, 1, 2)])
    assert decides(4, [(0, 1, 2), (0, 1, 3), (0, 2, 3)]) and not decides(4, [(0, 1, 2), (0, 1, 3)])
    assert antisymmetric_rows(3, [(0, 2, 1)]) == [[-1, 1, -1]]
    assert undecided_witness(3, [(0, 1, 2)]) is None
    w = undecided_witness(4, [(0, 1, 2), (0, 1, 3)])
    assert w is not None
    state = plain_of(4, w)
    assert not is_nothing(state)
    cone = [t for t in combinations(range(5), 3) if 0 in t]
    assert decides(5, cone) and undecided_witness(5, cone) is None
    halves = undecided_witness(5, [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (1, 2, 4)])
    assert halves is not None and not is_nothing(plain_of(5, halves))


def test_the_twentythird_mapped_in_and_the_map_back() -> None:
    g = explore(3, 5)
    report = compare_twentythird(g, explore23(3, 5))
    assert report.missing_here == report.extra_here == report.rounds_differing == 0
    assert report.returned_the_original == report.twentythird_results == report.results_with_nothing_filled
    assert seventh_pairs_merged() == (True, True)
    first = smallest_none(g)
    assert first == (3, (0,) * 9, ((0, 1, 2),))
    assert smallest_none(explore(2, 5)) is None
    assert read_back(FState(z(3), ((0, 1, 2),))) is None and read_back(embed(z(2))) == (2, (0,) * 4)
    assert read_back_of_mark((3, (0,) * 9, ((0, 1, 2),))) is None
    fibres = forget_fibres(g)
    assert fibres[(3, (0,) * 9)] == 3
    g23 = explore23(2, 3)
    bogus = (2, (9, 9, 9, 9))
    g23.round_of[bogus] = 1
    g23.members[bogus] = (z(2),)
    mislabelled = compare_twentythird(explore(2, 3), g23)
    assert mislabelled.returned_the_original == mislabelled.twentythird_results - 1


def test_reachability() -> None:
    g = explore(3, 4)
    graph = search_graph(g)
    empty = result_mark(empty25())
    one = result_mark(FState(z(3), ((0, 1, 2),)))
    assert one in reached_by_search(g, graph, empty)
    assert empty not in reached_by_search(g, graph, one)
    assert result_mark(embed(z(1))) in reached_by_search(g, graph, one)
    assert reachable(empty25(), embed(z(1))) and not reachable(embed(z(1)), empty25())


def test_readings_at_a_small_bound() -> None:
    runs = {r.name: explore_reading(r, 3, 5) for r in READINGS}
    chosen = runs[CHOSEN.name]
    assert chosen.round_of == explore(3, 5).round_of
    for name, run in runs.items():
        if run.reading.identify != "keep":
            assert all(run.cost(m) == r for m, r in run.round_of.items()), name
    keep = next(r for r in runs.values() if r.reading.identify == "keep")
    assert any(keep.cost(m) != r for m, r in keep.round_of.items())
    reaching, filled = i3_reach_failures(keep)
    assert reaching == 0 and filled > 0
    reaching_chosen, filled_chosen = i3_reach_failures(chosen)
    assert reaching_chosen == filled_chosen > 0
    arc = DState.of(3, [(0, 1)], [(1, 0)])
    assert balances_under(Reading("b2", along="either"), arc, (0, 1, 2))
    assert not balances_under(Reading("b2", along="either"), DState.of(3, [(0, 1)], []), (0, 1, 2))
    assert not balances_under(Reading("o2", way_round="set-both"), DState.of(3, [(0, 1)], []), (0, 1, 2))
    assert balances_under(Reading("o3", way_round="set-either"), DState.of(3, [(0, 1)], []), (0, 1, 2))
    counted = runs["C-M2: fillings counted"]
    assert len(counted.round_of) > len(chosen.round_of) and counted.per_round()[0] == 1
    assert any(counted.told(m) for m in counted.round_of)


def test_statements() -> None:
    g = explore(3, 5)
    found = verdicts(g)
    names = {v.statement for v in found}
    assert {f.__name__ for f in FILLED} <= names
    assert not any(v.in_every_result for v in found)
    filled = next(v for v in found if v.statement == "some_triple_filled")
    assert filled.independent
    assert on_state(is_nothing)(embed(z(2)))
    identify = Change(Kind.IDENTIFY, "", 0, 1)
    assert identify.kind is Kind.IDENTIFY

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfirst.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfirst.py`
- sha256: `0c09d9a26f3438d5c213fa0a240555b645a10d87b8657b19d25c3488b5066606`
- words: 394

```python
"""Refusal reaches the same results as the base exploration."""

from __future__ import annotations

from pathlib import Path
from typing import cast

import pytest

from twentyfirst import evidence, refusal
from twentyfirst.evidence import audit, write_all
from twentyfirst.refusal import explore_refusing, refusal_result, refused
from xry.explore import explore
from xry.state import Sameness, State, given


def test_a_refusal_returns_the_state() -> None:
    start = given(False, Sameness.ANCHORED)
    assert refusal_result(start) == start
    assert refused(State.of(1, [(0, 0)], (0, 0))) is True
    assert refused(start) is False
    assert evidence.answer_is_new(start, {start: 0}) is False
    assert evidence.answer_is_new(State.of(1, [], (0, 0)), {start: 0}) is True
    assert evidence.has_unobstructed(start) is True


def test_the_refusing_exploration_is_the_base_closure() -> None:
    for bra in (False, True):
        for sameness in (Sameness.ANCHORED, Sameness.FREE):
            start = given(bra, sameness)
            assert explore_refusing(start, 3, 12).depth == explore(start, 3, 12).depth
    assert explore_refusing(given(False, Sameness.ANCHORED), 3, 12).refusals == 547


def test_the_refusing_exploration_rejects_a_bad_start() -> None:
    with pytest.raises(ValueError):
        explore_refusing(State.of(1, [(0, 0)], (0, 0)), 3, 1)
    with pytest.raises(ValueError):
        explore_refusing(given(False, Sameness.ANCHORED), 1, 1)


def test_refusal_matches_the_base_inside_two_terms() -> None:
    clean = audit(False, Sameness.ANCHORED, 2, 4)
    assert clean.outside_the_base == []
    assert clean.answer_buys_a_result == []
    assert clean.stopped_at_the_start == []


def test_audit_records_each_disagreement(monkeypatch: pytest.MonkeyPatch) -> None:
    # Performing what should be refused reaches states that assert some xrx.
    monkeypatch.setattr(refusal, "refused", lambda _outcome: False)
    assert audit(False, Sameness.ANCHORED, 2, 2).outside_the_base
    monkeypatch.undo()
    # A refusal that moved the state would reach the one-term state early.
    monkeypatch.setattr(refusal, "refusal_result", lambda _state: State.of(1, [], (0, 0)))
    assert "1:00:" in audit(False, Sameness.ANCHORED, 2, 2).outside_the_base
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "answer_is_new", lambda _got, _depth: True)
    assert audit(False, Sameness.ANCHORED, 2, 2).answer_buys_a_result
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "has_unobstructed", lambda _state: False)
    assert audit(False, Sameness.ANCHORED, 2, 2).stopped_at_the_start == ["2:01:0-1"]


def test_write_and_check(tmp_path: Path) -> None:
    summary = write_all(tmp_path, 3, 12)
    runs = {
        (row["bra"], row["sameness"]): row
        for row in cast(list[dict[str, object]], summary["runs"])
    }
    assert runs[(False, "anchored")]["results"] == 109
    assert runs[(False, "anchored")]["last_new_round"] == 10
    assert runs[(False, "anchored")]["frontier_exits"] == 700
    assert runs[(True, "anchored")]["results"] == 109
    assert runs[(True, "anchored")]["last_new_round"] == 11
    assert runs[(False, "free")]["results"] == 20
    assert runs[(False, "free")]["last_new_round"] == 6
    assert runs[(False, "free")]["frontier_exits"] == 112
    assert runs[(True, "free")]["results"] == 20
    assert runs[(True, "free")]["last_new_round"] == 5
    for row in runs.values():
        assert row["outside_the_base"] == []
        assert row["answer_buys_a_result"] == []
        assert row["stopped_at_the_start"] == []
        assert cast(int, row["answers_checked"]) > 0
        assert row["refusing_results"] == row["results"]
        assert row["refusals"] == row["obstructed_attempts_in_the_base"]
    from twentyfirst.__main__ import main

    small = tmp_path / "small"
    write_all(small, 2, 2)
    assert main(["--out", str(small), "--check", "--bound", "2", "--rounds", "2"]) == 0
    (small / "summary.json").write_text("{}\n", encoding="utf-8", newline="\n")
    assert main(["--out", str(small), "--check", "--bound", "2", "--rounds", "2"]) == 1
    assert main(["--out", str(tmp_path / "missing"), "--check"]) == 1

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfirst_leanreport.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfirst_leanreport.py`
- sha256: `ae7fe293c1bbe8e8ca4ec09100174b8fa779dc50d1cb46df0d401b8db764d669`
- words: 276

```python
"""The twenty-first axiom report refuses a bad build and writes a good one."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from twentyfirst import leanreport
from xry.leanreport import Runner

AXIOMS = "'Seed.Twentyfirst.t' does not depend on any axioms\r\n\r\n'Seed.Twentyfirst.u' depends on axioms: [propext]\n"


def lean_dir(tmp_path: Path, body: str = "theorem t : True := trivial\n") -> Path:
    root = tmp_path / "lean4"
    (root / "Twentyfirst").mkdir(parents=True)
    (root / "Twentyfirst" / "Refusal.lean").write_text(body, encoding="utf-8")
    return root


def runner(build: int = 0, axioms: int = 0, build_out: str = "Build completed successfully.\n") -> Runner:
    def run(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        del cwd
        if list(cmd) == ["lake", "build", "Twentyfirst"]:
            return build, build_out
        assert list(cmd) == ["lake", "env", "lean", leanreport.AXIOMS_FILE]
        return axioms, AXIOMS

    return run


def test_report(tmp_path: Path) -> None:
    assert leanreport.AXIOMS_FILE == "Twentyfirst/Axioms.lean"
    text = leanreport.report(lean_dir(tmp_path), runner())
    assert text.startswith("lake build Twentyfirst: passed\n")
    assert "#print axioms (Twentyfirst/Axioms.lean):\n'Seed.Twentyfirst.t' does not" in text
    assert "\r" not in text and text.endswith("[propext]\n")


def test_report_fails_loudly(tmp_path: Path) -> None:
    root = lean_dir(tmp_path)
    with pytest.raises(RuntimeError, match="lake build failed"):
        leanreport.report(root, runner(build=1))
    with pytest.raises(RuntimeError, match="axiom report failed"):
        leanreport.report(root, runner(axioms=1))
    warned = "warning: Twentyfirst/X.lean:1:8: declaration uses `sorry`\n"
    with pytest.raises(RuntimeError, match="uses sorry"):
        leanreport.report(root, runner(build_out=warned))
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(lean_dir(tmp_path / "b", "axiom bad : False\n"), runner())

    def odd(cmd: Sequence[str], cwd: Path) -> tuple[int, str]:
        del cwd
        if list(cmd) == ["lake", "build", "Twentyfirst"]:
            return 0, "ok\n"
        return 0, "'Seed.u' depends on axioms: [sorryAx]\n"

    with pytest.raises(RuntimeError, match="standard axioms"):
        leanreport.report(root, odd)


def test_main_writes_the_report_and_the_manifest(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    root = lean_dir(tmp_path)
    out = tmp_path / "evidence" / "twentyfirst"
    assert leanreport.main(["--lean", str(root), "--out", str(out)], runner()) == 0
    assert (out / "lean_axioms.txt").read_text(encoding="utf-8") == capsys.readouterr().out
    assert "lean_axioms.txt" in (out / "MANIFEST.sha256").read_text(encoding="utf-8")

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfourth_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfourth_evidence.py`
- sha256: `adc91a6b6cb6c101a892d032772dac06d28b21e57174b3c721f52863d18d6e57`
- words: 1143

```python
"""The evidence writer, and an injection test for every disagreement branch of every check."""

from __future__ import annotations

import json
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

from twentyfourth import embed, evidence, readings
from twentyfourth.changes import ID_BOTH, Reading
from twentyfourth.embed import Comparison
from twentyfourth.evidence import (
    FillCheck,
    Plan,
    align,
    audit,
    check_changes,
    check_forget,
    check_reach,
    check_read_back,
    check_readings,
    check_record_question,
    check_respect,
    check_results,
    check_sameness,
    check_sequences,
    class_from_key,
    compare_twentythird,
    key_text,
    run_tag,
    write_all,
    write_counts,
)
from twentyfourth.explore import Grouped, explore
from twentyfourth.state import DState, FState, result_key
from twentythird.state import excess_table

SMALL = Plan(
    bound=2,
    rounds=4,
    deep_bound=3,
    deep_rounds=4,
    two_term_rounds=5,
    log_bound=2,
    log_rounds=2,
    reach_bound=2,
    reach_rounds=3,
    same_small=1,
    same_large=3,
    readings_bound=2,
    readings_rounds=3,
    layers_upto=4,
    closed_form_upto=6,
    points_upto=3,
)


def small() -> Grouped:
    return explore(2, 4)


def test_plan_tag_key_text() -> None:
    assert Plan().runs() == ((5, 7), (3, 9), (2, 16))
    with pytest.raises(ValueError, match="three times"):
        Plan(same_small=2, same_large=5)
    with pytest.raises(ValueError, match="two terms and three rounds"):
        Plan(reach_rounds=2)
    with pytest.raises(ValueError, match="two terms and three rounds"):
        Plan(reach_bound=1)
    assert run_tag(3, 4) == "bound3_rounds4"
    assert key_text((2, (0, 1, -1, 0), (1, 0))) == "2:0,1,-1,0:10"


def test_audit_is_clean() -> None:
    check = audit(2, 4)
    assert check.clean()
    assert set(check.as_dict()) == set(FillCheck.__dataclass_fields__)


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    assert summary["every_check_clean"] is True
    names = {p.name for p in tmp_path.iterdir()}
    assert {"given.json", "summary.json", "counts.csv", "readings.json", "MANIFEST.sha256"} <= names
    assert {"results_bound2_rounds4.csv", "reach_bound2_rounds3.csv", "attempts_bound2_rounds2.jsonl"} <= names
    given = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given["identifying_two_filled_terms"]["cost_from"] == 4
    assert given["identifying_two_filled_terms"]["cost_to"] == 2
    assert given["identifying_turns_a_two_term_witness_into_a_loop"]["class_to"] == "told"
    assert given["smallest_result_answered_none"]["cost"] == 2
    assert set(given["first_result_of_each_class"]) == {"nothing", "told", "one filling away", "two terms", "three terms"}
    kept = [w["kept_by"] for w in given["the_twentythird_record_question"]["witnesses"]]
    assert kept == [[1, 2], [1, 3]]


def test_align() -> None:
    a = FState(DState.of(2, [(0, 1)], [(1, 0)]), (1, 0))
    b = FState(DState.of(2, []), (0, 1))
    assert result_key(align(a, b)) == result_key(b) and align(a, b).fills == b.fills
    with pytest.raises(ValueError):
        align(a, FState(DState.of(2, [(0, 0)]), (0, 1)))


def test_class_from_key() -> None:
    assert class_from_key((1, (1,), (1,))) == "told"
    assert class_from_key((1, (1,), (0,))) == "one filling away"
    assert class_from_key((2, (0, 1, 0, 0), (0, 0))) == "two terms"
    assert class_from_key((3, (0, 1, 0, -1, 0, 0, 0, 0, 0), (0, 0, 0))) == "three terms"
    assert class_from_key((2, (0, 0, 0, 0), (1, 1))) == "nothing"


# --- injections: each forces one disagreement and proves its branch fires ------------------


def test_round_balance_tell_record_exchange(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    monkeypatch.setattr(evidence, "cost", lambda s: -1)
    monkeypatch.setattr(evidence, "potential", lambda s: -1)
    monkeypatch.setattr(evidence, "balance_record", lambda s: (9, 9))
    monkeypatch.setattr(evidence, "tell_class", lambda s: "none of them")
    monkeypatch.setattr(evidence, "record23", lambda s: (7, 7, 7))
    check = FillCheck()
    check_results(g, check)
    assert check.round_not_cost and check.balance_mismatch and check.tell_mismatch and check.record_mismatch
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "swap", lambda s: s)
    check = FillCheck()
    check_results(g, check)
    assert check.exchange_mismatch and not check.round_not_cost


def test_counts_and_two_term(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "counts_within", lambda b, r: {"9/9/9": 1})
    monkeypatch.setattr(evidence, "two_term_round_count", lambda r: -1)
    check = FillCheck()
    check_results(small(), check)
    assert check.count_mismatch and check.two_term_mismatch
    check = FillCheck()
    check_results(explore(1, 3), check)  # one term: no two-term rounds to compare
    assert check.count_mismatch and not check.two_term_mismatch


def test_write_counts_injection(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    check = FillCheck()
    write_counts(tmp_path, SMALL, check)
    assert not check.two_term_mismatch
    monkeypatch.setattr(evidence, "two_term_count", lambda k, t: -1)
    write_counts(tmp_path, SMALL, check)
    assert check.two_term_mismatch


def test_sequences(monkeypatch: pytest.MonkeyPatch) -> None:
    check = FillCheck()
    check_sequences(small(), check)
    assert not check.sequences_mismatch
    monkeypatch.setattr(evidence, "one_term_sequences", lambda k, t: -1)
    check_sequences(small(), check)
    assert check.sequences_mismatch


def test_changes(monkeypatch: pytest.MonkeyPatch) -> None:
    from twentyfourth.explore import performed as real

    g = small()

    def start(expl: Any) -> Iterator[tuple[FState, Any, FState, FState]]:
        for s, c, _, out in real(expl):
            yield s, c, s, out

    monkeypatch.setattr(evidence, "performed", start)
    check = FillCheck()
    check_changes(g, check)
    assert any("returns to its own result" in x for x in check.change_mismatch)
    assert any("parity" in x for x in check.change_mismatch)
    assert any("filling" in x for x in check.change_mismatch)

    def jump(expl: Any) -> Iterator[tuple[FState, Any, FState, FState]]:
        for s, c, raw, out in real(expl):
            big = FState(DState(raw.n, raw.base.r, tuple(k + 3 for k in raw.base.s)), raw.fills)
            yield s, c, big, out

    monkeypatch.setattr(evidence, "performed", jump)
    check = FillCheck()
    check_changes(g, check)
    assert any("from a state asserting the fewest" in x for x in check.change_mismatch)


def test_respect(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    check = FillCheck()
    assert check_respect(g, check)["outcomes_compared"] != 0 and not check.respect_mismatch
    assert check_respect(g, FillCheck(), most_terms=0)["outcomes_compared"] == 0
    monkeypatch.setattr(evidence, "outcome_key", lambda s, c: (s.n, excess_table(s.base), s.fills))
    check_respect(g, check)
    assert check.respect_mismatch


def test_twentythird(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    real = embed.compare_with_twentythird(g)
    k = (9, (), ())
    fake = Comparison(real.twentythird, (k,), (k,), (k,), (k,), 1, 1)
    monkeypatch.setattr(evidence, "compare_with_twentythird", lambda grouped: fake)
    check = FillCheck()
    compare_twentythird(g, check)
    assert len(check.twentythird_mismatch) == 4


def test_read_back(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    check = FillCheck()
    check_read_back(explore(2, 1), check)
    assert not check.read_back_mismatch
    monkeypatch.setattr(evidence, "read_back", lambda k: None)
    check_read_back(g, check)
    assert check.read_back_mismatch
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "read_back", lambda k: (k[0], (5,) * (k[0] * k[0])))
    check = FillCheck()
    check_read_back(g, check)
    assert check.read_back_mismatch


def test_forget(monkeypatch: pytest.MonkeyPatch) -> None:
    from twentyfourth.explore import performed as real

    g = small()
    monkeypatch.setattr(evidence, "forget_key", lambda k: (0, ()))
    check = FillCheck()
    check_forget(g, check)
    assert check.forget_mismatch
    monkeypatch.undo()

    def moved(expl: Any) -> Iterator[tuple[FState, Any, FState, FState]]:
        for s, c, raw, out in real(expl):
            yield s, c, FState(DState(raw.n, tuple(k + 5 for k in raw.base.r), raw.base.s), raw.fills), out

    monkeypatch.setattr(evidence, "performed", moved)
    check = FillCheck()
    check_forget(g, check)
    assert any("fill" in x for x in check.forget_mismatch)
    assert any("add" in x for x in check.forget_mismatch)


def test_reach(monkeypatch: pytest.MonkeyPatch) -> None:
    g = explore(2, 3)
    check = FillCheck()
    summary, rows = check_reach(g, check)
    assert not check.reach_mismatch and rows and summary["ordered_pairs_reachable"] != summary["ordered_pairs"]
    monkeypatch.setattr(evidence, "reachable", lambda s, t, r: True)
    check_reach(g, check)
    assert check.reach_mismatch


def test_sameness(monkeypatch: pytest.MonkeyPatch) -> None:
    check = FillCheck()
    check_sameness(1, 3, check)
    assert not check.sameness_mismatch
    monkeypatch.setattr(readings, "fill_steps", lambda s: iter(()))
    check_sameness(1, 3, check)
    assert any("the same but not joined" in x for x in check.sameness_mismatch)
    monkeypatch.undo()

    def joined(n: int, small_: int, large: int) -> dict[FState, FState]:
        states = readings.box_fstates(n, small_)
        return {s: states[0] for s in states}

    monkeypatch.setattr(evidence, "generated_classes", joined)
    check = FillCheck()
    check_sameness(1, 1, check)
    assert any("joined but not the same" in x for x in check.sameness_mismatch)


def test_readings(monkeypatch: pytest.MonkeyPatch) -> None:
    chosen = explore(2, 3)
    check = FillCheck()
    out = check_readings(2, 3, check, chosen)
    assert not check.readings_mismatch and out["C-F2_results"] != out["C-F1_C-I1_results"]
    monkeypatch.setattr(evidence, "cost_counted", lambda s: -1)
    check_readings(2, 3, check, chosen)
    assert any("C-F2" in x for x in check.readings_mismatch)
    check = FillCheck()
    monkeypatch.undo()
    check_readings(2, 3, check, explore(2, 2))
    assert any("C-F3" in x for x in check.readings_mismatch)


def test_record_question(monkeypatch: pytest.MonkeyPatch) -> None:
    g = explore(2, 3)
    check = FillCheck()
    check_record_question(g, check)
    assert not check.record_question_mismatch
    monkeypatch.setattr(evidence, "keeping_size", lambda b: 0)
    check_record_question(g, check)
    assert len(check.record_question_mismatch) == 2
    monkeypatch.undo()

    class Shown:
        records = 0
        records_with_several_sizes = 0
        records_with_several_term_counts = 0
        first = None
        whether_shown = False

    monkeypatch.setattr(evidence, "record_question", lambda theirs: Shown())
    check = FillCheck()
    out = check_record_question(g, check)
    assert check.record_question_mismatch == ["the record's assertions are zero on a result other than nothing"]
    assert out["first_such_record"] is None


def test_identification_readings_in_changes() -> None:
    g = explore(2, 4, Reading(identify=ID_BOTH))
    check = FillCheck()
    check_changes(g, check)
    # under C-I2 identifying a filled term with an unfilled one also moves the cost by an even number
    assert any("parity" in x for x in check.change_mismatch)

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfourth_explore_embed.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfourth_explore_embed.py`
- sha256: `1b6874cb3e054885d459057f4505505c5f8c424043a552bd7268b9df1f8e17aa`
- words: 609

```python
"""The exploration, the grouping, the twenty-third mapped in, the maps back, reachability, readings, statements."""

from __future__ import annotations

import pytest

from ninth.changes import Change, Kind
from twentyfourth.changes import ID_BOTH, ID_NEVER, Fill, Reading
from twentyfourth.embed import (
    compare_with_twentythird,
    forget_key,
    lift_key,
    read_back,
    record_question,
    record_witnesses,
    smallest_none,
    unfilled_key,
)
from twentyfourth.explore import explore, explore_states, order, performed, shortest_sequences
from twentyfourth.follows import EARLIER, HERE, on_base, verdicts
from twentyfourth.reach import reachable, reached_by_search, search_graph
from twentyfourth.readings import box_fstates, fill_steps, generated_classes, identification_outcomes
from twentyfourth.state import DState, FState, empty, result_key
from twentythird.explore import explore as explore23
from twentythird.state import result_key as key23


def test_explore_protocol() -> None:
    with pytest.raises(ValueError):
        explore_states(0, 3)
    with pytest.raises(ValueError):
        explore_states(2, -1)
    e = explore_states(1, 3, keep_log=True)
    assert e.new_per_round[0] == 1 and len(e.attempts_per_round) == 4
    assert all(x.change == Change(Kind.ADD_TERM) and x.state.n == 1 for x in e.frontier)
    beyond = [a for a in e.log if a.beyond]
    assert beyond and all(a.outcome is None for a in beyond)
    assert all(a.outcome is not None for a in e.log if not a.beyond)
    g = explore(2, 3)
    assert g.bound == 2 and g.rounds == 3
    keys = g.ordered_keys()
    assert keys[0] == (0, (), ()) and g.round_of[keys[0]] == 0
    rep = g.representative(keys[1])
    assert rep.n == 1 and g.fewest_members(keys[1]) == (rep,)
    assert all(g.states.depth[s] < 3 for s, _, _, _ in performed(g.states))
    assert order(empty()) == (0, (), (), ())


def test_not_plain_exploration() -> None:
    g = explore(2, 3, plain_states=False)
    assert g.round_of == explore(2, 3).round_of
    assert len(g.states.depth) > len(explore(2, 3).states.depth)


def test_shortest_sequences() -> None:
    g = explore(2, 4)
    seq = shortest_sequences(g)
    one_filled_two_loops = result_key(FState(DState.of(1, [(0, 0)]), (1,)))
    assert seq[one_filled_two_loops] == 2
    assert seq[(0, (), ())] == 1


def test_twentythird_mapped_in() -> None:
    g = explore(2, 4)
    comp = compare_with_twentythird(g)
    assert not (comp.missing or comp.extra or comp.round_differs or comp.sequences_differ)
    assert comp.forgotten_onto == len(comp.twentythird.round_of) and comp.largest_fibre >= 2
    base = DState.of(2, [(0, 1)])
    assert unfilled_key(base) == lift_key(key23(base))
    k = result_key(FState(base, (1, 0)))
    assert read_back(k) is None and forget_key(k) == key23(base)
    assert read_back(unfilled_key(base)) == key23(base)
    assert smallest_none(g) == (1, (0,), (1,))
    assert smallest_none(explore(2, 1)) is None


def test_record_question() -> None:
    (a, b), (c, d) = record_witnesses()
    assert a.written() == "terms a b; asserted ara" and d.written() == "terms a b c; asserted arb bsa"
    q = record_question(explore23(2, 4))
    assert q.whether_shown and q.records_with_several_sizes >= 1 and q.first is not None
    assert record_question(explore23(1, 2)).first is None


def test_reachability() -> None:
    filled = FState(DState.of(1, []), (1,))
    unfilled = FState(DState.of(1, []), (0,))
    assert not reachable(filled, unfilled, Reading())
    assert reachable(filled, unfilled, Reading(identify=ID_BOTH))
    assert reachable(empty(), unfilled, Reading()) and not reachable(filled, empty(), Reading(identify=ID_NEVER))
    for how in ("either", ID_BOTH, ID_NEVER):
        g = explore(2, 3, Reading(identify=how))
        graph = search_graph(g)
        kf = result_key(filled)
        ku = result_key(unfilled)
        assert (ku in reached_by_search(g, graph, kf)) == (how != "either")


def test_readings_module() -> None:
    assert len(box_fstates(1, 1)) == 8
    s = FState(DState.of(2, [(0, 1)]), (1, 0))
    steps = list(fill_steps(s))
    assert len(steps) == 2 + 4 + 2 and all(result_key(t) == result_key(s) for t in steps)
    classes = generated_classes(1, 1, 2)
    assert len(set(classes.values())) == len({result_key(x) for x in classes})
    out = identification_outcomes(explore(2, 4), Reading(identify=ID_BOTH))
    assert out["identifications"] > 0 and out["other_result"] > 0
    assert out["even_move_other"] > out["even_move_chosen"]


def test_statements() -> None:
    g = explore(2, 3)
    vs = verdicts(g)
    assert len(vs) == len(EARLIER) + len(HERE)
    names = {v.statement: v for v in vs}
    assert not names["some_term_filled"].in_every_result
    assert names["told_apart"].holds_at is not None and names["told_apart"].fails_at is not None
    assert on_base(lambda d: d.n == 1)(FState(DState.of(1, []), (1,)))
    depends = [v for v in verdicts(explore(2, 5)) if v.depends_at is not None]
    assert depends and all(v.results_where_it_depends > 0 for v in depends)


def test_performed_skips_beyond() -> None:
    e = explore_states(1, 2)
    seen = [(s, c) for s, c, _, _ in performed(e)]
    assert all(c != Change(Kind.ADD_TERM) or s.n == 0 for s, c in seen)
    assert any(isinstance(c, Fill) for _, c in seen)

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfourth_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfourth_launchers.py`
- sha256: `d5c117b1f711ac2a737421965fc734aa505b24f3f67a71372bf43fde41043440`
- words: 386

```python
"""The launcher (`--check`) and the Lean report writer of the twenty-fourth derivation."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import lean_report_twentyfourth
import pytest
import run_twentyfourth
from twentyfourth import __main__ as cli
from twentyfourth import leanreport
from twentyfourth.evidence import Plan
from xry.leanreport import Runner

SMALL = Plan(
    bound=2,
    rounds=3,
    deep_bound=2,
    deep_rounds=2,
    two_term_rounds=3,
    log_bound=2,
    log_rounds=1,
    reach_bound=2,
    reach_rounds=3,
    same_small=1,
    same_large=3,
    readings_bound=2,
    readings_rounds=2,
    layers_upto=3,
    closed_form_upto=3,
    points_upto=2,
)


def test_launchers_import() -> None:
    assert getattr(run_twentyfourth, "main") is cli.main
    assert getattr(lean_report_twentyfourth, "main") is leanreport.main


def test_write_then_check(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out = tmp_path / "ev"
    assert cli.main(["--out", str(out)], SMALL) == 0
    assert cli.main(["--out", str(out), "--check"], SMALL) == 0
    (out / "counts.csv").write_text("changed\n", encoding="utf-8")
    assert cli.main(["--out", str(out), "--check"], SMALL) == 1
    assert cli.main(["--out", str(tmp_path / "missing"), "--check"], SMALL) == 1
    assert "missing evidence directory" in capsys.readouterr().out


def test_write_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "write_all", lambda _out, _plan: {"every_check_clean": False})
    assert cli.main(["--out", str(tmp_path)], SMALL) == 1


def test_default_plan(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    seen: list[Plan] = []

    def fake(_out: Path, plan: Plan) -> dict[str, object]:
        seen.append(plan)
        return {"every_check_clean": True}

    monkeypatch.setattr(cli, "write_all", fake)
    assert cli.main(["--out", str(tmp_path)]) == 0
    assert seen == [Plan()]


GOOD = "'Twentyfourth.cost24' depends on axioms: [propext, Quot.sound]\n'Twentyfourth.x' does not depend on any axioms\n"


def runner_for(build: tuple[int, str], axioms: tuple[int, str]) -> Runner:
    def runner(cmd: Sequence[str], _cwd: Path) -> tuple[int, str]:
        return build if "build" in cmd else axioms

    return runner


def test_report_passes(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    lean = tmp_path / "lean"
    lean.mkdir()
    (lean / "A.lean").write_text("theorem t : True := trivial -- no sorry here\n", encoding="utf-8")
    out = tmp_path / "out"
    assert leanreport.main(["--lean", str(lean), "--out", str(out)], runner_for((0, "ok"), (0, GOOD))) == 0
    text = (out / "lean_axioms.txt").read_text(encoding="utf-8")
    assert "axioms allowed: propext, Quot.sound, Classical.choice" in text and "cost24" in text
    assert "lake build Twentyfourth" in text
    assert (out / "MANIFEST.sha256").is_file()
    assert "passed" in capsys.readouterr().out


@pytest.mark.parametrize(
    ("build", "axioms", "message"),
    [
        ((1, "boom"), (0, GOOD), "lake build failed"),
        ((0, "declaration uses 'sorry'"), (0, GOOD), "uses sorry"),
        ((0, "ok"), (1, "error"), "axiom report failed"),
        ((0, "ok"), (0, "'T.x' depends on axioms: [propext, Fixture.injectedAxiom, Quot.sound]\n"), "other than propext"),
    ],
)
def test_report_refuses(tmp_path: Path, build: tuple[int, str], axioms: tuple[int, str], message: str) -> None:
    with pytest.raises(RuntimeError, match=message):
        leanreport.report(tmp_path, runner_for(build, axioms))


def test_report_refuses_a_sorry_in_the_sources(tmp_path: Path) -> None:
    (tmp_path / "B.lean").write_text("theorem t : True := by sorry\n", encoding="utf-8")
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(tmp_path, runner_for((0, "ok"), (0, GOOD)))

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentyfourth_state_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentyfourth_state_changes.py`
- sha256: `50c0c7f987350bf58eebb3d47b1e921b740097e743961dbfe0b95c0ec9e095eb`
- words: 985

```python
"""States with filled terms, their marks and balance, the five changes, the cost and the counts."""

from __future__ import annotations

import pytest

from ninth.changes import Change, Kind
from twentyfourth.changes import (
    CHOSEN,
    FILL_BALANCE,
    FILL_COUNT,
    FILL_LOOPS,
    ID_BOTH,
    ID_NEVER,
    Fill,
    Reading,
    is_raising,
    kind_of,
    moves,
    perform24,
    written,
)
from twentyfourth.cost import cost, cost_counted, potential
from twentyfourth.orbits import (
    counts_within,
    layer_counts,
    listing_counts,
    one_term_count,
    one_term_sequences,
    three_term_counts,
    two_term_count,
    two_term_count_by_points,
    two_term_round_count,
)
from twentyfourth.state import (
    DState,
    FState,
    balance_record,
    balances,
    canonical,
    empty,
    forget,
    forget_caches,
    keeping_size,
    keeping_terms,
    key_balance,
    of_state,
    plain,
    result_key,
    rewrite,
    same,
    state_of,
    swap,
    tell_class,
    told,
    unbalanced_filled,
)


def f(n: int, r: list[tuple[int, int]], s: list[tuple[int, int]], fills: tuple[int, ...]) -> FState:
    return FState(DState.of(n, r, s), fills)


def test_state_basics() -> None:
    e = empty()
    assert e.n == 0 and e.filled == () and e.written() == "no terms; asserted nothing"
    a = f(2, [(0, 0)], [(1, 0)], (1, 0))
    assert a.filled == (0,) and a.filled_count == 1 and a.fillings == 1
    assert a.written().endswith("filled a") and "|f10" in a.key()
    assert f(1, [], [], (0,)).written().endswith("filled none")
    assert f(1, [], [], (2,)).written().endswith("filled a(2)")
    assert forget(a) == a.base and of_state(a.base).fills == (0, 0)
    with pytest.raises(ValueError):
        FState(DState(1, (0,), (0,), (0, 0)), (0,))
    with pytest.raises(ValueError):
        FState(DState(1, (0,), (0,)), (0, 0))
    with pytest.raises(ValueError):
        FState(DState(1, (0,), (0,)), (-1,))


def test_rewrite_canonical_plain_swap() -> None:
    a = f(2, [(0, 1)], [(0, 1), (1, 1)], (0, 1))
    assert plain(a).base.total_r == 0 and plain(a).fills == a.fills
    b = rewrite(a, (1, 0))
    assert b.fills == (1, 0) and b.base.s[0] == 1
    assert canonical(a) == canonical(b)
    assert state_of(a) == canonical(plain(a))
    assert swap(swap(a)) == a and swap(a).fills == a.fills
    with pytest.raises(ValueError):
        rewrite(a, (0, 0))
    assert forget_caches() > 0
    assert canonical(a) == canonical(b)


def test_marks_and_sameness() -> None:
    # `a b` raised at `a` is the result asserting nothing on two terms, with the same filled terms
    raised = f(2, [(0, 1)], [(1, 0)], (1, 0))
    nothing = f(2, [], [], (0, 1))
    assert same(raised, nothing)
    assert not same(raised, f(2, [], [], (0, 0)))
    assert not same(raised, f(1, [], [], (1,)))
    assert result_key(raised) == (2, (0, 0, 0, 0), (0, 1))


def test_balance_and_tell_classes() -> None:
    told_one = f(1, [(0, 0)], [], (1,))
    assert not balances(told_one, 0) and unbalanced_filled(told_one) == (0,) and told(told_one)
    assert balance_record(told_one) == (0, 1) and tell_class(told_one) == "told"
    assert key_balance(result_key(told_one)) == ((0, False),)
    away = f(2, [(1, 1)], [], (1, 0))
    assert balances(away, 0) and not balances(away, 1) and tell_class(away) == "one filling away"
    assert tell_class(f(2, [(0, 1)], [], (1, 1))) == "two terms"
    assert tell_class(f(3, [(0, 1)], [(1, 0)], (1, 1, 1))) == "three terms"
    assert tell_class(f(2, [(0, 1)], [(1, 0)], (1, 1))) == "nothing"


def test_keeping() -> None:
    assert keeping_size(DState.of(2, [])) == 0 and keeping_terms(DState.of(2, [])) == 0
    assert keeping_size(DState.of(2, [(0, 0)])) == 1 and keeping_terms(DState.of(2, [(0, 0)])) == 1
    assert keeping_size(DState.of(2, [(0, 1)])) == 2 and keeping_terms(DState.of(2, [(0, 1)])) == 2
    three = DState.of(3, [(0, 1)], [(1, 0)])
    assert keeping_size(three) == 3 and keeping_terms(three) == 3
    # a loop at `a` (so no pair or triple through `a` is smallest), and a two-way sum at `b c`
    assert keeping_terms(DState.of(3, [(0, 0), (0, 1)], [(1, 2)])) == 3
    # two terms with a two-way sum make every triple through them not smallest
    assert keeping_terms(DState.of(3, [(0, 1)])) == 2


def test_moves_and_perform() -> None:
    s = f(2, [(0, 1)], [], (1, 0))
    ms = moves(s)
    kinds = [kind_of(m) for m in ms]
    assert kinds[0] == "identify two terms" and "fill one term" in kinds and kinds[-1] == "add an assertion"
    assert Fill(0) not in ms and Fill(1) in ms
    assert Fill(0) in moves(s, Reading(fill=FILL_COUNT))
    assert written(Fill(1), s) == "fill b" and written(Change(Kind.ADD_TERM), s) == "add a term"
    assert is_raising(Fill(0)) and is_raising(Change(Kind.ADD_TERM)) and not is_raising(Change(Kind.IDENTIFY, "", 0, 1))
    assert perform24(s, Fill(1)).fills == (1, 1)
    assert perform24(s, Change(Kind.ADD_TERM)).fills == (1, 0, 0)
    assert perform24(s, Change(Kind.ADD_ASSERTION, "s", 1, 1)).fills == (1, 0)
    with pytest.raises(ValueError):
        perform24(s, Fill(0))
    with pytest.raises(ValueError):
        perform24(s, Fill(5))


def test_identifying_readings() -> None:
    both = f(3, [], [], (1, 1, 0))
    one = f(3, [], [], (1, 0, 0))
    ident = Change(Kind.IDENTIFY, "", 0, 1)
    assert perform24(both, ident).fills == (1, 0)
    assert perform24(one, ident).fills == (1, 0)
    assert perform24(one, ident, Reading(identify=ID_BOTH)).fills == (0, 0)
    assert perform24(both, ident, Reading(identify=ID_BOTH)).fills == (1, 0)
    assert perform24(both, ident, Reading(identify=ID_NEVER)).fills == (0, 0)
    counted = FState(both.base, (2, 1, 0))
    assert perform24(counted, ident, Reading(fill=FILL_COUNT)).fills == (3, 0)
    with pytest.raises(ValueError):
        Reading(fill="other")
    with pytest.raises(ValueError):
        Reading(identify="other")
    assert CHOSEN.tag == "fill-mark_identify-either"


def test_filling_readings() -> None:
    s = f(1, [(0, 0), (0, 0)], [], (0,))
    loops = perform24(s, Fill(0), Reading(fill=FILL_LOOPS))
    assert loops.base.r == (3,) and loops.base.s == (1,) and same(loops, perform24(s, Fill(0)))
    bal = perform24(s, Fill(0), Reading(fill=FILL_BALANCE))
    assert bal.base.r == (2,) and bal.base.s == (2,) and not told(bal)
    twice = perform24(perform24(s, Fill(0), Reading(fill=FILL_COUNT)), Fill(0), Reading(fill=FILL_COUNT))
    assert twice.fills == (2,) and twice.fillings == 2 and twice.filled_count == 1


def test_cost() -> None:
    assert cost(empty()) == 0
    assert cost(f(1, [], [], (1,))) == 2
    assert cost(f(2, [], [], (1, 1))) == 4
    assert cost(f(2, [(0, 1)], [(1, 0)], (1, 0))) == 3
    assert potential(f(2, [(0, 1)], [(1, 0)], (1, 0))) == 5
    assert cost_counted(FState(DState.of(1, []), (2,))) == 3


def test_counts() -> None:
    assert [one_term_count(k, t) for k in (0, 1) for t in (0, 1, 2)] == [1, 2, 2, 1, 2, 2]
    assert [one_term_sequences(1, t) for t in (0, 1, 2)] == [1, 2, 3] and one_term_sequences(0, 4) == 1
    for k in (0, 1, 2):
        for t in range(5):
            assert two_term_count(k, t) == two_term_count_by_points(k, t)
    assert [two_term_round_count(r) for r in range(8)] == [1, 1, 4, 9, 22, 48, 90, 148]
    for bad in ((2, -1), (-1, 0)):
        with pytest.raises(ValueError):
            one_term_count(*bad)
        with pytest.raises(ValueError):
            one_term_sequences(*bad)
    with pytest.raises(ValueError):
        two_term_count(3, 0)
    with pytest.raises(ValueError):
        two_term_round_count(-1)
    three = three_term_counts(4)
    assert three[(0, 0)] == 1 and three[(1, 0)] == 1 and three[(3, 0)] == 1
    assert dict(listing_counts(3, 3)) == three_term_counts(3)
    within = counts_within(2, 3)
    assert within == {"0/0/0": 1, "1/0/0": 1, "1/0/1": 2, "1/0/2": 2, "1/1/0": 1, "1/1/1": 2, "2/0/0": 1, "2/0/1": 4, "2/1/0": 1}
    assert counts_within(4, 5)["4/1/0"] == 1
    assert layer_counts(4) == [1, 1, 4, 10, 28]

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentysecond_embed_readings.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentysecond_embed_readings.py`
- sha256: `e56fc98061bd74a4ec7d0997515de7de022835b82a6325f2674ca7e4dcf1a5cf`
- words: 349

```python
"""The seventh's states in, the map back, the ninth's merged, the unchosen readings, the statements."""

from __future__ import annotations

from seventh.explore import explore as explore_seventh
from seventh.state import empty as empty_seventh
from twentysecond.embed import embed, ninth_image, read_back, smallest_none
from twentysecond.explore import explore
from twentysecond.follows import verdicts
from twentysecond.readings import (
    cost_j2,
    cost_j3,
    count_j3,
    explore_j2,
    explore_j3,
    key_j2,
    padding_witness,
    reduce_j3,
    rep_j2,
    round_count_j2,
)
from twentysecond.state import DState, MState, empty, same


def test_embed_and_read_back() -> None:
    seventh = explore_seventh(empty_seventh(), 2, 4)
    images = {embed(m) for m in seventh.depth}
    assert len(images) == len(seventh.depth)
    assert all(read_back(embed(m)) == m for m in seventh.depth)
    assert read_back(DState.of(1, [], [(0, 0)])) is None
    assert read_back(DState.of(1, [(0, 0)], [(0, 0)])) == MState(1, (0,), None)


def test_smallest_none() -> None:
    assert smallest_none(explore(empty(), 2, 3)) == DState.of(1, [], [(0, 0)])
    assert smallest_none(explore(empty(), 2, 1)) is None


def test_ninth_image() -> None:
    assert ninth_image(DState.of(1, [(0, 0)], [(0, 0)])) == DState.of(1, [], [])


def test_reading_j2() -> None:
    assert key_j2(DState.of(2, [(0, 1)], [(1, 0), (1, 1)])) == (2, -1)
    assert rep_j2(0, 0) == DState(0, (), ())
    assert key_j2(rep_j2(2, -3)) == (2, -3) and key_j2(rep_j2(1, 2)) == (1, 2)
    depth = explore_j2(2, 5)
    assert all(cost_j2(k) == r for k, r in depth.items())
    assert [sum(1 for r in depth.values() if r == k) for k in range(6)] == [round_count_j2(k, 2) for k in range(6)]


def test_reading_j3() -> None:
    g = DState.of(2, [(0, 1), (0, 0)], [(0, 1), (0, 0)])
    assert reduce_j3(g) == DState.of(2, [(0, 0)], [(0, 0)]) and cost_j3(g) == 4
    depth = explore_j3(2, 5)
    assert all(cost_j3(s) == r for s, r in depth.items())
    explored: dict[tuple[int, int], int] = {}
    for s in depth:
        key = (s.n, cost_j3(s) - s.n)
        explored[key] = explored.get(key, 0) + 1
    assert explored == {(n, t): c for n in range(3) for t, c in enumerate(count_j3(n, 5 - n)) if c}
    padded, result, c = padding_witness(2)
    assert same(padded, DState.of(2, [], [])) and result == DState.of(1, [(0, 0)] * 2, [(0, 0)] * 2) and c == 5


def test_verdicts_on_plain_states() -> None:
    found = {v.statement: v for v in verdicts(explore(empty(), 2, 4))}
    both = found["some_pair_in_both"]
    assert both.in_no_result and not both.independent and not both.in_every_result
    assert found["nothing_at_all"].independent

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentysecond_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentysecond_evidence.py`
- sha256: `4b749dce674257130ea028b0d72683ef0e337b4febc1ebadd0387ceb4607c38e`
- words: 872

```python
"""The evidence writer, and an injection test for every disagreement branch of every check."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest

from ninth.explore import explore as real_ninth
from seventh.explore import explore as real_seventh
from twentysecond import evidence
from twentysecond.changes import Change, Kind, perform
from twentysecond.evidence import (
    JointCheck,
    Plan,
    audit,
    check_changes,
    check_reach,
    check_readings,
    check_results,
    check_sameness,
    compare_with_ninth,
    compare_with_seventh,
    run_tag,
    write_all,
)
from twentysecond.explore import Exploration, count_shortest_sequences, explore
from twentysecond.state import DState, empty

SMALL = Plan(
    bound=2,
    rounds=4,
    ninth_rounds=4,
    deep_bound=3,
    deep_rounds=4,
    deep_ninth_rounds=3,
    two_term_rounds=5,
    two_term_ninth_rounds=4,
    log_bound=2,
    log_rounds=2,
    reach_bound=2,
    reach_rounds=3,
    same_bound=1,
    same_total=2,
    readings_bound=2,
    readings_rounds=4,
    layers_upto=5,
    count_upto=3,
    count_total_upto=4,
    closed_form_upto=6,
)


def small() -> tuple[Exploration, dict[DState, int]]:
    expl = explore(empty(), 2, 4)
    return expl, count_shortest_sequences(expl)


def test_plan_and_tag() -> None:
    assert Plan().runs() == ((5, 8, 8), (3, 10, 9), (2, 24, 12))
    assert run_tag(3, 4) == "bound3_rounds4"


def test_audit_is_clean() -> None:
    check = audit(2, 4, 4, 1, 2)
    assert check.clean()
    assert set(check.as_dict()) == {f for f in JointCheck.__dataclass_fields__}


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    assert summary["every_check_clean"] is True
    names = {p.name for p in tmp_path.iterdir()}
    assert {"given.json", "summary.json", "counts.csv", "readings.json", "MANIFEST.sha256"} <= names
    assert "results_bound2_rounds4.csv" in names and "reach_bound2_rounds3.csv" in names
    assert "attempts_bound2_rounds2.jsonl" in names
    given = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given["the_first_change_can_only_add_a_term"] is True
    assert given["undoing"]["the_third_is_the_first_result_here"] is True
    assert given["undoing"]["ninth_sizes"] == [1, 2, 3]
    assert given["removing_ara_from_a_state_of_the_one_term_result_is_adding_asa_to_it"]["same_result"] is True
    assert given["an_addition_lowers_what_is_recorded"]["recorded_after"] == [1, 0, 0]
    assert given["the_ninth_does_not_map_one_to_one"]["one_result_here"] is True
    assert given["the_eighth_does_not_map_one_to_one"]["different_eighth_states"] is True
    assert given["the_eighth_does_not_map_one_to_one"]["one_result_here"] is True
    assert given["the_map_back"]["of_the_result_of_a_asa"] is None and given["the_map_back"]["a_asa_costs"] == 2
    assert given["two_additions_on_different_pairs_that_undo_up_to_writing"]["same_result"] is True
    runs = summary["runs"]
    assert isinstance(runs, dict)
    for run in runs.values():
        assert run["attempts_equal_formula"] and run["frontier_entries_are_1_per_state_with_N_terms"]
        assert all(run["rounds_agreeing_with_unbounded_formula"])
        assert "some_pair_in_both" in run["statements_holding_in_no_result"]
        assert "nothing_at_all" in run["statements_that_do_not_follow"]


# --- injections: each forces one disagreement and proves its branch fires ------------------


def test_round_and_cost_branches(monkeypatch: pytest.MonkeyPatch) -> None:
    expl, seq = small()
    monkeypatch.setattr(evidence, "cost", lambda s: 5 * s.n)
    check = JointCheck()
    check_results(expl, seq, check)
    check_changes(expl, check)
    assert check.round_not_cost and check.cost_raised_by_more_than_one


def test_one_term_and_exchange_branches(monkeypatch: pytest.MonkeyPatch) -> None:
    expl, _ = small()
    check = JointCheck()
    check_results(expl, {s: 2 for s in expl.depth}, check)
    assert check.one_term_not_one_sequence
    monkeypatch.setattr(evidence, "swap", lambda s: s)
    check = JointCheck()
    check_results(expl, count_shortest_sequences(expl), check)
    assert check.exchange_mismatch and not check.one_term_not_one_sequence


def test_undo_branch(monkeypatch: pytest.MonkeyPatch) -> None:
    expl, seq = small()

    def twice(state: DState, x: int, y: int) -> DState:
        return perform(perform(state, Change(Kind.ADD_ASSERTION, "r", x, y)), Change(Kind.ADD_ASSERTION, "r", x, y))

    monkeypatch.setattr(evidence, "add_r_then_s", twice)
    check = JointCheck()
    check_results(expl, seq, check)
    assert check.undo_failed


def test_count_branches(monkeypatch: pytest.MonkeyPatch) -> None:
    expl, seq = small()
    monkeypatch.setattr(evidence, "counts_within", lambda _b, _r: {})
    monkeypatch.setattr(evidence, "two_term_round_count", lambda _r: -1)
    check = JointCheck()
    check_results(expl, seq, check)
    assert check.count_mismatch and check.two_term_mismatch


def test_one_term_bound_skips_the_two_term_form() -> None:
    expl = explore(empty(), 1, 3)
    check = JointCheck()
    check_results(expl, count_shortest_sequences(expl), check)
    assert check.clean()


def test_change_branches(monkeypatch: pytest.MonkeyPatch) -> None:
    expl, _ = small()
    monkeypatch.setattr(evidence, "predicted_move", lambda _s, _c: (9, 9))
    monkeypatch.setattr(evidence, "is_addition", lambda _c: False)
    monkeypatch.setattr(evidence, "result_changes", lambda _s: ())
    check = JointCheck()
    block = check_changes(expl, check)
    assert check.record_move_mismatch and check.raising_not_addition and check.removal_outside
    assert block["removals_from_states_not_plain_checked"]


def test_seventh_branches(monkeypatch: pytest.MonkeyPatch) -> None:
    expl, seq = small()

    def fewer(start: Any, bound: int, rounds: int = 100, keep_log: bool = False) -> Any:
        return real_seventh(start, bound, rounds - 1, keep_log)

    monkeypatch.setattr(evidence, "explore_seventh", fewer)
    monkeypatch.setattr(evidence, "count_shortest_sequences_seventh", lambda e: {m: 0 for m in e.depth})
    monkeypatch.setattr(evidence, "read_back", lambda _s: None)
    monkeypatch.setattr(evidence, "smallest_none", lambda _e: None)
    check = JointCheck()
    block = compare_with_seventh(expl, seq, check)
    assert check.seventh_mismatch and check.read_back_mismatch
    assert block["first_result_answered_none"] is None and block["its_round"] is None


def test_ninth_branches(monkeypatch: pytest.MonkeyPatch) -> None:
    expl, _ = small()
    check = JointCheck()
    compare_with_ninth(expl, 6, check)
    assert any("image of" in m for m in check.ninth_mismatch)
    monkeypatch.setattr(evidence, "is_plain", lambda _g: True)
    check = JointCheck()
    compare_with_ninth(expl, 4, check)
    assert any("round is not its cost" in m for m in check.ninth_mismatch)
    monkeypatch.setattr(evidence, "is_plain", lambda _g: False)
    check = JointCheck()
    compare_with_ninth(expl, 4, check)
    assert any("at the round of their cost" in m for m in check.ninth_mismatch)


def test_ninth_branch_with_nothing_taken(monkeypatch: pytest.MonkeyPatch) -> None:
    expl, _ = small()

    class Nothing:
        depth: dict[DState, int] = {}

    monkeypatch.setattr(evidence, "explore_ninth", lambda _s, _b, _r: Nothing())
    check = JointCheck()
    block, taken = compare_with_ninth(expl, 4, check)
    assert check.ninth_mismatch and block["most_ninth_results_taken_in_by_one_result"] == 0 and taken == {}


def test_ninth_fewer_rounds(monkeypatch: pytest.MonkeyPatch) -> None:
    expl, _ = small()

    def fewer(start: Any, bound: int, rounds: int = 100, keep_log: bool = False) -> Any:
        return real_ninth(start, bound, rounds - 1, keep_log)

    monkeypatch.setattr(evidence, "explore_ninth", fewer)
    check = JointCheck()
    compare_with_ninth(expl, 4, check)
    assert check.ninth_mismatch


def test_reach_branch(monkeypatch: pytest.MonkeyPatch) -> None:
    expl, _ = small()
    monkeypatch.setattr(evidence, "reachable", lambda _s, _t: True)
    check = JointCheck()
    check_reach(expl, check)
    assert check.reach_mismatch


def test_sameness_branches(monkeypatch: pytest.MonkeyPatch) -> None:
    check = JointCheck()
    block = check_sameness(2, 2, check)
    assert check.clean() and block["classes"] == block["results"]
    monkeypatch.setattr(evidence, "same", lambda s, t: s == t)
    check = JointCheck()
    check_sameness(1, 2, check)
    assert any("joined but not" in m for m in check.sameness_mismatch)


def test_sameness_not_joined(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "result_of", lambda _s: DState(0, (), ()))
    check = JointCheck()
    check_sameness(1, 1, check)
    assert any("not joined" in m for m in check.sameness_mismatch)


def test_readings_branches(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "cost_j2", lambda _k: -1)
    monkeypatch.setattr(evidence, "round_count_j2", lambda _k, _b: -1)
    monkeypatch.setattr(evidence, "cost_j3", lambda _s: -1)
    monkeypatch.setattr(evidence, "count_j3", lambda _n, _d: [])
    monkeypatch.setattr(evidence, "padding_witness", lambda _k: (DState(1, (0,), (0,)), DState(1, (0,), (0,)), 0))
    check = JointCheck()
    check_readings(2, 3, check)
    joined = " ".join(check.readings_mismatch)
    for part in ("C-J2 round of", "C-J2 round 0", "C-J3 round of", "orbit count", "padding witness"):
        assert part in joined

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentysecond_explore_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentysecond_explore_orbits.py`
- sha256: `07e80456540fa25d28329aba93696c269f347e9120d280c36edeb7c2a6b7b0a0`
- words: 430

```python
"""The exploration of results, the orbit counts and closed forms, reachability."""

from __future__ import annotations

from itertools import permutations, product

import pytest

from twentysecond.changes import Kind
from twentysecond.explore import count_shortest_sequences, explore, performed
from twentysecond.orbits import (
    all_pair_cycles,
    count_results,
    counts_within,
    layer_counts,
    one_term_count,
    two_term_count,
    two_term_count_by_parts,
    two_term_round_count,
)
from twentysecond.reach import reach_graph, reachable, reachable_in_graph
from twentysecond.state import DState, cost, empty


def test_explore_small() -> None:
    expl = explore(empty(), 2, 3, keep_log=True)
    assert expl.new_per_round == [1, 1, 3, 6]
    assert expl.last_new_round == 3
    assert all(cost(s) == r for s, r in expl.depth.items())
    assert len(expl.awaiting) == 6
    assert expl.frontier and all(e.change.kind is Kind.ADD_TERM and e.state.n == 2 for e in expl.frontier)
    assert expl.log and any(rec.beyond for rec in expl.log) and any(rec.outcome is not None for rec in expl.log)
    assert expl.attempts_per_round[1] == 1


def test_explore_rejects() -> None:
    with pytest.raises(ValueError):
        explore(DState.of(2, [], [], (0, 1)), 2, 1)
    with pytest.raises(ValueError):
        explore(DState.of(3, [], []), 2, 1)
    with pytest.raises(ValueError):
        explore(empty(), 0, 1)
    with pytest.raises(ValueError):
        explore(empty(), 1, -1)


def test_sequences_and_performed() -> None:
    expl = explore(empty(), 2, 5)
    seq = count_shortest_sequences(expl)
    assert seq[empty()] == 1
    assert all(seq[s] == 1 for s in expl.depth if s.n == 1)
    assert sum(1 for _ in performed(expl)) > 0
    assert max(seq.values()) > 1


def test_counts_against_listing() -> None:
    def brute(n: int, t: int) -> int:
        seen = set()
        for e in product(range(-t, t + 1), repeat=n * n):
            if sum(abs(v) for v in e) == t:
                seen.add(min(tuple(e[p[x] * n + p[y]] for x in range(n) for y in range(n)) for p in permutations(range(n))))
        return len(seen)

    assert count_results(2, 4) == [brute(2, t) for t in range(5)]
    assert count_results(3, 2) == [brute(3, t) for t in range(3)]
    assert count_results(0, 2) == [1, 0, 0]
    assert count_results(1, 3) == [1, 2, 2, 2]


def test_closed_forms() -> None:
    assert [two_term_count(t) for t in range(9)] == count_results(2, 8)
    assert all(two_term_count(t) == two_term_count_by_parts(t) for t in range(30))
    assert [two_term_round_count(r) for r in range(8)] == [1, 1, 3, 6, 20, 46, 102, 182]
    assert [one_term_count(t) for t in range(3)] == [1, 2, 2]
    assert layer_counts(5) == [1, 1, 3, 7, 25, 83]
    assert counts_within(1, 2) == {"0/0": 1, "1/0": 1, "1/1": 2}
    assert all_pair_cycles((2,)) == {2: 2} and all_pair_cycles((1, 1)) == {1: 4}


@pytest.mark.parametrize("fn", [one_term_count, two_term_count, two_term_count_by_parts, two_term_round_count])
def test_closed_forms_reject_negatives(fn: object) -> None:
    assert callable(fn)
    with pytest.raises(ValueError):
        fn(-1)


def test_count_rejects_negatives() -> None:
    with pytest.raises(ValueError):
        count_results(-1, 2)


def test_count_refuses_a_fraction(monkeypatch: pytest.MonkeyPatch) -> None:
    import twentysecond.orbits as orbits

    monkeypatch.setattr(orbits, "class_size", lambda _parts: 1)
    with pytest.raises(ArithmeticError):
        count_results(3, 0)


def test_reach() -> None:
    expl = explore(empty(), 2, 4)
    graph = reach_graph(expl)
    for s in expl.depth:
        found = reachable_in_graph(graph, s)
        for t in expl.depth:
            assert reachable(s, t) == (t in found)

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentysecond_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentysecond_launchers.py`
- sha256: `93178c9e4c713ce911765c10547c57b21f307885b5251d1bb338c85944d93f3a`
- words: 426

```python
"""The launcher (`--check`) and the Lean report writer of the twenty-second derivation."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import lean_report_twentysecond
import pytest
import run_twentysecond
from twentysecond import __main__ as cli
from twentysecond import leanreport
from twentysecond.evidence import Plan
from xry.leanreport import Runner

SMALL = Plan(
    bound=2,
    rounds=3,
    ninth_rounds=3,
    deep_bound=2,
    deep_rounds=2,
    deep_ninth_rounds=2,
    two_term_rounds=3,
    two_term_ninth_rounds=3,
    log_bound=2,
    log_rounds=1,
    reach_bound=2,
    reach_rounds=2,
    same_bound=1,
    same_total=1,
    readings_bound=2,
    readings_rounds=2,
    layers_upto=3,
    count_upto=2,
    count_total_upto=2,
    closed_form_upto=3,
)


def test_launchers_import() -> None:
    assert getattr(run_twentysecond, "main") is cli.main
    assert getattr(lean_report_twentysecond, "main") is leanreport.main


def test_write_then_check(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out = tmp_path / "ev"
    assert cli.main(["--out", str(out)], SMALL) == 0
    assert cli.main(["--out", str(out), "--check"], SMALL) == 0
    (out / "counts.csv").write_text("changed\n", encoding="utf-8")
    assert cli.main(["--out", str(out), "--check"], SMALL) == 1
    assert cli.main(["--out", str(tmp_path / "missing"), "--check"], SMALL) == 1
    assert "missing evidence directory" in capsys.readouterr().out


def test_write_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "write_all", lambda _out, _plan: {"every_check_clean": False})
    assert cli.main(["--out", str(tmp_path)], SMALL) == 1


def test_default_plan(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    seen: list[Plan] = []

    def fake(_out: Path, plan: Plan) -> dict[str, object]:
        seen.append(plan)
        return {"every_check_clean": True}

    monkeypatch.setattr(cli, "write_all", fake)
    assert cli.main(["--out", str(tmp_path)]) == 0
    assert seen == [Plan()]


GOOD = "'Twentysecond.fewest_changes' depends on axioms: [propext, Quot.sound]\n'Twentysecond.x' does not depend on any axioms\n"


def runner_for(build: tuple[int, str], axioms: tuple[int, str]) -> Runner:
    def runner(cmd: Sequence[str], _cwd: Path) -> tuple[int, str]:
        return build if "build" in cmd else axioms

    return runner


def test_report_passes(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    lean = tmp_path / "lean"
    lean.mkdir()
    (lean / "A.lean").write_text("theorem t : True := trivial -- no sorry here\n", encoding="utf-8")
    out = tmp_path / "out"
    assert leanreport.main(["--lean", str(lean), "--out", str(out)], runner_for((0, "ok"), (0, GOOD))) == 0
    text = (out / "lean_axioms.txt").read_text(encoding="utf-8")
    assert "axioms allowed: propext, Quot.sound, Classical.choice" in text and "fewest_changes" in text
    assert (out / "MANIFEST.sha256").is_file()
    assert "passed" in capsys.readouterr().out


@pytest.mark.parametrize(
    ("build", "axioms", "message"),
    [
        ((1, "boom"), (0, GOOD), "lake build failed"),
        ((0, "declaration uses 'sorry'"), (0, GOOD), "uses sorry"),
        ((0, "ok"), (1, "error"), "axiom report failed"),
        ((0, "ok"), (0, "'T.x' depends on axioms: [propext, Fixture.injectedAxiom, Quot.sound]\n"), "other than propext"),
        ((0, "ok"), (0, "not a report line\n"), "other than propext"),
    ],
)
def test_report_refuses(tmp_path: Path, build: tuple[int, str], axioms: tuple[int, str], message: str) -> None:
    with pytest.raises(RuntimeError, match=message):
        leanreport.report(tmp_path, runner_for(build, axioms))


def test_report_refuses_a_sorry_in_the_sources(tmp_path: Path) -> None:
    (tmp_path / "B.lean").write_text("theorem t : True := by sorry\n", encoding="utf-8")
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(tmp_path, runner_for((0, "ok"), (0, GOOD)))


def test_outside_allowed() -> None:
    assert leanreport.outside_allowed(GOOD + "\n") == []
    assert leanreport.outside_allowed("'a' depends on axioms: [Classical.choice]") == []
    assert leanreport.outside_allowed("'a' depends on axioms: [Fixture.injectedAxiom]") == [
        "'a' depends on axioms: [Fixture.injectedAxiom]"
    ]

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentysecond_state_changes.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentysecond_state_changes.py`
- sha256: `6eaad62a0f8d6097b2a1c0ef0bf69205ef4b8b37c4af495c78c66f38bf846884`
- words: 638

```python
"""The twenty-second seed's states and changes: the excess, the plain state, what is recorded, the moves."""

from __future__ import annotations

from itertools import permutations

import pytest

from twentysecond.changes import (
    Change,
    Kind,
    add_r_then_s,
    attempt_count,
    merge_loss,
    pad,
    padded_removals,
    perform,
    predicted_move,
    removal_move,
    result_changes,
)
from twentysecond.state import (
    DState,
    common,
    cost,
    empty,
    excess,
    is_plain,
    plain,
    recorded,
    result_of,
    rewrite,
    same,
    swap,
    together_count,
    written,
)

A = DState.of(1, [], [])
ARA = DState.of(1, [(0, 0)], [])
ASA = DState.of(1, [], [(0, 0)])
BOTH = DState.of(1, [(0, 0)], [(0, 0)])


def test_excess_plain_common() -> None:
    g = DState.of(2, [(0, 1), (0, 1), (1, 0)], [(0, 1), (1, 1)])
    assert excess(g, 0, 1) == 1 and excess(g, 1, 0) == 1 and excess(g, 1, 1) == -1 and excess(g, 0, 0) == 0
    assert common(g) == (0, 1, 0, 0) and together_count(g) == 1 and not is_plain(g)
    p = plain(g)
    assert p == DState.of(2, [(0, 1), (1, 0)], [(1, 1)]) and is_plain(p) and plain(p) == p
    assert recorded(g) == (2, 2, 1) and cost(g) == 5 and g.size == 7


def test_same_is_rewriting_and_pairs_together() -> None:
    assert same(A, BOTH) and not same(A, ARA) and not same(ARA, ASA)
    assert same(DState.of(2, [(0, 0)], []), DState.of(2, [(1, 1)], []))
    assert not same(A, DState.of(2, [], []))
    assert result_of(BOTH) == A
    g = DState.of(3, [(0, 1), (1, 2)], [(2, 0), (0, 1)])
    for p in permutations(range(3)):
        assert same(g, rewrite(g, p))
        assert same(g, pad(rewrite(g, p), p[0], p[1]))


def test_swap_negates_the_excess() -> None:
    g = DState.of(2, [(0, 1), (0, 1)], [(1, 0)])
    s = swap(g)
    assert all(excess(s, x, y) == -excess(g, x, y) for x in range(2) for y in range(2))
    assert recorded(s) == (2, 1, 2) and cost(s) == cost(g)


def test_written() -> None:
    assert written(empty()) == "no terms; asserted nothing"
    assert written(ARA).startswith("terms a")


def test_result_changes_and_attempt_count() -> None:
    assert [c.kind for c in result_changes(empty())] == [Kind.ADD_TERM]
    assert result_changes(BOTH) == result_changes(A)
    assert attempt_count(A) == 0 + 0 + 1 + 2
    assert attempt_count(BOTH) == attempt_count(A)
    assert attempt_count(DState.of(2, [(0, 1)], [(1, 0)])) == 1 + 2 + 1 + 8


def test_merge_loss() -> None:
    g = DState.of(2, [(0, 1)] * 3, [(1, 0)] * 3)
    assert merge_loss(g, 0, 1) == 3
    assert merge_loss(DState.of(2, [(0, 1)], [(0, 1)]), 0, 1) == 0
    assert merge_loss(DState.of(2, [(0, 0), (1, 1)], []), 0, 1) == 0
    assert merge_loss(DState.of(3, [(0, 2)], [(1, 2)]), 0, 1) == 1


def test_predicted_moves() -> None:
    assert predicted_move(ARA, Change(Kind.ADD_TERM)) == (1, 0)
    assert predicted_move(ARA, Change(Kind.ADD_ASSERTION, "s", 0, 0)) == (0, -1)
    assert predicted_move(ARA, Change(Kind.ADD_ASSERTION, "r", 0, 0)) == (0, 1)
    assert predicted_move(ASA, Change(Kind.ADD_ASSERTION, "r", 0, 0)) == (0, -1)
    assert predicted_move(ASA, Change(Kind.ADD_ASSERTION, "s", 0, 0)) == (0, 1)
    assert predicted_move(ARA, Change(Kind.REMOVE, "r", 0, 0)) == (0, -1)
    assert predicted_move(DState.of(2, [(0, 1)], [(1, 0)]), Change(Kind.IDENTIFY, "", 0, 1)) == (-1, -2)
    assert removal_move(BOTH, "r", 0, 0) == 1 and removal_move(BOTH, "s", 0, 0) == 1
    assert removal_move(ASA, "s", 0, 0) == -1 and removal_move(ARA, "s", 0, 0) == 1


def test_pad_and_padded_removals() -> None:
    assert pad(A, 0, 0) == BOTH
    listed = padded_removals(ARA)
    assert [(s, c.rel) for s, c in listed] == [(DState.of(1, [(0, 0), (0, 0)], [(0, 0)]), "r"), (DState.of(1, [(0, 0), (0, 0)], [(0, 0)]), "s")]
    outs = {result_of(perform(ARA, c)) for c in result_changes(ARA)}
    for padded, removal in listed:
        assert same(padded, ARA)
        assert result_of(perform(padded, removal)) in outs


def test_add_r_then_s_undoes() -> None:
    for g in (A, ARA, DState.of(2, [(0, 1)], [(1, 1)])):
        for x in range(g.n):
            for y in range(g.n):
                h = add_r_then_s(g, x, y)
                assert same(g, h) and h.size == g.size + 2


def test_removal_is_adding_the_other() -> None:
    assert same(perform(BOTH, Change(Kind.REMOVE, "r", 0, 0)), perform(A, Change(Kind.ADD_ASSERTION, "s", 0, 0)))


@pytest.mark.parametrize("state", [A, ARA, BOTH, DState.of(2, [(0, 1), (0, 1)], [(1, 0), (0, 0)])])
def test_every_change_moves_the_record_as_predicted(state: DState) -> None:
    p = plain(state)
    for change in result_changes(state):
        before, after = recorded(p), recorded(perform(p, change))
        move = (after[0] - before[0], after[1] + after[2] - before[1] - before[2])
        assert move == predicted_move(p, change)

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentythird_embed_reach_readings.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentythird_embed_reach_readings.py`
- sha256: `258d6e5c579bb2c2d21dd3bb3f1eec7edc6d665ddca004de3a21c7404c961c23`
- words: 362

```python
"""The earlier seeds mapped in, the map back, reachability, the unchosen readings, the statements."""

from __future__ import annotations

from twentythird.embed import (
    canonical_seventh,
    first_pair,
    order_part,
    read_back,
    read_back_direct,
    returns_on_mapped,
    seventh_merges,
    seventh_pair,
    smallest_none,
)
from twentythird.explore import explore
from twentythird.follows import HERE, verdicts
from twentythird.reach import reachable, reached_by_search, search_graph
from twentythird.readings import (
    box_states,
    cost_j3,
    explore_j3,
    generated_classes,
    key_j2,
    key_j3,
    raise_all,
    steps_h1,
)
from twentythird.state import DState, of_r, plain_result, raise_term, result_key


def test_pairs_merge() -> None:
    for a, b in (seventh_pair(), first_pair()):
        assert canonical_seventh(a) != canonical_seventh(b)
        assert result_key(of_r(a)) == result_key(of_r(b))
        assert plain_result(of_r(a)) != plain_result(of_r(b))
    merges = seventh_merges(2, 4)
    assert merges.first_merge_round == 4 and merges.first_merge is not None
    assert merges.seventh_results > merges.results_here
    assert order_part(seventh_pair()[0]) == (2, (0, 2, 0, 0))
    assert seventh_merges(2, 3).first_merge is None


def test_map_back() -> None:
    g = explore(2, 4)
    first = smallest_none(g)
    assert first is not None and g.round_of[first] == 4 and first[0] == 2
    for k in g.round_of:
        assert read_back(g, k) == read_back_direct(g.representative(k))
    counts = returns_on_mapped(g)
    assert counts["answers_none"] > 0 and counts["returns_another"] > 0 and counts["returns_the_original"] > 0
    assert smallest_none(explore(2, 3)) is None
    raised = raise_term(DState(2, (0,) * 4, (0,) * 4), 0)
    assert read_back_direct(raised) == DState(2, (0,) * 4, (0,) * 4)


def test_reach() -> None:
    g = explore(2, 3)
    graph = search_graph(g)
    for s in g.round_of:
        found = reached_by_search(g, graph, s)
        for t in g.round_of:
            assert reachable(g.representative(s), g.representative(t)) == (t in found)


def test_readings() -> None:
    two = DState(2, (0,) * 4, (0,) * 4)
    assert raise_all(two) == DState.of(2, [(0, 1), (1, 0)], [(0, 1), (1, 0)])
    assert plain_result(raise_all(two)) == plain_result(two)
    assert key_j2(raise_term(DState.of(2, [(0, 1)]), 1)) == key_j2(DState.of(2, [(0, 1)]))
    assert len(box_states(1, 1)) == 4
    roots = generated_classes(2, 1, 3, steps_h1)
    same_root = {r for s, r in roots.items() if result_key(s) == result_key(two)}
    assert len(same_root) == 1
    j3 = explore_j3(2, 4)
    assert all(cost_j3(s) == r for r, s in j3.values())
    # loops keep both multiplicities under C-J3
    assert key_j3(DState.of(1, [(0, 0)], [(0, 0)])) != key_j3(DState(1, (0,), (0,)))


def test_statements() -> None:
    g = explore(2, 4)
    found = verdicts(g)
    assert len(found) == 45
    names = {v.statement: v for v in found}
    assert names["nothing_asserted_up_to_raising"].independent
    assert names["one_state_asserting_the_fewest"].fails_at is not None
    assert any(v.depends_at is not None for v in found)
    assert len(HERE) == 2

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentythird_evidence.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentythird_evidence.py`
- sha256: `065ac56d6e8d54d5014b4b22113a772d914d0b33e7d907d04d50f3eda0e42349`
- words: 872

```python
"""The evidence writer, and an injection test for every disagreement branch of every check."""

from __future__ import annotations

import json
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

from ninth.changes import Change, Kind
from ninth.explore import explore as real_ninth
from twentythird import evidence
from twentythird.embed import Merges, seventh_pair
from twentythird.evidence import (
    Plan,
    RaisingCheck,
    audit,
    check_changes,
    check_read_back,
    check_reach,
    check_readings,
    check_respect,
    check_results,
    check_sameness,
    compare_with_ninth,
    compare_with_plain,
    compare_with_seventh,
    four_term_witness,
    key_text,
    run_tag,
    write_all,
    write_given,
)
from twentythird.explore import Grouped, explore
from twentythird.state import DState, excess_table, raise_term

SMALL = Plan(
    bound=2,
    rounds=4,
    ninth_rounds=4,
    deep_bound=3,
    deep_rounds=4,
    deep_ninth_rounds=3,
    two_term_rounds=5,
    two_term_ninth_rounds=4,
    log_bound=2,
    log_rounds=2,
    reach_bound=2,
    reach_rounds=3,
    same_small=1,
    same_large=3,
    readings_bound=2,
    readings_rounds=4,
    search_terms=3,
    layers_upto=5,
    count_upto=4,
    closed_form_upto=6,
    witness_weight=1,
)


def small() -> Grouped:
    return explore(2, 4)


def test_plan_and_tag() -> None:
    assert Plan().runs() == ((5, 8, 8), (3, 10, 9), (2, 24, 12))
    assert run_tag(3, 4) == "bound3_rounds4"
    assert key_text((2, (0, 1, -1, 0))) == "2:0,1,-1,0"


def test_audit_is_clean() -> None:
    check = audit(3, 5, 5)
    assert check.clean()
    assert set(check.as_dict()) == {f for f in RaisingCheck.__dataclass_fields__}


def test_write_all(tmp_path: Path) -> None:
    summary = write_all(tmp_path, SMALL)
    assert summary["every_check_clean"] is True
    names = {p.name for p in tmp_path.iterdir()}
    assert {"given.json", "summary.json", "counts.csv", "readings.json", "MANIFEST.sha256"} <= names
    assert "results_bound2_rounds4.csv" in names and "reach_bound2_rounds3.csv" in names
    assert "attempts_bound2_rounds2.jsonl" in names
    given = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    assert given["raising_a_on_two_terms"]["the_result_asserting_nothing_here"] is True
    assert given["raising_a_on_two_terms"]["the_twentysecond_result_asserting_nothing"] is False
    assert given["adding_a_term_to_two_states_of_one_result"]["one_result_after"] is False
    assert given["identifying_two_terms_in_two_states_of_one_result"]["one_result_after"] is False
    assert [x["cost_after_adding_a_term"] for x in given["adding_a_term_can_raise_the_cost_by_2k_plus_1"]] == [5, 7, 9]
    assert given["four_terms_single_terms_do_not_find_the_fewest"] is None
    assert given["the_map_back"]["on_a_b_arb_arb"] is None
    assert given["the_map_back"]["on_a_b_arb_bsa"] == "terms a b; asserted nothing"
    runs = summary["runs"]
    assert isinstance(runs, dict)
    for run in runs.values():
        assert all(run["rounds_agreeing_with_unbounded_count"])


def test_given_with_the_four_term_witness(tmp_path: Path) -> None:
    write_given(tmp_path, Plan())
    given = json.loads((tmp_path / "given.json").read_text(encoding="utf-8"))
    w = given["four_terms_single_terms_do_not_find_the_fewest"]
    assert w["assertions"] == 5 and w["fewest"] == 3 and w["sets_that_lower_it"]
    assert four_term_witness(1) is None


# --- injections: each forces one disagreement and proves its branch fires ------------------


def test_round_closed_form_and_search(monkeypatch: pytest.MonkeyPatch) -> None:
    g = explore(3, 4)
    monkeypatch.setattr(evidence, "cost", lambda s: -1)
    monkeypatch.setattr(evidence, "cost_closed", lambda s: -5)
    monkeypatch.setattr(evidence, "search_fewest", lambda s: 99)
    check = RaisingCheck()
    check_results(g, check, search_terms=3)
    assert check.round_not_cost and check.closed_form_mismatch
    assert any(x.startswith("search") for x in check.closed_form_mismatch)
    assert any(x.startswith("closed form") for x in check.closed_form_mismatch)


def test_fewest_and_record(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    monkeypatch.setattr(evidence, "fewest_states", lambda s: [])
    monkeypatch.setattr(evidence, "record", lambda s: (0, 0, 0))
    check = RaisingCheck()
    check_results(g, check)
    assert check.fewest_mismatch and check.record_mismatch


def test_characterization(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    monkeypatch.setattr(evidence, "set_moves_least", lambda n, t: True)
    check = RaisingCheck()
    check_results(g, check)
    assert any(x.startswith("sets") for x in check.characterization_mismatch)
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "single_moves_least", lambda n, t: False)
    monkeypatch.setattr(evidence, "together_free_of_opposites", lambda n, t: False)
    check = RaisingCheck()
    check_results(g, check)
    assert any(x.startswith("single terms") for x in check.characterization_mismatch)
    assert any(x.startswith("two terms") for x in check.characterization_mismatch)


def test_nothing_exchange_counts(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    monkeypatch.setattr(evidence, "sum_profile", lambda s: s)
    monkeypatch.setattr(evidence, "nothing_certificate", lambda s: None)
    monkeypatch.setattr(evidence, "swap", lambda s: s)
    monkeypatch.setattr(evidence, "counts_within", lambda b, r: {})
    monkeypatch.setattr(evidence, "two_term_round_count", lambda r: -1)
    check = RaisingCheck()
    check_results(g, check)
    assert any(x.startswith("sums differ") for x in check.nothing_mismatch)
    assert any(not x.startswith("sums differ") for x in check.nothing_mismatch)
    assert check.exchange_mismatch and check.count_mismatch and check.two_term_mismatch


def test_one_term_bound_skips_the_two_term_form() -> None:
    check = RaisingCheck()
    g = explore(1, 3)
    check_results(g, check)
    compare_with_seventh(g, check)
    check_read_back(g, check)
    assert check.clean()


def test_changes(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    start = DState(0, (), ())
    add = Change(Kind.ADD_TERM, "", 0, 0)
    far = DState.of(2, [(0, 1)])  # cost 3
    outside = DState.of(3, [(0, 1)])  # three terms: not formed within two
    one = DState(1, (0,), (0,))

    def fake(_expl: Any) -> Iterator[tuple[DState, Change, DState, DState]]:
        yield start, add, far, far
        yield start, add, outside, outside
        yield one, add, one, one

    monkeypatch.setattr(evidence, "performed", fake)
    check = RaisingCheck()
    check_changes(g, check)
    kinds = {x.split(":")[0] for x in check.change_mismatch}
    assert kinds == {"from a state asserting the fewest", "outcome not formed", "parity"}


def test_respect(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    monkeypatch.setattr(evidence, "outcome_key", lambda s, c: (s.n, excess_table(s)))
    check = RaisingCheck()
    check_respect(g, check)
    assert check.respect_mismatch


def test_plain_ninth_seventh(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    monkeypatch.setattr(evidence, "plain_cost", lambda s: -1)
    monkeypatch.setattr(
        evidence, "explore_ninth", lambda start, bound, rounds: real_ninth(start, bound, max(rounds - 1, 0))
    )
    a, _ = seventh_pair()
    monkeypatch.setattr(evidence, "seventh_pair", lambda: (a, a))
    monkeypatch.setattr(evidence, "first_pair", lambda: (a, a))
    monkeypatch.setattr(evidence, "seventh_merges", lambda b, r: Merges(1, 1, 1, None, None))
    check = RaisingCheck()
    compare_with_plain(g, check)
    compare_with_ninth(g, 4, check)
    compare_with_seventh(g, check)
    assert check.plain_mismatch and check.ninth_mismatch
    assert set(check.seventh_mismatch) == {"the seventh pair", "the first seed's pair", "no merge of seventh results at round 4"}


def test_read_back_and_reach(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    monkeypatch.setattr(evidence, "read_back_direct", lambda s: None)
    monkeypatch.setattr(evidence, "smallest_none", lambda gr: None)
    monkeypatch.setattr(evidence, "reachable", lambda s, t: True)
    check = RaisingCheck()
    check_read_back(g, check)
    check_reach(g, check)
    assert check.reach_mismatch
    assert "the first result answered none is not a two-term result of round 4" in check.read_back_mismatch
    assert len(check.read_back_mismatch) > 1


def test_sameness(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(evidence, "result_key", lambda s: (s.n, excess_table(s)))
    check = RaisingCheck()
    check_sameness(1, 3, check)
    assert any(x.startswith("joined but not the same") for x in check.sameness_mismatch)
    monkeypatch.undo()
    monkeypatch.setattr(evidence, "steps_h1", lambda s: iter(()))
    check = RaisingCheck()
    check_sameness(1, 3, check)
    assert any(x.startswith("the same but not joined") for x in check.sameness_mismatch)


def test_readings(monkeypatch: pytest.MonkeyPatch) -> None:
    g = small()
    monkeypatch.setattr(evidence, "raise_all", lambda s: raise_term(s, 0) if s.n else s)
    monkeypatch.setattr(evidence, "key_j2", lambda s: (s.n, s.m))
    monkeypatch.setattr(evidence, "cost_j3", lambda s: -1)
    check = RaisingCheck()
    check_readings(2, 3, check, g)
    kinds = {x.split(":")[0] for x in check.readings_mismatch}
    assert kinds == {"C-H2", "C-J2", "C-J3"}

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentythird_explore_orbits.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentythird_explore_orbits.py`
- sha256: `5446950e8db52f92e48a5a03ff1f2ec8370fd8c4d823e90317e9aac19f7d8bd4`
- words: 266

```python
"""The exploration of states grouped into results, and the independent counts (twenty-third seed)."""

from __future__ import annotations

import pytest

from ninth.explore import explore as explore_ninth
from twentythird.cost import cost
from twentythird.explore import explore, group_depths, shortest_sequences
from twentythird.orbits import (
    counts_within,
    layer_counts,
    listing_counts,
    off_diagonal_tables,
    one_term_count,
    tables,
    three_term_counts,
    two_term_count,
    two_term_count_by_points,
    two_term_round_count,
)
from twentythird.state import empty, nothing_key


def test_grouped_exploration() -> None:
    g = explore(3, 5)
    assert g.bound == 3 and g.rounds == 5
    assert all(cost(g.representative(k)) == r for k, r in g.round_of.items())
    keys = g.ordered_keys()
    assert keys[0] == nothing_key(0) and g.round_of[keys[-1]] == 5
    assert all(g.fewest_members(k) for k in keys)
    seq = shortest_sequences(g)
    assert seq[nothing_key(0)] == 1 and all(v >= 1 for v in seq.values())
    ninth = explore_ninth(empty(), 3, 5)
    assert group_depths(ninth.depth) == g.round_of


def test_counts_agree() -> None:
    for t in range(9):
        assert two_term_count(t) == two_term_count_by_points(t)
    assert listing_counts(2, 5) == [two_term_count(t) for t in range(6)]
    assert listing_counts(3, 4) == three_term_counts(4)
    assert [two_term_round_count(r) for r in range(9)] == [1, 1, 3, 6, 13, 24, 39, 58, 81]
    assert [one_term_count(t) for t in range(3)] == [1, 2, 2]
    assert layer_counts(5) == [1, 1, 3, 7, 18, 58]
    g = explore(4, 6)
    got: dict[str, int] = {}
    for k, r in g.round_of.items():
        got[f"{k[0]}/{r - k[0]}"] = got.get(f"{k[0]}/{r - k[0]}", 0) + 1
    assert got == counts_within(4, 6)


def test_tables() -> None:
    assert sum(1 for _ in tables(1, 2)) == 5
    assert all(sum(abs(v) for v in t) == 2 and t[0] == t[3] == 0 for t in off_diagonal_tables(2, 2))
    assert sum(1 for _ in off_diagonal_tables(2, 2)) == 8


def test_count_errors() -> None:
    for f in (one_term_count, two_term_count, two_term_count_by_points, two_term_round_count):
        with pytest.raises(ValueError):
            f(-1)

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentythird_launchers.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentythird_launchers.py`
- sha256: `d64f507cb1315cd5408f993923b1996b5de710cfed3818c8c0b2bd07314340e1`
- words: 391

```python
"""The launcher (`--check`) and the Lean report writer of the twenty-third derivation."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import lean_report_twentythird
import pytest
import run_twentythird
from twentythird import __main__ as cli
from twentythird import leanreport
from twentythird.evidence import Plan
from xry.leanreport import Runner

SMALL = Plan(
    bound=2,
    rounds=3,
    ninth_rounds=3,
    deep_bound=2,
    deep_rounds=2,
    deep_ninth_rounds=2,
    two_term_rounds=3,
    two_term_ninth_rounds=3,
    log_bound=2,
    log_rounds=1,
    reach_bound=2,
    reach_rounds=2,
    same_small=1,
    same_large=2,
    readings_bound=2,
    readings_rounds=2,
    search_terms=2,
    layers_upto=3,
    count_upto=3,
    closed_form_upto=3,
    witness_weight=1,
)


def test_launchers_import() -> None:
    assert getattr(run_twentythird, "main") is cli.main
    assert getattr(lean_report_twentythird, "main") is leanreport.main


def test_write_then_check(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    out = tmp_path / "ev"
    assert cli.main(["--out", str(out)], SMALL) == 0
    assert cli.main(["--out", str(out), "--check"], SMALL) == 0
    (out / "counts.csv").write_text("changed\n", encoding="utf-8")
    assert cli.main(["--out", str(out), "--check"], SMALL) == 1
    assert cli.main(["--out", str(tmp_path / "missing"), "--check"], SMALL) == 1
    assert "missing evidence directory" in capsys.readouterr().out


def test_write_reports_a_disagreement(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "write_all", lambda _out, _plan: {"every_check_clean": False})
    assert cli.main(["--out", str(tmp_path)], SMALL) == 1


def test_default_plan(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    seen: list[Plan] = []

    def fake(_out: Path, plan: Plan) -> dict[str, object]:
        seen.append(plan)
        return {"every_check_clean": True}

    monkeypatch.setattr(cli, "write_all", fake)
    assert cli.main(["--out", str(tmp_path)]) == 0
    assert seen == [Plan()]


GOOD = "'Twentythird.gen3_iff_same3' depends on axioms: [propext, Quot.sound]\n'Twentythird.x' does not depend on any axioms\n"


def runner_for(build: tuple[int, str], axioms: tuple[int, str]) -> Runner:
    def runner(cmd: Sequence[str], _cwd: Path) -> tuple[int, str]:
        return build if "build" in cmd else axioms

    return runner


def test_report_passes(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    lean = tmp_path / "lean"
    lean.mkdir()
    (lean / "A.lean").write_text("theorem t : True := trivial -- no sorry here\n", encoding="utf-8")
    out = tmp_path / "out"
    assert leanreport.main(["--lean", str(lean), "--out", str(out)], runner_for((0, "ok"), (0, GOOD))) == 0
    text = (out / "lean_axioms.txt").read_text(encoding="utf-8")
    assert "axioms allowed: propext, Quot.sound, Classical.choice" in text and "gen3_iff_same3" in text
    assert "lake build Twentythird" in text
    assert (out / "MANIFEST.sha256").is_file()
    assert "passed" in capsys.readouterr().out


@pytest.mark.parametrize(
    ("build", "axioms", "message"),
    [
        ((1, "boom"), (0, GOOD), "lake build failed"),
        ((0, "declaration uses 'sorry'"), (0, GOOD), "uses sorry"),
        ((0, "ok"), (1, "error"), "axiom report failed"),
        ((0, "ok"), (0, "'T.x' depends on axioms: [propext, Fixture.injectedAxiom, Quot.sound]\n"), "other than propext"),
    ],
)
def test_report_refuses(tmp_path: Path, build: tuple[int, str], axioms: tuple[int, str], message: str) -> None:
    with pytest.raises(RuntimeError, match=message):
        leanreport.report(tmp_path, runner_for(build, axioms))


def test_report_refuses_a_sorry_in_the_sources(tmp_path: Path) -> None:
    (tmp_path / "B.lean").write_text("theorem t : True := by sorry\n", encoding="utf-8")
    with pytest.raises(RuntimeError, match="forbidden"):
        leanreport.report(tmp_path, runner_for((0, "ok"), (0, GOOD)))

```

## `atlas/archive/040_genesis_ongoing/tests/test_twentythird_state_cost.py.md`

- original: `atlas/archive/040_genesis_ongoing/tests/test_twentythird_state_cost.py`
- sha256: `aeda691ab4bdc2428a34f8932c0ed5decf3d4df092061c7ea88ddeaeb3346773`
- words: 631

```python
"""Raising, the results, the sums, the cost and the states asserting the fewest (twenty-third seed)."""

from __future__ import annotations

import random

import pytest

from twentythird.cost import (
    cost,
    cost_closed,
    descend,
    fewest,
    fewest_states,
    least_tables,
    lower_bound,
    masks,
    raise_set,
    record,
    search_box,
    search_fewest,
    set_moves_least,
    single_moves_least,
    table_weight,
    together_free_of_opposites,
)
from twentythird.state import (
    DState,
    align,
    around,
    canonical,
    excess_table,
    forget_keys,
    is_nothing,
    normal_table,
    nothing_certificate,
    nothing_key,
    plain_of,
    raise_term,
    raise_terms,
    result_key,
    rewrite,
    same,
    shifted,
    sum_profile,
    swap,
    total_excess,
    two_way,
)

TWO = DState(2, (0,) * 4, (0,) * 4)


def test_raising_moves_the_excess() -> None:
    raised = raise_term(TWO, 0)
    assert raised == DState.of(2, [(0, 1)], [(1, 0)])
    assert excess_table(raised) == (0, 1, -1, 0)
    three = raise_terms(DState(3, (0,) * 9, (0,) * 9), [2, 0, 1])
    assert excess_table(three) == shifted(3, (0,) * 9, [2, 0, 1])
    with pytest.raises(ValueError):
        raise_term(TWO, 2)
    with pytest.raises(ValueError):
        raise_terms(TWO, [1])
    with pytest.raises(ValueError):
        raise_terms(TWO, [-1, 0])


def test_the_same_result() -> None:
    raised = raise_term(TWO, 0)
    assert same(raised, TWO) and result_key(raised) == nothing_key(2)
    assert not same(DState.of(2, [(0, 1)], []), TWO)
    assert not same(TWO, DState(1, (0,), (0,)))
    # arb arb and arb bra: one result
    assert same(DState.of(2, [(0, 1), (0, 1)]), DState.of(2, [(0, 1), (1, 0)]))
    # a rewriting is the same result
    s = DState.of(3, [(0, 1), (2, 2)], [(1, 2)])
    assert same(s, rewrite(s, (2, 0, 1)))
    assert normal_table(0, ()) == ()
    assert forget_keys() > 0
    assert result_key(s) == result_key(rewrite(s, (1, 2, 0)))


def test_align() -> None:
    s = DState.of(2, [(0, 0), (0, 1)])
    t = raise_term(rewrite(s, (1, 0)), 0)
    a = align(t, s)
    assert normal_table(2, excess_table(a)) == normal_table(2, excess_table(s))
    with pytest.raises(ValueError):
        align(DState.of(2, [(0, 1)]), TWO)


def test_plain_of() -> None:
    assert plain_of(2, (1, -2, 0, 0)) == DState.of(2, [(0, 0)], [(0, 1), (0, 1)])
    with pytest.raises(ValueError):
        plain_of(2, (0,))


def test_nothing_certificate() -> None:
    assert nothing_certificate(TWO) is None and is_nothing(raise_term(TWO, 1))
    assert nothing_certificate(DState.of(1, [(0, 0)])) == ("loop", (0,), 1)
    assert nothing_certificate(DState.of(2, [(0, 1)])) == ("two-way", (0, 1), 1)
    three = DState.of(3, [(0, 1)], [(1, 0)])
    assert nothing_certificate(three) == ("around", (0, 1, 2), 1)
    t = excess_table(three)
    assert two_way(3, t, 0, 1) == 0 and around(3, t, 0, 2, 1) == -1
    assert total_excess(three) == 0
    assert sum_profile(three) == sum_profile(raise_term(three, 2))


def test_cost_and_closed_forms() -> None:
    rng = random.Random(3)
    for n in (1, 2, 3):
        for _ in range(60):
            table = tuple(rng.randint(-2, 2) for _ in range(n * n))
            s = plain_of(n, table)
            assert fewest(s) == search_fewest(s)
            assert cost(s) == cost_closed(s)
            assert lower_bound(s) <= cost(s)
    assert cost_closed(DState(4, (0,) * 16, (0,) * 16)) is None
    assert search_fewest(DState(0, (), ())) == 0
    tri = DState.of(3, [(0, 1), (0, 1), (1, 2), (1, 2), (2, 0), (2, 0)], [(1, 0), (2, 1), (0, 2)])
    assert (lower_bound(tri), cost(tri)) == (6, 12)
    assert search_box(2, (0, 3, -1, 0)) == 3


def test_record_and_masks() -> None:
    s = DState.of(2, [(0, 1), (0, 1)])
    assert record(s) == (2, 2, 0)
    assert record(raise_term(swap(s), 1)) == (2, 0, 2)
    assert list(masks(1)) == [] and list(masks(3)) == [1, 2, 3, 4, 5, 6]
    assert raise_set(2, (0,) * 4, 1) == (0, 1, -1, 0)


def test_states_asserting_the_fewest() -> None:
    s = DState.of(2, [(0, 1), (0, 1)])
    tables = least_tables(2, excess_table(s))
    assert tables == [(0, 0, 2, 0), (0, 1, 1, 0), (0, 2, 0, 0)]
    assert {canonical(f) for f in fewest_states(s)} == {canonical(s), canonical(DState.of(2, [(0, 1), (1, 0)]))}
    raised = excess_table(raise_term(TWO, 0))
    assert not set_moves_least(2, raised) and not together_free_of_opposites(2, raised)
    assert descend(2, raised) == (0,) * 4 and table_weight(raised) == 2


def test_single_terms_do_not_suffice_with_four() -> None:
    # 0r1 0r2 1s0 1s3 2s3: raising the set {0, 3} lowers it, no single term does
    w = DState.of(4, [(0, 1), (0, 2)], [(1, 0), (1, 3), (2, 3)])
    t = excess_table(w)
    assert single_moves_least(4, t) and not set_moves_least(4, t)
    assert fewest(w) == 3
    for n in (2, 3):
        rng = random.Random(n)
        for _ in range(40):
            table = tuple(rng.randint(-2, 2) for _ in range(n * n))
            assert single_moves_least(n, table) == set_moves_least(n, table)

```
