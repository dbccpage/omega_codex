# code bundle for atlas/archive/020_symmetric_groups_and_minimal_symbol_systems

Part 1. Unique sources: 6.

## `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/code/reproduce.py.md`

- original: `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/code/reproduce.py`
- sha256: `34637d24dde7bb099ac1382161bee446c1b4dab2e9642dbb70a6c12b89bcb80c`
- words: 38

```python
"""Reproduction entry for WDP Paper 001 finite checks."""

from __future__ import annotations

import json

import sn_mssn_checks


def main() -> int:
    report = sn_mssn_checks.run_reproduction()
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/code/sn_mssn_checks.py.md`

- original: `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/code/sn_mssn_checks.py`
- sha256: `2580dc90a3c22fa19894aa4e17c0a60f68d24946394a5e1f2827abc00b9ff429`
- words: 2068

```python
"""Finite checks for WDP Paper 001.

Each function is the shipped checker for one manuscript statement.
Tests and the reproduction entry call these functions.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from pathlib import Path
import re

PAPER_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = Path(__file__).resolve().parents[6]
_local_ebnf = PAPER_DIR / "code" / "grammar" / "mssn.ebnf"
_canonical_ebnf = (
    REPO_ROOT
    / "omega_engine_education"
    / "documentation"
    / "003_oemssn"
    / "grammar"
    / "mssn.ebnf"
)
EBNF_PATH = _local_ebnf if _local_ebnf.is_file() else _canonical_ebnf
PAPER_PATH = PAPER_DIR / "paper.md"
LEDGER_PATH = PAPER_DIR / "paper_claim_ledger.md"

STATUSES = ("definition", "proved", "negative boundary", "withdrawn")
PROVED_IDS = (
    "WDP-P001-002",
    "WDP-P001-004",
    "WDP-P001-005",
    "WDP-P001-007",
    "WDP-P001-008",
    "WDP-P001-009",
    "WDP-P001-011",
    "WDP-P001-012",
    "WDP-P001-018",
)
WITHDRAWN_NAMES = (
    "univalence_from_two_sided_inverse",
    "automatic_postnikov_tower",
    "selected_chsh_detects_all_contextuality",
    "involution_proves_pentagon",
    "sql_and_lean_prove_bisimulation",
    "fixtures_certify_physical_theory",
)


class DemandHypothesisError(ValueError):
    """Discharged subset or disjoint-birth hypothesis failed."""


class RecoveryHypothesisError(ValueError):
    """Old-image recovery hypothesis failed."""


class ChainHypothesisError(ValueError):
    """Chain-map retraction hypothesis failed."""


@dataclass(frozen=True)
class DemandAccount:
    previous: frozenset[str]
    discharged: frozenset[str]
    born: frozenset[str]
    remaining: frozenset[str]
    nxt: frozenset[str]
    s: int
    d: int
    b: int
    s_next: int


def demand_account(
    previous: set[str] | frozenset[str],
    discharged: set[str] | frozenset[str],
    born: set[str] | frozenset[str],
) -> DemandAccount:
    """Cardinality of W minus D disjoint-union B."""
    prev = frozenset(previous)
    gone = frozenset(discharged)
    births = frozenset(born)
    if not gone <= prev:
        raise DemandHypothesisError("discharged demands are not a subset of the register")
    remaining = prev - gone
    if births & remaining:
        raise DemandHypothesisError("births meet the undischarged register")
    nxt = remaining | births
    return DemandAccount(
        previous=prev,
        discharged=gone,
        born=births,
        remaining=remaining,
        nxt=nxt,
        s=len(prev),
        d=len(gone),
        b=len(births),
        s_next=len(nxt),
    )


def supplied_tag_separates(
    report: dict[str, str], tag: dict[str, int], left: str, right: str
) -> dict[str, object]:
    """A supplied tag separates one pair and the first component recovers the report."""
    refined = {point: (report[point], tag[point]) for point in report}
    return {
        "separated": refined[left] != refined[right],
        "recovered_left": refined[left][0] == report[left],
        "recovered_right": refined[right][0] == report[right],
        "refined": refined,
    }


def _as_map(mapping: dict[str, str]) -> dict[str, str]:
    return dict(mapping)


def old_image_injective(lift: dict[str, str], recover: dict[str, tuple[str, str]]) -> bool:
    """True when the old-image law holds and the lift is injective on its keys."""
    for source, image in lift.items():
        outcome = recover[image]
        if outcome != ("inl", source):
            raise RecoveryHypothesisError("old-image law failed")
    images = list(lift.values())
    return len(images) == len(set(images))


def recovery_counterexamples() -> dict[str, dict[str, object]]:
    """Three finite maps where old-image recovery holds and a stronger claim fails."""
    off_lift = {"a": "a"}
    off_recover = {"a": ("inl", "a"), "extra": ("inl", "a")}
    observation_lift = {"a1": "a1", "a2": "a2"}
    observation_recover = {"a1": ("inl", "a1"), "a2": ("inl", "a2")}
    old_observation = {"a1": "o", "a2": "o"}
    new_observation = {"a1": "o", "a2": "o2"}
    repair_lift = {"a": "a"}
    repair_recover = {"a": ("inl", "a")}
    obstruction = {"a": True}
    return {
        "off_image": {
            "injective": old_image_injective(off_lift, off_recover),
            "rejects_off_image": off_recover["extra"] == ("inr", "NON_DESCENT"),
            "off_image_outcome": off_recover["extra"],
        },
        "observation": {
            "injective": old_image_injective(observation_lift, observation_recover),
            "preserves_observation": all(
                new_observation[observation_lift[source]] == old_observation[source]
                for source in observation_lift
            ),
        },
        "repair": {
            "injective": old_image_injective(repair_lift, repair_recover),
            "obstruction_before": obstruction["a"],
            "obstruction_after": obstruction[repair_lift["a"]],
        },
    }


def indecomposable_words(alphabet: tuple[str, ...], max_length: int = 2) -> tuple[tuple[str, ...], ...]:
    """Words that are not a concatenation of two nonempty words, up to max_length."""
    found: list[tuple[str, ...]] = []
    for length in range(1, max_length + 1):
        for word in product(alphabet, repeat=length):
            if word and not any(
                word[:split] and word[split:] for split in range(1, len(word))
            ):
                found.append(word)
    return tuple(found)


def free_monoids_nonisomorphic(left: tuple[str, ...], right: tuple[str, ...]) -> dict[str, object]:
    """Compare indecomposable counts of two finite alphabets."""
    left_words = indecomposable_words(left)
    right_words = indecomposable_words(right)
    return {
        "left_count": len(left_words),
        "right_count": len(right_words),
        "nonisomorphic": len(left_words) != len(right_words),
        "left_words": left_words,
        "right_words": right_words,
    }


def discrete_categories_inequivalent(left_objects: int, right_objects: int) -> dict[str, object]:
    """Discrete categories are inequivalent exactly when object counts differ."""
    if left_objects < 0 or right_objects < 0:
        raise ValueError("object counts are cardinalities")
    return {
        "left_objects": left_objects,
        "right_objects": right_objects,
        "left_iso_classes": left_objects,
        "right_iso_classes": right_objects,
        "inequivalent": left_objects != right_objects,
    }


def language_restriction(language: frozenset[str], old_alphabet: frozenset[str]) -> frozenset[str]:
    return frozenset(word for word in language if set(word) <= old_alphabet)


def refuse_word(word: str, old_alphabet: frozenset[str]) -> tuple[str, str]:
    if set(word) <= old_alphabet:
        return ("word", word)
    return ("NON_DESCENT", "")


def erase_word(word: str, old_alphabet: frozenset[str]) -> str:
    return "".join(char for char in word if char in old_alphabet)


def three_recovery_contracts() -> dict[str, object]:
    """Language restriction, typed refusal, and erasure disagree on a new letter."""
    old = frozenset("a")
    language = frozenset({"a", "ab"})
    restricted = language_restriction(language, old)
    refused = refuse_word("ab", old)
    erased = erase_word("ab", old)
    old_refused = refuse_word("a", old)
    old_erased = erase_word("a", old)
    return {
        "restricted": tuple(sorted(restricted)),
        "refused_new": refused,
        "erased_new": erased,
        "old_word_refused": old_refused,
        "old_word_erased": old_erased,
        "contracts_differ": refused != ("word", erased),
    }


def encode_collapse(word: str) -> str:
    """a maps to 0 and b maps to 00."""
    table = {"a": "0", "b": "00"}
    return "".join(table[char] for char in word)


def code_collapse_witness() -> dict[str, object]:
    aa = encode_collapse("aa")
    bee = encode_collapse("b")
    return {"aa": aa, "b": bee, "collapsed": aa == bee and aa == "00"}


def edge_directions(inscription: str) -> tuple[tuple[str, str], ...]:
    """Read declared directed-edge syntax into ordered endpoint pairs."""
    edges: list[tuple[str, str]] = []
    for index, mark in enumerate(inscription):
        if mark in {">", "<"}:
            left = inscription[index - 1]
            right = inscription[index + 1]
            if mark == ">":
                edges.append((left, right))
            else:
                edges.append((right, left))
    return tuple(edges)


def component_count(vertices: tuple[str, ...], edges: tuple[tuple[str, str], ...]) -> int:
    """Undirected components. A loop does not join distinct vertices."""
    parent = {vertex: vertex for vertex in vertices}

    def find(vertex: str) -> str:
        while parent[vertex] != vertex:
            parent[vertex] = parent[parent[vertex]]
            vertex = parent[vertex]
        return vertex

    def unite(left: str, right: str) -> None:
        left_root = find(left)
        right_root = find(right)
        if left_root != right_root:
            parent[right_root] = left_root

    for src, tgt in edges:
        if src != tgt:
            unite(src, tgt)
    return len({find(vertex) for vertex in vertices})


def graph_component_report() -> dict[str, object]:
    vertices = ("a", "b")
    empty = component_count(vertices, ())
    loop = component_count(vertices, (("a", "a"),))
    edge = component_count(vertices, (("a", "b"),))
    triangle = component_count(("a", "b", "c"), (("a", "b"), ("b", "c"), ("c", "a")))
    return {
        "empty": empty,
        "loop": loop,
        "edge": edge,
        "triangle": triangle,
        "reduced_empty": empty - 1,
        "reduced_edge": edge - 1,
        "loop_preserves_count": loop == empty,
        "edge_lowers_count": edge == empty - 1,
    }


def edge_boundary(src: int, tgt: int, vertices: int) -> tuple[int, ...]:
    boundary = [0] * vertices
    boundary[src] -= 1
    boundary[tgt] += 1
    return tuple(boundary)


def retraction_recovers_cycle(
    cycle: tuple[int, ...],
    included: tuple[int, ...],
    boundary_of_primitive: tuple[int, ...],
    retracted_included: tuple[int, ...],
    retracted_boundary: tuple[int, ...],
    boundary_of_retracted: tuple[int, ...],
) -> tuple[int, ...]:
    """Return the recovered boundary when section and chain-map laws hold."""
    if included != boundary_of_primitive:
        raise ChainHypothesisError("included cycle is not the claimed boundary")
    if retracted_included != cycle:
        raise ChainHypothesisError("section law failed")
    if retracted_boundary != boundary_of_retracted:
        raise ChainHypothesisError("retraction is not a chain map")
    return boundary_of_retracted


def two_point_obstruction() -> dict[str, object]:
    boundary = edge_boundary(0, 1, 2)
    required = tuple(0 for _ in boundary)
    return {
        "boundary": boundary,
        "required": required,
        "admits_retraction": boundary == required,
    }


def triangle_boundary(coeffs: tuple[int, int, int]) -> tuple[int, int, int]:
    x_ab, y_bc, w_ca = coeffs
    return (-x_ab + w_ca, x_ab - y_bc, y_bc - w_ca)


def triangle_obstruction() -> dict[str, object]:
    cycle = (1, 1, 1)
    cycle_boundary = triangle_boundary(cycle)
    return {
        "cycle": cycle,
        "cycle_boundary": cycle_boundary,
        "face_boundary": cycle,
        "admits_retraction": cycle == (0, 0, 0),
    }


def identity_retraction_recovers() -> tuple[int, ...]:
    cycle = (2, -2)
    return retraction_recovers_cycle(cycle, cycle, cycle, cycle, cycle, cycle)


def fiber_descent(report: dict[str, str], answer: dict[str, str]) -> dict[str, object]:
    """A question descends to the realized report image exactly on constant fibers."""
    constant = all(
        answer[left] == answer[right]
        for left in report
        for right in report
        if report[left] == report[right]
    )
    descended: dict[str, str] = {}
    if constant:
        for point, image in report.items():
            descended[image] = answer[point]
    return {
        "constant_on_fibers": constant,
        "descended": descended if constant else None,
        "image": tuple(sorted(set(report.values()))),
    }


def chsh_missed_orientation() -> dict[str, object]:
    e00, e01, e10, e11 = 1, 1, -1, 1
    selected = e00 + e01 + e10 - e11
    other = e00 + e01 - e10 + e11
    required_product = e00 * e01 * e10 * e11
    assignment_products = {
        (a0 * b0) * (a0 * b1) * (a1 * b0) * (a1 * b1)
        for a0 in (1, -1)
        for a1 in (1, -1)
        for b0 in (1, -1)
        for b1 in (1, -1)
    }
    return {
        "selected": selected,
        "other": other,
        "required_product": required_product,
        "assignment_products": tuple(sorted(assignment_products)),
        "global_assignment_impossible": required_product not in assignment_products,
    }


def _normalize_ebnf(text: str) -> str:
    return re.sub(r"\s+", " ", text.replace("\\|", "|")).strip()


def grammar_productions(ebnf_text: str) -> dict[str, str]:
    productions: dict[str, str] = {}
    for line in ebnf_text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("(*"):
            continue
        match = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.*);\s*$", stripped)
        if match:
            productions[match.group(1)] = _normalize_ebnf(match.group(2))
    return productions


def appendix_inventory(paper_text: str) -> tuple[tuple[str, str, str], ...]:
    rows: list[tuple[str, str, str]] = []
    for line in paper_text.splitlines():
        match = re.match(
            r"^\|\s*\*\*(\d+)\*\*\s*\|\s*`([^`]+)`\s*\|\s*`([^`]*)`\s*\|",
            line,
        )
        if match:
            rows.append((match.group(1), match.group(2), _normalize_ebnf(match.group(3))))
    return tuple(rows)


def grammar_inventory_matches(
    ebnf_text: str | None = None, paper_text: str | None = None
) -> dict[str, object]:
    ebnf_source = EBNF_PATH.read_text(encoding="utf-8") if ebnf_text is None else ebnf_text
    paper_source = PAPER_PATH.read_text(encoding="utf-8") if paper_text is None else paper_text
    productions = grammar_productions(ebnf_source)
    rows = appendix_inventory(paper_source)
    mismatches = []
    for number, name, rhs in rows:
        actual = productions.get(name)
        if actual != rhs:
            mismatches.append({"number": number, "name": name, "appendix": rhs, "grammar": actual})
    return {
        "count": len(rows),
        "names": tuple(name for _, name, _ in rows),
        "matches": len(rows) == 22 and not mismatches and rows[0][1] == "raw_glyphs" and rows[-1][1] == "rewrite_rule",
        "mismatches": tuple(mismatches),
    }


def ledger_rows(ledger_text: str | None = None) -> tuple[tuple[str, str], ...]:
    source = LEDGER_PATH.read_text(encoding="utf-8") if ledger_text is None else ledger_text
    rows = []
    for line in source.splitlines():
        match = re.match(r"^\|\s*(WDP-P001-\d+)\s*\|\s*([^|]+?)\s*\|", line)
        if match:
            rows.append((match.group(1), match.group(2).strip()))
    return tuple(rows)


def ledger_status_report(ledger_text: str | None = None) -> dict[str, object]:
    rows = ledger_rows(ledger_text)
    proved = tuple(row_id for row_id, status in rows if status == "proved")
    return {
        "count": len(rows),
        "statuses_closed": all(status in STATUSES for _, status in rows) and len(rows) == 19,
        "proved": proved,
        "proved_matches_coverage": proved == PROVED_IDS,
        "withdrawn_present": any(status == "withdrawn" for _, status in rows),
    }


def _flat(text: str) -> str:
    return re.sub(r"\s+", " ", text)


def manuscript_boundaries(paper_text: str | None = None) -> dict[str, bool]:
    source = _flat(PAPER_PATH.read_text(encoding="utf-8") if paper_text is None else paper_text)
    return {
        "survivor_not_theorem": "not a universal native survivor sequence" in source
        and "(0,1,1,1,0,1,1)" in source,
        "physics_withdrawn": "withdrawn claims must not re-enter" in source
        and "chiral-superconductor" in source
        and "does not claim a fresh rerun" in source,
        "archive_historical": "source archive" in source and "not competing" in source,
    }


def edge_multiset_witness() -> dict[str, object]:
    forward = edge_directions("a>b>c")
    reversed_walk = edge_directions("c<b<a")
    return {
        "forward": forward,
        "reversed": reversed_walk,
        "same_edge_multiset": sorted(forward) == sorted(reversed_walk),
        "same_traversal": forward == reversed_walk,
    }


def run_reproduction() -> dict[str, object]:
    """Evaluate every proved row and the named negative boundaries."""
    demand = demand_account({"w1", "w2", "w3"}, {"w2"}, {"b1"})
    tag = supplied_tag_separates({"a": "o", "b": "o"}, {"a": 0, "b": 1}, "a", "b")
    injective = old_image_injective({"a": "ua", "b": "ub"}, {"ua": ("inl", "a"), "ub": ("inl", "b")})
    counters = recovery_counterexamples()
    monoids = free_monoids_nonisomorphic(("0", "1"), tuple("0123456789"))
    same_monoids = free_monoids_nonisomorphic(("a", "b"), ("x", "y"))
    categories = discrete_categories_inequivalent(2, 26)
    same_categories = discrete_categories_inequivalent(4, 4)
    contracts = three_recovery_contracts()
    collapse = code_collapse_witness()
    graphs = graph_component_report()
    recovered = identity_retraction_recovers()
    two_point = two_point_obstruction()
    triangle = triangle_obstruction()
    descent = fiber_descent({"x": "y", "x2": "y"}, {"x": "z", "x2": "z"})
    blocked = fiber_descent({"x": "y", "x2": "y"}, {"x": "z", "x2": "z2"})
    chsh = chsh_missed_orientation()
    grammar = grammar_inventory_matches()
    ledger = ledger_status_report()
    bounds = manuscript_boundaries()
    edges = edge_multiset_witness()
    ok = all(
        (
            demand.s_next == demand.s - demand.d + demand.b,
            demand.nxt == frozenset({"w1", "w3", "b1"}),
            tag["separated"] is True and tag["recovered_left"] is True,
            injective is True,
            counters["off_image"]["injective"] is True and counters["off_image"]["rejects_off_image"] is False,
            counters["observation"]["injective"] is True and counters["observation"]["preserves_observation"] is False,
            counters["repair"]["injective"] is True and counters["repair"]["obstruction_after"] is True,
            monoids["nonisomorphic"] is True and same_monoids["nonisomorphic"] is False,
            monoids["left_count"] == 2 and monoids["right_count"] == 10,
            categories["inequivalent"] is True and same_categories["inequivalent"] is False,
            contracts["contracts_differ"] is True,
            collapse["collapsed"] is True,
            graphs["loop_preserves_count"] is True and graphs["edge_lowers_count"] is True,
            graphs["empty"] == 2 and graphs["triangle"] == 1 and graphs["reduced_empty"] == 1,
            recovered == (2, -2),
            two_point["admits_retraction"] is False,
            triangle["admits_retraction"] is False and all(item == 0 for item in triangle["cycle_boundary"]),
            descent["constant_on_fibers"] is True and descent["descended"] == {"y": "z"},
            blocked["constant_on_fibers"] is False and blocked["descended"] is None,
            chsh["selected"] == 0 and chsh["other"] == 4 and chsh["global_assignment_impossible"] is True,
            grammar["matches"] is True,
            ledger["proved_matches_coverage"] is True and ledger["statuses_closed"] is True,
            bounds["survivor_not_theorem"] is True and bounds["physics_withdrawn"] is True,
            edges["same_edge_multiset"] is True and edges["same_traversal"] is False,
        )
    )
    return {
        "ok": ok,
        "demand": {
            "s": demand.s,
            "d": demand.d,
            "b": demand.b,
            "s_next": demand.s_next,
            "next": tuple(sorted(demand.nxt)),
        },
        "tag_separated": tag["separated"],
        "injective": injective,
        "off_image_rejected": counters["off_image"]["rejects_off_image"],
        "observation_preserved": counters["observation"]["preserves_observation"],
        "obstruction_after_identity": counters["repair"]["obstruction_after"],
        "monoid_counts": (monoids["left_count"], monoids["right_count"]),
        "monoids_nonisomorphic": monoids["nonisomorphic"],
        "equal_monoids_nonisomorphic": same_monoids["nonisomorphic"],
        "categories_inequivalent": categories["inequivalent"],
        "equal_categories_inequivalent": same_categories["inequivalent"],
        "contracts_differ": contracts["contracts_differ"],
        "refused_new": contracts["refused_new"],
        "erased_new": contracts["erased_new"],
        "code_collapsed": collapse["collapsed"],
        "components": {
            "empty": graphs["empty"],
            "loop": graphs["loop"],
            "edge": graphs["edge"],
            "triangle": graphs["triangle"],
            "reduced_empty": graphs["reduced_empty"],
        },
        "recovered_cycle": recovered,
        "two_point_boundary": two_point["boundary"],
        "two_point_admits_retraction": two_point["admits_retraction"],
        "triangle_cycle_boundary": triangle["cycle_boundary"],
        "triangle_admits_retraction": triangle["admits_retraction"],
        "descent": descent["descended"],
        "blocked_descent": blocked["descended"],
        "chsh": {
            "selected": chsh["selected"],
            "other": chsh["other"],
            "required_product": chsh["required_product"],
            "assignment_products": chsh["assignment_products"],
        },
        "grammar_names": grammar["names"],
        "grammar_matches": grammar["matches"],
        "proved_ids": ledger["proved"],
        "withdrawn_names": WITHDRAWN_NAMES,
        "survivor_not_theorem": bounds["survivor_not_theorem"],
        "physics_withdrawn": bounds["physics_withdrawn"],
        "edge_multiset_same": edges["same_edge_multiset"],
        "traversal_same": edges["same_traversal"],
    }

```

## `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/code/tests/test_sn_mssn_checks.py.md`

- original: `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/code/tests/test_sn_mssn_checks.py`
- sha256: `45b359367cf14b52ee2a1dab915d7577982a6934d3a37255596d25e0a398acce`
- words: 497

```python
"""Call the shipped Paper 001 checkers. Do not reimplement them."""

from __future__ import annotations

import pytest

import sn_mssn_checks as checks


def test_demand_accounting_on_manuscript_register():
    account = checks.demand_account({"w1", "w2", "w3"}, {"w2"}, {"b1"})
    assert account.nxt == frozenset({"w1", "w3", "b1"})
    assert account.s_next == account.s - account.d + account.b
    assert account.s == 3 and account.d == 1 and account.b == 1


def test_demand_hypotheses_refuse():
    with pytest.raises(checks.DemandHypothesisError):
        checks.demand_account({"w1"}, {"missing"}, set())
    with pytest.raises(checks.DemandHypothesisError):
        checks.demand_account({"w1"}, set(), {"w1"})


def test_supplied_tag_separates_and_recovers_report():
    report = checks.supplied_tag_separates({"a": "o", "b": "o"}, {"a": 0, "b": 1}, "a", "b")
    assert report["separated"] is True
    assert report["recovered_left"] is True
    assert report["recovered_right"] is True


def test_recovery_implies_injectivity_and_three_failures():
    assert checks.old_image_injective(
        {"a": "ua", "b": "ub"}, {"ua": ("inl", "a"), "ub": ("inl", "b")}
    ) is True
    with pytest.raises(checks.RecoveryHypothesisError):
        checks.old_image_injective({"a": "same", "b": "same"}, {"same": ("inl", "a")})
    counters = checks.recovery_counterexamples()
    assert counters["off_image"]["injective"] is True
    assert counters["off_image"]["rejects_off_image"] is False
    assert counters["off_image"]["off_image_outcome"] == ("inl", "a")
    assert counters["observation"]["injective"] is True
    assert counters["observation"]["preserves_observation"] is False
    assert counters["repair"]["injective"] is True
    assert counters["repair"]["obstruction_before"] is True
    assert counters["repair"]["obstruction_after"] is True


def test_free_monoids_and_discrete_categories():
    binary = checks.free_monoids_nonisomorphic(("0", "1"), tuple("0123456789"))
    assert binary["left_count"] == 2
    assert binary["right_count"] == 10
    assert binary["nonisomorphic"] is True
    assert checks.free_monoids_nonisomorphic(("a", "b"), ("x", "y"))["nonisomorphic"] is False
    different = checks.discrete_categories_inequivalent(2, 26)
    assert different["left_iso_classes"] == 2
    assert different["right_iso_classes"] == 26
    assert different["inequivalent"] is True
    assert checks.discrete_categories_inequivalent(4, 4)["inequivalent"] is False


def test_three_contracts_and_code_collapse():
    contracts = checks.three_recovery_contracts()
    assert contracts["restricted"] == ("a",)
    assert contracts["refused_new"] == ("NON_DESCENT", "")
    assert contracts["erased_new"] == "a"
    assert contracts["old_word_refused"] == ("word", "a")
    assert contracts["contracts_differ"] is True
    collapse = checks.code_collapse_witness()
    assert collapse["aa"] == collapse["b"]
    assert collapse["collapsed"] is True


def test_components_homology_and_obstructions():
    graphs = checks.graph_component_report()
    assert graphs["empty"] == 2
    assert graphs["loop"] == 2
    assert graphs["edge"] == 1
    assert graphs["triangle"] == 1
    assert graphs["reduced_empty"] == 1
    assert graphs["loop_preserves_count"] is True
    assert graphs["edge_lowers_count"] is True
    assert checks.identity_retraction_recovers() == (2, -2)
    with pytest.raises(checks.ChainHypothesisError):
        checks.retraction_recovers_cycle((1,), (1,), (0,), (1,), (0,), (0,))
    two_point = checks.two_point_obstruction()
    assert two_point["admits_retraction"] is False
    assert sum(two_point["boundary"]) == 0
    assert any(coeff != 0 for coeff in two_point["boundary"])
    triangle = checks.triangle_obstruction()
    assert all(coeff == 0 for coeff in triangle["cycle_boundary"])
    assert triangle["face_boundary"] == triangle["cycle"]
    assert triangle["admits_retraction"] is False


def test_fiber_descent_chsh_edges_and_grammar():
    descent = checks.fiber_descent({"x": "y", "x2": "y"}, {"x": "z", "x2": "z"})
    assert descent["constant_on_fibers"] is True
    assert descent["descended"] == {"y": "z"}
    blocked = checks.fiber_descent({"x": "y", "x2": "y"}, {"x": "z", "x2": "z2"})
    assert blocked["constant_on_fibers"] is False
    assert blocked["descended"] is None
    chsh = checks.chsh_missed_orientation()
    assert chsh["selected"] == 0
    assert chsh["other"] == 4
    assert chsh["required_product"] == -1
    assert chsh["assignment_products"] == (1,)
    assert chsh["global_assignment_impossible"] is True
    edges = checks.edge_multiset_witness()
    assert edges["same_edge_multiset"] is True
    assert edges["same_traversal"] is False
    grammar = checks.grammar_inventory_matches()
    assert grammar["matches"] is True
    assert grammar["count"] == 22
    assert grammar["names"][0] == "raw_glyphs"
    assert grammar["names"][-1] == "rewrite_rule"
    assert grammar["mismatches"] == ()


def test_ledger_statuses_and_manuscript_boundaries():
    ledger = checks.ledger_status_report()
    assert ledger["count"] == 19
    assert ledger["statuses_closed"] is True
    assert ledger["proved_matches_coverage"] is True
    assert ledger["withdrawn_present"] is True
    bounds = checks.manuscript_boundaries()
    assert bounds["survivor_not_theorem"] is True
    assert bounds["physics_withdrawn"] is True
    assert bounds["archive_historical"] is True


def test_reproduction_entry_covers_proved_rows():
    report = checks.run_reproduction()
    assert report["ok"] is True
    assert report["proved_ids"] == checks.PROVED_IDS
    assert report["demand"]["s_next"] == 3
    assert report["monoids_nonisomorphic"] is True
    assert report["two_point_admits_retraction"] is False
    assert report["triangle_admits_retraction"] is False
    assert report["grammar_matches"] is True
    assert report["survivor_not_theorem"] is True
    assert report["physics_withdrawn"] is True

```

## `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/lean4/lakefile.lean.md`

- original: `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/lean4/lakefile.lean`
- sha256: `1dac0ea7e83266c5f3cddb090127b880c8750380fd57da63fab33dbcdb0e1b4e`
- words: 26

```lean
import Lake
open Lake DSL

package «wdp_paper_001» where
  version := v!"0.1.0"

require «sn_presentation» from "../../../../../../omega_engine_education/documentation/002_oesn/lean4"

@[default_target]
lean_lib «WdpPaper001» where
  srcDir := "."
  roots := #[`Paper001, `SnCarrierDischarge]

```

## `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/lean4/Paper001.lean.md`

- original: `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/lean4/Paper001.lean`
- sha256: `b90693440dd9596e12bdd2eeb424bb4d3709bca64b7e2a560e553432cf36b092`
- words: 3809

```lean
/-!
Finite proofs for WDP Paper 001.
Mathlib-free. Each theorem is one ledger row still marked proved,
or one negative boundary named in the manuscript.
-/

def removeAll (W D : List Nat) : List Nat :=
  D.foldl (fun acc a => acc.erase a) W

theorem removeAll_nil (W : List Nat) : removeAll W [] = W := rfl

theorem removeAll_cons (W : List Nat) (a : Nat) (D : List Nat) :
    removeAll W (a :: D) = removeAll (W.erase a) D := rfl

theorem length_pos_of_mem {a : Nat} {W : List Nat} (h : a ∈ W) : 0 < W.length := by
  cases W with
  | nil => cases h
  | cons _ _ => simp

theorem add_one_le_of_le_sub (n m : Nat) (h : n ≤ m - 1) (hm : 1 ≤ m) : n + 1 ≤ m := by
  have hstep : n + 1 ≤ m - 1 + 1 := Nat.add_le_add_right h 1
  rwa [Nat.sub_add_cancel hm] at hstep

theorem pred_sub_eq (n k : Nat) : (n - 1) - k = n - (k + 1) := by
  calc
    (n - 1) - k = n - (1 + k) := by simpa using (Nat.sub_sub n 1 k)
    _ = n - (k + 1) := by rw [Nat.add_comm]

theorem nodup_subset_length (D W : List Nat) (hD : D.Nodup)
    (hsub : ∀ a, a ∈ D → a ∈ W) : D.length ≤ W.length := by
  induction D generalizing W with
  | nil => simp
  | cons a ds ih =>
    rcases List.nodup_cons.mp hD with ⟨haD, hds⟩
    have ha : a ∈ W := hsub a (by simp)
    have hsub' : ∀ x, x ∈ ds → x ∈ W.erase a := by
      intro x hx
      have hxW : x ∈ W := hsub x (by simp [hx])
      have hne : x ≠ a := by
        intro hxa
        apply haD
        simpa [hxa] using hx
      exact (List.mem_erase_of_ne hne).mpr hxW
    have hlenD := ih (W.erase a) hds hsub'
    have herase : (W.erase a).length = W.length - 1 := by
      rw [List.length_erase]
      simp [ha]
    have hpos : 1 ≤ W.length := by
      have := length_pos_of_mem ha
      omega
    have hle : ds.length ≤ W.length - 1 := by simpa [herase] using hlenD
    have hstep := add_one_le_of_le_sub ds.length W.length hle hpos
    simpa [List.length] using hstep

theorem removeAll_nodup (W D : List Nat) (hW : W.Nodup) : (removeAll W D).Nodup := by
  induction D generalizing W with
  | nil => simpa [removeAll_nil] using hW
  | cons a ds ih =>
    rw [removeAll_cons]
    exact ih (W.erase a) (List.Nodup.erase a hW)

theorem removeAll_length (W D : List Nat) (hW : W.Nodup) (hD : D.Nodup)
    (hsub : ∀ a, a ∈ D → a ∈ W) :
    (removeAll W D).length = W.length - D.length := by
  induction D generalizing W with
  | nil =>
    simp [removeAll_nil]
  | cons a ds ih =>
    rcases List.nodup_cons.mp hD with ⟨haD, hds⟩
    have ha : a ∈ W := hsub a (by simp)
    have hsub' : ∀ x, x ∈ ds → x ∈ W.erase a := by
      intro x hx
      have hxW : x ∈ W := hsub x (by simp [hx])
      have hne : x ≠ a := by
        intro hxa
        apply haD
        simpa [hxa] using hx
      exact (List.mem_erase_of_ne hne).mpr hxW
    have hlen1 : (W.erase a).length = W.length - 1 := by
      rw [List.length_erase]
      simp [ha]
    have hrec := ih (W.erase a) (List.Nodup.erase a hW) hds hsub'
    rw [removeAll_cons, hrec, hlen1, List.length]
    exact pred_sub_eq W.length ds.length

theorem demand_accounting (W D B : List Nat) (hW : W.Nodup) (hD : D.Nodup) (hB : B.Nodup)
    (hsub : ∀ a, a ∈ D → a ∈ W)
    (hdisj : ∀ a, a ∈ removeAll W D → ∀ b, b ∈ B → a ≠ b) :
    ((removeAll W D) ++ B).length = W.length - D.length + B.length ∧
      ((removeAll W D) ++ B).Nodup := by
  refine ⟨?_, ?_⟩
  · rw [List.length_append, removeAll_length W D hW hD hsub]
  · rw [List.nodup_append]
    exact ⟨removeAll_nodup W D hW, hB, hdisj⟩

theorem supplied_tag_separates {A O : Type} (q : A → O) (t : A → Fin 2)
    (a b : A) (ht : t a ≠ t b) :
    (q a, t a) ≠ (q b, t b) ∧ (q a, t a).1 = q a ∧ (q b, t b).1 = q b := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  exact ht (congrArg Prod.snd h)

theorem old_image_injective {A B : Type} (u : A → B) (r : B → Sum A Unit)
    (h : ∀ a, r (u a) = Sum.inl a) {a a' : A} (hu : u a = u a') : a = a' := by
  have h1 := h a
  have h2 := h a'
  rw [hu] at h1
  rw [h1] at h2
  injection h2

theorem off_image_not_implied :
    ∃ (u : Fin 1 → Fin 2) (r : Fin 2 → Sum (Fin 1) Unit),
      (∀ a, r (u a) = Sum.inl a) ∧ ∃ b : Fin 2, (∀ a, u a ≠ b) ∧ r b ≠ Sum.inr () := by
  let u : Fin 1 → Fin 2 := fun _ => ⟨0, by decide⟩
  let r : Fin 2 → Sum (Fin 1) Unit := fun _ => Sum.inl ⟨0, by decide⟩
  refine ⟨u, r, ?_, ⟨⟨1, by decide⟩, ?_, ?_⟩⟩
  · intro a
    have ha : a = ⟨0, by decide⟩ := by
      apply Fin.ext
      have := a.isLt
      omega
    simp [u, r, ha]
  · intro a hneq
    have hval := congrArg Fin.val hneq
    simp [u] at hval
  · simp [r]

theorem observation_not_implied :
    ∃ (u : Fin 2 → Fin 2) (r : Fin 2 → Sum (Fin 2) Unit) (q q' : Fin 2 → Nat),
      (∀ a, r (u a) = Sum.inl a) ∧ ¬ (∀ a, q' (u a) = q a) := by
  refine ⟨id, fun a => Sum.inl a, fun _ => 0, fun a => a.val, ?_, ?_⟩
  · intro a
    rfl
  · intro h
    have := h ⟨1, by decide⟩
    simp at this

theorem repair_not_implied :
    ∃ (u : Fin 1 → Fin 1) (r : Fin 1 → Sum (Fin 1) Unit) (obstruction : Fin 1 → Bool),
      (∀ a, r (u a) = Sum.inl a) ∧
        obstruction ⟨0, by decide⟩ = true ∧
        obstruction (u ⟨0, by decide⟩) = true := by
  refine ⟨id, fun a => Sum.inl a, fun _ => true, ?_, rfl, rfl⟩
  intro a
  rfl

def Indecomposable {α : Type} (w : List α) : Prop :=
  w ≠ [] ∧ ∀ x y : List α, x ≠ [] → y ≠ [] → x ++ y ≠ w

theorem indecomposable_singleton {α : Type} (a : α) : Indecomposable [a] := by
  refine ⟨by simp, ?_⟩
  intro x y hx hy happ
  have hlen := congrArg List.length happ
  rw [List.length_append, List.length_singleton] at hlen
  cases x with
  | nil => exact hx rfl
  | cons _ xt =>
    cases y with
    | nil => exact hy rfl
    | cons _ _ =>
      simp [List.length] at hlen
      omega

theorem not_indecomposable_long {α : Type} {w : List α} (hw : 2 ≤ w.length) :
    ¬ Indecomposable w := by
  intro h
  match w with
  | [] => simp at hw
  | a :: t =>
    have ht : t ≠ [] := by
      intro ht
      simp [ht, List.length] at hw
    exact h.2 [a] t (by simp) ht (by simp)

theorem indecomposable_iff {α : Type} (w : List α) :
    Indecomposable w ↔ ∃ a, w = [a] := by
  constructor
  · intro h
    match w with
    | [] => exact absurd rfl h.1
    | a :: t =>
      match t with
      | [] => exact ⟨a, rfl⟩
      | b :: t =>
        exfalso
        have hwlen : 2 ≤ (a :: b :: t).length := by
          change 2 ≤ t.length + 1 + 1
          omega
        exact not_indecomposable_long hwlen h
  · rintro ⟨a, rfl⟩
    exact indecomposable_singleton a

structure MonoidIso (α β : Type) where
  toFun : List α → List β
  invFun : List β → List α
  map_nil : toFun [] = []
  map_append : ∀ x y, toFun (x ++ y) = toFun x ++ toFun y
  inv_nil : invFun [] = []
  inv_append : ∀ x y, invFun (x ++ y) = invFun x ++ invFun y
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

def MonoidIso.symm {α β : Type} (e : MonoidIso α β) : MonoidIso β α where
  toFun := e.invFun
  invFun := e.toFun
  map_nil := e.inv_nil
  map_append := e.inv_append
  inv_nil := e.map_nil
  inv_append := e.map_append
  left_inv := e.right_inv
  right_inv := e.left_inv

theorem iso_preserves_indecomp {α β : Type} (e : MonoidIso α β) {w : List α}
    (h : Indecomposable w) : Indecomposable (e.toFun w) := by
  refine ⟨?_, ?_⟩
  · intro hnil
    have := congrArg e.invFun hnil
    rw [e.left_inv, e.inv_nil] at this
    exact h.1 this
  · intro x y hx hy happ
    have hxy := congrArg e.invFun happ
    rw [e.inv_append, e.left_inv] at hxy
    have hx' : e.invFun x ≠ [] := by
      intro hz
      have := congrArg e.toFun hz
      rw [e.right_inv, e.map_nil] at this
      exact hx this
    have hy' : e.invFun y ≠ [] := by
      intro hz
      have := congrArg e.toFun hz
      rw [e.right_inv, e.map_nil] at this
      exact hy this
    exact h.2 _ _ hx' hy' hxy

theorem iso_letters {α β : Type} (e : MonoidIso α β) (a : α) :
    ∃ b : β, e.toFun [a] = [b] := by
  have h := iso_preserves_indecomp e (indecomposable_singleton a)
  rcases (indecomposable_iff _).mp h with ⟨b, hb⟩
  exact ⟨b, hb⟩

theorem singleton_inj {α : Type} {a b : α} (h : [a] = [b]) : a = b := by
  injection h

def punch {m : Nat} (k x : Fin (m + 1)) (hne : x ≠ k) : Fin m :=
  if h : x.val < k.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne' : x.val ≠ k.val := by
        intro hv
        exact hne (Fin.ext hv)
      have hxlt : x.val < m + 1 := x.isLt
      omega⟩

theorem punch_injective {m : Nat} (k x y : Fin (m + 1)) (hx : x ≠ k) (hy : y ≠ k)
    (h : punch k x hx = punch k y hy) : x = y := by
  by_cases hxlt : x.val < k.val <;> by_cases hylt : y.val < k.val
  · have hval := congrArg Fin.val h
    simp [punch, hxlt, hylt] at hval
    exact Fin.ext hval
  · have hval := congrArg Fin.val h
    simp [punch, hxlt, hylt] at hval
    have hne' : y.val ≠ k.val := by
      intro hv
      exact hy (Fin.ext hv)
    omega
  · have hval := congrArg Fin.val h
    simp [punch, hxlt, hylt] at hval
    have hne' : x.val ≠ k.val := by
      intro hv
      exact hx (Fin.ext hv)
    omega
  · have hval := congrArg Fin.val h
    simp [punch, hxlt, hylt] at hval
    have hne' : x.val ≠ k.val := by
      intro hv
      exact hx (Fin.ext hv)
    have hney : y.val ≠ k.val := by
      intro hv
      exact hy (Fin.ext hv)
    have : x.val = y.val := by omega
    exact Fin.ext this

theorem no_inj_fin_succ (n : Nat) :
    ¬ ∃ f : Fin (n + 1) → Fin n, ∀ x y, f x = f y → x = y := by
  induction n with
  | zero =>
    intro ⟨f, _⟩
    exact Fin.elim0 (f ⟨0, by omega⟩)
  | succ n ih =>
    intro ⟨f, hf⟩
    let last : Fin (n + 2) := ⟨n + 1, by omega⟩
    let k : Fin (n + 1) := f last
    let f' : Fin (n + 1) → Fin n := fun i =>
      punch k (f ⟨i.val, by omega⟩) (by
        intro h
        have heq := hf ⟨i.val, by omega⟩ last h
        have hval := congrArg Fin.val heq
        simp [last] at hval
        omega)
    have hf' : ∀ x y, f' x = f' y → x = y := by
      intro x y hxy
      have hxk : f ⟨x.val, by omega⟩ ≠ k := by
        intro h
        have heq := hf ⟨x.val, by omega⟩ last h
        have hval := congrArg Fin.val heq
        simp [last] at hval
        omega
      have hyk : f ⟨y.val, by omega⟩ ≠ k := by
        intro h
        have heq := hf ⟨y.val, by omega⟩ last h
        have hval := congrArg Fin.val heq
        simp [last] at hval
        omega
      have hpunch := punch_injective k (f ⟨x.val, by omega⟩) (f ⟨y.val, by omega⟩) hxk hyk hxy
      have heq := hf ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ hpunch
      have hvals : x.val = y.val := by
        have := congrArg Fin.val heq
        simpa using this
      exact Fin.ext hvals
    exact ih ⟨f', hf'⟩

theorem inj_fin_le {n m : Nat} (f : Fin n → Fin m)
    (hf : ∀ x y, f x = f y → x = y) : n ≤ m := by
  if h : n ≤ m then
    exact h
  else
    have hlt : m < n := by omega
    let incl : Fin (m + 1) → Fin n := fun i => ⟨i.val, by omega⟩
    have hcomp : ∀ x y, f (incl x) = f (incl y) → x = y := by
      intro x y hxy
      have heq := hf (incl x) (incl y) hxy
      have hvals : x.val = y.val := by
        have := congrArg Fin.val heq
        simpa [incl] using this
      exact Fin.ext hvals
    exact False.elim (no_inj_fin_succ m ⟨fun x => f (incl x), hcomp⟩)

theorem fin_card_eq {n m : Nat} (f : Fin n → Fin m) (g : Fin m → Fin n)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : n = m := by
  have hinj : ∀ x y, f x = f y → x = y := by
    intro x y h
    have := congrArg g h
    simpa [hgf x, hgf y] using this
  have hinj' : ∀ x y, g x = g y → x = y := by
    intro x y h
    have := congrArg f h
    simpa [hfg x, hfg y] using this
  have h1 := inj_fin_le f hinj
  have h2 := inj_fin_le g hinj'
  omega

theorem no_free_monoid_iso {n m : Nat} (h : n ≠ m) : MonoidIso (Fin n) (Fin m) → False := by
  intro e
  let f : Fin n → Fin m := fun a => (iso_letters e a).choose
  have hf : ∀ a, e.toFun [a] = [f a] := fun a => (iso_letters e a).choose_spec
  let g : Fin m → Fin n := fun b => (iso_letters e.symm b).choose
  have hg : ∀ b, e.invFun [b] = [g b] := fun b => (iso_letters e.symm b).choose_spec
  have hgf : ∀ a, g (f a) = a := by
    intro a
    have h1 : e.invFun (e.toFun [a]) = e.invFun [f a] := congrArg e.invFun (hf a)
    rw [e.left_inv] at h1
    rw [hg (f a)] at h1
    exact (singleton_inj h1).symm
  have hfg : ∀ b, f (g b) = b := by
    intro b
    have h1 : e.toFun (e.invFun [b]) = e.toFun [g b] := congrArg e.toFun (hg b)
    rw [e.right_inv] at h1
    rw [hf (g b)] at h1
    exact (singleton_inj h1).symm
  exact h (fin_card_eq f g hgf hfg)

structure DiscreteEquiv (n m : Nat) where
  toObj : Fin n → Fin m
  invObj : Fin m → Fin n
  left_inv : ∀ x, invObj (toObj x) = x
  right_inv : ∀ y, toObj (invObj y) = y

theorem no_discrete_equivalence {n m : Nat} (h : n ≠ m) : DiscreteEquiv n m → False := by
  intro e
  exact h (fin_card_eq e.toObj e.invObj e.left_inv e.right_inv)

theorem discrete_two_and_twenty_six_inequivalent : DiscreteEquiv 2 26 → False :=
  no_discrete_equivalence (by decide)

inductive ToyWord where
  | old
  | fresh
  deriving DecidableEq, Repr

def restrictSet (M : List ToyWord) : List ToyWord :=
  M.filter fun w => w == ToyWord.old

def refuseWord (w : List ToyWord) : Option (List ToyWord) :=
  if w.all (fun a => a == ToyWord.old) then some w else none

def eraseWord (w : List ToyWord) : List ToyWord :=
  w.filter fun a => a == ToyWord.old

theorem set_retraction_on_old_word :
    restrictSet [ToyWord.old] = [ToyWord.old] := by
  decide

theorem three_contracts_differ_on_a_new_letter :
    refuseWord [ToyWord.old, ToyWord.fresh] = none ∧
      eraseWord [ToyWord.old, ToyWord.fresh] = [ToyWord.old] ∧
      restrictSet [ToyWord.old, ToyWord.fresh] = [ToyWord.old] ∧
      refuseWord [ToyWord.old] = some [ToyWord.old] ∧
      eraseWord [ToyWord.old] = [ToyWord.old] := by
  decide

def joinsDistinct (edges : List (Fin 2 × Fin 2)) : Bool :=
  edges.any fun e => e.1 != e.2

def componentsOnTwo (edges : List (Fin 2 × Fin 2)) : Nat :=
  if joinsDistinct edges then 1 else 2

theorem empty_graph_two_components : componentsOnTwo [] = 2 := by
  decide

theorem loop_does_not_lower_component_count :
    componentsOnTwo [(⟨0, by decide⟩, ⟨0, by decide⟩)] = 2 := by
  decide

theorem connecting_edge_lowers_component_count :
    componentsOnTwo [(⟨0, by decide⟩, ⟨1, by decide⟩)] = 1 := by
  decide

theorem reduced_h0_of_nonempty (c : Nat) (hc : 0 < c) : c - 1 + 1 = c :=
  Nat.sub_add_cancel hc

theorem two_point_reduced_h0 : 2 - 1 = 1 := rfl

theorem list_any_false {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ a, a ∈ l → p a = false) : l.any p = false := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.any_cons]
    rw [h a (by simp)]
    exact ih (fun a' ha' => h a' (List.mem_cons_of_mem a ha'))

theorem loops_do_not_lower (edges : List (Fin 2 × Fin 2))
    (h : ∀ e, e ∈ edges → e.1 = e.2) : componentsOnTwo edges = 2 := by
  unfold componentsOnTwo joinsDistinct
  have hany : edges.any (fun e => e.1 != e.2) = false :=
    list_any_false (fun e => e.1 != e.2) edges fun e he => by
      have heq : e.1 = e.2 := h e he
      rw [heq]
      simp [bne]
  simp [hany]

structure ChainRetraction (Cnext Cj Dnext Dj : Type) where
  boundaryC : Cnext → Cj
  boundaryD : Dnext → Dj
  embed : Cj → Dj
  retract : Dj → Cj
  retractUp : Dnext → Cnext
  sectionLaw : ∀ c, retract (embed c) = c
  retractChain : ∀ d, retract (boundaryD d) = boundaryC (retractUp d)

theorem homology_kernel_trivial {Cnext Cj Dnext Dj : Type}
    (X : ChainRetraction Cnext Cj Dnext Dj) (z : Cj) (b : Dnext)
    (hkilled : X.embed z = X.boundaryD b) :
    z = X.boundaryC (X.retractUp b) := by
  rw [← X.sectionLaw z, hkilled, X.retractChain]

theorem homology_injective_of_chain_retraction {Cnext Cj Cprev Dnext Dj : Type}
    (X : ChainRetraction Cnext Cj Dnext Dj) (cycleBoundary : Cj → Cprev) (zeroPrev : Cprev)
    (z : Cj) (b : Dnext) (hz : cycleBoundary z = zeroPrev)
    (hkilled : X.embed z = X.boundaryD b) :
    z = X.boundaryC (X.retractUp b) ∧ cycleBoundary z = zeroPrev :=
  ⟨homology_kernel_trivial X z b hkilled, hz⟩

def twoPointBoundary (k : Int) : Int × Int := (-k, k)

theorem two_point_retraction_impossible (r0 : Int × Int → Int × Int)
    (hfix : r0 (-1, 1) = (-1, 1)) (hchain : r0 (-1, 1) = (0, 0)) : False := by
  have h : (-1, 1) = ((0, 0) : Int × Int) := by rw [← hfix, hchain]
  have h1 := congrArg Prod.fst h
  omega

def triangleBoundary (x y w : Int) : Int × Int × Int := (-x + w, x - y, y - w)

theorem triangle_cycle_is_cycle : triangleBoundary 1 1 1 = (0, 0, 0) := by
  decide

theorem triangle_cycle_nonzero : ((1, 1, 1) : Int × Int × Int) ≠ (0, 0, 0) := by
  decide

theorem triangle_retraction_impossible {C2 : Type} (boundaryC : C2 → Int × Int × Int)
    (r1 : Int × Int × Int → Int × Int × Int) (r2 : Int → C2)
    (hsec : r1 (1, 1, 1) = (1, 1, 1))
    (hchain : r1 (1, 1, 1) = boundaryC (r2 1))
    (hzero : boundaryC (r2 1) = (0, 0, 0)) : False := by
  have h : ((1, 1, 1) : Int × Int × Int) = (0, 0, 0) := by
    rw [← hsec, hchain, hzero]
  exact triangle_cycle_nonzero h

def encodeCollapse (w : List Bool) : List Bool :=
  w.flatMap fun bit => if bit then [false, false] else [false]

theorem code_collapses_aa_and_b :
    encodeCollapse [false, false] = [false, false] ∧
      encodeCollapse [true] = [false, false] := by
  decide

def chshSelected (e00 e01 e10 e11 : Int) : Int := e00 + e01 + e10 - e11

def chshOther (e00 e01 e10 e11 : Int) : Int := e00 + e01 - e10 + e11

def assignProduct (a0 a1 b0 b1 : Int) : Int :=
  (a0 * b0) * (a0 * b1) * (a1 * b0) * (a1 * b1)

def pmSign (b : Bool) : Int := if b then 1 else -1

def allAssignments (check : Bool → Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun a0 =>
    [false, true].all fun a1 =>
      [false, true].all fun b0 =>
        [false, true].all fun b1 => check a0 a1 b0 b1

theorem chsh_missed_orientation :
    chshSelected 1 1 (-1) 1 = 0 ∧
      chshOther 1 1 (-1) 1 = 4 ∧
      (1 * 1 * (-1) * 1 : Int) = -1 ∧
      allAssignments (fun a0 a1 b0 b1 =>
        assignProduct (pmSign a0) (pmSign a1) (pmSign b0) (pmSign b1) == 1) = true := by
  decide

theorem exists_descent_of_constant {X Y Z : Type} (q : X → Y) (f : X → Z)
    (h : ∀ x x', q x = q x' → f x = f x') :
    ∃ g : { y : Y // ∃ x, q x = y } → Z, ∀ x, g ⟨q x, ⟨x, rfl⟩⟩ = f x := by
  refine ⟨fun ys => f (Classical.choose ys.2), ?_⟩
  intro x
  apply h
  have hspec :=
    Classical.choose_spec (show ∃ x', q x' = q x from ⟨x, rfl⟩)
  have hsamespec :
      Classical.choose (show ∃ x', q x' = q x from ⟨x, rfl⟩) =
        Classical.choose (⟨q x, ⟨x, rfl⟩⟩ : { y : Y // ∃ x', q x' = y }).2 := by
    rfl
  simpa [hsamespec] using hspec

theorem descent_unique {X Y Z : Type} (q : X → Y) (f : X → Z)
    (g₁ g₂ : { y : Y // ∃ x, q x = y } → Z)
    (h₁ : ∀ x, g₁ ⟨q x, ⟨x, rfl⟩⟩ = f x)
    (h₂ : ∀ x, g₂ ⟨q x, ⟨x, rfl⟩⟩ = f x)
    (y : { y : Y // ∃ x, q x = y }) : g₁ y = g₂ y := by
  rcases y with ⟨y, hy⟩
  rcases hy with ⟨x, hx⟩
  cases hx
  rw [h₁ x, h₂ x]

```

## `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/lean4/SnCarrierDischarge.lean.md`

- original: `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/lean4/SnCarrierDischarge.lean`
- sha256: `875af3a5f890dcfb651d88436bfe5a8fa3af72daf42dcc8cb77a8fbc0e73ce8d`
- words: 204

```lean
import SnCarrier
import SnSyntax

/-!
Compiled discharge of the two SnCarrier defects recorded as WDP-P001-019.
The theorems import the education module and witness the unconstrained-input failure.
-/

open SnPresentation
open SnCarrier

/-- Unconstrained section lift accepting raw presentation terms, matching the pre-repair interface. -/
def unconstrainedSectionLift (stage : Nat) (p : SnPresentation) : SnPresentation :=
  match p with
  | .ground _ =>
    .lift ⟨stage, .glyphs []⟩
  | .supplied s =>
    .lift ⟨stage, .glyphs [s.mark]⟩
  | .relation (.pair p) =>
    .lift ⟨stage, .glyphs [p.first, p.second]⟩
  | .relation (.cut c) =>
    .lift ⟨stage, .arrow c.src c.tgt⟩
  | .relation (.simplex s) =>
    .lift ⟨stage, .pair s.v0 s.v1⟩
  | _ =>
    .lift ⟨stage, .glyphs []⟩

theorem refusal_token_round_trip_changes_input :
    retractionDownMap 0 (unconstrainedSectionLift 0 (.nonDescent ⟨()⟩)) =
      RetractOutcome.accepted (.ground ⟨()⟩) := by
  rfl

theorem refusal_token_not_recovered :
    retractionDownMap 0 (unconstrainedSectionLift 0 (.nonDescent ⟨()⟩)) ≠
      RetractOutcome.accepted (.nonDescent ⟨()⟩) := by
  rw [refusal_token_round_trip_changes_input]
  intro h
  injection h with hpayload
  injection hpayload

/-- The historical unconstrained carrier with an open higher constructor. -/
inductive UnrepairedCarrier : Nat → Type where
  | stage0 : Empty → UnrepairedCarrier 0
  | higher : (n : Nat) → Nat → UnrepairedCarrier n

theorem carrier_card_table_disagrees_with_higher :
    carrierCard 0 = 0 ∧ Nonempty (UnrepairedCarrier 0) :=
  ⟨rfl, ⟨UnrepairedCarrier.higher 0 0⟩⟩

```
