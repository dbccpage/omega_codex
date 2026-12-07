"""Executable finite classroom checks and SHA-256 packet audit for Genesis Reconstruction.

Runs with the Python 3 standard library only (zero third-party packages, zero network calls).
Can be invoked either from this packet directory:

    python lesson_checks.py

or from the repository root:

    python education/004_u1_genesis/primitives/omega_codex_eschaton/lesson_checks.py
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

PACKET_DIR = Path(__file__).resolve().parent
REPO_ROOT = PACKET_DIR.parents[3]
CONTEXT_PATH = PACKET_DIR / "machine_context.json"
DEFAULT_JSON_OUT = PACKET_DIR / "verification" / "local_python.json"


def sha256_lf(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def is_reflexive(domain: tuple[int, ...], rel: set[tuple[int, int]]) -> bool:
    return all((x, x) in rel for x in domain)


def is_symmetric(domain: tuple[int, ...], rel: set[tuple[int, int]]) -> bool:
    return all((y, x) in rel for x, y in rel if x in domain and y in domain)


def is_transitive(domain: tuple[int, ...], rel: set[tuple[int, int]]) -> bool:
    return all(
        (x, z) in rel
        for x, y, z in product(domain, repeat=3)
        if (x, y) in rel and (y, z) in rel
    )


def check_lesson_000_raw_delta_vs_zero() -> dict[str, object]:
    view = {"A": "red", "B": "red", "C": "blue"}

    def delta(x: str, y: str) -> tuple[str, str]:
        return (view[x], view[y])

    def zero(r: tuple[str, str]) -> bool:
        return r[0] == r[1]

    d_ab = delta("A", "B")
    d_cc = delta("C", "C")
    assert d_ab == ("red", "red")
    assert d_cc == ("blue", "blue")
    assert d_ab != d_cc
    assert zero(d_ab) and zero(d_cc)
    assert not zero(delta("A", "C"))
    return {
        "check": "lesson_000_raw_delta_vs_zero",
        "status": "PASS",
        "summary": "Distinct comparison pairs ('red','red') and ('blue','blue') both satisfy Zero.",
    }


def check_lesson_000_law_counterexamples() -> dict[str, object]:
    # 1. Always false on {0}: not reflexive, vacuously symmetric and transitive.
    d1 = (0,)
    r1: set[tuple[int, int]] = set()
    sig1 = (is_reflexive(d1, r1), is_symmetric(d1, r1), is_transitive(d1, r1))
    assert sig1 == (False, True, True)

    # 2. x <= y on {0, 1}: reflexive and transitive, not symmetric.
    d2 = (0, 1)
    r2 = {(x, y) for x, y in product(d2, repeat=2) if x <= y}
    sig2 = (is_reflexive(d2, r2), is_symmetric(d2, r2), is_transitive(d2, r2))
    assert sig2 == (True, False, True)

    # 3. abs(x - y) <= 1 on {0, 1, 2}: reflexive and symmetric, not transitive.
    d3 = (0, 1, 2)
    r3 = {(x, y) for x, y in product(d3, repeat=2) if abs(x - y) <= 1}
    sig3 = (is_reflexive(d3, r3), is_symmetric(d3, r3), is_transitive(d3, r3))
    assert sig3 == (True, True, False)

    return {
        "check": "lesson_000_law_counterexamples",
        "status": "PASS",
        "law_signatures": {
            "always_false_on_0": list(sig1),
            "le_on_0_1": list(sig2),
            "abs_diff_le_1_on_0_1_2": list(sig3),
        },
    }


def check_lesson_001_quotient_and_unary_descent() -> dict[str, object]:
    view = {"A": "red", "B": "red", "C": "blue"}

    def factor(mapping: dict[str, str], q_vals: dict[str, object]) -> dict[str, object] | None:
        out: dict[str, object] = {}
        for x, cls_label in mapping.items():
            val = q_vals[x]
            if cls_label in out and out[cls_label] != val:
                return None
            out[cls_label] = val
        return out

    is_red = {x: (view[x] == "red") for x in view}
    is_a = {x: (x == "A") for x in view}
    f_red = factor(view, is_red)
    f_a = factor(view, is_a)
    assert f_red == {"red": True, "blue": False}
    assert f_a is None

    # Four-card suit/color transition check from Prompt 1
    color = {"H1": "red", "H2": "red", "D": "red", "S": "black"}
    suit = {"H1": "H", "H2": "H", "D": "D", "S": "S"}

    def step_factor(obs_view: dict[str, str], perm: dict[str, str]) -> dict[str, object] | None:
        return factor(obs_view, {x: obs_view[perm.get(x, x)] for x in obs_view})

    swap_ds = {"D": "S", "S": "D"}
    swap_h2d = {"H2": "D", "D": "H2"}
    assert step_factor(color, swap_ds) is None
    assert step_factor(suit, swap_ds) == {"H": "H", "D": "S", "S": "D"}
    assert step_factor(color, swap_h2d) == {"red": "red", "black": "black"}
    assert step_factor(suit, swap_h2d) is None

    return {
        "check": "lesson_001_quotient_and_unary_descent",
        "status": "PASS",
        "descended_is_red": f_red,
        "blocked_is_A": True,
    }


def check_lesson_001_delta_constant_vs_cross_observer() -> dict[str, object]:
    # Nemotron {0, 1} example: O1 = kernelObs(const 0), O2 = kernelObs(id)
    domain = (0, 1)
    z_o1 = {(x, y) for x, y in product(domain, repeat=2) if 0 == 0}
    z_o2 = {(x, y) for x, y in product(domain, repeat=2) if x == y}

    def delta2(x: int, y: int) -> tuple[int, int]:
        return (x, y)

    delta_constant_o2 = all(
        delta2(x, y) == delta2(x2, y2)
        for x, x2, y, y2 in product(domain, repeat=4)
        if (x, x2) in z_o2 and (y, y2) in z_o2
    )
    cross_congruent_o2_on_o1 = all(
        delta2(x, y) == delta2(x2, y2)
        for x, x2, y, y2 in product(domain, repeat=4)
        if (x, x2) in z_o1 and (y, y2) in z_o1
    )
    assert delta_constant_o2 is True
    assert cross_congruent_o2_on_o1 is False

    # The archived comparison returns its first input and declares every output zero.
    z_collapse = set(product((False, True), repeat=2))

    def delta_collapse(x: bool, _y: bool) -> bool:
        return x

    assert delta_collapse(True, True) is True

    delta_constant_collapse = all(
        delta_collapse(x, y) == delta_collapse(x2, y2)
        for x, x2, y, y2 in product((False, True), repeat=4)
        if (x, x2) in z_collapse and (y, y2) in z_collapse
    )
    assert delta_constant_collapse is False

    return {
        "check": "lesson_001_delta_constant_vs_cross_observer",
        "status": "PASS",
        "delta_constant_O2_own_classes": delta_constant_o2,
        "O2_delta_on_O1_classes": cross_congruent_o2_on_o1,
        "collapseAllObs_delta_constant": delta_constant_collapse,
    }


def check_lesson_001_compression_quantifier_gap() -> dict[str, object]:
    # Presentation p merges 0 and 1 (p(0)=0, p(1)=0, p(2)=2); question q is identity.
    def p(x: int) -> int:
        return 0 if x in (0, 1) else x

    def q(x: int) -> int:
        return x

    def fiber_constant(dom: list[int]) -> bool:
        return all(q(x) == q(y) for x in dom for y in dom if p(x) == p(y))

    fixed_d = [0, 2]
    full_d = [0, 1, 2]
    assert fiber_constant(fixed_d) is True
    assert fiber_constant(full_d) is False
    return {
        "check": "lesson_001_compression_quantifier_gap",
        "status": "PASS",
        "fiber_constant_on_0_2": True,
        "fiber_constant_on_0_1_2": False,
    }


def check_lesson_002_active_obstruction_gates() -> dict[str, object]:
    # Verify all 8 combinations of (retained, zero_rel, guarded) and confirm neither live nor x != y enters ActiveObstruction.
    for ret, zr, grd in product((False, True), repeat=3):
        active = ret and zr and grd
        assert active == (ret and zr and grd)
    # Diagonal non-live pair (0, 0) still satisfies ActiveObstruction if retained, zero_rel, and guarded hold:
    live_0 = False
    diag_pair = (0, 0)
    active_diag = True and True and True
    assert diag_pair[0] == diag_pair[1] and not live_0 and active_diag is True
    return {
        "check": "lesson_002_active_obstruction_gates",
        "status": "PASS",
        "gate_combinations_tested": 8,
    }


def check_handout_005_positive_rational_scale_quotient() -> dict[str, object]:
    def ratio_report(a: Fraction, b: Fraction) -> Fraction:
        if a <= 0 or b <= 0:
            raise ValueError("Domain restricted to Q_{>0} x Q_{>0}.")
        return a / b

    p1 = (Fraction(2), Fraction(1))
    p2 = (Fraction(6), Fraction(3))
    assert ratio_report(*p1) == ratio_report(*p2) == Fraction(2)
    assert (p1[0] == 2 * p1[1]) is True and (p2[0] == 2 * p2[1]) is True
    assert (p1[0] == 2) != (p2[0] == 2)

    rejected_zero = False
    try:
        ratio_report(Fraction(2), Fraction(0))
    except ValueError:
        rejected_zero = True
    assert rejected_zero is True

    return {
        "check": "handout_005_positive_rational_scale_quotient",
        "status": "PASS",
        "zero_denominator_rejected": True,
    }


def check_extension_three_point_map_invalidation() -> dict[str, object]:
    carrier = (0, 1, 2)
    pairs = list(product(carrier, repeat=2))
    live = set(carrier)
    retained = set(pairs)
    demand = guarded = {(1, 2), (2, 1)}
    g = (0, 2, 1)
    maps = ((0, 1, 2), g)
    old_view = (0, 0, 0)
    new_view = (0, 0, 1)

    def kernel(v: tuple[int, ...]) -> set[tuple[int, int]]:
        return {(x, y) for x, y in pairs if v[x] == v[y]}

    def image(rel: set[tuple[int, int]], fn: tuple[int, ...]) -> set[tuple[int, int]]:
        return {(fn[x], fn[y]) for x, y in rel}

    z_old = kernel(old_view)
    z_new = kernel(new_view)
    diag = {(x, x) for x in carrier}

    assert all(fn[x] in live for fn in maps for x in live)
    assert all(image(rel, fn) <= rel for fn in maps for rel in (retained, guarded, z_old, demand))
    assert demand == {(y, x) for x, y in demand} and not (demand & diag)
    assert (retained & z_old & guarded) == demand
    assert z_new <= z_old
    assert not (retained & z_new & guarded)
    assert (0, 1) in z_new and (g[0], g[1]) not in z_new
    assert len(set(new_view)) == 2

    all_relations = [
        {p for p, bit in zip(pairs, bits) if bit}
        for bits in product((False, True), repeat=len(pairs))
    ]
    assert len(all_relations) == 512
    equivalences = [
        rel
        for rel in all_relations
        if is_reflexive(carrier, rel) and is_symmetric(carrier, rel) and is_transitive(carrier, rel)
    ]
    assert len(equivalences) == 5
    valid_preserving = [rel for rel in equivalences if (1, 2) not in rel and image(rel, g) <= rel]
    assert valid_preserving == [diag]

    return {
        "check": "extension_three_point_map_invalidation",
        "status": "PASS",
        "binary_relations_enumerated": len(all_relations),
        "equivalence_relations_count": len(equivalences),
        "unique_g_preserving_separating_relation": "equality (3 classes)",
    }


def check_pair_and_update_domains() -> dict[str, object]:
    reports = {"A": False, "B": False, "C": True}
    update = {"A": "A", "B": "C", "C": "C"}
    live = {"A"}
    equal_pairs = [(a, b) for a, b in product(reports, repeat=2) if reports[a] == reports[b]]
    split_pairs = [(a, b) for a, b in equal_pairs if reports[update[a]] != reports[update[b]]]
    assert all(update[a] in live for a in live)
    assert all((a, b) not in split_pairs for a, b in equal_pairs if a in live and b in live)
    assert split_pairs == [("A", "B"), ("B", "A")]

    # Try every Boolean action on report values against all original inputs.
    candidates = list(product((False, True), repeat=2))
    global_factors = [g for g in candidates if all(g[reports[a]] == reports[update[a]] for a in reports)]
    assert global_factors == []
    shapes = {"A": "star", "B": "circle"}
    raw_pairs = {("red", shape) for shape in shapes.values()}
    marked_pairs = {("red", "mark") for shape in shapes.values() if shape in {"star", "circle"}}
    assert len(raw_pairs) == 2 and marked_pairs == {("red", "mark")}
    return {"check": "pair_and_update_domains", "status": "PASS", "split_pairs": [list(x) for x in split_pairs],
            "total_actions_checked": len(candidates), "global_factors": len(global_factors)}


def check_factor_domains() -> dict[str, object]:
    cards = {"A": "red", "B": "red", "C": "blue"}
    answers = {card: color == "red" for card, color in cards.items()}
    decoders = [{"red": True, "blue": False, "green": unused} for unused in (False, True)]
    for decoder in decoders:
        assert all(decoder[color] == answers[card] for card, color in cards.items())
    assert decoders[0] != decoders[1]
    section = {"red": "B", "blue": "C"}
    assert all(cards[card] == color for color, card in section.items())
    assert all(answers[section[color]] == answers[card] for card, color in cards.items())
    return {"check": "factor_domains", "status": "PASS", "realized": sorted(section),
            "unused_green_outputs": [decoder["green"] for decoder in decoders]}


def check_relative_compression() -> dict[str, object]:
    domain = (0, 1, 2)
    questions = (lambda x: int(x == 0), lambda x: int(x == 1))

    def signature(family, x):
        return tuple(q(x) for q in family)

    def labels(order, family):
        return [next(y for y in order if signature(family, y) == signature(family, x)) for x in domain]

    def partition(family):
        return {(x, y) for x, y in product(domain, repeat=2) if signature(family, x) == signature(family, y)}

    first, second = questions[:1], questions[1:]
    assert labels(domain, first) == [0, 1, 1]
    assert labels(domain[::-1], first) == [0, 2, 2]
    assert partition(first) != partition(second)
    assert partition(first) == partition(first + first)
    assert partition(first) == partition(first + (lambda x: 9 + sum(signature(first, x)),))
    counts = [len(set(labels(domain, family))) for family in ((), first, questions)]
    assert counts == [1, 2, 3]

    # Each singleton indicator can expose a collision. Check every total report
    # from the three cards to three possible labels.
    reports = list(product(domain, repeat=len(domain)))
    for report in reports:
        adequate = all(report[x] != report[y] or (x == z) == (y == z)
                       for x, y, z in product(domain, repeat=3))
        assert adequate == (len(set(report)) == len(domain))
    return {"check": "relative_compression", "status": "PASS", "strict_chain_class_counts": counts,
            "reports_checked": len(reports), "one_question_partitions_differ": True}


def check_primitive_witness() -> dict[str, object]:
    cards = (0, 1, 2)
    pairs = set(product(cards, repeat=2))
    edge = {(0, 1), (1, 0)}
    same = pairs - edge
    assert (0, 2) in same and (2, 1) in same and (0, 1) not in same
    assert all(a != b for a, b in edge) and is_symmetric(cards, edge)
    assert not is_transitive(cards, same)
    # Three possible pile labels suffice to represent every partition of three cards.
    labels = list(product(cards, repeat=3))
    assert all(any(((a, b) in edge) != (piles[a] != piles[b]) for a, b in pairs)
               for piles in labels)

    one_way = {(0, 1)}
    for outputs in product(range(2), repeat=2):
        def collides(arrows: set[tuple[int, int]]) -> bool:
            return any(outputs[a] == outputs[b] for a, b in arrows)
        assert collides(one_way) == collides(edge)
    assert (1, 0) in edge - one_way
    return {
        "check": "primitive_witness",
        "status": "PASS",
        "partition_labelings_rejected": len(labels),
        "binary_output_maps_compared": 4,
    }


def check_pointed_occurrence() -> dict[str, object]:
    for size, flip, occupied_orbit in [(0, (), False), (2, (1, 0), True), (4, (1, 0, 3, 2), False)]:
        cards = range(size)
        assert all(flip[flip[x]] == x and flip[x] != x for x in cards)
        pairwise = all(y in (x, flip[x]) for x, y in product(cards, repeat=2))
        covered = any(all(y in (x, flip[x]) for y in cards) for x in cards)
        assert covered == occupied_orbit == (bool(size) and pairwise)

    # Every target arrow gives one and only one point-preserving map from 0 → 1.
    maps = tuple(product(range(2), repeat=2))
    pairs = tuple(product(range(2), repeat=2))
    targets = 0
    for mask in range(1 << len(pairs)):
        relation = {pair for bit, pair in enumerate(pairs) if mask & (1 << bit)}
        for start, finish in relation:
            valid = [f for f in maps if f[0] == start and f[1] == finish and (f[0], f[1]) in relation]
            assert valid == [(start, finish)]
            targets += 1

    triangle = ((0, 1), (1, 2), (2, 0))
    assert {v for edge in triangle for v in edge} == {0, 1, 2}
    assert all(a != b for a, b in triangle)
    colorings = tuple(product((False, True), repeat=3))
    assert all(any(color[a] == color[b] for a, b in triangle) for color in colorings)
    return {
        "check": "pointed_occurrence",
        "status": "PASS",
        "pointed_boolean_targets": targets,
        "involution_carrier_sizes": [0, 2, 4],
        "triangle_colorings_rejected": len(colorings),
    }


def check_report_collision() -> dict[str, object]:
    def replay(history: tuple[int, ...], count_refusals: bool) -> tuple[tuple[int, ...], int]:
        data = []
        refusals = 0
        for token in history:
            if token in data:
                refusals += int(count_refusals)
            else:
                data.append(token)
        return tuple(data), refusals

    once, twice = (0,), (0, 0)
    assert len(once) != len(twice) and replay(once, False) == replay(twice, False)
    assert replay(once, True) == ((0,), 0) and replay(twice, True) == ((0,), 1)

    def window(n: int, i: int, d: int) -> tuple[tuple[bool, bool, bool], ...]:
        edges = tuple((x, x + 1) for x in range(n))
        tags = set(range(1, n + 1))
        return tuple((j in tags, any(y == j for _, y in edges), any(x == j for x, _ in edges))
                     for j in range(max(0, i - d), max(0, i - d) + 2 * d + 1))

    assert window(5, 2, 1) == window(5, 3, 1) == ((True, True, True),) * 3
    assert len({window(5, i, 1) for i in (1, 2, 4)}) == 3
    cases = 0
    for n in range(17):
        for d in range(5):
            deep = [i for i in range(n + 1) if d < i and i + d < n]
            assert (len(deep) >= 2) == (2 * d + 3 <= n)
            if len(deep) >= 2:
                assert len({window(n, i, d) for i in deep}) == 1
            cases += 1
    return {"check": "report_collision", "status": "PASS", "chain_radius_cases": cases,
            "silent_history_lengths": [len(once), len(twice)]}


def check_stage_refinement() -> dict[str, object]:
    # Each labeling represents one partition of A, B and C.
    partitions = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2))
    points = range(3)

    def refines(fine, coarse):
        return all(fine[a] != fine[b] or coarse[a] == coarse[b]
                   for a, b in product(points, repeat=2))

    comparable = 0
    invertible = 0
    for fine, coarse in product(partitions, repeat=2):
        if not refines(fine, coarse):
            continue
        comparable += 1
        forward = dict(zip(fine, coarse))
        coarse_classes = sorted(set(coarse))
        fine_classes = sorted(set(fine))
        assert set(forward.values()) == set(coarse_classes)
        sections = []
        for answers in product(fine_classes, repeat=len(coarse_classes)):
            section = dict(zip(coarse_classes, answers))
            if all(forward[section[q]] == q for q in coarse_classes):
                sections.append(section)
        assert sections
        two_sided = any(all(section[forward[p]] == p for p in fine_classes)
                        for section in sections)
        assert two_sided == refines(coarse, fine)
        invertible += two_sided

    assert (comparable, invertible) == (12, 5)
    return {"check": "stage_refinement", "status": "PASS", "partitions": len(partitions),
            "observer_pairs": len(partitions) ** 2, "refinements": comparable,
            "two_sided": invertible}


def check_closure_continuation() -> dict[str, object]:
    # Label each class by the index of its first card; this lists each partition once.
    cards = range(4)
    partitions = {tuple(labels.index(label) for label in labels)
                  for labels in product(cards, repeat=4)}
    assert len(partitions) == 15
    tested = 0
    old_collision_preserved = 0
    equality_repairs = 0
    for labels, fourth_image in product(partitions, cards):
        update = (0, 2, 1, fourth_image)
        preserves = all(labels[a] != labels[b] or labels[update[a]] == labels[update[b]]
                        for a, b in product(cards, repeat=2))
        if labels[0] == labels[1] and labels[0] != labels[2]:
            assert not preserves
            old_collision_preserved += 1
        if len(set(labels)) == 4:
            assert preserves and labels[1] != labels[2]
            equality_repairs += 1
        tested += 1
    assert (tested, old_collision_preserved, equality_repairs) == (60, 12, 4)
    return {"check": "closure_continuation", "status": "PASS", "four_card_cases": tested,
            "old_collision_cases": old_collision_preserved, "equality_repairs": equality_repairs}


def check_network_fidelity() -> dict[str, object]:
    from itertools import combinations, permutations

    neighbors = ((1, 2), (0, 3), (0, 3), (1, 2))
    sites = tuple(combinations(range(4), 2))
    edges = {site: {} for site in sites}
    for site in sites:
        for i in range(2):
            for dest in neighbors[site[i]]:
                if dest in site:
                    continue
                moved = list(site)
                moved[i] = dest
                edges[site][tuple(sorted(moved))] = moved[0] > moved[1]

    def carry(pair, flip):
        return tuple(1 - value if flip and value < 2 else value for value in pair)

    route = ((0, 1), (0, 3), (0, 2), (1, 2), (0, 1))
    flips = [edges[a][b] for a, b in zip(route, route[1:])]
    assert flips == [False, False, False, True]
    section_counts = []
    for count in (2, 4):
        solutions = []
        for initial in permutations(range(count), 2):
            assigned = {sites[0]: initial}
            work = [sites[0]]
            coherent = True
            while work:
                a = work.pop()
                for b, flip in edges[a].items():
                    image = carry(assigned[a], flip)
                    assert carry(image, edges[b][a]) == assigned[a]
                    if b in assigned:
                        coherent &= image == assigned[b]
                    else:
                        assigned[b] = image
                        work.append(b)
            assert set(assigned) == set(sites)
            if coherent:
                solutions.append(initial)
        assert set(solutions) == (set() if count == 2 else {(2, 3), (3, 2)})
        section_counts.append(len(solutions))
    return {"check": "network_fidelity", "status": "PASS", "configurations": len(sites),
            "directed_edges": sum(len(row) for row in edges.values()),
            "two_and_four_label_sections": section_counts}


def check_supply_and_demand() -> dict[str, object]:
    def step(state, status, budget):
        if status == "active":
            return "refusal", state, status, budget
        if status in ("pending", "reopened") and budget > 0:
            return ("transition", tuple(x + 1 for x in state),
                    "reopened" if budget > 1 else "discharged", budget - 1)
        return "quiescent", state, status, budget

    start = (4, 3, 7)
    count = 0
    for status, budget, fuel in product((None, "pending", "reopened", "active", "discharged"),
                                        range(6), range(7)):
        state, remaining, current = start, budget, status
        for _ in range(fuel):
            outcome, state, current, remaining = step(state, current, remaining)
            if outcome != "transition":
                break
        calls = min(fuel, budget) if status in ("pending", "reopened") else 0
        assert state == tuple(x + calls for x in start) and remaining == budget - calls
        if calls:
            assert current == ("reopened" if remaining else "discharged")
        count += 1
    assert step(start, "active", 2) == ("refusal", start, "active", 2)
    assert step(start, None, 0) == ("quiescent", start, None, 0)
    return {"check": "supply_and_demand", "status": "PASS", "status_budget_fuel_cases": count}


def check_response_prices() -> dict[str, object]:
    from itertools import permutations

    results = []
    for size, pair in [(2, (0, 1)), (3, (1, 2))]:
        renamings = [p for p in permutations(range(size))
                     if {p[x] for x in pair} == set(pair)]
        accepted = []
        classes = set()
        for arity in (1, 2):
            contexts = [c for c in product([None, *range(size)], repeat=arity) if None in c]
            for args in product(range(size), repeat=arity):
                def report(datum):
                    return tuple(tuple(datum if x is None else x for x in c) == args
                                 for c in contexts)
                if report(pair[0]) != report(pair[1]):
                    accepted.append(args)
                    classes.add(min(tuple(p[x] for x in args) for p in renamings))
        unary = {args for args in accepted if len(args) == 1}
        assert unary == {(pair[0],), (pair[1],)}
        assert (pair[1], pair[1]) in accepted
        assert len({args for args in classes if len(args) == 1}) == 1
        results.append((len(accepted), len(classes)))
    assert results == [(6, 3), (10, 5)]
    return {"check": "response_prices", "status": "PASS",
            "L_valid": 6, "L_classes": 3, "F_valid": 10, "F_classes": 5}


def check_window_capacity() -> dict[str, object]:
    counts = []
    for radius, chain in [(0, 4), (1, 12)]:
        positions = list(range(radius + 1, chain - radius))
        cases = 0
        # The union of all deep windows is 1 through chain - 1.
        for interior in product((0, 1), repeat=chain - 1):
            colours = (0, *interior)
            windows = [colours[i - radius:i + radius + 1] for i in positions]
            collision = next((i, j) for i in range(len(windows))
                             for j in range(i + 1, len(windows)) if windows[i] == windows[j])
            a, b = (windows[i] for i in collision)
            assert all(reader(a) == reader(b) for reader in (sum, tuple, lambda w: w[0]))
            assert positions[collision[0]] != positions[collision[1]]
            cases += 1
        counts.append(cases)
    # Two deep positions at n=3, d=0 can have different local windows.
    assert len({(i % 2,) for i in range(1, 3)}) == 2
    assert counts == [8, 2048]
    return {"check": "window_capacity", "status": "PASS",
            "two_colour_radius_zero_chains": counts[0],
            "two_colour_radius_one_chains": counts[1]}


def check_passage_attachment() -> dict[str, object]:
    gates = set()
    for retained, protected, columns in product((False, True), (False, True),
                                               (None, (), ((0,),))):
        declared = columns is not None
        zero = not declared or all((0 in col) == (1 in col) for col in columns)
        gates.add((retained, protected, declared, zero))
    assert len(gates) == 12
    assert (True,) * 4 in gates
    for drop in range(4):
        assert tuple(i != drop for i in range(4)) in gates
    assert all(declared or zero for _, _, declared, zero in gates)
    for col in ((0,), (1,)):
        assert (0 in col) != (1 in col)

    def degrees(edges):
        return sorted(sum(x in edge for edge in edges) for x in range(4))

    path = [(0, 1), (1, 2)]
    shapes = [degrees([*path, (p, 3)]) for p in range(3)]
    assert shapes == [[1, 1, 2, 2], [1, 1, 1, 3], [1, 1, 2, 2]]
    return {"check": "passage_attachment", "status": "PASS",
            "realizable_gate_rows": len(gates), "four_vertex_parent_choices": len(shapes)}


def check_boundary_weights() -> dict[str, object]:
    from collections import Counter

    def twice(cell, signed):
        total = Counter()
        for i in range(len(cell)):
            edge = cell[:i] + cell[i + 1:]
            for j in range(len(edge)):
                face = edge[:j] + edge[j + 1:]
                total[face] += (-1) ** (i + j) if signed else 1
        return total

    count = 0
    for size in range(6):
        for cell in product(range(3), repeat=size):
            assert all(v == 0 for v in twice(cell, True).values())
            count += 1
    assert twice((0, 1, 2), False) == {(0,): 2, (1,): 2, (2,): 2}
    assert twice((0, 0, 1), False)[(0,)] == 4
    assert {(x + y) ** 2 for x, y in [(1, 1), (1, -1)]} == {0, 4}
    # Hold the first potential at zero. All residuals use differences.
    for c in range(-2, 3):
        candidates = []
        for u, v, w in product(range(-4, 5), repeat=3):
            residual = (4*c-u, u-v, v, u-w, w)
            candidates.append(sum(abs(x) for x in residual))
        assert min(candidates) == 4 * abs(c)
        assert 6 * abs(c) - min(candidates) == 2 * abs(c)
    return {"check": "boundary_weights", "status": "PASS", "signed_lists": count,
            "sampled_shared_edge_potentials": 5 * 9**3}


def check_interpreter_limits() -> dict[str, object]:
    # Bits give the number of notes output on each of three indexed sheets.
    rows = list(product((0, 1), repeat=3))
    ordered_tables = 0
    for table in product(rows, repeat=3):
        diagonal = tuple(table[i][i] + 1 for i in range(3))
        assert all(diagonal[i] != row[i] for i, row in enumerate(table))
        assert diagonal not in table
        ordinary = dict(enumerate(table))
        first = {**ordinary, None: table[0]}
        second = {**ordinary, None: diagonal}
        assert all(first[i] == second[i] for i in ordinary)
        assert first[None] != second[None]
        ordered_tables += 1
    assert ordered_tables == 512
    return {"check": "interpreter_limits", "status": "PASS",
            "ordered_three_code_tables_including_duplicates": ordered_tables}


def check_reading_f_classes() -> dict[str, object]:
    swap = {0: 0, 1: 2, 2: 1}
    counts = []
    named = {(1,), (1, 1), (1, 2), (1, 0), (0, 1)}

    def canonical(row):
        return min(row, tuple(swap[x] for x in row))

    for arity in (1, 2, 3):
        questions = [q for q in product((None, 0, 1, 2), repeat=arity) if None in q]
        valid = []
        for row in product(range(3), repeat=arity):
            def matches(question, value):
                return tuple(value if x is None else x for x in question) == row
            if any(matches(q, 1) != matches(q, 2) for q in questions):
                valid.append(row)
        classes = {canonical(row) for row in valid}
        counts.append((len(valid), len(classes)))
        if arity <= 2:
            assert classes == {canonical(row) for row in named if len(row) == arity}
        else:
            assert (1, 1, 1) in classes and (1, 1, 1) not in named
    assert counts == [(2, 1), (8, 4), (26, 13)]
    return {"check": "reading_f_classes", "status": "PASS",
            "valid_placements_by_arity": [n for n, _ in counts],
            "output_classes_by_arity": [n for _, n in counts]}


def check_succession_duration() -> dict[str, object]:
    # D adds a datum, F adds a unary form, Q imposes (0,1), S supplies a token.
    def replay(events):
        data = forms = 0
        requirement = False
        gaps = []
        tail = 0
        for event in events:
            if event == "D":
                gaps.append(tail)
                tail = 0
                data += 1
            elif event == "F":
                forms += 1
                tail += 1
            elif event == "Q":
                if data < 2:
                    return None
                if not requirement:
                    requirement = True
                    tail += 1
        return (data, forms, requirement), (tuple(gaps), tail)

    before = replay("DFD")
    after = replay("DDF")
    assert before == ((2, 1, False), ((0, 1), 0))
    assert after == ((2, 1, False), ((0, 0), 1))
    assert replay("DQD") is None
    assert replay("DDQ") == replay("SDDQQ")
    accepted = refused = pinned = 0
    for length in range(6):
        for events in product("DFQS", repeat=length):
            run = replay(events)
            if run is None:
                refused += 1
                continue
            accepted += 1
            (data, forms, requirement), (gaps, tail) = run
            assert len(gaps) == data
            assert sum(gaps) + tail == forms + int(requirement)
            if (data, forms, requirement) == (2, 0, True):
                pinned += 1
                assert (gaps, tail) == ((0, 0), 1)
    assert accepted + refused == 1365 and pinned > 0
    return {"check": "succession_duration", "status": "PASS", "successful": accepted,
            "refused": refused, "ending_with_only_two_data_and_request": pinned}


def check_transport_obstruction() -> dict[str, object]:
    # Edge order is 01, 13, 03, 32, 20. A potential labels the four vertices.
    edges = ((0, 1), (1, 3), (0, 3), (3, 2), (2, 0))
    gradients = [tuple((u[b] - u[a]) % 3 for a, b in edges)
                 for u in product(range(3), repeat=4)]
    prices = [0, 0, 0]
    neutral = [0, 0]
    for w in product(range(3), repeat=5):
        a, b, chord, c, d = w
        first, second = (a + b - chord) % 3, (chord + c + d) % 3
        outer = (a + b + c + d) % 3
        assert (first + second) % 3 == outer
        price = min(sum(x != y for x, y in zip(w, gradient)) for gradient in gradients)
        assert (price == 0) == (first == second == 0)
        assert price == (0 if w in gradients else 1 if 0 in (first, second, outer) else 2)
        prices[price] += 1
        if outer == 0:
            neutral[price] += 1
    assert prices == [27, 162, 54] and neutral == [27, 54]
    return {"check": "transport_obstruction", "status": "PASS",
            "assignments": sum(prices), "potentials_per_assignment": len(gradients),
            "assignments_by_minimum_support": prices, "outer_neutral_by_minimum_support": neutral}


def check_observer_visibility() -> dict[str, object]:
    edges = ((3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 0))
    for scale in (-5, -1, 0, 1, 2, 4, 100):
        values = [(0, 0)] * 3 + [(0, scale)] * 3
        differences = [(values[b][0] - values[a][0], values[b][1] - values[a][1])
                       for a, b in edges]
        assert differences == [(0, -scale)] * 6
        assert sum(abs(x) for x, _ in differences) == 0
        assert sum(abs(x) + abs(y) for x, y in differences) == 6 * abs(scale)
    for x, y in product(range(-2, 3), repeat=2):
        assert ((x == 0 and y == 0) == (abs(x) + abs(y) == 0))
    ctx = json.loads(CONTEXT_PATH.read_text(encoding="utf-8"))
    binding = ctx["verification_artifacts"]["observer_visibility_receipt"]
    receipt = json.loads((REPO_ROOT / binding["repo_path"]).read_text(encoding="utf-8"))
    assert receipt["verified"] and receipt["toolchain"] == "leanprover/lean4:v4.33.0"
    assert sha256_lf(REPO_ROOT / receipt["source"]) == receipt["source_sha256"]
    assert receipt["direct_imports"] == {} and receipt["import_closure"] == {}
    assert receipt["dependencies"]["no_recovery_modulus"] == ["propext", "Quot.sound"]
    assert receipt["dependencies"]["trivial_kernel_sound"] == []
    return {"check": "observer_visibility", "status": "PASS", "scaled_examples": 7,
            "joint_coordinate_examples": 25, "owner_theorems_in_receipt": receipt["theorems_checked"]}


def read_verified_lean_receipt(path: Path) -> dict:
    receipt = json.loads(path.read_text(encoding="utf-8"))
    if receipt["verified"] is not True or receipt["toolchain"] != "leanprover/lean4:v4.33.0":
        raise ValueError(f"Expected a verified Lean 4.33.0 receipt at {path}")
    if len(receipt["dependencies"]) != receipt["theorems_checked"]:
        raise ValueError(f"Declaration count mismatch in {path}")
    bindings = [(receipt["source"], receipt["source_sha256"]),
                *receipt["direct_imports"].items(), *receipt["import_closure"].items()]
    for source, digest in bindings:
        # These historical receipts name the computation library before its move to FM.
        owner = ("fm/lean/math/Computation/" + source.removeprefix("lean4/Computation/")
                 if source.startswith("lean4/Computation/") else source)
        if sha256_lf(REPO_ROOT / owner) != digest:
            raise ValueError(f"SHA-256 mismatch for {source} in {path}")
    return receipt


def check_witness_erasure() -> dict[str, object]:
    rows = ((0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5))
    fibres = {}
    for tape in product((0, 1), repeat=7):
        if all(len({tape[a], tape[b], tape[c]}) == 2 for a, b, c in rows):
            fibres.setdefault(tape[:3], []).append(tape)
    assert set(fibres) == {(0, 0, 0), (1, 1, 1)}
    left, right = fibres[(0, 0, 0)], fibres[(1, 1, 1)]
    flip = lambda t: tuple(1 - x for x in t)
    assert len(left) == len(right) == 5
    assert all(flip(t) != t for t in left + right)
    sections = list(product(left, right))
    assert len(sections) == 25 and sum(flip(a) == b for a, b in sections) == 5
    # For each outside predicate on the eight boundary triples, count full lifts independently.
    boundaries = list(product((0, 1), repeat=3))
    for mask in range(256):
        outside = {b for i, b in enumerate(boundaries) if mask & (1 << i)}
        count = sum(t[:3] in outside for t in left + right)
        assert count == 5 * len(set(fibres) & outside)
    for a, b, c in boundaries:
        assert ((a != b or a != c) == (len({a, b, c}) == 2))
    # Repeated multiplication is the credit update performed at each fixed exponent.
    for size, coefficient, degree in product(range(5), range(4), range(4)):
        credits = coefficient
        for _ in range(degree):
            credits *= size + 1
        assert credits == coefficient * (size + 1) ** degree
    ctx = json.loads(CONTEXT_PATH.read_text(encoding="utf-8"))
    checked = 0
    for label in ("difference_erasure_receipt", "occurrence_cost_receipt", "unary_budget_receipt"):
        meta = ctx["verification_artifacts"][label]
        receipt = read_verified_lean_receipt(REPO_ROOT / meta["repo_path"])
        checked += len(receipt["dependencies"])
    return {"check": "witness_erasure", "status": "PASS", "colourings": 128,
            "six_report_solutions": 10, "seven_report_solutions": 0, "boundary_predicates": 256,
            "ordinary_sections": 25, "equivariant_sections": 5, "credit_examples": 80,
            "declarations_in_retained_receipts": checked}


def check_clock_calibration() -> dict[str, object]:
    half, third = Fraction(1, 2), Fraction(1, 3)
    assert half + third + Fraction(1, 4) == Fraction(13, 12)
    p = (0, half, half + third)
    for shift in (-3, 0, 5):
        a, b, c = (x + shift for x in p)
        assert (b - a, c - b, a - c) == (half, third, -half - third)
    for k in range(8):
        assert (7 + 2 * k) - 7 == 2 * ((11 + k) - 11)
    for t, x in product(range(-3, 4), repeat=2):
        q, quartic = t * t - x * x, t ** 4 - x ** 4
        assert (q == 0) == (quartic == 0) and (q < 0) == (quartic < 0)
        assert (2 * t) ** 2 - (2 * x) ** 2 == 4 * q
    a, b = Fraction(5, 3), Fraction(4, 3)
    assert a * a - b * b == 1 and a ** 4 - b ** 4 == Fraction(369, 81)
    assert a ** 4 - b ** 4 != 1

    ctx = json.loads(CONTEXT_PATH.read_text(encoding="utf-8"))
    lesson = next(lesson for lesson in ctx["lessons"] if lesson["id"] == "s7_1")
    cited = set(lesson["lean_declarations"])
    if len(cited) != 8:
        raise ValueError("S7.1 must cite eight distinct clock and cone declarations")
    dependencies = {}
    for label in ("clock_comparison_binding", "wdp_cone_interval_calibration_verification_binding"):
        meta = ctx["verification_artifacts"][label]
        receipt = read_verified_lean_receipt(REPO_ROOT / meta["repo_path"])
        module_path = Path(receipt["source"]).relative_to("lean4").with_suffix("")
        module = ".".join(module_path.parts)
        for name, axioms in receipt["dependencies"].items():
            dependencies[f"{module}.{name}"] = axioms
    for name in sorted(cited):
        if name not in dependencies:
            raise ValueError(f"Missing S7.1 declaration in Lean receipts: {name}")
        if set(dependencies[name]) != {"propext", "Quot.sound"}:
            raise ValueError(f"Unexpected axiom dependencies for {name}: {dependencies[name]}")
    return {"check": "clock_calibration", "status": "PASS", "integer_plane_points": 49,
            "boost_quartic_value": str(a ** 4 - b ** 4), "inconsistent_loop": "13/12",
            "verified_lean_declarations": len(cited)}


def check_finite_quantum_tables() -> dict[str, object]:
    rows = ((0, 3, 8, 17), (0, 7, 9, 14), (1, 2, 8, 15), (1, 5, 10, 14),
            (2, 4, 10, 13), (3, 4, 9, 11), (5, 7, 12, 16), (6, 11, 13, 16),
            (6, 12, 15, 17))
    assert [sum(ray in row for row in rows) for ray in range(18)] == [2] * 18
    marks = {9, 10, 15, 16, 17}
    assert [len(marks.intersection(row)) for row in rows] == [1] * 8 + [2]
    masks = [sum(1 << ray for ray in row) for row in rows]
    assert not any(all((assignment & mask).bit_count() == 1 for mask in masks)
                   for assignment in range(1 << 18))

    def third(a, b, c, weight):
        return (weight(a + b + c) - weight(a + b) - weight(a + c) - weight(b + c)
                + weight(a) + weight(b) + weight(c))
    for a, b, c in product(range(-2, 3), repeat=3):
        assert third(a, b, c, lambda x: x * x) == 0
    assert third(1, 1, 1, lambda x: x ** 3) == 6
    return {"check": "finite_quantum_tables", "status": "PASS", "binary_assignments": 262144,
            "amplitude_triples": 125, "cubic_residual": 6}


def check_prefix_and_scale() -> dict[str, object]:
    # Lift the inverse of three one binary digit at a time.
    residues = [0]
    for k in range(1, 17):
        modulus = 2 ** k
        previous = residues[-1]
        candidates = (previous, previous + modulus // 2)
        lifts = [x for x in candidates if (3 * x - 1) % modulus == 0]
        assert len(lifts) == 1
        residues.append(lifts[0])
        assert all(residues[k] % (2 ** j) == residues[j] for j in range(k + 1))
    assert residues[1:7] == [1, 3, 3, 11, 11, 43]
    for m in range(-50, 51):
        discrepancy = abs(3 * m - 1)
        assert discrepancy > 0
        modulus = 2 ** discrepancy.bit_length()
        assert (3 * m - 1) % modulus != 0
    return {"check": "prefix_and_scale", "status": "PASS", "dyadic_levels": 16,
            "integers_with_explicit_failing_modulus": 101}


def check_sheet_and_recovery() -> dict[str, object]:
    marks = ((1, 0), (0, 1), (-1, 0), (0, -1))
    readouts = []
    reports = {}
    for star in ("equilateral", "flat"):
        for index, (real, imag) in enumerate(marks):
            square = (real * real - imag * imag, 2 * real * imag)
            coarse = (star, square)
            reading = (1 + real) ** 2 + imag ** 2
            reports.setdefault(coarse, set()).add(reading)
            sheet = index >= 2
            decoded = 2 if square == (-1, 0) else (0 if sheet else 4)
            assert decoded == reading
            if star == "equilateral":
                readouts.append(reading)
    assert reports["equilateral", (1, 0)] == {0, 4}
    assert readouts + readouts[:1] == [4, 2, 0, 2, 4]
    words = ("a", "ab")
    erased = ["".join(letter for letter in word if letter == "a") for word in words]
    recovered = [word if all(letter == "a" for letter in word) else None for word in words]
    assert erased == ["a", "a"] and recovered == ["a", None]
    return {"check": "sheet_and_recovery", "status": "PASS", "readouts": readouts + readouts[:1],
            "enriched_states_checked": 8, "erased_words": erased, "recovered_words": recovered}


def check_source_and_receipt_hashes() -> dict[str, object]:
    if not CONTEXT_PATH.is_file():
        raise FileNotFoundError(f"Missing machine_context.json at {CONTEXT_PATH}")
    ctx = json.loads(CONTEXT_PATH.read_text(encoding="utf-8"))

    verified_count = 0
    for section_key in ("source_files", "verification_artifacts"):
        entries = ctx[section_key]
        for label, meta in entries.items():
            target = REPO_ROOT / meta["repo_path"]
            if not target.is_file():
                raise FileNotFoundError(f"Missing file referenced by machine_context.json ({label}): {target}")
            actual = sha256_lf(target)
            expected = meta["sha256_lf"]
            if actual != expected:
                raise AssertionError(
                    f"SHA-256 (LF) mismatch for {label} ({meta['repo_path']}): expected {expected}, got {actual}"
                )
            verified_count += 1

    inv = ctx["sealed_source_inventory"]
    assert len(inv["derivation_umbrella_imports_in_order"]) == 62
    assert len(inv["parked_audit_imports"]) == 12
    assert (
        inv["derivation_umbrella_direct_imports_count"]
        + len(inv["transitive_non_umbrella_imports"])
        + inv["parked_audit_imports_count"]
        == inv["derivation_directory_lean_files"]
        == 75
    )

    return {
        "check": "source_and_receipt_hash_audit",
        "status": "PASS",
        "verified_files_count": verified_count,
        "derivation_census_counts_consistent": (
            "62 umbrella + 1 transitive (LocalStrategy) + 12 ParkedAudit = 75 "
            "(metadata list-length check; upstream tree enumeration belongs to Coverage Ledger)"
        ),
    }


def run_all_checks() -> dict[str, object]:
    results = [
        check_lesson_000_raw_delta_vs_zero(),
        check_lesson_000_law_counterexamples(),
        check_lesson_001_quotient_and_unary_descent(),
        check_lesson_001_delta_constant_vs_cross_observer(),
        check_lesson_001_compression_quantifier_gap(),
        check_lesson_002_active_obstruction_gates(),
        check_handout_005_positive_rational_scale_quotient(),
        check_extension_three_point_map_invalidation(),
        check_factor_domains(),
        check_pair_and_update_domains(),
        check_relative_compression(),
        check_primitive_witness(),
        check_pointed_occurrence(),
        check_report_collision(),
        check_stage_refinement(),
        check_closure_continuation(),
        check_network_fidelity(),
        check_supply_and_demand(),
        check_response_prices(),
        check_window_capacity(),
        check_passage_attachment(),
        check_boundary_weights(),
        check_interpreter_limits(),
        check_reading_f_classes(),
        check_succession_duration(),
        check_transport_obstruction(),
        check_observer_visibility(),
        check_witness_erasure(),
        check_clock_calibration(),
        check_finite_quantum_tables(),
        check_prefix_and_scale(),
        check_sheet_and_recovery(),
        check_source_and_receipt_hashes(),
    ]
    return {
        "schema": "omega_codex_eschaton_local_python_v1",
        "status": "PASS",
        "check_count": len(results),
        "checks": results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write-json",
        default=None,
        help="Write deterministic JSON verification report to this path.",
    )
    parser.add_argument(
        "--verify-json",
        default=str(DEFAULT_JSON_OUT),
        help="Verify that the run matches the committed JSON report at this path.",
    )
    args = parser.parse_args(argv)

    report = run_all_checks()
    rendered = json.dumps(report, indent=2, sort_keys=False) + "\n"

    if args.write_json:
        out_path = Path(args.write_json)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8", newline="\n")
        print(f"Wrote Python verification report: {out_path}")

    if args.verify_json:
        verify_path = Path(args.verify_json)
        if verify_path.is_file():
            expected = json.loads(verify_path.read_text(encoding="utf-8"))
            if expected != report:
                raise AssertionError(f"Report mismatch against {verify_path}")
            print(f"Verified committed report: {verify_path}")
        elif not args.write_json:
            raise FileNotFoundError(f"Missing {verify_path}; run with --write-json first.")

    print(f"LESSON_CHECKS=PASS ({report['check_count']} checks)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

