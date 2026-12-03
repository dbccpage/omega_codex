# Finite audits of the section-4 queue. A passing finite model refutes an
# overclaim only when it meets the stated premises and misses the stated
# conclusion. A bounded search that finds nothing is not an impossibility proof.
"""Replay the eschaton refutation queue on explicit finite models."""

from __future__ import annotations

import itertools
import json
from pathlib import Path

HISTORICAL = Path(__file__).with_name("refutation_queue_receipt.json")


def check(name: str, ok: bool, detail: str) -> dict:
    if not ok:
        raise AssertionError(detail)
    return {"name": name, "ok": True, "detail": detail}


def apply_judgment_rules(left, right, atom_axioms):
    """Pair-intro is the only closed rule. Atom axioms are the only standalone rule."""
    judgments = [("left", name) for name in left]
    judgments += [("right", name) for name in right]
    judgments += [("atom", name) for name in atom_axioms]
    left_names = [name for tag, name in judgments if tag == "left"]
    right_names = [name for tag, name in judgments if tag == "right"]
    closed = [("pair", l, r) for l in left_names for r in right_names]
    return judgments, closed


def census(closed, derivable):
    classes = {True: [], False: []}
    for judgment in closed:
        classes[judgment in derivable].append(judgment)
    return [group for group in classes.values() if group]


def counting_forces_plural_right(n_left: int, n_right: int, n_classes: int) -> bool:
    """|classes| cannot exceed |L|·|R|. With |L|=1 and at least two classes, |R|≥2."""
    if n_left != 1 or n_right < 0 or n_classes < 2:
        return False
    if n_classes > n_left * n_right:
        return False
    return n_right >= n_classes >= 2


def q01_witnessing_trilemma() -> dict:
    """A07 / CE02. W1–W4 do not force a singleton left slot."""
    left = ("l1", "l2")
    right = ("r",)
    derivable = {("pair", "l1", "r")}
    judgments, closed = apply_judgment_rules(left, right, ())
    standalone = [judgment for judgment in judgments if judgment[0] == "atom"]
    nonempty = census(closed, derivable)
    w1 = len(nonempty) != 1
    w2 = standalone == []
    w3 = set(left).isdisjoint(right)
    w4 = bool(closed) and all(
        len(judgment) == 3 and judgment[0] == "pair" and judgment[1] in left and judgment[2] in right
        for judgment in closed
    )
    with_atom, _ = apply_judgment_rules(left, right, ("orphan",))
    atom_standalone = [judgment for judgment in with_atom if judgment[0] == "atom"]
    corrupt = list(closed) + [("atom", "orphan")]

    def pair_judgment(judgment) -> bool:
        return (
            isinstance(judgment, tuple)
            and len(judgment) == 3
            and judgment[0] == "pair"
            and judgment[1] in left
            and judgment[2] in right
        )

    w4_corrupt = all(pair_judgment(judgment) for judgment in corrupt)
    claimed_right_plural = len(right) >= 2
    claimed_left_singleton = len(left) == 1
    salvage_left = ("l",)
    salvage_right = ("r1", "r2")
    salvage_derivable = {("pair", "l", "r1")}
    _, salvage_closed = apply_judgment_rules(salvage_left, salvage_right, ())
    salvage_classes = census(salvage_closed, salvage_derivable)
    _, one_right_closed = apply_judgment_rules(("l",), ("r",), ())
    probes = (
        counting_forces_plural_right(len(salvage_left), len(salvage_right), len(salvage_classes)),
        counting_forces_plural_right(1, 100, 2),
        counting_forces_plural_right(1, 1, 2) is False,
        counting_forces_plural_right(2, 5, 2) is False,
        len(one_right_closed) < 2,
        len(salvage_closed) == len(salvage_left) * len(salvage_right),
    )
    premises_hold = w1 and w2 and w3 and w4
    return {
        "id": "Q01",
        "aliases": ["A07", "CE02"],
        "result": "refuted_as_stated",
        "premises_hold": premises_hold,
        "conclusion_holds": claimed_right_plural and claimed_left_singleton,
        "checks": [
            check(
                "premises_w1_w4",
                premises_hold and len(nonempty) == 2 and len(closed) == 2,
                "Rules emit two closed pairs and no atoms. One pair is derivable, so the census is not one class.",
            ),
            check(
                "w2_w4_can_fail",
                atom_standalone == [("atom", "orphan")] and not w4_corrupt,
                "An atom axiom is a standalone judgment. A non-pair in the closed list fails W4.",
            ),
            check(
                "conclusion_fails",
                not claimed_right_plural,
                "Right slot has one filler, so |R| >= 2 fails.",
            ),
            check(
                "left_singleton_not_derived",
                not claimed_left_singleton,
                "Left plurality is compatible with W1–W4; a left-singleton ban is extra.",
            ),
            check(
                "counting_under_left_singleton",
                all(probes),
                "Class count is at most |L|·|R|. |L|=1 and two classes force |R|>=2. "
                "A one-right rectangle has one closed judgment, so two classes are not a census there. "
                "The left-singleton premise is required.",
            ),
        ],
        "surviving": (
            "W1–W4 do not force a singleton left slot. When closed judgments are the "
            "rectangle L×R, |L|=1, and at least two derivability classes are nonempty, "
            "|R|≥2 because the class count cannot exceed |L|·|R|."
        ),
    }


def q02_mutual_witnessing() -> dict:
    """A08 / CE03. Transport of the directed pair along b ↦ a hits the refused diagonal."""
    witnessed = {("a", "b")}
    refused = {("a", "a")}

    def transport(pair: tuple[str, str], rename: dict[str, str]) -> tuple[str, str]:
        return (rename[pair[0]], rename[pair[1]])

    identification = {"a": "a", "b": "a"}
    image = transport(("a", "b"), identification)
    converse_present = ("b", "a") in witnessed
    endpoints_unequal = (
        image in refused
        and image == ("a", "a")
        and ("a", "b") in witnessed
        and ("a", "b") not in refused
    )
    return {
        "id": "Q02",
        "aliases": ["A08", "CE03"],
        "result": "refuted_as_stated",
        "checks": [
            check(
                "directed_edge",
                endpoints_unequal and not converse_present,
                "W(a,b) holds, W(a,a) is refused, and (b,a) is absent.",
            ),
            check(
                "inequality_without_converse",
                image == ("a", "a") and image in refused and not converse_present,
                "Transport of (a,b) along b↦a is the refused diagonal. The converse edge is absent.",
            ),
        ],
        "surviving": (
            "Under substitution and diagonal refusal, one directed witnessed pair "
            "yields unequal endpoints. Reciprocity is not required for that conclusion. "
            "Co-constitution of the intended Dρ and Dδ is not this model and stays open."
        ),
        "not_tested": "unformalized co-constitution",
    }


def q03_unary_nullity() -> dict:
    """A10 / CE04. Alternating four-cycle, empty witnessed nullity."""
    elems = ("a", "b", "c", "d")
    succ = {"a": "b", "b": "c", "c": "d", "d": "a"}
    live = {"a", "c"}
    null: set[str] = set()

    def orbit(start: str) -> list[str]:
        out = [start]
        cur = start
        for _ in range(len(elems) - 1):
            cur = succ[cur]
            out.append(cur)
        return out

    generated = orbit("a")
    denial_ok = "a" in live and succ["a"] not in live
    operations = (("k", 1),)
    no_binary = [arity for _name, arity in operations] == [1]
    non_live_not_null = [x for x in elems if x not in live and x not in null]
    # Unary contexts: live status of k^n(x) depends only on the parity of n
    # at the two live points, and is the same pattern at a and at c.
    def live_at(x: str, n: int) -> bool:
        cur = x
        for _ in range(n):
            cur = succ[cur]
        return cur in live

    uniform = all(live_at("a", n) == live_at("c", n) for n in range(8))
    # Revised premises: exhaustive live/null classification. This model fails them.
    exhaustive = all(x in live or x in null for x in elems)
    return {
        "id": "Q03",
        "aliases": ["A10", "CE04"],
        "result": "refuted_as_stated",
        "checks": [
            check("cycle_generated", generated == ["a", "b", "c", "d"] and generated[0] == succ[generated[-1]], "k cycles all four elements from a."),
            check("fact_and_denial", denial_ok and no_binary, "J(a) and not J(k(a)); no binary constructor."),
            check("empty_null", null == set(), "μ is empty."),
            check("unclassified", non_live_not_null == ["b", "d"], "b and d are neither live nor null."),
            check("uniform_unary_contexts", uniform, "Iterated unary live-status agrees at a and c."),
            check("exhaustive_premise_changes_model", not exhaustive, "Adding exhaustive live/null classification drops this model."),
        ],
        "surviving": (
            "A unary consistency gap can separate expressions the judgment sees. "
            "It does not label the unseen expressions null."
        ),
    }


def q04_status_versus_algebra() -> dict:
    """A13 / CE05 / CE06. Status return is not an equation."""

    def walk(k: dict[str, str], start: str, n: int) -> str:
        cur = start
        for _ in range(n):
            cur = k[cur]
        return cur

    k = {"a": "b", "b": "c", "c": "c"}
    # CE05: second image stays null, but k(k(a)) != k(a).
    mu5 = {"b", "c"}
    live5 = {"a"}
    ce05_null_stable = walk(k, "a", 1) in mu5 and walk(k, "a", 2) in mu5
    ce05_idem = walk(k, "a", 2) == walk(k, "a", 1)
    # CE06: second image is live, but k(k(a)) != a.
    mu6 = {"b"}
    live6 = {"a", "c"}
    ce06_live_return = walk(k, "a", 2) in live6
    ce06_invol = walk(k, "a", 2) == "a"
    # Unclassified k^2 does not add an element. The carrier is already {a,b,c}.
    k3 = {"a": "b", "b": "c", "c": "a"}
    live3 = {"a"}
    mu3: set[str] = set()
    image = walk(k3, "a", 2)
    unclassified = image not in live3 and image not in mu3
    carrier_already = image in k3
    return {
        "id": "Q04",
        "aliases": ["A13", "CE05", "CE06"],
        "result": "refuted_as_stated",
        "checks": [
            check("ce05", ce05_null_stable and not ce05_idem and live5 == {"a"}, "Null status at k(a) and k^2(a), but k^2(a)=c and k(a)=b."),
            check("ce06", ce06_live_return and not ce06_invol and mu6 == {"b"} and "c" in live6, "Live status at k^2(a)=c, which is not a."),
            check("unclassified_not_new_value", unclassified and carrier_already, "k^2(a)=c is unclassified and was already a carrier element."),
        ],
        "surviving": (
            "Status of k(u) and of k(k(u)) can be recorded without an idempotence "
            "or involution equation. An unlabeled iterate is an open judgment, not a new element."
        ),
    }


def q05_pointed_symmetry() -> dict:
    """A09. Swap automorphisms the unpointed signature and misses the named pole."""
    elems = ("+", "-")
    swap = {"+": "-", "-": "+"}
    brel = {("+", "-"), ("-", "+")}

    def is_auto(rename: dict[str, str], pointed: str | None) -> bool:
        if pointed is not None and rename[pointed] != pointed:
            return False
        s_ok = all(rename[swap[x]] == swap[rename[x]] for x in elems)
        b_ok = all((rename[x], rename[y]) in brel for x, y in brel)
        return s_ok and b_ok and len({rename[x] for x in elems}) == 2

    codomain = ("0", "1")
    codomain_swap = {"0": "1", "1": "0"}
    mu: set[str] = set()
    invariant_separators = []
    equivariant_separators = []
    for report in itertools.product(codomain, repeat=2):
        table = dict(zip(elems, report))
        separates = table["+"] != table["-"]
        invariant = all(table[swap[x]] == table[x] for x in elems)
        equivariant = all(table[swap[x]] == codomain_swap[table[x]] for x in elems)
        if invariant and separates:
            invariant_separators.append(table)
        if equivariant and separates:
            equivariant_separators.append(table)
    return {
        "id": "Q05",
        "aliases": ["A09"],
        "result": "narrowed",
        "checks": [
            check("unpointed_auto", is_auto(swap, None), "Swap preserves s and the off-diagonal relation."),
            check("pointed_not_auto", not is_auto(swap, "+"), "Swap moves the designated constant u=+."),
            check("no_separating_invariant_report", invariant_separators == [], "No swap-invariant report into {0,1} separates the poles."),
            check(
                "equivariant_report_can_separate",
                len(equivariant_separators) > 0 and all(
                    table[swap[x]] == codomain_swap[table[x]] for table in equivariant_separators for x in elems
                ),
                "A report into a two-point codomain with its own swap separates the poles.",
            ),
            check("empty_nullity", mu == set() and set(elems).isdisjoint(mu), "The nullity set μ is empty."),
        ],
        "surviving": (
            "The unpointed two-pole model has an empty nullity set. "
            "A separating equivariant report exists, and no invariant one does. Pointing changes the signature."
        ),
    }


def q06_positive_collapse() -> dict:
    """A05 / CE01. Singleton is a model; a two-element involution is another model."""
    # Theory: one unary s and equation s(s(x)) = x. No denial clause.
    singleton = {"*": "*"}
    swap = {"p": "q", "q": "p"}

    def models(s: dict[str, str]) -> bool:
        return all(s[s[x]] == x for x in s)

    has_collapsed = models(singleton) and len(set(singleton)) == 1
    has_open = models(swap) and any(swap[x] != x for x in swap)
    forces_collapse = has_collapsed and not has_open
    forces_noncollapse = has_open and not has_collapsed
    return {
        "id": "Q06",
        "aliases": ["A05", "CE01"],
        "result": "refuted_as_stated",
        "checks": [
            check("singleton_model", has_collapsed, "The one-point interpretation satisfies s(s(x))=x."),
            check("involution_model", has_open, "The two-point swap satisfies the same equation and is not collapsed."),
            check(
                "neither_forced",
                has_collapsed and has_open and not forces_collapse and not forces_noncollapse,
                "Both models exist, so the equation forces neither collapse nor noncollapse.",
            ),
        ],
        "surviving": (
            "The one equation s(s(x))=x has a collapsed model and a noncollapsed model. "
            "The general many-sorted positive Horn lemma was not proved by this equation. "
            "Freeness, fixed semantic data, restricted maps, and resource-sensitive "
            "semantics were not given a general test."
        ),
        "not_tested": "general many-sorted positive Horn lemma, freeness, initiality, resource-sensitive semantics",
    }


def q07_recovery() -> dict:
    """A15 / CE07. Same Z/2 difference image, two non-bijective sources."""

    def delta(labels: dict[str, int], x: str, y: str) -> int:
        return (labels[y] - labels[x]) % 2

    x2 = {"a": 0, "b": 1}
    x3 = {"a": 0, "b": 1, "c": 0}
    image2 = {delta(x2, x, y) for x in x2 for y in x2}
    image3 = {delta(x3, x, y) for x in x3 for y in x3}
    same_zero = True
    for labels in (x2, x3):
        for x, y in itertools.product(labels, repeat=2):
            is_zero = delta(labels, x, y) == 0
            same_label = labels[x] == labels[y]
            same_zero = same_zero and (is_zero == same_label)
    bijective = len(x2) == len(x3)
    # A section of the label map on X3 chooses one origin per value and does not restore three points.
    section = {0: "a", 1: "b"}
    return {
        "id": "Q07",
        "aliases": ["A15", "CE07"],
        "result": "refuted_as_stated",
        "checks": [
            check("same_image_and_zero_test", image2 == {0, 1} and image3 == {0, 1} and same_zero, "Both carriers have full image Z/2 and μ(r) iff r=0."),
            check("not_bijective", not bijective, "The source domains have two and three elements."),
            check("section_is_not_recovery", set(section) == {0, 1} and "c" not in section.values(), "Choosing one preimage per difference value drops c."),
        ],
        "surviving": (
            "R and μ do not determine the original carrier up to bijection in this class. "
            "A section or a newly chosen realization is a different target."
        ),
    }


def q08_total_difference() -> dict:
    """A16. Totality does not classify outputs, and it does not witness every pair."""
    carrier = ("x", "y", "z")
    # Total δ returns three statuses: live, null, unclassified.
    table = {
        ("x", "y"): "live",
        ("y", "x"): "live",
        ("x", "x"): "null",
        ("y", "y"): "null",
        ("z", "z"): "null",
        ("x", "z"): "unclassified",
        ("z", "x"): "unclassified",
        ("y", "z"): "unclassified",
        ("z", "y"): "unclassified",
    }
    total = all((a, b) in table for a, b in itertools.product(carrier, repeat=2))
    statuses = set(table.values())
    exhaustive_live_null = statuses <= {"live", "null"}
    # Separate test: total comparator, partial witnessing.
    witnessed = {("x", "y")}
    witness_total = len(witnessed) == len(carrier) ** 2
    return {
        "id": "Q08",
        "aliases": ["A16"],
        "result": "refuted_as_stated",
        "checks": [
            check("total_with_third_status", total and "unclassified" in statuses and not exhaustive_live_null, "Every pair has an output, and one output is neither live nor null."),
            check("total_comparator_partial_witness", total and not witness_total, "The comparator is total while only one pair is witnessed."),
        ],
        "surviving": (
            "Total difference, exhaustive live/null classification, and total witnessing "
            "are separate terms."
        ),
    }


def irreflexive(rel: set[tuple], points) -> bool:
    return all((x, x) not in rel for x in points)


def q09_irrefl_premises() -> dict:
    """Ablate activity and irreflexivity on three explicit relations. No carrier scan."""
    unit = (0,)
    unit_empty: set[tuple[int, int]] = set()
    unit_empty_irrefl = irreflexive(unit_empty, unit)
    unit_empty_activity = len(unit_empty) > 0
    unit_has_two_points = len(unit) >= 2
    unit_self = {(0, 0)}
    unit_self_irrefl = irreflexive(unit_self, unit)
    unit_self_activity = len(unit_self) > 0
    unit_self_unequal = any(a != b for a, b in unit_self)
    bool_pts = (False, True)
    bool_empty: set[tuple[bool, bool]] = set()
    bool_empty_irrefl = irreflexive(bool_empty, bool_pts)
    bool_empty_activity = len(bool_empty) > 0
    bool_relation_empty = len(bool_empty) == 0
    bool_carrier_size = len(bool_pts) == 2
    bool_endpoints_unequal = bool_pts[0] != bool_pts[1]
    d2_points = ("false", "true")
    d2 = {("false", "true")}
    d2_irrefl = irreflexive(d2, d2_points)
    d2_active = ("false", "true") in d2
    d2_unequal = d2_points[0] != d2_points[1] and ("false", "true") in d2
    edge = {(0, 1), (1, 0)}
    irrefl_edge = irreflexive(edge, range(3))
    sym_edge = all((b, a) in edge for a, b in edge)
    nonrel_trans_fails = (0, 2) not in edge and (2, 1) not in edge and (0, 1) in edge
    cotrans = all(
        (a, c) in edge or (c, b) in edge
        for a, b in edge
        for c in range(3)
    )
    return {
        "id": "Q09",
        "aliases": ["A02"],
        "result": "refuted_as_stated",
        "search_bound": "three explicit relations, the directed Boolean edge, and one isolated edge; no carrier-wide scan",
        "checks": [
            check("empty_unit", unit_empty_irrefl and not unit_empty_activity and not unit_has_two_points, "The empty relation on one point is irreflexive and supplies no pair."),
            check("self_unit", unit_self_activity and not unit_self_irrefl and not unit_self_unequal, "The self-related point is active, reflexive, and has equal ends."),
            check(
                "empty_bool",
                bool_empty_irrefl and not bool_empty_activity and bool_relation_empty and bool_carrier_size and bool_endpoints_unequal,
                "The empty relation on the two Boolean points is irreflexive and supplies no asserted pair. The two carrier points differ.",
            ),
            check("d2_implication", d2_irrefl and d2_active and d2_unequal, "The directed Boolean edge is irreflexive, active, and has unequal ends."),
            check("isolated_edge", irrefl_edge and sym_edge and nonrel_trans_fails and not cotrans, "Irreflexivity and symmetry do not make non-relation transitive. Co-transitivity fails here."),
        ],
        "surviving": (
            "From an asserted pair and irreflexivity, the endpoints are unequal. "
            "That general step is the inspected PrimDiff proof, not these finite models. "
            "The host still supplies the carrier, the relation, and equality. "
            "Non-relation is an equivalence only with the further co-transitivity term, which this edge lacks."
        ),
        "lean_rerun": False,
    }


def q10_report_retention() -> dict:
    """Counts 1 and 2 agree on positivity and disagree on the count question."""
    pairs = list(itertools.product((False, True), repeat=2))
    w1 = {p: 1 for p in pairs}
    w2 = {p: 2 for p in pairs}
    same_presence = all((w1[p] > 0) == (w2[p] > 0) for p in pairs)
    same_count = w1 == w2
    presence = {p: w1[p] > 0 for p in pairs}
    bits = set(presence.values()) | {False, True}
    values = set(w1.values()) | set(w2.values())

    def any_map_recovers_both() -> bool:
        ordered_bits = tuple(sorted(bits, key=str))
        for assignment in itertools.product(tuple(values), repeat=len(ordered_bits)):
            report_map = dict(zip(ordered_bits, assignment))
            recovers_w1 = all(report_map[presence[p]] == w1[p] for p in pairs)
            recovers_w2 = all(report_map[presence[p]] == w2[p] for p in pairs)
            if recovers_w1 and recovers_w2:
                return True
        return False

    recovers_both = any_map_recovers_both()
    # Two source pairs can witness the same pushed diagonal.
    sources = (("a", "b"), ("c", "d"))
    images = {"a": "z", "b": "z", "c": "z", "d": "z"}
    pushed = {(images[a], images[b]) for a, b in sources}
    return {
        "id": "Q10",
        "aliases": ["A04", "A06"],
        "result": "refuted_as_stated",
        "checks": [
            check("same_support", same_presence and not same_count, "Positive support agrees and the count functions differ."),
            check("count_question_does_not_factor", same_presence and not same_count and not recovers_both, "No map from the shared presence report returns both count functions."),
            check("push_loses_source_pair", pushed == {("z", "z")} and len(sources) == 2, "One pushed diagonal is compatible with two source pairs."),
        ],
        "surviving": (
            "A report preserves the questions it records. Presence is not multiplicity, "
            "and a pushed fact is not the source pair."
        ),
    }


def q11_two_ends() -> dict:
    """Nonemptiness, coverage, and a global 2-coloring come apart."""
    # Empty carrier: the universal involution claims are vacuous; no point exists.
    empty_points: tuple[str, ...] = ()
    empty_nonempty = len(empty_points) > 0
    empty_orbit_vacuous = all(False for _ in empty_points)
    # Four points, two flip orbits.
    points = ("a", "b", "c", "d")
    flip = {"a": "b", "b": "a", "c": "d", "d": "c"}
    involution = all(flip[flip[x]] == x for x in points)
    fixed_free = all(flip[x] != x for x in points)
    one_orbit = all(y == x or y == flip[x] for x in points for y in points)
    # Triangle: each edge has distinct ends, and no Boolean coloring keeps every edge bichromatic.
    triangle = ((0, 1), (1, 2), (2, 0))
    local_distinct = all(a != b for a, b in triangle)
    coloring_exists = False
    for colors in itertools.product((0, 1), repeat=3):
        if all(colors[a] != colors[b] for a, b in triangle):
            coloring_exists = True
    return {
        "id": "Q11",
        "aliases": ["F09", "F12"],
        "result": "refuted_as_stated",
        "checks": [
            check("empty", not empty_nonempty and empty_orbit_vacuous, "On an empty carrier the orbit condition holds vacuously and no end exists."),
            check("two_orbits", involution and fixed_free and not one_orbit, "A fixed-point-free involution on four points has two orbits."),
            check("triangle_coloring", local_distinct and not coloring_exists, "Local endpoint distinction on a triangle does not yield a global Boolean coloring."),
        ],
        "surviving": (
            "Nonemptiness, single-orbit coverage, local distinction, and a canonical "
            "orientation are separate. Reversal does not by itself supply exactly two ends."
        ),
    }


def q12_refinement_maps() -> dict:
    """The given coarse report separates 1 and 2 and fails to preserve g. The discrete partition does both."""
    report = {0: 0, 1: 0, 2: 1}
    g = {0: 0, 1: 2, 2: 1}
    separates_12 = report[1] != report[2]
    preserves_g = all(
        report[g[x]] == report[g[y]]
        for x, y in itertools.product((0, 1, 2), repeat=2)
        if report[x] == report[y]
    )
    # Equivalences on three points that separate 1,2 and commute with g.
    # Represent an equivalence by its partition.
    labels = (0, 1, 2)

    def respects(partition: dict[int, int]) -> bool:
        separates = partition[1] != partition[2]
        maps = all(
            partition[g[x]] == partition[g[y]]
            for x, y in itertools.product(labels, repeat=2)
            if partition[x] == partition[y]
        )
        return separates and maps

    survivors = []
    for parts in itertools.product((0, 1, 2), repeat=3):
        partition = dict(zip(labels, parts))
        # Reflexive representatives are not required; equality of labels is the relation.
        if respects(partition):
            survivors.append(partition)
    only_discrete = survivors == [{0: 0, 1: 1, 2: 2}] or (
        survivors and all(len(set(p.values())) == 3 for p in survivors)
    )
    return {
        "id": "Q12",
        "aliases": ["F05", "F17"],
        "result": "refuted_as_stated",
        "closure_continuation_checked": False,
        "checks": [
            check("separates_current", separates_12 and not preserves_g, "Reports of 1 and 2 differ, while 0 and 1 share a report and g sends them to 0 and 2."),
            check("only_equality_does_both", only_discrete and len(survivors) == 6, "The labelings that both separate 1,2 and preserve g are the six permutations of three singleton classes."),
        ],
        # Keep the historical wording for exact replay. Its first sentence concerns only report=(0,0,1).
        "surviving": (
            "On this three-point table, separating 1 from 2 drops preservation of g. "
            "The labelings that do both are the six permutations of discrete labels."
        ),
        "note": (
            "Only the ThreePointMapInvalidation numerical pattern was replayed. "
            "ClosureContinuation (old map list retained, remaining class split, global coherence) was not checked. "
            "Lean was not rebuilt."
        ),
    }


def q13_minimality_scope() -> dict:
    """Item-count ties and two comparison classes. No code-length inequality."""
    # Question signature on entries {0,1}.
    questions_a = (lambda n: n % 2, lambda n: 0)
    questions_b = (lambda n: n % 2, lambda n: n % 2)
    entries = (0, 1)

    def signature(questions, entry: int) -> tuple[int, ...]:
        return tuple(q(entry) for q in questions)

    sig_a = {entry: signature(questions_a, entry) for entry in entries}
    sig_b = {entry: signature(questions_b, entry) for entry in entries}
    same_partition = (sig_a[0] == sig_a[1]) == (sig_b[0] == sig_b[1])
    parity = questions_a[0]
    sig_one = {entry: signature((parity,), entry) for entry in entries}
    sig_dup = {entry: signature((parity, parity), entry) for entry in entries}
    pinned_signatures = sig_one == {0: (0,), 1: (1,)} and sig_dup == {0: (0, 0), 1: (1, 1)}
    costs = [(2, k) for k in (1, 2, 3)]
    same_items = len({item for item, _arity in costs}) == 1
    same_tuple = len(set(costs)) == 1
    class_arity_one = [c for c in costs if c[1] == 1]
    class_arity_three = [c for c in costs if c[1] == 3]
    return {
        "id": "Q13",
        "aliases": ["A17", "F17"],
        "result": "narrowed",
        "undefined": ["D", "|L*|"],
        "not_rechecked_in_lean": ["ResponsePrices", "RelativeCompression", "ReadingFClasses"],
        "premises_built": "question lists on entries (0, 1); cost pairs (2, 1), (2, 2), (2, 3)",
        "checks": [
            check(
                "information_order_not_byte_length",
                same_partition and pinned_signatures,
                "Parity on {0,1} yields (0,) and (1,). Duplicating it yields (0, 0) and (1, 1). The two question lists agree on whether those entries are separated.",
            ),
            check("item_ties", same_items and not same_tuple, "Item count 2 occurs at arity sums 1, 2, and 3."),
            check("comparison_classes_differ", class_arity_one != class_arity_three, "The joint floor (2,1) and an arity-three response are different classes."),
        ],
        "surviving": (
            "Inside the lists that were built, question-signature adequacy and the "
            "cost pairs (2, 1), (2, 2), (2, 3) are different comparisons. "
            "D and |L*| are undefined. These pairs were not rechecked in Lean."
        ),
    }


def extra_a12_plenum_schema() -> dict:
    """A12. The explosion schema holds in the all-true reading and does not yield nontriviality."""
    judgments = {"H1": True, "H2": True}
    collision = True
    schema = (not collision) or all(judgments.values())
    nontrivial = not all(judgments.values())
    # Local refusal: the collision blocks one readout and leaves another judgment false.
    local = {"preserved_readout": False, "unrelated": False}
    local_rule = collision and local["preserved_readout"] is False
    local_explodes = local["unrelated"] is True
    return {
        "id": "X01",
        "aliases": ["A12"],
        "result": "narrowed",
        "queue_item": False,
        "checks": [
            check(
                "schema_without_nontriviality",
                schema and not nontrivial,
                "The all-true reading satisfies the collision schema and fails nontriviality.",
            ),
            check(
                "local_failure_is_not_explosion",
                local_rule and not local_explodes,
                "One failed readout does not set the unrelated judgment true.",
            ),
        ],
        "surviving": (
            "Global absorption and a local failed preservation are different contracts. "
            "The schema does not replace the nontriviality term."
        ),
    }


def a14_premises(elems, s, compose, live, null, u) -> bool:
    if live & null:
        return False
    su = s[u]
    uu = compose[(u, u)]
    usu = compose[(u, su)]
    return u in live and su in live and uu in live and usu in null


def a14_search_hit(n: int) -> bool:
    elems = tuple(range(n))
    pairs = list(itertools.product(elems, repeat=2))
    for s_img in itertools.product(elems, repeat=n):
        s = dict(zip(elems, s_img))
        for comp_img in itertools.product(elems, repeat=len(pairs)):
            compose = dict(zip(pairs, comp_img))
            for live_mask in itertools.product((False, True), repeat=n):
                live = {elems[i] for i, bit in enumerate(live_mask) if bit}
                for null_mask in itertools.product((False, True), repeat=n):
                    null = {elems[i] for i, bit in enumerate(null_mask) if bit}
                    for u in elems:
                        if a14_premises(elems, s, compose, live, null, u):
                            return True
    return False


def extra_a14_three_mode() -> dict:
    """A14. Exhaustive search of sizes 1 and 2, plus one size-3 witness."""
    size1_hit = a14_search_hit(1)
    size2_hit = a14_search_hit(2)
    elems = (0, 1, 2)
    s = {0: 0, 1: 2, 2: 1}
    compose = {(a, b): 0 for a in elems for b in elems}
    compose[(1, 1)] = 2
    compose[(1, 2)] = 0
    live = {1, 2}
    null = {0}
    u = 1
    witness = a14_premises(elems, s, compose, live, null, u)
    used = {u, s[u], compose[(u, u)], compose[(u, s[u])]}
    return {
        "id": "X02",
        "aliases": ["A14"],
        "result": "proved_under_listed_terms",
        "queue_item": False,
        "comparison_class": "total endomap and total composition on a carrier of size 1, 2, or the size-3 witness",
        "checks": [
            check(
                "no_model_of_size_1_or_2",
                size1_hit is False and size2_hit is False,
                "No total endomap and total composition on a carrier of size 1 or 2 meets the premises.",
            ),
            check(
                "size3_witness",
                witness and used == {0, 1, 2} and live.isdisjoint(null),
                "Carrier {0,1,2} meets the premises: u=1 and s(u)=2 are live, u·u=2 is live, u·s(u)=0 is null.",
            ),
        ],
        "surviving": (
            "Inside this comparison class, the premises use at least three values. "
            "The size-3 table shows the premises can hold."
        ),
    }


def build_receipt() -> dict:
    items = [
        q01_witnessing_trilemma(),
        q02_mutual_witnessing(),
        q03_unary_nullity(),
        q04_status_versus_algebra(),
        q05_pointed_symmetry(),
        q06_positive_collapse(),
        q07_recovery(),
        q08_total_difference(),
        q09_irrefl_premises(),
        q10_report_retention(),
        q11_two_ends(),
        q12_refinement_maps(),
        q13_minimality_scope(),
    ]
    extras = [extra_a12_plenum_schema(), extra_a14_three_mode()]
    receipt = {
        "schema": "eschaton_refutation_queue/1",
        "authority_effect": "none",
        "runner": "py -3.12 code/eschaton.py refutations",
        "lean_executed": False,
        "bound_note": "Q09 builds three explicit relations, the directed Boolean edge, and one isolated edge. It does not scan a carrier. The general substitution argument was inspected in derivations/PrimDiff.lean and was not recompiled.",
        "queue_count": len(items),
        "items": items,
        "additional_finite_checks": extras,
    }
    return receipt


def main():
    recorded = json.loads(HISTORICAL.read_bytes())
    replayed = build_receipt()
    # The queue was recorded before the dispatcher replaced its original launcher.
    if recorded.pop("runner") != "py -3 checks/refutation_queue.py":
        raise ValueError("unexpected historical runner")
    if replayed.pop("runner") != "py -3.12 code/eschaton.py refutations":
        raise ValueError("unexpected bundled runner")
    if recorded != replayed:
        raise ValueError("the replay differs from the historical receipt")
    print(f"Matched {len(replayed['items'])} queue items and "
          f"{len(replayed['additional_finite_checks'])} additional finite checks.")


if __name__ == "__main__":
    main()
