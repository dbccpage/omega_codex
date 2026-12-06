"""Finite chain from containerless comparison through the lift/capacity fence.

Each public function computes a finite witness. Later functions call earlier ones.
Prose loci are line numbers in the copied ``jeremys_insanity.md``.
Declaration names are the copied Lean declarations those witnesses instantiate.
AuthorityEffect: None. These functions do not read or write files.
"""

from __future__ import annotations

from itertools import combinations


def bit_difference(x, y):
    if x not in (0, 1) or y not in (0, 1):
        raise ValueError("comparison carrier is {0, 1}")
    return 0 if x == y else 1


def bit_zero(readout):
    return readout == 0


def bit_sameness(x, y):
    return bit_zero(bit_difference(x, y))


def compare_bits():
    """Sameness and NoSameness on the two-point carrier."""
    pairs = {}
    apart = {}
    for x in (0, 1):
        for y in (0, 1):
            same = bit_sameness(x, y)
            pairs[(x, y)] = same
            apart[(x, y)] = not same
    return {
        "sameness": pairs,
        "no_sameness": apart,
        "diagonal_zero": all(pairs[(x, x)] for x in (0, 1)),
    }


def forces_inequality(diagonal_zero, apart, host_equal):
    """ne_of_noSameness, refused when diagonal zero fails."""
    if not diagonal_zero or not apart:
        return "not_forced"
    if host_equal:
        return "contradiction"
    return "unequal"


def inequality_from_no_sameness():
    compared = compare_bits()
    x, y = 0, 1
    verdict = forces_inequality(
        compared["sameness"][(x, x)],
        compared["no_sameness"][(x, y)],
        x == y,
    )
    return {"pair": (x, y), "verdict": verdict, "diagonal_zero": compared["diagonal_zero"]}


def diag_zero_failure():
    """Unit carrier, constant readout, zero predicate always false."""

    def difference(_x, _y):
        return ()

    def zero(_readout):
        return False

    left = ()
    right = ()
    apart = not zero(difference(left, right))
    host_equal = left == right
    diagonal = zero(difference(left, left))
    return {
        "no_sameness": apart,
        "host_equal": host_equal,
        "diagonal_zero": diagonal,
        "verdict": forces_inequality(diagonal, apart, host_equal),
    }


def tri_rel(x, y):
    if x not in (0, 1, 2) or y not in (0, 1, 2):
        raise ValueError("triRel carrier is {0, 1, 2}")
    return x == y or (x, y) in {(0, 1), (1, 0), (1, 2), (2, 1)}


def quotient_blocked():
    """Reflexive symmetric triRel forces 0 ~ 2 and also refuses 0 ~ 2."""
    compared = compare_bits()
    refl = all(tri_rel(i, i) for i in (0, 1, 2))
    symm = all(tri_rel(i, j) is tri_rel(j, i) for i in (0, 1, 2) for j in (0, 1, 2))
    link_01 = tri_rel(0, 1)
    link_12 = tri_rel(1, 2)
    apart_02 = not tri_rel(0, 2)
    small_label_hits = []
    for label_count in (1, 2, 3):
        found = False
        for code in range(label_count ** 3):
            labels = []
            cursor = code
            for _ in range(3):
                labels.append(cursor % label_count)
                cursor //= label_count
            agrees = True
            for i in (0, 1, 2):
                for j in (0, 1, 2):
                    if (labels[i] == labels[j]) is not tri_rel(i, j):
                        agrees = False
            if agrees:
                found = True
                break
        small_label_hits.append(found)
    return {
        "uses_diagonal_term": compared["diagonal_zero"],
        "reflexive": refl,
        "symmetric": symm,
        "linked": link_01 and link_12,
        "apart_0_2": apart_02,
        "blocked": refl and symm and link_01 and link_12 and apart_02,
        "small_label_maps_exist": small_label_hits,
    }


def no_single_report():
    """Separated targets under equality admit no common report in the checked set."""
    blocked = quotient_blocked()
    targets = ("blue", "red")

    def same(a, b):
        return a == b

    candidates = ("blue", "red", "black")
    hits = [item for item in candidates if same(item, targets[0]) and same(item, targets[1])]
    return {
        "uses_blocked_transitivity_gap": blocked["blocked"],
        "targets_apart": not same(*targets),
        "symmetric": all(same(a, b) is same(b, a) for a in targets for b in targets),
        "hits": hits,
    }


def static_obstruction():
    """Same report, different demand: search the one-point report alphabet."""
    report = no_single_report()
    states = (0, 1)
    rep = {0: 0, 1: 0}
    need = {0: 0, 1: 1}
    pairs = [
        (x, y)
        for x in states
        for y in states
        if rep[x] == rep[y] and need[x] != need[y]
    ]
    survivors = []
    for image in (0, 1):
        if all(image == need[state] for state in states):
            survivors.append(image)
    return {
        "uses_separated_targets": report["hits"] == [],
        "pairs": pairs,
        "decoders": survivors,
    }


def dynamic_predictor_blocked():
    observed = static_obstruction()
    rep = {0: 0, 1: 0, 2: 1}
    step = {(0, 0): 0, (1, 0): 2}
    same_now = rep[0] == rep[1]
    next_reports = (rep[step[(0, 0)]], rep[step[(1, 0)]])
    survivors = []
    for predicted in sorted(set(rep.values())):
        if predicted == next_reports[0] and predicted == next_reports[1]:
            survivors.append(predicted)
    return {
        "uses_static_pairs": observed["pairs"] != [],
        "same_now": same_now,
        "next_reports": next_reports,
        "predictors": survivors,
    }


def triangle_gluing():
    dynamic = dynamic_predictor_blocked()
    edges = ((0, 1), (1, 2), (2, 0))
    local = []
    for left, right in edges:
        found = False
        for mask in range(8):
            color = [(mask >> index) & 1 for index in range(3)]
            if color[left] != color[right]:
                found = True
                break
        local.append(found)
    global_hits = []
    for mask in range(8):
        color = [(mask >> index) & 1 for index in range(3)]
        if color[0] != color[1] and color[1] != color[2] and color[2] != color[0]:
            global_hits.append(color)
    return {
        "uses_dynamic_block": dynamic["predictors"] == [],
        "each_edge": local,
        "global_colorings": global_hits,
    }


def lawful_zero_cost_reallocation():
    """Idle Bool capacity, added glyphs 0, section and prior-separation check."""
    gluing = triangle_gluing()
    expressions = (0, 1)

    def old_rep(_state):
        return 0

    def new_rep(state):
        return state

    def embed(expr):
        return expr

    def retract(expr):
        if expr in expressions:
            return expr
        return None

    section = [retract(embed(expr)) for expr in expressions]
    prior_ok = True
    for left in expressions:
        for right in expressions:
            if old_rep(left) != old_rep(right) and new_rep(left) == new_rep(right):
                prior_ok = False
    image = {embed(expr) for expr in expressions}
    return {
        "uses_gluing_block": gluing["global_colorings"] == [],
        "added_glyphs": 0,
        "section": section,
        "preserves_prior": prior_ok,
        "new_separates": new_rep(0) != new_rep(1),
        "zero_cost_surjective": image == set(expressions),
        "retract": retract,
    }


def retract_off_image():
    lift = lawful_zero_cost_reallocation()
    return {
        "uses_section": lift["section"] == [0, 1],
        "old": lift["retract"](0),
        "off_image": lift["retract"]("z"),
    }


def zero_cost_unit_to_bool_blocked():
    lift = lawful_zero_cost_reallocation()
    constant_maps = (False, True)
    surjections = [image for image in constant_maps if {image} == {False, True}]
    return {
        "uses_zero_cost_surjection": lift["zero_cost_surjective"],
        "surjections": surjections,
    }


def constant_report_does_not_resolve():
    observed = static_obstruction()
    states = (False, True)
    rep = {state: () for state in states}
    need = {False: False, True: True}
    colliding = [
        (left, right)
        for left in states
        for right in states
        if rep[left] == rep[right] and need[left] != need[right]
    ]
    return {
        "uses_static_decoder_failure": observed["decoders"] == [],
        "colliding_pairs": colliding,
        "resolves": colliding == [],
    }


def bit_report(index, width):
    if width <= 0:
        raise ValueError("width")
    if index < 0:
        raise ValueError("index")
    return index % width


def first_collision(domain, report):
    for left, right in combinations(range(domain), 2):
        if report(left) == report(right):
            return (left, right)
    return None


def pigeonhole_obstruction(width=2):
    observed = constant_report_does_not_resolve()
    domain = width + 1
    report = lambda index: bit_report(index, width)
    pair = first_collision(domain, report)
    survivors = 0
    table_count = domain ** width
    for code in range(table_count):
        table = []
        cursor = code
        for _ in range(width):
            table.append(cursor % domain)
            cursor //= domain
        if all(table[report(index)] == index for index in range(domain)):
            survivors += 1
    return {
        "uses_unresolved_constant_report": observed["resolves"] is False,
        "width": width,
        "pair": pair,
        "decoders": survivors,
    }


def capacity_lower_bound(demand_count=3):
    if demand_count < 1:
        raise ValueError("demand_count")
    pigeon = pigeonhole_obstruction(demand_count - 1)
    identity_codes = {index for index in range(demand_count)}
    return {
        "task": "separate a finite set of demands by reports that inject into a finite code set",
        "comparison_class": "functions from a set of that size into Fin(cap)",
        "cost_measure": "cap, the number of expression codes available at the stage",
        "lower_bound": demand_count,
        "failing_capacity": demand_count - 1,
        "collision": pigeon["pair"],
        "identity_code_count": len(identity_codes),
        "used_pigeonhole": pigeon["pair"],
    }


def fixed_length_glyph_floor():
    """cap(g) = g instance, plus the variable-length word witness on {a}."""
    cap = capacity_lower_bound(3)
    start_glyphs = 1
    words = ("a", "aa", "aaa")
    used = set()
    for word in words:
        used.update(word)
    fresh = used - {"a"}
    return {
        "task": cap["task"],
        "comparison_class": "one-glyph reports under cap(g)=g, and the words a, aa, aaa",
        "cost_measure": "added glyphs when cap(g)=g; fresh glyph types in the word encoding",
        "lower_bound": cap["lower_bound"],
        "failing_capacity": cap["failing_capacity"],
        "start_glyphs": start_glyphs,
        "added_glyphs": cap["lower_bound"] - start_glyphs,
        "collision": cap["collision"],
        "words": words,
        "word_fresh_glyph_types": len(fresh),
    }


RECEIPT_ROWS = (
    ("current", "Verified", "APPLIED"),
    ("liv_reendorses", "Verified", "APPLIED"),
    ("concern_only", "Verified", "APPLIED"),
    ("missing_ack", "Verified", "ACK_MISSING"),
    ("liv_withdraws", "Verified", "WITHHELD"),
    ("both_withdraw", "Verified", "WITHHELD"),
    ("both_then_liv", "Verified", "WITHHELD"),
    ("grant_revoked", "Verified", "WITHHELD"),
    ("wrong_target", "Verified", "WITHHELD"),
    ("shared_allowance", "Verified", "WITHHELD"),
    ("bad_evidence", "Verified", "WITHHELD"),
    ("wrong_reference", "Verified", "WITHHELD"),
    ("question_revision", "Verified", "REVISION_REQUIRED"),
    ("candidate_changes", "InvalidateAndRecheck", "WITHHELD"),
    ("source_changes", "InvalidateAndRecheck", "WITHHELD"),
    ("policy_changes", "InvalidateAndRecheck", "REVISION_REQUIRED"),
)

WRITE_EFFECTS = frozenset({"APPLIED", "ACK_MISSING"})


def verified_label_split(rows=RECEIPT_ROWS):
    """Same finding label, disagreeing write effect. Uses the static-obstruction shape."""
    observed = static_obstruction()
    verified = [row for row in rows if row[1] == "Verified"]

    def wrote(effect):
        return effect in WRITE_EFFECTS

    pairs = [
        (left[0], right[0])
        for left, right in combinations(verified, 2)
        if wrote(left[2]) != wrote(right[2])
    ]
    writers = [row for row in verified if wrote(row[2])]
    return {
        "uses_static_decoder_failure": observed["decoders"] == [],
        "verified": len(verified),
        "writers": len(writers),
        "pairs": pairs,
    }


LINKS = (
    {
        "id": "compare",
        "prose_line": 35,
        "math": "Sameness(x, y) holds exactly when Z(D(x, y)) on {0, 1} with D = 0 iff x = y and Z = (readout = 0).",
        "lean": ("Sameness", "NoSameness"),
        "function": "compare_bits",
    },
    {
        "id": "inequality",
        "prose_line": 43,
        "math": "Diagonal zero and NoSameness(0, 1) force the host inequality 0 ≠ 1.",
        "lean": ("ne_of_noSameness",),
        "function": "inequality_from_no_sameness",
    },
    {
        "id": "diagonal_failure",
        "prose_line": 43,
        "math": "On Unit, Z always false gives NoSameness((), ()) while () = (). Inequality is not forced.",
        "lean": ("diag_zero_failure_countermodel",),
        "function": "diag_zero_failure",
    },
    {
        "id": "quotient",
        "prose_line": 44,
        "math": "triRel is reflexive and symmetric, links 0~1 and 1~2, and refuses 0~2, so no label map represents it.",
        "lean": ("triRel", "non_transitive_blocks_quotient"),
        "function": "quotient_blocked",
    },
    {
        "id": "single_report",
        "prose_line": 51,
        "math": "Under equality, no checked report is the same as both blue and red.",
        "lean": ("no_single_report_matches_separated_targets",),
        "function": "no_single_report",
    },
    {
        "id": "static",
        "prose_line": 77,
        "math": "Reports 0, 0 and needs 0, 1 leave no decoder on the one-point report alphabet.",
        "lean": ("Obstruction", "not_eliminable_of_obstruction"),
        "function": "static_obstruction",
    },
    {
        "id": "dynamic",
        "prose_line": 82,
        "math": "Equal current reports and unequal next reports leave no static next predictor.",
        "lean": ("no_static_next_predictor",),
        "function": "dynamic_predictor_blocked",
    },
    {
        "id": "triangle",
        "prose_line": 83,
        "math": "Each triangle edge has a 2-coloring and the eight global assignments do not.",
        "lean": ("triangle_local_edges_valid_but_no_global_2coloring",),
        "function": "triangle_gluing",
    },
    {
        "id": "lift",
        "prose_line": 115,
        "math": "A zero-glyph reallocation has a section, keeps prior separations, and separates Bool by the identity report.",
        "lean": ("LawfulLift", "LawfulLift.sectionLaw", "LawfulLift.preservesPrior"),
        "function": "lawful_zero_cost_reallocation",
    },
    {
        "id": "off_image",
        "prose_line": 113,
        "math": "Retract returns the old expression and returns none off the embedded image.",
        "lean": ("LawfulLift.retract_off_image_none",),
        "function": "retract_off_image",
    },
    {
        "id": "unit_bool",
        "prose_line": 115,
        "math": "Neither constant map Unit → Bool is surjective, so a zero-glyph lift cannot supply Bool.",
        "lean": ("no_zeroCost_lift_unit_to_bool",),
        "function": "zero_cost_unit_to_bool_blocked",
    },
    {
        "id": "resolves",
        "prose_line": 127,
        "math": "A constant Unit report on Bool does not resolve the identity demand.",
        "lean": ("resolves_blocks_constant_report_on_bool",),
        "function": "constant_report_does_not_resolve",
    },
    {
        "id": "pigeonhole",
        "prose_line": 103,
        "math": "Every map Fin(n+1) → Fin n collides, and no decoder recovers the identity demand.",
        "lean": ("fin_pigeonhole", "bounded_capacity_forces_obstruction"),
        "function": "pigeonhole_obstruction",
    },
    {
        "id": "capacity",
        "prose_line": 103,
        "math": "Separating m demands requires cap ≥ m. cap = m - 1 collides; the identity uses m codes.",
        "lean": ("HasCapacity", "capacity_lower_bound_of_resolves"),
        "function": "capacity_lower_bound",
    },
    {
        "id": "glyph_floor",
        "prose_line": 103,
        "math": "Under cap(g) = g, three demands from one glyph need two added glyphs. Words a, aa, aaa use no fresh type.",
        "lean": ("HasCapacity", "capacity_lower_bound_of_resolves"),
        "function": "fixed_length_glyph_floor",
    },
    {
        "id": "receipt_split",
        "prose_line": 79,
        "math": "On the 16-history fixture, Verified does not decide whether the record was written.",
        "lean": ("Obstruction", "not_eliminable_of_obstruction"),
        "function": "verified_label_split",
    },
)

_FUNCTIONS = {
    "compare_bits": compare_bits,
    "inequality_from_no_sameness": inequality_from_no_sameness,
    "diag_zero_failure": diag_zero_failure,
    "quotient_blocked": quotient_blocked,
    "no_single_report": no_single_report,
    "static_obstruction": static_obstruction,
    "dynamic_predictor_blocked": dynamic_predictor_blocked,
    "triangle_gluing": triangle_gluing,
    "lawful_zero_cost_reallocation": lawful_zero_cost_reallocation,
    "retract_off_image": retract_off_image,
    "zero_cost_unit_to_bool_blocked": zero_cost_unit_to_bool_blocked,
    "constant_report_does_not_resolve": constant_report_does_not_resolve,
    "pigeonhole_obstruction": pigeonhole_obstruction,
    "capacity_lower_bound": capacity_lower_bound,
    "fixed_length_glyph_floor": fixed_length_glyph_floor,
    "verified_label_split": verified_label_split,
}


def run_chain():
    """Call each shipped function in order. Each later function calls earlier ones."""
    steps = []
    for link in LINKS:
        steps.append(
            {
                "id": link["id"],
                "prose_line": link["prose_line"],
                "math": link["math"],
                "lean": link["lean"],
                "function": link["function"],
                "value": _FUNCTIONS[link["function"]](),
            }
        )
    return steps
