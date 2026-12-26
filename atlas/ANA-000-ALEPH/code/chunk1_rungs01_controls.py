"""Deterministic finite controls and countermodels for Chapters 1-2 (Rungs 0-1).

Python standard library only, zero mocks/stubs, zero fallback digests. Mirrors
the core structures in `GenesisAtlas.Ch01` and `GenesisAtlas.Ch02` and loads the
committed `atlas/papers/000_anomalon_cosmos/ANA-003-GEN/docs/decision_memory/` receipts directly from disk.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations, product
import json
import pathlib
from typing import Callable, Iterable, Sequence

PACK_ROOT = pathlib.Path(__file__).resolve().parents[2]
REPO_ROOT = next(
    p for p in PACK_ROOT.parents if (p / "experiments").is_dir()
)


# ---------------------------------------------------------------------------
# Ch. 1.1: `<>` Four-state parser split (GCA-C1-01, OWE-05 boundary)
# ---------------------------------------------------------------------------

FOUR_PARSE_STATES = ("missing", "empty_word", "literal_mark", "carrier_occurrence")


def parse_angle_bracket_four_states(raw: str | None) -> tuple[str, tuple[int, ...]]:
    """Map raw ingress into the four parser states; bare `<>` emits no carrier."""
    if raw is None:
        return ("missing", ())
    if raw == "":
        return ("empty_word", ())
    if raw == "<>":
        return ("literal_mark", ())
    # The annotations supply occurrence positions.
    if raw.startswith("<") and raw.endswith(">") and len(raw) > 2:
        tokens = raw[1:-1].split(",")
        if all(tok.strip() and "<" not in tok and ">" not in tok for tok in tokens):
            return ("carrier_occurrence", tuple(range(len(tokens))))
    raise ValueError(f"Malformed carrier annotation: {raw!r}")


# ---------------------------------------------------------------------------
# Ch. 1.2 & 1.3: Non-transitive quotients (`G3`, `nearCm`) & Q12 / L6 map check
# ---------------------------------------------------------------------------


def ind3(x: int, y: int) -> bool:
    """Three-point relation: 0~1, 1~2, reflexive and symmetric, not transitive."""
    return (x, y) not in {(0, 2), (2, 0)}


def near_cm(x: int, y: int, lengths: tuple[int, int, int] = (10, 11, 12), tol: int = 1) -> bool:
    """Bounded-tolerance measurement sameness (`|l(x) - l(y)| <= tol`)."""
    return abs(lengths[x] - lengths[y]) <= tol


def find_quotient_maps(
    n: int, rel: Callable[[int, int], bool]
) -> list[tuple[int, ...]]:
    """Exhaustively enumerate all `f : Fin n -> Fin n` with `rel(x,y) <-> f(x)=f(y)`."""
    valid: list[tuple[int, ...]] = []
    for f in product(range(n), repeat=n):
        if all(rel(x, y) == (f[x] == f[y]) for x in range(n) for y in range(n)):
            valid.append(f)
    return valid


def check_non_transitive_quotient_obstruction() -> dict[str, object]:
    """Verify `G3` and `nearCm` admit 0 quotient maps in `Fin 3 -> Fin 3`."""
    g3_maps = find_quotient_maps(3, ind3)
    cm_maps = find_quotient_maps(3, near_cm)
    eq_maps = find_quotient_maps(3, lambda x, y: x == y)
    const_maps = find_quotient_maps(3, lambda _x, _y: True)
    return {
        "total_maps": 27,
        "g3_valid_maps": g3_maps,
        "near_cm_valid_maps": cm_maps,
        "eq_valid_count": len(eq_maps),
        "const_valid_count": len(const_maps),
        "near_cm_witness_01": near_cm(0, 1),
        "near_cm_witness_12": near_cm(1, 2),
        "near_cm_witness_02": near_cm(0, 2),
    }


def preserves_update_and_separates(
    r: Sequence[int], g: Sequence[int] = (0, 2, 1), pair: tuple[int, int] = (1, 2)
) -> bool:
    """Q12 condition: separates `pair` and respects `g`-congruence on equal labels."""
    n = len(r)
    if r[pair[0]] == r[pair[1]]:
        return False
    return all(r[g[x]] == r[g[y]] for x in range(n) for y in range(n) if r[x] == r[y])


def check_grok_l6_map_invalidation(
    g: tuple[int, int, int] = (0, 2, 1), pair: tuple[int, int] = (1, 2)
) -> dict[str, object]:
    """Enumerate all 27 maps `Fin 3 -> Fin 3` for the Q12 `(0,0,1)` / `g=(0,2,1)` audit."""
    survivors = [
        f for f in product(range(3), repeat=3) if preserves_update_and_separates(f, g, pair)
    ]
    all_bijective = all(len(set(f)) == 3 for f in survivors)
    return {
        "total_maps": 27,
        "coarse_001_passes": preserves_update_and_separates((0, 0, 1), g, pair),
        "survivor_count": len(survivors),
        "survivors": survivors,
        "all_survivors_bijective": all_bijective,
    }


# ---------------------------------------------------------------------------
# Ch. 1 / Ch. 2 Boundary: Unpointed Decision Memory Census (L4 audit on real JSON)
# ---------------------------------------------------------------------------


def check_decision_memory_census(
    receipt_path: pathlib.Path | None = None,
    review_path: pathlib.Path | None = None,
    write_effects: frozenset[str] = frozenset({"APPLIED", "ACK_MISSING"}),
) -> dict[str, object]:
    """Recount the real committed Unpointed decision-memory histories (16 total, 13 Verified)."""
    dm_dir = REPO_ROOT / "atlas" / "papers" / "000_anomalon_cosmos" / "ANA-003-GEN" / "docs" / "decision_memory"
    rec_file = receipt_path or (dm_dir / "receipt.json")
    rev_file = review_path or (dm_dir / "reference_review.json")

    rec_data = json.loads(rec_file.read_text(encoding="utf-8"))
    rev_data = json.loads(rev_file.read_text(encoding="utf-8"))

    histories: dict[str, dict[str, str]] = {}
    histories.update(rec_data["histories"])
    histories.update(rev_data["new_histories"])

    verified = {name: row for name, row in histories.items() if row["finding"] == "Verified"}
    verified_writes = sorted(name for name, row in verified.items() if row["effect"] in write_effects)
    verified_nonwrites = sorted(name for name, row in verified.items() if row["effect"] not in write_effects)
    disagreeing_pairs = [
        (a, b)
        for a, b in combinations(sorted(verified), 2)
        if (a in verified_writes) != (b in verified_writes)
    ]

    return {
        "total_histories": len(histories),
        "verified_count": len(verified),
        "verified_write_names": verified_writes,
        "verified_write_count": len(verified_writes),
        "verified_nonwrite_count": len(verified_nonwrites),
        "disagreeing_verified_pairs_count": len(disagreeing_pairs),
    }


# ---------------------------------------------------------------------------
# Ch. 2.1: Constructive Finite Fiber Factorization
# ---------------------------------------------------------------------------


def solve_finite_factor(
    report: Sequence[object], answer: Sequence[object]
) -> tuple[bool, dict[object, object] | None]:
    """Constructive choice-free fiber factor on a finite domain `range(len(report))`."""
    if len(report) != len(answer):
        raise ValueError("report and answer must have equal domain length")
    factor: dict[object, object] = {}
    for rep, ans in zip(report, answer):
        if rep in factor and factor[rep] != ans:
            return (False, None)
        factor[rep] = ans
    return (True, factor)


def check_finite_fiber_factorization() -> dict[str, object]:
    """Verify `first_lost` collision vs. constructive `doubled_descends` factor."""
    domain = ((False, False), (False, True), (True, False), (True, True))
    mark_count = [int(a) + int(b) for a, b in domain]
    first_coord = [a for a, _ in domain]
    doubled = [2 * m for m in mark_count]
    ok_first, _ = solve_finite_factor(mark_count, first_coord)
    ok_doubled, fac_doubled = solve_finite_factor(mark_count, doubled)
    return {
        "first_lost_factors": ok_first,
        "doubled_descends_factors": ok_doubled,
        "doubled_factor_map": fac_doubled,
    }


# ---------------------------------------------------------------------------
# Ch. 2.3: Endpoint-Marking 5-Field Regime `(D, F, I, U, Q)` & Cost-2 Unary Minimum `(2, 1)`
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Regime:
    """5-field finite endpoint-marking regime mirroring `GenesisAtlas.Ch02.Regime`."""

    data: int
    forms: tuple[int, ...]
    insts: tuple[tuple[int, tuple[int, ...]], ...]
    rules: tuple[int, ...]
    reqs: tuple[tuple[int, int], ...]


R2L = Regime(data=2, forms=(), insts=(), rules=(), reqs=((0, 1),))

Item = tuple[object, ...]
DELTA_MARKED_ALPHA: tuple[Item, ...] = (("newForm", 1), ("newInst", 0, (0,)))
DELTA_MARKED_OMEGA: tuple[Item, ...] = (("newForm", 1), ("newInst", 0, (1,)))
DELTA_BL: tuple[Item, ...] = (("newForm", 2), ("newInst", 0, (0, 1)))
DELTA_BD: tuple[Item, ...] = (("newForm", 2), ("newInst", 0, (0, 0)))
DELTA_EXCHANGE: tuple[Item, ...] = (("newForm", 2), ("newInst", 0, (0, 1)), ("newInst", 0, (1, 0)))


def arity_sum(delta: Iterable[Item]) -> int:
    return sum(it[1] for it in delta if it[0] == "newForm")


def apply_item(r: Regime, it: Item) -> Regime | None:
    kind = it[0]
    if kind == "newDatum":
        return Regime(r.data + 1, r.forms, r.insts, r.rules, r.reqs)
    if kind == "newForm":
        a = int(it[1])
        if a >= 1:
            return Regime(r.data, r.forms + (a,), r.insts, r.rules, r.reqs)
        return None
    if kind == "newInst":
        f = int(it[1])
        args = tuple(int(x) for x in it[2])
        if 0 <= f < len(r.forms) and len(args) == r.forms[f] and all(0 <= x < r.data for x in args):
            if (f, args) in r.insts:
                return r
            return Regime(r.data, r.forms, r.insts + ((f, args),), r.rules, r.reqs)
        return None
    if kind == "newRuleAll":
        f = int(it[1])
        if 0 <= f < len(r.forms):
            if f in r.rules:
                return r
            return Regime(r.data, r.forms, r.insts, r.rules + (f,), r.reqs)
        return None
    raise ValueError(f"Unknown item kind: {kind!r}")


def apply_delta(r: Regime, delta: Sequence[Item]) -> Regime | None:
    cur: Regime | None = r
    for it in delta:
        if cur is None:
            return None
        cur = apply_item(cur, it)
    return cur


def separable(r: Regime, x: int, y: int) -> bool:
    slot_options = (None, *range(r.data))
    for form, arity in enumerate(r.forms):
        # A uniform rule makes every instance of this form derivable.
        if form in r.rules:
            continue
        for slots in product(slot_options, repeat=arity):
            if None not in slots:
                continue
            left = tuple(x if slot is None else slot for slot in slots)
            right = tuple(y if slot is None else slot for slot in slots)
            if ((form, left) in r.insts) != ((form, right) in r.insts):
                return True
    return False


def valid_response(r: Regime, x: int, y: int, delta: Sequence[Item]) -> bool:
    s = apply_delta(r, delta)
    if s is None or not separable(s, x, y):
        return False
    return all(separable(s, qx, qy) for qx, qy in r.reqs)


def _candidate_items() -> list[Item]:
    items: list[Item] = [("newDatum",)]
    items.extend(("newForm", a) for a in (0, 1, 2))
    items.append(("newInst", 0, ()))
    items.extend(("newInst", 0, (a,)) for a in range(3))
    items.extend(("newInst", 0, (a, b)) for a in range(2) for b in range(2))
    items.extend(("newInst", 1, (a,)) for a in range(2))
    items.extend(("newRuleAll", f) for f in (0, 1))
    return items


def check_u1_r2l_minimality() -> dict[str, object]:
    """Enumerate the bounded item menu and replay the named Lean witnesses."""
    cands = _candidate_items()
    cost0_valid = valid_response(R2L, 0, 1, ())
    cost1_valid = [[it] for it in cands if valid_response(R2L, 0, 1, [it])]
    cost2_arity_le1_valid = [
        (a, b)
        for a in cands
        for b in cands
        if arity_sum((a, b)) <= 1 and valid_response(R2L, 0, 1, (a, b))
    ]
    cost2_arity2_valid = [
        (a, b)
        for a in cands
        for b in cands
        if arity_sum((a, b)) == 2 and valid_response(R2L, 0, 1, (a, b))
    ]
    reversed_res = apply_delta(R2L, (("newInst", 0, (0,)), ("newForm", 1)))
    erased_state = apply_delta(R2L, DELTA_MARKED_ALPHA + (("newRuleAll", 0),))
    erased_separable = None if erased_state is None else separable(erased_state, 0, 1)
    exchange_valid = valid_response(R2L, 0, 1, DELTA_EXCHANGE)
    exchange_cost = (len(DELTA_EXCHANGE), arity_sum(DELTA_EXCHANGE))

    # Distinct from symmetric endpoint exchange: markedAlpha satisfies one-slot asymmetric requirement
    marked_alpha_state = apply_delta(R2L, DELTA_MARKED_ALPHA)
    marked_alpha_insts = None if marked_alpha_state is None else marked_alpha_state.insts

    return {
        "cost0_valid": cost0_valid,
        "cost1_valid_count": len(cost1_valid),
        "cost2_arity_le1_valid": cost2_arity_le1_valid,
        "cost2_arity_le1_matches_marked_alternatives": set(cost2_arity_le1_valid) == {DELTA_MARKED_ALPHA, DELTA_MARKED_OMEGA},
        "delta_bl_valid": valid_response(R2L, 0, 1, DELTA_BL),
        "delta_bd_valid": valid_response(R2L, 0, 1, DELTA_BD),
        "cost2_arity2_valid_count": len(cost2_arity2_valid),
        "reversed_order_returns_none": reversed_res is None,
        "erased_separable": erased_separable,
        "exchange_valid": exchange_valid,
        "exchange_cost": exchange_cost,
        "marked_alpha_insts": marked_alpha_insts,
    }


# ---------------------------------------------------------------------------
# Ch. 2.4: `BypassContact` Occasion-Bound Warrant vs. Orbit Coverage
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BypassContact:
    covered: bool
    bypass_loaded: bool
    bypass_reported: bool
    named_peer: bool
    current_sample: bool
    released_by_choice: bool
    selected_present: bool

    def bypass_terms(self) -> bool:
        return self.covered and (not self.bypass_loaded or self.bypass_reported)

    def warrants_answered(self) -> bool:
        return (self.bypass_terms() and self.selected_present and self.named_peer
                and self.current_sample and self.released_by_choice)

    def warrants_orbit(self) -> bool:
        return self.covered


BYPASS_MODELS: dict[str, BypassContact] = {
    "live_wired": BypassContact(True, False, False, True, True, True, True),
    "tapped": BypassContact(True, False, False, False, True, True, True),
    "cue_stroke": BypassContact(True, False, False, True, True, False, True),
    "replay": BypassContact(True, True, False, True, False, False, False),
    "disjoint": BypassContact(True, False, False, False, False, False, False),
}


def check_bypass_contact_defeats() -> dict[str, object]:
    """Evaluate `live_wired` and all 4 BypassContact defeat witnesses."""
    return {
        name: {
            "warrants_answered": model.warrants_answered(),
            "warrants_orbit": model.warrants_orbit(),
        }
        for name, model in BYPASS_MODELS.items()
    }
