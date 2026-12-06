"""Deterministic finite controls and countermodels for Chapters 1-2 (Rungs 0-1).

Python standard library only, zero mocks/stubs, zero fallback digests. Mirrors
the core structures in `GenesisAtlas.Ch01` and `GenesisAtlas.Ch02` and loads the
committed `000_u0_eschaton/decision_memory/` receipts directly from disk.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations, product
import json
import pathlib
from typing import Callable, Iterable, Sequence

PACK_ROOT = pathlib.Path(__file__).resolve().parents[2]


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
    # Explicitly annotated carrier occurrence format `<x,y,...>` with distinct tokens
    if raw.startswith("<") and raw.endswith(">") and len(raw) > 2:
        tokens = tuple(i for i, tok in enumerate(raw[1:-1].split(",")) if tok.strip())
        if tokens:
            return ("carrier_occurrence", tokens)
    return ("empty_word", ())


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
# Ch. 1 / Ch. 2 Boundary: U0 Decision Memory Census (L4 audit on real JSON)
# ---------------------------------------------------------------------------


def check_u0_decision_memory_census(
    receipt_path: pathlib.Path | None = None,
    review_path: pathlib.Path | None = None,
    write_effects: frozenset[str] = frozenset({"APPLIED", "ACK_MISSING"}),
) -> dict[str, object]:
    """Recount the real committed U0 decision-memory histories (16 total, 13 Verified)."""
    dm_dir = PACK_ROOT / "000_u0_eschaton" / "decision_memory"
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
# Ch. 2.3: U1 5-Field Regime `(D, F, I, U, Q)` & Cost-2 Unary Minimum `(2, 1)`
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Regime:
    """5-field finite U1 regime mirroring `GenesisAtlas.Ch02.Regime`."""

    data: int
    forms: tuple[int, ...]
    insts: tuple[tuple[int, tuple[int, ...]], ...]
    rules: tuple[tuple[int, int, int], ...]
    reqs: tuple[tuple[int, int], ...]


R2L = Regime(data=2, forms=(), insts=(), rules=(), reqs=((0, 1),))

Item = tuple[object, ...]
DELTA_U0: tuple[Item, ...] = (("newForm", 1), ("newInst", 0, (0,)))
DELTA_U1: tuple[Item, ...] = (("newForm", 1), ("newInst", 0, (1,)))
DELTA_BL: tuple[Item, ...] = (("newForm", 2), ("newInst", 0, (0, 1)))
DELTA_BD: tuple[Item, ...] = (("newForm", 2), ("newInst", 0, (1, 0)))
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
        if f < len(r.forms) and len(args) == r.forms[f] and all(x < r.data for x in args):
            return Regime(r.data, r.forms, r.insts + ((f, args),), r.rules, r.reqs)
        return None
    if kind == "newRuleAll":
        f = int(it[1])
        if f < len(r.forms):
            n = r.data
            new_rules = tuple((f, c, d) for c in range(n) for d in range(n))
            return Regime(r.data, r.forms, r.insts, r.rules + new_rules, r.reqs)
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
    for f, args in r.insts:
        arity = len(args)
        slot_opts: list[int | None] = [None, *range(r.data)]
        for p_idx in range(arity):
            for vals in product(slot_opts, repeat=arity):
                if vals[p_idx] is not None:
                    continue
                ex = eval_ctx_lean(r, f, args, p_idx, vals, x)
                ey = eval_ctx_lean(r, f, args, p_idx, vals, y)
                if ex != ey:
                    return True
    return False


def eval_ctx_lean(
    r: Regime, f: int, args: tuple[int, ...], p_idx: int, vals: tuple[int | None, ...], d: int
) -> bool:
    if any((f, i, j) in r.rules for i in range(len(args)) for j in range(len(args))):
        return False
    if p_idx >= len(args):
        return False
    for pos in range(len(args)):
        val = vals[pos]
        if val is None:
            if pos == p_idx:
                if args[pos] != d:
                    return False
            else:
                return False
        else:
            if args[pos] != val:
                return False
    return True


def valid_response(r: Regime, x: int, y: int, delta: Sequence[Item]) -> bool:
    s = apply_delta(r, delta)
    if s is None or not separable(s, x, y):
        return False
    return all(separable(s, qx, qy) for qx, qy in s.reqs)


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
    """Exhaustively check R2L cost-1 impossibility, (2,1) unary uniqueness, erasure, & (3,2)."""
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
    erased_state = apply_delta(R2L, DELTA_U0 + (("newRuleAll", 0),))
    erased_separable = None if erased_state is None else separable(erased_state, 0, 1)
    exchange_valid = valid_response(R2L, 0, 1, DELTA_EXCHANGE)
    exchange_cost = (len(DELTA_EXCHANGE), arity_sum(DELTA_EXCHANGE))

    # Distinct from symmetric endpoint exchange: U0 satisfies one-slot asymmetric requirement
    u0_state = apply_delta(R2L, DELTA_U0)
    u0_insts = None if u0_state is None else u0_state.insts

    return {
        "cost0_valid": cost0_valid,
        "cost1_valid_count": len(cost1_valid),
        "cost2_arity_le1_valid": cost2_arity_le1_valid,
        "cost2_arity_le1_matches_u0_u1": set(cost2_arity_le1_valid) == {DELTA_U0, DELTA_U1},
        "delta_bl_valid": valid_response(R2L, 0, 1, DELTA_BL),
        "delta_bd_valid": valid_response(R2L, 0, 1, DELTA_BD),
        "cost2_arity2_valid_count": len(cost2_arity2_valid),
        "reversed_order_returns_none": reversed_res is None,
        "erased_separable": erased_separable,
        "exchange_valid": exchange_valid,
        "exchange_cost": exchange_cost,
        "u0_insts": u0_insts,
    }


# ---------------------------------------------------------------------------
# Ch. 2.4: `BypassContact` Occasion-Bound Warrant vs. Orbit Coverage
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BypassContact:
    wire_intact: bool
    live_phase: bool
    bound_to_this_sample: bool
    bound_to_this_choice: bool
    orbit_covered: bool

    def warrants_answered(self) -> bool:
        return (
            self.wire_intact
            and self.live_phase
            and self.bound_to_this_sample
            and self.bound_to_this_choice
        )

    def warrants_orbit(self) -> bool:
        return self.orbit_covered


BYPASS_MODELS: dict[str, BypassContact] = {
    "live_wired": BypassContact(True, True, True, True, True),
    "tapped": BypassContact(False, True, True, True, True),
    "cue_stroke": BypassContact(True, False, True, True, True),
    "replay": BypassContact(True, True, False, True, True),
    "disjoint": BypassContact(True, True, True, False, True),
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
