# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll
# AuthorityEffect: None.
#
# Integer replay of declared schedule carriers and finite query checks.
# Canonical H1 exposure and the torus/Pfaffian replay stay in
# omega_engine_majorana.engines.finite_readout.
# Canonical H2 statements stay in QcLimitsSchedules.lean and
# qc_limits_schedule.rs. The margins here recompute that arithmetic.
# A sufficient stop is not a necessary condition and not a device law.
# Enumeration of unique-mark search stops at n = 6.

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from omega_engine_majorana.engines.finite_readout import (
    MissingReadoutTerm,
    algebraic_parity_or_refuse,
    exposure_dominated,
    m_r6_bridge_or_refuse,
    quarter,
    sixteenth,
    torus_closed_split,
)


class NotDerived(Exception):
    def __init__(self, reason: str) -> None:
        self.reason = reason
        super().__init__(reason)


def _nat(value: object, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} requires a non-negative int, got {type(value).__name__}")
    if value < 0:
        raise ValueError(f"{name} requires a non-negative int, got {value}")
    return value


@dataclass(frozen=True)
class NodeCheck:
    node_id: str
    statement_id: str
    computed_status: str
    detail: tuple


@dataclass(frozen=True)
class H2Account:
    """Same integers as `H2Account` in QcLimitsSchedules.lean. Not a cryostat record."""

    n: int
    d: int
    b_dec: int
    lambda_burst: int
    depth: int
    p_cool: int

    def __post_init__(self) -> None:
        for name in ("n", "d", "b_dec", "lambda_burst", "depth", "p_cool"):
            _nat(getattr(self, name), name)


def repair_slots(account: H2Account) -> int:
    """Lean `Nat` division `(d - 1) / 2`. Not `repair_capacity_from_distance`, which errors at 0."""
    if account.d == 0:
        return 0
    return (account.d - 1) // 2


def decoder_margin(account: H2Account) -> int:
    syndrome = account.n * account.d
    burst = account.lambda_burst * account.depth
    return account.b_dec * repair_slots(account) - syndrome * burst


def cooling_margin(account: H2Account) -> int:
    return account.p_cool - account.n * account.depth


def h2_sufficient_stop(account: H2Account) -> bool:
    return decoder_margin(account) < 0 or cooling_margin(account) < 0


def d2_burst() -> H2Account:
    return H2Account(4, 2, 8, 1, 1, 100)


def d2_idle() -> H2Account:
    return H2Account(4, 2, 8, 0, 1, 100)


def d31_idle() -> H2Account:
    return H2Account(4, 31, 8, 0, 1, 100)


def d7_heavy() -> H2Account:
    return H2Account(8, 7, 1, 2, 4, 1000)


def cool_short() -> H2Account:
    return H2Account(4, 31, 100, 0, 5, 1)


def named_accounts_for_distance(distance: object) -> tuple[H2Account, ...]:
    d = _nat(distance, "distance")
    if d == 15:
        raise NotDerived("d_15_is_not_an_account")
    found = tuple(account for account in _named_accounts() if account.d == d)
    if not found:
        raise NotDerived(f"no_named_account_for_{d}")
    return found


def _named_accounts() -> tuple[H2Account, ...]:
    return (d2_burst(), d2_idle(), d31_idle(), d7_heavy(), cool_short())


def unordered_pairs(terminals: object) -> int:
    m = _nat(terminals, "terminals")
    return m * (m - 1) // 2


def bit(flag: bool) -> int:
    if not isinstance(flag, bool):
        raise TypeError("bit requires bool")
    return 1 if flag else 0


def certificate_holds(claimed_weight: object, claimed_odd: bool, a: bool, b: bool, c: bool) -> bool:
    """Recomputes weight and parity. The claim is an input, not a stored verdict."""
    weight = _nat(claimed_weight, "claimed_weight")
    if not isinstance(claimed_odd, bool):
        raise TypeError("claimed_odd requires bool")
    got_weight = bit(a) + bit(b) + bit(c)
    got_odd = (bit(a) + bit(b) + bit(c)) % 2 == 1
    return got_weight == weight and got_odd == claimed_odd


def even_weight(a: bool, b: bool) -> bool:
    return (bit(a) + bit(b)) % 2 == 0


def counting_bound_suffices(domain: object, budget: object) -> bool:
    """Returns whether the budget is at least n - 1. The off-mark move is not executed."""
    n = _nat(domain, "domain")
    queries = _nat(budget, "budget")
    if n < 1:
        raise ValueError(f"domain requires n >= 1, got {n}")
    return queries >= n - 1


def some_strategy_works(domain: object, budget: object) -> bool:
    """Recurses only on misses. Stops at n = 6."""
    n = _nat(domain, "domain")
    queries = _nat(budget, "budget")
    if n < 1:
        raise ValueError(f"domain requires n >= 1, got {n}")
    if n > 6:
        raise NotDerived("enumeration_ceiling_n_6")

    def wins(remaining: frozenset[int], left: int) -> bool:
        if len(remaining) <= 1:
            return True
        if left <= 0:
            return False
        return any(wins(remaining - {index}, left - 1) for index in remaining)

    return wins(frozenset(range(n)), queries)


def enumeration_matches_counting_bound(domain: object) -> bool:
    n = _nat(domain, "domain")
    if n < 1:
        raise ValueError(f"domain requires n >= 1, got {n}")
    if n > 6:
        raise NotDerived("enumeration_ceiling_n_6")
    for budget in range(0, n + 1):
        if some_strategy_works(n, budget) != counting_bound_suffices(n, budget):
            return False
    return True


_HADAMARD_K = ((1, 1), (1, -1))
_PAULI_X = ((0, 1), (1, 0))
_PAULI_Z = ((1, 0), (0, -1))


def _mul2(left: tuple, right: tuple) -> tuple:
    return tuple(
        tuple(sum(left[i][t] * right[t][j] for t in range(2)) for j in range(2))
        for i in range(2)
    )


def _born(vector: tuple) -> tuple[Fraction, Fraction]:
    norm = vector[0] * vector[0] + vector[1] * vector[1]
    return (Fraction(vector[0] * vector[0], norm), Fraction(vector[1] * vector[1], norm))


def hadamard_integer_on_zero() -> tuple[Fraction, Fraction]:
    """Born weights of K applied to (1, 0)."""
    image = tuple(sum(_HADAMARD_K[i][j] * (1, 0)[j] for j in range(2)) for i in range(2))
    return _born(image)


def computational_zero_weights() -> tuple[Fraction, Fraction]:
    return _born((1, 0))


def mub6_status(proposed: object) -> None:
    if proposed is None:
        raise NotDerived("no_mub_derivation")
    raise NotDerived("proposed_value_is_not_a_derivation")


BARRIER_NAMES = ("relativization", "natural_proofs", "algebrization")


def barrier_status(name: str, proof: object) -> None:
    if name not in BARRIER_NAMES:
        raise ValueError(name)
    if proof is not None:
        raise NotDerived(f"{name}_caller_object_not_checked")
    raise NotDerived(name)


def factoring_in_p(poly_time_record: object) -> bool:
    if poly_time_record is None:
        return False
    raise NotDerived("record_not_checked")


def device_failure_changes_factoring(device_failed: bool, record: object) -> bool:
    if not isinstance(device_failed, bool):
        raise TypeError("device_failed requires bool")
    return factoring_in_p(record)


def quantum_query_lower_bound(domain: object) -> None:
    size = _nat(domain, "domain")
    if size == 0:
        raise ValueError("domain requires n >= 1, got 0")
    raise NotDerived("quantum_query_lower_bound_not_derived")


def phase_precision_ceiling(record: object) -> None:
    """H2-03 asks for a phase resolution tied to cooling. This module has no such record."""
    if record is None:
        raise NotDerived("no_phase_resolution_in_this_module")
    raise NotDerived("phase_record_not_checked")


def matrix_cell(witness: object) -> str:
    if witness is None:
        return "OPEN"
    raise NotDerived(type(witness).__name__)


def regime_row(witnesses: tuple[object, object, object]) -> tuple[str, str, str]:
    if len(witnesses) != 3:
        raise ValueError("three regime columns")
    return tuple(matrix_cell(witness) for witness in witnesses)  # type: ignore[return-value]


def one_verdict(cells: tuple[str, str, str]) -> None:
    raise NotDerived("three_cells_are_not_one_verdict:" + ",".join(cells))


def _catch_not_derived(node_id: str, statement_id: str, call) -> NodeCheck:
    try:
        call()
    except NotDerived as exc:
        return NodeCheck(node_id, statement_id, "NOT_DERIVED", (exc.reason,))
    return NodeCheck(node_id, statement_id, "CHECK_FAILED", ("returned",))


def evaluate_nodes() -> tuple[NodeCheck, ...]:
    """Runs the checks. Status strings are assigned from those results."""
    parity = algebraic_parity_or_refuse(2, 1, 1)
    h1_01 = NodeCheck(
        "QC-H1-01",
        "L2_pfaffian_products",
        "EXACT_FINITE_CHECK"
        if (parity.sites, parity.onsite_product, parity.intersite_product) == (2, 1, -1)
        else "CHECK_FAILED",
        (parity.sites, parity.onsite_product, parity.intersite_product),
    )
    split = torus_closed_split()
    h1_02_ok = (
        split.closed == 32
        and split.coboundaries == 8
        and split.loop_classes == 4
        and split.min_nontrivial_weight == 2
    )
    h1_02 = NodeCheck(
        "QC-H1-02",
        "eight_edge_enumeration",
        "EXACT_FINITE_CHECK" if h1_02_ok else "CHECK_FAILED",
        (split.closed, split.coboundaries, split.loop_classes, split.min_nontrivial_weight),
    )
    absent_slots = (
        "device_hamiltonian_and_bath",
        "two_loop_correlator",
        "carrier_identification",
    )
    try:
        m_r6_bridge_or_refuse(None, None, None)
        h1_03_empty = NodeCheck("QC-H1-03", "three_slots_absent", "CHECK_FAILED", ())
    except MissingReadoutTerm as exc:
        h1_03_empty = NodeCheck(
            "QC-H1-03",
            "three_slots_absent",
            "OPEN" if exc.missing == absent_slots else "CHECK_FAILED",
            exc.missing,
        )
    try:
        m_r6_bridge_or_refuse(object(), object(), object())
        h1_03_bridge = NodeCheck("QC-H1-03", "placeholders_still_lack_a_bridge", "CHECK_FAILED", ())
    except MissingReadoutTerm as exc:
        h1_03_bridge = NodeCheck(
            "QC-H1-03",
            "placeholders_still_lack_a_bridge",
            "OPEN" if exc.missing == ("bridge_lemma",) else "CHECK_FAILED",
            exc.missing,
        )
    quarter_dominated = exposure_dominated(quarter())
    sixteenth_dominated = exposure_dominated(sixteenth())
    # No laboratory argument is read, so absence is the missing argument rather than a stored None.
    h1_gate = NodeCheck(
        "QC-H1-GATE",
        "no_laboratory_record",
        "OPEN" if quarter_dominated and not sixteenth_dominated else "CHECK_FAILED",
        (quarter_dominated, sixteenth_dominated),
    )
    pairs_4 = unordered_pairs(4)
    pairs_3 = unordered_pairs(3)
    pairs_1 = unordered_pairs(1)
    h2_01 = NodeCheck(
        "QC-H2-01",
        "unordered_terminal_pairs",
        "EXACT_FINITE_CHECK" if pairs_4 == 6 and pairs_3 == 3 and pairs_1 == 0 else "CHECK_FAILED",
        (pairs_4, pairs_3, pairs_1),
    )
    burst = d2_burst()
    idle = d2_idle()
    heavy = d7_heavy()
    idle_31 = d31_idle()
    short = cool_short()
    margins_ok = (
        cooling_margin(burst) == cooling_margin(idle)
        and decoder_margin(burst) == -8
        and decoder_margin(idle) == 0
        and h2_sufficient_stop(burst) is True
        and h2_sufficient_stop(idle) is False
        and repair_slots(idle_31) == 15
        and h2_sufficient_stop(idle_31) is False
        and h2_sufficient_stop(heavy) is True
    )
    h2_02 = NodeCheck(
        "QC-H2-02",
        "declared_account_margins",
        "EXACT_FINITE_CHECK" if margins_ok else "CHECK_FAILED",
        (
            decoder_margin(burst),
            decoder_margin(idle),
            cooling_margin(burst),
            h2_sufficient_stop(heavy),
        ),
    )
    cooling_ok = (
        cooling_margin(short) == -19
        and decoder_margin(short) == 1500
        and decoder_margin(short) > 0
        and cooling_margin(short) < 0
        and h2_sufficient_stop(short) is True
    )
    h2_03_cooling = NodeCheck(
        "QC-H2-03",
        "cool_short_margin",
        "EXACT_FINITE_CHECK" if cooling_ok else "CHECK_FAILED",
        (cooling_margin(short), decoder_margin(short)),
    )
    phase = _catch_not_derived(
        "QC-H2-03", "phase_precision_ceiling", lambda: phase_precision_ceiling(None)
    )
    try:
        named_accounts_for_distance(15)
        h2_gate_missing = NodeCheck("QC-H2-GATE", "distance_15_absent", "CHECK_FAILED", ())
    except NotDerived as exc:
        h2_gate_missing = NodeCheck(
            "QC-H2-GATE",
            "distance_15_absent",
            "OPEN" if exc.reason == "d_15_is_not_an_account" else "CHECK_FAILED",
            (exc.reason, h2_sufficient_stop(heavy), h2_sufficient_stop(idle_31)),
        )
    barriers = []
    for name in BARRIER_NAMES:
        barriers.append(_catch_not_derived("QC-H3A-01", name, lambda name=name: barrier_status(name, None)))
    accepted = certificate_holds(1, True, True, False, False)
    flipped = certificate_holds(1, True, False, False, False)
    weight_match_with_parity_mismatch = certificate_holds(1, False, True, False, False)
    parity_match_with_weight_mismatch = certificate_holds(1, False, True, True, False)
    plant_ok = (
        accepted
        and not flipped
        and not weight_match_with_parity_mismatch
        and not parity_match_with_weight_mismatch
    )
    h3a_gate = NodeCheck(
        "QC-H3A-GATE",
        "three_bit_plant",
        "FINITE_PLANT_ONLY" if plant_ok else "CHECK_FAILED",
        (
            accepted,
            flipped,
            weight_match_with_parity_mismatch,
            parity_match_with_weight_mismatch,
            even_weight(False, False),
            even_weight(True, False),
        ),
    )
    matches = tuple(enumeration_matches_counting_bound(n) for n in range(1, 7))
    budget_two = counting_bound_suffices(4, 2)
    budget_three = counting_bound_suffices(4, 3)
    query_ok = all(matches) and budget_two is False and budget_three is True
    h3b_query = NodeCheck(
        "QC-H3B-02",
        "unique_mark_classical_queries_n4",
        "EXACT_FINITE_CHECK" if query_ok else "CHECK_FAILED",
        (matches, budget_two, budget_three),
    )
    factor_absent = factoring_in_p(None)
    h3b_factor = NodeCheck(
        "QC-H3B-02",
        "no_polynomial_factor_record",
        "OPEN" if factor_absent is False else "CHECK_FAILED",
        (factor_absent,),
    )
    weights = hadamard_integer_on_zero()
    zero_weights = computational_zero_weights()
    gram = _mul2(tuple(zip(*_HADAMARD_K)), _HADAMARD_K)
    kxk = _mul2(_mul2(_HADAMARD_K, _PAULI_X), _HADAMARD_K)
    two_z = tuple(tuple(2 * entry for entry in row) for row in _PAULI_Z)
    hadamard_ok = (
        weights == (Fraction(1, 2), Fraction(1, 2))
        and zero_weights == (Fraction(1), Fraction(0))
        and zero_weights != weights
        and gram == ((2, 0), (0, 2))
        and kxk == two_z
    )
    h3b_sim = NodeCheck(
        "QC-H3B-02",
        "one_hadamard_on_zero",
        "EXACT_FINITE_CHECK" if hadamard_ok else "CHECK_FAILED",
        (weights, zero_weights, gram, kxk),
    )
    h3b_quantum = _catch_not_derived(
        "QC-H3B-02", "quantum_query_lower_bound", lambda: quantum_query_lower_bound(4)
    )
    cells = regime_row((None, None, None))
    synth = NodeCheck(
        "QC-SYNTH-01",
        "three_open_cells",
        "OPEN" if cells == ("OPEN", "OPEN", "OPEN") else "CHECK_FAILED",
        cells,
    )
    root = _catch_not_derived("QC-ROOT-01", "mub6", lambda: mub6_status(None))
    return (
        root,
        h1_01,
        h1_02,
        h1_03_empty,
        h1_03_bridge,
        h1_gate,
        h2_01,
        h2_02,
        h2_03_cooling,
        phase,
        h2_gate_missing,
        *barriers,
        h3a_gate,
        h3b_query,
        h3b_factor,
        h3b_sim,
        h3b_quantum,
        synth,
    )
