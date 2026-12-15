"""Exact zero-float verifier for the unified four-stage Chalmers protocol.

Arithmetic uses only ints, fractions.Fraction, and exact algebraic rings Q(sqrt(2))
and Q(sqrt(2), i). Run with:
    py -3.12 experiments/ana_000_to_chalmers/code/python/unified_ghz_bell_probe.py -v
"""

from __future__ import annotations

import argparse
import ast
import contextlib
import hashlib
import importlib.util
import inspect
import io
import json
import re
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from types import ModuleType


def _load_sibling_module(module_name: str) -> ModuleType:
    for key in (module_name, f"experiments.chalmers.code.python.{module_name}"):
        existing = sys.modules.get(key)
        if existing is not None:
            sys.modules.setdefault(module_name, existing)
            return existing
    mod_path = Path(__file__).resolve().with_name(f"{module_name}.py")
    spec = importlib.util.spec_from_file_location(module_name, mod_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load sibling module {module_name} from {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = mod
    try:
        spec.loader.exec_module(mod)
    except Exception:
        sys.modules.pop(module_name, None)
        raise
    return mod


_CORRECTION_CARRIERS_MOD = _load_sibling_module("correction_carriers")
_CLASSICAL_CONTROL_MOD = _load_sibling_module("classical_control")

clock_intervals = _CORRECTION_CARRIERS_MOD.clock_intervals
erase = _CORRECTION_CARRIERS_MOD.erase
memory_history = _CORRECTION_CARRIERS_MOD.memory_history
probe_law = _CORRECTION_CARRIERS_MOD.probe_law
classical_ensemble = _CLASSICAL_CONTROL_MOD.classical_ensemble
probe_distribution = _CLASSICAL_CONTROL_MOD.probe_distribution

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)
QUARTER = Fraction(1, 4)
EIGHTH = Fraction(1, 8)
BITS = (0, 1)
SIGNS = (-1, 1)


def _to_fraction(value: int | Fraction) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"Expected int or Fraction, received {type(value).__name__}")
    return Fraction(value)


@dataclass(frozen=True)
class QSqrt2:
    """Exact element a + b*sqrt(2) over Q (zero floating-point operations)."""

    a: Fraction = ZERO
    b: Fraction = ZERO

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", _to_fraction(self.a))
        object.__setattr__(self, "b", _to_fraction(self.b))

    @classmethod
    def from_rational(cls, value: int | Fraction | QSqrt2) -> QSqrt2:
        if isinstance(value, QSqrt2):
            return value
        return cls(_to_fraction(value), ZERO)

    def __add__(self, other: int | Fraction | QSqrt2) -> QSqrt2:
        o = QSqrt2.from_rational(other)
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __radd__(self, other: int | Fraction) -> QSqrt2:
        return QSqrt2.from_rational(other) + self

    def __sub__(self, other: int | Fraction | QSqrt2) -> QSqrt2:
        o = QSqrt2.from_rational(other)
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __rsub__(self, other: int | Fraction) -> QSqrt2:
        return QSqrt2.from_rational(other) - self

    def __neg__(self) -> QSqrt2:
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, other: int | Fraction | QSqrt2) -> QSqrt2:
        o = QSqrt2.from_rational(other)
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __rmul__(self, other: int | Fraction) -> QSqrt2:
        return QSqrt2.from_rational(other) * self

    def __truediv__(self, other: int | Fraction | QSqrt2) -> QSqrt2:
        o = QSqrt2.from_rational(other)
        denom = o.a * o.a - 2 * o.b * o.b
        if denom == ZERO:
            raise ZeroDivisionError("Division by zero in Q(sqrt(2))")
        num_a = self.a * o.a - 2 * self.b * o.b
        num_b = self.b * o.a - self.a * o.b
        return QSqrt2(num_a / denom, num_b / denom)

    def is_nonneg(self) -> bool:
        if self.a >= ZERO and self.b >= ZERO:
            return True
        if self.a < ZERO and self.b <= ZERO:
            return False
        if self.a >= ZERO and self.b < ZERO:
            return self.a * self.a >= 2 * self.b * self.b
        return 2 * self.b * self.b >= self.a * self.a

    def __abs__(self) -> QSqrt2:
        return self if self.is_nonneg() else -self

    def __le__(self, other: int | Fraction | QSqrt2) -> bool:
        o = QSqrt2.from_rational(other)
        return (o - self).is_nonneg()

    def __lt__(self, other: int | Fraction | QSqrt2) -> bool:
        o = QSqrt2.from_rational(other)
        return self != o and (o - self).is_nonneg()

    def __ge__(self, other: int | Fraction | QSqrt2) -> bool:
        o = QSqrt2.from_rational(other)
        return (self - o).is_nonneg()

    def __gt__(self, other: int | Fraction | QSqrt2) -> bool:
        o = QSqrt2.from_rational(other)
        return self != o and (self - o).is_nonneg()

    def format_exact(self) -> str:
        if self.b == ZERO:
            return str(self.a)
        if self.a == ZERO:
            return f"({self.b})*sqrt(2)"
        return f"{self.a} + ({self.b})*sqrt(2)"


@dataclass(frozen=True)
class QSqrt2I:
    """Exact element (a + b*sqrt(2)) + i*(c + d*sqrt(2)) over Q."""

    a: Fraction = ZERO
    b: Fraction = ZERO
    c: Fraction = ZERO
    d: Fraction = ZERO

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", _to_fraction(self.a))
        object.__setattr__(self, "b", _to_fraction(self.b))
        object.__setattr__(self, "c", _to_fraction(self.c))
        object.__setattr__(self, "d", _to_fraction(self.d))

    def __add__(self, o: QSqrt2I) -> QSqrt2I:
        return QSqrt2I(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __sub__(self, o: QSqrt2I) -> QSqrt2I:
        return QSqrt2I(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

    def __neg__(self) -> QSqrt2I:
        return QSqrt2I(-self.a, -self.b, -self.c, -self.d)

    def __mul__(self, o: QSqrt2I) -> QSqrt2I:
        ra = (self.a * o.a + 2 * self.b * o.b) - (self.c * o.c + 2 * self.d * o.d)
        rb = (self.a * o.b + self.b * o.a) - (self.c * o.d + self.d * o.c)
        rc = (self.a * o.c + 2 * self.b * o.d) + (self.c * o.a + 2 * self.d * o.b)
        rd = (self.a * o.d + self.b * o.c) + (self.c * o.b + self.d * o.a)
        return QSqrt2I(ra, rb, rc, rd)

    def conj(self) -> QSqrt2I:
        return QSqrt2I(self.a, self.b, -self.c, -self.d)

    def norm_sq(self) -> QSqrt2:
        prod = self * self.conj()
        if prod.c != ZERO or prod.d != ZERO:
            raise ValueError(f"Non-real norm_sq encountered: {prod}")
        return QSqrt2(prod.a, prod.b)

    def is_zero(self) -> bool:
        return self.a == ZERO and self.b == ZERO and self.c == ZERO and self.d == ZERO


R_ZERO = QSqrt2()
R_ONE = QSqrt2(ONE, ZERO)
R_HALF = QSqrt2(HALF, ZERO)
R_QUARTER = QSqrt2(QUARTER, ZERO)
R_SQRT2 = QSqrt2(ZERO, ONE)
R_INV_SQRT2 = QSqrt2(ZERO, HALF)

C_ZERO = QSqrt2I()
C_ONE = QSqrt2I(a=ONE)
C_I = QSqrt2I(c=ONE)
C_HALF = QSqrt2I(a=HALF)
C_INV_SQRT2 = QSqrt2I(b=HALF)
C_INV_SQRT8 = QSqrt2I(b=QUARTER)


def rational_sqrt_bounds(target: Fraction, scale: int = 10**12) -> tuple[Fraction, Fraction]:
    """Return certified rational bounds (low, high) with low^2 <= target < high^2."""
    target = _to_fraction(target)
    if target <= ZERO or isinstance(scale, bool) or not isinstance(scale, int) or scale <= 0:
        raise ValueError("Target and integer scale must be strictly positive")
    p, q = target.numerator, target.denominator
    k = isqrt(p * q * scale * scale)
    low = Fraction(k, q * scale)
    high = Fraction(k + 1, q * scale)
    if not (low * low <= target < high * high):
        raise ValueError("Rational square-root bracket check failed")
    return low, high


def mat2_qsqrt2_mul(
    left: tuple[tuple[QSqrt2, QSqrt2], tuple[QSqrt2, QSqrt2]],
    right: tuple[tuple[QSqrt2, QSqrt2], tuple[QSqrt2, QSqrt2]],
) -> tuple[tuple[QSqrt2, QSqrt2], tuple[QSqrt2, QSqrt2]]:
    return (
        (
            left[0][0] * right[0][0] + left[0][1] * right[1][0],
            left[0][0] * right[0][1] + left[0][1] * right[1][1],
        ),
        (
            left[1][0] * right[0][0] + left[1][1] * right[1][0],
            left[1][0] * right[0][1] + left[1][1] * right[1][1],
        ),
    )


def mat2_qsqrt2_trace(mat: tuple[tuple[QSqrt2, QSqrt2], tuple[QSqrt2, QSqrt2]]) -> QSqrt2:
    return mat[0][0] + mat[1][1]


def projector_pauli(axis: str, outcome: int) -> tuple[tuple[QSqrt2, QSqrt2], tuple[QSqrt2, QSqrt2]]:
    """Exact 2x2 projector (I + (-1)^outcome * M)/2 over Q(sqrt(2)) for Z, X, D=(Z-X)/sqrt(2), N=(X+Z)/sqrt(2)."""
    if outcome not in BITS:
        raise ValueError("Outcome must be 0 or 1")
    sgn = R_ONE if outcome == 0 else -R_ONE
    if axis == "Z":
        obs = ((R_ONE, R_ZERO), (R_ZERO, -R_ONE))
    elif axis == "X":
        obs = ((R_ZERO, R_ONE), (R_ONE, R_ZERO))
    elif axis == "D":
        obs = ((R_INV_SQRT2, -R_INV_SQRT2), (-R_INV_SQRT2, -R_INV_SQRT2))
    elif axis == "N":
        obs = ((R_INV_SQRT2, R_INV_SQRT2), (R_INV_SQRT2, -R_INV_SQRT2))
    else:
        raise ValueError(f"Unsupported axis {axis}")
    return (
        ((R_ONE + sgn * obs[0][0]) * HALF, (sgn * obs[0][1]) * HALF),
        ((sgn * obs[1][0]) * HALF, (R_ONE + sgn * obs[1][1]) * HALF),
    )


def stage1_circular_orbit_enclosures() -> dict[str, tuple[Fraction, Fraction]]:
    """Compute certified rational enclosures for circular-orbit rates G, F, and G_N."""
    r_a, r_b, r_0 = Fraction(16), Fraction(8), Fraction(100_000)
    q_a_sq = ONE - Fraction(1, r_a - 2)
    q_b_sq = ONE - Fraction(1, r_b - 2)
    g_a_sq = ONE - Fraction(3, r_a)
    g_b_sq = ONE - Fraction(3, r_b)
    f_0 = ONE - Fraction(2, r_0)
    if (ONE - Fraction(2, r_a)) * q_a_sq != g_a_sq:
        raise ValueError("Circular-orbit lapse-boost identity failed at r_A")
    if (ONE - Fraction(2, r_b)) * q_b_sq != g_b_sq:
        raise ValueError("Circular-orbit lapse-boost identity failed at r_B")

    ga_lo, ga_hi = rational_sqrt_bounds(g_a_sq)
    gb_lo, gb_hi = rational_sqrt_bounds(g_b_sq)
    qa_lo, qa_hi = rational_sqrt_bounds(q_a_sq)
    qb_lo, qb_hi = rational_sqrt_bounds(q_b_sq)
    f0_lo, f0_hi = rational_sqrt_bounds(f_0)

    g_bounds = ((ga_lo - gb_hi) / f0_hi, (ga_hi - gb_lo) / f0_lo)
    f_bounds = (qa_lo - qb_hi, qa_hi - qb_lo)
    pot_a, pot_b, pot_0 = ONE - Fraction(1, r_a), ONE - Fraction(1, r_b), ONE - Fraction(1, r_0)
    gn_bounds = (
        (pot_a * qa_lo - pot_b * qb_hi) / pot_0,
        (pot_a * qa_hi - pot_b * qb_lo) / pot_0,
    )
    return {"G": g_bounds, "F": f_bounds, "G_N": gn_bounds}


def stage1_hidden_cut_summary() -> dict[str, QSqrt2]:
    """Compute exact hidden-cut (tau=5 vs tau=7) decoding probabilities in Q(sqrt(2))."""
    histories = tuple(memory_history(s) for s in BITS)
    b_states: dict[tuple[int, int], tuple[QSqrt2, QSqrt2]] = {}
    for cut in (5, 7):
        for s in BITS:
            ket = histories[s][cut]
            norm_sq = sum(amp * amp for amp in ket)
            for idx, amp in enumerate(ket):
                if (idx & 0b101) != 0 and amp != 0:
                    raise ValueError(f"Qubits A or C non-ground at cut {cut}")
            root = isqrt(norm_sq)
            if root * root == norm_sq and root > 0:
                scale = QSqrt2(Fraction(1, root), ZERO)
            elif norm_sq % 2 == 0 and isqrt(norm_sq // 2) ** 2 == norm_sq // 2 and norm_sq > 0:
                half_root = isqrt(norm_sq // 2)
                scale = QSqrt2(ZERO, Fraction(1, 2 * half_root))
            else:
                raise ValueError(f"Unexpected norm_sq {norm_sq} at cut {cut}")
            b_states[(cut, s)] = (scale * ket[0], scale * ket[2])

    def density_from_ket(vec: tuple[QSqrt2, QSqrt2]) -> tuple[tuple[QSqrt2, QSqrt2], tuple[QSqrt2, QSqrt2]]:
        return ((vec[0] * vec[0], vec[0] * vec[1]), (vec[1] * vec[0], vec[1] * vec[1]))

    scores: dict[str, QSqrt2] = {}
    for port_axis in ("X", "Z"):
        total = R_ZERO
        for cut, s, q in product((5, 7), BITS, BITS):
            rho_b = density_from_ket(b_states[(cut, s)])
            rho_p = density_from_ket((R_INV_SQRT2, R_INV_SQRT2 if q == 0 else -R_INV_SQRT2))
            for out_b, out_p in product(BITS, repeat=2):
                if (out_b ^ out_p) == (s ^ q):
                    p_b = mat2_qsqrt2_trace(mat2_qsqrt2_mul(projector_pauli(port_axis, out_b), rho_b))
                    p_p = mat2_qsqrt2_trace(mat2_qsqrt2_mul(projector_pauli("X", out_p), rho_p))
                    total = total + p_b * p_p
        scores[f"fixed_{port_axis}"] = total * EIGHTH

    breidbart_total = R_ZERO
    expected_breidbart = QSqrt2(HALF, QUARTER)
    for cut, s, q in product((5, 7), BITS, BITS):
        rho_b = density_from_ket(b_states[(cut, s)])
        rho_p = density_from_ket((R_INV_SQRT2, R_INV_SQRT2 if q == 0 else -R_INV_SQRT2))
        trial_win = R_ZERO
        for out_b, out_p in product(BITS, repeat=2):
            if (out_b ^ out_p) == (s ^ q):
                p_b = mat2_qsqrt2_trace(mat2_qsqrt2_mul(projector_pauli("N", out_b), rho_b))
                p_p = mat2_qsqrt2_trace(mat2_qsqrt2_mul(projector_pauli("X", out_p), rho_p))
                trial_win = trial_win + p_b * p_p
        if trial_win != expected_breidbart:
            raise ValueError(f"Breidbart POVM deviated at {(cut, s, q)}: {trial_win}")
        breidbart_total = breidbart_total + trial_win
    scores["halfway_povm"] = breidbart_total * EIGHTH

    revealed_total = R_ZERO
    for cut, s, q in product((5, 7), BITS, BITS):
        chosen_axis = "X" if cut == 5 else "Z"
        rho_b = density_from_ket(b_states[(cut, s)])
        rho_p = density_from_ket((R_INV_SQRT2, R_INV_SQRT2 if q == 0 else -R_INV_SQRT2))
        for out_b, out_p in product(BITS, repeat=2):
            if (out_b ^ out_p) == (s ^ q):
                p_b = mat2_qsqrt2_trace(mat2_qsqrt2_mul(projector_pauli(chosen_axis, out_b), rho_b))
                p_p = mat2_qsqrt2_trace(mat2_qsqrt2_mul(projector_pauli("X", out_p), rho_p))
                revealed_total = revealed_total + p_b * p_p
    scores["revealed_cut"] = revealed_total * EIGHTH
    return scores


def verify_classical_control_3584() -> int:
    """Recompute all 3,584 exact X/Z probe distributions and verify zero discrepancy."""
    comparisons = 0
    for sign in BITS:
        classical = classical_ensemble(sign)
        quantum = memory_history(sign)
        if set(classical) != set(quantum):
            raise ValueError("Classical and quantum pulse boundaries differ")
        for cut, ket in quantum.items():
            for reset in range(8):
                branches = erase(ket, reset)
                for ports, basis, fresh in product(range(8), ("X", "Z"), BITS):
                    expected = probe_law(branches, ports, basis, fresh)
                    actual = probe_distribution(classical[cut], reset, ports, basis, fresh)
                    if actual != expected:
                        raise ValueError(
                            f"Mismatch at {(sign, cut, reset, ports, basis, fresh)}: {actual} != {expected}"
                        )
                    comparisons += 1
    return comparisons


def ghz_winning_condition(x: int, y: int, a: int, b: int, c: int, cue_sign: int = 0) -> bool:
    if (x, y) == (0, 0):
        return (a ^ b) == 0
    if (x, y) == (0, 1):
        return (a ^ b ^ c) == cue_sign
    if (x, y) == (1, 0):
        return (a ^ b) == 0
    if (x, y) == (1, 1):
        return (a ^ b ^ c) == (1 ^ cue_sign)
    raise ValueError(f"Invalid setting pair {(x, y)}")


def ghz_local_strategy_census(cue_sign: int = 0) -> tuple[Fraction, int, int]:
    """Enumerate all 32 deterministic noncommunicating strategies (a0, a1, b0, b1, c)."""
    max_win = ZERO
    count_three_quarters = 0
    count_four_quarters = 0
    for a0, a1, b0, b1, c in product(BITS, repeat=5):
        a_map = (a0, a1)
        b_map = (b0, b1)
        wins = sum(
            1
            for x, y in product(BITS, repeat=2)
            if ghz_winning_condition(x, y, a_map[x], b_map[y], c, cue_sign)
        )
        rate = Fraction(wins, 4)
        if rate > max_win:
            max_win = rate
        if wins == 3:
            count_three_quarters += 1
        if wins == 4:
            count_four_quarters += 1
    return max_win, count_three_quarters, count_four_quarters


def ghz_quantum_born_table(
    cue_sign: int = 0,
) -> tuple[dict[tuple[int, int], dict[tuple[int, int, int], QSqrt2]], dict[tuple[int, int], QSqrt2], QSqrt2]:
    """Compute exact 32-cell GHZ Born table at tau=4 (after pulse 3) over Q(sqrt(2))."""
    raw_ket = memory_history(cue_sign)[3]
    expected_raw = (1, 0, 0, 0, 0, 0, 0, (-1) ** cue_sign)
    if raw_ket != expected_raw:
        raise ValueError(f"Unexpected tau=4 ket for cue {cue_sign}: {raw_ket}")
    ket = tuple(R_INV_SQRT2 * amp for amp in raw_ket)

    table: dict[tuple[int, int], dict[tuple[int, int, int], QSqrt2]] = {}
    win_by_input: dict[tuple[int, int], QSqrt2] = {}
    for x, y in product(BITS, repeat=2):
        axis_a = "Z" if x == 0 else "D"
        axis_b = "Z" if y == 0 else "X"
        axis_c = "X"
        cell: dict[tuple[int, int, int], QSqrt2] = {}
        win_prob = R_ZERO
        for a, b, c in product(BITS, repeat=3):
            pa = projector_pauli(axis_a, a)
            pb = projector_pauli(axis_b, b)
            pc = projector_pauli(axis_c, c)
            prob = R_ZERO
            for idx_l in (0, 7):
                al = (idx_l >> 0) & 1
                bl = (idx_l >> 1) & 1
                cl = (idx_l >> 2) & 1
                for idx_r in (0, 7):
                    ar = (idx_r >> 0) & 1
                    br = (idx_r >> 1) & 1
                    cr = (idx_r >> 2) & 1
                    prob = prob + ket[idx_l] * pa[al][ar] * pb[bl][br] * pc[cl][cr] * ket[idx_r]
            cell[(a, b, c)] = prob
            if ghz_winning_condition(x, y, a, b, c, cue_sign):
                win_prob = win_prob + prob
        table[(x, y)] = cell
        win_by_input[(x, y)] = win_prob

    avg_win = sum(win_by_input.values(), R_ZERO) * QUARTER
    return table, win_by_input, avg_win


def ghz_lossy_born_replay(
    eta_a: Fraction,
    eta_b: Fraction,
    eta_c: Fraction,
    cue_sign: int = 0,
) -> tuple[dict[tuple[int, int], QSqrt2], QSqrt2]:
    """Replay 32-cell GHZ Born table under independent outcome-independent detector efficiencies with bit-0 fallback."""
    eta_a = _to_fraction(eta_a)
    eta_b = _to_fraction(eta_b)
    eta_c = _to_fraction(eta_c)
    for val in (eta_a, eta_b, eta_c):
        if not (ZERO <= val <= ONE):
            raise ValueError(f"Detector efficiency out of [0, 1]: {val}")
    table, _, _ = ghz_quantum_born_table(cue_sign)
    win_by_input: dict[tuple[int, int], QSqrt2] = {}
    for x, y in product(BITS, repeat=2):
        cell_win = R_ZERO
        for (a, b, c), born_prob in table[(x, y)].items():
            for ia, ib, ic in product(BITS, repeat=3):
                p_click = (
                    (eta_a if ia == 1 else (ONE - eta_a))
                    * (eta_b if ib == 1 else (ONE - eta_b))
                    * (eta_c if ic == 1 else (ONE - eta_c))
                )
                rec_a = a if ia == 1 else 0
                rec_b = b if ib == 1 else 0
                rec_c = c if ic == 1 else 0
                if ghz_winning_condition(x, y, rec_a, rec_b, rec_c, cue_sign):
                    cell_win = cell_win + born_prob * p_click
        win_by_input[(x, y)] = cell_win
    avg_win = sum(win_by_input.values(), R_ZERO) * QUARTER
    closed_form = QSqrt2(
        (4 + eta_a * eta_b + 2 * (ONE - eta_a) * (ONE - eta_b)) * EIGHTH,
        (eta_a * eta_b * (ONE + eta_c)) * Fraction(1, 16),
    )
    if avg_win != closed_form:
        raise ValueError(
            f"GHZ lossy replay deviated from closed form: {avg_win} != {closed_form}"
        )
    return win_by_input, avg_win


def verify_ghz_detector_loss_threshold() -> dict[str, object]:
    """Verify GHZ bit-0 fallback win rate at eta=1, eta=9/10 (< 3/4), and threshold bracket ~91.82%."""
    eta_90 = Fraction(9, 10)
    expected_90 = QSqrt2(Fraction(483, 800), Fraction(1539, 16_000))
    win_in_s0_90, avg_s0_90 = ghz_lossy_born_replay(eta_90, eta_90, eta_90, 0)
    win_in_s1_90, avg_s1_90 = ghz_lossy_born_replay(eta_90, eta_90, eta_90, 1)
    if avg_s0_90 != expected_90 or avg_s1_90 != expected_90:
        raise ValueError(
            f"Unexpected eta=9/10 GHZ all-issued win rate: s0={avg_s0_90}, s1={avg_s1_90}"
        )
    if not (Fraction(739_779, 1_000_000) < avg_s0_90 < Fraction(739_780, 1_000_000)):
        raise ValueError(f"Expected eta=9/10 GHZ win rate in (0.739779, 0.739780), got {avg_s0_90}")
    if not (avg_s0_90 < Fraction(3, 4)):
        raise ValueError("Expected eta=9/10 GHZ win rate below classical ceiling 3/4")

    _, avg_ideal = ghz_lossy_born_replay(ONE, ONE, ONE, 0)
    _, avg_ideal_s1 = ghz_lossy_born_replay(ONE, ONE, ONE, 1)
    _, avg_zero = ghz_lossy_born_replay(ZERO, ZERO, ZERO, 0)
    _, avg_zero_s1 = ghz_lossy_born_replay(ZERO, ZERO, ZERO, 1)
    if (
        avg_ideal != QSqrt2(Fraction(5, 8), EIGHTH)
        or avg_ideal_s1 != avg_ideal
        or avg_zero != QSqrt2(Fraction(3, 4), ZERO)
        or avg_zero_s1 != avg_zero
    ):
        raise ValueError("Boundary efficiencies eta=1 or eta=0 failed")

    # Asymmetric site efficiencies (eta_A != eta_B != eta_C): cue_sign cancels in 4-setting average
    # even when (0, 1) and (1, 1) individual input win probabilities shift oppositely with cue_sign.
    asym_in_s0, asym_avg_s0 = ghz_lossy_born_replay(
        Fraction(19, 20), Fraction(9, 10), Fraction(4, 5), 0
    )
    asym_in_s1, asym_avg_s1 = ghz_lossy_born_replay(
        Fraction(19, 20), Fraction(9, 10), Fraction(4, 5), 1
    )
    if asym_avg_s0 != asym_avg_s1:
        raise ValueError("Asymmetric GHZ bit-0 fallback average depended on cue_sign")
    if asym_in_s0[(0, 1)] == asym_in_s1[(0, 1)] or asym_in_s0[(1, 1)] == asym_in_s1[(1, 1)]:
        raise ValueError("Expected nonzero all-miss cue_sign split on individual y=1 inputs")
    _, asym_c0_s0 = ghz_lossy_born_replay(ONE, Fraction(9, 10), ZERO, 0)
    _, asym_c0_s1 = ghz_lossy_born_replay(ONE, Fraction(9, 10), ZERO, 1)
    if asym_c0_s0 != asym_c0_s1 or asym_c0_s0 != QSqrt2(
        Fraction(49, 80), Fraction(9, 160)
    ):
        raise ValueError("Charlie zero-efficiency asymmetric GHZ check failed")

    eta_lo = Fraction(918_195, 1_000_000)
    eta_hi = Fraction(918_196, 1_000_000)
    eta_9182 = Fraction(9_182, 10_000)
    _, avg_lo = ghz_lossy_born_replay(eta_lo, eta_lo, eta_lo, 0)
    _, avg_lo_s1 = ghz_lossy_born_replay(eta_lo, eta_lo, eta_lo, 1)
    _, avg_hi = ghz_lossy_born_replay(eta_hi, eta_hi, eta_hi, 0)
    _, avg_hi_s1 = ghz_lossy_born_replay(eta_hi, eta_hi, eta_hi, 1)
    _, avg_9182 = ghz_lossy_born_replay(eta_9182, eta_9182, eta_9182, 0)
    poly_lo = eta_lo * eta_lo * (ONE + eta_lo) * (ONE + eta_lo) - 2 * (4 - 3 * eta_lo) ** 2
    poly_hi = eta_hi * eta_hi * (ONE + eta_hi) * (ONE + eta_hi) - 2 * (4 - 3 * eta_hi) ** 2
    poly_9182 = eta_9182 * eta_9182 * (ONE + eta_9182) * (ONE + eta_9182) - 2 * (4 - 3 * eta_9182) ** 2
    if avg_lo != avg_lo_s1 or avg_hi != avg_hi_s1:
        raise ValueError("Threshold bracket depended on cue_sign")
    if not (avg_lo < Fraction(3, 4) < avg_hi < avg_9182):
        raise ValueError("Threshold bracket around 91.81958% failed on GHZ Born replay")
    if not (poly_lo < ZERO < poly_hi < poly_9182):
        raise ValueError("Exact polynomial threshold sign flip failed")

    return {
        "ideal_unit_efficiency_win": avg_ideal.format_exact(),
        "eta_9_10_all_issued_win_s0": avg_s0_90.format_exact(),
        "eta_9_10_all_issued_win_s1": avg_s1_90.format_exact(),
        "eta_9_10_per_input_s0": {
            f"{x}{y}": win_in_s0_90[(x, y)].format_exact() for x, y in product(BITS, repeat=2)
        },
        "eta_9_10_per_input_s1": {
            f"{x}{y}": win_in_s1_90[(x, y)].format_exact() for x, y in product(BITS, repeat=2)
        },
        "eta_9_10_decimal_enclosure": ["739779/1000000", "739780/1000000"],
        "eta_9_10_below_local_three_quarters": True,
        "eta_9182": str(eta_9182),
        "eta_9182_win": avg_9182.format_exact(),
        "asymmetric_19_20_9_10_4_5_cue_invariant_win": asym_avg_s0.format_exact(),
        "violation_threshold_formula": "(sqrt(19 + 22*sqrt(2)) - (1 + 3*sqrt(2))) / 2",
        "violation_threshold_enclosure": [str(eta_lo), str(eta_hi)],
    }


def alice_probe_det(x: int) -> tuple[int, int]:
    return 0, x


def bob_probe_det(y: int, m_ab: int, cue_sign: int) -> tuple[int, int]:
    return 0, (m_ab ^ cue_sign) & y


def charlie_probe_det(m_bc: int) -> int:
    return m_bc


def alice_probe_born(x: int, lam1: int) -> tuple[int, int]:
    return lam1, x


def bob_probe_born(y: int, m_ab: int, lam1: int, lam2: int, eta: int) -> tuple[int, int]:
    if y == 0:
        b = lam1 if m_ab == 0 else (lam1 ^ eta)
    else:
        b = lam2
    return b, (m_ab & y)


def charlie_probe_born(
    m_bc: int, lam1: int, lam2: int, lam3: int, eta: int, cue_sign: int
) -> int:
    if m_bc == 0:
        return lam3
    return lam1 ^ lam2 ^ 1 ^ cue_sign ^ eta


def travelling_probe_sequential_tables(
    cue_sign: int = 0,
) -> tuple[Fraction, dict[tuple[int, int], dict[tuple[int, int, int], QSqrt2]], Fraction]:
    """Evaluate classical sequential A->B->C probe on fixed/source-carried cue_sign vs spacelike lockout.

    Every station function accepts strictly the inputs/messages available at its locus:
    Charlie receives only the 1-bit B->C message m_bc (zero direct access to x or y).
    Note on cue_sign routing (Round 2 P2 #3): `bob_probe_det` and `charlie_probe_born`
    receive `cue_sign`, which applies to fixed-sign runs or randomized runs where the
    tau=0 preparation stamps `cue_sign` onto the classical carrier/shared register.
    When `cue_sign` is fair and sent strictly to the future interlock (unseen by the
    stations/probe), `verify_s_blind_sequential_probe_ceiling()` checks that even
    sequential A->B->C signaling is capped at 3/4.
    """
    det_wins = 0
    for x, y in product(BITS, repeat=2):
        a, m_ab = alice_probe_det(x)
        b, m_bc = bob_probe_det(y, m_ab, cue_sign)
        c = charlie_probe_det(m_bc)
        if ghz_winning_condition(x, y, a, b, c, cue_sign):
            det_wins += 1
    det_rate = Fraction(det_wins, 4)

    eta_weights = (QSqrt2(HALF, QUARTER), QSqrt2(HALF, -QUARTER))
    seq_table: dict[tuple[int, int], dict[tuple[int, int, int], QSqrt2]] = {}
    for x, y in product(BITS, repeat=2):
        cell = {triple: R_ZERO for triple in product(BITS, repeat=3)}
        for lam1, lam2, lam3, eta in product(BITS, repeat=4):
            weight = eta_weights[eta] * EIGHTH
            a, m_ab = alice_probe_born(x, lam1)
            b, m_bc = bob_probe_born(y, m_ab, lam1, lam2, eta)
            c = charlie_probe_born(m_bc, lam1, lam2, lam3, eta, cue_sign)
            cell[(a, b, c)] = cell[(a, b, c)] + weight
        seq_table[(x, y)] = cell

    blocked_win = R_ZERO
    for x, y in product(BITS, repeat=2):
        for lam1, lam2, lam3, eta in product(BITS, repeat=4):
            weight = eta_weights[eta] * EIGHTH
            a, _ = alice_probe_born(x, lam1)
            b, _ = bob_probe_born(y, 0, lam1, lam2, eta)
            c = charlie_probe_born(0, lam1, lam2, lam3, eta, cue_sign)
            if ghz_winning_condition(x, y, a, b, c, cue_sign):
                blocked_win = blocked_win + weight
    blocked_avg = blocked_win * QUARTER
    if blocked_avg.b != ZERO:
        raise ValueError(f"Expected rational blocked score, got {blocked_avg}")
    return det_rate, seq_table, blocked_avg.a


def verify_s_blind_sequential_probe_ceiling() -> dict[str, object]:
    """Exhaustively check all 16,384 s-blind sequential A->B->C probe strategies against fair s."""
    total_strategies = 0
    max_wins8 = 0
    attaining_max = 0
    for a_tbl in product(BITS, repeat=2):
        for mab_tbl in product(BITS, repeat=2):
            for b_tbl in product(BITS, repeat=4):
                for mbc_tbl in product(BITS, repeat=4):
                    for c_tbl in product(BITS, repeat=2):
                        total_strategies += 1
                        wins8 = 0
                        for x, y in product(BITS, repeat=2):
                            a = a_tbl[x]
                            m_ab = mab_tbl[x]
                            b = b_tbl[(y << 1) | m_ab]
                            m_bc = mbc_tbl[(y << 1) | m_ab]
                            c = c_tbl[m_bc]
                            cell_s_wins = (
                                int(ghz_winning_condition(x, y, a, b, c, 0))
                                + int(ghz_winning_condition(x, y, a, b, c, 1))
                            )
                            if y == 1 and cell_s_wins != 1:
                                raise ValueError("s-blind strategy deviated from 1/2 on y=1")
                            wins8 += cell_s_wins
                        if wins8 > max_wins8:
                            max_wins8 = wins8
                            attaining_max = 1
                        elif wins8 == max_wins8:
                            attaining_max += 1
    if total_strategies != 16384 or max_wins8 != 6:
        raise ValueError(
            f"Unexpected s-blind sequential census: total={total_strategies}, max_wins8={max_wins8}"
        )
    return {
        "s_blind_sequential_strategies_checked": total_strategies,
        "s_blind_sequential_ceiling": str(Fraction(max_wins8, 8)),
        "s_blind_strategies_at_ceiling": attaining_max,
    }


def verify_tau4_zzx_postmeasurement_erasure() -> dict[str, object]:
    """Check that measuring (Z_A, Z_B, X_C) at tau=4 erases cue_sign from outcomes and post-states."""
    outcomes_by_s: dict[int, dict[tuple[int, int, int], QSqrt2]] = {0: {}, 1: {}}
    post_rho_by_s: dict[int, dict[tuple[int, int, int], tuple[tuple[QSqrt2, ...], ...]]] = {
        0: {},
        1: {},
    }
    for cue_sign in BITS:
        # |GHZ_s> = (|000> + (-1)^s |111>) / sqrt(2)
        ghz_ket = [R_ZERO for _ in range(8)]
        ghz_ket[0] = R_INV_SQRT2
        ghz_ket[7] = -R_INV_SQRT2 if cue_sign == 1 else R_INV_SQRT2
        for a, b, c in product(BITS, repeat=3):
            # Project A onto |a><a|, B onto |b><b|, C onto |+_c><+_c| where |+_c> = (|0> + (-1)^c |1>)/sqrt(2)
            sign_c = -R_ONE if c == 1 else R_ONE
            proj_ket = [R_ZERO for _ in range(8)]
            idx0 = (a << 2) | (b << 1) | 0
            idx1 = (a << 2) | (b << 1) | 1
            amp_c = ghz_ket[idx0] + sign_c * ghz_ket[idx1]
            proj_ket[idx0] = amp_c * R_HALF
            proj_ket[idx1] = amp_c * sign_c * R_HALF
            prob = sum((amp * amp for amp in proj_ket), R_ZERO)
            outcomes_by_s[cue_sign][(a, b, c)] = prob
            if prob != R_ZERO:
                inv_prob = R_ONE / prob
                rho_rows = tuple(
                    tuple(proj_ket[r] * proj_ket[col] * inv_prob for col in range(8))
                    for r in range(8)
                )
                post_rho_by_s[cue_sign][(a, b, c)] = rho_rows

    if outcomes_by_s[0] != outcomes_by_s[1]:
        raise ValueError("ZZX outcome law depended on cue_sign")
    if post_rho_by_s[0] != post_rho_by_s[1]:
        raise ValueError("ZZX conditional post-measurement density matrices depended on cue_sign")
    return {
        "zzx_nonzero_outcomes": sorted(
            f"{a}{b}{c}" for (a, b, c), p in outcomes_by_s[0].items() if p != R_ZERO
        ),
        "zzx_outcome_and_poststate_cue_blind": True,
        "downstream_tau5_tau7_max_recovery_after_zzx": "1/2",
    }


def _idx4(in1: int, in2: int, out1: int, out2: int) -> int:
    return (in1 << 3) | (in2 << 2) | (out1 << 1) | out2


def _mat2_c_mul(a: list[list[QSqrt2I]], b: list[list[QSqrt2I]]) -> list[list[QSqrt2I]]:
    return [
        [a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]],
        [a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]],
    ]


def _mat2_c_dag(a: list[list[QSqrt2I]]) -> list[list[QSqrt2I]]:
    return [[a[0][0].conj(), a[1][0].conj()], [a[0][1].conj(), a[1][1].conj()]]


def _build_two_copy_lab_povm(v_name: str) -> list[tuple[int, list[QSqrt2I]]]:
    in_one = [(0, 1), (1, 0)]
    out_one = [(1, 0), (0, 1)]
    w_mat = [[C_INV_SQRT2, C_INV_SQRT2], [C_INV_SQRT2, -C_INV_SQRT2]]
    i2 = [[C_ONE, C_ZERO], [C_ZERO, C_ONE]]
    z_mat = [[C_ONE, C_ZERO], [C_ZERO, -C_ONE]]
    d_map = {
        "A": [[C_ONE, C_ZERO], [C_ZERO, C_I]],
        "B": i2,
        "C": i2,
    }
    lam_map = {
        "A": (C_ONE + C_I) * C_INV_SQRT2,
        "B": C_ONE,
        "C": C_ONE,
    }
    succ = {"A": "B", "B": "C", "C": "A"}[v_name]
    pred = {"A": "C", "B": "A", "C": "B"}[v_name]
    d_v, d_w, d_z = d_map[v_name], d_map[succ], d_map[pred]
    lam_v, lam_w, lam_z = lam_map[v_name], lam_map[succ], lam_map[pred]

    effects: list[tuple[int, list[QSqrt2I]]] = []
    v0 = [C_ZERO] * 16
    v0[_idx4(0, 0, 0, 0)] = C_ONE
    effects.append((0, v0))

    v4 = [C_ZERO] * 16
    v4[_idx4(1, 1, 1, 1)] = C_ONE
    effects.append((4, v4))

    for j in BITS:
        e_j = [C_ONE if j == 0 else C_ZERO, C_ONE if j == 1 else C_ZERO]
        h_j = [w_mat[0][j], w_mat[1][j]]
        u_vj = d_v[j][j]
        for sigma in SIGNS:
            s_val = C_ONE if sigma == 1 else -C_ONE
            a_vec = [u_vj * e_j[0] * C_INV_SQRT2, u_vj * e_j[1] * C_INV_SQRT2]
            b_vec = [s_val * h_j[0] * C_INV_SQRT2, s_val * h_j[1] * C_INV_SQRT2]
            vec = [C_ZERO] * 16
            for m in BITS:
                in1, in2 = in_one[m]
                vec[_idx4(in1, in2, 0, 0)] = a_vec[m]
                out1, out2 = out_one[m]
                vec[_idx4(0, 0, out1, out2)] = b_vec[m]
            effects.append((1, vec))

    for j in BITS:
        e_j = [C_ONE if j == 0 else C_ZERO, C_ONE if j == 1 else C_ZERO]
        h_j = [w_mat[0][j], w_mat[1][j]]
        u_vj = d_v[j][j]
        for sigma in SIGNS:
            s_val = C_ONE if sigma == 1 else -C_ONE
            c_vec = [s_val * h_j[0] * C_INV_SQRT2, s_val * h_j[1] * C_INV_SQRT2]
            d_vec = [lam_v * u_vj * e_j[0] * C_INV_SQRT2, lam_v * u_vj * e_j[1] * C_INV_SQRT2]
            vec = [C_ZERO] * 16
            for m in BITS:
                out1, out2 = out_one[m]
                vec[_idx4(1, 1, out1, out2)] = c_vec[m]
                in1, in2 = in_one[m]
                vec[_idx4(in1, in2, 1, 1)] = d_vec[m]
            effects.append((3, vec))

    for p, q in product(BITS, repeat=2):
        z_p = z_mat if p == 1 else i2
        z_q = z_mat if q == 1 else i2
        q_v = _mat2_c_mul(
            _mat2_c_mul(_mat2_c_mul(_mat2_c_mul(w_mat, d_z), z_p), w_mat),
            _mat2_c_mul(z_q, _mat2_c_dag(d_w)),
        )
        parity = C_ONE if (p + q) % 2 == 0 else -C_ONE
        rho_v = (lam_z * lam_w).conj() * parity
        for eps in SIGNS:
            e_val = C_ONE if eps == 1 else -C_ONE
            scale = e_val * lam_w.conj() * C_HALF
            vec = [C_ZERO] * 16
            vec[_idx4(1, 1, 0, 0)] = C_INV_SQRT8
            vec[_idx4(0, 0, 1, 1)] = rho_v * C_INV_SQRT8
            for r_i in BITS:
                in1, in2 = in_one[r_i]
                for c_i in BITS:
                    out1, out2 = out_one[c_i]
                    vec[_idx4(in1, in2, out1, out2)] = scale * q_v[r_i][c_i]
            effects.append((2, vec))
    return effects


def _check_povm_completeness(effects: list[tuple[int, list[QSqrt2I]]]) -> bool:
    for n, vec in effects:
        for m in range(16):
            if m.bit_count() != n and not vec[m].is_zero():
                return False
    for r in range(16):
        for c in range(16):
            acc = C_ZERO
            for _, vec in effects:
                acc = acc + (vec[r] * vec[c].conj())
            if acc != (C_ONE if r == c else C_ZERO):
                return False
    return True


def verify_two_copy_triangle_exact() -> tuple[QSqrt2, dict[tuple[int, int, int], tuple[Fraction, QSqrt2]]]:
    """Verify exact 19-sector 2-copy split-edge triangle over Q(sqrt(2), i)."""
    eff_map = {lab: _build_two_copy_lab_povm(lab) for lab in ("A", "B", "C")}
    for lab, eff in eff_map.items():
        if not _check_povm_completeness(eff):
            raise ValueError(f"Completeness I_16 failed at lab {lab}")

    c_eighth = QSqrt2I(a=EIGHTH)
    terms_0: dict[tuple[int, int, int], QSqrt2I] = {}
    terms_pi: dict[tuple[int, int, int], QSqrt2I] = {}
    for mask in range(64):
        ab1, ab2 = (mask >> 5) & 1, (mask >> 4) & 1
        bc1, bc2 = (mask >> 3) & 1, (mask >> 2) & 1
        ca1, ca2 = (mask >> 1) & 1, mask & 1
        i_a = ((1 - ca1) << 3) | ((1 - ca2) << 2) | (ab1 << 1) | ab2
        i_b = ((1 - ab1) << 3) | ((1 - ab2) << 2) | (bc1 << 1) | bc2
        i_c = ((1 - bc1) << 3) | ((1 - bc2) << 2) | (ca1 << 1) | ca2
        key = (i_a, i_b, i_c)
        terms_0[key] = terms_0.get(key, C_ZERO) + c_eighth
        sgn = c_eighth if ((ca1 + ca2) % 2 == 0) else -c_eighth
        terms_pi[key] = terms_pi.get(key, C_ZERO) + sgn

    by_sec_0: dict[tuple[int, int, int], list[tuple[int, int, int, QSqrt2I]]] = {}
    by_sec_pi: dict[tuple[int, int, int], list[tuple[int, int, int, QSqrt2I]]] = {}
    for (i_a, i_b, i_c), val0 in terms_0.items():
        sec = (i_a.bit_count(), i_b.bit_count(), i_c.bit_count())
        by_sec_0.setdefault(sec, []).append((i_a, i_b, i_c, val0))
        by_sec_pi.setdefault(sec, []).append((i_a, i_b, i_c, terms_pi[(i_a, i_b, i_c)]))

    by_n = {lab: {} for lab in ("A", "B", "C")}
    for lab in ("A", "B", "C"):
        for n, vec in eff_map[lab]:
            by_n[lab].setdefault(n, []).append(vec)

    total_l1 = R_ZERO
    total_p0 = R_ZERO
    total_ppi = R_ZERO
    sectors: dict[tuple[int, int, int], tuple[Fraction, QSqrt2]] = {}

    for sec in sorted(by_sec_0):
        n_a, n_b, n_c = sec
        sec_l1 = R_ZERO
        sec_w = R_ZERO
        for v_a in by_n["A"][n_a]:
            for v_b in by_n["B"][n_b]:
                for v_c in by_n["C"][n_c]:
                    amp0 = C_ZERO
                    amppi = C_ZERO
                    for i_a, i_b, i_c, c0 in by_sec_0[sec]:
                        amp0 = amp0 + (v_a[i_a] * v_b[i_b] * v_c[i_c]).conj() * c0
                    for i_a, i_b, i_c, cpi in by_sec_pi[sec]:
                        amppi = amppi + (v_a[i_a] * v_b[i_b] * v_c[i_c]).conj() * cpi
                    p0 = amp0.norm_sq()
                    ppi = amppi.norm_sq()
                    sec_w = sec_w + p0
                    total_p0 = total_p0 + p0
                    total_ppi = total_ppi + ppi
                    sec_l1 = sec_l1 + abs(p0 - ppi)
        if sec_w.b != ZERO:
            raise ValueError(f"Non-rational sector weight in {sec}: {sec_w}")
        total_l1 = total_l1 + sec_l1
        cond_psucc = R_HALF + sec_l1 / (4 * sec_w.a)
        sectors[sec] = (sec_w.a, cond_psucc)

    if total_p0 != R_ONE or total_ppi != R_ONE:
        raise ValueError(f"Normalization failed: p0={total_p0}, ppi={total_ppi}")
    global_psucc = R_HALF + total_l1 * QUARTER
    return global_psucc, sectors


def switched_pad_exact_models() -> dict[str, tuple[tuple[QSqrt2, QSqrt2, QSqrt2, QSqrt2], QSqrt2, QSqrt2]]:
    """Evaluate all 5 active push-pull colour-pad rows in exact Q(sqrt(2)) over 512 trial branches."""
    visibility = Fraction(49, 50)

    def pad_report(hue: int, slope: int) -> Fraction:
        return Fraction(47, 50) * hue * slope + Fraction(3, 100) * hue + Fraction(2, 100) * slope

    def hue_only(hue: int, _slope: int) -> Fraction:
        return (pad_report(hue, -1) + pad_report(hue, 1)) * HALF

    def slope_only(_hue: int, slope: int) -> Fraction:
        return (pad_report(-1, slope) + pad_report(1, slope)) * HALF

    def joint_ballot(rep_a: int, rep_b: int) -> Fraction:
        return Fraction(2, 100) + Fraction(96, 100) * rep_a * rep_b

    def bin_prob(sign: int, mean: Fraction | QSqrt2) -> QSqrt2:
        m = QSqrt2.from_rational(mean)
        if not (-R_ONE <= m <= R_ONE):
            raise ValueError(f"Invalid binary mean {m}")
        return (R_ONE + (m if sign == 1 else -m)) * HALF

    def rat_prob(sign: int, mean: Fraction) -> Fraction:
        if not (-ONE <= mean <= ONE):
            raise ValueError(f"Invalid rational binary mean {mean}")
        return (ONE + sign * mean) * HALF

    full_raw = (
        R_INV_SQRT2 * visibility,
        R_INV_SQRT2 * visibility,
        R_INV_SQRT2 * visibility,
        -R_INV_SQRT2 * visibility,
    )
    rotor_raw = (
        QSqrt2.from_rational(visibility * HALF),
        QSqrt2.from_rational(visibility * HALF),
        QSqrt2.from_rational(visibility * HALF),
        QSqrt2.from_rational(-visibility * HALF),
    )
    flat_raw = (
        R_INV_SQRT2 * visibility,
        -R_INV_SQRT2 * visibility,
        -R_INV_SQRT2 * visibility,
        -R_INV_SQRT2 * visibility,
    )

    bell_local_max_raw = (R_ONE, R_ONE, R_ONE, R_ONE)

    specs = (
        ("full_qm_curved", full_raw, pad_report),
        ("noiseless_bell_local_ceiling", bell_local_max_raw, pad_report),
        ("classical_rotor_curved", rotor_raw, pad_report),
        ("qm_flat_clock", flat_raw, pad_report),
        ("adjectival_removed_slope_only", full_raw, slope_only),
        ("adverbial_removed_hue_only", full_raw, hue_only),
    )

    results: dict[str, tuple[tuple[QSqrt2, QSqrt2, QSqrt2, QSqrt2], QSqrt2, QSqrt2]] = {}
    expected_raw_same = QSqrt2(Fraction(51, 100), ZERO)
    for name, raw_cells, report_fn in specs:
        m_cells: list[QSqrt2] = []
        for corr in raw_cells:
            inst_probs = {-1: bin_prob(-1, corr), 1: bin_prob(1, corr)}
            mass = R_ZERO
            switched = R_ZERO
            raw_same = R_ZERO
            for ka, kb, sw_a, sw_b, ha, hb, ra, rb, dec in product(SIGNS, repeat=9):
                downstream = (
                    Fraction(1, 32)
                    * rat_prob(ra, report_fn(ha, ha * sw_a * ka))
                    * rat_prob(rb, report_fn(hb, hb * sw_b * kb))
                    * rat_prob(dec, joint_ballot(ra, rb))
                )
                w = inst_probs[ka * kb] * downstream
                mass = mass + w
                switched = switched + w * (sw_a * sw_b * dec)
                if dec == 1:
                    raw_same = raw_same + w
            if mass != R_ONE:
                raise ValueError(f"Conditional trial mass != 1 in {name}: {mass}")
            if raw_same != expected_raw_same:
                raise ValueError(
                    f"Expected raw P(D=SAME) == 51/100 in {name}, got {raw_same}"
                )
            m_cells.append(switched)
        cells_t = (m_cells[0], m_cells[1], m_cells[2], m_cells[3])
        c_d = cells_t[0] + cells_t[1] + cells_t[2] - cells_t[3]
        s_k = raw_cells[0] + raw_cells[1] + raw_cells[2] - raw_cells[3]
        results[name] = (cells_t, c_d, s_k)
    return results


def verify_pad_channel_and_matched_movie() -> dict[str, object]:
    """Check Bell-local ceiling 2|W|, shared-sign correlated-error countermodel, and matched-movie prediction."""
    w_val = Fraction(24, 25) * Fraction(47, 50) * Fraction(47, 50)
    v_val = Fraction(49, 50)
    # 1. Exhaustive census over all 16 deterministic local spin assignments (ka0, ka1, kb0, kb1) in {-1, +1}^4
    max_abs_cd = ZERO
    attaining = 0
    for ka0, ka1, kb0, kb1 in product(SIGNS, repeat=4):
        chsh = ka0 * kb0 + ka0 * kb1 + ka1 * kb0 - ka1 * kb1
        abs_cd = abs(chsh) * w_val
        if abs_cd > max_abs_cd:
            max_abs_cd = abs_cd
            attaining = 1
        elif abs_cd == max_abs_cd:
            attaining += 1
    if max_abs_cd != Fraction(26508, 15625) or attaining != 16:
        raise ValueError(f"Unexpected Bell-local ceiling {max_abs_cd} ({attaining} strategies)")

    # 2. Shared-sign correlated-error countermodel (Review 2 P1 #2):
    # Shared fair sign Z in {-1, +1}, r_i = Z * ell_i * k_i = Z * h_i * b_i, ballot D = r_A * r_B.
    # Marginal single-participant calibrations give e_i(h, b) = 0 -> p_A = p_B = 0 (j * p_A * p_B * E_xy = 0),
    # yet paired trials cancel Z^2 = 1 and give M_xy = E_xy != 0!
    p_a_marg = ZERO
    p_b_marg = ZERO
    for h_i, b_i in product(SIGNS, repeat=2):
        e_i = sum(HALF * (z_sh * h_i * b_i) for z_sh in SIGNS)
        p_a_marg += QUARTER * h_i * b_i * e_i
        p_b_marg += QUARTER * h_i * b_i * e_i
    j_prod = sum(QUARTER * ra * rb * (ra * rb) for ra, rb in product(SIGNS, repeat=2))
    if (p_a_marg, p_b_marg, j_prod) != (ZERO, ZERO, ONE):
        raise ValueError("Shared-sign marginal calibration failed to zero out p_A, p_B")

    corr_e00 = R_INV_SQRT2 * v_val
    p_same_k = (R_ONE + corr_e00) * HALF
    p_diff_k = (R_ONE - corr_e00) * HALF
    paired_m00 = R_ZERO
    for z_sh, ka, kb, sw_a, sw_b, ha, hb in product(SIGNS, repeat=7):
        inst_p = (p_same_k if ka == kb else p_diff_k) * HALF
        # z_sh, sw_a, sw_b, ha, hb are 5 independent fair signs -> weight 1/32
        ra = z_sh * sw_a * ka
        rb = z_sh * sw_b * kb
        dec = ra * rb
        paired_m00 = paired_m00 + inst_p * Fraction(1, 32) * (sw_a * sw_b * dec)
    if paired_m00 != corr_e00:
        raise ValueError(f"Expected paired M_00 == E_00 ({corr_e00}), got {paired_m00}")

    # Held-out paired-trial conditional covariance check: Cov(r_A, r_B | h_A, b_A, h_B, b_B)
    max_abs_cov_shared = ZERO
    max_abs_cov_indep = ZERO
    for ha, ba, hb, bb in product(SIGNS, repeat=4):
        mean_ra_sh = sum(HALF * (z_sh * ha * ba) for z_sh in SIGNS)
        mean_rb_sh = sum(HALF * (z_sh * hb * bb) for z_sh in SIGNS)
        mean_prod_sh = sum(HALF * (z_sh * ha * ba) * (z_sh * hb * bb) for z_sh in SIGNS)
        cov_sh = mean_prod_sh - mean_ra_sh * mean_rb_sh
        if abs(cov_sh) > max_abs_cov_shared:
            max_abs_cov_shared = abs(cov_sh)

        ea = Fraction(47, 50) * ha * ba + Fraction(3, 100) * ha + Fraction(2, 100) * ba
        eb = Fraction(47, 50) * hb * bb + Fraction(3, 100) * hb + Fraction(2, 100) * bb
        mean_prod_ind = ZERO
        for ra, rb in product(SIGNS, repeat=2):
            pa = (ONE + ra * ea) * HALF
            pb = (ONE + rb * eb) * HALF
            mean_prod_ind += pa * pb * (ra * rb)
        cov_ind = mean_prod_ind - ea * eb
        if abs(cov_ind) > max_abs_cov_indep:
            max_abs_cov_indep = abs(cov_ind)
    if max_abs_cov_shared != ONE or max_abs_cov_indep != ZERO:
        raise ValueError("Held-out conditional covariance check mismatch")

    # 3. Four-case matched-movie pre-push prediction across both resting tints h in {-1, +1}
    # (Round 2 P1 #1): In the 2-case subset {(b=+1, d=+1), (b=-1, d=-1)}, b == d so a blind
    # motor-memory rule pred(d) = d scores 2/2 = 1 without looking at any frame!
    # Independently randomizing (h, b, d) in {-1, +1}^3 with u^(d) = (0, d, 0, -d, 0) preserves
    # both matched movies per resting tint while capping BOTH movement-only predictors and
    # frames-only predictors at 1/2, whereas the joint (movement, frame) predictor scores 1.
    blind_two_case_hits = sum(1 for b_s, d_s in ((1, 1), (-1, -1)) if d_s == b_s)
    if Fraction(blind_two_case_hits, 2) != ONE:
        raise ValueError("Expected 2-case b==d subset to allow blind motor shortcut")

    def movie5(h_s: int, b_s: int, d_s: int) -> tuple[int, ...]:
        u_seq = (0, d_s, 0, -d_s, 0)
        return tuple(3 * h_s + b_s * u for u in u_seq)

    for h_s in SIGNS:
        if movie5(h_s, 1, 1) != movie5(h_s, -1, -1):
            raise ValueError("Matched movie pair (+1,+1) vs (-1,-1) failed")
        if movie5(h_s, 1, -1) != movie5(h_s, -1, 1):
            raise ValueError("Matched movie pair (+1,-1) vs (-1,+1) failed")
    if movie5(1, 1, 1) != (3, 4, 3, 2, 3) or movie5(-1, 1, 1) != (-3, -2, -3, -4, -3):
        raise ValueError("Unexpected matched movie frame values")

    cases_8 = list(product(SIGNS, repeat=3))  # (h, b, d)
    # Movement-only predictors: 4 maps {-1, +1} -> {-1, +1}
    motor_only_rates = []
    for m_neg, m_pos in product(SIGNS, repeat=2):
        m_map = {-1: m_neg, 1: m_pos}
        hits = sum(1 for _h, b_s, d_s in cases_8 if m_map[d_s] == b_s)
        motor_only_rates.append(Fraction(hits, len(cases_8)))
    if set(motor_only_rates) != {HALF}:
        raise ValueError(f"Movement-only predictors deviated from 1/2: {motor_only_rates}")

    # Frames-only predictors: 4 distinct 5-frame movies across (h, b, d) -> 16 deterministic maps
    distinct_movies = sorted({movie5(h_s, b_s, d_s) for h_s, b_s, d_s in cases_8})
    if len(distinct_movies) != 4:
        raise ValueError(f"Expected 4 distinct 5-frame movies, got {len(distinct_movies)}")
    frames_only_rates = []
    for f_bits in product(SIGNS, repeat=4):
        f_map = dict(zip(distinct_movies, f_bits))
        hits = sum(1 for h_s, b_s, d_s in cases_8 if f_map[movie5(h_s, b_s, d_s)] == b_s)
        frames_only_rates.append(Fraction(hits, len(cases_8)))
    if set(frames_only_rates) != {HALF}:
        raise ValueError(f"Frames-only predictors deviated from 1/2: {frames_only_rates}")

    # Joint movement-and-appearance predictor: predicted change direction on fresh u=+1 is b = d * sgn(c_2 - c_1)
    joint_hits = 0
    for h_s, b_s, d_s in cases_8:
        frames = movie5(h_s, b_s, d_s)
        delta_sign = 1 if (frames[1] - frames[0]) > 0 else -1
        pred_b = d_s * delta_sign
        actual_next_change_sign = 1 if ((3 * h_s + b_s * 1) - (3 * h_s)) > 0 else -1
        if pred_b == actual_next_change_sign and pred_b == b_s:
            joint_hits += 1
    if Fraction(joint_hits, len(cases_8)) != ONE:
        raise ValueError("Joint action-appearance predictor failed to hit 8/8 = 1")

    # 4. Missed-click fallback comparison at efficiency eta = 9/10 (Round 2 P1 #2):
    # Deterministic +1 fallback gives E_rec = eta^2 * E_ideal + (1 - eta)^2, shifting flat-clock C_D
    # from 0 to 2*(1 - eta)^2 * W = (1/50)*W = 6627/390625 != 0.
    # Archived independent local fair fallback gives E_rec = eta_A * eta_B * E_ideal, keeping flat C_D = 0
    # and scaling curved C_D by eta_A * eta_B across all issued trials.
    eta = Fraction(9, 10)
    flat_c = R_INV_SQRT2 * v_val
    flat_ideal = (flat_c, -flat_c, -flat_c, -flat_c)
    det_plus1_flat_cells = tuple(
        e_id * (eta * eta) + (ONE - eta) * (ONE - eta) for e_id in flat_ideal
    )
    det_plus1_flat_chsh = (
        det_plus1_flat_cells[0]
        + det_plus1_flat_cells[1]
        + det_plus1_flat_cells[2]
        - det_plus1_flat_cells[3]
    )
    det_plus1_flat_cd = det_plus1_flat_chsh * w_val
    expected_offset_cd = QSqrt2(Fraction(1, 50) * w_val, ZERO)  # 0.02 * W = 6627/390625
    if det_plus1_flat_cd != expected_offset_cd or expected_offset_cd.a != Fraction(6627, 390625):
        raise ValueError(f"Unexpected +1 fallback flat offset: {det_plus1_flat_cd}")

    fair_fb_flat_cells = []
    for e_id in flat_ideal:
        # Sum over click/miss events (both click eta^2, A-only, B-only, neither (1-eta)^2 with fair xi_A, xi_B)
        p_same = (R_ONE + e_id) * HALF
        p_diff = (R_ONE - e_id) * HALF
        rec_e = R_ZERO
        for ka, kb in product(SIGNS, repeat=2):
            p_id = (p_same if ka == kb else p_diff) * HALF
            rec_e = rec_e + p_id * (eta * eta) * (ka * kb)
            for xi in SIGNS:
                rec_e = rec_e + p_id * (eta * (ONE - eta) * HALF) * (ka * xi)
                rec_e = rec_e + p_id * ((ONE - eta) * eta * HALF) * (xi * kb)
            for xi_a, xi_b in product(SIGNS, repeat=2):
                rec_e = rec_e + p_id * ((ONE - eta) * (ONE - eta) * QUARTER) * (xi_a * xi_b)
        if rec_e != e_id * (eta * eta):
            raise ValueError("Independent fair fallback deviated from eta^2 * E_ideal")
        fair_fb_flat_cells.append(rec_e)
    fair_fb_flat_cd = (
        fair_fb_flat_cells[0]
        + fair_fb_flat_cells[1]
        + fair_fb_flat_cells[2]
        - fair_fb_flat_cells[3]
    ) * w_val
    if fair_fb_flat_cd != R_ZERO:
        raise ValueError("Independent fair fallback failed to preserve flat-clock zero")

    curved_ideal = (flat_c, flat_c, flat_c, -flat_c)
    curved_fb_cells = []
    for e_id in curved_ideal:
        p_same = (R_ONE + e_id) * HALF
        p_diff = (R_ONE - e_id) * HALF
        rec_e = R_ZERO
        for ka, kb in product(SIGNS, repeat=2):
            p_id = (p_same if ka == kb else p_diff) * HALF
            rec_e = rec_e + p_id * (eta * eta) * (ka * kb)
            for xi in SIGNS:
                rec_e = rec_e + p_id * (eta * (ONE - eta) * HALF) * (ka * xi)
                rec_e = rec_e + p_id * ((ONE - eta) * eta * HALF) * (xi * kb)
            for xi_a, xi_b in product(SIGNS, repeat=2):
                rec_e = rec_e + p_id * ((ONE - eta) * (ONE - eta) * QUARTER) * (xi_a * xi_b)
        if rec_e != e_id * (eta * eta):
            raise ValueError("Independent fair fallback deviated on curved ideal correlation")
        curved_fb_cells.append(rec_e)
    curved_cd_eta90 = (
        curved_fb_cells[0]
        + curved_fb_cells[1]
        + curved_fb_cells[2]
        - curved_fb_cells[3]
    ) * w_val
    if not (curved_cd_eta90 > max_abs_cd):
        raise ValueError("Expected eta=9/10 curved C_D to still exceed unattenuated 2|W|")

    eta_asym_a = Fraction(9, 10)
    eta_asym_b = Fraction(17, 20)
    asym_rec = R_ZERO
    p_same_asym = (R_ONE + corr_e00) * HALF
    p_diff_asym = (R_ONE - corr_e00) * HALF
    for ka, kb in product(SIGNS, repeat=2):
        p_id = (p_same_asym if ka == kb else p_diff_asym) * HALF
        for ia, ib in product(BITS, repeat=2):
            p_cl = (eta_asym_a if ia == 1 else (ONE - eta_asym_a)) * (
                eta_asym_b if ib == 1 else (ONE - eta_asym_b)
            )
            for xi_a, xi_b in product(SIGNS, repeat=2):
                ra_rec = ka if ia == 1 else xi_a
                rb_rec = kb if ib == 1 else xi_b
                asym_rec = asym_rec + p_id * p_cl * QUARTER * (ra_rec * rb_rec)
    if asym_rec != corr_e00 * (eta_asym_a * eta_asym_b):
        raise ValueError("Asymmetric outcome-independent loss deviated from eta_A*eta_B*E_ideal")

    sd_eta_a = ZERO
    sd_eta_b = ZERO
    sd_both = ZERO
    sd_ideal_corr = ZERO
    sd_rec_corr = ZERO
    for ka, kb, xi_a, xi_b in product(SIGNS, repeat=4):
        w_branch = Fraction(1, 16)
        ia = 1 if ka == 1 else 0
        ib = 1 if kb == 1 else 0
        sd_eta_a += w_branch * ia
        sd_eta_b += w_branch * ib
        sd_both += w_branch * (ia * ib)
        sd_ideal_corr += w_branch * (ka * kb)
        ra_rec = ka if ia == 1 else xi_a
        rb_rec = kb if ib == 1 else xi_b
        sd_rec_corr += w_branch * (ra_rec * rb_rec)
    if (sd_eta_a, sd_eta_b, sd_both, sd_ideal_corr, sd_rec_corr) != (
        HALF,
        HALF,
        QUARTER,
        ZERO,
        QUARTER,
    ):
        raise ValueError("State-dependent click-on-plus countermodel check failed")

    # Pairwise-independent XOR loss counterexample: I_A fair independent of (K_A, K_B),
    # I_B = I_A iff K_A == K_B else 1 - I_A -> I_A perp I_B (joint 1/4), I_A perp (K_A, K_B),
    # and I_B perp (K_A, K_B), yet (I_A, I_B) is not jointly independent of (K_A, K_B) and E_rec = 1/4!
    pw_eta_a = ZERO
    pw_eta_b = ZERO
    pw_both = ZERO
    pw_rec_corr = ZERO
    for ka, kb, ia, xi_a, xi_b in product(SIGNS, SIGNS, BITS, SIGNS, SIGNS):
        w_pw = Fraction(1, 32)
        ib = ia if ka == kb else (1 - ia)
        pw_eta_a += w_pw * ia
        pw_eta_b += w_pw * ib
        pw_both += w_pw * (ia * ib)
        ra_rec = ka if ia == 1 else xi_a
        rb_rec = kb if ib == 1 else xi_b
        pw_rec_corr += w_pw * (ra_rec * rb_rec)
    if (pw_eta_a, pw_eta_b, pw_both, pw_rec_corr) != (HALF, HALF, QUARTER, QUARTER):
        raise ValueError("Pairwise-independent XOR detector-loss countermodel check failed")

    for ka, kb in product(SIGNS, repeat=2):
        same_cond = ZERO
        switched_cond = ZERO
        gen_same_cond = ZERO
        gen_switched_cond = ZERO
        e0_a, e0_b = Fraction(1, 20), Fraction(-1, 25)
        d0, d_a, d_b = Fraction(1, 50), Fraction(1, 40), Fraction(-1, 50)
        expected_gen_same = (
            ONE + d0 + d_a * e0_a + d_b * e0_b + Fraction(24, 25) * e0_a * e0_b
        ) * HALF
        for sw_a, sw_b, ha, hb, ra, rb in product(SIGNS, repeat=6):
            ba = ha * sw_a * ka
            bb = hb * sw_b * kb
            ea = Fraction(47, 50) * ha * ba + Fraction(3, 100) * ha + Fraction(2, 100) * ba
            eb = Fraction(47, 50) * hb * bb + Fraction(3, 100) * hb + Fraction(2, 100) * bb
            p_ra = (ONE + ra * ea) * HALF
            p_rb = (ONE + rb * eb) * HALF
            d_mean = Fraction(2, 100) + Fraction(96, 100) * ra * rb
            p_same_d = (ONE + d_mean) * HALF
            w_cfg = Fraction(1, 16) * p_ra * p_rb
            same_cond += w_cfg * p_same_d
            switched_cond += w_cfg * (sw_a * sw_b * d_mean)

            ea_gen = e0_a + Fraction(47, 50) * ha * ba + Fraction(3, 100) * ha + Fraction(2, 100) * ba
            eb_gen = e0_b + Fraction(47, 50) * hb * bb - Fraction(1, 50) * hb + Fraction(3, 100) * bb
            p_ra_gen = (ONE + ra * ea_gen) * HALF
            p_rb_gen = (ONE + rb * eb_gen) * HALF
            d_mean_gen = d0 + d_a * ra + d_b * rb + Fraction(24, 25) * ra * rb
            w_cfg_gen = Fraction(1, 16) * p_ra_gen * p_rb_gen
            gen_same_cond += w_cfg_gen * ((ONE + d_mean_gen) * HALF)
            gen_switched_cond += w_cfg_gen * (sw_a * sw_b * d_mean_gen)
        if same_cond != Fraction(51, 100):
            raise ValueError(f"Expected P(D=SAME | k_A={ka}, k_B={kb}) == 51/100, got {same_cond}")
        if switched_cond != w_val * ka * kb:
            raise ValueError(f"Expected E[ell_A*ell_B*D | k_A, k_B] == W*k_A*k_B, got {switched_cond}")
        if gen_same_cond != expected_gen_same or gen_switched_cond != w_val * ka * kb:
            raise ValueError("General nuisance-bias phase invariance / demodulation check failed")

    return {
        "bell_local_ceiling_2w": str(max_abs_cd),
        "noisy_rotor_benchmark_2wv": str(2 * w_val * v_val),
        "raw_ballot_p_same_every_phase": "51/100",
        "general_nuisance_bias_demodulated_exact": True,
        "shared_sign_countermodel_p_i": "0",
        "shared_sign_countermodel_paired_m00": paired_m00.format_exact(),
        "heldout_cov_shared_sign_vs_indep": [str(max_abs_cov_shared), str(max_abs_cov_indep)],
        "two_case_blind_motor_shortcut_rate": "1",
        "four_case_matched_movie_motor_frames_joint": ["1/2", "1/2", "1"],
        "missed_click_plus1_flat_cd_at_eta_9_10": str(det_plus1_flat_cd.a),
        "missed_click_fair_flat_cd_at_eta_9_10": "0",
        "missed_click_fair_curved_cd_at_eta_9_10": curved_cd_eta90.format_exact(),
        "state_dependent_click_on_plus_e_ideal_vs_e_rec": [
            str(sd_ideal_corr),
            str(sd_rec_corr),
        ],
    }


def compute_stage3_and_stage4_summary() -> dict[str, object]:
    """Compute Stage 3 and Stage 4 metrics dynamically from exact rational/finite models."""
    pad_models = switched_pad_exact_models()
    pad_diag = verify_pad_channel_and_matched_movie()

    carrier = list(product(BITS, repeat=3))
    vis, r_choice = Fraction(9, 10), Fraction(9, 10)
    acc = ZERO
    for p, g, c in carrier:
        ideal = 1 - 2 * (p ^ g ^ c)
        for d in SIGNS:
            p_d = r_choice if d == ideal else (ONE - r_choice)
            for k in SIGNS:
                p_k = (ONE + vis * k * (1 - 2 * (p ^ g))) * HALF
                if d == (1 - 2 * c) * k:
                    acc += EIGHTH * p_d * p_k

    missing_policies = 0
    missing_acc_values: set[Fraction] = set()
    for omitted in range(3):
        for policy in product(SIGNS, repeat=4):
            missing_policies += 1
            omitted_acc = ZERO
            for pkt in carrier:
                seen = tuple(pkt[i] for i in range(3) if i != omitted)
                d = policy[2 * seen[0] + seen[1]]
                omitted_acc += EIGHTH * (ONE + vis * d * (1 - 2 * (pkt[0] ^ pkt[1] ^ pkt[2]))) * HALF
            missing_acc_values.add(omitted_acc)
    if len(missing_acc_values) != 1:
        raise ValueError(f"Expected uniform missing-bit accuracy, got {missing_acc_values}")
    missing_acc = next(iter(missing_acc_values))

    def _reset_coord(pkt: tuple[int, int, int], idx: int) -> tuple[int, int, int]:
        lst = list(pkt)
        lst[idx] = 0
        return (lst[0], lst[1], lst[2])

    l7_minima = [
        len({
            tuple([pkt[0] ^ pkt[1] ^ pkt[2]] + [
                _reset_coord(pkt, i)[0] ^ _reset_coord(pkt, i)[1] ^ _reset_coord(pkt, i)[2]
                for i in menu
            ])
            for pkt in carrier
        })
        for menu in ((), (0,), (0, 1, 2))
    ]

    q0, q1 = Fraction(4, 5), Fraction(9, 10)
    p0_mix = (q0 - HALF) / q0
    p1_mix = (q1 - HALF) / q1
    floor0 = p0_mix + (ONE - p0_mix) * HALF
    floor1 = p1_mix + (ONE - p1_mix) * HALF
    avg_floor = (floor0 + floor1) * HALF
    pre_p0 = ((q0 + q1) * HALF - HALF) / (QUARTER + (q0 - HALF) * HALF)
    pre_floor = ((pre_p0 + (ONE - pre_p0) * HALF) + HALF) * HALF

    rows = [(0, 0, True), (0, 0, False), (1, 1, True), (1, 1, False)]
    separated_rows = len({(pulse, ans) for pulse, _, ans in rows})

    transitions = {
        ("glowed", "reprobe_rim"): (("haloed", Fraction(4, 5)), ("glowed", Fraction(1, 5))),
        ("glowed", "replay_caption"): (("haloed", Fraction(1, 10)), ("glowed", Fraction(9, 10))),
        ("haloed", "reprobe_rim"): (("haloed", Fraction(9, 10)), ("glowed", Fraction(1, 10))),
        ("haloed", "replay_caption"): (("haloed", ONE),),
    }
    trace_invariant = True
    for act1, act2 in product(("reprobe_rim", "replay_caption"), repeat=2):
        dist_by_label: dict[int, Counter] = {0: Counter(), 1: Counter()}
        for label in BITS:
            for next_u1, p1 in transitions[("glowed", act1)]:
                for next_u2, p2 in transitions[(next_u1, act2)]:
                    dist_by_label[label][(next_u1, next_u2)] += p1 * p2
        if dist_by_label[0] != dist_by_label[1] or sum(dist_by_label[0].values(), ZERO) != ONE:
            trace_invariant = False

    return {
        "switched_pad_contrasts": {
            name: vals[1].format_exact() for name, vals in pad_models.items()
        },
        "pad_channel_and_matched_movie_diagnostics": pad_diag,
        "p1_l4_decision_accuracy": str(acc),
        "missing_bit_policies_checked": missing_policies,
        "missing_bit_accuracy": str(missing_acc),
        "l7_memory_minima": l7_minima,
        "living_decision_minimax_floors": {
            "post_cue_x0": str(floor0),
            "post_cue_x1": str(floor1),
            "cue_specific_average": str(avg_floor),
            "pre_cue_common_offset": str(pre_floor),
        },
        "der_16571_testimony_rows_separated": separated_rows,
        "prop2_dark_copy_trace_invariance": trace_invariant,
    }


def build_verification_summary() -> dict[str, object]:
    """Run all exact algebraic and rational checks and return a serializable summary."""
    enclosures = stage1_circular_orbit_enclosures()
    hidden_cut = stage1_hidden_cut_summary()
    classical_count = verify_classical_control_3584()
    max_local_0, count_3_0, count_4_0 = ghz_local_strategy_census(0)
    max_local_1, count_3_1, count_4_1 = ghz_local_strategy_census(1)
    _, win_by_in_0, p_q_0 = ghz_quantum_born_table(0)
    _, _, p_q_1 = ghz_quantum_born_table(1)
    ghz_loss_diag = verify_ghz_detector_loss_threshold()
    det_seq, seq_table_0, blocked_avg_0 = travelling_probe_sequential_tables(0)
    s_blind_seq = verify_s_blind_sequential_probe_ceiling()
    born_table_0, _, _ = ghz_quantum_born_table(0)
    if seq_table_0 != born_table_0:
        raise ValueError("Sequential travelling probe failed exact 32-cell Born mimicry")
    zzx_erasure = verify_tau4_zzx_postmeasurement_erasure()
    triangle_2copy, triangle_sectors = verify_two_copy_triangle_exact()
    _, _, rate_t = clock_intervals(Fraction(6), Fraction(1), "t")
    _, _, rate_u = clock_intervals(Fraction(6), Fraction(1), "u")
    emitted_nm = 540
    received_nm = int(emitted_nm * Fraction(9, 10) / Fraction(3, 4))

    return {
        "zero_float_arithmetic": True,
        "stage1": {
            "static_schwarzschild_lapse_ratio": str(rate_t / Fraction(3, 4)) if rate_u == Fraction(3, 8) else str(rate_t),
            "hovering_b1_wavelength_nm": {
                "emitted": emitted_nm,
                "received": received_nm,
                "ratio": str(Fraction(received_nm, emitted_nm)),
            },
            "circular_orbit_enclosures": {
                k: [str(v[0]), str(v[1])] for k, v in enclosures.items()
            },
            "hidden_cut_scores": {k: v.format_exact() for k, v in hidden_cut.items()},
            "accelerometer_error_bound_m_s2": str(Fraction(9, 50)),
        },
        "stage2": {
            "classical_control_xz_agreements": classical_count,
            "ghz_local_deterministic_strategies_checked": 2 ** 5,
            "ghz_local_upper_bound": str(max_local_0),
            "ghz_strategies_at_3_of_4": count_3_0,
            "ghz_strategies_at_4_of_4": count_4_0,
            "ghz_cue1_local_upper_bound": str(max_local_1),
            "ghz_cue1_strategies_at_3_of_4": count_3_1,
            "ghz_cue1_strategies_at_4_of_4": count_4_1,
            "ghz_per_input_quantum_win": {
                f"{x}{y}": win_by_in_0[(x, y)].format_exact() for x, y in product(BITS, repeat=2)
            },
            "ghz_quantum_win_average_s0": p_q_0.format_exact(),
            "ghz_quantum_win_average_s1": p_q_1.format_exact(),
            "ghz_quantum_advantage_over_local": (p_q_0 - max_local_0).format_exact(),
            "ghz_detector_loss_bit0_fallback": ghz_loss_diag,
            "travelling_probe_sequential_deterministic_win": str(det_seq),
            "travelling_probe_sequential_born_cells_matched": sum(
                len(cell) for cell in seq_table_0.values()
            ),
            "travelling_probe_s_blind_sequential_census": s_blind_seq,
            "travelling_probe_spacelike_blocked_score": str(blocked_avg_0),
            "tau4_zzx_postmeasurement_erasure": zzx_erasure,
            "two_copy_triangle_sectors_checked": len(triangle_sectors),
            "two_copy_triangle_global_psucc": triangle_2copy.format_exact(),
        },
        "stage3_and_stage4": compute_stage3_and_stage4_summary(),
    }


class UnifiedGhzBellProbeTests(unittest.TestCase):
    def test_zero_float_ast_gate(self) -> None:
        source = Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(Path(__file__).name))
        forbidden_ids = {
            "fl" + "oat",
            "comp" + "lex",
            "ev" + "al",
            "ex" + "ec",
            "get" + "attr",
            "__imp" + "ort__",
        }

        def _is_int_lit(expr: ast.AST) -> bool:
            if isinstance(expr, ast.Constant):
                return type(expr.value) is int
            if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.UAdd, ast.USub)):
                return _is_int_lit(expr.operand)
            return False

        def _is_neg_int_lit(expr: ast.AST) -> bool:
            if isinstance(expr, ast.Constant):
                return type(expr.value) is int and expr.value < 0
            if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
                return isinstance(expr.operand, ast.Constant) and type(expr.operand.value) is int and expr.operand.value > 0
            return False

        def _scan_node(node: ast.AST) -> None:
            if isinstance(node, ast.FunctionDef) and node.name == "test_zero_float_ast_gate":
                return
            if isinstance(node, ast.Constant) and type(node.value).__name__ in ("fl" + "oat", "comp" + "lex"):
                self.fail(f"Forbidden float/complex literal at line {node.lineno}: {node.value!r}")
            if isinstance(node, ast.Name) and node.id in forbidden_ids:
                self.fail(f"Forbidden identifier '{node.id}' at line {node.lineno}")
            if isinstance(node, ast.Attribute) and node.attr in forbidden_ids:
                self.fail(f"Forbidden attribute '.{node.attr}' at line {node.lineno}")
            if isinstance(node, ast.Assert):
                self.fail(f"Forbidden assert statement at line {node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow) and _is_neg_int_lit(node.right):
                self.fail(f"Forbidden negative-int power at line {node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div) and (
                _is_int_lit(node.left) or _is_int_lit(node.right)
            ):
                self.fail(f"Forbidden true-division with int literal at line {node.lineno}")
            for child in ast.iter_child_nodes(node):
                _scan_node(child)

        _scan_node(tree)

    def test_qsqrt2_ordered_field_axioms(self) -> None:
        with self.assertRaises(TypeError):
            QSqrt2(True, ZERO)
        x = QSqrt2(Fraction(5, 8), Fraction(1, 8))
        y = QSqrt2(Fraction(3, 4), ZERO)
        self.assertTrue(x > y)
        self.assertEqual(x - y, QSqrt2(Fraction(-1, 8), Fraction(1, 8)))
        self.assertEqual((x / (R_ONE + R_SQRT2)) * (R_ONE + R_SQRT2), x)

    def test_stage1_gr_clocks_and_hidden_cut(self) -> None:
        # Static Schwarzschild 4L/3 and 16L/7 -> lapse ratio 2/3 and chart invariance t vs u
        em_t, rec_t, rate_t = clock_intervals(Fraction(6), Fraction(1), "t")
        em_u, rec_u, rate_u = clock_intervals(Fraction(6), Fraction(1), "u")
        self.assertEqual((em_t, rec_t, rate_t), (Fraction(8), Fraction(8), HALF))
        self.assertEqual((em_u, rec_u, rate_u), (Fraction(128, 7), Fraction(32, 3), Fraction(3, 8)))
        self.assertEqual(rec_t * rate_t, Fraction(4))
        self.assertEqual(rec_u * rate_u, Fraction(4))

        # Hovering B1: 100/19 -> 9/10, 16/7 -> 3/4, 540 nm -> 648 nm
        alpha_u_sq = ONE - Fraction(19, 100)
        alpha_l_sq = ONE - Fraction(7, 16)
        self.assertEqual((alpha_u_sq, alpha_l_sq), (Fraction(9, 10) ** 2, Fraction(3, 4) ** 2))
        self.assertEqual(540 * Fraction(9, 10) / Fraction(3, 4), Fraction(648))

        # Circular-orbit enclosures: G ~ 0.110820 > G_N ~ 0.104637 > F ~ 0.050753
        enc = stage1_circular_orbit_enclosures()
        g_lo, g_hi = enc["G"]
        f_lo, f_hi = enc["F"]
        gn_lo, gn_hi = enc["G_N"]
        self.assertTrue(g_lo > gn_hi > f_hi > ZERO)
        tol = Fraction(1, 2_000_000)
        self.assertTrue(abs(g_lo - Fraction(110820, 1_000_000)) < tol)
        self.assertTrue(abs(f_lo - Fraction(50753, 1_000_000)) < tol)
        self.assertTrue(abs(gn_lo - Fraction(104637, 1_000_000)) < tol)

        # DER-16570 twin signal counters and Schwarzschild whole-second legs
        home = [(5, 5), (5, 5)]
        traveler = [(2, 8), (8, 2)]
        self.assertEqual(sum(u for u, _ in home), sum(u for u, _ in traveler))
        self.assertEqual((sum(min(leg) for leg in home), sum(min(leg) for leg in traveler)), (10, 4))
        self.assertEqual(
            (sum(u + v for u, v in home), sum(u + v for u, v in traveler)), (20, 20)
        )
        self.assertEqual((sum(max(leg) for leg in home), sum(max(leg) for leg in traveler)), (10, 16))
        self.assertEqual(
            (sum(isqrt(u * v) for u, v in home), sum(isqrt(u * v) for u, v in traveler)),
            (10, 8),
        )
        # Accelerometer separation certificate: a_min > 74/100, a_S < 376/1000 -> eps <= 9/50 (0.18)
        a_min_lower = Fraction(74, 100)
        a_s_upper = Fraction(376, 1000)
        self.assertGreater((a_min_lower - a_s_upper) * HALF, Fraction(9, 50))

        # Hidden-cut clock decoding: 1/2 < 3/4 < (2 + sqrt(2))/4 < 1
        scores = stage1_hidden_cut_summary()
        self.assertEqual(scores["fixed_X"], QSqrt2(Fraction(3, 4), ZERO))
        self.assertEqual(scores["fixed_Z"], QSqrt2(Fraction(3, 4), ZERO))
        self.assertEqual(scores["halfway_povm"], QSqrt2(HALF, QUARTER))
        self.assertEqual(scores["revealed_cut"], R_ONE)
        self.assertTrue(R_HALF < scores["fixed_X"] < scores["halfway_povm"] < scores["revealed_cut"])

    def test_stage2_classical_control_3584(self) -> None:
        self.assertEqual(verify_classical_control_3584(), 3584)

    def test_stage2_ghz_bell_separation(self) -> None:
        for cue_sign in BITS:
            max_local, count_3, count_4 = ghz_local_strategy_census(cue_sign)
            self.assertEqual(max_local, Fraction(3, 4))
            self.assertEqual(count_3, 16)
            self.assertEqual(count_4, 0)

            # Convex linearity check on classical_control's 8-trajectory ensemble at cut=3
            ensemble = classical_ensemble(cue_sign)[3]
            self.assertEqual(len(ensemble), 8)
            for decode_d_as_z in BITS:
                wins = ZERO
                for x_word, z_word in ensemble:
                    a0 = 1 if (z_word & 1) else 0
                    a1 = a0 if decode_d_as_z else (1 if (x_word & 1) else 0)
                    b0 = 1 if (z_word & 2) else 0
                    b1 = 1 if (x_word & 2) else 0
                    c = 1 if (x_word & 4) else 0
                    a_map, b_map = (a0, a1), (b0, b1)
                    traj_wins = sum(
                        1
                        for x, y in product(BITS, repeat=2)
                        if ghz_winning_condition(x, y, a_map[x], b_map[y], c, cue_sign)
                    )
                    wins += Fraction(traj_wins, 4 * len(ensemble))
                self.assertLessEqual(wins, Fraction(3, 4))

            table, win_by_in, p_q = ghz_quantum_born_table(cue_sign)
            self.assertEqual(win_by_in[(0, 0)], R_ONE)
            self.assertEqual(win_by_in[(0, 1)], R_HALF)
            self.assertEqual(win_by_in[(1, 0)], QSqrt2(HALF, QUARTER))
            self.assertEqual(win_by_in[(1, 1)], QSqrt2(HALF, QUARTER))
            self.assertEqual(p_q, QSqrt2(Fraction(5, 8), EIGHTH))
            self.assertTrue(p_q > Fraction(3, 4))
            self.assertEqual(p_q - Fraction(3, 4), QSqrt2(Fraction(-1, 8), EIGHTH))

            # Normalization, uniform single-site marginals, and pairwise no-signaling
            for x, y in product(BITS, repeat=2):
                self.assertEqual(sum(table[(x, y)].values(), R_ZERO), R_ONE)
                for bit in BITS:
                    marg_a = sum(v for (a, _, _), v in table[(x, y)].items() if a == bit)
                    marg_b = sum(v for (_, b, _), v in table[(x, y)].items() if b == bit)
                    marg_c = sum(v for (_, _, c), v in table[(x, y)].items() if c == bit)
                    self.assertEqual((marg_a, marg_b, marg_c), (R_HALF, R_HALF, R_HALF))
            for x in BITS:
                for a, c in product(BITS, repeat=2):
                    ac_y0 = sum(table[(x, 0)][(a, b, c)] for b in BITS)
                    ac_y1 = sum(table[(x, 1)][(a, b, c)] for b in BITS)
                    self.assertEqual(ac_y0, ac_y1)
            for y in BITS:
                for b, c in product(BITS, repeat=2):
                    bc_x0 = sum(table[(0, y)][(a, b, c)] for a in BITS)
                    bc_x1 = sum(table[(1, y)][(a, b, c)] for a in BITS)
                    self.assertEqual(bc_x0, bc_x1)

        # Unconditioned uniform mixture over s in {0, 1} loses coherence -> (10 + sqrt(2))/16 < 3/4
        table0, _, _ = ghz_quantum_born_table(0)
        table1, _, _ = ghz_quantum_born_table(1)
        uncond_win = R_ZERO
        for x, y in product(BITS, repeat=2):
            for a, b, c in product(BITS, repeat=3):
                mixed_prob = (table0[(x, y)][(a, b, c)] + table1[(x, y)][(a, b, c)]) * HALF
                if ghz_winning_condition(x, y, a, b, c, 0):
                    uncond_win = uncond_win + mixed_prob
        self.assertEqual(uncond_win * QUARTER, QSqrt2(Fraction(5, 8), Fraction(1, 16)))
        self.assertLess(uncond_win * QUARTER, Fraction(3, 4))

        loss_diag = verify_ghz_detector_loss_threshold()
        self.assertTrue(loss_diag["eta_9_10_below_local_three_quarters"])
        self.assertEqual(loss_diag["eta_9182"], str(Fraction(9_182, 10_000)))
        self.assertEqual(
            loss_diag["eta_9_10_all_issued_win_s0"],
            "483/800 + (1539/16000)*sqrt(2)",
        )
        self.assertEqual(
            loss_diag["eta_9_10_all_issued_win_s1"],
            "483/800 + (1539/16000)*sqrt(2)",
        )
        self.assertEqual(
            loss_diag["violation_threshold_enclosure"],
            [str(Fraction(918_195, 1_000_000)), str(Fraction(918_196, 1_000_000))],
        )
        with self.assertRaises(ValueError):
            ghz_lossy_born_replay(Fraction(-1, 10), ONE, ONE, 0)
        with self.assertRaises(ValueError):
            ghz_lossy_born_replay(ONE, Fraction(11, 10), ONE, 0)

    def test_stage2_travelling_probe_signaling_vs_spacelike(self) -> None:
        self.assertEqual(tuple(inspect.signature(charlie_probe_det).parameters), ("m_bc",))
        self.assertEqual(
            tuple(inspect.signature(charlie_probe_born).parameters),
            ("m_bc", "lam1", "lam2", "lam3", "eta", "cue_sign"),
        )
        zzx = verify_tau4_zzx_postmeasurement_erasure()
        self.assertTrue(zzx["zzx_outcome_and_poststate_cue_blind"])
        self.assertEqual(zzx["zzx_nonzero_outcomes"], ["000", "001", "110", "111"])
        s_blind = verify_s_blind_sequential_probe_ceiling()
        self.assertEqual(s_blind["s_blind_sequential_strategies_checked"], 16384)
        self.assertEqual(s_blind["s_blind_sequential_ceiling"], "3/4")

        for cue_sign in BITS:
            q_table, _, _ = ghz_quantum_born_table(cue_sign)
            det_rate, seq_table, blocked_avg = travelling_probe_sequential_tables(cue_sign)
            self.assertEqual(det_rate, ONE)
            self.assertEqual(seq_table, q_table)
            self.assertEqual(blocked_avg, Fraction(3, 4))

            # Pointwise no-signaling check: at x=0 (m_ab=0 -> m_bc=0), Charlie's output is identical across y in {0,1};
            # when blocked (m_ab=0, m_bc=0), Bob is invariant across x and Charlie is invariant across all (x, y).
            for lam1, lam2, lam3, eta in product(BITS, repeat=4):
                _, m_ab0 = alice_probe_born(0, lam1)
                _, m_bc_y0 = bob_probe_born(0, m_ab0, lam1, lam2, eta)
                _, m_bc_y1 = bob_probe_born(1, m_ab0, lam1, lam2, eta)
                self.assertEqual((m_bc_y0, m_bc_y1), (0, 0))
                c_seq_y0 = charlie_probe_born(m_bc_y0, lam1, lam2, lam3, eta, cue_sign)
                c_seq_y1 = charlie_probe_born(m_bc_y1, lam1, lam2, lam3, eta, cue_sign)
                self.assertEqual(c_seq_y0, c_seq_y1)
                self.assertEqual(c_seq_y0, lam3)

                for y in BITS:
                    _, m_ab_x0 = alice_probe_born(0, lam1)
                    _, m_ab_x1 = alice_probe_born(1, lam1)
                    b_blk_x0, _ = bob_probe_born(y, m_ab_x0 & 0, lam1, lam2, eta)
                    b_blk_x1, _ = bob_probe_born(y, m_ab_x1 & 0, lam1, lam2, eta)
                    self.assertEqual(b_blk_x0, b_blk_x1)
                    if y == 1:
                        b_y1_x0, _ = bob_probe_born(y, m_ab_x0, lam1, lam2, eta)
                        b_y1_x1, _ = bob_probe_born(y, m_ab_x1, lam1, lam2, eta)
                        self.assertEqual(b_y1_x0, b_y1_x1)
                blocked_c_vals = {
                    charlie_probe_born(
                        bob_probe_born(y, alice_probe_born(x, lam1)[1], lam1, lam2, eta)[1],
                        lam1,
                        lam2,
                        lam3,
                        eta,
                        cue_sign,
                    )
                    for x, y in ((0, 0), (0, 1), (1, 0))
                }
                self.assertEqual(blocked_c_vals, {lam3})

    def test_stage2_triangle_and_five_spin_ring(self) -> None:
        # 2-copy split-edge triangle across all 19 sectors
        global_psucc, sectors = verify_two_copy_triangle_exact()
        self.assertEqual(len(sectors), 19)
        self.assertEqual(global_psucc, QSqrt2(Fraction(9, 16), Fraction(3, 16)))
        self.assertTrue(global_psucc > Fraction(5, 8))
        self.assertEqual(sectors[(2, 2, 2)], (Fraction(10, 64), QSqrt2(Fraction(9, 10), ZERO)))
        for sec, (w, cond) in sectors.items():
            if sorted(sec) == [1, 2, 3]:
                self.assertEqual(w, Fraction(6, 64))
                self.assertEqual(cond, QSqrt2(HALF, Fraction(1, 3)))
            elif sorted(sec) in ([0, 3, 3], [1, 1, 4]):
                self.assertEqual(w, Fraction(2, 64))
                self.assertEqual(cond, R_HALF)
            elif sorted(sec) == [0, 2, 4]:
                self.assertEqual(w, Fraction(1, 64))
                self.assertEqual(cond, R_HALF)

        # 5-spin Ising ring: all 10 two-spin marginals I/4, all 5 stabilizers K_j = -1, r^3 + r = 1
        sites = range(5)
        signs = {}
        for bits in product(BITS, repeat=5):
            changes = sum(bits[i] != bits[(i + 1) % 5] for i in sites)
            self.assertEqual(changes % 2, 0)
            signs[bits] = (-1) ** (changes // 2)
        for pair in combinations(sites, 2):
            discarded = [i for i in sites if i not in pair]
            density = Counter()
            for bra, ket in product(signs, repeat=2):
                if all(bra[i] == ket[i] for i in discarded):
                    density[(bra[pair[0]], bra[pair[1]]), (ket[pair[0]], ket[pair[1]])] += (
                        signs[bra] * signs[ket]
                    )
            for row, col in product(product(BITS, repeat=2), repeat=2):
                self.assertEqual(Fraction(density[row, col], 32), QUARTER if row == col else ZERO)
        for j in sites:
            for bits, sign in signs.items():
                flipped = bits[:j] + (1 - bits[j],) + bits[j + 1 :]
                z_sign = (-1) ** (bits[j - 1] + bits[(j + 1) % 5])
                self.assertEqual(z_sign * signs[flipped], -sign)
        r_lo, r_hi = Fraction(682327, 1_000_000), Fraction(682328, 1_000_000)
        self.assertLess(r_lo**3 + r_lo, ONE)
        self.assertGreater(r_hi**3 + r_hi, ONE)
        self.assertLess(2 * r_hi * r_hi, ONE)

    def test_stage3_and_stage4_pad_controls_and_pullback(self) -> None:
        # Switched-pad exact Q(sqrt(2)) summation across all 5 rows
        w_val = Fraction(24, 25) * Fraction(47, 50) * Fraction(47, 50)
        v_val = Fraction(49, 50)
        self.assertEqual(w_val, Fraction(13254, 15625))
        self.assertEqual(w_val * v_val, Fraction(324723, 390625))
        c_star = R_INV_SQRT2 * (w_val * v_val)

        pad = switched_pad_exact_models()
        self.assertEqual(
            pad["full_qm_curved"][0], (c_star, c_star, c_star, -c_star)
        )
        self.assertEqual(
            pad["full_qm_curved"][1], QSqrt2(ZERO, Fraction(649446, 390625))
        )
        self.assertEqual(
            pad["noiseless_bell_local_ceiling"][1], QSqrt2(Fraction(26508, 15625), ZERO)
        )
        self.assertEqual(
            pad["classical_rotor_curved"][1], QSqrt2(Fraction(649446, 390625), ZERO)
        )
        self.assertTrue(
            pad["full_qm_curved"][1]
            > pad["noiseless_bell_local_ceiling"][1]
            > pad["classical_rotor_curved"][1]
        )
        pad_diag = verify_pad_channel_and_matched_movie()
        self.assertEqual(pad_diag["bell_local_ceiling_2w"], "26508/15625")
        self.assertEqual(pad_diag["noisy_rotor_benchmark_2wv"], "649446/390625")
        self.assertEqual(pad_diag["raw_ballot_p_same_every_phase"], "51/100")
        self.assertEqual(pad_diag["shared_sign_countermodel_p_i"], "0")
        self.assertEqual(pad_diag["heldout_cov_shared_sign_vs_indep"], ["1", "0"])
        self.assertEqual(pad_diag["two_case_blind_motor_shortcut_rate"], "1")
        self.assertEqual(
            pad_diag["four_case_matched_movie_motor_frames_joint"], ["1/2", "1/2", "1"]
        )
        self.assertEqual(
            pad_diag["missed_click_plus1_flat_cd_at_eta_9_10"], "6627/390625"
        )
        self.assertEqual(pad_diag["missed_click_fair_flat_cd_at_eta_9_10"], "0")
        self.assertEqual(
            pad_diag["state_dependent_click_on_plus_e_ideal_vs_e_rec"], ["0", "1/4"]
        )
        self.assertEqual(
            pad["qm_flat_clock"][0], (c_star, -c_star, -c_star, -c_star)
        )
        self.assertEqual(pad["qm_flat_clock"][1], R_ZERO)
        self.assertEqual(
            pad["adjectival_removed_slope_only"][0], (R_ZERO, R_ZERO, R_ZERO, R_ZERO)
        )
        self.assertEqual(pad["adjectival_removed_slope_only"][1], R_ZERO)
        self.assertEqual(
            pad["adverbial_removed_hue_only"][0], (R_ZERO, R_ZERO, R_ZERO, R_ZERO)
        )
        self.assertEqual(pad["adverbial_removed_hue_only"][1], R_ZERO)

        # Counterphase matched display movies: (3,4,3,2,3) identical, next positive push 4 vs 2
        probes = (0, 1, 0, -1, 0)
        movie_pos = tuple(3 * 1 + 1 * u for u in probes)
        movie_neg = tuple(3 * 1 + (-1) * (-u) for u in probes)
        self.assertEqual(movie_pos, (3, 4, 3, 2, 3))
        self.assertEqual(movie_pos, movie_neg)
        self.assertEqual((3 * 1 + 1 * 1, 3 * 1 + (-1) * 1), (4, 2))

        # P1 / L4 decision law (43/50), dephased (1/2), and 48 missing-bit policies (1/2)
        carrier = list(product(BITS, repeat=3))
        vis, r_choice = Fraction(9, 10), Fraction(9, 10)
        acc = c_align = ZERO
        for p, g, c in carrier:
            ideal = 1 - 2 * (p ^ g ^ c)
            for d in SIGNS:
                p_d = r_choice if d == ideal else (ONE - r_choice)
                c_align += EIGHTH * p_d * d * ideal
                for k in SIGNS:
                    p_k = (ONE + vis * k * (1 - 2 * (p ^ g))) * HALF
                    if d == (1 - 2 * c) * k:
                        acc += EIGHTH * p_d * p_k
        self.assertEqual(c_align, Fraction(4, 5))
        self.assertEqual(acc, Fraction(43, 50))
        self.assertEqual(acc, (ONE + vis * c_align) * HALF)
        for omitted in range(3):
            for policy in product(SIGNS, repeat=4):
                omitted_acc = ZERO
                for pkt in carrier:
                    seen = tuple(pkt[i] for i in range(3) if i != omitted)
                    d = policy[2 * seen[0] + seen[1]]
                    omitted_acc += EIGHTH * (ONE + vis * d * (1 - 2 * (pkt[0] ^ pkt[1] ^ pkt[2]))) * HALF
                self.assertEqual(omitted_acc, HALF)

        # L7 retention minima (2, 4, 8) and 000 vs 110 collision under p := 0
        def reset_coord(pkt: tuple[int, int, int], idx: int) -> tuple[int, int, int]:
            lst = list(pkt)
            lst[idx] = 0
            return (lst[0], lst[1], lst[2])

        for menu, expected in (((), 2), ((0,), 4), ((0, 1, 2), 8)):
            sigs = {
                tuple([pkt[0] ^ pkt[1] ^ pkt[2]] + [
                    reset_coord(pkt, i)[0] ^ reset_coord(pkt, i)[1] ^ reset_coord(pkt, i)[2]
                    for i in menu
                ])
                for pkt in carrier
            }
            self.assertEqual(len(sigs), expected)
        self.assertEqual(0 ^ 0 ^ 0, 1 ^ 1 ^ 0)
        self.assertNotEqual(0 ^ 0 ^ 0, 0 ^ 1 ^ 0)

        # Living Decision exact minimax floors
        q0, q1 = Fraction(4, 5), Fraction(9, 10)
        p0_mix = (q0 - HALF) / q0
        p1_mix = (q1 - HALF) / q1
        floor0 = p0_mix + (ONE - p0_mix) * HALF
        floor1 = p1_mix + (ONE - p1_mix) * HALF
        self.assertEqual((p0_mix, floor0), (Fraction(3, 8), Fraction(11, 16)))
        self.assertEqual((p1_mix, floor1), (Fraction(4, 9), Fraction(13, 18)))
        self.assertEqual((floor0 + floor1) * HALF, Fraction(203, 288))
        pre_p0 = ((q0 + q1) * HALF - HALF) / (QUARTER + (q0 - HALF) * HALF)
        pre_floor = ((pre_p0 + (ONE - pre_p0) * HALF) + HALF) * HALF
        self.assertEqual((pre_p0, pre_floor), (Fraction(7, 8), Fraction(23, 32)))

        # DER-16571 4-row sealed testimony separation
        rows = [(0, 0, True), (0, 0, False), (1, 1, True), (1, 1, False)]
        for pred0, pred1 in product((False, True), repeat=2):
            pred_map = (pred0, pred1)
            self.assertTrue(any(pred_map[pulse] != ans for pulse, _, ans in rows))
        self.assertEqual(len({(pulse, ans) for pulse, _, ans in rows}), 4)

        # Stage IV: Inhabited pullback U x_X V, Strict Mirroring vs weak monotonicity & Prop. 2
        u_space = ("u_silent", "u_correcting")
        v_space = ("v_absent", "v_haloed")
        v0_subset = {"v_absent"}
        r_map = {"u_silent": 0, "u_correcting": 1}
        s_map = {"v_absent": 0, "v_haloed": 1}
        pullback = {(u, v) for u in u_space for v in v_space if r_map[u] == s_map[v]}
        self.assertIn(("u_correcting", "v_haloed"), pullback)
        self.assertNotIn(("u_correcting", "v_absent"), pullback)
        self.assertEqual(
            any((u_t == "u_correcting" and v_t in v0_subset) for u_t, v_t in pullback),
            r_map["u_correcting"] in {s_map[v] for v in v0_subset},
        )

        # Levels: 0 represents bottom (absence of appearance), 1 and 2 represent positive glow levels
        sm_models = [
            (phi_c, phi_o)
            for phi_c, phi_o in product((0, 1, 2), repeat=2)
            if phi_c < phi_o
        ]
        self.assertTrue(len(sm_models) > 0)
        self.assertTrue(all(phi_o != 0 for _, phi_o in sm_models))
        weak_models = [
            (phi_c, phi_o)
            for phi_c, phi_o in product((0, 1, 2), repeat=2)
            if phi_c <= phi_o
        ]
        self.assertIn((0, 0), weak_models)

        # Prop. 2 dark-copy stochastic protocol trace invariance on word revision ("glowed" -> "haloed")
        transitions = {
            ("glowed", "reprobe_rim"): (("haloed", Fraction(4, 5)), ("glowed", Fraction(1, 5))),
            ("glowed", "replay_caption"): (("haloed", Fraction(1, 10)), ("glowed", Fraction(9, 10))),
            ("haloed", "reprobe_rim"): (("haloed", Fraction(9, 10)), ("glowed", Fraction(1, 10))),
            ("haloed", "replay_caption"): (("haloed", ONE),),
        }
        for act1, act2 in product(("reprobe_rim", "replay_caption"), repeat=2):
            dist_by_label: dict[int, Counter] = {0: Counter(), 1: Counter()}
            for label in BITS:
                state0 = ("glowed", label)
                for next_u1, p1 in transitions[(state0[0], act1)]:
                    state1 = (next_u1, state0[1])
                    for next_u2, p2 in transitions[(state1[0], act2)]:
                        state2 = (next_u2, state1[1])
                        self.assertEqual(state2[1], label)
                        dist_by_label[label][(state1[0], state2[0])] += p1 * p2
            self.assertEqual(dist_by_label[0], dist_by_label[1])
            self.assertEqual(sum(dist_by_label[0].values(), ZERO), ONE)

        repo_root = Path(__file__).resolve().parents[4]
        dotted_proc = subprocess.run(
            [
                sys.executable,
                "-c",
                (
                    "import sys; p = list(sys.path); "
                    "import experiments.chalmers.code.python.unified_ghz_bell_probe, "
                    "experiments.chalmers.code.python.check_unified_package; "
                    "raise SystemExit(0 if sys.path == p else 1)"
                ),
            ],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(dotted_proc.returncode, 0, dotted_proc.stderr)

        with tempfile.TemporaryDirectory() as tmp_dir_str:
            tmp_dir = Path(tmp_dir_str)
            out_rec = tmp_dir / "probe_receipt.json"
            write_receipt(
                out_rec,
                f"py -3.12 experiments/ana_000_to_chalmers/code/python/unified_ghz_bell_probe.py --write-receipt {out_rec}",
            )
            verify_receipt_file(out_rec)
            written_payload = json.loads(out_rec.read_text(encoding="utf-8"))
            self.assertIn("<custom_path>", str(written_payload["command_line"]))
            self.assertNotIn(str(tmp_dir), str(written_payload["command_line"]))

            verb_a, dest_a, cmd_a, targs_a = _parse_probe_cli(
                ["--write-receipt", str(out_rec), "-v"], repo_root
            )
            self.assertEqual((verb_a, dest_a, targs_a), (2, out_rec.resolve(), []))
            self.assertEqual(
                cmd_a,
                "py -3.12 experiments/ana_000_to_chalmers/code/python/unified_ghz_bell_probe.py -v --write-receipt <custom_path>",
            )
            verb_b, dest_b, cmd_b, targs_b = _parse_probe_cli(
                ["-v", "--receipt-out", "experiments/ana_000_to_chalmers/evidence/unified_ghz_bell_probe_receipt.json"],
                repo_root,
            )
            self.assertEqual(verb_b, 2)
            self.assertEqual(targs_b, [])
            self.assertEqual(
                dest_b,
                (repo_root / "experiments/ana_000_to_chalmers/evidence/unified_ghz_bell_probe_receipt.json").resolve(),
            )
            self.assertEqual(
                cmd_b,
                "py -3.12 experiments/ana_000_to_chalmers/code/python/unified_ghz_bell_probe.py -v --receipt-out experiments/ana_000_to_chalmers/evidence/unified_ghz_bell_probe_receipt.json",
            )

            err_sink = io.StringIO()
            for bad_cli in (
                ["--write-receipt"],
                ["--write-receipt", "-v"],
                ["--receipt-out="],
                ["--receipt-out", str(out_rec), "--write-receipt", str(tmp_dir / "other.json")],
                ["--write-receipt", str(out_rec), "test_qsqrt2_ordered_field_axioms"],
                ["--unknown-flag"],
            ):
                with contextlib.redirect_stderr(err_sink):
                    with self.assertRaises(SystemExit):
                        _parse_probe_cli(bad_cli, repo_root)

            bad_host = json.loads(out_rec.read_text(encoding="utf-8"))
            bad_host["command_line"] = "py -3.12 unified_ghz_bell_probe.py --write-receipt C:/temp/raw.json"
            bad_host_path = tmp_dir / "bad_host.json"
            bad_host_path.write_text(json.dumps(bad_host), encoding="utf-8")
            with self.assertRaises(ValueError):
                verify_receipt_file(bad_host_path)

            bad_sha = json.loads(out_rec.read_text(encoding="utf-8"))
            bad_sha["sha256"] = {}
            bad_sha_path = tmp_dir / "bad_sha.json"
            bad_sha_path.write_text(json.dumps(bad_sha), encoding="utf-8")
            with self.assertRaises(ValueError):
                verify_receipt_file(bad_sha_path)
            bad_sum = json.loads(out_rec.read_text(encoding="utf-8"))
            bad_sum["verification_summary"] = {}
            bad_sum_path = tmp_dir / "bad_sum.json"
            bad_sum_path.write_text(json.dumps(bad_sum), encoding="utf-8")
            with self.assertRaises(ValueError):
                verify_receipt_file(bad_sum_path)


        stage34 = compute_stage3_and_stage4_summary()
        self.assertEqual(stage34["p1_l4_decision_accuracy"], "43/50")
        self.assertEqual(stage34["missing_bit_policies_checked"], 48)
        self.assertEqual(stage34["missing_bit_accuracy"], "1/2")
        self.assertEqual(stage34["l7_memory_minima"], [2, 4, 8])
        self.assertEqual(stage34["der_16571_testimony_rows_separated"], 4)
        self.assertIs(stage34["prop2_dark_copy_trace_invariance"], True)

    def test_receipt_binding_when_present(self) -> None:
        repo_root = Path(__file__).resolve().parents[4]
        default_receipt = (
            repo_root
            / "experiments/ana_000_to_chalmers/evidence/unified_ghz_bell_probe_receipt.json"
        )
        if default_receipt.is_file():
            verify_receipt_file(default_receipt)


_RECEIPT_REPLAY_ONLY_TESTS = frozenset({"test_receipt_binding_when_present"})


TRACKED_RECEIPT_REL_PATHS = (
    "experiments/ana_000_to_chalmers/docs/unified_experiment_protocol.md",
    "experiments/ana_000_to_chalmers/code/python/unified_ghz_bell_probe.py",
    "experiments/ana_000_to_chalmers/code/python/correction_carriers.py",
    "experiments/ana_000_to_chalmers/code/python/classical_control.py",
)


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _git_head(repo_root: Path) -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _format_receipt_rel_or_placeholder(receipt_path: Path, repo_root: Path) -> str:
    try:
        return receipt_path.resolve().relative_to(repo_root).as_posix()
    except ValueError:
        return "<custom_path>"


def _has_raw_host_path(cmd: str, repo_root: Path) -> bool:
    if str(repo_root) in cmd or repo_root.as_posix() in cmd:
        return True
    if re.search(r"[A-Za-z]:[\\/]", cmd):
        return True
    return any(tok in cmd for tok in ("/tmp/", "/var/", "/Users/", "/home/"))


def _sanitize_command_line(command_line: str, receipt_path: Path, repo_root: Path) -> str:
    safe_target = _format_receipt_rel_or_placeholder(receipt_path, repo_root)
    sanitized = command_line
    resolved = receipt_path.resolve()
    candidates = [
        str(resolved),
        resolved.as_posix(),
        str(receipt_path),
        receipt_path.as_posix(),
    ]
    for cand in candidates:
        if cand and cand not in (".", "/"):
            sanitized = sanitized.replace(cand, safe_target)
    for root_str in (str(repo_root) + "\\", repo_root.as_posix() + "/", str(repo_root), repo_root.as_posix()):
        if root_str:
            sanitized = sanitized.replace(root_str, "")
    return sanitized


def verify_receipt_file(receipt_path: Path) -> None:
    repo_root = Path(__file__).resolve().parents[4]
    raw_bytes = receipt_path.read_bytes()
    if b"\r" in raw_bytes:
        raise ValueError(f"Receipt {receipt_path} contains forbidden CR/CRLF bytes")
    payload = json.loads(raw_bytes.decode("utf-8"))
    if payload.get("AuthorityEffect") != "None":
        raise ValueError(f"Receipt {receipt_path} AuthorityEffect != 'None'")
    exit_code_val = payload.get("exit_code")
    if (
        payload.get("status") != "PASS"
        or isinstance(exit_code_val, bool)
        or exit_code_val != 0
    ):
        raise ValueError(f"Receipt {receipt_path} status/exit_code invalid")
    ts_utc = payload.get("timestamp_utc")
    if not isinstance(ts_utc, str) or not re.fullmatch(
        r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", ts_utc
    ):
        raise ValueError(f"Receipt {receipt_path} timestamp_utc invalid")
    git_commit = payload.get("git_commit")
    if not isinstance(git_commit, str) or not re.fullmatch(r"[0-9a-f]{40}", git_commit):
        raise ValueError(f"Receipt {receipt_path} git_commit invalid")
    py_ver = payload.get("python_version")
    if not isinstance(py_ver, str) or not re.fullmatch(r"\d+\.\d+\.\d+(?:[a-z0-9.+-]*)", py_ver):
        raise ValueError(f"Receipt {receipt_path} python_version invalid")
    cmd_line = payload.get("command_line")
    if not isinstance(cmd_line, str) or not cmd_line.strip():
        raise ValueError(f"Receipt {receipt_path} missing non-empty command_line")
    if _has_raw_host_path(cmd_line, repo_root):
        raise ValueError(
            f"Receipt {receipt_path} command_line leaks raw host path: {cmd_line!r}"
        )
    sha_map = payload.get("sha256")
    if not isinstance(sha_map, dict) or set(sha_map) != set(TRACKED_RECEIPT_REL_PATHS):
        raise ValueError(f"Receipt {receipt_path} sha256 keyset mismatch")
    for rel in TRACKED_RECEIPT_REL_PATHS:
        full = repo_root / rel
        if not full.is_file() or _sha256_file(full) != sha_map[rel]:
            raise ValueError(f"Receipt {receipt_path} SHA-256 mismatch for {rel}")
    expected_summary = json.loads(json.dumps(build_verification_summary()))
    if payload.get("verification_summary") != expected_summary:
        raise ValueError(f"Receipt {receipt_path} verification_summary mismatch")


def write_receipt(receipt_path: Path, command_line: str) -> None:
    repo_root = Path(__file__).resolve().parents[4]
    safe_cmd = _sanitize_command_line(command_line, receipt_path, repo_root)
    sha256_map = {}
    for rel in TRACKED_RECEIPT_REL_PATHS:
        full = repo_root / rel
        if not full.is_file():
            raise FileNotFoundError(f"Missing tracked receipt file: {rel}")
        sha256_map[rel] = _sha256_file(full)

    payload = {
        "AuthorityEffect": "None",
        "status": "PASS",
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "command_line": safe_cmd,
        "git_commit": _git_head(repo_root),
        "python_version": sys.version.split()[0],
        "exit_code": 0,
        "sha256": sha256_map,
        "verification_summary": build_verification_summary(),
    }
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        newline="\n",
        dir=receipt_path.parent,
        prefix=f".{receipt_path.name}.",
        suffix=".tmp",
        delete=False,
    ) as tmp_f:
        tmp_f.write(json.dumps(payload, indent=2) + "\n")
        tmp_path = Path(tmp_f.name)
    try:
        verify_receipt_file(tmp_path)
        tmp_path.replace(receipt_path)
        verify_receipt_file(receipt_path)
    finally:
        tmp_path.unlink(missing_ok=True)


def _parse_probe_cli(
    raw_args: list[str], repo_root: Path
) -> tuple[int, Path | None, str | None, list[str]]:
    parser = argparse.ArgumentParser(prog="unified_ghz_bell_probe.py")
    parser.add_argument("--receipt-out", dest="receipt_out", default=None)
    parser.add_argument("--write-receipt", dest="write_receipt", default=None)
    parser.add_argument("-v", "--verbose", action="store_true")
    parser.add_argument("-q", "--quiet", action="store_true")
    parser.add_argument("targets", nargs="*")
    parsed = parser.parse_args(raw_args)

    verbosity = 0 if parsed.quiet else (2 if parsed.verbose else 1)
    out_a = parsed.receipt_out
    out_b = parsed.write_receipt
    for flag_label, val in (("--receipt-out", out_a), ("--write-receipt", out_b)):
        if val is not None:
            cleaned = str(val).strip()
            if not cleaned or cleaned.startswith("-"):
                parser.error(f"{flag_label} requires a destination path")

    receipt_dest: Path | None = None
    flag_used: str | None = None
    if out_a is not None and out_b is not None:
        res_a = Path(str(out_a).strip()).resolve()
        res_b = Path(str(out_b).strip()).resolve()
        if res_a != res_b:
            parser.error("Conflicting paths given to --receipt-out and --write-receipt")
        receipt_dest = res_b
        flag_used = "--write-receipt"
    elif out_b is not None:
        receipt_dest = Path(str(out_b).strip()).resolve()
        flag_used = "--write-receipt"
    elif out_a is not None:
        receipt_dest = Path(str(out_a).strip()).resolve()
        flag_used = "--receipt-out"

    targets = list(parsed.targets)
    if receipt_dest is not None and targets:
        parser.error("Receipt generation requires running the full test suite without target filters")

    rel_cmd: str | None = None
    if receipt_dest is not None and flag_used is not None:
        rel_out = _format_receipt_rel_or_placeholder(receipt_dest, repo_root)
        cmd_parts = ["py -3.12", "experiments/ana_000_to_chalmers/code/python/unified_ghz_bell_probe.py"]
        if parsed.verbose:
            cmd_parts.append("-v")
        cmd_parts.extend([flag_used, rel_out])
        rel_cmd = " ".join(cmd_parts)

    return verbosity, receipt_dest, rel_cmd, targets


def main(argv: list[str] | None = None) -> int:
    raw_args = list(sys.argv[1:] if argv is None else argv)
    repo_root = Path(__file__).resolve().parents[4]
    verbosity, receipt_dest, rel_cmd, targets = _parse_probe_cli(raw_args, repo_root)

    if targets:
        suite = unittest.defaultTestLoader.loadTestsFromNames(
            targets, module=sys.modules[__name__]
        )
    elif receipt_dest is not None:
        all_names = unittest.defaultTestLoader.getTestCaseNames(UnifiedGhzBellProbeTests)
        gen_names = [n for n in all_names if n not in _RECEIPT_REPLAY_ONLY_TESTS]
        suite = unittest.TestSuite(UnifiedGhzBellProbeTests(n) for n in gen_names)
    else:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(UnifiedGhzBellProbeTests)
    runner = unittest.TextTestRunner(verbosity=verbosity)
    result = runner.run(suite)
    if not result.wasSuccessful() or result.testsRun == 0 or len(result.skipped) != 0:
        return 1

    if receipt_dest is not None and rel_cmd is not None:
        write_receipt(receipt_dest, rel_cmd)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
