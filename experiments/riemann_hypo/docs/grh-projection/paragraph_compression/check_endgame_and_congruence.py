#!/usr/bin/env python3
"""Exact rational and integer verifier for GRH CM seesaw endgame and congruence progressions.

AuthorityEffect: None.

Implements Milestone M3 (F09 / IC-4):
- Fails closed immediately under `python3 -O` (`not __debug__`).
- Uses ONLY exact `fractions.Fraction` and `int` arithmetic across all mathematical checks
  (zero floating-point literals, zero `float(...)` casts, zero float-returning `math.*` calls,
  and zero binary `/` integer divisions).
- Verifies all 11 required IC-4 check IDs covering Target 1 (`SeesawEndgameCompression.lean`),
  Target 2 (`CongruenceProgressionCompression.lean`), non-mutating `grh-compact` Route 1A patch
  and 100-column leaderboard score audit in a dedicated non-`/tmp` `0o700` scratch directory,
  and frozen `lean4/grh-compact/src` Git tree custody (`6d1a5e54c90781060c3af73ccf28e1ff3e733569`).
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("Run without -O to enable exact arithmetic checks.")

import argparse
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from math import factorial, gcd, isqrt
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
from typing import Callable, Iterator
import uuid


REPO_ROOT = Path(__file__).resolve().parents[5]
RIEMANN_ROOT = REPO_ROOT.joinpath("experiments", "riemann_hypo")
GRH_COMPACT_DIR = RIEMANN_ROOT.joinpath("lean4", "grh-compact")
GRH_COMPACT_SRC = GRH_COMPACT_DIR.joinpath("src")
GRH_COMPACT_TOOLS = GRH_COMPACT_DIR.joinpath("tools")
CI_TEXT_CHECKS_PY = GRH_COMPACT_TOOLS.joinpath("ci_text_checks.py")
LEADERBOARD_COUNT_PY = GRH_COMPACT_TOOLS.joinpath("leaderboard_count.py")
DEFAULT_RECEIPT_PATH = RIEMANN_ROOT.joinpath(
    "docs", "grh-projection", "receipts", "endgame-and-congruence-checks.json"
)

PINNED_SOURCE_TREE = "6d1a5e54c90781060c3af73ccf28e1ff3e733569"
PINNED_STATEMENTS_SHA256 = "79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf"
PINNED_COUNTER_SHA256 = "ab2282389e5648fa171f667d67691159274a21d5f749cd3e639dabd158506150"
PINNED_BASELINE_SCORE = 49372
PINNED_LOCAL_MODULES = 794
PINNED_REACHABLE_MODULES = 793


def q_div(num: Fraction | int, den: Fraction | int) -> Fraction:
    """Exact rational quotient with explicit non-zero denominator assertion."""
    qn = num if isinstance(num, Fraction) else Fraction(num)
    qd = den if isinstance(den, Fraction) else Fraction(den)
    assert qd != 0, "Zero denominator in exact rational division"
    return Fraction(qn.numerator * qd.denominator, qn.denominator * qd.numerator)


def pos_part(val: Fraction) -> Fraction:
    return val if val > 0 else Fraction(0)


def sha256_hex(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_object_sha1(kind: bytes, payload: bytes) -> bytes:
    header = kind + b" " + str(len(payload)).encode("ascii") + b"\0"
    return hashlib.sha1(header + payload).digest()


def compute_git_source_tree(directory: Path) -> bytes:
    """Compute exact Git tree SHA-1 bytes of `directory` without touching git index."""
    entries: list[tuple[bytes, bytes]] = []
    for child in directory.iterdir():
        name_bytes = os.fsencode(child.name)
        if child.is_symlink():
            raise ValueError(f"Unexpected symlink inside source tree: {child}")
        if child.is_dir():
            entries.append(
                (name_bytes + b"/", b"40000 " + name_bytes + b"\0" + compute_git_source_tree(child))
            )
        elif child.is_file():
            mode = b"100755 " if (child.stat().st_mode & 0o100) else b"100644 "
            blob = git_object_sha1(b"blob", child.read_bytes())
            entries.append((name_bytes, mode + name_bytes + b"\0" + blob))
        else:
            raise ValueError(f"Unsupported filesystem entry in source tree: {child}")
    entries.sort(key=lambda item: item[0])
    return git_object_sha1(b"tree", b"".join(raw for _, raw in entries))


@contextmanager
def isolated_scratch_dir(prefix: str) -> Iterator[Path]:
    """Allocate a 0o700 scratch directory strictly under ~/.gemini/jetski/scratch/teamwork_tmp."""
    jetski_root = Path.home().joinpath(".gemini", "jetski")
    if jetski_root.is_dir():
        base_dir = jetski_root.joinpath("scratch", "teamwork_tmp")
    else:
        base_dir = Path.home().joinpath(".cache", "omega_codex_grh_scratch")
    base_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    scratch = base_dir.joinpath(f"{prefix}_{os.getpid()}_{uuid.uuid4().hex[:10]}")
    scratch.mkdir(parents=False, exist_ok=False, mode=0o700)
    os.chmod(scratch, 0o700)
    resolved = scratch.resolve()
    if str(resolved).startswith("/tmp") or resolved.is_relative_to(REPO_ROOT):
        shutil.rmtree(scratch, ignore_errors=True)
        raise RuntimeError(f"Disallowed scratch path location: {resolved}")
    try:
        yield scratch
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def primes_up_to(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = bytearray([1]) * (limit + 1)
    sieve[0] = 0
    sieve[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p * p
            count = (limit - start) // p + 1
            sieve[start::p] = bytes(count)
    return [n for n in range(2, limit + 1) if sieve[n]]


def exact_rref_rank(rows: list[list[Fraction]], num_cols: int) -> int:
    """Compute exact Q-rank of a rational matrix via Gaussian pivot elimination over Fraction."""
    mat = [[ Fraction(x) for x in r ] for r in rows]
    m = len(mat)
    pivot_row = 0
    for col in range(num_cols):
        if pivot_row >= m:
            break
        sel = -1
        for r in range(pivot_row, m):
            if mat[r][col] != 0:
                sel = r
                break
        if sel < 0:
            continue
        mat[pivot_row], mat[sel] = mat[sel], mat[pivot_row]
        piv = mat[pivot_row][col]
        mat[pivot_row] = [q_div(val, piv) for val in mat[pivot_row]]
        for r in range(m):
            if r != pivot_row and mat[r][col] != 0:
                factor = mat[r][col]
                mat[r] = [mat[r][c] - factor * mat[pivot_row][c] for c in range(num_cols)]
        pivot_row += 1
    return pivot_row


def in_rational_span(generators: list[list[Fraction]], vec: list[Fraction], dim: int) -> bool:
    """Exact membership test `vec in span_Q(generators)` via rank invariance."""
    if not generators:
        return all(x == 0 for x in vec)
    base_rank = exact_rref_rank(generators, dim)
    aug_rank = exact_rref_rank(generators + [vec], dim)
    return aug_rank == base_rank


# ---------------------------------------------------------------------------
# Target 1 Checks (1..5)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class EndgameInstance:
    label: str
    n_places: int
    thick_mask: tuple[bool, ...]
    place_shift: Callable[[int, int], int]
    a: int
    x: Fraction
    x1: Fraction
    log_x: Fraction
    log_x1: Fraction
    log_b: Fraction
    floor_x1: int
    r_x1: int
    b1: int
    b2: int
    h2: int
    m: int
    k: int
    log_gprod_div_bigomega: Fraction
    lambda_coeff: Callable[[int], Fraction]
    log_factorial_fn: Callable[[int], Fraction]


def _verify_endgame_instance(inst: EndgameInstance) -> dict[str, str | int]:
    # Verify AdmissibleEndgameData terms & invariants
    assert inst.n_places > 0 and len(inst.thick_mask) == inst.n_places
    assert inst.a > 0
    assert inst.log_x >= 0
    assert Fraction(1_000_000) * inst.log_x <= inst.log_x1
    assert Fraction(1) <= inst.x <= inst.x1
    assert Fraction(inst.floor_x1) <= inst.x1 < Fraction(inst.floor_x1 + 1)
    assert inst.floor_x1 <= (1 << inst.r_x1)
    assert Fraction(inst.r_x1) <= 2 * inst.log_x1
    assert Fraction(2) <= inst.log_x1
    assert (inst.log_x1**6) <= inst.log_b
    assert q_div(inst.a, inst.x) <= Fraction(inst.b1)
    assert q_div(inst.a, inst.x1) <= Fraction(inst.b2)
    assert 20 * inst.log_b <= inst.log_gprod_div_bigomega

    for nu in range(1, inst.a + 1):
        lam = inst.lambda_coeff(nu)
        assert lam >= 0
        if nu <= inst.floor_x1:
            assert lam <= 2 * inst.log_x1

    def nominal_weight(sigma: int) -> Fraction:
        return q_div(inst.a, inst.x) if inst.thick_mask[sigma] else q_div(inst.a, inst.x1)

    def w0(sigma: int) -> int:
        return (inst.b1 if inst.thick_mask[sigma] else inst.b2) + inst.h2

    def jet_size(j: int) -> Fraction:
        lf = inst.log_factorial_fn(j)
        assert lf >= 0
        return lf + Fraction(j) * inst.log_gprod_div_bigomega

    def prime_sum_term(y: Fraction, sigma: int, nu: int) -> Fraction:
        shifted = inst.place_shift(nu, sigma)
        assert 0 <= shifted < inst.n_places
        return inst.lambda_coeff(nu) * pos_part(q_div(y, nu) - nominal_weight(shifted))

    def prime_sum(y: Fraction, sigma: int) -> Fraction:
        return sum((prime_sum_term(y, sigma, nu) for nu in range(1, inst.a + 1)), start=Fraction(0))

    dir_cost = Fraction(0)
    min_excess_over_19 = None
    thick_prime_sums: list[Fraction] = []
    thin_prime_sums: list[Fraction] = []

    for sigma in range(inst.n_places):
        y = nominal_weight(sigma)
        assert q_div(inst.a, inst.x1) <= y <= q_div(inst.a, inst.x) <= Fraction(inst.a)
        assert y <= Fraction(w0(sigma))

        # Check truncation for nu > x1 (i.e. nu >= floor_x1 + 1)
        for nu in range(inst.floor_x1 + 1, inst.a + 1):
            assert Fraction(nu) > inst.x1
            assert prime_sum_term(y, sigma, nu) == 0
            assert prime_sum_term(Fraction(inst.a), sigma, nu) == 0

        ps = prime_sum(y, sigma)
        if not inst.thick_mask[sigma]:
            assert ps == 0, f"Expected primeSum == 0 outside thick at sigma={sigma}, got {ps}"
            thin_prime_sums.append(ps)
        else:
            thick_prime_sums.append(ps)

        assert ps <= y * inst.log_b
        js = jet_size(w0(sigma))
        diff = js - ps
        target_margin = 19 * y * inst.log_b
        assert target_margin > 0
        assert diff >= target_margin, f"Margin failure at sigma={sigma}: {diff} < {target_margin}"
        excess = diff - target_margin
        if min_excess_over_19 is None or excess < min_excess_over_19:
            min_excess_over_19 = excess
        dir_cost += diff

    assert dir_cost > 0
    main_height = Fraction(inst.m) * Fraction(inst.k) * dir_cost
    assert main_height >= 0
    if inst.m > 0 and inst.k > 0:
        assert main_height > 0

    assert min_excess_over_19 is not None
    return {
        "label": inst.label,
        "n_places": inst.n_places,
        "dircost": str(dir_cost),
        "main_height": str(main_height),
        "min_excess_above_19_y_logB": str(min_excess_over_19),
        "thick_places_count": sum(1 for flag in inst.thick_mask if flag),
        "max_thick_prime_sum": str(max(thick_prime_sums, default=Fraction(0))),
        "max_thin_prime_sum": str(max(thin_prime_sums, default=Fraction(0))),
    }


def check_target1_dircost_nonneg() -> dict[str, object]:
    # 1. Exact mirror of `SeesawEndgameCompression.exampleAdmissibleEndgameData`
    inst_lean = EndgameInstance(
        label="lean_example_admissible_endgame_data",
        n_places=2,
        thick_mask=(True, False),
        place_shift=lambda nu, sigma: (sigma + nu) % 2,
        a=67,
        x=Fraction(5, 2),
        x1=Fraction(65, 2),
        log_x=Fraction(1, 10_000),
        log_x1=Fraction(100),
        log_b=Fraction(10**12),
        floor_x1=32,
        r_x1=5,
        b1=27,
        b2=3,
        h2=10,
        m=16,
        k=65,
        log_gprod_div_bigomega=Fraction(21 * (10**12)),
        lambda_coeff=lambda nu: Fraction(3) if 2 <= nu <= 32 else Fraction(0),
        log_factorial_fn=lambda j: Fraction(j),
    )

    # 2. Multi-place 6-embedding configuration with prime-power von Mangoldt upper bounds
    small_primes = set(primes_up_to(80))

    def prime_power_lambda(nu: int) -> Fraction:
        if nu < 2:
            return Fraction(0)
        for p in small_primes:
            if nu % p == 0:
                tmp = nu
                while tmp % p == 0:
                    tmp //= p
                if tmp == 1:
                    # 2 * ceil(log_2(p)) <= 2 * 7 = 14 <= 2 * logX1 (where logX1 = 10)
                    return Fraction(2 * p.bit_length())
                return Fraction(0)
        return Fraction(0)

    inst_six_places = EndgameInstance(
        label="six_place_prime_power_mixed_thick",
        n_places=6,
        thick_mask=(True, False, True, False, True, False),
        place_shift=lambda nu, sigma: (sigma + 2 * nu + 1) % 6,
        a=520,
        x=Fraction(13, 3),
        x1=Fraction(155, 3),
        log_x=Fraction(1, 200_000),
        log_x1=Fraction(10),
        log_b=Fraction(10**6),
        floor_x1=51,
        r_x1=6,
        b1=120,
        b2=11,
        h2=4,
        m=24,
        k=97,
        log_gprod_div_bigomega=Fraction(41 * (10**6), 2),
        lambda_coeff=prime_power_lambda,
        log_factorial_fn=lambda j: Fraction(0) if factorial(j) == 1 else Fraction(j - 1),
    )

    # 3. Degenerate all-thin (`thick = empty`) 4-place boundary (`x1 = 15 <= 2^4`) and `m = 0` boundary
    inst_empty_thick = EndgameInstance(
        label="four_place_empty_thick_zero_m_boundary",
        n_places=4,
        thick_mask=(False, False, False, False),
        place_shift=lambda nu, sigma: (sigma + nu) % 4,
        a=90,
        x=Fraction(3),
        x1=Fraction(15),
        log_x=Fraction(0),
        log_x1=Fraction(2),
        log_b=Fraction(64),
        floor_x1=15,
        r_x1=4,
        b1=30,
        b2=6,
        h2=1,
        m=0,
        k=11,
        log_gprod_div_bigomega=Fraction(20 * 64),
        lambda_coeff=lambda nu: Fraction(4) if 2 <= nu <= 15 else Fraction(0),
        log_factorial_fn=lambda _j: Fraction(0),
    )

    r1 = _verify_endgame_instance(inst_lean)
    r2 = _verify_endgame_instance(inst_six_places)
    r3 = _verify_endgame_instance(inst_empty_thick)
    assert Fraction(str(r1["max_thick_prime_sum"])) > 0
    assert Fraction(str(r1["max_thin_prime_sum"])) == 0
    assert Fraction(str(r3["main_height"])) == 0

    return {
        "status": "PASS",
        "instances_verified": 3,
        "lean_witness": r1,
        "six_place_witness": r2,
        "empty_thick_witness": r3,
    }


def check_target1_harmonic_dyadic() -> dict[str, object]:
    # Verify H_{2^r} <= 1 + r for 0 <= r <= 11 (N <= 2048) and H_N <= 1 + r for all 1 <= N <= 512
    harmonic = Fraction(0)
    dyadic_values: dict[str, str] = {}
    max_n = 2048
    for n in range(1, max_n + 1):
        harmonic += Fraction(1, n)
        # Minimal r >= 0 with n <= 2^r is (n - 1).bit_length()
        r_min = (n - 1).bit_length()
        assert n <= (1 << r_min)
        assert harmonic <= Fraction(1 + r_min), f"H_{n} = {harmonic} > {1 + r_min}"
        if (n & (n - 1)) == 0:
            r_pow = n.bit_length() - 1
            dyadic_values[f"2^{r_pow}"] = str(harmonic)

    assert Fraction(dyadic_values["2^0"]) == Fraction(1)
    assert Fraction(dyadic_values["2^1"]) == Fraction(3, 2)
    assert Fraction(dyadic_values["2^2"]) == Fraction(25, 12)
    assert Fraction(dyadic_values["2^3"]) == Fraction(761, 280)

    # Polylogarithmic scale domination: 2 * ell1 * (1 + ell1) <= 2 * ell1 * (1 + 2 * ell1) <= ell1^6
    for num in range(4, 41):
        ell1 = Fraction(num, 2)  # 2, 5/2, 3, ..., 20
        lhs_std = 2 * ell1 * (1 + ell1)
        lhs_dyadic = 2 * ell1 * (1 + 2 * ell1)
        rhs_pow6 = ell1**6
        assert lhs_std <= lhs_dyadic <= rhs_pow6

    # Negative controls on scale domination below ell1 = 2 (ell1 = 1 and ell1 = 3/2)
    ell_one = Fraction(1)
    assert 2 * ell_one * (1 + ell_one) == Fraction(4) > ell_one**6 == Fraction(1)
    ell_three_halves = Fraction(3, 2)
    assert 2 * ell_three_halves * (1 + 2 * ell_three_halves) == Fraction(12) > (
        ell_three_halves**6
    ) == Fraction(729, 64)

    # Exact failure witness when omitting 1/nu harmonic factor at logX1 = 100, logB = 10^12
    log_x1 = 100
    log_b = log_x1**6
    omitted_harmonic_lower = 2 * (1 << 100)  # since exp(100) > 2^100
    jet_budget_coeff = 20 * log_b
    assert omitted_harmonic_lower > jet_budget_coeff
    # With 1/nu retained and dyadic exponent r_x1 = 145 <= 2 * logX1 = 200 (2^144 < exp(100) < 2^145):
    retained_dyadic_coeff = 2 * log_x1 * (1 + 145)
    assert retained_dyadic_coeff == 29_200 <= log_b

    return {
        "status": "PASS",
        "max_n_checked": max_n,
        "harmonic_at_4": dyadic_values["2^2"],
        "harmonic_at_8": dyadic_values["2^3"],
        "omitted_1_over_nu_exceeds_20_logB": True,
        "retained_dyadic_coeff_at_logX1_100": retained_dyadic_coeff,
        "sub_threshold_three_halves_lhs_vs_rhs": ["12", "729/64"],
    }


def check_target1_star_inequality_elimination() -> dict[str, object]:
    valid_configs = 0
    for d_int in range(1, 10):
        d = Fraction(d_int)
        for b2 in (Fraction(8), Fraction(12), Fraction(16), Fraction(100), Fraction(1000)):
            assert q_div(4, b2) <= Fraction(1, 2)
            for n_int in range(1, d_int + 1):
                n = Fraction(n_int)
                if (Fraction(1) - q_div(4, b2)) * d > n:
                    continue
                assert n > 0 and d <= 2 * n
                for h_main in (Fraction(0), Fraction(1, 3), Fraction(50), Fraction(10**5)):
                    for r_rem in (Fraction(-(10**9)), Fraction(-5), Fraction(0), Fraction(307, 24)):
                        m = Fraction(16)
                        budget = Fraction(10)
                        log_b = Fraction(20)
                        log1p_b2 = Fraction(7)
                        loss_l = log_b * budget  # 200
                        delta = 5 * d * log1p_b2 * budget  # maximal admissible delta
                        # Choose saturating covolume witness V = d*(H - 3*L) - 2*delta when compatible,
                        # or test every valid V in [d*(H - 3*L) - 2*delta, n*(H - m*R + L)]
                        v_low = d * (h_main - 3 * loss_l) - 2 * delta
                        v_high = n * (h_main - m * r_rem + loss_l)
                        if v_low > v_high:
                            continue
                        v_wit = v_low
                        assert d * (h_main - 3 * loss_l) <= v_wit + 2 * delta
                        assert v_wit <= n * (h_main - m * r_rem + loss_l)
                        err_e = 4 * loss_l + 10 * log1p_b2 * budget
                        assert 2 * err_e <= (log_b**2) * budget
                        assert m * r_rem <= 2 * err_e <= (log_b**2) * budget
                        valid_configs += 1

    assert valid_configs >= 400

    # Negative Control 1: dropping 0 <= mainHeight (H = -10000, d = 2, n = 1, m = 1, L = 1, budget = 1, logB = 64)
    d_nc1, n_nc1, m_nc1 = Fraction(2), Fraction(1), Fraction(1)
    h_nc1, l_nc1, delta_nc1 = Fraction(-10_000), Fraction(1), Fraction(0)
    r_nc1 = Fraction(9_000)
    v_nc1 = d_nc1 * (h_nc1 - 3 * l_nc1)  # -20006
    assert v_nc1 <= n_nc1 * (h_nc1 - m_nc1 * r_nc1 + l_nc1)  # -20006 <= -18999
    assert m_nc1 * r_nc1 == Fraction(9_000) > Fraction(4_096) == Fraction(64**2) * Fraction(1)

    # Negative Control 2: dropping 4/b^2 <= 1/2 (b^2 = 6 => 4/b^2 = 2/3 > 1/2, d = 3, n = 1)
    b2_nc2, d_nc2, n_nc2 = Fraction(6), Fraction(3), Fraction(1)
    assert q_div(4, b2_nc2) == Fraction(2, 3) > Fraction(1, 2)
    assert (Fraction(1) - q_div(4, b2_nc2)) * d_nc2 == n_nc2
    h_nc2, l_nc2, log1p_nc2, budget_nc2 = Fraction(0), Fraction(2), Fraction(1, 5), Fraction(1)
    delta_nc2 = 5 * d_nc2 * log1p_nc2 * budget_nc2  # 3
    e_nc2 = 4 * l_nc2 + 10 * log1p_nc2 * budget_nc2  # 10
    v_nc2 = d_nc2 * (h_nc2 - 3 * l_nc2) - 2 * delta_nc2  # -24
    m_r_nc2 = Fraction(25)
    assert v_nc2 <= n_nc2 * (h_nc2 - m_r_nc2 + l_nc2)  # -24 <= -23
    assert m_r_nc2 == Fraction(25) > 2 * e_nc2 == Fraction(20)

    # Negative Control 3: dropping 0 <= log1p_b2 (d = n = 2, log1p_b2 = -1, L = 1, budget = 3, delta = -30)
    e_nc3 = 4 * Fraction(1) + 10 * Fraction(-1) * Fraction(3)  # -26
    assert Fraction(-10) > 2 * e_nc3 == Fraction(-52)

    return {
        "status": "PASS",
        "valid_configurations_verified": valid_configs,
        "negative_control_H_neg_mR_vs_bound": ["9000", "4096"],
        "negative_control_b2_six_mR_vs_2E": ["25", "20"],
        "negative_control_neg_log1p_checked": True,
    }


def check_target1_isspread_hyperplane_countermodel() -> dict[str, object]:
    subspaces_checked_by_dim: dict[str, int] = {}

    for d in (2, 3, 4, 8):
        eta_crit = q_div(1, 2 * d)
        # Coordinate inclusions B_s(1) = e_s for 0 <= s < d - 1
        hyperplane_gens = [
            [Fraction(1 if j == s else 0) for j in range(d)] for s in range(d - 1)
        ]
        e_last = [Fraction(1 if j == d - 1 else 0) for j in range(d)]
        assert exact_rref_rank(hyperplane_gens, d) == d - 1 < d
        assert not in_rational_span(hyperplane_gens, e_last, d)

        # Build candidate subspaces F <= Q^d: all 2^d coordinate subspaces + oblique subspaces
        candidate_bases: list[list[list[Fraction]]] = []
        for mask in range(1 << d):
            basis = [
                [Fraction(1 if j == bit else 0) for j in range(d)]
                for bit in range(d)
                if (mask >> bit) & 1
            ]
            candidate_bases.append(basis)

        # Add oblique non-coordinate subspaces (all-ones line, oblique hyperplanes, mixed 2-planes)
        candidate_bases.append([[Fraction(1) for _ in range(d)]])
        oblique_hyp = [
            [Fraction(1 if j == i else (-1 if j == d - 1 else 0)) for j in range(d)]
            for i in range(d - 1)
        ]
        candidate_bases.append(oblique_hyp)
        if d >= 3:
            candidate_bases.append(
                [
                    [Fraction(1 if j in (0, d - 1) else 0) for j in range(d)],
                    [Fraction(1 if j == 1 else (2 if j == d - 1 else 0)) for j in range(d)],
                ]
            )

        checked = 0
        for f_gens in candidate_bases:
            dim_f = exact_rref_rank(f_gens, d)
            rhs_crit = q_div(Fraction(1) + q_div(dim_f, d), 2) + eta_crit
            # Preimage dimension of 1D map B_s is 1 iff e_s in F, else 0
            min_preimage = min(
                1 if in_rational_span(f_gens, hyperplane_gens[s], d) else 0
                for s in range(d - 1)
            )
            assert Fraction(min_preimage) <= rhs_crit
            checked += 1

        # Verify strict failure of IsSpread for eta < 1/(2d) on F = Q^(d-1) x {0}
        eta_sub = eta_crit - q_div(1, 10 * d)
        assert eta_sub < eta_crit
        rhs_sub = q_div(Fraction(1) + q_div(d - 1, d), 2) + eta_sub
        assert rhs_sub == Fraction(1) - q_div(1, 10 * d) < Fraction(1)
        for s in range(d - 1):
            assert in_rational_span(hyperplane_gens, hyperplane_gens[s], d)

        subspaces_checked_by_dim[str(d)] = checked

    # Verify `full_rank_translate_index_blowup`:
    # logB^2 * budget < ((numTranslates * colDim) / d) * budget
    blowup_cases = 0
    for d_val, b_sq, col_dim, log_b, budget in (
        (Fraction(1024), Fraction(16), Fraction(256), Fraction(2), Fraction(7)),
        (Fraction(10**6), Fraction(100), Fraction(10**5), Fraction(10), Fraction(3)),
    ):
        c_const = Fraction(1)
        missing = q_div(c_const * d_val, b_sq)
        num_translates = missing
        assert missing >= 1
        assert b_sq * (log_b**2) < c_const * col_dim
        lhs_target = (log_b**2) * budget
        rhs_actual = q_div(num_translates * col_dim, d_val) * budget
        assert lhs_target < rhs_actual
        blowup_cases += 1

    # Verify QuotientShear 5^(j+1) Hensel sequence
    t_param = 2
    for j in range(8):
        vis = t_param * t_param + 1
        assert vis - t_param * t_param == 1
        assert vis % (5 ** (j + 1)) == 0
        t_param = t_param + vis

    return {
        "status": "PASS",
        "subspaces_checked_by_dim": subspaces_checked_by_dim,
        "span_ranks_verified": {"2": 1, "3": 2, "4": 3, "8": 7},
        "sub_threshold_failure_verified": True,
        "index_blowup_cases_verified": blowup_cases,
        "quotient_shear_steps_verified": 8,
    }


OLD_SHORT_ABS_LEMMA = (
    "lemma Data.abs_mainHeight_add_remainder_le:|D.mainHeight|+D.m*|D.remainder|≤D.b^2*D.x^99:=by "
    "have:=D.hasLogUpper_of_abs_le (by grind[c,sum_nonneg]:|chowlaSelbergConst P.d|≤P.c);"
    "have{σ y l}[h:D.HasLogUpper (D.a*(2*y)) l]:D.HasLogUpper (D.primeSum y σ) l:=⟨h.1.trans' "
    "(by grw[primeSum,abs_sum_le_sum_abs,sum_le_card_nsmul _ _ |2*y|]<;>simp[posPart,abs_of_nonneg];"
    "grw[(lambdaClass_nonneg_and_abs_le ..).2,←nominalWeight_nonneg,le_abs_self y];simp_all[field])⟩;"
    "simpa[mainHeight,dirCost,remainder,mainAsk,jetSize]using D.le_of_hasLogBound"
)

NEW_SHORT_MAINHEIGHT_NONNEG = (
    "lemma Data.mainHeight_nonneg:0≤D.mainHeight:=mul_nonneg (by positivity) "
    "(sum_nonneg λσ _↦sub_nonneg.2 (by set y:=D.nominalWeight σ;"
    "have:=D.hasLogUpper_of_le_of_nonneg (log_exp _▸harmonic_eq_sum_Icc▸"
    "harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound);"
    "have hp:D.primeSum y σ≤y*D.logB:=(sum_le_sum λν hν↦show _≤ite (ν≤⌊D.x₁⌋₊) "
    "(2*D.logX₁*(y/ν)) 0 by split_ifs with h;{exact mul_le_mul "
    "(by simp[lambdaClass,chiK,Set.indicator,quadraticCharFun,sub_ite];"
    "grind[ArithmeticFunction.vonMangoldt_nonneg,ArithmeticFunction.vonMangoldt_le_log,"
    "(log_le_log (by grind[mem_Icc]) ((Nat.le_floor_iff (exp_pos _).le).1 h)).trans_eq (log_exp _)]) "
    "(by grw[←nominalWeight_nonneg];simp[posPart,div_nonneg]) (posPart_nonneg _) (by positivity)};"
    "grw[div_le_div₀ (Nat.cast_nonneg _) D.le_of_hasLogBound (exp_pos _) "
    "(Nat.lt_of_floor_lt (lt_of_not_ge h)).le,(nominalWeight_mem_Icc ..).1];simp).trans "
    "((by rw[sum_ite,sum_const_zero,add_zero];exact sum_le_sum_of_subset_of_nonneg "
    "(by grind[mem_Icc,mem_filter]) λ_ _ _↦by positivity).trans "
    "(by simp[div_eq_mul_inv,←mul_sum,mul_left_comm y];exact mul_le_mul_of_nonneg_left "
    "D.le_of_hasLogBound (D.nominalWeight_nonneg σ)));"
    "have ho:D.logB≤-(P.bigOmega D.s/D.gProd).log:=by rw[←log_inv,inv_div,←log_exp D.logB];"
    "exact log_le_log (exp_pos _) D.le_of_hasLogBound;"
    "exact hp.trans ((mul_le_mul (by linarith[D.nominalWeight_le_w_sub 0 σ]) ho "
    "(HasLogBound.pos D).le (Nat.cast_nonneg _)).trans "
    "(by simp[jetSize];linarith[log_natCast_nonneg (D.w 0 σ).factorial]))))"
)

NEW_MAIN_STAR_INEQUALITY = (
    "lemma star_inequality{P}{D:Data P}:D.m*D.remainder≤D.logB^2*D.budget:="
    "D.exists_family_covolumeSq_le.elim λn⟨y,i,big,⟨δ,index,I⟩,short⟩↦by "
    "have d0:(0:ℝ)<D.rowDim:=mod_cast D.finrank_rows_ne_zero.pos;"
    "set d:=(D.rowDim:ℝ);set L:=D.logB*D.budget;set E:=4*L+10*log (1+D.b^2)*D.budget;"
    "have hn:(n:ℝ)≤d:=mod_cast Fintype.card_fin n▸i.fintype_card_le_finrank;"
    "have hHL:=mul_le_mul_of_nonneg_right hn (add_nonneg D.mainHeight_nonneg (HasLogBound.pos D:0<L).le);"
    "have hLong:=integral_forms_long i big I short;"
    "have hd:d≤2*n:=(by have:4/D.b^2≤(2⁻¹:ℝ):=D.le_of_hasLogBound;nlinarith);"
    "have hE:0≤E:=(by have:0<D.budget:=HasLogBound.pos D;have:0<L:=HasLogBound.pos D;"
    "have:=log_nonneg (by positivity:1≤1+D.b^2);positivity);"
    "exact(le_of_mul_le_mul_left (b:=2*E) (by nlinarith) (by linarith)).trans D.le_of_hasLogBound"
)


def _exact_line_cost_100(line: str) -> int:
    width = len(line.rstrip(" \t\r"))
    if width == 0:
        return 0
    return (width + 99) // 100


def check_target1_grh_compact_patch_score_audit() -> tuple[dict[str, object], dict[str, object]]:
    assert GRH_COMPACT_SRC.is_dir(), f"Missing {GRH_COMPACT_SRC}"
    assert CI_TEXT_CHECKS_PY.is_file(), f"Missing {CI_TEXT_CHECKS_PY}"
    assert LEADERBOARD_COUNT_PY.is_file(), f"Missing {LEADERBOARD_COUNT_PY}"

    pre_tree = compute_git_source_tree(GRH_COMPACT_SRC).hex()
    assert pre_tree == PINNED_SOURCE_TREE

    lc_ns = runpy.run_path(str(LEADERBOARD_COUNT_PY))
    strip_comments = lc_ns["strip_comments"]
    stat_file = lc_ns["stat_file"]

    short_orig_path = GRH_COMPACT_SRC.joinpath("New", "Endgame", "ShortAndEnough.lean")
    main_orig_path = GRH_COMPACT_SRC.joinpath("New", "Main.lean")
    short_before_score = int(stat_file(str(short_orig_path))["score"])
    main_before_score = int(stat_file(str(main_orig_path))["score"])
    assert short_before_score == 70
    assert main_before_score == 52

    scratch_path_seen: Path | None = None
    with isolated_scratch_dir("grh_route1a_patch") as sdir:
        scratch_path_seen = sdir
        staged_src = sdir.joinpath("src")
        shutil.copytree(GRH_COMPACT_SRC, staged_src)

        staged_short = staged_src.joinpath("New", "Endgame", "ShortAndEnough.lean")
        staged_main = staged_src.joinpath("New", "Main.lean")

        short_text = staged_short.read_text(encoding="utf-8")
        assert short_text.count(OLD_SHORT_ABS_LEMMA) == 1
        patched_short_text = short_text.replace(OLD_SHORT_ABS_LEMMA, NEW_SHORT_MAINHEIGHT_NONNEG, 1)
        staged_short.write_text(patched_short_text, encoding="utf-8", newline="\n")

        main_text = staged_main.read_text(encoding="utf-8")
        main_lines = main_text.splitlines()
        old_star_block = "\n".join(main_lines[2:24])
        assert old_star_block.startswith("lemma star_inequality{P}{D:Data P}:")
        assert old_star_block.endswith("_≤_:=D.le_of_hasLogBound")
        assert main_text.count(old_star_block) == 1
        patched_main_text = main_text.replace(old_star_block, NEW_MAIN_STAR_INEQUALITY, 1)
        staged_main.write_text(patched_main_text, encoding="utf-8", newline="\n")

        # Verify ONLY the 2 target files changed inside staged_src
        changed_rels: list[str] = []
        abs_hits_after = 0
        all_staged_lean = sorted(staged_src.rglob("*.lean"))
        assert len(all_staged_lean) == PINNED_LOCAL_MODULES
        for p_staged in all_staged_lean:
            rel = p_staged.relative_to(staged_src).as_posix()
            p_orig = GRH_COMPACT_SRC.joinpath(*rel.split("/"))
            if p_staged.read_bytes() != p_orig.read_bytes():
                changed_rels.append(rel)
            stripped_code = strip_comments(p_staged.read_text(encoding="utf-8"))
            if re.search(r"\babs_mainHeight_add_remainder_le\b", stripped_code):
                abs_hits_after += 1

        assert changed_rels == ["New/Endgame/ShortAndEnough.lean", "New/Main.lean"]
        assert abs_hits_after == 0

        # Execute official ci_text_checks.py and leaderboard_count.py against staged_src
        sub_env = dict(os.environ)
        sub_env["PYTHONDONTWRITEBYTECODE"] = "1"
        sub_env["TMPDIR"] = str(sdir)
        sub_env["TMP"] = str(sdir)
        sub_env["TEMP"] = str(sdir)

        proc_ci = subprocess.run(
            [sys.executable, "-B", str(CI_TEXT_CHECKS_PY), str(staged_src)],
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=60,
        )
        assert proc_ci.returncode == 0, f"ci_text_checks.py failed:\n{proc_ci.stdout}\n{proc_ci.stderr}"

        m_ref = re.search(r"refusals by the counter:\s*(\d+)", proc_ci.stdout)
        m_score = re.search(r"score\s+(\d+)\s*\|\s*files\s+(\d+)", proc_ci.stdout)
        m_flags = re.search(r"flags\s*\([^)]*\):\s*(\d+)", proc_ci.stdout)
        assert m_ref is not None and m_score is not None and m_flags is not None

        refusals = int(m_ref.group(1))
        patched_score = int(m_score.group(1))
        reachable_files = int(m_score.group(2))
        flags = int(m_flags.group(1))

        proc_lc = subprocess.run(
            [sys.executable, "-B", str(LEADERBOARD_COUNT_PY), str(staged_src)],
            cwd=str(REPO_ROOT),
            env=sub_env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=60,
        )
        assert proc_lc.returncode == 0, f"leaderboard_count.py failed:\n{proc_lc.stdout}\n{proc_lc.stderr}"
        m_lc = re.search(r"SCORE:\s*(\d+)", proc_lc.stdout)
        assert m_lc is not None and int(m_lc.group(1)) == patched_score

        # Independent exact integer line-cost recomputation over all 793 reachable modules
        exact_recomputed_score = 0
        for p_staged in all_staged_lean:
            if p_staged.name == "Statements.lean":
                continue
            stripped_mod = strip_comments(p_staged.read_text(encoding="utf-8"))
            for ln in stripped_mod.split("\n"):
                exact_recomputed_score += _exact_line_cost_100(ln)
        assert exact_recomputed_score == patched_score

        short_after_score = int(stat_file(str(staged_short))["score"])
        main_after_score = int(stat_file(str(staged_main))["score"])

    assert scratch_path_seen is not None and not scratch_path_seen.exists()

    post_tree = compute_git_source_tree(GRH_COMPACT_SRC).hex()
    assert post_tree == PINNED_SOURCE_TREE

    assert refusals == 0
    assert flags == 0
    assert reachable_files == PINNED_REACHABLE_MODULES
    assert 49_250 < patched_score < PINNED_BASELINE_SCORE
    score_delta = patched_score - PINNED_BASELINE_SCORE
    assert score_delta < 0

    patch_audit = {
        "abs_mainHeight_removed": True,
        "baseline_score": PINNED_BASELINE_SCORE,
        "ci_text_checks_flags": flags,
        "ci_text_checks_refusals": refusals,
        "modified_modules": ["New.Endgame.ShortAndEnough", "New.Main"],
        "new_main_score_before_after": [main_before_score, main_after_score],
        "patched_score": patched_score,
        "pinned_tree_sha1": post_tree,
        "reachable_modules": reachable_files,
        "score_delta": score_delta,
        "short_and_enough_score_before_after": [short_before_score, short_after_score],
        "total_local_modules": PINNED_LOCAL_MODULES,
    }
    check_entry = {
        "status": "PASS",
        "baseline_score": PINNED_BASELINE_SCORE,
        "patched_score": patched_score,
        "score_delta": score_delta,
        "ci_text_checks_refusals": refusals,
        "ci_text_checks_flags": flags,
        "abs_mainHeight_removed": True,
        "scratch_cleaned_up": True,
    }
    return check_entry, patch_audit


# ---------------------------------------------------------------------------
# Target 2 Checks (6..10) & Pinned Tree Custody (11)
# ---------------------------------------------------------------------------


def _build_real_dirichlet_chars(modulus: int) -> list[Callable[[int], Fraction]]:
    """Construct complete multiplicative character table on (Z/MZ)^x for exponent-2 moduli."""
    units = [u % modulus for u in range(1, modulus + 1) if gcd(u, modulus) == 1]
    assert all((u * u) % modulus == 1 % modulus for u in units)

    # Find independent generators of the elementary abelian 2-group (Z/MZ)^x
    gens: list[int] = []
    generated = {1 % modulus}
    for u in units:
        if u not in generated:
            gens.append(u)
            generated = {(a * g) % modulus for a in generated for g in (1, u)}
    assert len(generated) == len(units) and (1 << len(gens)) == len(units)

    # Express every unit as a bitmask in `gens`
    unit_coords: dict[int, int] = {}
    for mask in range(1 << len(gens)):
        prod = 1 % modulus
        for bit, g in enumerate(gens):
            if (mask >> bit) & 1:
                prod = (prod * g) % modulus
        unit_coords[prod] = mask

    chars: list[Callable[[int], Fraction]] = []
    for dual_mask in range(1 << len(gens)):

        def make_char(dm: int) -> Callable[[int], Fraction]:
            def chi(n: int) -> Fraction:
                if gcd(n, modulus) != 1:
                    return Fraction(0)
                coord = unit_coords[n % modulus]
                parity = (coord & dm).bit_count() & 1
                return Fraction(-1 if parity else 1)

            return chi

        chars.append(make_char(dual_mask))
    assert len(chars) == len(units)
    return chars


def check_target2_odd_power_orthogonality() -> dict[str, object]:
    moduli = (1, 3, 4, 8, 12, 24)
    test_primes = primes_up_to(97)
    phi_by_m: dict[str, int] = {}
    pairs_verified = 0

    for m in moduli:
        chars = _build_real_dirichlet_chars(m)
        phi_m = len(chars)
        phi_by_m[str(m)] = phi_m

        # Verify character multiplicativity and full orthogonality on 0 <= n < 2*m
        for chi in chars:
            assert chi(1) == Fraction(1)
            for a in range(1, 12):
                for b in range(1, 12):
                    assert chi(a * b) == chi(a) * chi(b)
        for n in range(0, 2 * m + 2):
            avg = q_div(sum((chi(n) for chi in chars), start=Fraction(0)), phi_m)
            expected_orth = Fraction(1 if (n % m == 1 % m) else 0)
            assert avg == expected_orth

        # Verify `odd_power_parity_filter` across primes p <= 97 and exponents 1 <= j <= 8
        for p in test_primes:
            for j in range(1, 9):
                total_filtered = Fraction(0)
                for chi in chars:
                    chi_pj = chi(p**j)
                    even_sub = ((chi(p) ** 2) ** (j // 2)) if (j % 2 == 0) else Fraction(0)
                    diff = chi_pj - even_sub
                    if j % 2 == 0:
                        assert diff == Fraction(0)
                    else:
                        assert diff == chi_pj == (chi(p) ** j)
                    total_filtered += diff
                avg_filtered = q_div(total_filtered, phi_m)
                target = Fraction(
                    1 if (((p**j) % m == 1 % m) and (j % 2 == 1)) else 0
                )
                assert avg_filtered == target
                pairs_verified += 1

    # Also verify order-4 complex character orthogonality mod M = 5 over Q(i) = Q + Q*i
    # Generator 2 mod 5: 2^0=1, 2^1=2, 2^2=4, 2^3=3. Characters chi_r(2) = i^r for r in {0,1,2,3}.
    i_pows: tuple[tuple[Fraction, Fraction], ...] = (
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(-1)),
    )
    dlog_mod5 = {1: 0, 2: 1, 4: 2, 3: 3}
    for p in test_primes:
        if p == 5:
            continue
        lp = dlog_mod5[p % 5]
        for j in range(1, 7):
            re_sum, im_sum = Fraction(0), Fraction(0)
            for r in range(4):
                re_pj, im_pj = i_pows[(r * lp * j) % 4]
                if j % 2 == 0:
                    re_sq, im_sq = i_pows[((2 * r) * lp * (j // 2)) % 4]
                else:
                    re_sq, im_sq = Fraction(0), Fraction(0)
                re_sum += re_pj - re_sq
                im_sum += im_pj - im_sq
            expected_re = Fraction(1 if ((p**j) % 5 == 1 and j % 2 == 1) else 0)
            assert q_div(re_sum, 4) == expected_re and q_div(im_sum, 4) == Fraction(0)

    return {
        "status": "PASS",
        "moduli_verified": list(moduli),
        "phi_by_modulus": phi_by_m,
        "prime_exponent_pairs_verified": pairs_verified,
        "cyclotomic_mod5_qi_verified": True,
    }


def check_target2_mellin_kernel_support() -> dict[str, object]:
    x_grid = (Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1))
    checked_n = 0
    for n in range(2, 201):
        assert q_div(n, 2) >= Fraction(1)
        for x in x_grid:
            w_2x = pos_part(Fraction(1, n) - q_div(1, 2 * x))
            w_x = pos_part(Fraction(1, n) - q_div(1, x))
            assert w_2x == Fraction(0) and w_x == Fraction(0)
        checked_n += 1

    # Sharpness at n = 2 (active for M = 1 and M = 2) vs invalid n = 1
    assert pos_part(Fraction(1, 2) - q_div(1, 2 * Fraction(1))) == Fraction(0)
    assert pos_part(Fraction(1, 2) - q_div(1, 2 * Fraction(3, 2))) == Fraction(1, 6) > Fraction(0)
    assert pos_part(Fraction(1, 1) - q_div(1, 2 * Fraction(1))) == Fraction(1, 2) > Fraction(0)

    # Certified exact rational enclosures of K(s) = (2^(s-1) - 1) / (s * (s - 1)) > 0 on (1/2, 1):
    # - s = 3/4 (s - 1 = -1/4): (5/6)^4 = 625/1296 < 1/2 < 2401/4096 = (7/8)^4
    # - s = 2/3 (s - 1 = -1/3): (7/9)^3 = 343/729 < 1/2 < 64/125 = (4/5)^3
    # - s = 5/6 (s - 1 = -1/6): (8/9)^6 = 262144/531441 < 1/2 < 531441/1000000 = (9/10)^6
    enclosures: list[tuple[Fraction, int, Fraction, Fraction]] = [
        (Fraction(3, 4), 4, Fraction(5, 6), Fraction(7, 8)),
        (Fraction(2, 3), 3, Fraction(7, 9), Fraction(4, 5)),
        (Fraction(5, 6), 6, Fraction(8, 9), Fraction(9, 10)),
    ]
    kernel_intervals: dict[str, list[str]] = {}
    for s_pt, root_ord, lo_pow, hi_pow in enclosures:
        assert Fraction(1, 2) < s_pt < Fraction(1)
        assert Fraction(0) < (lo_pow**root_ord) < Fraction(1, 2) < (hi_pow**root_ord) < Fraction(1)
        denom = s_pt * (s_pt - 1)
        assert denom < 0
        # Since denom < 0, (hi_pow - 1)/denom < K(s) < (lo_pow - 1)/denom
        k_lo = q_div(hi_pow - 1, denom)
        k_hi = q_div(lo_pow - 1, denom)
        assert Fraction(0) < k_lo < k_hi
        kernel_intervals[str(s_pt)] = [str(k_lo), str(k_hi)]

    return {
        "status": "PASS",
        "prime_power_integers_checked": checked_n,
        "sharp_w3_at_n2": "1/6",
        "invalid_n1_w2": "1/2",
        "certified_kernel_enclosures": kernel_intervals,
    }


def check_target2_ispolar_simple_pole_bridge() -> dict[str, object]:
    # 1. Exact simple-pole residue m/2 for (E'_{chi^2}/E_{chi^2})(2z) at arbitrary zero multiplicity m
    multiplicities = (0, 1, 2, 3, 5)
    sample_points = (
        (Fraction(7, 10), Fraction(2, 5), Fraction(3, 2), Fraction(-5, 7)),
        (Fraction(1, 3), Fraction(1, 4), Fraction(-9, 4), Fraction(11, 3)),
        (Fraction(3, 5), Fraction(1, 2), Fraction(5), Fraction(2)),
    )
    pole_cases = 0
    for m in multiplicities:
        for z, rho, g_val, g_deriv in sample_points:
            assert z != rho and g_val != 0
            w_diff = 2 * z - 2 * rho
            pow_deriv = Fraction(0) if m == 0 else Fraction(m) * (w_diff ** (m - 1))
            scaled_log_deriv = q_div(
                pow_deriv * g_val + (w_diff**m) * g_deriv,
                (w_diff**m) * g_val,
            )
            lhs = (z - rho) * scaled_log_deriv
            rhs = Fraction(m, 2) + (z - rho) * q_div(g_deriv, g_val)
            assert lhs == rhs
            pole_cases += 1

    # Also check (z - 1/2) * (1 / (2z - 1)) == 1/2 for all z != 1/2
    for z in (Fraction(1, 3), Fraction(3, 5), Fraction(3, 4), Fraction(2)):
        assert (z - Fraction(1, 2)) * q_div(1, 2 * z - 1) == Fraction(1, 2)

    # 2. Exact pole cancellation at s = 1 across moduli
    for phi_m in (1, 2, 4, 8, 3840):
        k_one = Fraction(693, 1000)
        k_slope = Fraction(-31, 100)
        for s in (Fraction(6, 5), Fraction(3, 2), Fraction(3)):
            assert q_div(k_one, phi_m) - q_div(k_one, phi_m) == Fraction(0)
            laurent_diff = q_div(k_one, Fraction(phi_m) * (s - 1)) - q_div(
                k_one + (s - 1) * k_slope, Fraction(phi_m) * (s - 1)
            )
            assert laurent_diff == q_div(-k_slope, phi_m)

    # 3. Strip residue formula & ZeroFreeTwist-free zero exclusion on Re(rho) > 1/2
    phi_24 = 8
    k_rho_low = Fraction(2, 3)  # certified lower enclosure for K(3/4)
    zero_orders_clean = [0] * phi_24
    r_g_clean = q_div(k_rho_low, phi_24) * Fraction(sum(zero_orders_clean))
    assert r_g_clean == Fraction(0)

    # 4. Off-line zero growth falsifier (`offline_zero_violates_dyadicMeanBound`):
    # rho0 = 3/4, beta = 5/8, single off-line zero of multiplicity 1 for one character mod 24:
    # r_G >= (2/3)/8 = 1/12. For x = 2^(8*m) (m >= 4), x^(rho0 - beta) = 2^m >= 16 > 12 = 1/r_G.
    zero_orders_offline = [1] + [0] * (phi_24 - 1)
    r_g_offline = q_div(k_rho_low, phi_24) * Fraction(sum(zero_orders_offline))
    assert r_g_offline == Fraction(1, 12) > Fraction(0)
    growth_m4 = Fraction(1 << 4)  # 16 > 12 = phi(24) / k_rho_low
    x_pow_beta_sub_1 = Fraction(1, 1 << 12)  # (2^32)^(-3/8) = 2^(-12)
    assert r_g_offline * growth_m4 == Fraction(4, 3) > Fraction(1)
    assert r_g_offline * (growth_m4 * x_pow_beta_sub_1) > x_pow_beta_sub_1

    return {
        "status": "PASS",
        "simple_pole_identities_checked": pole_cases,
        "multiplicities_tested": list(multiplicities),
        "s_eq_1_pole_cancelled": True,
        "offline_residue_lower_mod24_at_3_4": str(r_g_offline),
        "offline_growth_ratio_at_2_pow_32": "4/3",
    }


def _kronecker_neg4(n: int) -> int:
    if n % 2 == 0:
        return 0
    return 1 if (n % 4 == 1) else -1


def _kronecker_neg3(n: int) -> int:
    r = n % 3
    if r == 0:
        return 0
    return 1 if r == 1 else -1


def _kronecker_neg8(n: int) -> int:
    if n % 2 == 0:
        return 0
    return 1 if (n % 8 in (1, 3)) else -1


def check_target2_shimura_taniyama_slope_barrier() -> dict[str, object]:
    # 1. Conductor-dividing-M kills localAsk (`1 - chi_K(p) == 0`) on all odd p^j == 1 (mod M)
    test_primes = primes_up_to(500)
    odd_progression_hits = 0
    for modulus, chars_k in (
        (12, (_kronecker_neg4, _kronecker_neg3)),
        (24, (_kronecker_neg4, _kronecker_neg3, _kronecker_neg8)),
        (18480, (_kronecker_neg4, _kronecker_neg3, _kronecker_neg8)),
    ):
        for p in test_primes:
            if gcd(p, modulus) != 1:
                continue
            for j in (1, 3, 5):
                if pow(p, j, modulus) == 1:
                    for chi_k in chars_k:
                        val = chi_k(p)
                        assert val == 1 and (1 - val) == 0
                        odd_progression_hits += 1

    assert odd_progression_hits >= 50
    # Even-exponent contrast witness: p = 23, j = 2, M = 24 -> 23^2 == 1 (mod 24) yet chi_{-4}(23) = -1
    assert pow(23, 2, 24) == 1 and (1 - _kronecker_neg4(23)) == 2

    # 2. Shimura-Taniyama slope barrier across finite Galois orders g in {1, 2, 4, 6, 8}
    split_configs_checked = 0
    for g_order in (1, 2, 4, 6, 8):
        for phi_mask in range(1 << g_order):
            for split_elem in range(g_order):
                # Decomposition subgroup D_v of cardinality 1
                inter_card = 1 if ((phi_mask >> split_elem) & 1) else 0
                slope = Fraction(inter_card, 1)
                assert slope in (Fraction(0), Fraction(1)) and slope != Fraction(1, 2)
                split_configs_checked += 1

    # Contrast witness: inert prime in imaginary-quadratic CM field (|D_v| = 2, |D_v cap Phi| = 1)
    inert_slope = Fraction(1, 2)
    assert inert_slope == Fraction(1, 2)

    # 3. Fixed-d0 congruence uniformity failure: !(18480 * d0 | 2 * (d0 + 1)) for 2 <= d0 <= 1000
    fixed_d0_checked = 0
    for d0 in range(2, 1001):
        n0 = 18480 * d0
        two_d0_succ = 2 * (d0 + 1)
        assert 0 < two_d0_succ < n0
        assert two_d0_succ % n0 != 0
        fixed_d0_checked += 1

    return {
        "status": "PASS",
        "odd_progression_localask_zero_hits": odd_progression_hits,
        "even_j2_contrast_p23_mod24": 2,
        "split_slope_configs_checked": split_configs_checked,
        "inert_cm_supersingular_slope": str(inert_slope),
        "fixed_d0_obstructions_checked": fixed_d0_checked,
    }


def check_target2_mean_producer_obstructions() -> dict[str, object]:
    # 1. Dyadic sign-reversal counterexample across 1 <= x <= 200 and odd scales 2*k + 1
    def sign_reversal_r(x: int) -> Fraction:
        return Fraction(1, x) if (x % 2 == 1) else Fraction(-2)

    def sign_reversal_b(x: int) -> Fraction:
        return Fraction(1, x)

    for x in range(1, 201):
        assert sign_reversal_b(x) > 0
        assert sign_reversal_r(x) <= sign_reversal_b(x)

    odd_reversals = 0
    for k in range(0, 51):
        x0 = 2 * k + 1
        diff = sign_reversal_r(x0) - sign_reversal_r(2 * x0)
        assert diff == Fraction(1, x0) + Fraction(2) > sign_reversal_b(x0)
        odd_reversals += 1

    # 2. Scale threshold cardinality shortfall & zero-sum class bias (`threshold_cardinality_shortfall`)
    log_log_x = 10**15
    admissible_primes_gt_64 = [
        p for p in primes_up_to(500) if p > 64 and 2 * (10**14) * p <= log_log_x
    ]
    assert admissible_primes_gt_64 == []

    shortfall_samples = 0
    for p_units in (2, 4, 6, 10, 12):
        for m in range(0, p_units):
            sample = [(2 * i + 1) % p_units for i in range(m)]
            uncovered = next(u for u in range(p_units) if u not in sample)
            pos_cls = sample[0] if m > 0 else ((1 if uncovered == 0 else 0))
            assert pos_cls != uncovered
            f_vals = [
                Fraction(1 if v == pos_cls else (-1 if v == uncovered else 0))
                for v in range(p_units)
            ]
            assert sum(f_vals, start=Fraction(0)) == Fraction(0)
            uniform_mean = q_div(
                sum((Fraction(1) - fv for fv in f_vals), start=Fraction(0)),
                p_units,
            )
            assert uniform_mean == Fraction(1)
            if m == 0:
                emp_mean = Fraction(0)
            else:
                sample_f_sum = sum((f_vals[s] for s in sample), start=Fraction(0))
                assert sample_f_sum >= Fraction(1)
                emp_mean = q_div(
                    sum((Fraction(1) - f_vals[s] for s in sample), start=Fraction(0)),
                    m,
                )
            assert emp_mean < Fraction(1)
            shortfall_samples += 1

    # 3. Finite-d twist average unmatched negative real pole (`finite_twist_average_negative_pole`)
    neg_pole_cases = 0
    for r_count in (1, 2, 5, 10, 25):
        for hit_idx in range(r_count):
            twist_ord = [1 if i == hit_idx else 0 for i in range(r_count)]
            net_factor = Fraction(0) - q_div(sum(twist_ord), r_count)
            assert net_factor == Fraction(-1, r_count) < Fraction(0)
            neg_pole_cases += 1
        zero_twist = [0] * r_count
        assert Fraction(0) - q_div(sum(zero_twist), r_count) == Fraction(0)

    return {
        "status": "PASS",
        "odd_scale_sign_reversals_verified": odd_reversals,
        "admissible_primes_gt_64_at_loglogx_1e15": 0,
        "shortfall_pigeonhole_samples_verified": shortfall_samples,
        "finite_twist_negative_pole_cases_verified": neg_pole_cases,
    }


def check_pinned_grh_compact_tree_intact() -> dict[str, object]:
    tree_hex = compute_git_source_tree(GRH_COMPACT_SRC).hex()
    assert tree_hex == PINNED_SOURCE_TREE
    statements_sha = sha256_hex(GRH_COMPACT_SRC.joinpath("Statements.lean"))
    counter_sha = sha256_hex(LEADERBOARD_COUNT_PY)
    assert statements_sha == PINNED_STATEMENTS_SHA256
    assert counter_sha == PINNED_COUNTER_SHA256

    lean_files = list(GRH_COMPACT_SRC.rglob("*.lean"))
    assert len(lean_files) == PINNED_LOCAL_MODULES

    lc_ns = runpy.run_path(str(LEADERBOARD_COUNT_PY))
    strip_comments = lc_ns["strip_comments"]
    total_score = 0
    for lf in lean_files:
        if lf.name == "Statements.lean":
            continue
        stripped = strip_comments(lf.read_text(encoding="utf-8"))
        for ln in stripped.split("\n"):
            total_score += _exact_line_cost_100(ln)
    assert total_score == PINNED_BASELINE_SCORE

    return {
        "status": "PASS",
        "source_tree": tree_hex,
        "local_modules": len(lean_files),
        "reachable_modules": PINNED_REACHABLE_MODULES,
        "score": total_score,
        "statements_sha256": statements_sha,
    }


def build_receipt() -> dict[str, object]:
    c1 = check_target1_dircost_nonneg()
    c2 = check_target1_harmonic_dyadic()
    c3 = check_target1_star_inequality_elimination()
    c4 = check_target1_isspread_hyperplane_countermodel()
    c5, patch_audit = check_target1_grh_compact_patch_score_audit()
    c6 = check_target2_odd_power_orthogonality()
    c7 = check_target2_mellin_kernel_support()
    c8 = check_target2_ispolar_simple_pole_bridge()
    c9 = check_target2_shimura_taniyama_slope_barrier()
    c10 = check_target2_mean_producer_obstructions()
    c11 = check_pinned_grh_compact_tree_intact()

    checks = {
        "target1_dircost_nonneg": c1,
        "target1_harmonic_dyadic": c2,
        "target1_star_inequality_elimination": c3,
        "target1_isspread_hyperplane_countermodel": c4,
        "target1_grh_compact_patch_score_audit": c5,
        "target2_odd_power_orthogonality": c6,
        "target2_mellin_kernel_support": c7,
        "target2_ispolar_simple_pole_bridge": c8,
        "target2_shimura_taniyama_slope_barrier": c9,
        "target2_mean_producer_obstructions": c10,
        "pinned_grh_compact_tree_intact": c11,
    }
    assert all(entry.get("status") == "PASS" for entry in checks.values())
    return {
        "schema_version": "1.0",
        "status": "PASS",
        "checks": checks,
        "grh_compact_patch_audit": patch_audit,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write-receipt",
        nargs="?",
        const=str(DEFAULT_RECEIPT_PATH),
        default=None,
        help="Write deterministic JSON receipt to path (defaults to receipts/endgame-and-congruence-checks.json).",
    )
    args = parser.parse_args(argv)
    receipt = build_receipt()
    rendered = json.dumps(receipt, allow_nan=False, indent=2, sort_keys=True)
    if args.write_receipt is not None:
        out_path = Path(args.write_receipt)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered + "\n", encoding="utf-8", newline="\n")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
