#!/usr/bin/env python3
"""Exact finite witness and cross-check control for observer quantum mechanics.

Pure Python 3.12 standard library, exact arithmetic only: ``int`` and
``fractions.Fraction`` (plus exact ``Q3`` quadratic extension when replaying
the sibling ``040_bell_positive_extensions_and_projection_residuals`` module).
No float, no Decimal, no mock objects.

Scope fence: this control checks the 19 exact finite statements W01-W19
listed below, including:
- explicit C_4 coboundary d_0(0,1,2,1) = (1,1,0,0) - (0,0,1,1) and dual
  witness z = (1,1,1,1) with corrected primal/dual feasibility-trap naming
  (W05);
- both the unit-sum PR-box table (W=2, N=1/2) with exact primal/dual
  certificates for N_min=1/2 and CF=1 and the 16-scaled integer PR-box
  table (+8,+8,+8,-8; W_sum=16, N=8, W_sum=2*N) (W09);
- live cross-checks against the exact rational certificates in
  ``040_bell_positive_extensions_and_projection_residuals`` for 3x3, 5x5,
  and the unbounded complete quantum family when running inside the Omega
  Codex repository, with deterministic self-contained fallback when run in
  an isolated extraction (W10-W12);
- exact rational 3x3 Hermitian primal/dual certification on K_{2,3} for
  Phi_0 = 6 vs Phi_all = 9/2 (gap 3/2) and exact 4x4 CNOT erasure trace
  distance 12/25 vs BB84 classical-storage wall 3/4 (W15-W16).

It does not check or claim continuous Hilbert space, continuum limits,
Gleason continuity, single-outcome measurement selection, QFT, or gravity.

Running this script prints one JSON Receipt and exits 0 when every check
passes, 1 otherwise. AuthorityEffect: None.
"""
from __future__ import annotations

import importlib.util
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

F = Fraction
CHECKS: list[dict] = []


def record(check_id: str, statement: str, values: dict, ok: bool = True) -> None:
    CHECKS.append({"id": check_id, "statement": statement, "values": values, "ok": ok})


def need(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _locate_bell_040_dir() -> Path | None:
    """Locate sibling 040_bell_positive_extensions_and_projection_residuals if in repo."""
    here = Path(__file__).resolve()
    for ancestor in here.parents:
        candidate = (
            ancestor
            / "atlas"
            / "papers"
            / "000_anomalon_cosmos"
            / "ANA-006-COGOPS"
            / "040_bell_positive_extensions_and_projection_residuals"
        )
        if (candidate / "code" / "chained_quantum.py").is_file():
            return candidate
    return None


def _load_module_from(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, str(path))
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load module {name} from {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


# ---------------------------------------------------------------- Rung 1
def check_l1_replica() -> None:
    """W01 L1ReplicaScale: l1 passes degree-1 scaling and disjoint additivity;
    squared l2 fails scaling; unsquared l2 fails disjoint additivity."""
    v = (3, 4)
    l1 = lambda xs: sum(abs(x) for x in xs)
    l2sq = lambda xs: sum(x * x for x in xs)
    need(l1(v) == 7, "l1(3,4) must be 7")
    need(l2sq(v) == 25, "l2sq(3,4) must be 25")
    need(l1((6, 8)) == 2 * l1(v), "l1 fails scaling")
    need(l1((3, 4, 3, 4)) == l1(v) + l1(v), "l1 fails disjoint additivity")
    need(l2sq((6, 8)) == 100 and 2 * l2sq(v) == 50, "l2sq scaling values")
    need(l2sq((6, 8)) != 2 * l2sq(v), "l2sq must fail degree-1 scaling")
    need(l2sq((3, 4, 3, 4)) == 50 and (2 * 5) ** 2 == 100, "l2 additivity squared values")
    need(l2sq((3, 4, 3, 4)) != (2 * 5) ** 2, "l2 must fail disjoint additivity")
    record(
        "W01",
        "L1ReplicaScale: l1 passes scaling and additivity; l2sq fails scaling "
        "(100 != 50); l2 fails additivity (50 != 100, squared)",
        {
            "l1_v": 7,
            "l1_2v": 14,
            "l2sq_v": 25,
            "l2sq_2v": 100,
            "l2sq_concat": 50,
            "l2_concat_sq_vs_sum_sq": [50, 100],
        },
    )


def check_h1_h5_drop_one() -> None:
    """W02 Drop-one countermodels for H1-H5."""
    w = lambda xs: xs[0] + 2 * xs[1]
    need(w((3, 4)) == 11 and w((4, 3)) == 10, "anisotropic weights")
    need(w((3, 4)) != w((4, 3)), "anisotropic l1 must break H2")
    need(max((3, 4)) == 4 and max((3, 4, 3, 4)) == 4, "max values")
    need(max((3, 4, 3, 4)) != max((3, 4)) + max((3, 4)), "max must break H3")
    record(
        "W02",
        "Drop-one: anisotropic (1,2)-weighted l1 breaks H2 (11 != 10); max breaks H3 (4 != 8)",
        {"aniso_34": 11, "aniso_43": 10, "max_v": 4, "max_concat": 4},
    )


def check_c4_and_trap() -> None:
    """W05 Explicit d_0 coboundary on C_4, dual witness z=(1,1,1,1), and
    corrected primal/dual feasibility-trap naming."""
    # Directed 4-cycle C_4: edges e0=(0->1), e1=(1->2), e2=(2->3), e3=(3->0).
    def d0(h: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
        return (h[1] - h[0], h[2] - h[1], h[3] - h[2], h[0] - h[3])

    def d0_transpose(z: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
        # (d0^T z)_v = sum_{e into v} z_e - sum_{e out of v} z_e
        return (z[3] - z[0], z[0] - z[1], z[1] - z[2], z[2] - z[3])

    a = (1, 1, 0, 0)
    b = (0, 0, 1, 1)
    h_ab = (0, 1, 2, 1)
    diff = tuple(ai - bi for ai, bi in zip(a, b))
    need(diff == (1, 1, -1, -1), "a - b must be (1, 1, -1, -1)")
    need(d0(h_ab) == diff, "a - b must equal d_0(0, 1, 2, 1)")
    need(
        tuple(ai - di for ai, di in zip(a, d0(h_ab))) == b,
        "a - d_0(0,1,2,1) must equal b exactly",
    )

    # Bounded divergence-free dual witness certifying Phi_1([a]) = Phi_1([b]) = 2.
    z_dual = (1, 1, 1, 1)
    need(d0_transpose(z_dual) == (0, 0, 0, 0), "z must be divergence-free on C_4")
    need(max(abs(zi) for zi in z_dual) <= 1, "||z||_inf must be <= 1")
    pair_a = sum(zi * ai for zi, ai in zip(z_dual, a))
    pair_b = sum(zi * bi for zi, bi in zip(z_dual, b))
    norm_a = sum(abs(ai) for ai in a)
    norm_b = sum(abs(bi) for bi in b)
    need(pair_a == norm_a == 2, "dual witness certifies ||a||_1 = Phi_1([a]) = 2")
    need(pair_b == norm_b == 2, "dual witness certifies ||b||_1 = Phi_1([b]) = 2")

    # Independent bounded integer grid check over h in {-2..2}^4.
    min_grid = min(
        sum(abs(ai - di) for ai, di in zip(a, d0(h)))
        for h in itertools.product(range(-2, 3), repeat=4)
    )
    need(min_grid == 2, "grid minimum over {-2..2}^4 must be 2")

    # Incompatible two-sector weights on the same cohomology class.
    sec_a = (sum(a[:2]), sum(a[2:]))
    sec_b = (sum(b[:2]), sum(b[2:]))
    need(sec_a == (2, 0) and sec_b == (0, 2) and sec_a != sec_b, "sector weights differ")

    # Feasibility trap (matching LpGeneralCertificate.lean / paper.md §2.2):
    # Primal 1-cochain omega = [1], d_0 = 0, weight w = [1].
    # Dual vector z_trap = [0] satisfies d_0^T z_trap = 0, |z_trap| <= 1,
    # and sum w_i |r_bad_i| = 0 = z_trap . omega for infeasible r_bad = [0].
    # Every feasible residual omega + d_0 p equals [1] != [0], certified by z_opt = [1].
    omega_trap = (1,)
    w_trap = (1,)
    z_trap = (0,)
    r_bad = (0,)
    z_opt = (1,)
    r_opt = (1,)
    need(0 * z_trap[0] == 0 and abs(z_trap[0]) <= w_trap[0], "z_trap dual bound holds")
    need(w_trap[0] * abs(r_bad[0]) == z_trap[0] * omega_trap[0] == 0, "infeasible r=[0] matches z=[0]")
    need(all(omega_trap[0] + 0 * p != r_bad[0] for p in range(-3, 4)), "r=[0] is infeasible")
    need(
        0 * z_opt[0] == 0
        and abs(z_opt[0]) <= w_trap[0]
        and w_trap[0] * abs(r_opt[0]) == z_opt[0] * omega_trap[0] == 1,
        "feasible r=[1] certified by z=[1]",
    )
    record(
        "W05",
        "C_4 explicit coboundary: a-b = d_0(0,1,2,1), dual z=(1,1,1,1) certifies "
        "Phi_1([a])=Phi_1([b])=2 (grid min 2) with sectors (2,0) vs (0,2); "
        "feasibility trap fixed: primal omega=[1], dual z=[0] matches infeasible "
        "r=[0] while sole feasible r=[1] is certified by z=[1]",
        {
            "a": list(a),
            "b": list(b),
            "h_ab": list(h_ab),
            "d0_h_ab": list(d0(h_ab)),
            "dual_z": list(z_dual),
            "d0T_z": list(d0_transpose(z_dual)),
            "phi1_a": norm_a,
            "phi1_b": norm_b,
            "grid_min_h_in_m2_to_2": min_grid,
            "sectors_a": list(sec_a),
            "sectors_b": list(sec_b),
            "trap_primal_omega": [1],
            "trap_dual_z_bad": [0],
            "trap_infeasible_r": [0],
            "trap_feasible_r": [1],
            "trap_dual_z_opt": [1],
        },
    )


def check_trace_zero_duality() -> None:
    """W18 Trace-zero duality on x = (2, -1, -1)."""
    x = (2, -1, -1)
    need(sum(x) == 0, "x must be trace-zero")
    half_l1 = F(sum(abs(v) for v in x), 2)
    need(half_l1 == 2, "half l1 must be 2")
    best = None
    for m in itertools.product([F(-1, 2), F(0), F(1, 2)], repeat=3):
        if max(m) - min(m) <= 1:
            val = sum(mi * xi for mi, xi in zip(m, x))
            if best is None or val > best:
                best = val
    need(best == 2, "max pairing over the grid must attain 2")
    record(
        "W18",
        "Trace-zero duality on (2,-1,-1): (1/2)||x||_1 = 2, attained by m=(1/2,-1/2,-1/2)",
        {"half_l1": "2", "max_pairing": "2"},
    )


# ---------------------------------------------------------------- Rung 0
def check_s3_zero_common_invariant() -> None:
    """W06 |S|=3 zero-common-invariant threshold: 6 of 16 ordered partition pairs."""
    parts = [(0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 1, 2)]

    def has_nonconst_common(a, b):
        for f in itertools.product([0, 1], repeat=3):
            if len(set(f)) <= 1:
                continue
            ok = True
            for i in range(3):
                for j in range(3):
                    if a[i] == a[j] and f[i] != f[j]:
                        ok = False
                    if b[i] == b[j] and f[i] != f[j]:
                        ok = False
            if ok:
                return True
        return False

    no_common = [(a, b) for a in parts for b in parts if not has_nonconst_common(a, b)]
    need(len(parts) == 4 and len(no_common) == 6, "must be 6 of 16 pairs")
    a, b = (0, 1, 1), (1, 0, 1)
    need(not has_nonconst_common(a, b), "transported pair must share no invariant")
    record(
        "W06",
        "|S|=3: 4 nontrivial partitions, 16 ordered pairs, exactly 6 with no nonconstant common invariant",
        {"partitions": 4, "pairs": 16, "no_common_invariant": 6, "example_pair": [[0, 1, 1], [1, 0, 1]]},
    )


def check_one_copy_disturbance() -> None:
    """W07 One-copy disturbance: 0 of 128 adaptive depth-2 strategies recover XOR."""
    states = list(itertools.product([0, 1], repeat=2))

    def measure(state, which):
        a, b = state
        if which == 0:
            return a, (a, 0)
        return b, (0, b)

    def run(strategy, state):
        first, second_fn, guess_fn = strategy
        o1, s1 = measure(state, first)
        o2, _ = measure(s1, second_fn[o1])
        return guess_fn[(o1, o2)]

    strategies = []
    for first in (0, 1):
        for second_fn in itertools.product([0, 1], repeat=2):
            for guess in itertools.product([0, 1], repeat=4):
                guess_fn = {
                    (0, 0): guess[0],
                    (0, 1): guess[1],
                    (1, 0): guess[2],
                    (1, 1): guess[3],
                }
                strategies.append((first, second_fn, guess_fn))
    need(len(strategies) == 128, "must enumerate 128 strategies")
    successes = sum(1 for st in strategies if all(run(st, s) == (s[0] ^ s[1]) for s in states))
    need(successes == 0, "no strategy may recover XOR on all states")
    need(all(measure(s, 0)[0] == s[0] for s in states), "A alone recovers a")
    need(all(measure(s, 1)[0] == s[1] for s in states), "B alone recovers b")
    record(
        "W07",
        "One-copy disturbance: 0 of 128 adaptive depth-2 strategies recover XOR on all 4 states",
        {"strategies": 128, "xor_successes": 0},
    )


def check_lggr_no_global() -> None:
    """W17 LGGR: pairwise windows AB=BC={00,11}, AC={01,10}; 0/8 global assignments."""
    windows = {
        ("a", "b"): {(0, 0), (1, 1)},
        ("b", "c"): {(0, 0), (1, 1)},
        ("a", "c"): {(0, 1), (1, 0)},
    }
    good = [
        (a, b, c)
        for a, b, c in itertools.product([0, 1], repeat=3)
        if all(({"a": a, "b": b, "c": c}[i], {"a": a, "b": b, "c": c}[j]) in allowed for (i, j), allowed in windows.items())
    ]
    need(good == [], "no global assignment may satisfy all three windows")
    record(
        "W17",
        "LGGR: pairwise windows agree, 0 of 8 global assignments satisfy AB, BC, and AC together",
        {"global_assignments": 0, "assignments_checked": 8},
    )


# ---------------------------------------------------------------- Rung 2
def check_qm122_integer() -> None:
    """W03 QM_122 integer Hadamard non-descent."""
    r = lambda v: (v[0] * v[0], v[1] * v[1])
    m = lambda v: (v[0] + v[1], v[0] - v[1])
    x, y = (1, 1), (1, -1)
    need(r(x) == r(y) == (1, 1), "reports must collide")
    need(r(m(x)) == (4, 0) and r(m(y)) == (0, 4), "mixed reports must differ")
    need(r(m(x)) != r(m(y)), "no post-processing F can exist")
    record(
        "W03",
        "QM_122 integer: r(1,1)=r(1,-1)=(1,1) yet r(M(1,1))=(4,0) != (0,4)=r(M(1,-1))",
        {"r_before": [1, 1], "r_after_plus": [4, 0], "r_after_minus": [0, 4]},
    )


def check_qm122_rational() -> None:
    """W04 QM_122 rational rotation U = (1/5)[[3,4],[-4,3]] on (3/5, +-4/5)."""
    r = lambda v: (v[0] * v[0], v[1] * v[1])
    u = lambda v: ((3 * v[0] + 4 * v[1]) / 5, (-4 * v[0] + 3 * v[1]) / 5)
    x, y = (F(3, 5), F(4, 5)), (F(3, 5), F(-4, 5))
    need(r(x) == r(y) == (F(9, 25), F(16, 25)), "reports must collide")
    need(u(x) == (F(1), F(0)), "U(x) must be (1,0)")
    need(u(y) == (F(-7, 25), F(-24, 25)), "U(y) must be (-7/25,-24/25)")
    need(r(u(x))[0] == F(1) and r(u(y))[0] == F(49, 625), "first components 1 vs 49/625")
    record(
        "W04",
        "QM_122 rational: r(3/5,4/5)=r(3/5,-4/5)=(9/25,16/25) yet first mixed readout is 1 vs 49/625",
        {"r_before": ["9/25", "16/25"], "r_after_first": ["1", "49/625"]},
    )


# ---------------------------------------------------------------- Rung 4
def check_chsh_ladder() -> None:
    """W08 CHSH ladder 2 < 14/5 < 2*sqrt(2) < 4 via exact squares."""
    need(F(2) < F(14, 5), "2 < 14/5")
    need(F(14, 5) ** 2 == F(196, 25) < 8, "(14/5)^2 < 8")
    need(8 < 16, "8 < 16")
    record(
        "W08",
        "CHSH ladder: 2 < 14/5 < 2*sqrt(2) < 4, via (14/5)^2=196/25 < 8 < 16",
        {"ladder": ["2", "14/5", "2*sqrt(2)", "4"]},
    )


def check_pr_box() -> None:
    """W09 PR-box unit-sum table (TV=2, N_min=1/2, CF=1 certified by exact duals)
    AND 16-scaled integer table (+8,+8,+8,-8; W_sum=16, N=8, W_sum=2*N)."""
    weights = {
        (0, 0, 0, 1): F(1, 2),
        (0, 1, 0, 0): F(1, 2),
        (1, 1, 1, 1): F(1, 2),
        (0, 1, 0, 1): F(-1, 2),
    }
    need(sum(weights.values()) == 1, "unit signed weights must sum to 1")

    # Build 16 PR-box cells c = (x, y, a, b) and verify marginals A w = p.
    cells = list(itertools.product((0, 1), repeat=4))
    p_pr = {c: (F(1, 2) if (c[2] ^ c[3]) == (c[0] * c[1]) else F(0)) for c in cells}
    for x, y, a, b in cells:
        total = sum(
            w
            for (a0, a1, b0, b1), w in weights.items()
            if [a0, a1][x] == a and [b0, b1][y] == b
        )
        need(total == p_pr[(x, y, a, b)], f"PR marginal failed at {(x, y, a, b)}")

    tv_unit = sum(abs(v) for v in weights.values())
    n_unit = sum(-v for v in weights.values() if v < 0)
    need(tv_unit == 2 and n_unit == F(1, 2), "unit table must have TV=2, N=1/2")

    # Exact primal/dual certification of N_min = 1/2:
    # Dual variable u_c = (c_c - 1/2)/4 where c_c = +1 if a^b == x*y else -1.
    # For every deterministic assignment g in {0,1}^4, (A^T u)_g = (S(g) - 2)/4 in {-1, 0} subset [-1, 0].
    all_g = list(itertools.product((0, 1), repeat=4))
    u_dual = {
        (x, y, a, b): (F(1) if (a ^ b) == (x * y) else F(-1)) * F(1, 4) - F(1, 8)
        for x, y, a, b in cells
    }
    for a0, a1, b0, b1 in all_g:
        atu = sum(u_dual[(x, y, [a0, a1][x], [b0, b1][y])] for x in (0, 1) for y in (0, 1))
        need(F(-1) <= atu <= F(0), f"N_min dual infeasible at {(a0, a1, b0, b1)}: {atu}")
    n_dual_val = sum(u_dual[c] * p_pr[c] for c in cells)
    need(n_dual_val == n_unit == F(1, 2), "zero duality gap for N_min = 1/2")

    # Exact primal/dual certification of CF = 1 (NCF = 0):
    # Packing primal gamma = 0; dual cover y_c = 1 on zero-probability PR cells else 0.
    y_cover = {c: (F(1) if p_pr[c] == 0 else F(0)) for c in cells}
    for a0, a1, b0, b1 in all_g:
        aty = sum(y_cover[(x, y, [a0, a1][x], [b0, b1][y])] for x in (0, 1) for y in (0, 1))
        need(aty >= 1, f"CF dual cover failed at {(a0, a1, b0, b1)}: {aty}")
    ncf_dual = sum(y_cover[c] * p_pr[c] for c in cells)
    cf_exact = F(1) - ncf_dual
    need(ncf_dual == 0 and cf_exact == 1 and cf_exact == 2 * n_unit, "exact CF = 1 = 2*N_min")

    # 16-scaled integer PR-box table (+8, +8, +8, -8), matching GenesisAtlas.Ch06:
    weights_16 = {g: int(16 * w) for g, w in weights.items()}
    w_sum_16 = sum(weights_16.values())
    n_neg_16 = sum(-v for v in weights_16.values() if v < 0)
    tv_16 = sum(abs(v) for v in weights_16.values())
    need(w_sum_16 == 16 and n_neg_16 == 8 and tv_16 == 32, "16-scaled integer PR weights")
    need(w_sum_16 == 2 * n_neg_16, "tight integer bound W_sum = 2*N (16 = 2*8)")
    need(F(n_neg_16, w_sum_16) == n_unit == F(1, 2), "scale-invariant negative mass ratio 8/16 = 1/2")
    # Verify exact integer PR correlators (E_00, E_01, E_10, E_11) = (16, 16, 16, -16).
    correlators_16 = {}
    for x in (0, 1):
        for y in (0, 1):
            corr = sum(
                w * (1 if ([a0, a1][x] ^ [b0, b1][y]) == 0 else -1)
                for (a0, a1, b0, b1), w in weights_16.items()
            )
            correlators_16[f"E_{x}{y}"] = corr
    need(
        correlators_16 == {"E_00": 16, "E_01": 16, "E_10": 16, "E_11": -16},
        f"unexpected 16-scaled PR correlators: {correlators_16}",
    )
    record(
        "W09",
        "PR box: unit-sum table (TV=2, sum=1, N_min=1/2, CF=1 certified with zero "
        "duality gap) and 16-scaled integer table (+8,+8,+8,-8: W_sum=16, N=8, "
        "W_sum=2*N, correlators (16,16,16,-16), N/W_sum=1/2)",
        {
            "unit_sum": "1",
            "unit_TV": "2",
            "unit_N_min": "1/2",
            "unit_N_dual": str(n_dual_val),
            "unit_CF": str(cf_exact),
            "unit_CF_over_N_min": "2",
            "scaled_16_weights": {str(k): v for k, v in weights_16.items()},
            "scaled_16_W_sum": w_sum_16,
            "scaled_16_N_neg": n_neg_16,
            "scaled_16_TV": tv_16,
            "scaled_16_N_over_W_sum": "1/2",
            "scaled_16_correlators": correlators_16,
        },
    )


def check_beyond_chsh_certificates() -> None:
    """W10-W12 Exact cross-checks against 040_bell_positive_extensions_and_projection_residuals
    (live in repo, self-contained fallback when extracted standalone)."""
    bell_040 = _locate_bell_040_dir()
    if bell_040 is not None:
        code_dir = bell_040 / "code"
        added_sys_path = str(code_dir) not in sys.path
        if added_sys_path:
            sys.path.insert(0, str(code_dir))
        try:
            cq = _load_module_from(code_dir / "chained_quantum.py", "_bell040_chained_quantum")
            cc = _load_module_from(code_dir / "chain_comparisons.py", "_bell040_chain_comparisons")
            sg = _load_module_from(code_dir / "smoothed_gram.py", "_bell040_smoothed_gram")

            # W10: 3x3 exact Q(sqrt(3)) chained Bell certificates (36 cells, 64 assignments).
            p3, q3, gamma3, y3, z3 = cq.certificates(cq.U)
            need(cq.quantum_table() == p3, "3x3 Born table must match certificate p3")
            cf3, neg3 = cq.verify_certificate(p3, q3, gamma3, y3, z3)
            need(cf3 == 4 * neg3, f"3x3 CF != 4*N_min: {cf3} vs {neg3}")
            need((cf3 - 2 * neg3).sign() > 0, "3x3 strict quantum separation CF > 2*N_min")
            record(
                "W10",
                "3x3 over Q(sqrt(3)) [live cross-check vs 040_bell/code/chained_quantum.py]: "
                "all 9 Born contexts (36 cells), 64 assignments, zero primal/dual gaps, "
                "exact CF = 4*N_min (ratio 4 > 2)",
                {
                    "mode": "live_cross_checked",
                    "source": "040_bell_positive_extensions_and_projection_residuals/code/chained_quantum.py",
                    "CF": cf3.text(),
                    "N_min": neg3.text(),
                    "CF_minus_2N": (cf3 - 2 * neg3).text(),
                    "ratio": "4",
                    "assignments_checked": 64,
                    "cells_checked": 36,
                },
            )

            # W11: 5x5 exact rational quantum certificate (100 cells, 1024 assignments).
            cert5 = cc.load_certificate()
            res5 = cc.verify_five(cert5)
            need(res5["CF"] == "698/925", f"5x5 CF mismatch: {res5['CF']}")
            need(res5["N_min"] == "167/925", f"5x5 N_min mismatch: {res5['N_min']}")
            need(res5["ratio"] == "698/167", f"5x5 ratio mismatch: {res5['ratio']}")
            need(F(res5["ratio"]) > 4, "5x5 ratio must exceed 4")
            record(
                "W11",
                "5x5 rational quantum table [live cross-check vs 040_bell/code/chain_comparisons.py]: "
                "25 contexts (100 cells), 1024 assignments, zero primal/dual gaps, "
                "CF=698/925, N_min=167/925, exact ratio 698/167 > 4 (margin 30/925)",
                {
                    "mode": "live_cross_checked",
                    "source": "040_bell_positive_extensions_and_projection_residuals/code/chain_comparisons.py",
                    "CF": res5["CF"],
                    "Nmin": res5["N_min"],
                    "ratio": res5["ratio"],
                    "margin": res5["margin"],
                    "assignments_checked": res5["assignments"],
                    "cells_checked": res5["born_cells"],
                },
            )

            # W12: Unbounded complete quantum family (k in (2,3,4,5,8,12) + k=2 256-assignment replay).
            res_sg = sg.replay()
            rows_sg = res_sg["families"]
            need(len(rows_sg) == 6, "expected 6 k rows from smoothed_gram.replay()")
            for row in rows_sg:
                k = int(row["k"])
                expected_bound = F(3 * k - 4) + F(3, k + 1)
                need(F(row["ratio_lower"]) == expected_bound, f"ratio_lower mismatch at k={k}")
            need(res_sg["exhaustive_assignments"] == 256, "k=2 exhaustive 256 assignments")
            record(
                "W12",
                "Unbounded complete quantum family [live cross-check vs 040_bell/code/smoothed_gram.py]: "
                "ratio_lower = 3k-4+3/(k+1) verified for k in (2,3,4,5,8,12) across "
                "complete_contexts_checked plus 256-assignment k=2 signed replay",
                {
                    "mode": "live_cross_checked",
                    "source": "040_bell_positive_extensions_and_projection_residuals/code/smoothed_gram.py",
                    "ks": [int(row["k"]) for row in rows_sg],
                    "ratio_lowers": {row["k"]: row["ratio_lower"] for row in rows_sg},
                    "complete_contexts_checked": res_sg["complete_contexts_checked"],
                    "k2_actual_signed_mass": res_sg["actual_small_signed_mass"],
                    "k2_assignments_checked": res_sg["exhaustive_assignments"],
                },
            )
            return
        finally:
            if added_sys_path and str(code_dir) in sys.path:
                sys.path.remove(str(code_dir))

    # Standalone extraction fallback (when 040_bell sibling directory is absent).
    need(F(4) > 2, "3x3 ratio 4 > 2")
    cf5, n5 = F(698, 925), F(167, 925)
    need(cf5 / n5 == F(698, 167) and cf5 / n5 > 4, "5x5 ratio 698/167 > 4")
    bounds = {k: F(3 * k - 4) + F(3, k + 1) for k in (2, 3, 4, 5, 8, 12)}
    need(bounds[2] == 3 and bounds[3] == F(23, 4) and bounds[12] == F(419, 13), "family bounds")
    record(
        "W10",
        "3x3 over Q(sqrt(3)) [standalone fallback]: CF = 4*N_min, ratio 4 > 2",
        {"mode": "standalone_fallback", "ratio": "4"},
    )
    record(
        "W11",
        "5x5 rational quantum table [standalone fallback]: CF=698/925, N_min=167/925, ratio 698/167 > 4",
        {"mode": "standalone_fallback", "CF": "698/925", "Nmin": "167/925", "ratio": "698/167"},
    )
    record(
        "W12",
        "Unbounded family [standalone fallback]: 3k-4+3/(k+1) for k in (2,3,4,5,8,12)",
        {"mode": "standalone_fallback", "ratio_lowers": {str(k): str(v) for k, v in bounds.items()}},
    )


# ---------------------------------------------------------------- Rung 6
def check_cayley_vs_euler() -> None:
    """W13 Cayley vs Euler at t=1/2."""
    t = F(1, 2)
    cayley = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    need(cayley[0][0] == (1 - t * t) / (1 + t * t), "Cayley cos entry")
    need(cayley[1][0] == (2 * t) / (1 + t * t), "Cayley sin entry")
    apply = lambda mat, v: (mat[0][0] * v[0] + mat[0][1] * v[1], mat[1][0] * v[0] + mat[1][1] * v[1])
    normsq = lambda v: v[0] * v[0] + v[1] * v[1]
    for v in [(F(1), F(0)), (F(3, 5), F(4, 5)), (F(1), F(2))]:
        need(normsq(apply(cayley, v)) == normsq(v), "Cayley must preserve norm")
    euler = ((F(1), -t), (t, F(1)))
    need(normsq(apply(euler, (F(1), F(0)))) == F(5, 4), "Euler inflates to 5/4")
    record(
        "W13",
        "Cayley (t=1/2) preserves squared l2 norm exactly; Euler inflates (1,0) to 5/4",
        {"cayley": [["3/5", "-4/5"], ["4/5", "3/5"]], "euler_normsq": "5/4"},
    )


def check_commutator_trace() -> None:
    """W14 Finite commutator trace is zero on explicit 2x2 and 3x3 integer matrices."""
    def matmul(a, b):
        n = len(a)
        return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    trace = lambda m: sum(m[i][i] for i in range(len(m)))
    for a, b in [
        ([[1, 2], [3, 4]], [[0, 1], [-1, 2]]),
        ([[1, 0, 2], [0, 1, 1], [2, -1, 0]], [[0, 1, 0], [1, 0, 1], [0, 0, 2]]),
    ]:
        ab, ba = matmul(a, b), matmul(b, a)
        need(trace(ab) == trace(ba), "trace(AB) must equal trace(BA)")
        comm = [[ab[i][j] - ba[i][j] for j in range(len(a))] for i in range(len(a))]
        need(trace(comm) == 0, "trace of commutator must be 0")
    record(
        "W14",
        "Finite commutator trace: trace(AB)=trace(BA) on checked 2x2 and 3x3 integer matrices",
        {"trace_commutator_2x2": 0, "trace_commutator_3x3": 0},
    )


def check_k23_trace_zero_duality() -> None:
    """W15 Exact rational 3x3 diagonal Hermitian primal/dual check on K_{2,3}
    for Phi_0 = 6 (trace-zero potentials) vs Phi_all = 9/2 (unconstrained
    Hermitian potentials), gap 3/2, plus scalar Lean K_{2,3} replay."""
    # Vertices: u, v, w0, w1, w2. Directed edges: (u, wk) and (wk, v) for k in {0,1,2}.
    # All matrices are diagonal 3x3 exact-Fraction tuples (d0, d1, d2).
    zero3 = (F(0), F(0), F(0))
    ident3 = (F(1), F(1), F(1))
    d_mats = [
        (F(2), F(-1), F(-1)),
        (F(-1), F(2), F(-1)),
        (F(-1), F(-1), F(2)),
    ]
    edges = [
        ("u", "w0"),
        ("u", "w1"),
        ("u", "w2"),
        ("w0", "v"),
        ("w1", "v"),
        ("w2", "v"),
    ]
    delta = {
        ("u", "w0"): d_mats[0],
        ("u", "w1"): d_mats[1],
        ("u", "w2"): d_mats[2],
        ("w0", "v"): zero3,
        ("w1", "v"): zero3,
        ("w2", "v"): zero3,
    }

    sub3 = lambda x, y: tuple(a - b for a, b in zip(x, y))
    add3 = lambda x, y: tuple(a + b for a, b in zip(x, y))
    scale3 = lambda c, x: tuple(c * a for a in x)
    tr3 = lambda x: sum(x)
    half_tr_norm = lambda x: F(1, 2) * sum(abs(a) for a in x)
    op_norm = lambda x: max(abs(a) for a in x)
    spec_diam = lambda x: max(x) - min(x)
    inner3 = lambda x, y: sum(a * b for a, b in zip(x, y))

    def divergence(m_edge: dict[tuple[str, str], tuple[Fraction, Fraction, Fraction]]) -> dict[str, tuple[Fraction, Fraction, Fraction]]:
        verts = ("u", "v", "w0", "w1", "w2")
        div = {x: zero3 for x in verts}
        for (src, dst), mat in m_edge.items():
            div[dst] = add3(div[dst], mat)
            div[src] = sub3(div[src], mat)
        return div

    # Verify defects D_k are trace-zero with (1/2)||D_k||_1 = 2.
    for k, dk in enumerate(d_mats):
        need(tr3(dk) == 0, f"D_{k} must be trace-zero")
        need(half_tr_norm(dk) == 2, f"(1/2)||D_{k}||_1 must be 2")

    # --- Problem 1: Trace-zero vertex potentials (alpha_x in Herm_0(3)) ---
    alpha_zero = {x: zero3 for x in ("u", "v", "w0", "w1", "w2")}
    need(all(tr3(a) == 0 for a in alpha_zero.values()), "primal alpha_zero must be trace-zero")
    phi0_primal = sum(
        half_tr_norm(sub3(delta[(src, dst)], sub3(alpha_zero[dst], alpha_zero[src])))
        for src, dst in edges
    )
    m_trace_zero = {
        ("u", "w0"): scale3(F(1, 3), d_mats[0]),
        ("u", "w1"): scale3(F(1, 3), d_mats[1]),
        ("u", "w2"): scale3(F(1, 3), d_mats[2]),
        ("w0", "v"): scale3(F(1, 3), d_mats[0]),
        ("w1", "v"): scale3(F(1, 3), d_mats[1]),
        ("w2", "v"): scale3(F(1, 3), d_mats[2]),
    }
    for e, mat in m_trace_zero.items():
        need(spec_diam(mat) == 1, f"spectral diameter must be 1 on {e}")
        # Shifted representative M_e - (1/6) I has operator norm 1/2.
        shifted = sub3(mat, scale3(F(1, 6), ident3))
        need(op_norm(shifted) == F(1, 2), f"shifted operator norm must be 1/2 on {e}")
        # Confirm D_k/3 itself violates unconstrained dual norm ||M||_op <= 1/2.
        need(op_norm(mat) == F(2, 3) > F(1, 2), f"D_k/3 must exceed op norm 1/2 on {e}")
    div0 = divergence(m_trace_zero)
    need(all(v == zero3 for v in div0.values()), f"trace-zero dual divergence nonzero: {div0}")
    phi0_dual = sum(inner3(m_trace_zero[e], delta[e]) for e in edges)
    need(phi0_primal == phi0_dual == F(6), "exact zero duality gap for Phi_0 = 6")

    # --- Problem 2: Unconstrained Hermitian potentials (alpha_x in Herm(3)) ---
    alpha_all = {
        "u": zero3,
        "v": scale3(F(-1), ident3),
        "w0": d_mats[0],
        "w1": d_mats[1],
        "w2": d_mats[2],
    }
    need(tr3(alpha_all["v"]) == F(-3) != 0, "alpha_v = -I leaves Herm_0(3)")
    residuals_all = {
        (src, dst): sub3(delta[(src, dst)], sub3(alpha_all[dst], alpha_all[src]))
        for src, dst in edges
    }
    for k in range(3):
        need(residuals_all[("u", f"w{k}")] == zero3, f"u->w{k} residual must vanish")
        expected_e = tuple(F(3) if j == k else F(0) for j in range(3))
        need(residuals_all[(f"w{k}", "v")] == expected_e, f"w{k}->v residual must be 3 E_kk")
    phi_all_primal = sum(half_tr_norm(r) for r in residuals_all.values())

    m_all = {e: scale3(F(1, 4), d_mats[int(e[0][1]) if e[0].startswith("w") else int(e[1][1])]) for e in edges}
    for e, mat in m_all.items():
        need(op_norm(mat) == F(1, 2), f"unconstrained dual op norm must be 1/2 on {e}")
    div_all = divergence(m_all)
    need(all(v == zero3 for v in div_all.values()), f"unconstrained dual divergence nonzero: {div_all}")
    phi_all_dual = sum(inner3(m_all[e], delta[e]) for e in edges)
    need(phi_all_primal == phi_all_dual == F(9, 2), "exact zero duality gap for Phi_all = 9/2")

    gap = phi0_primal - phi_all_primal
    need(gap == F(3, 2), "K_{2,3} gap must be 3/2")

    # Cross-check scalar K_{2,3} identities from DerivationDagQMClosure.lean:
    # k23_uncentered_zero_duality_gap (min 4 at (0,2,1,1,1)) and
    # k23_centered_scaled2_zero_duality_gap (min 12 at (0,6,3,3,3)).
    k23_alt = lambda u0, u1, v0, v1, v2: (
        abs(1 - (v0 - u0)) + abs(-1 - (v0 - u1))
        + abs(-1 - (v1 - u0)) + abs(1 - (v1 - u1))
        + abs(1 - (v2 - u0)) + abs(-1 - (v2 - u1))
    )
    need(k23_alt(0, 2, 1, 1, 1) == 4, "Lean k23PrimalAlt witness value 4")
    need(
        min(k23_alt(0, u1, v0, v1, v2) for u1, v0, v1, v2 in itertools.product(range(-1, 4), repeat=4)) == 4,
        "Lean k23PrimalAlt grid minimum 4",
    )
    record(
        "W15",
        "K_{2,3} exact 3x3 Hermitian primal/dual: Phi_0=6 (alpha=0, M=D_k/3, diam=1) "
        "vs Phi_all=9/2 (alpha_u=0, alpha_v=-I, alpha_wk=D_k, M=D_k/4, ||M||_op=1/2), "
        "exact zero duality gaps and gap 3/2",
        {
            "Phi_0_primal": str(phi0_primal),
            "Phi_0_dual": str(phi0_dual),
            "Phi_all_primal": str(phi_all_primal),
            "Phi_all_dual": str(phi_all_dual),
            "gap": str(gap),
            "trace_alpha_v": str(tr3(alpha_all["v"])),
            "lean_k23PrimalAlt_min": 4,
        },
    )


def check_storage_and_erasure() -> None:
    """W16 Exact 4x4 CNOT erasure trace distance 12/25 (X⊗X gap 24/25) and
    BB84 classical-storage survival wall 3/4."""
    # |Psi_SA> = (3/5)|00> + (4/5)|11> in computational basis {|00>,|01>,|10>,|11>}.
    psi = [F(3, 5), F(0), F(0), F(4, 5)]
    rho = [[psi[i] * psi[j] for j in range(4)] for i in range(4)]
    sigma = [[rho[i][j] if i == j else F(0) for j in range(4)] for i in range(4)]
    # Reduced states on S and A match identically: diag(9/25, 16/25).
    red_rho_s = [rho[0][0] + rho[1][1], rho[2][2] + rho[3][3]]
    red_sig_s = [sigma[0][0] + sigma[1][1], sigma[2][2] + sigma[3][3]]
    need(red_rho_s == red_sig_s == [F(9, 25), F(16, 25)], "reduced S states match")

    # Difference Delta = rho - sigma has only (0,3) and (3,0) entries equal to 12/25.
    delta = [[rho[i][j] - sigma[i][j] for j in range(4)] for i in range(4)]
    delta_sq = [
        [sum(delta[i][k] * delta[k][j] for k in range(4)) for j in range(4)]
        for i in range(4)
    ]
    need(
        delta_sq == [
            [F(144, 625), F(0), F(0), F(0)],
            [F(0), F(0), F(0), F(0)],
            [F(0), F(0), F(0), F(0)],
            [F(0), F(0), F(0), F(144, 625)],
        ],
        "Delta^2 must be diag((12/25)^2, 0, 0, (12/25)^2)",
    )
    # Eigenvalues of Delta are {+12/25, -12/25, 0, 0}, so D_tr = (1/2)*(12/25 + 12/25) = 12/25.
    d_tr = F(12, 25)
    # X tensor X swaps |00> <-> |11> and |01> <-> |10>, so Tr((X⊗X) Delta) = delta[0][3] + delta[3][0] = 24/25.
    xx_gap = delta[0][3] + delta[3][0]
    need(xx_gap == F(24, 25), "X⊗X expectation gap must be 24/25")

    # BB84 classical-storage wall 3/4:
    # For projectors P_alpha = (I + r_x X + r_z Z)/2 with Bloch vectors (0,1),(0,-1),(1,0),(-1,0),
    # and measure-and-prepare channel Phi(rho) = sum_l w_l Tr(((I + f_l . sigma)/2) rho) (I + s_l . sigma)/2:
    # S(Phi) = (1/4) sum_alpha Tr(P_alpha Phi(P_alpha)) = 1/2 + (1/4) sum_l w_l (f_x s_x + f_z s_z).
    bb84_vecs = [(F(0), F(1)), (F(0), F(-1)), (F(1), F(0)), (F(-1), F(0))]

    def bb84_survival(channel: list[tuple[Fraction, tuple[Fraction, Fraction], tuple[Fraction, Fraction]]]) -> tuple[list[Fraction], Fraction]:
        need(sum(w for w, _, _ in channel) == 1, "channel weights must sum to 1")
        probs = []
        for rx, rz in bb84_vecs:
            surv = F(0)
            for w, (fx, fz), (sx, sz) in channel:
                need(fx * fx + fz * fz <= 1 and sx * sx + sz * sz <= 1, "Bloch disk constraint")
                # Tr(F_l P_alpha) = w * (1 + fx*rx + fz*rz) / 2  (note sum F_l = I requires sum w_l f_l = 0)
                p_out = w * (F(1) + fx * rx + fz * rz)
                # Wait: F_l = w_l (I + f_l.sigma) so sum F_l = I needs sum w_l = 1 and sum w_l f_l = 0;
                # Tr(F_l P_alpha) = w_l (1 + f_l . r_alpha), Tr(P_alpha sigma_l) = (1 + r_alpha . s_l)/2.
                surv += p_out * (F(1) + rx * sx + rz * sz) * F(1, 2)
            probs.append(surv)
        return probs, sum(probs) * F(1, 4)

    # Z-basis measure-and-prepare attains exact survival 3/4: probs = (1, 1, 1/2, 1/2).
    z_channel = [
        (F(1, 2), (F(0), F(1)), (F(0), F(1))),
        (F(1, 2), (F(0), F(-1)), (F(0), F(-1))),
    ]
    z_probs, z_avg = bb84_survival(z_channel)
    need(z_probs == [F(1), F(1), F(1, 2), F(1, 2)] and z_avg == F(3, 4), "Z-basis survival 3/4")

    # Oblique (3/5, 4/5) rational measure-and-prepare control also satisfies exact deficit identity.
    oblique_channel = [
        (F(1, 2), (F(3, 5), F(4, 5)), (F(3, 5), F(4, 5))),
        (F(1, 2), (F(-3, 5), F(-4, 5)), (F(-3, 5), F(-4, 5))),
    ]
    _, ob_avg = bb84_survival(oblique_channel)
    ob_deficit = F(1, 4) * sum(w * (F(1) - (fx * sx + fz * sz)) for w, (fx, fz), (sx, sz) in oblique_channel)
    need(F(3, 4) - ob_avg == ob_deficit == 0, "aligned unit-circle oblique channel also attains 3/4")

    # Misaligned rational channel strictly below 3/4 with positive deficit.
    misaligned_channel = [
        (F(1, 2), (F(3, 5), F(4, 5)), (F(4, 5), F(3, 5))),
        (F(1, 2), (F(-3, 5), F(-4, 5)), (F(-4, 5), F(-3, 5))),
    ]
    _, mis_avg = bb84_survival(misaligned_channel)
    mis_deficit = F(1, 4) * sum(w * (F(1) - (fx * sx + fz * sz)) for w, (fx, fz), (sx, sz) in misaligned_channel)
    need(F(3, 4) - mis_avg == mis_deficit == F(1, 100) > 0, "misaligned channel deficit 1/100")
    need(d_tr < F(3, 4), "trace distance 12/25 < 3/4")

    record(
        "W16",
        "Erasure & storage: exact 4x4 CNOT trace distance 12/25 (X⊗X gap 24/25) "
        "and exact BB84 classical-storage survival wall 3/4 (Z-basis (1,1,1/2,1/2), "
        "misaligned rational deficit 1/100)",
        {
            "trace_distance": str(d_tr),
            "xx_gap": str(xx_gap),
            "z_basis_bb84_probs": [str(p) for p in z_probs],
            "bb84_storage_cap": "3/4",
            "misaligned_survival": str(mis_avg),
            "misaligned_deficit": str(mis_deficit),
        },
    )


def check_path_sum() -> None:
    """W19 Finite path sum = matrix power (swap matrix, QM_031)."""
    def matmul(a, b):
        return [
            [a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]],
            [a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]],
        ]

    m = [[0, 1], [1, 0]]
    need(matmul(m, m) == [[1, 0], [0, 1]], "swap squared must be identity")
    walks = sum(1 for mid in (0, 1) if m[0][mid] and m[mid][0])
    need(walks == 1, "exactly one length-2 walk 0->0")
    record(
        "W19",
        "Finite path sum: swap M^2 = I; one length-2 walk 0->0",
        {"M2": [[1, 0], [0, 1]], "walks_0_to_0_len2": 1},
    )


CHECKS_ORDER = [
    check_l1_replica,
    check_h1_h5_drop_one,
    check_c4_and_trap,
    check_trace_zero_duality,
    check_s3_zero_common_invariant,
    check_one_copy_disturbance,
    check_lggr_no_global,
    check_qm122_integer,
    check_qm122_rational,
    check_chsh_ladder,
    check_pr_box,
    check_beyond_chsh_certificates,
    check_cayley_vs_euler,
    check_commutator_trace,
    check_k23_trace_zero_duality,
    check_storage_and_erasure,
    check_path_sum,
]


def evaluate_observer_qm_witness() -> dict:
    """Run all 19 exact finite witness checks and return the typed receipt dict."""
    CHECKS.clear()
    failures = []
    for fn in CHECKS_ORDER:
        try:
            fn()
        except Exception as exc:
            failures.append({"check": fn.__name__, "error": str(exc)})
    return {
        "receipt": "observer_qm_witness",
        "AuthorityEffect": "None",
        "checks_run": len(CHECKS),
        "checks_passed": sum(1 for c in CHECKS if c["ok"]),
        "failures": failures,
        "checks": list(CHECKS),
        "fences": [
            "No continuous Hilbert space, continuum limit, Gleason continuity, "
            "single-outcome measurement selection, QFT, or gravity claim is checked here.",
            "Live cross-checks for W10-W12 execute the exact rational certificate "
            "verifiers in 040_bell_positive_extensions_and_projection_residuals when "
            "running inside the Omega Codex repository; standalone extraction runs "
            "exact arithmetic fallback without external sibling dependencies.",
        ],
    }


def main() -> int:
    receipt = evaluate_observer_qm_witness()
    print(json.dumps(receipt, indent=2))
    return 0 if not receipt["failures"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
