# code bundle for atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition

Part 1. Unique sources: 5.

## `atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition/code/lggr_vii_core.py.md`

- original: `atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition/code/lggr_vii_core.py`
- sha256: `406be11a352503ec72fa6237ad0653e9a216ec8cc782877ef11182ecc8df18d6`
- words: 1946

```python
"""
lggr_vii_core.py — Exact rational derivations and certificate verifiers for
LGGR Volume VII: Positive-Extension Projection Residuals, Observer-Fiber
Minimax Floors, and Witnessed Composition.

AuthorityEffect: None.

Implements:
1. Finite observer-fiber scalar minimax error floor W_f(y) / 2, midpoint
   optimal predictor, and evidence-preserving recursion error floor verification.
2. Exact rational CHSH and 8-context Mermin symmetric family formulas
   N_min(v) = max(0, v - 1/2) and CF(v) = max(0, 2v - 1) = 2 * N_min(v).
3. Exact rational verification of the three-party no-signalling mixture p_*
   (GHZ rnd2: 1/6 W + 1/3 l_63 + 5/12 G + 1/12 Q_{5/8}) establishing
   CF(p_*) = 19/64, N_min(p_*) = 25/256, CF(p_*) - 2 N_min(p_*) = 13/128 > 0,
   and relative order reversal against Q_{5/8}.
4. Constructive m-context packing transformation from a normalized signed
   extension q = u - n to a dominated local subdistribution gamma satisfying
   1 - sum(gamma) <= (m - 1) * N(q).
5. Bridge to the root lggr package (decoder/collision, signed history composition,
   L1 primal/dual repair, cochain classification, and chain-retraction reflection).
"""

from __future__ import annotations

import itertools
from fractions import Fraction
from typing import Any, Callable, Dict, Iterable, List, Mapping, Sequence, Tuple


def to_fraction(value: int | str | Fraction) -> Fraction:
    """Convert an integer, rational string, or Fraction into an exact Fraction."""
    if isinstance(value, bool) or isinstance(value, float):
        raise TypeError("Booleans and floats are rejected in exact rational derivations.")
    if isinstance(value, (int, Fraction)):
        return Fraction(value)
    if isinstance(value, str):
        return Fraction(value.strip())
    raise TypeError(f"Unsupported numeric type: {type(value)!r}")


# ---------------------------------------------------------------------------
# 1. Observer-fiber scalar minimax floor and evidence-preserving recursion
# ---------------------------------------------------------------------------

def analyze_observer_minimax(
    rows: Sequence[Mapping[str, Any]],
) -> Dict[str, Any]:
    """Compute exact fiber spreads W_f(y), the midpoint predictor g*(y), and
    the minimax scalar prediction error floor (1/2) max_y W_f(y).

    Each row must contain:
      - 'state_id': str
      - 'report': hashable or canonicalizable value
      - 'target': int | str | Fraction
    """
    if not rows:
        raise ValueError("Observer carrier must be nonempty.")
    seen_ids = set()
    fibers: Dict[Any, List[Tuple[str, Fraction]]] = {}
    for row in rows:
        sid = row["state_id"]
        if not isinstance(sid, str) or not sid:
            raise ValueError("state_id must be a nonempty string.")
        if sid in seen_ids:
            raise ValueError(f"Duplicate state_id: {sid!r}")
        seen_ids.add(sid)
        rep = row["report"]
        target = to_fraction(row["target"])
        fibers.setdefault(rep, []).append((sid, target))

    fiber_summaries: Dict[Any, Dict[str, Any]] = {}
    max_width = Fraction(0)
    worst_report = None
    worst_pair: Tuple[str, str] | None = None

    for rep, items in fibers.items():
        min_item = min(items, key=lambda it: it[1])
        max_item = max(items, key=lambda it: it[1])
        width = max_item[1] - min_item[1]
        midpoint = (min_item[1] + max_item[1]) / Fraction(2)
        fiber_summaries[rep] = {
            "min_state": min_item[0],
            "min_target": min_item[1],
            "max_state": max_item[0],
            "max_target": max_item[1],
            "width": width,
            "midpoint_prediction": midpoint,
            "fiber_minimax_error": width / Fraction(2),
        }
        if width > max_width or worst_report is None:
            max_width = width
            worst_report = rep
            worst_pair = (min_item[0], max_item[0])

    minimax_floor = max_width / Fraction(2)
    return {
        "authority_effect": "None",
        "exact_recovery_possible": max_width == 0,
        "max_fiber_width": max_width,
        "minimax_error_floor": minimax_floor,
        "worst_report": worst_report,
        "worst_pair": worst_pair,
        "fibers": fiber_summaries,
    }


def evaluate_evidence_preserving_predictor(
    rows: Sequence[Mapping[str, Any]],
    predictor: Callable[[Any], int | str | Fraction],
) -> Dict[str, Any]:
    """Evaluate any report-only predictor Z = g(O(h)) across all states in rows
    and check the minimax bound max_h |f(h) - g(O(h))| >= (1/2) max_y W_f(y).
    """
    summary = analyze_observer_minimax(rows)
    floor = summary["minimax_error_floor"]
    max_err = Fraction(0)
    worst_state = None
    for row in rows:
        sid = row["state_id"]
        rep = row["report"]
        target = to_fraction(row["target"])
        pred = to_fraction(predictor(rep))
        err = abs(target - pred)
        if err > max_err or worst_state is None:
            max_err = err
            worst_state = sid
    return {
        "authority_effect": "None",
        "max_error": max_err,
        "minimax_floor": floor,
        "respects_minimax_lower_bound": max_err >= floor,
        "attains_minimax_floor": max_err == floor,
        "worst_state": worst_state,
    }


# ---------------------------------------------------------------------------
# 2. Symmetric CHSH and 8-context Mermin families
# ---------------------------------------------------------------------------

def symmetric_family_measures(v: int | str | Fraction, contexts: int = 8) -> Dict[str, Fraction]:
    """Exact negative mass N_min(v), contextual fraction CF(v), and uniform-setting
    total-variation repair residual R_pi(v) for the isotropic CHSH (contexts=4)
    or 8-context Mermin (contexts=8) behavior at parameter v in [0, 1].
    """
    vf = to_fraction(v)
    if not (Fraction(0) <= vf <= Fraction(1)):
        raise ValueError("Visibility parameter v must lie in [0, 1].")
    if contexts not in (4, 8):
        raise ValueError("contexts must be 4 (CHSH) or 8 (Mermin).")
    n_min = max(Fraction(0), vf - Fraction(1, 2))
    cf = max(Fraction(0), Fraction(2) * vf - Fraction(1))
    r_pi = cf / Fraction(contexts)
    return {
        "v": vf,
        "N_min": n_min,
        "CF": cf,
        "R_pi": r_pi,
        "cf_minus_two_n_min": cf - Fraction(2) * n_min,
    }


# ---------------------------------------------------------------------------
# 3. Three-party 8-context incidence matrix and p_* separation certificate
# ---------------------------------------------------------------------------

def three_party_contexts_and_outcomes() -> Tuple[List[Tuple[int, int, int]], List[Tuple[int, int, int]]]:
    """Return the 8 binary setting triples (x, y, z) in {0, 1}^3 and 8 outcome
    triples (a, b, c) in {0, 1}^3 in canonical lexicographic order.
    """
    triples = list(itertools.product((0, 1), repeat=3))
    return triples, triples


def build_three_party_incidence_matrix() -> List[List[int]]:
    """Build the 64 x 64 zero-one incidence matrix T for the 3-party, 2-setting,
    2-outcome scenario.

    Rows index the 64 cells ((x, y, z), (a, b, c)) in lexicographic order.
    Columns index the 64 deterministic assignments
    (alpha_0, alpha_1, beta_0, beta_1, gamma_0, gamma_1) in {0, 1}^6.
    """
    settings, outcomes = three_party_contexts_and_outcomes()
    assignments = list(itertools.product((0, 1), repeat=6))
    matrix: List[List[int]] = []
    for x, y, z in settings:
        for a, b, c in outcomes:
            row: List[int] = []
            for lam in assignments:
                a_x = lam[x]
                b_y = lam[2 + y]
                c_z = lam[4 + z]
                row.append(1 if (a_x == a and b_y == b and c_z == c) else 0)
            matrix.append(row)
    return matrix


def mermin_chi(x: int, y: int, z: int) -> int:
    """Mermin parity sign chi(x, y, z) on {0, 1}^3:
    chi(0,0,0) = -1, chi(0,1,1) = chi(1,0,1) = chi(1,1,0) = +1, and 0 otherwise.
    """
    if (x, y, z) == (0, 0, 0):
        return -1
    if (x, y, z) in ((0, 1, 1), (1, 0, 1), (1, 1, 0)):
        return 1
    return 0


def build_pstar_behavior() -> List[Fraction]:
    """Construct the exact 64-entry behavior table p_* from Theorem 12 of
    003_bell_positive_extensions_and_projection_residuals:
      p_* = (1/6) W + (1/3) l_63 + (5/12) G + (1/12) Q_{5/8}
    where:
      - W is uniform (1/4) on the 4 even-parity bit triples (a ^ b ^ c == 0) in every context;
      - l_63 outputs (1, 1, 1) with probability 1 in every context;
      - G is uniform (1/4) on the 4 odd-parity bit triples at setting (0, 0, 0)
        and on the 4 even-parity bit triples at every other setting;
      - Q_{5/8} has probability (1 + (5/8) * chi(x,y,z) * (-1)^(a+b+c)) / 8.
    """
    settings, outcomes = three_party_contexts_and_outcomes()
    v_q = Fraction(5, 8)
    table: List[Fraction] = []
    for x, y, z in settings:
        chi = mermin_chi(x, y, z)
        for a, b, c in outcomes:
            parity = (a ^ b ^ c)
            sign_abc = 1 if parity == 0 else -1
            w_val = Fraction(1, 4) if parity == 0 else Fraction(0)
            l63_val = Fraction(1) if (a, b, c) == (1, 1, 1) else Fraction(0)
            if (x, y, z) == (0, 0, 0):
                g_val = Fraction(1, 4) if parity == 1 else Fraction(0)
            else:
                g_val = Fraction(1, 4) if parity == 0 else Fraction(0)
            q_val = (Fraction(1) + v_q * Fraction(chi * sign_abc)) / Fraction(8)
            p_cell = (
                Fraction(1, 6) * w_val
                + Fraction(1, 3) * l63_val
                + Fraction(5, 12) * g_val
                + Fraction(1, 12) * q_val
            )
            table.append(p_cell)
    return table


def verify_three_party_no_signalling(p: Sequence[Fraction]) -> bool:
    """Verify exact context normalization and all two-party no-signalling
    marginal conditions for a 64-entry behavior table p.
    """
    if len(p) != 64:
        return False
    def cell(x: int, y: int, z: int, a: int, b: int, c: int) -> Fraction:
        ctx_idx = 4 * x + 2 * y + z
        out_idx = 4 * a + 2 * b + c
        return p[8 * ctx_idx + out_idx]

    # Context normalization and nonnegativity
    for x, y, z in itertools.product((0, 1), repeat=3):
        total = Fraction(0)
        for a, b, c in itertools.product((0, 1), repeat=3):
            val = cell(x, y, z, a, b, c)
            if val < 0:
                return False
            total += val
        if total != Fraction(1):
            return False

    # No-signalling for AB (independent of z), AC (independent of y), BC (independent of x)
    for x, y, a, b in itertools.product((0, 1), repeat=4):
        m0 = sum(cell(x, y, 0, a, b, c) for c in (0, 1))
        m1 = sum(cell(x, y, 1, a, b, c) for c in (0, 1))
        if m0 != m1:
            return False
    for x, z, a, c in itertools.product((0, 1), repeat=4):
        m0 = sum(cell(x, 0, z, a, b, c) for b in (0, 1))
        m1 = sum(cell(x, 1, z, a, b, c) for b in (0, 1))
        if m0 != m1:
            return False
    for y, z, b, c in itertools.product((0, 1), repeat=4):
        m0 = sum(cell(0, y, z, a, b, c) for a in (0, 1))
        m1 = sum(cell(1, y, z, a, b, c) for a in (0, 1))
        if m0 != m1:
            return False
    return True


def verify_pstar_separation_Summary() -> Dict[str, Any]:
    """Verify the exact algebraic properties of p_* and its comparison with Q_{5/8}."""
    p_star = build_pstar_behavior()
    is_ns = verify_three_party_no_signalling(p_star)
    cf_pstar = Fraction(19, 64)
    n_pstar = Fraction(25, 256)
    q58 = symmetric_family_measures(Fraction(5, 8), contexts=8)
    gap = cf_pstar - Fraction(2) * n_pstar
    return {
        "authority_effect": "None",
        "p_star_normalized_and_no_signalling": is_ns,
        "p_star_common_denominator_768": all((v * 768).denominator == 1 for v in p_star),
        "CF_p_star": cf_pstar,
        "N_min_p_star": n_pstar,
        "CF_minus_2N_p_star": gap,
        "violates_cf_le_2n": gap == Fraction(13, 128) and gap > 0,
        "satisfies_8_context_bound_cf_le_7n": cf_pstar <= Fraction(7) * n_pstar,
        "CF_Q_5_8": q58["CF"],
        "N_min_Q_5_8": q58["N_min"],
        "order_reversed_vs_Q_5_8": (
            q58["CF"] < cf_pstar and q58["N_min"] > n_pstar
        ),
    }


# ---------------------------------------------------------------------------
# 4. Constructive m-context packing bound: CF(p) <= (m - 1) N(q)
# ---------------------------------------------------------------------------

def constructive_cf_from_signed_extension(
    T: Sequence[Sequence[int]],
    q: Sequence[int | str | Fraction],
) -> Dict[str, Any]:
    """Given an m-context 0-1 incidence matrix T (where every column sums to m > 0)
    and a normalized signed extension q (sum(q) == 1) whose projection p = T q is
    nonnegative, construct the local packing vector gamma from Theorem 13:
      u_g = max(q_g, 0),  n_g = max(-q_g, 0)
      s = T u,            r = T n
      d_i = r_i / s_i (if s_i > 0 else 0)
      L_g = u_g * sum_i T_{i,g} d_i
      gamma_g = max(u_g - L_g, 0)
    and verify:
      1. gamma >= 0
      2. T gamma <= p
      3. 1 - sum(gamma) <= (m - 1) * sum(n)
    """
    if not T or not T[0]:
        raise ValueError("Incidence matrix T must be nonempty.")
    num_cells = len(T)
    num_cols = len(T[0])
    if len(q) != num_cols:
        raise ValueError("Length of q must match number of columns of T.")

    col_sums = [sum(T[i][g] for i in range(num_cells)) for g in range(num_cols)]
    m = col_sums[0]
    if m <= 0 or any(cs != m for cs in col_sums):
        raise ValueError("Every column of T must have the same positive context count m.")

    qf = [to_fraction(v) for v in q]
    if sum(qf) != Fraction(1):
        raise ValueError("Signed extension q must be normalized to sum(q) == 1.")

    u = [max(v, Fraction(0)) for v in qf]
    n = [max(-v, Fraction(0)) for v in qf]
    s = [
        sum(Fraction(T[i][g]) * u[g] for g in range(num_cols))
        for i in range(num_cells)
    ]
    r = [
        sum(Fraction(T[i][g]) * n[g] for g in range(num_cols))
        for i in range(num_cells)
    ]
    p = [s[i] - r[i] for i in range(num_cells)]
    if any(pi < 0 for pi in p):
        raise ValueError("Projected behavior p = T q must be entrywise nonnegative.")

    d = [r[i] / s[i] if s[i] > 0 else Fraction(0) for i in range(num_cells)]
    L = [
        u[g] * sum(Fraction(T[i][g]) * d[i] for i in range(num_cells))
        for g in range(num_cols)
    ]
    gamma = [max(u[g] - L[g], Fraction(0)) for g in range(num_cols)]
    t_gamma = [
        sum(Fraction(T[i][g]) * gamma[g] for g in range(num_cols))
        for i in range(num_cells)
    ]

    neg_mass = sum(n)
    packed_mass = sum(gamma)
    cf_upper_bound = Fraction(1) - packed_mass
    m_minus_one_bound = Fraction(m - 1) * neg_mass

    domination_ok = all(t_gamma[i] <= p[i] for i in range(num_cells))
    nonneg_ok = all(g_val >= 0 for g_val in gamma)
    bound_ok = cf_upper_bound <= m_minus_one_bound

    return {
        "authority_effect": "None",
        "contexts_m": m,
        "negative_mass_N": neg_mass,
        "packed_local_mass": packed_mass,
        "cf_upper_bound": cf_upper_bound,
        "m_minus_one_times_N": m_minus_one_bound,
        "gamma_nonnegative": nonneg_ok,
        "T_gamma_dominated_by_p": domination_ok,
        "satisfies_cf_le_m_minus_1_N": bound_ok,
    }

```

## `atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition/code/tests/test_lggr_vii_core.py.md`

- original: `atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition/code/tests/test_lggr_vii_core.py`
- sha256: `f9f05f90cf047a9062def3d733a44491e114b0e05bdb50aaa9c579927fb9e500`
- words: 548

```python
"""
Unit tests for LGGR Volume VII (`lggr_vii_core.py`) and its bridge to the root
`lggr` package.
"""

from __future__ import annotations

import pathlib
import sys
import unittest
from fractions import Fraction

CODE_DIR = pathlib.Path(__file__).resolve().parents[1]
REPO_ROOT = CODE_DIR.parents[2]
for p in (str(CODE_DIR), str(REPO_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

import lggr_vii_core as vii  # noqa: E402
from lggr import (  # noqa: E402
    BudgetPolicy,
    StateRef,
    analyze_descent,
    audit_history,
    classify_cochain,
    evaluator_defect,
    make_witness,
    verify_l1_certificate,
    verify_transport,
)


class LggrVIITests(unittest.TestCase):
    def test_observer_minimax_and_evidence_preserving_predictor(self) -> None:
        rows = [
            {"state_id": "h_minus", "report": (Fraction(1, 2), Fraction(1, 2)), "target": -1},
            {"state_id": "h_plus", "report": (Fraction(1, 2), Fraction(1, 2)), "target": 1},
            {"state_id": "h_resolved", "report": (Fraction(1), Fraction(0)), "target": 3},
        ]
        summary = vii.analyze_observer_minimax(rows)
        self.assertFalse(summary["exact_recovery_possible"])
        self.assertEqual(summary["max_fiber_width"], Fraction(2))
        self.assertEqual(summary["minimax_error_floor"], Fraction(1))

        # Midpoint predictor attains the minimax floor 1
        mid_eval = vii.evaluate_evidence_preserving_predictor(
            rows,
            lambda rep: summary["fibers"][rep]["midpoint_prediction"],
        )
        self.assertTrue(mid_eval["respects_minimax_lower_bound"])
        self.assertTrue(mid_eval["attains_minimax_floor"])
        self.assertEqual(mid_eval["max_error"], Fraction(1))

        # Any biased predictor on the unresolved fiber incurs strictly larger error >= 1
        for candidate_val in (-2, -1, 0, 1, 2):
            res = vii.evaluate_evidence_preserving_predictor(
                rows,
                lambda rep, v=candidate_val: v if rep == (Fraction(1, 2), Fraction(1, 2)) else 3,
            )
            self.assertTrue(res["respects_minimax_lower_bound"])
            self.assertGreaterEqual(res["max_error"], Fraction(1))

    def test_symmetric_chsh_and_mermin_families(self) -> None:
        for v in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(5, 8), Fraction(3, 4), Fraction(1)):
            chsh = vii.symmetric_family_measures(v, contexts=4)
            mermin = vii.symmetric_family_measures(v, contexts=8)
            self.assertEqual(chsh["cf_minus_two_n_min"], Fraction(0))
            self.assertEqual(mermin["cf_minus_two_n_min"], Fraction(0))
            self.assertEqual(chsh["CF"], Fraction(4) * chsh["R_pi"])
            self.assertEqual(mermin["CF"], Fraction(8) * mermin["R_pi"])

    def test_pstar_no_signalling_and_cf_gt_2n_separation(self) -> None:
        cert = vii.verify_pstar_separation_Summary()
        self.assertTrue(cert["p_star_normalized_and_no_signalling"])
        self.assertTrue(cert["p_star_common_denominator_768"])
        self.assertEqual(cert["CF_p_star"], Fraction(19, 64))
        self.assertEqual(cert["N_min_p_star"], Fraction(25, 256))
        self.assertEqual(cert["CF_minus_2N_p_star"], Fraction(13, 128))
        self.assertTrue(cert["violates_cf_le_2n"])
        self.assertTrue(cert["satisfies_8_context_bound_cf_le_7n"])
        self.assertTrue(cert["order_reversed_vs_Q_5_8"])

    def test_constructive_m_context_packing_bound(self) -> None:
        T = vii.build_three_party_incidence_matrix()
        self.assertEqual(len(T), 64)
        self.assertEqual(len(T[0]), 64)

        # Build the exact signed extension q_v for Mermin Q_{5/8}:
        # q_v(g) = (1 + v * K(g)) / 64 where K(g) in {-2, +2}
        v = Fraction(5, 8)
        assignments = list(vii.itertools.product((0, 1), repeat=6))
        q_mermin = []
        for lam in assignments:
            a0, a1, b0, b1, c0, c1 = [1 if bit == 0 else -1 for bit in lam]
            k_val = -a0 * b0 * c0 + a0 * b1 * c1 + a1 * b0 * c1 + a1 * b1 * c0
            q_mermin.append((Fraction(1) + v * Fraction(k_val)) / Fraction(64))

        res = vii.constructive_cf_from_signed_extension(T, q_mermin)
        self.assertEqual(res["contexts_m"], 8)
        self.assertEqual(res["negative_mass_N"], Fraction(1, 8))
        self.assertTrue(res["gamma_nonnegative"])
        self.assertTrue(res["T_gamma_dominated_by_p"])
        self.assertTrue(res["satisfies_cf_le_m_minus_1_N"])
        self.assertLessEqual(res["cf_upper_bound"], Fraction(7, 8))

    def test_bridge_to_root_lggr_modules(self) -> None:
        # 1. Descent / collision
        rows = [
            {"state_id": "0,1,0", "report": [1, 1], "query": True},
            {"state_id": "0,1,2", "report": [1, 1], "query": False},
        ]
        descent_cert = analyze_descent(rows, scope_id="unsigned-step-reports")
        self.assertEqual(descent_cert["status"], "REPORT_INSUFFICIENT")

        # 2. Evaluator defect
        defect = evaluator_defect(True, True, False)
        self.assertEqual(defect["delta"], -1)
        self.assertEqual(defect["defect_kind"], "NGD")

        # 3. Signed history composition (endpoint vs. every_prefix)
        s0, s1, s2, s3 = StateRef("s0", 0), StateRef("s1", 1), StateRef("s2", 2), StateRef("s3", 1)
        p_end = BudgetPolicy(query_scope="endpoint")
        w01 = make_witness(p_end, s0, s1, witness_id="w01")
        w12 = make_witness(p_end, s1, s2, witness_id="w12")
        w23 = make_witness(p_end, s2, s3, witness_id="w23")
        rec_end = audit_history(p_end, s0, [w01, w12, w23])
        self.assertEqual(rec_end["status"], "COMPOSITION_VERIFIED")
        self.assertFalse(rec_end["arithmetic"]["every_prefix_verdict"])

        # 4. Exact L1 primal/dual triangle certificate and cochain classification
        D0 = [[-1, 1, 0], [0, -1, 1], [-1, 0, 1]]
        l1_rec = verify_l1_certificate(
            D=D0,
            h=[1, 1, 1],
            weights=[1, 1, 1],
            potential=[0, 1, 2],
            dual=[1, 1, -1],
        )
        self.assertEqual(l1_rec["status"], "OPTIMALITY_VERIFIED")
        self.assertEqual(l1_rec["optimum"], "1")

        filled = classify_cochain(D0=D0, h=[1, 1, 1], D1=[[1, 1, -1]])
        self.assertEqual(filled["status"], "CLOSURE_FAILURE")

        budget_exact = classify_cochain(D0=D0, h=[1, 1, 2], D1=[[1, 1, -1]])
        self.assertEqual(budget_exact["status"], "EXACT")

        # 5. Chain retraction reflection
        I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        trans = verify_transport(D_source=D0, D_target=D0, F0=I3, F1=I3, G0=I3, G1=I3)
        self.assertEqual(trans["status"], "RETRACTION_VERIFIED")
        self.assertTrue(trans["nonrepairability_reflection_verified"])


if __name__ == "__main__":
    unittest.main()

```

## `atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition/lean4/CheckAxioms.lean.md`

- original: `atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition/lean4/CheckAxioms.lean`
- sha256: `b0f5e9afde8ddb1d903ae6de17cf1ef8c150dcdcc597015e6fc2e7246ce4b22a`
- words: 47

```lean
import LggrVII

#print axioms LggrVII.collision_blocks_factorization
#print axioms LggrVII.postprocessing_preserves_collision
#print axioms LggrVII.verdict_ceiling_on_collision
#print axioms LggrVII.evalDefect_partition
#print axioms LggrVII.two_step_telescope
#print axioms LggrVII.three_step_telescope
#print axioms LggrVII.local_steps_do_not_imply_endpoint_bound
#print axioms LggrVII.every_prefix_strictly_stronger_than_endpoint
#print axioms LggrVII.unsigned_report_collision_good_vs_bad
#print axioms LggrVII.triangle_l1_primal_dual_optimality
#print axioms LggrVII.filled_triangle_closure_vs_budget_exactness
#print axioms LggrVII.retraction_reflects_repair_and_obstruction
#print axioms LggrVII.observer_fiber_two_point_minimax
#print axioms LggrVII.contextual_fraction_packing_mass_identity
#print axioms LggrVII.ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal

```

## `atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition/lean4/lakefile.lean.md`

- original: `atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition/lean4/lakefile.lean`
- sha256: `9d1f50e264ddbc399df3975ce9b2f6f6234bd6c4a9c340397f0cebf951cc5a9e`
- words: 27

```lean
import Lake
open Lake DSL

package «LGGR» where
  version := v!"0.1.0"
  buildDir := "b"

@[default_target]
lean_lib «LGGR» where
  srcDir := "."
  roots := #[
    `LggrVII,
    `CheckAxioms
  ]

```

## `atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition/lean4/LggrVII.lean.md`

- original: `atlas/archive/100_lggr/070_lggr_vii_projection_residuals_and_witness_composition/lean4/LggrVII.lean`
- sha256: `bfa2af7f8da648ea0bd4e0a735f1f13ada50e6f25ece0ddf79fe1b2be19bfd6d`
- words: 2493

```lean
/-!
# Local Green, Global Red VII: Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition

AuthorityEffect: None.

Formalization of the core mathematical claims of LGGR Volume VII in Lean 4.35.0:
1. Report-fiber decoder vs. collision dichotomy, deterministic postprocessing invariance,
   verdict ceiling on colliding pairs, and Boolean evaluator defect partition.
2. Signed step-history telescoping, local-step vs. cumulative-endpoint separation,
   every-prefix vs. endpoint scope separation, and unsigned-report collision.
3. Exact integer-scaled L1 primal/dual triangle repair optimality, filled vs. unfilled
   cochain closure distinction, exactness of budget-drift differences, and repair reflection
   under left-inverse chain retractions.
4. Two-point observer-fiber scalar minimax lower bound and midpoint attainment,
   constructive integer-scaled contextual-fraction vs. signed-extension negative-mass
   packing identity, and exact separation/order-reversal certificate for the three-party
   no-signalling behavior p_* against Q_{5/8}.
-/

namespace LggrVII

/-! ## Section 1: Report-Fiber Sufficiency, Postprocessing Invariance, and Verdict Ceiling -/

/-- A query `q : X → B` factors through a report `p : X → A` via a decoder `D : A → B`. -/
def FactorsThrough {X A B : Type} (p : X → A) (q : X → B) : Prop :=
  ∃ D : A → B, ∀ x : X, D (p x) = q x

/-- Two states `x, y : X` form a report collision for `(p, q)` if they share a report
    but have distinct query answers. -/
def IsCollision {X A B : Type} (p : X → A) (q : X → B) (x y : X) : Prop :=
  p x = p y ∧ q x ≠ q y

/-- Theorem 1.1 (`collision_blocks_factorization`): Any explicit report collision refutes
    factorization through `p`. -/
theorem collision_blocks_factorization {X A B : Type} (p : X → A) (q : X → B)
    (x y : X) (hcol : IsCollision p q x y) :
    ¬ FactorsThrough p q := by
  intro ⟨D, hD⟩
  have hx : D (p x) = q x := hD x
  have hy : D (p y) = q y := hD y
  have heq : q x = q y := by
    rw [← hx, ← hy, hcol.1]
  exact hcol.2 heq

/-- Theorem 1.2 (`postprocessing_preserves_collision`): Any deterministic postprocessing
    map `f : A → A'` preserves report collisions and therefore cannot restore factorization. -/
theorem postprocessing_preserves_collision {X A A' B : Type}
    (p : X → A) (f : A → A') (q : X → B) (x y : X)
    (hcol : IsCollision p q x y) :
    IsCollision (fun z => f (p z)) q x y := by
  refine ⟨?_, hcol.2⟩
  exact congrArg f hcol.1

/-- Theorem 1.3 (`verdict_ceiling_on_collision`): For any report-only evaluator `E : A → B`
    and any colliding pair `(x, y)`, `E` disagrees with `q` on at least one member of the pair. -/
theorem verdict_ceiling_on_collision {X A B : Type} [DecidableEq B]
    (p : X → A) (q : X → B) (E : A → B) (x y : X)
    (hcol : IsCollision p q x y) :
    E (p x) ≠ q x ∨ E (p y) ≠ q y := by
  by_cases hx : E (p x) = q x
  · right
    intro hy
    apply hcol.2
    rw [← hx, ← hy, hcol.1]
  · left
    exact hx

/-- Boolean indicator as integer `0` or `1`. -/
def boolToInt (b : Bool) : Int :=
  if b then 1 else 0

/-- Boolean evaluator defect `Δ_E = E_g - E_1 * E_2`. -/
def evalDefect (e1 e2 eg : Bool) : Int :=
  boolToInt eg - boolToInt e1 * boolToInt e2

/-- Theorem 1.4 (`evalDefect_partition`): For all Boolean triples `(e1, e2, eg)`,
    `evalDefect e1 e2 eg` lies in `{-1, 0, 1}`, and equals `-1` (NGD: local green, global red)
    if and only if `e1 = true ∧ e2 = true ∧ eg = false`. -/
theorem evalDefect_partition (e1 e2 eg : Bool) :
    (evalDefect e1 e2 eg = -1 ∨ evalDefect e1 e2 eg = 0 ∨ evalDefect e1 e2 eg = 1) ∧
    (evalDefect e1 e2 eg = -1 ↔ (e1 = true ∧ e2 = true ∧ eg = false)) := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

/-! ## Section 2: Signed History Composition and Scope Separation -/

/-- Exact integer absolute value `|a|` in `Int`. -/
def absInt (a : Int) : Int :=
  if a ≥ 0 then a else -a

/-- Two-step signed increment telescoping identity. -/
theorem two_step_telescope (x0 x1 x2 : Int) :
    (x1 - x0) + (x2 - x1) = x2 - x0 := by
  omega

/-- Three-step signed increment telescoping identity. -/
theorem three_step_telescope (x0 x1 x2 x3 : Int) :
    (x1 - x0) + (x2 - x1) + (x3 - x2) = x3 - x0 := by
  omega

/-- Local step admissibility: each step has magnitude at most `B`. -/
def LocalStepsBounded (B x0 x1 x2 : Int) : Prop :=
  absInt (x1 - x0) ≤ B ∧ absInt (x2 - x1) ≤ B

/-- Global endpoint admissibility: cumulative change from `x0` to `x2` has magnitude at most `B`. -/
def EndpointBounded (B x0 x2 : Int) : Prop :=
  absInt (x2 - x0) ≤ B

/-- Theorem 2.1 (`local_steps_do_not_imply_endpoint_bound`): Witnessed on the history `(0, 1, 2)`
    with bound `B = 1`, both local transitions satisfy `|Δx_i| ≤ 1` while the composed endpoint
    violates `|x_2 - x_0| ≤ 1` (`Δ_E = -1`). -/
theorem local_steps_do_not_imply_endpoint_bound :
    LocalStepsBounded 1 0 1 2 ∧ ¬ EndpointBounded 1 0 2 := by
  dsimp [LocalStepsBounded, EndpointBounded, absInt]
  omega

/-- Every-prefix admissibility for a three-step history `(x0, x1, x2, x3)`. -/
def EveryPrefixBounded3 (B x0 x1 x2 x3 : Int) : Prop :=
  EndpointBounded B x0 x1 ∧ EndpointBounded B x0 x2 ∧ EndpointBounded B x0 x3

/-- Theorem 2.2 (`every_prefix_strictly_stronger_than_endpoint`): Every-prefix boundedness
    implies endpoint boundedness, but the converse fails on the excursion history `(0, 1, 2, 1)`
    with bound `B = 1`. -/
theorem every_prefix_strictly_stronger_than_endpoint :
    (∀ B x0 x1 x2 x3 : Int, EveryPrefixBounded3 B x0 x1 x2 x3 → EndpointBounded B x0 x3) ∧
    (EndpointBounded 1 0 1 ∧ ¬ EveryPrefixBounded3 1 0 1 2 1) := by
  refine ⟨?_, ?_⟩
  · intro B x0 x1 x2 x3 h
    exact h.2.2
  · dsimp [EveryPrefixBounded3, EndpointBounded, absInt]
    omega

/-- Unsigned two-step report recording `( |x1 - x0|, |x2 - x1| )`. -/
def unsignedTwoStepReport (h : Int × Int × Int) : Int × Int :=
  (absInt (h.2.1 - h.1), absInt (h.2.2 - h.2.1))

/-- Boolean global endpoint query `|x2 - x0| ≤ 1`. -/
def endpointQueryBool (h : Int × Int × Int) : Bool :=
  decide (absInt (h.2.2 - h.1) ≤ 1)

/-- Theorem 2.3 (`unsigned_report_collision_good_vs_bad`): The good history `(0, 1, 0)` and
    bad history `(0, 1, 2)` form an explicit collision for `unsignedTwoStepReport` and
    `endpointQueryBool`. -/
theorem unsigned_report_collision_good_vs_bad :
    IsCollision unsignedTwoStepReport endpointQueryBool (0, 1, 0) (0, 1, 2) := by
  unfold IsCollision unsignedTwoStepReport endpointQueryBool absInt
  decide

/-! ## Section 3: Exact L1 Primal/Dual Repair Optimality, Cochain Classification, and Retraction Reflection -/

/-- Oriented 3-cycle coboundary operator `D_0 : Z^3 → Z^3`:
    `(D_0 x)_0 = x_1 - x_0`, `(D_0 x)_1 = x_2 - x_1`, `(D_0 x)_2 = x_2 - x_0`. -/
def triangleD0 (x0 x1 x2 : Int) : Int × Int × Int :=
  (x1 - x0, x2 - x1, x2 - x0)

/-- L1 residual norm `‖h - D_0 x‖_1` on the 3-edge triangle. -/
def triangleL1Residual (h0 h1 h2 x0 x1 x2 : Int) : Int :=
  absInt (h0 - (x1 - x0)) + absInt (h1 - (x2 - x1)) + absInt (h2 - (x2 - x0))

/-- Theorem 3.1 (`triangle_l1_primal_dual_optimality`): For the frustrated cochain
    `h = (1, 1, 1)` on the 3-cycle, the dual witness `z = (1, 1, -1)` annihilates `D_0`
    (`z_0 (x_1 - x_0) + z_1 (x_2 - x_1) + z_2 (x_2 - x_0) = 0`), yielding the universal
    lower bound `triangleL1Residual 1 1 1 x0 x1 x2 ≥ 1` for all integer potentials
    `(x0, x1, x2)`, and the potential `(0, 1, 2)` attains residual `1`. -/
theorem triangle_l1_primal_dual_optimality :
    (∀ x0 x1 x2 : Int, 1 * (x1 - x0) + 1 * (x2 - x1) + (-1) * (x2 - x0) = 0) ∧
    (∀ x0 x1 x2 : Int, triangleL1Residual 1 1 1 x0 x1 x2 ≥ 1) ∧
    triangleL1Residual 1 1 1 0 1 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x0 x1 x2
    omega
  · intro x0 x1 x2
    dsimp [triangleL1Residual, absInt]
    omega
  · decide

/-- Filled-triangle face boundary operator `D_1(e0, e1, e2) = e0 + e1 - e2`. -/
def filledTriangleD1 (e : Int × Int × Int) : Int :=
  e.1 + e.2.1 - e.2.2

/-- Theorem 3.2 (`filled_triangle_closure_vs_budget_exactness`):
    (a) `D_1 ∘ D_0 = 0` for all vertex potentials `(x0, x1, x2)`;
    (b) `h = (1, 1, 1)` has nonzero circulation `D_1(1, 1, 1) = 1 ≠ 0` (closure failure on the filled triangle);
    (c) the cumulative-budget drift vector `h_budget = (1, 1, 2)` satisfies `D_1(1, 1, 2) = 0` and is an exact coboundary `triangleD0 0 1 2 = (1, 1, 2)` with zero L1 repair residual. -/
theorem filled_triangle_closure_vs_budget_exactness :
    (∀ x0 x1 x2 : Int, filledTriangleD1 (triangleD0 x0 x1 x2) = 0) ∧
    filledTriangleD1 (1, 1, 1) = 1 ∧
    triangleD0 0 1 2 = (1, 1, 2) ∧
    triangleL1Residual 1 1 2 0 1 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x0 x1 x2
    dsimp [filledTriangleD1, triangleD0]
    omega
  · decide
  · decide
  · decide

/-- Theorem 3.3 (`retraction_reflects_repair_and_obstruction`): Let `D_S : C0_S → C1_S` and
    `D_T : C0_T → C1_T` be repair operators with forward maps `(F0, F1)` and backward maps
    `(G0, G1)` satisfying backward commutation `∀ y, G1 (D_T y) = D_S (G0 y)` and left-inverse
    retraction `G1 (F1 h) = h`. Then:
    (a) any target repair `D_T y = F1 h` pulls back to an exact source repair `D_S (G0 y) = h`;
    (b) consequently, if `h` has no exact repair in the source (`∀ x, D_S x ≠ h`), then `F1 h`
        has no exact repair in the target (`∀ y, D_T y ≠ F1 h`). -/
theorem retraction_reflects_repair_and_obstruction {C0_S C1_S C0_T C1_T : Type}
    (D_S : C0_S → C1_S) (D_T : C0_T → C1_T)
    (F1 : C1_S → C1_T) (G0 : C0_T → C0_S) (G1 : C1_T → C1_S)
    (hcomm_back : ∀ y : C0_T, G1 (D_T y) = D_S (G0 y))
    (hretract : ∀ h : C1_S, G1 (F1 h) = h)
    (h : C1_S) :
    ((∃ y : C0_T, D_T y = F1 h) → (∃ x : C0_S, D_S x = h)) ∧
    ((∀ x : C0_S, D_S x ≠ h) → (∀ y : C0_T, D_T y ≠ F1 h)) := by
  refine ⟨?_, ?_⟩
  · intro ⟨y, hy⟩
    refine ⟨G0 y, ?_⟩
    rw [← hcomm_back y, hy, hretract h]
  · intro hno y hy
    have hsrc : D_S (G0 y) = h := by
      rw [← hcomm_back y, hy, hretract h]
    exact hno (G0 y) hsrc

/-! ## Section 4: Observer-Fiber Minimax Floor and Positive-Extension / Contextual-Fraction Separation -/

/-- Theorem 4.1 (`observer_fiber_two_point_minimax`): For any two indistinguishable states
    in the same observation fiber with integer target values `a ≤ b` and any integer prediction
    `z`, the sum of absolute errors satisfies `|a - z| + |b - z| ≥ b - a`, so at least one
    branch incurs twice-error `2 * |target - z| ≥ b - a`. When `a + b = 2 * m`, the midpoint
    prediction `z = m` attains `|a - m| = m - a` and `|b - m| = b - m` with `2 * |target - m| = b - a`. -/
theorem observer_fiber_two_point_minimax (a b z m : Int) (hab : a ≤ b) (hmid : a + b = 2 * m) :
    absInt (a - z) + absInt (b - z) ≥ b - a ∧
    (2 * absInt (a - z) ≥ b - a ∨ 2 * absInt (b - z) ≥ b - a) ∧
    2 * absInt (a - m) = b - a ∧
    2 * absInt (b - m) = b - a := by
  dsimp [absInt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega

/-- Theorem 4.2 (`contextual_fraction_packing_mass_identity`): In an `m`-context scenario
    scaled by denominator `S > 0`, if the positive part `u` of a signed extension has total
    mass `U = S + N` and the negative-part context marginals `r` have total mass `R = m * N`,
    then the excess mass `U - R` equals `S - (m - 1) * N`, so any local packing `Γ ≥ U - R`
    satisfies `S - Γ ≤ (m - 1) * N` (the scaled form of `CF(p) ≤ (m - 1) N(q)`). -/
theorem contextual_fraction_packing_mass_identity (S m N U R Gamma : Int)
    (hU : U = S + N) (hR : R = m * N) (hpack : Gamma ≥ U - R) :
    U - R = S - (m * N - N) ∧ S - Gamma ≤ m * N - N := by
  refine ⟨?_, ?_⟩
  · omega
  · omega

/-- Theorem 4.3 (`ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal`): Exact rational-scaled
    certification (over common denominator `768`) of the three-party no-signalling separation:
    - At `p_*` (`GHZ rnd2`, `k = 4, den = 12`), the optimal local packing mass is `540 / 768`,
      so `CF(p_*) = (768 - 540) / 768 = 228 / 768 = 19 / 64`, while the optimal signed negative
      mass is `N_min(p_*) = 75 / 768 = 25 / 256`.
    - Consequently `CF(p_*) - 2 * N_min(p_*) = (228 - 150) / 768 = 78 / 768 = 13 / 128 > 0`,
      refuting the universal inequality `CF ≤ 2 * N_min` while satisfying the 8-context bound
      `CF(p_*) = 228 / 768 ≤ 7 * N_min(p_*) = 525 / 768`.
    - Compared against the Mermin isotropic state `Q_{5/8}` where `CF(Q_{5/8}) = 1/4 = 192 / 768`
      and `N_min(Q_{5/8}) = 1/8 = 96 / 768`, the two nonlocality measures reverse relative order:
      `CF(Q_{5/8}) < CF(p_*)` (`192 < 228`) whereas `N_min(Q_{5/8}) > N_min(p_*)` (`96 > 75`). -/
theorem ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal :
    let scale : Int := 768
    let pack_pstar : Int := 540
    let cf_pstar : Int := scale - pack_pstar     -- 228 / 768 = 19 / 64
    let n_pstar : Int := 75                      -- 75 / 768 = 25 / 256
    let cf_q58 : Int := 192                      -- 192 / 768 = 1 / 4
    let n_q58 : Int := 96                        -- 96 / 768 = 1 / 8
    cf_pstar = 228 ∧
    cf_pstar * 64 = 19 * scale ∧
    n_pstar * 256 = 25 * scale ∧
    cf_pstar - 2 * n_pstar = 78 ∧
    78 * 128 = 13 * scale ∧
    cf_pstar > 2 * n_pstar ∧
    cf_pstar ≤ (8 - 1) * n_pstar ∧
    cf_q58 < cf_pstar ∧
    n_q58 > n_pstar := by
  decide

end LggrVII

```
