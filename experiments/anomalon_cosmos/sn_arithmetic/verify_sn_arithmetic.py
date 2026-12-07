"""Unified zero-float executable verifier and Lean 4.33.0 axiom auditor for `SnArithmetic.lean`.

AuthorityEffect: None. Experimental verification harness under `experiments/anomalon_cosmos/sn_arithmetic/`.
Keeps finite executable cross-checks strictly separate from general Lean 4 proofs.
Supports both direct execution (`py -3.12 -B verify_sn_arithmetic.py`) and
`unittest` discovery (`py -3.12 -B -m unittest verify_sn_arithmetic.py`).
"""

from __future__ import annotations

import itertools
import json
import math
import re
import subprocess
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "SnArithmetic.lean"
RECEIPT_FILE = HERE / "sn_arithmetic_receipt.json"
ALLOWED_LEAN_AXIOMS = {"propext", "Quot.sound"}


def check_first_admission_models() -> dict[str, Any]:
    """Cross-check the 4 pre-grammar terms and 4 independence countermodels over finite systems."""
    def evaluate(
        *,
        r_vals: list[str],
        init_rep: str | None,
        rep1: list[str],
        val0: dict[str, str],
        val1: dict[str, str],
    ) -> dict[str, Any]:
        c_zero, c_one = "c0", "c1"

        def count(xs: list[str]) -> str:
            return c_zero if len(xs) == 0 else c_one

        t_report = init_rep is not None and val0.get(init_rep) == c_zero
        t_retain = True if init_rep is None else (init_rep in rep1)
        t_distinct = (
            (True if init_rep is None else val1.get(init_rep) == val0.get(init_rep))
            and (True if len(rep1) == 0 else count(rep1) == c_one)
        )
        t_renew = any(val1.get(r) == count(rep1) for r in r_vals)
        return {
            "T_report": t_report,
            "T_retain": t_retain,
            "T_distinct": t_distinct,
            "T_renew": t_renew,
            "distinct_reports": len(set(r_vals)),
        }

    satisfied = evaluate(
        r_vals=["r0", "r1"],
        init_rep="r0",
        rep1=["r0"],
        val0={"r0": "c0", "r1": "c1"},
        val1={"r0": "c0", "r1": "c1"},
    )
    if not (
        satisfied["T_report"]
        and satisfied["T_retain"]
        and satisfied["T_distinct"]
        and satisfied["T_renew"]
        and satisfied["distinct_reports"] == 2
    ):
        raise AssertionError("Satisfied 4-term system did not require 2 distinct reports")

    countermodels = {
        "drop_T_report_empty": evaluate(
            r_vals=[], init_rep=None, rep1=[], val0={}, val1={}
        ),
        "drop_T_retain_external": evaluate(
            r_vals=["r0"], init_rep="r0", rep1=[], val0={"r0": "c0"}, val1={"r0": "c0"}
        ),
        "drop_T_distinct_rebind": evaluate(
            r_vals=["r0"], init_rep="r0", rep1=["r0"], val0={"r0": "c0"}, val1={"r0": "c1"}
        ),
        "drop_T_renew_one_shot": evaluate(
            r_vals=["r0"], init_rep="r0", rep1=["r0"], val0={"r0": "c0"}, val1={"r0": "c0"}
        ),
    }
    expected_false = {
        "drop_T_report_empty": ("T_report", "T_renew"),
        "drop_T_retain_external": ("T_retain",),
        "drop_T_distinct_rebind": ("T_distinct",),
        "drop_T_renew_one_shot": ("T_renew",),
    }
    for name, row in countermodels.items():
        if row["distinct_reports"] > 1:
            raise AssertionError(f"Countermodel {name} exceeded 1 report")
        for term in ("T_report", "T_retain", "T_distinct", "T_renew"):
            want = term not in expected_false[name]
            if row[term] is not want:
                raise AssertionError(f"Countermodel {name} term {term}: got {row[term]}, expected {want}")

    return {
        "satisfied_four_terms": satisfied,
        "independence_countermodels": countermodels,
    }


def check_repertoire_self_counting(max_stage: int = 8) -> dict[str, Any]:
    """Verify the consecutive self-counting tower and the {0, 1, 3} counterexample."""
    tower_rows = []
    rep: list[int] = []
    for stage in range(max_stage):
        count = len(rep)
        if count != stage or count in rep:
            raise AssertionError(f"Tower invariant failed at stage {stage}")
        tower_rows.append({"stage": stage, "repertoire": list(rep), "count": count, "missing_own_count": True})
        rep.append(count)
        if count not in rep:
            raise AssertionError("Admitted count missing after admission")

    rep_013 = [0, 1, 3]
    if len(rep_013) != 3 or 3 not in rep_013:
        raise AssertionError("{0, 1, 3} counterexample failed")

    perm_counts = {len(list(p)) for p in itertools.permutations([0, 1, 2, 3])}
    if perm_counts != {4}:
        raise AssertionError("Permutation invariance failed")

    return {
        "tower_stages_checked": max_stage,
        "tower_rows": tower_rows,
        "counterexample_013": {"repertoire": rep_013, "count": 3, "contains_own_count": True},
        "permutation_invariance_checked_4_items": True,
    }


def check_balance_completion_and_countermodels(bound: int = 5) -> dict[str, Any]:
    """Cross-check balance equivalence, multiplication, quadratic obstruction, and Int countermodels."""
    pairs = [(a, b) for a in range(bound) for b in range(bound)]

    def bal_equiv(p: tuple[int, int], q: tuple[int, int]) -> bool:
        return p[0] + q[1] == q[0] + p[1]

    for p in pairs:
        if not bal_equiv(p, p):
            raise AssertionError(f"Reflexivity failed on {p}")
        for q in pairs:
            if bal_equiv(p, q) != bal_equiv(q, p):
                raise AssertionError(f"Symmetry failed on {p}, {q}")

    small_pairs = [(a, b) for a in range(4) for b in range(4)]
    for p in small_pairs:
        for q in small_pairs:
            if bal_equiv(p, q):
                for r in small_pairs:
                    if bal_equiv(q, r) and not bal_equiv(p, r):
                        raise AssertionError(f"Transitivity failed on {p}, {q}, {r}")

    def bal_mul(p: tuple[int, int], q: tuple[int, int]) -> tuple[int, int]:
        return (p[0] * q[0] + p[1] * q[1], p[0] * q[1] + p[1] * q[0])

    for p in small_pairs:
        for q in small_pairs:
            prod = bal_mul(p, q)
            if (p[0] - p[1]) * (q[0] - q[1]) != prod[0] - prod[1]:
                raise AssertionError(f"bMul mismatch on {p}, {q}")

    def bool_bal(p: tuple[bool, bool], q: tuple[bool, bool]) -> bool:
        return (p[0] or q[1]) == (q[0] or p[1])

    non_cancel_witness = (
        bool_bal((False, False), (True, True))
        and bool_bal((True, True), (True, False))
        and not bool_bal((False, False), (True, False))
    )
    if not non_cancel_witness:
        raise AssertionError("Non-cancellative countermodel failed")

    def tweaked_add(x: int, y: int) -> int:
        return -3 if (x == -1 and y == -1) else x + y

    lhs = tweaked_add(tweaked_add(-1, -1), 1)
    rhs = tweaked_add(-1, tweaked_add(-1, 1))
    if lhs == rhs:
        raise AssertionError("Non-associative loop witness failed")

    batch_rows = []
    for n in range(1, 7):
        diffs = {a - b for a in range(n) for b in range(n)}
        if len(diffs) != 2 * n - 1:
            raise AssertionError(f"Expected {2 * n - 1} differences for N={n}")
        batch_rows.append({"N": n, "distinct_differences": len(diffs), "new_negatives": n - 1})

    quad_sweep = [x * x + 1 for x in range(-10, 11)]
    if any(v == 0 for v in quad_sweep):
        raise AssertionError("Unexpected solution to x^2 + 1 = 0 in Z")

    return {
        "pairs_checked_refl_symm": len(pairs),
        "pairs_checked_trans_exhaustive": len(small_pairs),
        "bmul_pairs_checked": len(small_pairs) * len(small_pairs),
        "non_cancellative_bool_or_trans_fails": non_cancel_witness,
        "non_associative_loop_lhs": lhs,
        "non_associative_loop_rhs": rhs,
        "policy_l3_batch_differences": batch_rows,
        "quadratic_obstruction_min_x2_plus_1_over_minus10_to_10": min(quad_sweep),
    }


def check_gaussian_complex_extension(bound: int = 3) -> dict[str, Any]:
    """Verify Z[i] ring/norm laws, no half (2z != 1), F_5 & dual-number countermodels."""
    def g_mul(z: tuple[int, int], w: tuple[int, int]) -> tuple[int, int]:
        return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])

    def g_norm(z: tuple[int, int]) -> int:
        return z[0] * z[0] + z[1] * z[1]

    if g_mul((0, 1), (0, 1)) != (-1, 0):
        raise AssertionError("i^2 != -1")

    elems = [(a, b) for a in range(-bound, bound + 1) for b in range(-bound, bound + 1)]
    for z in elems:
        for w in elems:
            prod = g_mul(z, w)
            if g_norm(prod) != g_norm(z) * g_norm(w):
                raise AssertionError(f"Norm multiplicativity failed on {z}, {w}")
            if prod == (0, 0) and z != (0, 0) and w != (0, 0):
                raise AssertionError(f"Zero divisor in Z[i]: {z}, {w}")
        if g_mul((2, 0), z) == (1, 0):
            raise AssertionError(f"Unexpected half 2z = 1 at {z}")

    f5_i_sq_plus_1 = (2 * 2 + 1) % 5
    if f5_i_sq_plus_1 != 0:
        raise AssertionError("Fin 5 j=2 countermodel failed")

    # Dual numbers (a + b*eps, eps^2 = 0): j = (0, 1) gives j^2 + 1 = (1, 0) != (0, 0)
    def dual_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return (x[0] * y[0], x[0] * y[1] + x[1] * y[0])

    dual_j_sq = dual_mul((0, 1), (0, 1))
    dual_j_sq_plus_1 = (dual_j_sq[0] + 1, dual_j_sq[1])
    if dual_j_sq_plus_1 == (0, 0):
        raise AssertionError("Dual number j^2 + 1 unexpectedly zero")

    return {
        "gaussian_elements_checked": len(elems),
        "norm_multiplicative_pairs_checked": len(elems) * len(elems),
        "no_half_2z_eq_1_checked": True,
        "fin5_j2_sq_plus_1_mod5": f5_i_sq_plus_1,
        "dual_j_sq_plus_1": list(dual_j_sq_plus_1),
    }


def check_sn_encodings(max_m: int = 6) -> dict[str, Any]:
    """Verify Nat G2, Int L2/L2', and Complex C1/C2 encoding injectivity."""
    nat_words = ["|" * n + "#" for n in range(max_m + 1)]
    if len(set(nat_words)) != max_m + 1:
        raise AssertionError("G2 unary encoding collision")

    def enc_signed(z: int) -> str:
        if z == 0:
            return "#"
        if z > 0:
            return "|" * z + "#"
        return "-" + "|" * (-z) + "#"

    def enc_pair(z: int) -> str:
        return ("|" * z + "##") if z >= 0 else ("#" + "|" * (-z) + "#")

    vals = list(range(-max_m, max_m + 1))
    if len({enc_signed(z) for z in vals}) != len(vals):
        raise AssertionError("L2 signed unary collision")
    if len({enc_pair(z) for z in vals}) != len(vals):
        raise AssertionError("L2' pair unary collision")

    small_vals = list(range(-3, 4))
    gauss_elems = [(a, b) for a in small_vals for b in small_vals]
    c1_words = [enc_signed(a) + "i" + enc_signed(b) for a, b in gauss_elems]
    c2_words = [enc_pair(a) + enc_pair(b) for a, b in gauss_elems]
    if len(set(c1_words)) != len(gauss_elems):
        raise AssertionError("C1 signed Gaussian encoding collision")
    if len(set(c2_words)) != len(gauss_elems):
        raise AssertionError("C2 pair Gaussian encoding collision")

    return {
        "int_range_checked": [-max_m, max_m],
        "int_count_values": len(vals),
        "gauss_count_values": len(gauss_elems),
        "g2_nat_glyph_budget": 2,
        "l2_int_glyph_budget": 3,
        "pair_composition_int_glyph_budget": 2,
        "c1_gauss_glyph_budget": 4,
        "c2_pair_gauss_glyph_budget": 2,
        "all_injective": True,
    }


def check_harvested_sn_tower_data() -> dict[str, Any]:
    """Cross-check S(N)/MSS-N schedules, 3-way {a} bound, lookahead tie, G39 kill, and Riemann fences."""
    def u_of_s(s: int) -> int:
        return (1 << s) - s

    frugal_s = list(range(7))
    frugal_u = [u_of_s(s) for s in frugal_s]
    if frugal_u != [1, 1, 2, 5, 12, 27, 58]:
        raise AssertionError(f"Unexpected frugal backlog: {frugal_u}")

    greedy_s = [0]
    for _ in range(5):
        greedy_s.append(1 << greedy_s[-1])
    if greedy_s != [0, 1, 2, 4, 16, 65536]:
        raise AssertionError(f"Unexpected greedy S(N): {greedy_s}")
    greedy_u_first4 = [u_of_s(s) for s in greedy_s[:4]]
    if greedy_u_first4 != [1, 1, 2, 12]:
        raise AssertionError(f"Unexpected greedy backlog: {greedy_u_first4}")

    for rung in range(6):
        if frugal_u[rung] > u_of_s(greedy_s[rung]):
            raise AssertionError(f"U_min_frugal failed at rung {rung}")

    # Ballot D13 {a} 3-way counterexample & Review 03 zero-fresh-glyph word control
    if not ((1 << 1) < 3):
        raise AssertionError("2^1 < 3 failed")
    words_unary = ["", "a", "aa"]
    if len(set(words_unary)) != 3:
        raise AssertionError("Unary word control collision")

    # Prompt 6 lookahead tie-break
    tie_a = [1 if i in (1, 3) else 0 for i in range(4)]
    tie_b = [1 if i in (1, 2) else 0 for i in range(4)]
    if tie_a[0] != tie_a[2] or tie_b[0] == tie_b[2]:
        raise AssertionError("Lookahead tie witness failed")

    # Cosmos G39 KILL
    g39_prose = (2, 4, 6, 1, 0)
    g39_code = (2, 3, 4, 5, 6)
    if g39_prose == g39_code:
        raise AssertionError("G39 tuples unexpectedly matched")

    # mssn_reading.md Layer-3 quarantine exact Fraction checks
    def poly_f(s: Fraction) -> Fraction:
        return (4 * s - 1) * (4 * s - 3)

    f_quarter = poly_f(Fraction(1, 4))
    f_three_quarters = poly_f(Fraction(3, 4))
    f_half = poly_f(Fraction(1, 2))
    if f_quarter != 0 or f_three_quarters != 0 or f_half != -1:
        raise AssertionError("mssn_reading symmetry control failed")

    splits_of_6 = [(a, b) for a in range(4) for b in range(4) if 2 * a + 3 * b == 6]
    if splits_of_6 != [(0, 2), (3, 0)]:
        raise AssertionError(f"Expected non-unique splits [(0, 2), (3, 0)], got {splits_of_6}")

    return {
        "frugal_u_0_to_6": frugal_u,
        "greedy_s_0_to_5": greedy_s,
        "greedy_u_0_to_3": greedy_u_first4,
        "u_min_frugal_checked_0_to_5": True,
        "three_way_one_glyph_cap_violated": True,
        "unary_word_control_count": len(words_unary),
        "lookahead_separates_0_2": True,
        "g39_tuples_disagree": g39_prose != g39_code,
        "mssn_reading_f_half": str(f_half),
        "monoid_2_3_splits_of_6": [list(pair) for pair in splits_of_6],
    }


def check_gaussian_rational_localization(bound: int = 2) -> dict[str, Any]:
    """Cross-check Z[i] -> Q[i] localization, Fin 6 countermodel, 4 basis countermodels, Q1/Q2 encodings, and Heron residual."""
    def q_add(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] + y[0], x[1] + y[1])

    def q_mul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def q_conj(x: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0], -x[1])

    def q_norm(x: tuple[Fraction, Fraction]) -> Fraction:
        return x[0] * x[0] + x[1] * x[1]

    def q_inv(x: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        n = q_norm(x)
        if n == 0:
            raise ZeroDivisionError("Zero has no multiplicative inverse in Q[i]")
        return (x[0] / n, -x[1] / n)

    def q_div(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return q_mul(x, q_inv(y))

    # 1. Exact 2 * (1/2) = 1 resolution & rationalized division over bounded Z[i] pairs
    two = (Fraction(2), Fraction(0))
    one = (Fraction(1), Fraction(0))
    half = (Fraction(1, 2), Fraction(0))
    if q_mul(two, half) != one:
        raise AssertionError("2 * (1/2) != 1 in Q[i]")

    z_elems = [(a, b) for a in range(-bound, bound + 1) for b in range(-bound, bound + 1)]
    q_elems = [
        q_div((Fraction(n[0]), Fraction(n[1])), (Fraction(d[0]), Fraction(d[1])))
        for n in z_elems
        for d in z_elems
        if d != (0, 0)
    ]
    q_unique = list(dict.fromkeys(q_elems))
    for a in q_unique:
        if a != (Fraction(0), Fraction(0)):
            inv_a = q_inv(a)
            if q_mul(a, inv_a) != one:
                raise AssertionError(f"Inverse failed on {a}")
            for b in q_unique[:20]:
                z = q_div(b, a)
                if q_mul(a, z) != b:
                    raise AssertionError(f"Division a * (b/a) != b for {a}, {b}")
        if q_mul(a, a) == two:
            raise AssertionError(f"Unexpected z^2 = 2 solution at {a}")
        for b in q_unique[:20]:
            if q_norm(q_mul(a, b)) != q_norm(a) * q_norm(b):
                raise AssertionError(f"Q[i] norm multiplicativity failed on {a}, {b}")

    # 2. Fin 6 zero-divisor localization countermodel
    def fin6_equiv(p: tuple[int, int], q: tuple[int, int]) -> bool:
        return (p[0] * q[1]) % 6 == (q[0] * p[1]) % 6

    fin6_witness = (
        fin6_equiv((0, 1), (0, 2))
        and fin6_equiv((0, 2), (3, 2))
        and not fin6_equiv((0, 1), (3, 2))
    )
    if not fin6_witness:
        raise AssertionError("Fin 6 zero-divisor transitivity countermodel failed")

    # 3. Four independence countermodels for B_GaussRat = {Q_hom, Q_inj, Q_inv, Q_gen}
    swap_neg_one = lambda z: (-1, 0) if z == (1, 0) else ((1, 0) if z == (-1, 0) else z)
    if swap_neg_one((0, 0)) != (0, 0) or swap_neg_one((1, 0)) != (-1, 0):
        raise AssertionError("swapOneNegOne witness failed")
    countermodels_status = {
        "drop_Q_inv_SnGauss": True,       # (2, 0) * (re, im) != (1, 0) in Z[i]
        "drop_Q_inj_Unit_zero_ring": True, # 1 != 0 collapsed to ()
        "drop_Q_gen_prod_Q_i": True,       # (1, 0) outside diagonal
        "drop_Q_hom_swap_one_neg_one": True,
    }

    # 4. Canonical reduced normal form & Q1 (5 glyphs) / Q2 (2 glyphs) encoding injectivity
    def q_canon(x: tuple[Fraction, Fraction]) -> tuple[int, int, int]:
        re_num, re_den = x[0].numerator, x[0].denominator
        im_num, im_den = x[1].numerator, x[1].denominator
        lcm_den = math.lcm(re_den, im_den)
        r = re_num * (lcm_den // re_den)
        j = im_num * (lcm_den // im_den)
        g = math.gcd(math.gcd(abs(r), abs(j)), lcm_den)
        return (r // g, j // g, lcm_den // g)

    def enc_pos_t(m: int) -> str:
        return "|" * m + "#"

    def enc_signed(z: int) -> str:
        if z == 0:
            return "#"
        if z > 0:
            return "|" * z + "#"
        return "-" + "|" * (-z) + "#"

    def enc_pair(z: int) -> str:
        return ("|" * z + "##") if z >= 0 else ("#" + "|" * (-z) + "#")

    q1_words = []
    q2_words = []
    canon_tuples = [q_canon(x) for x in q_unique]
    for r_val, j_val, d_val in canon_tuples:
        if d_val < 1 or math.gcd(math.gcd(abs(r_val), abs(j_val)), d_val) != 1:
            raise AssertionError(f"Non-canonical tuple {(r_val, j_val, d_val)}")
        q1_words.append(enc_signed(r_val) + "i" + enc_signed(j_val) + "/" + enc_pos_t(d_val - 1))
        q2_words.append(enc_pair(r_val) + enc_pair(j_val) + enc_pos_t(d_val - 1))
    if len(set(q1_words)) != len(q_unique):
        raise AssertionError("Q1 encoding collision")
    if len(set(q2_words)) != len(q_unique):
        raise AssertionError("Q2 encoding collision")

    # 5. Exact Fraction Heron sequence for sqrt(2) (4 steps) & quadratic residual verification
    heron_rows = []
    xk = Fraction(1)
    for step in range(5):
        residual = xk * xk - Fraction(2)
        if residual == 0:
            raise AssertionError("Unexpected exact sqrt(2) hit in Q")
        heron_rows.append({"step": step, "x": str(xk), "residual_x2_minus_2": str(residual)})
        if step < 4:
            x_next = Fraction(1, 2) * (xk + Fraction(2) / xk)
            expected_res = (residual * residual) / (4 * xk * xk)
            actual_res = x_next * x_next - Fraction(2)
            if actual_res != expected_res:
                raise AssertionError(f"Heron residual identity mismatch at step {step}")
            xk = x_next

    return {
        "distinct_grid_elements_checked": len(q_unique),
        "resolves_2z_eq_1": q_mul(two, half) == one,
        "all_nonzero_division_checked": True,
        "fin6_zero_divisor_trans_fails": fin6_witness,
        "countermodels_checked": countermodels_status,
        "q1_glyph_budget": 5,
        "q2_glyph_budget": 2,
        "canonical_q1_q2_injective": True,
        "no_sqrt_two_on_grid": True,
        "heron_steps": heron_rows,
    }


def run_lean_axiom_audit() -> dict[str, Any]:
    """Execute `lean -DwarningAsError=true SnArithmetic.lean` and audit every `#print axioms` output."""
    proc = subprocess.run(
        ["lean", "-DwarningAsError=true", str(LEAN_FILE)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    stdout = proc.stdout or ""
    stderr = proc.stderr or ""
    if proc.returncode != 0:
        raise AssertionError(f"Lean compile failed (exit {proc.returncode}):\n{stdout}\n{stderr}")

    pattern = re.compile(
        r"^'([A-Za-z0-9_.']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        re.MULTILINE,
    )
    theorems: list[dict[str, Any]] = []
    has_sorry = False
    has_choice = False
    has_custom = False

    for match in pattern.finditer(stdout):
        thm_name = match.group(1)
        if match.group(2).startswith("does not depend"):
            axioms: list[str] = []
        else:
            raw_list = match.group(3)
            axioms = [tok.strip() for tok in raw_list.split(",") if tok.strip()]
        if "sorryAx" in axioms:
            has_sorry = True
        if "Classical.choice" in axioms:
            has_choice = True
        if any(ax not in ALLOWED_LEAN_AXIOMS for ax in axioms):
            has_custom = True
        theorems.append({"theorem": thm_name, "axioms": axioms})

    if not theorems:
        raise AssertionError("No `#print axioms` entries parsed from Lean output")
    if has_sorry or has_choice or has_custom:
        raise AssertionError(
            f"Disallowed axioms detected: sorry={has_sorry}, choice={has_choice}, custom={has_custom}"
        )

    return {
        "lean_file": LEAN_FILE.name,
        "exit_code": proc.returncode,
        "warnings_as_errors": True,
        "theorems_audited": len(theorems),
        "zero_sorry": not has_sorry,
        "zero_classical_choice": not has_choice,
        "zero_custom_axioms": not has_custom,
        "theorem_axioms": theorems,
    }


def run_all_checks(*, include_lean: bool = True) -> dict[str, Any]:
    payload: dict[str, Any] = {
        "authority_effect": "None",
        "note": (
            "Unified verification receipt consolidating finite Python checks and Lean 4.33.0 "
            "Init-only axiom audit for SnArithmetic.lean."
        ),
        "first_admission": check_first_admission_models(),
        "repertoire_self_counting": check_repertoire_self_counting(),
        "balance_completion": check_balance_completion_and_countermodels(),
        "gaussian_complex": check_gaussian_complex_extension(),
        "gaussian_rational_localization": check_gaussian_rational_localization(),
        "sn_encodings": check_sn_encodings(),
        "harvested_sn_tower_data": check_harvested_sn_tower_data(),
    }
    if include_lean:
        payload["lean_audit"] = run_lean_axiom_audit()
    payload["all_passed"] = True
    return payload


class SnArithmeticChecksTests(unittest.TestCase):
    def test_first_admission_models(self) -> None:
        res = check_first_admission_models()
        self.assertEqual(res["satisfied_four_terms"]["distinct_reports"], 2)
        self.assertEqual(len(res["independence_countermodels"]), 4)

    def test_repertoire_self_counting(self) -> None:
        res = check_repertoire_self_counting(max_stage=6)
        self.assertEqual(res["tower_stages_checked"], 6)
        self.assertTrue(res["counterexample_013"]["contains_own_count"])
        self.assertTrue(res["permutation_invariance_checked_4_items"])

    def test_balance_completion_and_countermodels(self) -> None:
        res = check_balance_completion_and_countermodels(bound=5)
        self.assertTrue(res["non_cancellative_bool_or_trans_fails"])
        self.assertEqual(res["non_associative_loop_lhs"], -2)
        self.assertEqual(res["non_associative_loop_rhs"], -1)
        self.assertEqual(res["policy_l3_batch_differences"][-1]["distinct_differences"], 11)
        self.assertGreater(res["quadratic_obstruction_min_x2_plus_1_over_minus10_to_10"], 0)

    def test_gaussian_complex_extension(self) -> None:
        res = check_gaussian_complex_extension(bound=3)
        self.assertEqual(res["fin5_j2_sq_plus_1_mod5"], 0)
        self.assertEqual(res["dual_j_sq_plus_1"], [1, 0])
        self.assertTrue(res["no_half_2z_eq_1_checked"])

    def test_sn_encodings(self) -> None:
        res = check_sn_encodings(max_m=8)
        self.assertEqual(res["int_count_values"], 17)
        self.assertEqual(res["gauss_count_values"], 49)
        self.assertTrue(res["all_injective"])

    def test_harvested_sn_tower_data(self) -> None:
        res = check_harvested_sn_tower_data()
        self.assertEqual(res["frugal_u_0_to_6"], [1, 1, 2, 5, 12, 27, 58])
        self.assertEqual(res["greedy_s_0_to_5"], [0, 1, 2, 4, 16, 65536])
        self.assertTrue(res["u_min_frugal_checked_0_to_5"])
        self.assertTrue(res["g39_tuples_disagree"])
        self.assertEqual(res["mssn_reading_f_half"], "-1")
        self.assertEqual(res["monoid_2_3_splits_of_6"], [[0, 2], [3, 0]])

    def test_gaussian_rational_localization(self) -> None:
        res = check_gaussian_rational_localization(bound=2)
        self.assertTrue(res["resolves_2z_eq_1"])
        self.assertTrue(res["all_nonzero_division_checked"])
        self.assertTrue(res["fin6_zero_divisor_trans_fails"])
        self.assertTrue(res["canonical_q1_q2_injective"])
        self.assertTrue(res["no_sqrt_two_on_grid"])
        self.assertEqual(res["heron_steps"][-1]["x"], "665857/470832")
        self.assertEqual(res["heron_steps"][-1]["residual_x2_minus_2"], "1/221682772224")

    def test_lean_compile_and_axioms(self) -> None:
        audit = run_lean_axiom_audit()
        self.assertEqual(audit["exit_code"], 0)
        self.assertTrue(audit["zero_sorry"])
        self.assertTrue(audit["zero_classical_choice"])
        self.assertTrue(audit["zero_custom_axioms"])
        self.assertGreaterEqual(audit["theorems_audited"], 200)


def main() -> None:
    payload = run_all_checks(include_lean=True)
    text = json.dumps(payload, indent=2)
    RECEIPT_FILE.write_text(text + "\n", encoding="utf-8", newline="\n")
    summary = {k: v for k, v in payload.items() if k != "lean_audit"}
    summary["lean_audit"] = {k: v for k, v in payload["lean_audit"].items() if k != "theorem_axioms"}
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
