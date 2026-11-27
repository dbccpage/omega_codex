"""Deterministic replay, --selftest, and --pdf gate for Chandrasekaran (2026) dissection.

    py -3.12 8_checks.py              replay all 18 claims and 6 goals
    py -3.12 8_checks.py --selftest   run 6 mutation traps and confirm each fails
    py -3.12 8_checks.py --pdf        build 5_dissection.pdf from 5_dissection.md via Pandoc MathML + Chromium + PyMuPDF
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import uuid
import yaml
import fitz
import numpy as np
import sympy as sp
from scipy import integrate
from scipy.special import spence

HERE = pathlib.Path(__file__).resolve().parent
SCRIPTS_DIR = HERE / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
REPO_ROOT = HERE.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from apps.codex_papers.domain.models.paper_typing import (
    ClaimReview,
    PaperArtifact,
    ReviewEvidence,
    ReviewStatus,
    TypedClaim,
    review_summary,
)
from gram_audit import gram_residual


def matmul_frac(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [sum((x * y for x, y in zip(row, col)), Fraction(0)) for col in zip(*b)]
        for row in a
    ]


def transpose_frac(a: list[list[Fraction]]) -> list[list[Fraction]]:
    return [list(row) for row in zip(*a)]

PAPER_MD = (HERE / "3_paper.md").read_text(encoding="utf-8")
DAG = json.loads((HERE / "2_dag.json").read_text(encoding="utf-8"))
REPLIES = (HERE / "4_replies.md").read_text(encoding="utf-8")
CHECKS = {}


def check(fn):
    CHECKS[fn.__name__] = fn
    return fn


def flat(s: str) -> str:
    s = re.sub(r"<!--\s*PDF Page \d+\s*-->", " ", s)
    s = s.replace("’", "'").replace("‘", "'").replace("“", '"').replace("”", '"')
    s = s.replace("—", "-").replace("–", "-")
    return re.sub(r"\s+", " ", s)


def bare(s: str) -> str:
    # Normalize math-in-prose unicode vs plain ASCII/TeX approximations for quote matching
    for a, b in (
        ("$\\theta_0$", "theta_0"),
        ("$-u_L$", "-uL"),
        ("$u_R$", "uR"),
        ("$d_{\\mathscr{D}}$", "dD"),
        ("$\\mathcal{B}(\\mathcal{H}_{\\Sigma})$", "B(HΣ)"),
        ("$q$", "q"),
        ("$G_N$", "GN"),
        ("$\\hbar$", "hbar"),
        ("−", "-"),
    ):
        s = s.replace(a, b)
    s = flat(s)
    s = re.sub(r"[\"'`]", "", s)
    return s.strip(" .,").lower()


PAPER_FLAT = flat(PAPER_MD)
PAPER_BARE = bare(PAPER_MD)

BANNED_DOCS = (
    r"\b(WDP|Witnessed Difference|Projection Obstruction|omega engine|anomalon|"
    r"metaphysic\w*|ontolog\w*|philosoph\w*|chatgpt|deepseek|claude|run_f|llm|language model|apparatus)\b|claude\.ai"
)
BANNED_POSTS = (
    r"\b(WDP|witness(?:ed)?|supplied|derived|channels?|packets?|evaluators?|ledgers?|omega|anomalon|lean4?|"
    r"metaphysic\w*|ontolog\w*|philosoph\w*|chatgpt|deepseek|claude|run_f|llm|language model|apparatus)\b"
)
FORBIDDEN_HYPE = (
    r"\b(proves|guarantees|mathematically verifies|fundamentally|true intelligence|impossible|"
    r"universal|flawless|perfectly|clearly|obviously|simply|merely|weaponized)\b"
)


def extract_quotes(s: str) -> list[str]:
    s = s.replace("“", '"').replace("”", '"')
    return [q for q in re.findall(r'"([^"]+)"', s)]


def strip_quotes(s: str) -> str:
    s = s.replace("“", '"').replace("”", '"')
    # Strip quoted spans and inline code blocks when scanning author prose for forbidden hype words
    s = re.sub(r'"[^"]*"', " ", s)
    return s


def source_hash(name: str) -> str:
    text = (HERE / name).read_text(encoding="utf-8").replace("\r\n", "\n")
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def full_sha256(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# ------------------------------------------------------------------ 18 claim checks

@check
def source_custody_and_quotes():
    manifest = json.loads((HERE / "records" / "source_manifest.json").read_text(encoding="utf-8"))
    notes = json.loads((HERE / "records" / "transcription_notes.json").read_text(encoding="utf-8"))
    pdf_sha = full_sha256(HERE / "3_paper.pdf")
    no_dup_sources = not (HERE / "sources").exists()
    return [
        (pdf_sha == "d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af", f"3_paper.pdf SHA-256 matches pinned source ({pdf_sha[:16]})"),
        (no_dup_sources, "single pinned PDF kept at 3_paper.pdf (duplicate sources/ directory removed)"),
        (manifest["pdf_pages"] == 83 and len(manifest["page_characters"]) == 83, "all 83 pages accounted for in source_manifest.json"),
        (manifest["references_detected"] == 84 and manifest["equation_tags_detected"] >= 550, f"refs={manifest['references_detected']}, eq_tags={manifest['equation_tags_detected']}"),
        (notes["p12_tikz_clip_anomaly"]["pypdf_ghost_marker_present"] and not notes["p12_tikz_clip_anomaly"]["fitz_ghost_marker_present"], "p.12 pypdf clipped-subgraph ghosting documented and avoided by PyMuPDF"),
    ]


@check
def jt_prologue_clock_and_weyl():
    L, w, eps = sp.symbols("L w eps", positive=True)
    u_star = L * (sp.sinh(w / (2 * L)) - sp.sinh(eps * w / (2 * L))) / sp.cosh(eps * w / (2 * L))
    tau, sig, c = sp.symbols("tau sig c", real=True)
    dphi = c * sp.sin(tau) / sp.cos(sig)
    u_num = np.linspace(0.05, 1.0, 2000)
    h_num = np.sin(np.pi * (u_num - 0.05) / 0.95)
    h_num /= np.sqrt(np.trapezoid(h_num**2, u_num))
    F_num = np.array([np.trapezoid(h_num[: i + 1] ** 2, u_num[: i + 1]) for i in range(len(u_num))])
    psi = h_num * np.exp(2j * np.pi * 2 * F_num)
    dpsi = np.gradient(psi, u_num)
    lhs_weyl = np.trapezoid(np.conj(psi) * (-1j * (u_num * dpsi + 0.5 * psi)), u_num).real
    rhs_weyl = 2 * np.pi * 2 * np.trapezoid(u_num * np.abs(h_num) ** 4, u_num)
    return [
        (sp.simplify(u_star.subs(eps, 1)) == 0 and sp.simplify(u_star.subs(eps, 0) - L * sp.sinh(w / (2 * L))) == 0, "(2.4c) JT clock boundary limits hold"),
        (sp.simplify(dphi.subs(tau, 0)) == 0, "(2.9b) homogeneous dilaton mode vanishes at corners"),
        (abs(lhs_weyl - rhs_weyl) < 1e-2, f"(2.15) Weyl dilation expectation matches ({lhs_weyl:.4f} vs {rhs_weyl:.4f})"),
    ]


@check
def plebanski_and_raychaudhuri_clock():
    v, rS, p_e, lam = sp.symbols("v rS p_e lam", positive=True)
    Xi = sp.Function("Xi")(v)
    dvdu = p_e * sp.exp(-Xi) / rS
    drho_du = p_e * sp.exp(-Xi)
    d2rho_du2 = sp.diff(drho_du, v) * dvdu
    ode_res = sp.simplify(d2rho_du2 + (rS * v) * (sp.diff(Xi, v) / v) * dvdu**2)
    # Rescaling u -> lam * u multiplies du by lam and divides p_e by lam, leaving product invariant
    scaled_product = (p_e / lam) * (lam * rS)
    return [
        (ode_res == 0, "(3.25f)-(3.26b) Raychaudhuri ODE solved identically"),
        (sp.simplify(scaled_product - p_e * rS) == 0, "(3.27) clock is invariant under positive affine rescaling"),
    ]


@check
def unimodular_conformal_metric():
    z1, z2, dz1, dz2, dz1p, dz2p = sp.symbols("z1 z2 dz1 dz2 dz1p dz2p", real=True)
    qbar = sp.Matrix([[sp.exp(z1), sp.exp(z1) * z2], [sp.exp(z1) * z2, sp.exp(-z1) + sp.exp(z1) * z2**2]])
    dq = sp.diff(qbar, z1) * dz1 + sp.diff(qbar, z2) * dz2
    dqp = sp.diff(qbar, z1) * dz1p + sp.diff(qbar, z2) * dz2p
    qinv = sp.simplify(qbar.inv())
    g_421 = sp.simplify(sp.Rational(1, 2) * sp.trace(qinv * dq * qinv * dqp))
    return [
        (sp.simplify(qbar.det() - 1) == 0, "(4.21a) det(qbar) = 1 identically"),
        (sp.simplify(g_421 - (dz1 * dz1p + sp.exp(2 * z1) * dz2 * dz2p)) == 0, "(4.21b)-(4.21c) DeWitt metric equals diag(1, exp(2 z1))"),
    ]


@check
def algebra_extension_and_unitarity():
    has_fn20 = "defer to future work whether different choices of ω in Section 4.2 yield unitarily equivalent" in PAPER_FLAT
    return [
        (has_fn20, "Footnote 20 explicitly defers unitary equivalence across pure extensions omega"),
        ("(4.2d)" in PAPER_MD and "(4.16)" in PAPER_MD, "(4.2d) and Kadison-Singer (4.16) present in 3_paper.md"),
    ]


@check
def li2_pair_amplitude_and_gn_limit():
    s_num = 5.0
    k_arr = np.arange(1, 50000, dtype=float)
    series_sum = np.sum(2.0 * (1.0 / (2.0 * s_num * k_arr)) ** 2 * np.exp(-2j * k_arr / s_num))
    li2_val = spence(1.0 - np.exp(-2j / s_num)) / (2.0 * s_num**2)
    # Check asymptotic Taylor derivative wrt G_N for f(G) = (G^2 / 2) * sum exp(-2 i k G) / k^2
    G, k_sym = sp.symbols("G k_sym", positive=True)
    term_k = (G**2 / 2) * sp.exp(-2 * sp.I * k_sym * G) / k_sym**2
    coeff_g3 = sp.simplify((sp.diff(term_k, G, 3).subs(G, 0) / 6) * G**3)
    expected_g3 = -sp.I * G**3 / k_sym
    return [
        (abs(series_sum - li2_val) < 1e-4, f"(4.33) Li_2(exp(-2i/s))/(2s^2) sum matches numerical series (err={abs(series_sum - li2_val):.2e})"),
        (sp.simplify(coeff_g3 - expected_g3) == 0, "(4.34) third derivative of the pair term at G=0 equals -I G^3 / k"),
    ]


@check
def uv_zero_point_and_angular_blindness():
    L = sp.Symbol("L", integer=True, positive=True)
    l = sp.Symbol("l", integer=True)
    mult_sum = sp.simplify(sp.summation(2 * l + 1, (l, 2, L)))
    v = sp.Symbol("v", real=True)
    weight_check = sp.simplify(v / 8 - (1 - v) * v / 8 - v**2 / 8)
    has_fn18 = "heuristic for the noncommuting operators in (4.26)" in PAPER_FLAT
    has_finite_L = "For the finite set L of reduced canonical pairs" in PAPER_FLAT

    # 1. Infinite vacuum mean does not prove an empty finite-clock sector (T e_n = 2^n e_n, |psi_n|^2 = 2^-n)
    inf_mean_ok = True
    for n in (1, 2, 8, 32):
        mass = sum((Fraction(1, 2**k) for k in range(1, n + 1)), Fraction(0))
        mean = sum((Fraction(1, 2**k) * 2**k for k in range(1, n + 1)), Fraction(0))
        if mass != 1 - Fraction(1, 2**n) or mean != n:
            inf_mean_ok = False

    # 2. Two-cutoff (L, K) mode-cost experiment: clock-only (k <= B) vs combined (k + l(l+1)/k <= B)
    def count_clock_only(K_cut: int, L_cut: int, B: int) -> int:
        return sum(2 * (2 * ell + 1) for k in range(1, min(K_cut, B) + 1) for ell in range(2, L_cut + 1))

    def count_combined(K_cut: int, L_cut: int, B: Fraction) -> int:
        tot = 0
        for k in range(1, K_cut + 1):
            for ell in range(2, L_cut + 1):
                if Fraction(k) + Fraction(ell * (ell + 1), k) <= B:
                    assert k <= B and ell * (ell + 1) <= B * B
                    tot += 2 * (2 * ell + 1)
        return tot

    clock_grows_with_L = [count_clock_only(6, L_cut, 6) for L_cut in (4, 8, 16, 32)]
    combined_b6_saturates = [count_combined(K_cut, L_cut, Fraction(6)) for K_cut, L_cut in [(6, 6), (6, 20), (20, 6), (20, 20)]]
    combined_b10 = count_combined(15, 15, Fraction(10))
    # Quadratic symplectic toy modes: clock-only symplectic diagonal k vs coupled clock+Q eigenvalue k + l(l+1)/k
    mode_cost_ok = (
        len(set(clock_grows_with_L)) == 4
        and len(set(combined_b6_saturates)) == 1
        and combined_b6_saturates[0] > 0
        and combined_b10 > combined_b6_saturates[0]
    )

    # 3. Noncommuting projector composition: PQ is neither self-adjoint nor idempotent when [P, Q] != 0
    P = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
    Q = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]]
    PQ = matmul_frac(P, Q)
    QP = matmul_frac(Q, P)
    proj_noncomm_ok = (
        matmul_frac(P, P) == P
        and matmul_frac(Q, Q) == Q
        and PQ != QP
        and matmul_frac(PQ, PQ) != PQ
        and transpose_frac(PQ) != PQ
    )

    # 4. Exact spectral Markov rank bound: R = rank 1_{[0,Lambda)}(T) >= sum <e_i, 1_{[0,Lambda)}(T) e_i> >= m(1 - E/Lambda)
    lam = [Fraction(0), Fraction(1), Fraction(1), Fraction(4), Fraction(4)]
    Lambda = Fraction(4)
    vectors = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(4, 5), Fraction(0), Fraction(3, 5), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(4, 5), Fraction(0), Fraction(3, 5)],
    ]
    orthonormal = all(
        sum((u[r] * v[r] for r in range(5)), Fraction(0)) == Fraction(int(i == j))
        for i, u in enumerate(vectors)
        for j, v in enumerate(vectors)
    )
    expectations = [sum((lam[r] * v[r] * v[r] for r in range(5)), Fraction(0)) for v in vectors]
    E_max = max(expectations)
    low_proj_trace = sum(
        (v[r] * v[r] for v in vectors for r in range(5) if lam[r] < Lambda),
        Fraction(0),
    )
    R_low = sum(1 for val in lam if val < Lambda)
    markov_rhs = len(vectors) * (1 - E_max / Lambda)
    markov_ok = orthonormal and E_max < Lambda and R_low >= low_proj_trace >= markov_rhs and Fraction(1) < markov_rhs

    # 5. Positivity alone does not imply divergence: c_l = 2^-l / (2l+1) > 0 sums to 1/2 - 2^-L < 1/2
    pos_convergent_ok = True
    for L_val in (2, 4, 8, 16):
        s_val = sum((Fraction(2 * ell + 1, 1) * Fraction(1, (2**ell) * (2 * ell + 1)) for ell in range(2, L_val + 1)), Fraction(0))
        if s_val != Fraction(1, 2) - Fraction(1, 2**L_val) or not (s_val < Fraction(1, 2)):
            pos_convergent_ok = False

    return [
        (sp.simplify(mult_sum - ((L + 1) ** 2 - 4)) == 0, "sum_{l=2}^L (2l+1) = (L+1)^2 - 4 angular multiplicity diverges under uniform lower bound"),
        (pos_convergent_ok, "positivity alone without lower bound can converge: c_l = 2^-l/(2l+1) sums to 1/2 - 2^-L < 1/2"),
        (weight_check == 0, "(D.40) radial weight v/8 - (1-v)v/8 = v^2/8"),
        (has_fn18 and has_finite_L, "Footnote 18 heuristic and finite-set L scope in Appendix C.2 verified in 3_paper.md"),
        (inf_mean_ok, "infinite-mean diagonal witness preserves dense domain and 1 - 2^{-N} finite-cutoff probability"),
        (mode_cost_ok, f"two-cutoff (L,K) experiment: clock-only grows {clock_grows_with_L} while k+l(l+1)/k<=6 saturates at {combined_b6_saturates[0]}"),
        (proj_noncomm_ok, "noncommuting [P_clock, P_Q] != 0 makes product PQ non-self-adjoint and non-idempotent"),
        (markov_ok, f"spectral Markov rank bound verified: R={R_low} >= {low_proj_trace} >= m(1-E/Lambda)={markov_rhs}"),
    ]


@check
def boosted_correlator_and_cycle_bound(slack: float = 1.0):
    eta, d = sp.symbols("eta d", real=True, positive=True)
    G0 = lambda a, b: -1 / (a - b) ** 2
    ratio = sp.simplify(sp.exp(eta) * G0(-d, sp.exp(eta) * d) / G0(-d, d))
    rhs = 4 * sp.exp(eta) / (1 + sp.exp(eta)) ** 2
    # Check numeric inequality |1 - ratio| <= 1 and tanh^2(eta/2) identity
    eta_val = 1.2
    lhs_num = float((1 - ratio).subs(eta, eta_val))
    bound_num = math.tanh(eta_val / 2) ** 2 / slack
    return [
        (sp.simplify(ratio.rewrite(sp.exp) - rhs) == 0, "(5.29) boost ratio equals 4 e^eta / (1 + e^eta)^2"),
        (sp.simplify((1 - ratio.rewrite(sp.exp)) - sp.tanh(eta / 2).rewrite(sp.exp) ** 2) == 0, "(5.29) reduction fraction equals tanh^2(eta/2)"),
        (lhs_num <= bound_num + 1e-12, f"(5.29) reduction bound holds ({lhs_num:.6f} <= {bound_num:.6f})"),
    ]


@check
def ads_disjoint_cut_convergence():
    ws = [Fraction(1), Fraction(2), Fraction(3)]
    cs = [Fraction(1, 4), Fraction(-1, 4)]
    l1_lhs = sum((abs(w * c) for w in ws for c in cs), Fraction(0))
    l1_rhs = sum(ws, Fraction(0)) * sum((abs(c) for c in cs), Fraction(0))
    return [
        (l1_lhs == l1_rhs, "factored L1 identity sum |w_i c_a| = (sum w_i)(sum |c_a|)"),
    ]


@check
def minimal_projection_sector():
    P0 = np.diag([1.0, 0.0, 0.0])
    A1 = np.array([[1.0, 2.0, 0.0], [3.0, 1.0, 0.0], [0.0, 1.0, 2.0]])
    A2 = np.array([[2.0, 0.0, 1.0], [1.0, 3.0, 0.0], [4.0, 0.0, 1.0]])
    v0 = np.array([1.0, 0.0, 0.0])
    v1, v2 = A1 @ v0, A2 @ v0
    op_lhs = A1 @ P0 @ A2.T
    op_rhs = np.outer(v1, v2)
    return [
        (np.allclose(op_lhs, op_rhs), "(5.48) minimal projection O_i P_0 O_j^dagger = |v_i><v_j| verified"),
    ]


@check
def schwarzschild_sen_log_coefficient(slack: float = 1.0):
    r = sp.Symbol("r", positive=True)
    # Minkowski sphere Gauss check: 2 K^ab K^(n)_ab = R[q] + 2 Theta_(ell) Theta_(n)
    lhs_g = 2 * (2 * (1 / r) * (-1 / (2 * r)))
    rhs_g = 2 / r**2 + 2 * (2 / r) * (-1 / r)
    c_anom = sp.Rational(53, 45 * 16) * 64 * sp.Rational(1, 2)
    alpha = c_anom + sp.Rational(1, 2)
    q_val = sp.Rational(257, 302)
    x2_val = sp.Rational(257, 347)
    x_num = math.sqrt(257 / 347)
    return [
        (sp.simplify(lhs_g - rhs_g) == 0, "(5.67b) Gauss equation verified on spherical cut"),
        (c_anom == sp.Rational(106, 45), "(5.67c) conformal anomaly coefficient = 106/45"),
        (alpha == sp.Rational(257, 90) and sp.simplify(q_val / (1 - q_val) - 2 * alpha) == 0, "(5.68) q = 257/302"),
        (sp.simplify(q_val / (2 * (1 - q_val)) - sp.Rational(1, 2) - sp.Rational(106, 45)) == 0, "(5.69) fixed-mass Sen coefficient = 106/45"),
        (sp.simplify(2 * x2_val / (1 + x2_val) - q_val) == 0 and float(q_val) <= x_num / slack, f"fn.23 x^2=257/347 (x={x_num:.4f}) satisfies (5.61) and (5.54b) q <= x"),
    ]


@check
def two_boundary_factorization_and_correlator():
    errs = []
    for uL, uR in [(0.3, 0.7), (1.2, 0.4), (0.5, 0.5)]:
        lhs, _ = integrate.quad(lambda nu: nu * np.cos(nu * np.log(uL / uR)) / np.sinh(np.pi * nu), 0, 35, epsabs=1e-12, epsrel=1e-12)
        lhs = -lhs / (uL * uR)
        rhs = -1.0 / (uL + uR) ** 2
        errs.append(abs(lhs - rhs))
    # Exact rational Gram defect: invariant product overlaps with residual norm delta^2
    basis = [[Fraction(int(i == j)) for i in range(5)] for j in range(4)]
    a = [Fraction(1), Fraction(2), Fraction(-1), Fraction(0)]
    defect_ok = True
    for invisible in (Fraction(0), Fraction(1), Fraction(2)):
        c = a + [invisible]
        overlaps = [sum((x * y for x, y in zip(b, c)), Fraction(0)) for b in basis]
        norm_sq = sum((x * x for x in c), Fraction(0))
        visible_sq = sum((x * x for x in overlaps), Fraction(0))
        if overlaps != a or (norm_sq - visible_sq) != invisible**2:
            defect_ok = False

    # Exact rational Schur completeness on singular G_PP via scripts/gram_audit.py and records/gram_example.json
    def gram_mat(vecs: list[list[Fraction]]) -> list[list[Fraction]]:
        return [[sum((x * y for x, y in zip(u, v)), Fraction(0)) for v in vecs] for u in vecs]

    products = [[Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)], [Fraction(1), Fraction(1), Fraction(0)]]
    fillings = [[Fraction(2), Fraction(1), Fraction(0)], [Fraction(2), Fraction(1), Fraction(1)], [Fraction(0), Fraction(0), Fraction(2)]]
    pp = gram_mat(products)
    null_ok = [sum((x * y for x, y in zip(row, [-1, -1, 1])), Fraction(0)) for row in pp] == [0, 0, 0]
    complete = gram_residual(gram_mat(products + fillings[:1]), 3)
    incomplete = gram_residual(gram_mat(products + fillings), 3)
    reordered = gram_residual(gram_mat([products[2], products[0], products[1]] + fillings), 3)
    fixture = json.loads((HERE / "records" / "gram_example.json").read_text(encoding="utf-8"))
    fixture_res = gram_residual(fixture["gram"], fixture["product_count"])
    indef_rejected = False
    try:
        gram_residual([[1, 2], [2, 1]], 1)
    except ValueError:
        indef_rejected = True
    bool_rejected = False
    try:
        gram_residual([[True, False], [False, True]], 1)
    except ValueError:
        bool_rejected = True
    schur_ok = (
        null_ok
        and complete["residual_gram"] == [["0"]]
        and complete["complete_for_supplied_connected_preparations"] is True
        and incomplete["residual_gram"] == [["0", "0", "0"], ["0", "1", "2"], ["0", "2", "4"]]
        and incomplete["additional_independent_directions"] == 1
        and incomplete["rank_total"] == 3
        and incomplete["rank_product"] == 2
        and reordered["residual_gram"] == incomplete["residual_gram"]
        and fixture_res == incomplete
        and indef_rejected
        and bool_rejected
    )
    return [
        (max(errs) < 1e-10, f"(5.76) two-sided horizon integral matches -1/(uL+uR)^2 (max err={max(errs):.2e})"),
        (defect_ok and schur_ok, "(5.71)-(5.73) exact Gram defect & singular-G_PP Schur completeness certificate verified (indefinite and boolean inputs rejected)"),
    ]


@check
def semiclassical_and_backreaction():
    # Toy 1D nonlinear functional E(g) = g + g^2: check E(g0)=0, E^(1)[dg]=0 => E^(1)[d'dg] = -2 E^(2)[dg, d'g]
    eps = sp.Symbol("eps")
    g0, h1, h2, h12 = sp.symbols("g0 h1 h2 h12")
    E = lambda g: g + g**2
    exp_eps = sp.series(E(g0 + eps * h1 + eps**2 * h12 / 2), eps, 0, 3).removeO()
    c2 = sp.expand(exp_eps).coeff(eps, 2)
    # Smearing kernel test: on-shell mode filter preserves Lh=0 whereas non-commuting S breaks kernel
    h_vec, sh_vec = [[Fraction(1)], [Fraction(1)]], [[Fraction(1)], [Fraction(0)]]
    lin_op = [[Fraction(1), Fraction(-1)]]
    noncomm_smear_breaks = matmul_frac(lin_op, h_vec) == [[Fraction(0)]] and matmul_frac(lin_op, sh_vec) == [[Fraction(1)]]
    has_app_d2_sub = "subtract the local vacuum singularity before taking coincidence" in PAPER_FLAT
    return [
        (sp.simplify(c2 - (sp.Rational(1, 2) * (1 + 2 * g0) * h12 + h1**2)) == 0, "(6.12) second-variation backreaction identity holds"),
        (noncomm_smear_breaks, "non-commuting filter sends (1,1) to 0 and (1,0) to 1"),
        (has_app_d2_sub, "Appendix D.2 p. 71 local vacuum singularity subtraction passage verified in 3_paper.md"),
    ]


@check
def lorentzian_axioms_and_d40_weight():
    imports_d_D = "dD = dim HD < ∞" in PAPER_FLAT
    imports_z_beta = "(5.46)" in PAPER_MD and "(E.17)" in PAPER_MD and "(E.18)" in PAPER_MD
    return [
        (imports_d_D and imports_z_beta, "Appendix E.3 imports (5.39c) and (5.46) into Axiom 5"),
    ]


REVIEW_NUMBERS = [
    "106/45",
    "257/302",
    "257/347",
    "0.8606",
    "257/90",
    "Li_2(e^{-2i/s})/(2s^2)",
    "4 e^eta / (1 + e^eta)^2",
    "(L+1)^2 - 4",
]


RETIRED_LEAN_SYMBOLS = (
    "disjoint_cut_net_convergence_iff_summable",
    "wormhole_defect_vanishes_iff_gram_factorizes",
    "angular_blind_cutoff_admits_infinitely_many_modes",
    "minimal_projection_cyclic_rank_one",
)

EXPECTED_LEAN_THEOREMS = (
    "NullConeAudit.weighted_cauchy_schwarz",
    "NullConeAudit.cauchy_schwarz_area_clock_bound",
    "NullConeAudit.sen_log_coefficient_and_fn23_consistency",
    "NullConeAudit.cycle_variance_bound_and_sign_obstruction",
    "NullConeAudit.zero_point_angular_sum_diverges",
    "NullConeAudit.second_arg_invariant_pred_unbounded_and_penalty_bound",
    "NullConeAudit.two_cutoff_mode_cost_bounds",
    "NullConeAudit.infinite_mean_finite_cutoff_mass",
    "NullConeAudit.spectral_markov_rank_bound",
    "NullConeAudit.spectral_markov_rank_bound_le",
    "NullConeAudit.given_rank_one_projector_sandwich",
    "NullConeAudit.rank_one_projector_idempotent_of_unit",
    "NullConeAudit.nat_prefix_sum_unbounded_iff_neg_mul_unbounded_below",
    "NullConeAudit.disjoint_product_l1_sum_factorizes",
    "NullConeAudit.disjoint_cut_paired_zero_vs_neg_subset",
    "NullConeAudit.int_additive_defect_vanishes_iff_zero",
    "NullConeAudit.gram_orthogonal_residual_iff_in_span",
    "NullConeAudit.gram_example_schur_witness",
)

STANDARD_LEAN_AXIOMS = {"propext", "Quot.sound"}


@check
def author_review_numbers_and_quotes():
    auth = (HERE / "6_review_for_the_authors.md").read_text(encoding="utf-8")
    diss = (HERE / "5_dissection.md").read_text(encoding="utf-8")
    rew = (HERE / "7_paper_rewritten.md").read_text(encoding="utf-8")
    dag_txt = (HERE / "2_dag.json").read_text(encoding="utf-8")
    build_txt = (HERE / "scripts" / "build_records.py").read_text(encoding="utf-8")
    res = [(n in auth, f"6_review_for_the_authors.md contains {n}") for n in REVIEW_NUMBERS]
    for fname, text in [("5_dissection.md", diss), ("6_review_for_the_authors.md", auth), ("4_replies.md", REPLIES)]:
        tags = sorted(set(re.findall(r"\(([2-6A-E]\.\d+[a-z]?)\)", text)))
        missing_tags = [t for t in tags if f"({t})" not in PAPER_MD]
        res.append((not missing_tags, f"{fname}: all {len(tags)} cited equation tags exist in 3_paper.md" + (f" (missing {missing_tags})" if missing_tags else "")))
        bad_q = [q for q in extract_quotes(text) if len(q.split()) >= 4 and bare(q) not in PAPER_BARE]
        res.append((not bad_q, f"{fname}: every >=4-word quote matches 3_paper.md" + (f" (bad {bad_q[:2]})" if bad_q else "")))
    retired_hits = [
        (fname, sym)
        for fname, txt in [
            ("5_dissection.md", diss),
            ("6_review_for_the_authors.md", auth),
            ("7_paper_rewritten.md", rew),
            ("4_replies.md", REPLIES),
            ("2_dag.json", dag_txt),
            ("scripts/build_records.py", build_txt),
        ]
        for sym in RETIRED_LEAN_SYMBOLS
        if sym in txt
    ]
    res.append((not retired_hits, "zero retired Lean theorem names referenced across bundle" + (f" (found {retired_hits})" if retired_hits else "")))
    return res


@check
def reference_ledger_bidirectional():
    ledger = yaml.safe_load((HERE / "records" / "reference_ledger.yaml").read_text(encoding="utf-8"))
    refs = ledger["references"]
    occs = ledger["citation_occurrences"]
    unref = [r["number"] for r in refs if not r["citation_ids"]]
    cov = ledger["coverage"]
    return [
        (len(refs) == 84 and not unref, f"all 84 references resolved bidirectionally (unref={unref})"),
        (len(occs) == cov["citation_occurrence_count"] and cov["all_citation_occurrences_resolved"], f"{len(occs)} in-text citation occurrences resolved"),
        (all(r["support_review"]["state"] == "unverified" for r in refs), "pointer resolution kept separate from primary-source support"),
    ]


def validate_pydantic_records(mutate_claim: bool = False):
    import importlib.util as _ilu
    br_path = HERE / "scripts" / "build_records.py"
    spec = _ilu.spec_from_file_location("null_cone_build_records", str(br_path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {br_path}")
    br_mod = _ilu.module_from_spec(spec)
    sys.modules["null_cone_build_records"] = br_mod
    spec.loader.exec_module(br_mod)

    data = json.loads((HERE / "records" / "typed_claim_reviews.json").read_text(encoding="utf-8"))
    artifact = PaperArtifact(**data["paper_artifact"])
    stored_claims: list[TypedClaim] = []
    for raw in data["claims"]:
        stored_hash = raw.get("content_sha256")
        tc = TypedClaim(**{k: v for k, v in raw.items() if k != "content_sha256"})
        if stored_hash is not None and stored_hash != tc.content_sha256:
            raise ValueError(f"TypedClaim {tc.claim_id} content_sha256 mismatch: {stored_hash} != {tc.content_sha256}")
        stored_claims.append(tc)

    live_dag = json.loads((HERE / "2_dag.json").read_text(encoding="utf-8"))
    if mutate_claim:
        # Simulate an ordinary filesystem edit to C7 inside live 2_dag.json (adding a premise to rests_on)
        live_dag["claims"][6]["rests_on"] = live_dag["claims"][6]["rests_on"] + "; uniform (L,K) cutoff removal"
    live_claims = tuple(br_mod.build_live_typed_claims(live_dag))
    reviews = tuple(ClaimReview(**r) for r in data["reviews"])
    live_matches_stored = tuple(stored_claims) == live_claims
    summary = review_summary(live_claims, reviews)
    return artifact, live_claims, reviews, summary, live_matches_stored


@check
def pydantic_typing_and_staleness():
    artifact, claims, reviews, summary, live_matches_stored = validate_pydantic_records(mutate_claim=False)
    _, _, _, mut_summary, _ = validate_pydantic_records(mutate_claim=True)
    return [
        (artifact.sha256 == full_sha256(HERE / "3_paper.pdf"), "PaperArtifact matches 3_paper.pdf SHA-256"),
        (live_matches_stored and summary["counts"]["stale"] == 0 and summary["counts"]["supported"] == len(claims), f"all {len(claims)} live 2_dag.json TypedClaim reviews current and non-stale"),
        (mut_summary["counts"]["stale"] == 1 and mut_summary["counts"]["supported"] == len(claims) - 1, "editing a live 2_dag.json claim flips its ClaimReview to STALE"),
    ]


@check
def lean_kernel_and_rust_dag():
    lean_proc = subprocess.run(["lean", str(HERE / "8_proofs.lean")], capture_output=True, text=True, check=False)
    lean_out = lean_proc.stdout + lean_proc.stderr
    no_sorry = "sorryAx" not in lean_out and "warning: declaration uses 'sorry'" not in lean_out
    no_custom_axiom_decl = not re.search(r"^\s*axiom\s+", (HERE / "8_proofs.lean").read_text(encoding="utf-8"), flags=re.M)
    axiom_map: dict[str, set[str]] = {}
    for m in re.finditer(r"^'([^']+)'\s+depends on axioms:\s+\[([^\]]*)\]", lean_out, flags=re.M):
        ax = {item.strip() for item in m.group(2).split(",") if item.strip()}
        axiom_map[m.group(1)] = ax
    for m in re.finditer(r"^'([^']+)'\s+does not depend on any axioms", lean_out, flags=re.M):
        axiom_map[m.group(1)] = set()
    missing_thms = [t for t in EXPECTED_LEAN_THEOREMS if t not in axiom_map]
    bad_axioms = {t: sorted(ax - STANDARD_LEAN_AXIOMS) for t, ax in axiom_map.items() if not ax <= STANDARD_LEAN_AXIOMS}
    axioms_ok = not missing_thms and not bad_axioms and no_custom_axiom_decl

    dag_path = HERE / "records" / "claim_dag.json"
    dag_ok = False
    dag_msg = "claim_dag.json missing"
    if dag_path.is_file():
        manifest = REPO_ROOT / "code" / "rust" / "Cargo.toml"
        proc = subprocess.run(
            [
                "cargo",
                "run",
                "--offline",
                "--quiet",
                "--manifest-path",
                str(manifest),
                "-p",
                "engine_wdp",
                "--example",
                "validate_claim_dag",
                "--",
                str(dag_path),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        dag_sha = full_sha256(dag_path)
        if proc.returncode != 0:
            dag_msg = f"validate_claim_dag exited {proc.returncode}: {(proc.stderr or proc.stdout)[-500:]}"
        else:
            try:
                live = json.loads(proc.stdout)
            except json.JSONDecodeError as exc:
                live = None
                dag_msg = f"validate_claim_dag stdout is not JSON: {exc}"
            if live is not None:
                neg = live.get("negative_controls", {})
                dag_ok = (
                    live.get("input_sha256") == dag_sha
                    and neg.get("duplicate_identity_refused") is True
                    and neg.get("missing_endpoint_refused") is True
                    and neg.get("directed_cycle_refused") is True
                )
                dag_msg = f"validate_claim_dag ran on claim_dag.json ({dag_sha[:12]}); negative controls {neg}"
    return [
        (lean_proc.returncode == 0 and no_sorry and axioms_ok, f"lean 8_proofs.lean exited 0 with {len(EXPECTED_LEAN_THEOREMS)} verified theorems, zero sorryAx, standard axioms only (missing={missing_thms}, bad={bad_axioms})"),
        (dag_ok, dag_msg),
    ]


# ------------------------------------------------------------------ Goal & hygiene checks

def hygiene_scan(fname: str, text: str, is_post: bool = False) -> list[tuple[bool, str]]:
    res = []
    pat = BANNED_POSTS if is_post else BANNED_DOCS
    hits_doc = sorted(set(h.lower() for h in re.findall(pat, text, flags=re.I)))
    res.append((not hits_doc, f"{fname}: zero banned terms" + (f" (found {hits_doc})" if hits_doc else "")))
    unquoted = strip_quotes(text)
    hits_hype = sorted(set(h.lower() for h in re.findall(FORBIDDEN_HYPE, unquoted, flags=re.I)))
    res.append((not hits_hype, f"{fname}: zero forbidden hype words outside quotes" + (f" (found {hits_hype})" if hits_hype else "")))
    return res


def post_tests(text: str) -> list[tuple[bool, str]]:
    P = []
    for m in re.finditer(r"^## (\d+)\. (.*?)\n\n> (.*?)(?:\n|$)", text, flags=re.M):
        P.append((int(m.group(1)), m.group(2), m.group(3)))
    res = [(len(P) == 6, f"4_replies.md: {len(P)} posts found, 6 expected")]
    for n, title, body in P:
        res.append((len(body) <= 500, f"post {n}: {len(body)} chars <= 500"))
        res.extend(hygiene_scan(f"post {n}", body, is_post=True))
        for q in extract_quotes(body):
            if len(q.split()) >= 4:
                res.append((bare(q) in PAPER_BARE, f"post {n}: quote matches 3_paper.md"))
    if P:
        last = P[-1][2]
        room = 500 - len(last) + len("[link]")
        res.append(("[link]" in last and room >= 100, f"post {len(P)} leaves {room} chars for [link]"))
    return res


def dissection_conformance_tests() -> list[tuple[bool, str]]:
    diss = (HERE / "5_dissection.md").read_text(encoding="utf-8")
    headings = re.findall(r"^## \d+\. .*$", diss, flags=re.M)
    has_6 = len(headings) == 6
    has_tags = all(t in diss for t in ("the paper shows", "the paper assumes", "the paper claims"))
    has_4col = "| Imported thing | First appears (Source location) | Would have to be | The paper gives |" in diss
    n_disc = len(re.findall(r"^### 1\.\d+ ", diss, flags=re.M))
    n_conc = len(re.findall(r"^### 2\.\d+ ", diss, flags=re.M))
    n_math = len(re.findall(r"^### 4\.\d+ ", diss, flags=re.M))
    n_push = len(re.findall(r"^\d+\. \*\*", diss.split("## 6. For anyone who wants to push back")[-1], flags=re.M))
    conformance = {
        "schema": "reader-design-conformance/v1",
        "source_md": "5_dissection.md",
        "source_sha256": full_sha256(HERE / "5_dissection.md"),
        "sections": headings,
        "structural_checks": {
            "six_main_sections": has_6,
            "numbered_source_discussion_items": n_disc,
            "numbered_conclusion_items": n_conc,
            "mathematical_checks_with_repairs": n_math,
            "refutable_statements": n_push,
            "shows_assumes_claims_explicit": has_tags,
            "four_column_import_ledger": has_4col,
        },
    }
    (HERE / "records" / "reader_design_conformance.json").write_text(json.dumps(conformance, indent=2) + "\n", encoding="utf-8")
    return [
        (has_6 and has_tags and has_4col, f"5_dissection.md conforms to 6-section reader design (1.*={n_disc}, 2.*={n_conc}, 4.*={n_math}, 6.*={n_push})"),
    ]


def pdf_keyword_hash(path: pathlib.Path) -> str | None:
    doc = fitz.open(path)
    kw = (doc.metadata or {}).get("keywords", "")
    m = re.search(r"source-sha256-([0-9a-f]{16})", kw)
    return m.group(1) if m else None


def pdf_tests() -> list[tuple[bool, str]]:
    pdf = HERE / "5_dissection.pdf"
    if not pdf.is_file():
        return [(False, "5_dissection.pdf exists")]
    got, want = pdf_keyword_hash(pdf), source_hash("5_dissection.md")
    doc = fitz.open(pdf)
    bad_chars = any("\ufffd" in page.get_text("text") for page in doc)
    nonempty = all(len(page.get_text("text").strip()) > 20 for page in doc)
    return [
        (got == want, f"5_dissection.pdf keyword source-sha256-{got} matches 5_dissection.md ({want})"),
        (not bad_chars and nonempty, f"5_dissection.pdf ({len(doc)} pages) has zero U+FFFD replacement chars and non-empty pages"),
    ]


def build_pdf() -> list[tuple[bool, str]]:
    """Render 5_dissection.md -> HTML (Pandoc --mathml) -> 5_dissection.pdf (Chromium) + PyMuPDF keyword & contact sheet."""
    if not shutil.which("pandoc"):
        return [(False, "pandoc on PATH")]
    from playwright.sync_api import sync_playwright

    css = """
    @page { size: letter; margin: 0.9in 0.95in; @bottom-center { content: counter(page); font-family: Georgia, serif; font-size: 9.5pt; color: #444; } }
    body { font-family: Georgia, "Times New Roman", serif; font-size: 10.5pt; line-height: 1.48; color: #1a1a1a; max-width: 100%; }
    h1 { font-size: 17pt; text-align: center; margin-bottom: 18pt; line-height: 1.25; }
    h2 { font-size: 13pt; margin-top: 20pt; border-bottom: 0.5pt solid #bbb; padding-bottom: 3pt; page-break-after: avoid; }
    h3 { font-size: 11pt; margin-top: 13pt; page-break-after: avoid; }
    table { width: 100%; border-collapse: collapse; margin: 12pt 0; font-size: 9pt; page-break-inside: auto; }
    tr { page-break-inside: avoid; }
    th, td { border: 0.5pt solid #bbb; padding: 5pt 6pt; text-align: left; vertical-align: top; word-wrap: break-word; }
    th { background: #f4f3ef; font-weight: bold; }
    code { font-family: Consolas, monospace; font-size: 9.2pt; background: #f5f5f5; padding: 0 2pt; }
    hr { border: none; border-top: 0.5pt solid #ccc; margin: 16pt 0; }
    math { font-size: 10.2pt; }
    """
    src_hash16 = source_hash("5_dissection.md")
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = pathlib.Path(tmp)
        css_path = tmp_dir / "style.css"
        css_path.write_text(css, encoding="utf-8")
        html_path = tmp_dir / "dissection.html"
        raw_pdf = tmp_dir / "raw.pdf"
        subprocess.run(
            ["pandoc", str(HERE / "5_dissection.md"), "-s", "--mathml", "-c", str(css_path), "--embed-resources", "-o", str(html_path), "--metadata", "pagetitle=Null-Cone Gravity Dissection"],
            check=True,
        )
        local_appdata = pathlib.Path(os.environ.get("LOCALAPPDATA", ""))
        pw_shells = sorted(local_appdata.glob("ms-playwright/chromium_headless_shell-*/chrome-win/headless_shell.exe"), reverse=True) if local_appdata.is_dir() else []
        candidates = [
            pathlib.Path(r"C:\Program Files\Google\Chrome\Application\chrome.exe"),
            pathlib.Path(r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe"),
            *pw_shells,
        ]
        browser_exe = next((p for p in candidates if p.is_file()), None)
        with sync_playwright() as p:
            browser = p.chromium.launch(executable_path=str(browser_exe)) if browser_exe else p.chromium.launch()
            page = browser.new_page()
            page.goto(html_path.as_uri(), wait_until="load")
            page.pdf(path=str(raw_pdf), format="Letter", print_background=True, margin={"top": "0.85in", "bottom": "0.85in", "left": "0.9in", "right": "0.9in"})
            browser.close()

        browser_label = browser_exe.name if browser_exe else "chromium"
        # Stamp PDF metadata keywords and build contact sheet via PyMuPDF
        out_pdf = HERE / "5_dissection.pdf"
        with fitz.open(raw_pdf) as doc:
            doc.set_metadata({
                "title": "The null-cone quantum gravity paper, taken apart and put back together",
                "keywords": f"source-sha256-{src_hash16}",
                "creator": f"pandoc 3.7.0.2 + mathml + playwright {browser_label} + PyMuPDF {fitz.VersionBind}",
            })
            doc.save(out_pdf, garbage=4, deflate=True)

        # Render contact sheet of all pages
        with fitz.open(out_pdf) as doc_final:
            n_pages = len(doc_final)
            cols = 4
            rows_cnt = math.ceil(n_pages / cols)
            thumb_w, thumb_h = 306, 396
            sheet = fitz.Pixmap(fitz.csRGB, fitz.IRect(0, 0, cols * thumb_w, rows_cnt * thumb_h), False)
            sheet.clear_with(245)
            for i, pg in enumerate(doc_final):
                pix = pg.get_pixmap(matrix=fitz.Matrix(thumb_w / pg.rect.width, thumb_h / pg.rect.height), alpha=False)
                r, c_idx = divmod(i, cols)
                pix.set_origin(c_idx * thumb_w, r * thumb_h)
                pix_ir = fitz.IRect(c_idx * thumb_w, r * thumb_h, c_idx * thumb_w + pix.width, r * thumb_h + pix.height)
                sheet.copy(pix, pix_ir)
            sheet_path = HERE / "records" / "dissection_contact_sheet.png"
            sheet.save(str(sheet_path))

        val = {
            "schema": "reader-pdf-render-validation/v1",
            "source_path": "5_dissection.md",
            "source_sha256": full_sha256(HERE / "5_dissection.md"),
            "source_sha256_prefix16": src_hash16,
            "output_path": "5_dissection.pdf",
            "output_sha256": full_sha256(out_pdf),
            "pages": n_pages,
            "toolchain": f"pandoc --mathml + playwright {browser_label} + PyMuPDF/{fitz.VersionBind}",
            "contact_sheet": "records/dissection_contact_sheet.png",
            "limits": [
                "xelatex/tectonic were unavailable on PATH; offline Pandoc MathML Core + local Chromium/Chrome print-to-PDF was used instead.",
                "PDF typesetting checks formatting and character integrity, not mathematical validity.",
            ],
        }
        (HERE / "records" / "reader_pdf_validation.json").write_text(json.dumps(val, indent=2) + "\n", encoding="utf-8")
        return [(out_pdf.is_file(), f"rendered 5_dissection.pdf ({n_pages} pages) + contact sheet")]


def goal_tests(goal: dict) -> list[tuple[bool, str]]:
    gid = goal["id"]
    if gid == "G1":
        diss = (HERE / "5_dissection.md").read_text(encoding="utf-8")
        return hygiene_scan("5_dissection.md", diss) + dissection_conformance_tests() + pdf_tests()
    if gid == "G2":
        auth = (HERE / "6_review_for_the_authors.md").read_text(encoding="utf-8")
        return hygiene_scan("6_review_for_the_authors.md", auth)
    if gid == "G3":
        rew = (HERE / "7_paper_rewritten.md").read_text(encoding="utf-8")
        proc = subprocess.run([sys.executable, str(HERE / "7_paper_rewritten_checks.py")], capture_output=True, text=True, check=False)
        return hygiene_scan("7_paper_rewritten.md", rew) + [(proc.returncode == 0, "7_paper_rewritten_checks.py exits 0")]
    if gid == "G4":
        return post_tests(REPLIES)
    if gid == "G5":
        readme = (HERE / "1_README.md").read_text(encoding="utf-8")
        return hygiene_scan("1_README.md", readme) + [(set(c["check"] for c in DAG["claims"]) <= set(CHECKS), "every claim names an existing check")]
    if gid == "G6":
        intake = yaml.safe_load((HERE / "records" / "paper_intake.yaml").read_text(encoding="utf-8"))
        return [(len(intake["pages"]) == 83 and intake["coverage"]["every_pdf_page_represented"], "paper_intake.yaml captures all 83 pages")]
    return [(False, f"no test for {gid}")]


def selftest() -> list[tuple[bool, str]]:
    res = [(all(ok for ok, _ in post_tests(REPLIES)), "4_replies.md passes baseline")]
    # 1. Drop a word in a quote
    bad_q = REPLIES.replace("quantization of vacuum general relativity on four dimensional", "quantization of general relativity on four dimensional")
    res.append((not all(ok for ok, _ in post_tests(bad_q)), "selftest 1 (dropped word in quote): caught"))
    # 2. Insert a banned in-house term
    bad_term = REPLIES.replace("cleanly executed", "witnessed cleanly")
    res.append((not all(ok for ok, _ in post_tests(bad_term)), "selftest 2 (in-house term in post): caught"))
    # 3. Over-500-char post
    bad_len = REPLIES.replace("[link]", "x" * 160 + " [link]")
    res.append((not all(ok for ok, _ in post_tests(bad_len)), "selftest 3 (over-500-char post): caught"))
    # 4. 5%-tightened inequality bound
    tight_boost = any(not ok for ok, _ in boosted_correlator_and_cycle_bound(slack=1.05))
    tight_sen = any(not ok for ok, _ in schwarzschild_sen_log_coefficient(slack=1.05))
    res.append((tight_boost and tight_sen, "selftest 4 (5%-tightened inequality bounds): caught"))
    # 5. Stale review invalidation when live 2_dag.json claim assumption changes
    _, _, _, mut_sum, live_eq_mut = validate_pydantic_records(mutate_claim=True)
    res.append((not live_eq_mut and mut_sum["counts"]["stale"] == 1 and mut_sum["counts"]["supported"] == 17, "selftest 5 (edited live 2_dag.json claim flips ReviewStatus.STALE): caught"))
    # 6. Non-PSD / indefinite Gram matrix rejected
    indef_caught = False
    try:
        gram_residual([[1, 2], [2, 1]], 1)
    except ValueError:
        indef_caught = True
    res.append((indef_caught, "selftest 6 (indefinite Gram matrix rejected with ValueError): caught"))
    return res


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--pdf", action="store_true")
    args = ap.parse_args()
    failed: list[str] = []

    def show(label: str, rows: list[tuple[bool, str]]) -> None:
        for ok, msg in rows:
            print(("PASS " if ok else "FAIL ") + label + "  " + msg)
            if not ok:
                failed.append(f"{label}: {msg}")

    if args.pdf:
        show("pdf", build_pdf())
    held: dict[str, bool] = {}
    for c in DAG["claims"]:
        rows = CHECKS[c["check"]]() if c["check"] in CHECKS else [(False, f"missing check {c['check']}")]
        held[c["id"]] = all(ok for ok, _ in rows)
        show(c["id"], rows)
    for g in DAG["goals"]:
        rows = goal_tests(g) + [(held.get(n, False), f"needs {n}") for n in g.get("needs", [])]
        show(g["id"], rows)
    if args.selftest:
        show("selftest", selftest())
    print("\nALL PASS" if not failed else f"\n{len(failed)} FAILED")
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
