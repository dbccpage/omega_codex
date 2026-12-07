"""Permanent verification tests for band-003 manuscript additions (M1–M3).

Covers:
- Part A (070 Edit 1 / PO-005): symbolic Taylor expansion, axis vanishing,
  50-digit off-diagonal path replay, and 120x120 uniform grid supremum.
- Part B (070 Edit 2 / PO-017): exact rational Q-matrix homotopy witness
  (Phi_ret(eps) = 2 for d_S = 0, Phi_ret(eps) = 0 for d_S = 1).
- Part C (080 Edit 3 / PO-004): first-fit greedy edge coloring on P_6 (standard
  order vs all 120 permutations), K_{1,5}, and partial active set {(0,1),(3,4)}.
- Part D (130 Edit 4 / PO-022/023): stop-bit fiber collisions module checks.
- Part E (Editorial & governance gates): on-disk additions, Claim Hygiene,
  Terms vocabulary discipline, AuthorityEffect: None., and relative links.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import itertools
import math
import re
import sys
from fractions import Fraction
from pathlib import Path
from types import ModuleType

import mpmath as mp
import pytest
import sympy as sp


BAND_ROOT = Path(__file__).resolve().parents[1]

PO070_DIR = BAND_ROOT / "070_higher_cell_cochain_projection_and_retraction_dynamics"
PO080_DIR = BAND_ROOT / "080_certified_adaptive_quantum_dynamics"
PO130_DIR = BAND_ROOT / "130_stop_bit_fiber_collisions"

PO070_MD = PO070_DIR / "higher_cell_cochain_projection_and_retraction_dynamics.md"
PO070_LOG = PO070_DIR / "higher_cell_cochain_projection_and_retraction_dynamics_change_log.md"
PO080_MD = PO080_DIR / "certified_adaptive_quantum_dynamics.md"
PO080_LOG = PO080_DIR / "033_certified_adaptive_quantum_dynamics_change_log.md"
PO130_README = PO130_DIR / "README.md"
PO130_MD = PO130_DIR / "stop_bit_fiber_collisions.md"
PO130_CODE = PO130_DIR / "code" / "stop_bit_machines.py"
BAND_README = BAND_ROOT / "README.md"

CLAIM_HYGIENE_FORBIDDEN_WORDS: tuple[str, ...] = (
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
)

TERMS_FORBIDDEN_WORDS: tuple[str, ...] = (
    "admission",
    "admitted",
    "presupposition",
    "known condition",
    "certainty",
    "knowledge",
    "axiom",
    "axioms",
    "first principles",
    "transcendental",
)


def _load_stop_bit_machines() -> ModuleType:
    module_name = "band003_po130_stop_bit_machines_e2e"
    if module_name in sys.modules:
        return sys.modules[module_name]
    spec = importlib.util.spec_from_file_location(module_name, PO130_CODE)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


# ---------------------------------------------------------------------------
# Part A: 070 Edit 1 (PO-005 off-diagonal semigroup-defect replay)
# ---------------------------------------------------------------------------


def test_part_a_symbolic_expansion_and_axis_vanishing() -> None:
    t, s, eps = sp.symbols("t s eps", real=True)
    q = lambda u: sp.cos(u) + sp.sin(u)
    w = q(s) * sp.cos(t) + q(s) ** 2 * sp.sin(t)
    m1 = q(t + s) - w
    m2 = q(t + s) ** 2 - w**2

    # Identical axis vanishing.
    assert sp.simplify(m1.subs(t, 0)) == 0
    assert sp.simplify(m1.subs(s, 0)) == 0
    assert sp.simplify(m2.subs(t, 0)) == 0
    assert sp.simplify(m2.subs(s, 0)) == 0

    # Multivariate Taylor expansion up to total degree 4 via scaling parameter eps.
    s1 = sp.expand(sp.series(m1.subs({t: eps * t, s: eps * s}), eps, 0, 5).removeO())
    s2 = sp.expand(sp.series(m2.subs({t: eps * t, s: eps * s}), eps, 0, 5).removeO())

    p1 = sp.Poly(s1, eps)
    p2 = sp.Poly(s2, eps)

    assert p1.nth(0) == 0 and p1.nth(1) == 0
    assert p2.nth(0) == 0 and p2.nth(1) == 0

    assert sp.expand(p1.nth(2) - (-3 * t * s)) == 0
    assert sp.expand(p1.nth(3) - (-sp.Rational(1, 2) * t * s**2)) == 0
    assert sp.expand(p1.nth(4) - (sp.Rational(1, 2) * t**3 * s + sp.Rational(3, 2) * t * s**3)) == 0

    assert sp.expand(p2.nth(2) - (-6 * t * s)) == 0
    assert sp.expand(p2.nth(3) - (-6 * t**2 * s - 7 * t * s**2)) == 0
    assert sp.expand(p2.nth(4) - (4 * t**3 * s - 4 * t**2 * s**2 + 5 * t * s**3)) == 0


def _defect_mp(t: mp.mpf, s: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    q_u = lambda u: mp.cos(u) + mp.sin(u)
    q_s = q_u(s)
    q_ts = q_u(t + s)
    w = q_s * mp.cos(t) + (q_s**2) * mp.sin(t)
    return q_ts - w, (q_ts**2) - (w**2)


def test_part_a_fifty_digit_off_diagonal_paths_and_example_point() -> None:
    with mp.workdps(60):
        paths = [
            ("s=t^2", lambda p: (p, p**2)),
            ("s=sqrt(t)", lambda p: (p, mp.sqrt(p))),
            ("s=2t", lambda p: (p, 2 * p)),
            ("t=s^2", lambda p: (p**2, p)),
            ("s=10t", lambda p: (p, 10 * p)),
            ("s=7t/3", lambda p: (p, mp.mpf(7) * p / 3)),
        ]
        for label, param_fn in paths:
            errs = []
            for step in (mp.mpf("1e-2"), mp.mpf("1e-4"), mp.mpf("1e-6"), mp.mpf("1e-10")):
                t, s = param_fn(step)
                m1, m2 = _defect_mp(t, s)
                q1, q2 = m1 / (t * s), m2 / (t * s)
                pred1 = -3 - s / 2
                pred2 = -6 - 6 * t - 7 * s
                rem1 = abs(q1 - pred1)
                rem2 = abs(q2 - pred2)
                scale = t**2 + s**2
                assert rem1 <= 5 * scale, f"{label}: unexpected 4th-order remainder in coord 1"
                assert rem2 <= 15 * scale, f"{label}: unexpected 4th-order remainder in coord 2"
                err = max(abs(q1 + 3), abs(q2 + 6))
                assert err <= 10 * max(t, s), f"{label}: deviation exceeded O(t+s) bound"
                errs.append(err)
            assert errs[3] < errs[2] < errs[1] < errs[0], f"{label}: non-monotone convergence"
            assert errs[3] < mp.mpf("1e-4"), f"{label}: did not converge toward (-3, -6)"

        # Specific example reported in 070 §6: t = 1e-5, s = sqrt(t).
        t0 = mp.mpf("1e-5")
        s0 = mp.sqrt(t0)
        m1, m2 = _defect_mp(t0, s0)
        q1, q2 = m1 / (t0 * s0), m2 / (t0 * s0)
        assert abs(q1 - mp.mpf("-3.0015661")) < mp.mpf("5e-8")
        assert abs(q2 - mp.mpf("-6.0221459")) < mp.mpf("5e-8")

        p3_1 = -3 - s0 / 2
        p3_2 = -6 - 6 * t0 - 7 * s0
        assert abs(p3_1 - mp.mpf("-3.0015811")) < mp.mpf("5e-8")
        assert abs(p3_2 - mp.mpf("-6.0221959")) < mp.mpf("5e-8")

        p4_1 = p3_1 + (t0**2) / 2 + mp.mpf(3) * (s0**2) / 2
        p4_2 = p3_2 + 4 * (t0**2) - 4 * t0 * s0 + 5 * (s0**2)
        assert abs(p4_1 - mp.mpf("-3.0015661")) < mp.mpf("5e-8")
        assert abs(p4_2 - mp.mpf("-6.0221461")) < mp.mpf("5e-8")


def test_part_a_uniform_120x120_grid_supremum() -> None:
    with mp.workdps(35):
        h = mp.mpf("0.01") / 120
        coords = [k * h for k in range(1, 121)]
        q_vals = [mp.cos(u) + mp.sin(u) for u in coords]
        cos_vals = [mp.cos(u) for u in coords]
        sin_vals = [mp.sin(u) for u in coords]

        max_ratio = mp.mpf(0)
        argmax_idx = (0, 0)
        for i, (t, ct, st) in enumerate(zip(coords, cos_vals, sin_vals), start=1):
            for j, (s, qs) in enumerate(zip(coords, q_vals), start=1):
                q_ts = mp.cos(t + s) + mp.sin(t + s)
                w = qs * ct + (qs**2) * st
                m1 = q_ts - w
                m2 = (q_ts**2) - (w**2)
                ts = t * s
                num = max(abs(m1 + 3 * ts), abs(m2 + 6 * ts))
                ratio = num / (ts * (t + s))
                if ratio > max_ratio:
                    max_ratio = ratio
                    argmax_idx = (i, j)

        assert argmax_idx == (1, 48)  # t = 0.01/120, s = 48*0.01/120 = 0.004
        assert abs(max_ratio - mp.mpf("6.960246675")) < mp.mpf("1e-8")
        assert max_ratio < 7


# ---------------------------------------------------------------------------
# Part B: 070 Edit 2 (PO-017 rational matrix homotopy witness)
# ---------------------------------------------------------------------------


def _mat_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    rows, inner, cols = len(a), len(a[0]), len(b[0])
    assert len(b) == inner
    return [
        [sum(a[r][k] * b[k][c] for k in range(inner)) for c in range(cols)]
        for r in range(rows)
    ]


def _mat_sub(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[x - y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def _mat_l1(a: list[list[Fraction]]) -> Fraction:
    return sum((abs(x) for row in a for x in row), Fraction(0))


def test_part_b_rational_homotopy_witness() -> None:
    i0 = [[Fraction(1)], [Fraction(0)]]  # D^0 -> C^0
    r0 = [[Fraction(1), Fraction(0)]]    # C^0 -> D^0
    id_d0 = [[Fraction(1)]]
    id_c0 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    id_c1 = [[Fraction(1)]]

    assert _mat_mul(r0, i0) == id_d0
    ir0 = _mat_mul(i0, r0)
    assert _mat_mul(ir0, ir0) == ir0

    eps0 = _mat_sub(id_c0, ir0)
    eps1 = id_c1
    assert eps0 == [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]]

    for d_s in (0, 1):
        d01 = [[Fraction(0), Fraction(d_s)]]  # C^0 -> C^1
        # Chain map / commutator [d, eps] = 0: d01 * eps0 == eps1 * d01
        assert _mat_mul(d01, eps0) == _mat_mul(eps1, d01)

        if d_s == 0:
            # For every rational degree-(-1) homotopy h: C^1 -> C^0, dh + hd = 0.
            sample_vals = (Fraction(-3, 2), Fraction(0), Fraction(1), Fraction(5, 7))
            for a, b in itertools.product(sample_vals, repeat=2):
                h10 = [[a], [b]]
                dh_plus_hd_0 = _mat_mul(h10, d01)
                dh_plus_hd_1 = _mat_mul(d01, h10)
                assert dh_plus_hd_0 == [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
                assert dh_plus_hd_1 == [[Fraction(0)]]
                defect = _mat_l1(_mat_sub(eps0, dh_plus_hd_0)) + _mat_l1(_mat_sub(eps1, dh_plus_hd_1))
                assert defect == Fraction(2)
        else:
            # d_S = 1: h(s_1) = s_0 gives dh + hd = eps and Phi_ret(eps) = 0.
            h10 = [[Fraction(0)], [Fraction(1)]]
            dh_plus_hd_0 = _mat_mul(h10, d01)
            dh_plus_hd_1 = _mat_mul(d01, h10)
            assert dh_plus_hd_0 == eps0
            assert dh_plus_hd_1 == eps1
            defect = _mat_l1(_mat_sub(eps0, dh_plus_hd_0)) + _mat_l1(_mat_sub(eps1, dh_plus_hd_1))
            assert defect == Fraction(0)

            # Negative control: perturbed homotopy gives nonzero defect.
            bad_h = [[Fraction(1)], [Fraction(1)]]
            bad_defect = _mat_l1(_mat_sub(eps0, _mat_mul(bad_h, d01))) + _mat_l1(
                _mat_sub(eps1, _mat_mul(d01, bad_h))
            )
            assert bad_defect > Fraction(0)


# ---------------------------------------------------------------------------
# Part C: 080 Edit 3 (PO-004 Lemma 5.1 first-fit greedy matching fixtures)
# ---------------------------------------------------------------------------


Edge = tuple[int, int]


def _first_fit_edge_coloring(edges: list[Edge], max_colors: int) -> list[set[Edge]]:
    used_at_vertex: dict[int, set[int]] = {}
    classes: dict[int, set[Edge]] = {}
    for u, v in edges:
        forbidden = used_at_vertex.get(u, set()) | used_at_vertex.get(v, set())
        color = 0
        while color in forbidden:
            color += 1
        assert color < max_colors, f"exceeded budget {max_colors}"
        used_at_vertex.setdefault(u, set()).add(color)
        used_at_vertex.setdefault(v, set()).add(color)
        classes.setdefault(color, set()).add((u, v))
    return [classes[c] for c in sorted(classes)]


def _is_vertex_disjoint(matching: set[Edge]) -> bool:
    seen: set[int] = set()
    for u, v in matching:
        if u in seen or v in seen or u == v:
            return False
        seen.add(u)
        seen.add(v)
    return True


def test_part_c_p6_standard_order_color_classes() -> None:
    p6_edges: list[Edge] = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
    delta = 2
    classes = _first_fit_edge_coloring(p6_edges, max_colors=2 * delta - 1)
    assert classes == [{(0, 1), (2, 3), (4, 5)}, {(1, 2), (3, 4)}]
    largest = max(classes, key=len)
    assert largest == {(0, 1), (2, 3), (4, 5)}
    assert len(largest) == 3 >= math.ceil(len(p6_edges) / (2 * delta - 1)) == 2


def test_part_c_p6_all_120_permutations_bounds() -> None:
    p6_edges: list[Edge] = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
    active_set = set(p6_edges)
    delta = 2
    max_colors = 2 * delta - 1  # 3

    perms = list(itertools.permutations(p6_edges))
    assert len(perms) == 120
    for perm in perms:
        classes = _first_fit_edge_coloring(list(perm), max_colors=max_colors)
        assert len(classes) <= max_colors
        for cls in classes:
            assert cls <= active_set
            assert _is_vertex_disjoint(cls)
        largest = max(classes, key=len)
        assert (2 * delta - 1) * len(largest) >= len(active_set)


def test_part_c_star_k15_and_partial_active_set() -> None:
    k15_edges: list[Edge] = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]
    delta_star = 5
    classes_std = _first_fit_edge_coloring(k15_edges, max_colors=2 * delta_star - 1)
    assert len(classes_std) == 5
    largest_std = max(classes_std, key=len)
    assert largest_std == {(0, 1)}
    assert len(largest_std) == math.ceil(5 / 9) == 1

    for perm in itertools.permutations(k15_edges):
        classes = _first_fit_edge_coloring(list(perm), max_colors=2 * delta_star - 1)
        assert len(classes) <= 9
        for cls in classes:
            assert cls <= set(k15_edges)
            assert _is_vertex_disjoint(cls)
        largest = max(classes, key=len)
        assert len(largest) == 1
        assert (2 * delta_star - 1) * len(largest) >= len(k15_edges)

    partial_edges: list[Edge] = [(0, 1), (3, 4)]
    for perm in itertools.permutations(partial_edges):
        classes = _first_fit_edge_coloring(list(perm), max_colors=3)
        largest = max(classes, key=len)
        assert largest == {(0, 1), (3, 4)}
        assert _is_vertex_disjoint(largest)
        assert largest <= set(partial_edges)
        assert 3 * len(largest) >= len(partial_edges)


# ---------------------------------------------------------------------------
# Part D: 130 Edit 4 (PO-022 / PO-023 stop-bit machines integration)
# ---------------------------------------------------------------------------


def test_part_d_stop_bit_machines_integration() -> None:
    sbm = _load_stop_bit_machines()
    stopped, non_stopping = sbm.verify_all_collisions(depth=64)
    assert stopped.is_collision and stopped.shared_stop_bit == 1
    assert non_stopping.is_collision and non_stopping.shared_stop_bit == 0

    cycle_bz = sbm.detect_cycle(sbm.B_Z, max_steps=64)
    assert cycle_bz is not None and cycle_bz.period == 2 and cycle_bz.reachable_configurations == 2
    assert sbm.verify_state_trace_indistinguishable(sbm.B_P, sbm.B_SILENT, depth=64)

    stop_map = {m.name: sbm.stopping_observation(m, depth=64) for m in sbm.PRIMARY_MACHINES}
    assert sbm.is_sufficient_report(stop_map) is False
    disp_map = {m.name: sbm.disposition_of(m) for m in sbm.PRIMARY_MACHINES}
    assert sbm.is_sufficient_report(disp_map) is True


# ---------------------------------------------------------------------------
# Part E: On-disk presence, Claim Hygiene, Terms, AuthorityEffect, and Links
# ---------------------------------------------------------------------------


def _extract_070_edited_region(text: str) -> str:
    start = text.index("The projection-memory source states a two-time expansion")
    end = text.index("## 7. A local protocol scaffold with declared evidence")
    return text[start:end]


def _extract_080_edited_region(text: str) -> str:
    start = text.index("The extensive-correlation source asks what may be summed over disjoint edges.")
    end = text.index("## 4. Adaptive numerical prototype (PO033-C4)")
    return text[start:end]


def _extract_latest_changelog_section(text: str) -> str:
    start = text.index("## 2026-12-07:")
    end = text.index("## 2026-10-11:", start)
    return text[start:end]


def _assert_no_forbidden_words(text: str, words: tuple[str, ...], label: str) -> None:
    pattern = re.compile(r"\b(" + "|".join(re.escape(w) for w in words) + r")\b", re.IGNORECASE)
    hits: list[str] = []
    for lineno, line in enumerate(text.splitlines(), start=1):
        for match in pattern.finditer(line):
            hits.append(f"{label}:{lineno} matched {match.group(1)!r} in {line.strip()[:90]!r}")
    assert not hits, "Forbidden terminology detected:\n" + "\n".join(hits)


def test_part_e_forbidden_word_scanner_catches_single_line_authority_paragraphs() -> None:
    hygiene_line = "This finite check proves the theorem. AuthorityEffect: None."
    with pytest.raises(AssertionError, match="proves"):
        _assert_no_forbidden_words(hygiene_line, CLAIM_HYGIENE_FORBIDDEN_WORDS, "synthetic-hygiene")

    terms_line = "Assume this axiom holds globally. AuthorityEffect: None."
    with pytest.raises(AssertionError, match="axiom"):
        _assert_no_forbidden_words(terms_line, TERMS_FORBIDDEN_WORDS, "synthetic-terms")


def test_part_e_manuscript_additions_present_and_governed() -> None:
    for path in (PO070_MD, PO070_LOG, PO080_MD, PO080_LOG, PO130_README, PO130_MD, PO130_CODE, BAND_README):
        assert path.is_file(), f"Missing expected deliverable: {path}"

    text_070 = PO070_MD.read_text(encoding="utf-8")
    region_070 = _extract_070_edited_region(text_070)
    assert r"q_{t+s}-w=-3ts-\tfrac12\,ts^2+O(4)" in region_070
    assert "6.96" in region_070
    assert r"\Phi_{\mathrm{ret}}(\varepsilon)=2" in region_070
    assert r"\Phi_{\mathrm{ret}}(\varepsilon)=0" in region_070
    assert region_070.count("AuthorityEffect: None.") >= 2

    text_080 = PO080_MD.read_text(encoding="utf-8")
    region_080 = _extract_080_edited_region(text_080)
    assert "first-fit edge coloring" in region_080
    assert r"\{(0,1),(2,3),(4,5)\}" in region_080
    assert r"K_{1,5}" in region_080
    assert r"K=24g^2" in region_080
    assert "AuthorityEffect: None." in region_080

    log_070 = _extract_latest_changelog_section(PO070_LOG.read_text(encoding="utf-8"))
    log_080 = _extract_latest_changelog_section(PO080_LOG.read_text(encoding="utf-8"))
    readme_130 = PO130_README.read_text(encoding="utf-8")
    doc_130 = PO130_MD.read_text(encoding="utf-8")
    band_readme = BAND_README.read_text(encoding="utf-8")

    for required_section in ("## Statement", "## Terms", "## Receipt", "## Boundary", "## Countermodel"):
        assert required_section in doc_130

    for doc_label, doc_text in (
        ("130/README.md", readme_130),
        ("130/stop_bit_fiber_collisions.md", doc_130),
        ("003/README.md", band_readme),
    ):
        assert "AuthorityEffect: None." in doc_text, f"{doc_label} missing AuthorityEffect: None."

    assert "130" in band_readme
    assert "Matching fixtures in 080" in band_readme
    assert "Off-diagonal remainder replay" in band_readme

    audited_slices = [
        ("070 §6 additions", region_070),
        ("070 changelog 2026-12-07", log_070),
        ("080 §3.4 additions", region_080),
        ("080 changelog 2026-12-07", log_080),
        ("130/README.md", readme_130),
        ("130/stop_bit_fiber_collisions.md", doc_130),
        ("003/README.md", band_readme),
    ]
    for label, slice_text in audited_slices:
        _assert_no_forbidden_words(slice_text, CLAIM_HYGIENE_FORBIDDEN_WORDS, label)
        _assert_no_forbidden_words(slice_text, TERMS_FORBIDDEN_WORDS, label)


def test_part_e_relative_markdown_links_resolve_on_disk() -> None:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    for md_file in (PO130_README, PO130_MD, BAND_README):
        text = md_file.read_text(encoding="utf-8")
        for target in link_re.findall(text):
            if target.startswith(("http://", "https://", "#")):
                continue
            rel_path = target.split("#", 1)[0]
            resolved = (md_file.parent / rel_path).resolve()
            assert resolved.exists(), f"Broken relative link {target!r} in {md_file}"
