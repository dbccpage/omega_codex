# --- yaml
# title: bounty_514_crack_propagation_h1_tearing
# status: Diamond
# invariance_level: Tier 8
# logic_system: Topos Theory (H1 Obstruction)
# substrate: Python
# ---
#
# Lambda 514 -- Crack Propagation as Progressive H1 Tearing in the Elastic
#               Manifold, with Griffith's Criterion as the Cohomological
#               Threshold
#
# Red Team (Jester's Gym) hardened implementation.
#
# Physics (Landau & Lifshitz, Volume VII -- Theory of Elasticity, Ch. 8):
#
#   Griffith's energy-balance criterion (1921) governs crack extension in
#   brittle elastic solids.  A crack of half-length a in an infinite plate
#   under far-field tensile stress sigma_0 concentrates stress at its tip
#   with a characteristic inverse-square-root singularity:
#
#       sigma_yy(r, theta=0) = K_I / sqrt(2 pi r)
#
#   where K_I = sigma_0 * sqrt(pi * a) is the Mode I stress intensity
#   factor.  The energy release rate G quantifies the elastic energy
#   liberated per unit crack advance:
#
#       G = K_I^2 / E          (plane stress)
#       G = K_I^2 (1 - nu^2) / E   (plane strain)
#
#   Griffith's criterion states that propagation occurs when G reaches
#   the material's critical energy release rate:
#
#       G_c = 2 gamma
#
#   where gamma is the surface energy per unit area of the newly created
#   crack face.
#
#   Category-theoretic reading:
#     - The elastic body is modelled as a sheaf over its material manifold.
#     - A crack is a cut: a domain where the sheaf fails to extend, i.e.
#       a non-trivial element in the first cohomology group H^1.
#     - While G < G_c, the crack is stable: H^1 is bounded and finite.
#       The elastic field can sustain the defect without further tearing.
#     - When G >= G_c, the crack propagates: H^1 grows without bound as
#       each increment of crack advance releases more energy than it costs,
#       driving further extension.  The sheaf tears progressively.
#
# Dependencies: numpy (only)

from __future__ import annotations

import sys
from typing import Dict, List, Tuple

import numpy as np


# ---------------------------------------------------------------------------
# Type aliases
# ---------------------------------------------------------------------------

CrackRecord = Tuple[float, float, float, float, bool]
# (a, K, G, h1, propagating)

CrackVerdict = Dict[str, float | bool]


# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

TOLERANCE: float = 1e-12  # numerical zero threshold


# ---------------------------------------------------------------------------
# Core fracture mechanics functions
# ---------------------------------------------------------------------------

def stress_intensity_factor(sigma_0: float, a: float) -> float:
    """Mode I stress intensity factor for a through crack of half-length *a*
    in an infinite plate under far-field tensile stress *sigma_0*.

    K_I = sigma_0 * sqrt(pi * a)

    Parameters
    ----------
    sigma_0 : float
        Far-field applied stress (Pa).
    a : float
        Crack half-length (m).  Must be positive.

    Returns
    -------
    float
        Stress intensity factor K_I (Pa * m^{1/2}).
    """
    if a < 0.0:
        raise ValueError(f"Crack half-length must be non-negative, got {a}")
    return sigma_0 * np.sqrt(np.pi * a)


def energy_release_rate(K: float, E: float) -> float:
    """Energy release rate under plane stress conditions.

    G = K^2 / E

    Parameters
    ----------
    K : float
        Stress intensity factor (Pa * m^{1/2}).
    E : float
        Young's modulus (Pa).  Must be positive.

    Returns
    -------
    float
        Energy release rate G (J/m^2).
    """
    if E <= 0.0:
        raise ValueError(f"Young's modulus must be positive, got {E}")
    return K ** 2 / E


def energy_release_rate_plane_strain(K: float, E: float, nu: float) -> float:
    """Energy release rate under plane strain conditions.

    G = K^2 * (1 - nu^2) / E

    Parameters
    ----------
    K : float
        Stress intensity factor (Pa * m^{1/2}).
    E : float
        Young's modulus (Pa).  Must be positive.
    nu : float
        Poisson's ratio (dimensionless).  Typically 0 < nu < 0.5.

    Returns
    -------
    float
        Energy release rate G (J/m^2).
    """
    if E <= 0.0:
        raise ValueError(f"Young's modulus must be positive, got {E}")
    return K ** 2 * (1.0 - nu ** 2) / E


def griffith_threshold(gamma: float) -> float:
    """Griffith critical energy release rate.

    G_c = 2 * gamma

    Parameters
    ----------
    gamma : float
        Surface energy per unit area (J/m^2).  Must be positive.

    Returns
    -------
    float
        Critical energy release rate G_c (J/m^2).
    """
    if gamma <= 0.0:
        raise ValueError(f"Surface energy must be positive, got {gamma}")
    return 2.0 * gamma


def critical_stress(E: float, gamma: float, a: float) -> float:
    """Griffith critical stress for a crack of half-length *a*.

    sigma_c = sqrt(2 * E * gamma / (pi * a))

    At this stress, G exactly equals G_c and the crack is at the onset
    of propagation.

    Parameters
    ----------
    E : float
        Young's modulus (Pa).
    gamma : float
        Surface energy per unit area (J/m^2).
    a : float
        Crack half-length (m).  Must be positive.

    Returns
    -------
    float
        Critical stress sigma_c (Pa).
    """
    if E <= 0.0:
        raise ValueError(f"Young's modulus must be positive, got {E}")
    if gamma <= 0.0:
        raise ValueError(f"Surface energy must be positive, got {gamma}")
    if a <= 0.0:
        raise ValueError(f"Crack half-length must be positive, got {a}")
    return np.sqrt(2.0 * E * gamma / (np.pi * a))


def near_tip_stress(K: float, r: float) -> float:
    """Near-tip stress field for Mode I loading at theta = 0.

    sigma_yy(r, 0) = K / sqrt(2 * pi * r)

    This is the dominant singular term of the Williams expansion.

    Parameters
    ----------
    K : float
        Stress intensity factor (Pa * m^{1/2}).
    r : float
        Distance from the crack tip (m).  Must be positive.

    Returns
    -------
    float
        Normal stress sigma_yy (Pa).
    """
    if r <= 0.0:
        raise ValueError(f"Distance from crack tip must be positive, got {r}")
    return K / np.sqrt(2.0 * np.pi * r)


# ---------------------------------------------------------------------------
# H1 obstruction
# ---------------------------------------------------------------------------

def h1_obstruction(G: float, G_c: float) -> float:
    """H1 cohomological obstruction for crack propagation.

    The elastic sheaf over the material manifold has a first cohomology
    class that measures the severity of the crack (the tearing of the
    sheaf).  This function quantifies the obstruction:

    - G < G_c:  H1 is bounded.  The crack is stable; the sheaf tear does
      not propagate.  Returns 0.0.
    - G >= G_c: H1 is unbounded.  The Griffith threshold is exceeded and
      the crack propagates.  Returns G/G_c - 1, a non-negative measure
      of how far beyond threshold the loading has pushed the system.

    Parameters
    ----------
    G : float
        Energy release rate (J/m^2).
    G_c : float
        Critical energy release rate (J/m^2).

    Returns
    -------
    float
        0.0 if stable (bounded H1), G/G_c - 1 if propagating (unbounded H1).
    """
    if G_c <= 0.0:
        raise ValueError(f"Critical energy release rate must be positive, got {G_c}")
    if G < G_c:
        return 0.0
    return G / G_c - 1.0


# ---------------------------------------------------------------------------
# Composite verdict
# ---------------------------------------------------------------------------

def crack_verdict(
    sigma_0: float,
    a: float,
    E: float,
    gamma: float,
) -> CrackVerdict:
    """Full crack-state assessment combining all fracture mechanics quantities.

    Parameters
    ----------
    sigma_0 : float
        Applied far-field stress (Pa).
    a : float
        Crack half-length (m).
    E : float
        Young's modulus (Pa).
    gamma : float
        Surface energy per unit area (J/m^2).

    Returns
    -------
    dict
        Keys: K, G, G_c, h1, is_propagating, sigma_critical.
    """
    K = stress_intensity_factor(sigma_0, a)
    G = energy_release_rate(K, E)
    G_c = griffith_threshold(gamma)
    h1 = h1_obstruction(G, G_c)
    sigma_c = critical_stress(E, gamma, a)

    return {
        "K": K,
        "G": G,
        "G_c": G_c,
        "h1": h1,
        "is_propagating": G >= G_c,
        "sigma_critical": sigma_c,
    }


# ---------------------------------------------------------------------------
# Progressive tearing simulation
# ---------------------------------------------------------------------------

def progressive_tearing(
    sigma_0: float,
    a_initial: float,
    E: float,
    gamma: float,
    n_steps: int,
    da: float,
) -> List[CrackRecord]:
    """Simulate progressive crack growth under constant far-field stress.

    At each step the crack half-length increases by *da*.  The stress
    intensity factor, energy release rate, H1 obstruction, and
    propagation status are recorded.

    In a real material the crack would accelerate once G >= G_c (positive
    feedback: longer crack -> higher K -> higher G -> more growth), but
    here we use a quasi-static model with fixed increments to illustrate
    the cohomological transition.

    Parameters
    ----------
    sigma_0 : float
        Constant far-field stress (Pa).
    a_initial : float
        Initial crack half-length (m).
    E : float
        Young's modulus (Pa).
    gamma : float
        Surface energy per unit area (J/m^2).
    n_steps : int
        Number of growth steps.
    da : float
        Crack half-length increment per step (m).

    Returns
    -------
    list of (a, K, G, h1, propagating)
        Crack state at each step.
    """
    if n_steps < 1:
        raise ValueError(f"Number of steps must be at least 1, got {n_steps}")
    if da <= 0.0:
        raise ValueError(f"Crack increment must be positive, got {da}")

    G_c = griffith_threshold(gamma)
    records: List[CrackRecord] = []

    a = a_initial
    for _ in range(n_steps):
        K = stress_intensity_factor(sigma_0, a)
        G = energy_release_rate(K, E)
        h1 = h1_obstruction(G, G_c)
        propagating = G >= G_c
        records.append((a, K, G, h1, propagating))
        a += da

    return records


# ---------------------------------------------------------------------------
# Test suite
# ---------------------------------------------------------------------------

class _TestResults:
    """Accumulator for test verdicts."""

    def __init__(self) -> None:
        self.passed: int = 0
        self.failed: int = 0
        self.results: list[Tuple[str, bool, str]] = []

    def record(self, name: str, ok: bool, detail: str = "") -> None:
        self.results.append((name, ok, detail))
        if ok:
            self.passed += 1
        else:
            self.failed += 1

    def print_report(self) -> None:
        width = 76
        print("=" * width)
        print("  Lambda 514 -- Crack Propagation as Progressive H1 Tearing")
        print("  Griffith's Criterion as the Cohomological Threshold")
        print("=" * width)
        for name, ok, detail in self.results:
            tag = "PASS" if ok else "FAIL"
            line = f"  [{tag}]  {name}"
            if detail:
                line += f"  --  {detail}"
            print(line)
        print("-" * width)
        total = self.passed + self.failed
        print(f"  {self.passed}/{total} passed, {self.failed} failed")
        if self.failed == 0:
            print("  VERDICT: DIAMOND")
        else:
            print("  VERDICT: COAL  (Griffith invariant violated)")
        print("=" * width)


def _run_tests() -> bool:
    """Execute all verification tests.  Returns True iff all pass."""

    t = _TestResults()

    # Material parameters (representative of glass)
    # E = 70 GPa, gamma = 1.0 J/m^2
    E_glass = 70.0e9       # Pa
    gamma_glass = 1.0       # J/m^2
    G_c_glass = griffith_threshold(gamma_glass)  # 2.0 J/m^2
    a_crack = 1.0e-3        # 1 mm half-length

    # ------------------------------------------------------------------
    # (a) Subcritical loading: G < G_c, H1 = 0, stable crack
    # ------------------------------------------------------------------
    sigma_low = 1.0e6  # 1 MPa -- well below critical
    K_low = stress_intensity_factor(sigma_low, a_crack)
    G_low = energy_release_rate(K_low, E_glass)
    h1_low = h1_obstruction(G_low, G_c_glass)

    t.record("(a) Subcritical: G < G_c", G_low < G_c_glass,
             f"G = {G_low:.6e}, G_c = {G_c_glass:.6e}")
    t.record("(a) Subcritical: H1 = 0", abs(h1_low) < TOLERANCE,
             f"H1 = {h1_low:.6e}")

    assert G_low < G_c_glass, f"Subcritical test: G={G_low} should be < G_c={G_c_glass}"
    assert abs(h1_low) < TOLERANCE, f"Subcritical test: H1={h1_low} should be 0"

    # ------------------------------------------------------------------
    # (b) Supercritical loading: G >= G_c, H1 > 0, propagating crack
    # ------------------------------------------------------------------
    sigma_high = 100.0e6  # 100 MPa -- well above critical for 1mm crack
    K_high = stress_intensity_factor(sigma_high, a_crack)
    G_high = energy_release_rate(K_high, E_glass)
    h1_high = h1_obstruction(G_high, G_c_glass)

    t.record("(b) Supercritical: G >= G_c", G_high >= G_c_glass,
             f"G = {G_high:.6e}, G_c = {G_c_glass:.6e}")
    t.record("(b) Supercritical: H1 > 0", h1_high > 0.0,
             f"H1 = {h1_high:.6f}")

    assert G_high >= G_c_glass, f"Supercritical test: G={G_high} should be >= G_c={G_c_glass}"
    assert h1_high > 0.0, f"Supercritical test: H1={h1_high} should be > 0"

    # ------------------------------------------------------------------
    # (c) Exactly at threshold: G = G_c, crack just begins to propagate
    # ------------------------------------------------------------------
    sigma_c_glass = critical_stress(E_glass, gamma_glass, a_crack)
    K_crit = stress_intensity_factor(sigma_c_glass, a_crack)
    G_crit = energy_release_rate(K_crit, E_glass)
    h1_crit = h1_obstruction(G_crit, G_c_glass)

    t.record("(c) Threshold: G = G_c (within tolerance)",
             abs(G_crit - G_c_glass) < 1e-6,
             f"G = {G_crit:.10e}, G_c = {G_c_glass:.10e}")
    t.record("(c) Threshold: H1 = 0 (boundary case)",
             abs(h1_crit) < 1e-6,
             f"H1 = {h1_crit:.6e}")

    assert abs(G_crit - G_c_glass) < 1e-6, \
        f"Threshold test: G={G_crit} should equal G_c={G_c_glass}"

    # ------------------------------------------------------------------
    # (d) Critical stress derivation: sigma_c produces G exactly = G_c
    # ------------------------------------------------------------------
    # Verify the formula: sigma_c = sqrt(2*E*gamma / (pi*a))
    # Then K = sigma_c * sqrt(pi*a), so K^2 = sigma_c^2 * pi * a
    #   = (2*E*gamma/(pi*a)) * pi * a = 2*E*gamma
    # Then G = K^2/E = 2*gamma = G_c.  QED.
    sigma_c_val = critical_stress(E_glass, gamma_glass, a_crack)
    K_from_sc = stress_intensity_factor(sigma_c_val, a_crack)
    G_from_sc = energy_release_rate(K_from_sc, E_glass)

    t.record("(d) sigma_c -> G = G_c algebraically",
             abs(G_from_sc - G_c_glass) < 1e-6,
             f"G(sigma_c) = {G_from_sc:.10e}, G_c = {G_c_glass:.10e}")

    assert abs(G_from_sc - G_c_glass) < 1e-6, \
        f"Critical stress test: G(sigma_c)={G_from_sc} should equal G_c={G_c_glass}"

    # Also verify the analytic form directly
    sigma_c_analytic = np.sqrt(2.0 * E_glass * gamma_glass / (np.pi * a_crack))
    t.record("(d) sigma_c formula consistency",
             abs(sigma_c_val - sigma_c_analytic) < TOLERANCE,
             f"sigma_c = {sigma_c_val:.6e} Pa")

    assert abs(sigma_c_val - sigma_c_analytic) < TOLERANCE

    # ------------------------------------------------------------------
    # (e) Near-tip stress singularity: sigma -> inf as r -> 0
    # ------------------------------------------------------------------
    K_test = stress_intensity_factor(50.0e6, a_crack)
    r_values = [1e-3, 1e-4, 1e-5, 1e-6, 1e-7]
    stresses = [near_tip_stress(K_test, r) for r in r_values]

    # Each halving of r should roughly multiply stress by sqrt(2)
    monotonic = all(stresses[i] < stresses[i + 1] for i in range(len(stresses) - 1))
    t.record("(e) Near-tip stress increases as r -> 0", monotonic,
             f"stresses at r=[1e-3..1e-7]: {[f'{s:.2e}' for s in stresses]}")

    assert monotonic, "Near-tip stress must increase as r decreases"

    # Verify 1/sqrt(r) scaling: stress * sqrt(r) should be constant = K/sqrt(2*pi)
    products = [s * np.sqrt(r) for s, r in zip(stresses, r_values)]
    expected_product = K_test / np.sqrt(2.0 * np.pi)
    all_consistent = all(abs(p - expected_product) < 1e-3 for p in products)
    t.record("(e) 1/sqrt(r) scaling verified",
             all_consistent,
             f"sigma*sqrt(r) = K/sqrt(2pi) = {expected_product:.4e}")

    assert all_consistent, "Near-tip stress must follow 1/sqrt(r) scaling"

    # ------------------------------------------------------------------
    # (f) Progressive tearing: initially stable, begins propagating
    # ------------------------------------------------------------------
    # Use a stress just below critical for initial crack, so that growth
    # eventually pushes G above G_c
    a_init = 0.5e-3  # 0.5 mm
    sigma_c_init = critical_stress(E_glass, gamma_glass, a_init)
    # Apply 95% of critical stress for initial crack length
    sigma_applied = 0.95 * sigma_c_init

    records = progressive_tearing(
        sigma_0=sigma_applied,
        a_initial=a_init,
        E=E_glass,
        gamma=gamma_glass,
        n_steps=50,
        da=0.05e-3,  # 0.05 mm increments
    )

    # Initially should be stable
    _, _, G_first, h1_first, prop_first = records[0]
    t.record("(f) Progressive: initially stable", not prop_first,
             f"G_0 = {G_first:.6e}, G_c = {G_c_glass:.6e}")

    assert not prop_first, "Progressive tearing: first step should be stable"

    # Eventually should be propagating (larger crack -> higher G)
    _, _, G_last, h1_last, prop_last = records[-1]
    t.record("(f) Progressive: eventually propagating", prop_last,
             f"G_final = {G_last:.6e}, G_c = {G_c_glass:.6e}")

    assert prop_last, "Progressive tearing: last step should be propagating"

    # Find the transition point
    transition_idx = None
    for i, (a_i, K_i, G_i, h1_i, prop_i) in enumerate(records):
        if prop_i:
            transition_idx = i
            break

    t.record("(f) Progressive: transition found", transition_idx is not None,
             f"transition at step {transition_idx}, "
             f"a = {records[transition_idx][0]*1e3:.3f} mm" if transition_idx is not None else "")

    assert transition_idx is not None

    # Before transition: all H1 = 0.  After transition: all H1 > 0.
    all_stable_before = all(not records[i][4] for i in range(transition_idx))
    all_prop_after = all(records[i][4] for i in range(transition_idx, len(records)))
    t.record("(f) Progressive: clean transition boundary",
             all_stable_before and all_prop_after,
             f"stable steps: 0..{transition_idx - 1}, "
             f"propagating steps: {transition_idx}..{len(records) - 1}")

    assert all_stable_before and all_prop_after

    # ------------------------------------------------------------------
    # (g) Larger cracks are more dangerous: same sigma_0, longer crack
    #     -> higher K and G
    # ------------------------------------------------------------------
    sigma_test = 30.0e6  # 30 MPa
    a_short = 0.5e-3
    a_long = 2.0e-3

    K_short = stress_intensity_factor(sigma_test, a_short)
    K_long = stress_intensity_factor(sigma_test, a_long)
    G_short = energy_release_rate(K_short, E_glass)
    G_long = energy_release_rate(K_long, E_glass)

    t.record("(g) Longer crack: K_long > K_short", K_long > K_short,
             f"K(0.5mm) = {K_short:.4e}, K(2mm) = {K_long:.4e}")
    t.record("(g) Longer crack: G_long > G_short", G_long > G_short,
             f"G(0.5mm) = {G_short:.4e}, G(2mm) = {G_long:.4e}")

    assert K_long > K_short, "Longer crack must have higher K"
    assert G_long > G_short, "Longer crack must have higher G"

    # G scales linearly with a (since K ~ sqrt(a), G ~ K^2/E ~ a)
    ratio_G = G_long / G_short
    ratio_a = a_long / a_short
    t.record("(g) G scales linearly with crack length",
             abs(ratio_G - ratio_a) < TOLERANCE,
             f"G_ratio = {ratio_G:.4f}, a_ratio = {ratio_a:.4f}")

    assert abs(ratio_G - ratio_a) < 1e-6, "G must scale linearly with a"

    # ------------------------------------------------------------------
    # (h) Plane strain vs plane stress: G_plane_strain < G_plane_stress
    #     for nu > 0
    # ------------------------------------------------------------------
    nu_glass = 0.22  # Poisson's ratio for glass
    K_ref = stress_intensity_factor(50.0e6, 1.0e-3)

    G_ps = energy_release_rate(K_ref, E_glass)
    G_pn = energy_release_rate_plane_strain(K_ref, E_glass, nu_glass)

    t.record("(h) G_plane_strain < G_plane_stress (nu > 0)",
             G_pn < G_ps,
             f"G_ps = {G_ps:.6e}, G_pn = {G_pn:.6e}")

    assert G_pn < G_ps, "Plane strain G must be less than plane stress G"

    # Verify the ratio: G_pn / G_ps = (1 - nu^2)
    ratio_expected = 1.0 - nu_glass ** 2
    ratio_actual = G_pn / G_ps
    t.record("(h) G_pn/G_ps = (1 - nu^2)",
             abs(ratio_actual - ratio_expected) < TOLERANCE,
             f"ratio = {ratio_actual:.8f}, expected = {ratio_expected:.8f}")

    assert abs(ratio_actual - ratio_expected) < TOLERANCE

    # Edge case: nu = 0 -> plane strain = plane stress
    G_pn_nu0 = energy_release_rate_plane_strain(K_ref, E_glass, 0.0)
    t.record("(h) nu = 0: plane strain = plane stress",
             abs(G_pn_nu0 - G_ps) < TOLERANCE,
             f"G_pn(nu=0) = {G_pn_nu0:.6e}, G_ps = {G_ps:.6e}")

    assert abs(G_pn_nu0 - G_ps) < TOLERANCE

    # ------------------------------------------------------------------
    # (i) Material comparison: brittle (low gamma) propagates before
    #     ductile (high gamma) under same load
    # ------------------------------------------------------------------
    gamma_brittle = 0.5   # J/m^2 (e.g. very brittle ceramic)
    gamma_ductile = 50.0  # J/m^2 (e.g. ductile metal)
    G_c_brittle = griffith_threshold(gamma_brittle)
    G_c_ductile = griffith_threshold(gamma_ductile)

    sigma_compare = 20.0e6
    a_compare = 1.0e-3
    K_compare = stress_intensity_factor(sigma_compare, a_compare)
    G_compare = energy_release_rate(K_compare, E_glass)

    h1_brittle = h1_obstruction(G_compare, G_c_brittle)
    h1_ductile = h1_obstruction(G_compare, G_c_ductile)

    v_brittle = crack_verdict(sigma_compare, a_compare, E_glass, gamma_brittle)
    v_ductile = crack_verdict(sigma_compare, a_compare, E_glass, gamma_ductile)

    # Brittle material should propagate, ductile should not
    t.record("(i) Brittle material propagates first",
             bool(v_brittle["is_propagating"]) and not bool(v_ductile["is_propagating"]),
             f"brittle: propagating={v_brittle['is_propagating']}, "
             f"ductile: propagating={v_ductile['is_propagating']}")

    assert v_brittle["is_propagating"], "Brittle material should propagate"
    assert not v_ductile["is_propagating"], "Ductile material should not propagate"

    t.record("(i) Brittle H1 > 0, Ductile H1 = 0",
             h1_brittle > 0.0 and abs(h1_ductile) < TOLERANCE,
             f"H1_brittle = {h1_brittle:.4f}, H1_ductile = {h1_ductile:.6e}")

    assert h1_brittle > 0.0
    assert abs(h1_ductile) < TOLERANCE

    # Critical stress is lower for brittle material
    sc_brittle = critical_stress(E_glass, gamma_brittle, a_compare)
    sc_ductile = critical_stress(E_glass, gamma_ductile, a_compare)
    t.record("(i) sigma_c(brittle) < sigma_c(ductile)",
             sc_brittle < sc_ductile,
             f"sc_brittle = {sc_brittle:.4e} Pa, sc_ductile = {sc_ductile:.4e} Pa")

    assert sc_brittle < sc_ductile

    # ------------------------------------------------------------------
    # (j) Energy conservation: G_c sets exact threshold
    #     G < G_c -> bounded H1, G >= G_c -> unbounded H1
    # ------------------------------------------------------------------
    # Sweep G from 0 to 3*G_c and verify H1 behaviour
    G_c_test = 2.0
    n_sweep = 1000
    G_values = np.linspace(0.0, 3.0 * G_c_test, n_sweep)

    h1_values = np.array([h1_obstruction(g, G_c_test) for g in G_values])

    # All values below G_c should give H1 = 0
    below_mask = G_values < G_c_test
    all_zero_below = np.all(h1_values[below_mask] == 0.0)
    t.record("(j) G < G_c: all H1 = 0 (bounded)",
             bool(all_zero_below),
             f"checked {np.sum(below_mask)} sub-threshold points")

    assert all_zero_below, "All sub-threshold G values must give H1 = 0"

    # All values at or above G_c should give H1 >= 0
    above_mask = G_values >= G_c_test
    all_positive_above = np.all(h1_values[above_mask] >= 0.0)
    t.record("(j) G >= G_c: all H1 >= 0 (unbounded regime)",
             bool(all_positive_above),
             f"checked {np.sum(above_mask)} super-threshold points")

    assert all_positive_above

    # H1 should be monotonically non-decreasing for G >= G_c
    above_h1 = h1_values[above_mask]
    monotonic_above = np.all(np.diff(above_h1) >= -TOLERANCE)
    t.record("(j) H1 monotonically non-decreasing above threshold",
             bool(monotonic_above))

    assert monotonic_above

    # At G = G_c exactly, H1 should be 0 (G/G_c - 1 = 0)
    h1_exact = h1_obstruction(G_c_test, G_c_test)
    t.record("(j) At G = G_c: H1 = 0 (onset)",
             abs(h1_exact) < TOLERANCE,
             f"H1(G_c) = {h1_exact:.6e}")

    assert abs(h1_exact) < TOLERANCE

    # At G = 2*G_c, H1 = 1.0
    h1_double = h1_obstruction(2.0 * G_c_test, G_c_test)
    t.record("(j) At G = 2*G_c: H1 = 1.0",
             abs(h1_double - 1.0) < TOLERANCE,
             f"H1(2*G_c) = {h1_double:.6f}")

    assert abs(h1_double - 1.0) < TOLERANCE

    # ------------------------------------------------------------------
    # Bonus: crack_verdict consistency
    # ------------------------------------------------------------------
    v = crack_verdict(sigma_low, a_crack, E_glass, gamma_glass)
    t.record("Verdict: keys present",
             all(k in v for k in ("K", "G", "G_c", "h1", "is_propagating", "sigma_critical")))
    t.record("Verdict: consistency with direct computation",
             abs(float(v["K"]) - K_low) < TOLERANCE
             and abs(float(v["G"]) - G_low) < TOLERANCE
             and abs(float(v["G_c"]) - G_c_glass) < TOLERANCE)

    # ------------------------------------------------------------------
    # Report
    # ------------------------------------------------------------------
    t.print_report()
    return t.failed == 0


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

if __name__ == "__main__":
    success = _run_tests()
    sys.exit(0 if success else 1)
