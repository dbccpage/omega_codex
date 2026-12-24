"""
--- yaml
title: attack_004_solvable_models
file_name: attack_004_solvable_models.py
file_location: ~/anomalon/anomalon_kernel/scripts/attack_004_solvable_models.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Attack 4: Validation Against Exactly Solvable / Known-Answer Models
====================================================================

Tests the Lefschetz thimble engine against models where the physics is known:

1. Free fermion limit (U -> 0): single thimble expected (no auxiliary field physics)
2. Tree graph (beta_1 = 0): single thimble expected (no frustrated cycles)
3. 2-site dimer: exactly solvable, single CP expected
4. Frustrated triangle (3-site, beta_1 = 1): multi-thimble at low T
5. 6-site hexagon (even cycle, bipartite): compare with frustrated cases
6. Pi-flux ring (known reference from Attack 1): multi-thimble at low T

For each test case, the script reports whether the thimble structure matches
the physics prediction. A PASS means the engine agrees with known results.
A FAIL means either the engine or the prediction needs revision.

Usage:
  python -m anomalon_kernel.scripts.attack_004_solvable_models
  python -m anomalon_kernel.scripts.attack_004_solvable_models --verbose
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from dataclasses import asdict, dataclass


# --- Lattice definitions ---

def dimer_k() -> list[list[float]]:
    """2-site dimer. beta_1 = 0, bipartite, trivially sign-free."""
    return [
        [0.0, -1.0],
        [-1.0, 0.0],
    ]

def chain_4_open() -> list[list[float]]:
    """4-site open chain (tree). beta_1 = 0. No cycles, no frustration."""
    return [
        [0.0, -1.0, 0.0, 0.0],
        [-1.0, 0.0, -1.0, 0.0],
        [0.0, -1.0, 0.0, -1.0],
        [0.0, 0.0, -1.0, 0.0],
    ]

def triangle_3() -> list[list[float]]:
    """3-site triangle. beta_1 = 1, non-bipartite (odd cycle). Frustrated."""
    return [
        [0.0, -1.0, -1.0],
        [-1.0, 0.0, -1.0],
        [-1.0, -1.0, 0.0],
    ]

def ring_4_trivial() -> list[list[float]]:
    """4-site ring, trivial flux. beta_1 = 1, bipartite (even cycle), [sigma] = 0."""
    return [
        [0.0, -1.0, 0.0, -1.0],
        [-1.0, 0.0, -1.0, 0.0],
        [0.0, -1.0, 0.0, -1.0],
        [-1.0, 0.0, -1.0, 0.0],
    ]

def ring_4_pi_flux() -> list[list[float]]:
    """4-site ring, pi-flux. beta_1 = 1, [sigma] != 0. Known frustrated."""
    return [
        [0.0, -1.0, 0.0, 1.0],
        [-1.0, 0.0, -1.0, 0.0],
        [0.0, -1.0, 0.0, -1.0],
        [1.0, 0.0, -1.0, 0.0],
    ]

def hexagon_6() -> list[list[float]]:
    """6-site hexagon. beta_1 = 1, bipartite (even cycle), [sigma] = 0."""
    k = [[0.0] * 6 for _ in range(6)]
    for i in range(6):
        j = (i + 1) % 6
        k[i][j] = -1.0
        k[j][i] = -1.0
    return k

def hexagon_6_pi_flux() -> list[list[float]]:
    """6-site hexagon with pi-flux. beta_1 = 1, [sigma] != 0."""
    k = [[0.0] * 6 for _ in range(6)]
    for i in range(5):
        j = i + 1
        k[i][j] = -1.0
        k[j][i] = -1.0
    # Bond (5,0) has +t (reversed sign = pi flux)
    k[5][0] = 1.0
    k[0][5] = 1.0
    return k


# --- Test case definitions ---

@dataclass
class TestCase:
    """A single validation test case."""

    name: str
    k_matrix: list[list[float]]
    n_sites: int
    beta_1: int
    sigma_class: str  # "trivial" or "non-trivial"
    is_bipartite: bool
    physics_prediction: str  # "single-thimble" or "multi-thimble"
    prediction_reason: str
    u_over_t: float
    temp_over_t: float


@dataclass
class TestResult:
    """Result of a single validation test."""

    test: TestCase
    n_critical_points: int
    n_contributing_thimbles: int
    is_multi_thimble: bool
    intersection_numbers: list[int]
    stokes_wall_distance: float
    prediction_matches: bool
    elapsed_seconds: float


def build_test_suite() -> list[TestCase]:
    """Build the full Attack 4 test suite."""
    tests = []

    # === 1. Free fermion limit (U -> 0) ===
    # As U -> 0, the quadratic penalty (beta/2U) sum z^2 dominates,
    # forcing z -> 0. Single paramagnetic saddle expected.
    for lattice_name, k, n, b1, sigma, bip in [
        ("4-ring-trivial", ring_4_trivial(), 4, 1, "trivial", True),
        ("4-ring-pi-flux", ring_4_pi_flux(), 4, 1, "non-trivial", False),
        ("3-triangle", triangle_3(), 3, 1, "non-trivial", False),
    ]:
        tests.append(TestCase(
            name=f"free-fermion/{lattice_name}",
            k_matrix=k, n_sites=n, beta_1=b1,
            sigma_class=sigma, is_bipartite=bip,
            physics_prediction="single-thimble",
            prediction_reason="U/t -> 0: quadratic penalty dominates, z -> 0",
            u_over_t=0.001, temp_over_t=0.5,
        ))

    # === 2. Tree graphs (beta_1 = 0) ===
    # No cycles => no frustration possible. Sign-free for any U, T.
    for u in [0.5, 2.0, 8.0]:
        tests.append(TestCase(
            name=f"tree/dimer/U={u:.1f}",
            k_matrix=dimer_k(), n_sites=2, beta_1=0,
            sigma_class="trivial", is_bipartite=True,
            physics_prediction="single-thimble",
            prediction_reason="beta_1=0: no frustrated cycles, sign-free",
            u_over_t=u, temp_over_t=0.5,
        ))
    for u in [0.5, 2.0, 8.0]:
        tests.append(TestCase(
            name=f"tree/4-chain/U={u:.1f}",
            k_matrix=chain_4_open(), n_sites=4, beta_1=0,
            sigma_class="trivial", is_bipartite=True,
            physics_prediction="single-thimble",
            prediction_reason="beta_1=0: tree graph, no cycles",
            u_over_t=u, temp_over_t=0.5,
        ))

    # === 3. Frustrated triangle (positive control for multi-thimble) ===
    # beta_1 = 1, odd cycle, [sigma] != 0. Sign problem present.
    # At low T, multi-thimble expected.
    for temp in [0.1, 0.5]:
        tests.append(TestCase(
            name=f"frustrated/triangle/T={temp:.1f}",
            k_matrix=triangle_3(), n_sites=3, beta_1=1,
            sigma_class="non-trivial", is_bipartite=False,
            physics_prediction="multi-thimble",
            prediction_reason="Frustrated odd cycle, low T: sign problem active",
            u_over_t=2.0, temp_over_t=temp,
        ))
    # High T: thermal washout, single-thimble expected
    tests.append(TestCase(
        name="frustrated/triangle/T=2.0",
        k_matrix=triangle_3(), n_sites=3, beta_1=1,
        sigma_class="non-trivial", is_bipartite=False,
        physics_prediction="single-thimble",
        prediction_reason="High T: thermal washout suppresses sign problem",
        u_over_t=2.0, temp_over_t=2.0,
    ))

    # === 4. Even cycle comparisons ===
    # 4-ring trivial flux: bipartite, [sigma] = 0.
    # Lower sign problem than pi-flux. At moderate T, may still multi-thimble.
    tests.append(TestCase(
        name="bipartite/4-ring-trivial/U=2.0/T=0.1",
        k_matrix=ring_4_trivial(), n_sites=4, beta_1=1,
        sigma_class="trivial", is_bipartite=True,
        physics_prediction="multi-thimble",
        prediction_reason="beta_1=1, U/t=2: CPs exist even for trivial flux (Attack 1 data)",
        u_over_t=2.0, temp_over_t=0.1,
    ))

    # 6-site hexagon, trivial flux: bipartite, larger lattice
    tests.append(TestCase(
        name="bipartite/hexagon/U=2.0/T=0.5",
        k_matrix=hexagon_6(), n_sites=6, beta_1=1,
        sigma_class="trivial", is_bipartite=True,
        physics_prediction="multi-thimble",
        prediction_reason="beta_1=1, moderate U/t: non-trivial action landscape",
        u_over_t=2.0, temp_over_t=0.5,
    ))

    # 6-site hexagon, pi-flux: frustrated
    tests.append(TestCase(
        name="frustrated/hexagon-pi/U=2.0/T=0.5",
        k_matrix=hexagon_6_pi_flux(), n_sites=6, beta_1=1,
        sigma_class="non-trivial", is_bipartite=False,
        physics_prediction="multi-thimble",
        prediction_reason="Frustrated pi-flux hexagon, moderate T",
        u_over_t=2.0, temp_over_t=0.5,
    ))

    # === 5. Pi-flux ring (known reference from Attack 1) ===
    tests.append(TestCase(
        name="reference/pi-flux-ring/U=2.0/T=0.1",
        k_matrix=ring_4_pi_flux(), n_sites=4, beta_1=1,
        sigma_class="non-trivial", is_bipartite=False,
        physics_prediction="multi-thimble",
        prediction_reason="Attack 1 confirmed: 7 CPs, all contributing at this point",
        u_over_t=2.0, temp_over_t=0.1,
    ))
    tests.append(TestCase(
        name="reference/pi-flux-ring/U=2.0/T=2.0",
        k_matrix=ring_4_pi_flux(), n_sites=4, beta_1=1,
        sigma_class="non-trivial", is_bipartite=False,
        physics_prediction="single-thimble",
        prediction_reason="Attack 1 confirmed: high T thermal washout",
        u_over_t=2.0, temp_over_t=2.0,
    ))

    return tests


def run_test(test: TestCase, *, verbose: bool = False) -> TestResult:
    """Run a single validation test."""
    try:
        from anomalon_core import hubbard_sweep_point
    except ImportError:
        print("ERROR: anomalon_core not available. Build with: maturin develop --release")
        sys.exit(1)

    t0 = time.monotonic()

    result = hubbard_sweep_point(
        n_sites=test.n_sites,
        k_matrix=test.k_matrix,
        hopping_t=1.0,
        u_over_t=test.u_over_t,
        temp_over_t=test.temp_over_t,
        n_random_seeds=50,
        flow_steps=2000,
    )

    elapsed = time.monotonic() - t0

    intersection_numbers = [ir.intersection_number for ir in result.intersection_results]

    if test.physics_prediction == "single-thimble":
        prediction_matches = not result.is_multi_thimble
    else:
        prediction_matches = result.is_multi_thimble

    return TestResult(
        test=test,
        n_critical_points=result.n_critical_points,
        n_contributing_thimbles=result.n_contributing_thimbles,
        is_multi_thimble=result.is_multi_thimble,
        intersection_numbers=intersection_numbers,
        stokes_wall_distance=result.stokes_wall_distance,
        prediction_matches=prediction_matches,
        elapsed_seconds=elapsed,
    )


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Attack 4: Validation against exactly solvable models"
    )
    parser.add_argument("--verbose", action="store_true", help="Print detailed results")
    parser.add_argument("--output", type=str, default=None, help="Output JSON file")
    args = parser.parse_args()

    tests = build_test_suite()
    total = len(tests)
    passed = 0
    failed = 0
    results: list[TestResult] = []

    print(f"\n{'=' * 78}")
    print(f"  Attack 4: Validation Against Exactly Solvable Models")
    print(f"  {total} test cases")
    print(f"{'=' * 78}\n")

    current_category = ""
    for idx, test in enumerate(tests):
        category = test.name.split("/")[0]
        if category != current_category:
            current_category = category
            print(f"  --- {category.upper()} ---")

        tr = run_test(test, verbose=args.verbose)
        results.append(tr)

        if tr.prediction_matches:
            passed += 1
            verdict = "PASS"
        else:
            failed += 1
            verdict = "FAIL"

        thimble_str = "MULTI" if tr.is_multi_thimble else "SINGLE"
        stokes_str = (
            f"{tr.stokes_wall_distance:.4f}"
            if tr.stokes_wall_distance < 1e10
            else "inf"
        )

        print(
            f"  [{idx+1:3d}/{total}] {verdict}  {test.name:<45s}  "
            f"CPs={tr.n_critical_points:<3d}  "
            f"contrib={tr.n_contributing_thimbles:<3d}  "
            f"{thimble_str:<6s}  "
            f"Stokes={stokes_str:<10s}  "
            f"({tr.elapsed_seconds:.1f}s)"
        )

        if args.verbose or not tr.prediction_matches:
            print(f"         Predicted: {test.physics_prediction}  ({test.prediction_reason})")
            print(f"         Got:       n_k={tr.intersection_numbers}")

    # Summary
    print(f"\n{'=' * 78}")
    print(f"  SUMMARY")
    print(f"{'=' * 78}")
    print(f"  Total:  {total}")
    print(f"  Passed: {passed}/{total} ({100*passed/total:.0f}%)")
    print(f"  Failed: {failed}/{total} ({100*failed/total:.0f}%)")

    if failed > 0:
        print(f"\n  FAILED TESTS:")
        for tr in results:
            if not tr.prediction_matches:
                thimble_str = "MULTI" if tr.is_multi_thimble else "SINGLE"
                print(
                    f"    {tr.test.name}: predicted {tr.test.physics_prediction}, "
                    f"got {thimble_str} (CPs={tr.n_critical_points}, n_k={tr.intersection_numbers})"
                )
                print(f"      Reason: {tr.test.prediction_reason}")

    # Diagnostic table
    print(f"\n  DIAGNOSTIC TABLE:")
    print(f"  {'Test':<45s}  {'b1':>3s}  {'[s]':>6s}  {'Bip':>4s}  {'Pred':>7s}  {'Got':>7s}  {'OK':>4s}")
    print(f"  {'-'*45}  {'---':>3s}  {'------':>6s}  {'----':>4s}  {'-------':>7s}  {'-------':>7s}  {'----':>4s}")
    for tr in results:
        pred = "SINGLE" if tr.test.physics_prediction == "single-thimble" else "MULTI"
        got = "MULTI" if tr.is_multi_thimble else "SINGLE"
        ok = "YES" if tr.prediction_matches else "NO"
        print(
            f"  {tr.test.name:<45s}  {tr.test.beta_1:>3d}  "
            f"{tr.test.sigma_class:>6s}  "
            f"{'yes' if tr.test.is_bipartite else 'no':>4s}  "
            f"{pred:>7s}  {got:>7s}  {ok:>4s}"
        )

    print(f"{'=' * 78}\n")

    # JSON output
    if args.output:
        output = {
            "attack": "Attack 4: Validation Against Exactly Solvable Models",
            "total": total,
            "passed": passed,
            "failed": failed,
            "results": [
                {
                    "name": tr.test.name,
                    "n_sites": tr.test.n_sites,
                    "beta_1": tr.test.beta_1,
                    "sigma_class": tr.test.sigma_class,
                    "is_bipartite": tr.test.is_bipartite,
                    "physics_prediction": tr.test.physics_prediction,
                    "prediction_reason": tr.test.prediction_reason,
                    "u_over_t": tr.test.u_over_t,
                    "temp_over_t": tr.test.temp_over_t,
                    "n_critical_points": tr.n_critical_points,
                    "n_contributing_thimbles": tr.n_contributing_thimbles,
                    "is_multi_thimble": tr.is_multi_thimble,
                    "intersection_numbers": tr.intersection_numbers,
                    "stokes_wall_distance": tr.stokes_wall_distance,
                    "prediction_matches": tr.prediction_matches,
                    "elapsed_seconds": tr.elapsed_seconds,
                }
                for tr in results
            ],
        }
        with open(args.output, "w") as f:
            json.dump(output, f, indent=2, default=str)
        print(f"  Results written to {args.output}\n")


if __name__ == "__main__":
    main()
