"""
--- yaml
title: attack_001_thimble_sweep
file_name: attack_001_thimble_sweep.py
file_location: ~/anomalon/anomalon_kernel/scripts/attack_001_thimble_sweep.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Attack 1: Thimble Multiplicity Conjecture — Numerical Sweep
=============================================================

Sweeps (U/t, T/t) parameter space for the 4-site Hubbard ring with pi-flux.
For each point:
  1. Finds all critical points of S_eff in C^4 via Newton iteration
  2. Deduplicates modulo 2pi*i/beta periodicity
  3. Estimates intersection numbers n_k via anti-thimble tracing
  4. Checks whether #{k : n_k != 0} >= 2 (the conjecture's prediction)
  5. Computes Stokes wall proximity (min |Im(S_sigma) - Im(S_tau)|)

The conjecture states:
  If [sigma] != 0 in H^1(G;Z_2), then for generic (U, T),
  the Lefschetz thimble decomposition has >= 2 contributing thimbles.

For the 4-site ring with pi-flux, beta_1 = 1 and [sigma] != 0.
So the conjecture predicts multi-thimble everywhere except
possibly on codimension-1 Stokes walls.

Usage:
  python -m anomalon_kernel.scripts.attack_001_thimble_sweep
  python -m anomalon_kernel.scripts.attack_001_thimble_sweep --quick
  python -m anomalon_kernel.scripts.attack_001_thimble_sweep --trivial-flux
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from dataclasses import asdict, dataclass

# Pi-flux hopping matrix for the 4-site ring (from attack_001_thimble_multiplicity.md)
# Sites: 0, 1, 2, 3 in a ring. Bond (3,0) has +t (reversed sign = pi flux).
#
# K_pi = t * [[ 0, -1,  0, +1],
#             [-1,  0, -1,  0],
#             [ 0, -1,  0, -1],
#             [+1,  0, -1,  0]]
#
# Eigenvalues: {-sqrt(2)t, -sqrt(2)t, +sqrt(2)t, +sqrt(2)t}
# beta_1 = 1, H^1(G;Z_2) = Z_2  =>  [sigma] != 0

K_PI_FLUX_4SITE = [
    [0.0, -1.0, 0.0, 1.0],
    [-1.0, 0.0, -1.0, 0.0],
    [0.0, -1.0, 0.0, -1.0],
    [1.0, 0.0, -1.0, 0.0],
]

# Trivial flux (no frustration) for comparison. beta_1 = 1 but [sigma] = 0.
# K_0 = t * [[ 0, -1,  0, -1],
#            [-1,  0, -1,  0],
#            [ 0, -1,  0, -1],
#            [-1,  0, -1,  0]]
# Eigenvalues: {-2t, 0, 0, +2t}

K_TRIVIAL_FLUX_4SITE = [
    [0.0, -1.0, 0.0, -1.0],
    [-1.0, 0.0, -1.0, 0.0],
    [0.0, -1.0, 0.0, -1.0],
    [-1.0, 0.0, -1.0, 0.0],
]


@dataclass
class SweepPoint:
    """Result for a single (U/t, T/t) point."""

    u_over_t: float
    temp_over_t: float
    n_critical_points: int
    n_contributing_thimbles: int
    is_multi_thimble: bool
    stokes_wall_distance: float
    intersection_numbers: list[int]
    im_s_values: list[float]
    re_s_values: list[float]
    min_distances_to_real: list[float]
    elapsed_seconds: float


def run_sweep(
    k_matrix: list[list[float]],
    u_values: list[float],
    t_values: list[float],
    label: str,
    *,
    n_random_seeds: int = 50,
    flow_steps: int = 2000,
) -> list[SweepPoint]:
    """Run the parameter sweep over (U/t, T/t) grid."""
    try:
        from anomalon_core import hubbard_sweep_point
    except ImportError:
        print("ERROR: anomalon_core not available. Build with: maturin develop --release")
        print("       cd anomalon_kernel/omega_core && maturin develop --release")
        sys.exit(1)

    n_sites = len(k_matrix)
    hopping_t = 1.0  # Set t = 1 as energy unit
    total = len(u_values) * len(t_values)

    print(f"\n{'=' * 70}")
    print(f"  Attack 1: Thimble Multiplicity Sweep — {label}")
    print(f"  {n_sites}-site ring, {total} parameter points")
    print(f"  U/t values: {u_values}")
    print(f"  T/t values: {t_values}")
    print(f"{'=' * 70}\n")

    results: list[SweepPoint] = []
    conjecture_holds = 0
    conjecture_fails = 0

    for idx, u_over_t in enumerate(u_values):
        for jdx, temp_over_t in enumerate(t_values):
            point_idx = idx * len(t_values) + jdx + 1
            t0 = time.monotonic()

            result = hubbard_sweep_point(
                n_sites=n_sites,
                k_matrix=k_matrix,
                hopping_t=hopping_t,
                u_over_t=u_over_t,
                temp_over_t=temp_over_t,
                n_random_seeds=n_random_seeds,
                flow_steps=flow_steps,
            )

            elapsed = time.monotonic() - t0

            # Extract data
            intersection_numbers = [ir.intersection_number for ir in result.intersection_results]
            im_s_values = [ir.im_s for ir in result.intersection_results]
            re_s_values = [ir.re_s for ir in result.intersection_results]
            min_dists = [ir.min_distance_to_real for ir in result.intersection_results]

            sp = SweepPoint(
                u_over_t=u_over_t,
                temp_over_t=temp_over_t,
                n_critical_points=result.n_critical_points,
                n_contributing_thimbles=result.n_contributing_thimbles,
                is_multi_thimble=result.is_multi_thimble,
                stokes_wall_distance=result.stokes_wall_distance,
                intersection_numbers=intersection_numbers,
                im_s_values=im_s_values,
                re_s_values=re_s_values,
                min_distances_to_real=min_dists,
                elapsed_seconds=elapsed,
            )
            results.append(sp)

            if result.is_multi_thimble:
                conjecture_holds += 1
                verdict = "MULTI"
            else:
                conjecture_fails += 1
                verdict = "SINGLE"

            stokes_str = (
                f"{result.stokes_wall_distance:.4f}"
                if result.stokes_wall_distance < 1e10
                else "inf"
            )

            print(
                f"  [{point_idx:3d}/{total}] U/t={u_over_t:5.2f}  T/t={temp_over_t:5.3f}  "
                f"CPs={result.n_critical_points}  "
                f"n_k={intersection_numbers}  "
                f"contributing={result.n_contributing_thimbles}  "
                f"Stokes={stokes_str}  "
                f"{verdict}  "
                f"({elapsed:.2f}s)"
            )

    print(f"\n{'-' * 70}")
    print(f"  SUMMARY: {label}")
    print(f"  Conjecture holds (multi-thimble): {conjecture_holds}/{total}")
    print(f"  Conjecture fails (single-thimble): {conjecture_fails}/{total}")

    if conjecture_fails > 0:
        print("  *** COUNTEREXAMPLE(S) FOUND -- conjecture may need revision ***")
        for sp in results:
            if not sp.is_multi_thimble:
                print(
                    f"      U/t={sp.u_over_t:.2f}  T/t={sp.temp_over_t:.3f}  "
                    f"n_k={sp.intersection_numbers}"
                )
    else:
        print("  No counterexamples. Conjecture consistent with all data points.")

    print(f"{'-' * 70}\n")
    return results


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Attack 1: Thimble Multiplicity Conjecture numerical sweep"
    )
    parser.add_argument(
        "--quick",
        action="store_true",
        help="Quick sweep with fewer parameter points",
    )
    parser.add_argument(
        "--trivial-flux",
        action="store_true",
        help="Also sweep trivial flux (control experiment: [sigma]=0)",
    )
    parser.add_argument(
        "--output",
        type=str,
        default=None,
        help="Output JSON file for results",
    )
    parser.add_argument(
        "--seeds",
        type=int,
        default=50,
        help="Number of random Newton seeds per point (default: 50)",
    )
    args = parser.parse_args()

    if args.quick:
        u_values = [0.5, 2.0, 8.0]
        t_values = [0.1, 0.5, 2.0]
    else:
        u_values = [0.1, 0.5, 1.0, 2.0, 4.0, 8.0]
        t_values = [0.01, 0.05, 0.1, 0.5, 1.0, 2.0]

    # Pi-flux: [sigma] != 0  =>  conjecture predicts multi-thimble
    pi_results = run_sweep(
        K_PI_FLUX_4SITE,
        u_values,
        t_values,
        "Pi-Flux 4-Site Ring (beta_1=1, [sigma]!=0)",
        n_random_seeds=args.seeds,
    )

    trivial_results = None
    if args.trivial_flux:
        # Trivial flux: [sigma] = 0  =>  single thimble allowed
        trivial_results = run_sweep(
            K_TRIVIAL_FLUX_4SITE,
            u_values,
            t_values,
            "Trivial-Flux 4-Site Ring (beta_1=1, [sigma]=0) — CONTROL",
            n_random_seeds=args.seeds,
        )

    # Stokes wall analysis
    print("=" * 70)
    print("  STOKES WALL ANALYSIS (Pi-Flux)")
    print("=" * 70)

    # Find minimum Stokes distance and where it occurs
    min_stokes = min(pi_results, key=lambda sp: sp.stokes_wall_distance)
    max_stokes = max(
        (sp for sp in pi_results if sp.stokes_wall_distance < 1e10),
        key=lambda sp: sp.stokes_wall_distance,
        default=None,
    )

    print(f"  Closest to Stokes wall:")
    print(
        f"    U/t={min_stokes.u_over_t:.2f}  T/t={min_stokes.temp_over_t:.3f}  "
        f"dist={min_stokes.stokes_wall_distance:.6f}"
    )
    if max_stokes:
        print(f"  Farthest from Stokes wall:")
        print(
            f"    U/t={max_stokes.u_over_t:.2f}  T/t={max_stokes.temp_over_t:.3f}  "
            f"dist={max_stokes.stokes_wall_distance:.6f}"
        )

    # Output JSON
    if args.output:
        output = {
            "conjecture": "If [sigma] != 0 in H^1(G;Z_2), then for generic (U,T), "
            "#{k : n_k != 0} >= 2",
            "lattice": "4-site ring",
            "pi_flux": {
                "label": "Pi-Flux (beta_1=1, [sigma]!=0)",
                "h1_class": "non-trivial",
                "results": [asdict(sp) for sp in pi_results],
            },
        }
        if trivial_results:
            output["trivial_flux"] = {
                "label": "Trivial-Flux (beta_1=1, [sigma]=0) — CONTROL",
                "h1_class": "trivial",
                "results": [asdict(sp) for sp in trivial_results],
            }

        with open(args.output, "w") as f:
            json.dump(output, f, indent=2, default=str)
        print(f"\n  Results written to {args.output}")

    print()


if __name__ == "__main__":
    main()
