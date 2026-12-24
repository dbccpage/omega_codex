"""
--- yaml
title: attack_001b_stokes_wall_mapper
file_name: attack_001b_stokes_wall_mapper.py
file_location: ~/anomalon/anomalon_kernel/scripts/attack_001b_stokes_wall_mapper.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Attack 1b: Stokes Wall Topology Mapper
=======================================

Provides a dense sweep of the (U/t, T/t) parameter space for the 4-site Hubbard
ring with pi-flux. Maps the proximity to Stokes walls (where |Im(S_sigma) - Im(S_tau)| < epsilon)
and outputs a topological heatmap directly to the terminal, and data to JSON.

Stokes Wall proximity defines regions where the Lefschetz Thimble decomposition undergoes
discontinuous jumps (Stokes phenomenon), changing which thimbles contribute to the path integral.

Usage:
  python -m anomalon_kernel.scripts.attack_001b_stokes_wall_mapper
  python -m anomalon_kernel.scripts.attack_001b_stokes_wall_mapper --resolution 20
"""

import argparse
import json
import sys
import time
from dataclasses import asdict

# Pi-flux hopping matrix for the 4-site ring
K_PI_FLUX_4SITE = [
    [0.0, -1.0, 0.0, 1.0],
    [-1.0, 0.0, -1.0, 0.0],
    [0.0, -1.0, 0.0, -1.0],
    [1.0, 0.0, -1.0, 0.0],
]

def map_stokes_walls(resolution: int, output_file: str | None = None) -> None:
    try:
        from anomalon_core import hubbard_sweep_point
    except ImportError:
        print("ERROR: anomalon_core not available. Please build the rust lib first.")
        sys.exit(1)

    # U/t from 0.1 to 10.0 (log scale visually, but we'll use linear for grid)
    # T/t from 0.05 to 5.0
    u_min, u_max = 0.5, 10.0
    t_min, t_max = 0.05, 5.0

    u_step = (u_max - u_min) / max(1, resolution - 1)
    t_step = (t_max - t_min) / max(1, resolution - 1)

    print(f"\n{'=' * 70}")
    print(f"  Stokes Wall Topological Mapping in (U/t, T/t) Space")
    print(f"  Resolution: {resolution} x {resolution} grid")
    print(f"{'=' * 70}\n")

    grid = []
    
    t0_global = time.monotonic()

    # Calculate grid
    for i in range(resolution):
        u_val = u_min + i * u_step
        row = []
        for j in range(resolution):
            t_val = t_min + j * t_step
            
            result = hubbard_sweep_point(
                n_sites=4,
                k_matrix=K_PI_FLUX_4SITE,
                hopping_t=1.0,
                u_over_t=u_val,
                temp_over_t=t_val,
                n_random_seeds=10,  # Lower seeds to be fast on dense map
                flow_steps=200,     # Lower flow steps for speed
            )
            
            row.append({
                "u_over_t": u_val,
                "temp_over_t": t_val,
                "stokes_dist": result.stokes_wall_distance
            })
            sys.stdout.write(".")
            sys.stdout.flush()
        grid.append(row)
        print(f" Row {i+1}/{resolution} computed.")        
    elapsed = time.monotonic() - t0_global
    print(f"Map computed in {elapsed:.2f} seconds.\n")

    # Render ASCII Heatmap
    # We will print T on the X axis, U on the Y axis
    # X axis mapping
    print("    Stokes Wall Proximity Map (ASCII)")
    print("    u \\ T  Min(T/t) -----------------------------> Max(T/t)")
    print("           {:5.2f}                               {:5.2f}".format(t_min, t_max))
    
    # Symbols based on distance
    def get_symbol(dist: float) -> str:
        if dist < 0.01:
            return "W"  # Wall
        elif dist < 0.1:
            return "w"  # Near Wall
        elif dist < 0.5:
            return "."  # Distant
        else:
            return " "  # Very Distant
    
    for i in range(resolution):
        u_val = grid[i][0]["u_over_t"]
        row_str = f"U={u_val:5.2f} |"
        for j in range(resolution):
            dist = grid[i][j]["stokes_dist"]
            row_str += get_symbol(dist) + " "
        row_str += "|"
        print(row_str)
        
    print("\nLegend: 'W' (Stokes Wall <0.01) | 'w' (<0.1) | '.' (<0.5) | ' ' (>0.5)")

    if output_file:
        with open(output_file, 'w') as f:
            json.dump({"resolution": resolution, "grid": grid}, f, indent=2)
        print(f"\nSaved raw Stokes data to {output_file}")


def main():
    parser = argparse.ArgumentParser(description="Map Stokes walls in (U,T) space")
    parser.add_argument("--resolution", type=int, default=15, help="Grid resolution (MxM)")
    parser.add_argument("--output", type=str, default="stokes_wall_map.json", help="Output JSON file")
    args = parser.parse_args()
    
    map_stokes_walls(args.resolution, args.output)

if __name__ == "__main__":
    main()
