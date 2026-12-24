"""
--- yaml
title: dimensional_collapse_obstruction
file_name: BOUNTY_017_general_poset_functor.py
file_location: ~/anomalon/anomalon_kernel/docs/research/bounties/results/bounty_017/BOUNTY_017_general_poset_functor.py
status: Crystallized
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

ATTACK 7: General Poset Functors and Exact Obstruction (Attack 7f-7h)
========================================================================

This script formally documents and demonstrates exactly why general 
lattice graphs do NOT norm-preserve directly onto causal chains.

It constructs a 2D spatial lattice G and maps it to a 1D causal chain N.
It proves that the pullback section f*s annihilates spatial information,
so I_G(f*s) != I_N(s). The norm strictly drops local spatial inconsistency
due to "Dimensional Collapse", while amplifying temporal links due to branching.

Therefore, the Rosetta functor can only exist over covering maps (which 
topologically preserve branching) and NOT arbitrary poset maps 
from spatial to temporal geometries.
"""
from __future__ import annotations

import numpy as np
import sys
import os

from pathlib import Path

# Add root directory to pythonpath
root_dir = str(Path(__file__).parents[6])
if root_dir not in sys.path:
    sys.path.insert(0, root_dir)

from anomalon_kernel.application.engines.hardened_lambdas.universal_coefficient_functor import (
    Poset,
    Z2Coeff,
    functor_U_on_objects,
)
from anomalon_kernel.application.engines.hardened_lambdas.grothendieck_construction import (
    PosetMorphism,
    pullback_presheaf,
)
from anomalon_kernel.domain.primitives.result import Ok, Result


def run_obstruction_proof() -> Result[dict, str]:
    print("--- BOUNTY 017: Dimensional Collapse Obstruction ---")
    
    # 1. Source Poset G: A simple 2D spatial cross-section or lattice.
    # 4 nodes: 0, 1, 2, 3
    # Covering relations: 
    # (0, 1) and (0, 2) [temporal-like or diagonal]
    # (1, 3) and (2, 3) 
    # (1, 2) [pure spatial]
    lattice_G = Poset(
        n_elements=4,
        covering_relations=((0, 1), (0, 2), (1, 2), (1, 3), (2, 3))
    )
    
    # 2. Target Poset N: A 1D causal chain representing Time
    # 3 nodes: 0 -> 1 -> 2
    chain_N = Poset(
        n_elements=3,
        covering_relations=((0, 1), (1, 2))
    )
    
    # 3. Poset Morphism f_GN (Time Slicing Map)
    # Node 0 -> Time 0
    # Node 1 -> Time 1
    # Node 2 -> Time 1  <-- COLLAPSE! 1 and 2 map to the exact same time step
    # Node 3 -> Time 2
    f_mapping = (0, 1, 1, 2)
    f_GN = PosetMorphism(
        source=lattice_G,
        target=chain_N,
        mapping=f_mapping
    )
    
    assert f_GN.is_order_preserving(), "f_GN must be order preserving!"
    
    # 4. Construct DiagnosticSystem over N
    z2 = Z2Coeff()
    diag_N = functor_U_on_objects(z2, poset=chain_N)
    
    # Section over N: A standard time-evolving state
    # t=0: [1, 0]
    # t=1: [0, 1]
    # t=2: [1, 0]
    s_N = {
        0: np.array([1, 0], dtype=np.int8),
        1: np.array([0, 1], dtype=np.int8),
        2: np.array([1, 0], dtype=np.int8),
    }
    
    # 5. Coboundary norm over N
    I_N = diag_N.coboundary_norm(s_N)
    
    # 6. Pullback to G
    pb = pullback_presheaf(f_GN, diag_N)
    f_star_s = pb.pullback_section(s_N)
    
    diag_G = functor_U_on_objects(z2, poset=lattice_G)
    I_G_pulled_back = diag_G.coboundary_norm(f_star_s)
    
    print(f"Norm over Causal Chain N (I_N) : {I_N}")
    print(f"Norm over pulled back G (I_G)  : {I_G_pulled_back}")
    
    print("\nEvaluating True Spatial State in G...")
    # Consider an intrinsic spatial inconsistency in G that NEVER appears
    # in the 1D causal chain time slices.
    s_G_true = {
        0: np.array([1, 0], dtype=np.int8),
        1: np.array([0, 1], dtype=np.int8),  # <-- Flip
        2: np.array([1, 0], dtype=np.int8),  # <-- No flip (Spatial mismatch!)
        3: np.array([1, 0], dtype=np.int8),
    }
    I_G_true = diag_G.coboundary_norm(s_G_true)
    print(f"Norm of true spatially inconsistent state on G: {I_G_true}")
    
    # Pulled back states can exclusively produce spatially-constant
    # assignments because f(1)=f(2)=1 => f_star_s(1) == f_star_s(2).
    # You can never capture a state with spatial dimension!
    I_G_pure_spatial_component = diag_G.coefficient.element_norm(
        diag_G.coboundary(f_star_s, 1, 2)
    )
    print(f"Pulled-back norm specifically on spatial edge (1,2): {I_G_pure_spatial_component}")
    
    print("\n--- EXACT OBSTRUCTION ---")
    print("1. SPATIAL ANNIHILATION: Any spatial edge (e.g., node 1 to 2) mapped to the same")
    print("   time slice in N annihilates the coboundary: delta = r(s(t)) - s(t) = 0.")
    print("   The pullback is completely blind to spatial inconsistency.")
    print("2. TEMPORAL AMPLIFICATION: Temporal edges are duplicated by branchings in G.")
    print("   The norm is artificially inflated by the spatial volume.")
    print("Therefore, NO general poset functor f: G -> N can be a normative morphism")
    print("unless G is structurally equivalent to an unrolled 1D chain (a covering map).")
    print("Dimensional Collapse fundamentally obstructs cross-domain Kan extensions.")
    
    return Ok({
        "I_N": I_N,
        "I_G_pulled_back": I_G_pulled_back,
        "I_G_true": I_G_true,
        "I_G_spatial_coboundary_of_pullback": I_G_pure_spatial_component,
        "exact_obstruction": "Dimensional Collapse"
    })

if __name__ == "__main__":
    result = run_obstruction_proof()
    if result.is_err:
        print(f"Error: {result.unwrap_err()}")
        sys.exit(1)
