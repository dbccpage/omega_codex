"""
--- yaml
title: condensed_matter_strongly_correlated_26ea9842
file_name: condensed_matter_strongly_correlated_26ea9842.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/condensed_matter_strongly_correlated_26ea9842.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy
import scipy.sparse
from scipy.sparse.linalg import eigsh, eigh
import matplotlib.pyplot
from tqdm import tqdm
import itertools
from typing import List, Tuple, Dict, Optional, Union, Any

class Lattice:
    """
    Represents a 2D square lattice with periodic boundary conditions.
    Manages site indexing, coordinate conversion, and neighbor finding.
    """
    def __init__(self: Any, Lx: int, Ly: int) -> None:
        self.Lx = Lx
        self.Ly = Ly
        self.num_sites = Lx * Ly
        # Pre-compute neighbor list for convenience and efficiency
        self._neighbors: List[List[int]] = []
        for s in range(self.num_sites):
            self._neighbors.append(self._find_neighbors_for_site(s))

    def coords_to_site(self: 'Lattice', x: int, y: int) -> int:
        """Converts 2D coordinates (x, y) to a 1D site index."""
        if not (0 <= x < self.Lx and 0 <= y < self.Ly):
            raise ValueError(f"Coordinates ({x}, {y}) out of bounds for {self.Lx}x{self.Ly} lattice.")
        return y * self.Lx + x

    def site_to_coords(self: 'Lattice', site_idx: int) -> Tuple[int, int]:
        """Converts a 1D site index to 2D coordinates (x, y)."""
        if not (0 <= site_idx < self.num_sites):
            raise ValueError(f"Site index {site_idx} out of bounds for {self.num_sites} sites.")
        y = site_idx // self.Lx
        x = site_idx % self.Lx
        return x, y

    def _find_neighbors_for_site(self: 'Lattice', site_idx: int) -> List[int]:
        """
        Internal helper to find nearest neighbors for a given site,
        respecting periodic boundary conditions.
        """
        x, y = self.site_to_coords(site_idx)
        neighbors = []
        # Right neighbor
        neighbors.append(self.coords_to_site((x + 1) % self.Lx, y))
        # Left neighbor
        neighbors.append(self.coords_to_site((x - 1 + self.Lx) % self.Lx, y))
        # Up neighbor
        neighbors.append(self.coords_to_site(x, (y + 1) % self.Ly))
        # Down neighbor
        neighbors.append(self.coords_to_site(x, (y - 1 + self.Ly) % self.Ly))
        return neighbors

    def get_neighbors(self: 'Lattice', site_idx: int) -> List[int]:
        """
        Returns a list of nearest neighbor site indices for the given site.
        Uses pre-computed neighbors for efficiency.
        """
        if not (0 <= site_idx < self.num_sites):
            raise ValueError(f"Site index {site_idx} out of bounds for {self.num_sites} sites.")
        return self._neighbors[site_idx]

    def get_all_bonds(self: 'Lattice') -> List[Tuple[int, int]]:
        """
        Returns a list of unique nearest-neighbor bonds (site_i, site_j)
        where site_i < site_j to avoid double counting.
        """
        bonds = set()
        for i in range(self.num_sites):
            for j in self.get_neighbors(i):
                if i < j:
                    bonds.add((i, j))
        return sorted(list(bonds))

if __name__ == '__main__':
    print("--- Testing Lattice Class ---")
    
    # Initialize a 4x4 lattice as per the problem description context
    Lx = 4
    Ly = 4
    lattice = Lattice(Lx=Lx, Ly=Ly)
    
    print(f"Lattice dimensions: {lattice.Lx}x{lattice.Ly}")
    print(f"Total number of sites: {lattice.num_sites}")

    # Test coordinate to site index conversion
    test_coords = (1, 1)
    site_idx_from_coords = lattice.coords_to_site(*test_coords)
    print(f"Coordinates {test_coords} map to site index: {site_idx_from_coords}")
    assert site_idx_from_coords == 5, f"Expected 5, got {site_idx_from_coords}"

    # Test site index to coordinate conversion
    test_site_idx = 5
    coords_from_site = lattice.site_to_coords(test_site_idx)
    print(f"Site index {test_site_idx} maps to coordinates: {coords_from_site}")
    assert coords_from_site == (1, 1), f"Expected (1, 1), got {coords_from_site}"
    assert lattice.coords_to_site(*coords_from_site) == test_site_idx, "Round-trip conversion failed"

    # Test neighbor finding for a corner site (0,0) -> index 0
    corner_site = 0
    neighbors_corner = sorted(lattice.get_neighbors(corner_site))
    # Expected neighbors for (0,0) on a 4x4 PBC lattice are (1,0)=1, (3,0)=3, (0,1)=4, (0,3)=12
    expected_neighbors_corner = sorted([1, 3, 4, 12])
    print(f"Neighbors of site {corner_site} ((0,0)): {neighbors_corner}")
    assert neighbors_corner == expected_neighbors_corner, f"Corner neighbors mismatch: {neighbors_corner} vs {expected_neighbors_corner}"

    # Test neighbor finding for a middle site (1,1) -> index 5
    middle_site = 5
    neighbors_middle = sorted(lattice.get_neighbors(middle_site))
    # Expected neighbors for (1,1) on a 4x4 PBC lattice are (2,1)=6, (0,1)=4, (1,2)=9, (1,0)=1
    expected_neighbors_middle = sorted([6, 4, 9, 1])
    print(f"Neighbors of site {middle_site} ((1,1)): {neighbors_middle}")
    assert neighbors_middle == expected_neighbors_middle, f"Middle neighbors mismatch: {neighbors_middle} vs {expected_neighbors_middle}"

    # Test getting all unique bonds
    all_bonds = lattice.get_all_bonds()
    num_bonds = len(all_bonds)
    # For a 2D square lattice with PBC, the number of unique bonds is 2 * Lx * Ly
    expected_num_bonds = 2 * Lx * Ly
    print(f"Total number of unique nearest-neighbor bonds: {num_bonds}")
    assert num_bonds == expected_num_bonds, f"Expected {expected_num_bonds} bonds, got {num_bonds}"
    print(f"First 5 bonds: {all_bonds[:5]}")
    print(f"Last 5 bonds: {all_bonds[-5:]}")

    print("\nLattice class tests passed successfully!")