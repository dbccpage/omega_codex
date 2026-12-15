"""
--- yaml
title: condensed_matter_band_theory_fc75b153
file_name: condensed_matter_band_theory_fc75b153.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/condensed_matter_band_theory_fc75b153.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt
from typing import List, Tuple

def calculate_graphene_bands(
    k_points: List[Tuple[float, float]],
    t_hopping: float,
    a_cc_bond_length: float
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Calculates the energy bands of graphene using the nearest-neighbor tight-binding model.

    The Hamiltonian is a 2x2 matrix, with eigenvalues (energy bands) E = E0 +/- t * |f(k)|.
    We set E0 = 0 for simplicity, making the bands symmetric around zero.
    f(k) = sum_j(exp(i * k . delta_j)) where delta_j are nearest-neighbor vectors.

    Args:
        k_points (list of tuples): A list of (kx, ky) coordinates in 1/Angstrom.
        t_hopping (float): Nearest-neighbor hopping parameter (in eV).
        a_cc_bond_length (float): Carbon-carbon bond length (in Angstroms).

    Returns:
        tuple: (band1_energies, band2_energies) - two numpy arrays of energies
               corresponding to the valence (negative) and conduction (positive) bands.
    """
    energies_valence_band = []
    energies_conduction_band = []

    # Nearest-neighbor vectors from an 'A' sublattice atom to its three 'B' sublattice neighbors.
    # The x-axis is aligned with one of the C-C bonds (armchair direction).
    delta1 = np.array([a_cc_bond_length, 0])
    delta2 = np.array([-a_cc_bond_length / 2, a_cc_bond_length * np.sqrt(3) / 2])
    delta3 = np.array([-a_cc_bond_length / 2, -a_cc_bond_length * np.sqrt(3) / 2])
    
    for kx, ky in k_points:
        k_vec = np.array([kx, ky])

        # Calculate the complex sum f(k)
        f_k = (np.exp(1j * np.dot(k_vec, delta1)) +
               np.exp(1j * np.dot(k_vec, delta2)) +
               np.exp(1j * np.dot(k_vec, delta3)))
        
        # The energy magnitude is t * |f(k)|
        energy_magnitude = t_hopping * np.abs(f_k)
        
        energies_valence_band.append(-energy_magnitude)
        energies_conduction_band.append(energy_magnitude)

    return np.array(energies_valence_band), np.array(energies_conduction_band)

def generate_k_path_segment(
    start_point: Tuple[float, float],
    end_point: Tuple[float, float],
    num_points: int
) -> List[Tuple[float, float]]:
    """
    Generates a list of k-points along a straight line segment in k-space.

    Args:
        start_point (tuple): (kx, ky) coordinates of the starting point.
        end_point (tuple): (kx, ky) coordinates of the ending point.
        num_points (int): Number of points to generate along the segment,
                          including both start and end points.

    Returns:
        list: A list of (kx, ky) tuples representing the path.
    """
    kx_path = np.linspace(start_point[0], end_point[0], num_points)
    ky_path = np.linspace(start_point[1], end_point[1], num_points)
    return list(zip(kx_path, ky_path))

def get_graphene_high_symmetry_points(
    a_cc_bond_length: float
) -> Tuple[Tuple[float, float], Tuple[float, float], Tuple[float, float]]:
    """
    Returns the coordinates of key high-symmetry points (Gamma, K, M) in the
    Brillouin zone of graphene.

    These coordinates are consistent with the `delta_j` vectors defined in
    `calculate_graphene_bands`, where one C-C bond is aligned with the positive x-axis.

    Args:
        a_cc_bond_length (float): Carbon-carbon bond length (in Angstroms).

    Returns:
        tuple: (Gamma, K, M) - tuples of (kx, ky) coordinates.
    """
    # Gamma point: Center of the Brillouin Zone
    Gamma = (0.0, 0.0)

    # K point: A Dirac point, where the conduction and valence bands meet (energy = 0).
    K = (2 * np.pi / (3 * a_cc_bond_length), 2 * np.pi / (3 * np.sqrt(3) * a_cc_bond_length))
    
    # M point: A saddle point on the edge of the Brillouin Zone.
    M = (2 * np.pi / (3 * a_cc_bond_length), 0.0) 
    
    return Gamma, K, M

# --- Main execution block ---
if __name__ == '__main__':
    # Graphene physical parameters
    t_hopping_parameter = 2.7       # eV, typical value for nearest-neighbor hopping integral
    cc_bond_length = 1.42           # Angstroms (0.142 nm)

    print("--- Graphene Tight-Binding Band Structure ---")
    print(f"Hopping parameter (t): {t_hopping_parameter} eV")
    print(f"C-C bond length (a_cc): {cc_bond_length} Angstroms\n")

    # Define the high-symmetry points in the Brillouin Zone
    Gamma_point, K_point, M_point = get_graphene_high_symmetry_points(cc_bond_length)

    print("High-symmetry points coordinates (kx, ky) in 1/Angstrom:")
    print(f"  Gamma (Γ): {Gamma_point}")
    print(f"  K point:   {K_point}")
    print(f"  M point:   {M_point}\n")

    # Generate k-points along the high-symmetry path: Gamma -> K -> M -> Gamma
    # To avoid duplicate points at the segment junctions, we take the slice [1:]
    # for subsequent segments, as generate_k_path_segment includes both start and end.
    num_points_per_segment = 150

    path_gamma_to_k = generate_k_path_segment(Gamma_point, K_point, num_points_per_segment)
    path_k_to_m = generate_k_path_segment(K_point, M_point, num_points_per_segment)[1:] # Exclude K_point, include M_point
    path_m_to_gamma = generate_k_path_segment(M_point, Gamma_point, num_points_per_segment)[1:] # Exclude M_point, include Gamma_point

    # Combine all k-points into a single path
    all_k_points_in_path = path_gamma_to_k + path_k_to_m + path_m_to_gamma

    # Calculate the energy bands for all k-points
    valence_band_energies, conduction_band_energies = calculate_graphene_bands(
        all_k_points_in_path, t_hopping_parameter, cc_bond_length
    )

    # --- Plotting the Band Structure ---
    plt.figure(figsize=(12, 7))

    # Create a linear distance metric for the x-axis of the plot
    k_path_distance = np.arange(len(all_k_points_in_path))

    # Plot the conduction and valence bands
    plt.plot(k_path_distance, conduction_band_energies, color='#E41A1C', linewidth=2.5, label='Conduction Band')
    plt.plot(k_path_distance, valence_band_energies, color='#377EB8', linewidth=2.5, label='Valence Band')

    # Mark and label the high-symmetry points on the x-axis
    # These indices correspond to the end of each unique segment
    gamma_idx = 0
    k_idx = num_points_per_segment - 1
    m_idx = k_idx + (num_points_per_segment - 1)
    gamma_prime_idx = m_idx + (num_points_per_segment - 1)

    high_symmetry_tick_positions = [gamma_idx, k_idx, m_idx, gamma_prime_idx]
    high_symmetry_labels = ["$\\Gamma$", "K", "M", "$\\Gamma$"]

    plt.xticks(high_symmetry_tick_positions, high_symmetry_labels, fontsize=14)

    # Add vertical lines to delineate segments and highlight high-symmetry points
    for pos in high_symmetry_tick_positions:
        plt.axvline(x=pos, color='gray', linestyle='--', linewidth=0.7)

    # Customize plot appearance
    plt.ylabel("Energy (eV)", fontsize=14)
    plt.title("Graphene Electronic Band Structure (Tight-Binding Model)", fontsize=16)
    plt.grid(True, linestyle=':', alpha=0.6)
    plt.axhline(0, color='black', linestyle=':', linewidth=0.8, label='Fermi Level (E=0)')
    plt.legend(fontsize=12, loc='lower left')
    plt.ylim(min(valence_band_energies) - 0.5, max(conduction_band_energies) + 0.5)
    plt.xlim(0, len(all_k_points_in_path) - 1)
    plt.tight_layout()
    plt.show()