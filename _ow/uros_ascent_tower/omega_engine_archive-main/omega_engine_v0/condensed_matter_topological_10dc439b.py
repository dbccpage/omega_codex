"""
--- yaml
title: condensed_matter_topological_10dc439b
file_name: condensed_matter_topological_10dc439b.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/condensed_matter_topological_10dc439b.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import scipy.linalg as la
import matplotlib.pyplot as plt
from matplotlib.colors import Normalize
from matplotlib.cm import get_cmap
from typing import Tuple

def build_kitaev_hamiltonian_obc(N: int, mu: float, t: float, delta: float) -> np.ndarray:
    """
    Constructs the Bogoliubov-de Gennes (BdG) Hamiltonian for the Kitaev chain
    with open boundary conditions (OBC).

    The Hamiltonian is represented in the basis (c_1, ..., c_N, c_1^dag, ..., c_N^dag)^T.
    H = sum_j [-mu c_j^dag c_j - t (c_j^dag c_{j+1} + H.c.) + delta (c_j c_{j+1} - H.c.)]
    """
    # H_0 block (N x N) for the normal part
    # H_0_{j,j} = -mu
    # H_0_{j,j+1} = -t
    H0 = np.diag(-mu * np.ones(N, dtype=complex))
    H0 += np.diag(-t * np.ones(N - 1, dtype=complex), k=1)
    H0 += np.diag(-t * np.ones(N - 1, dtype=complex), k=-1)

    # Delta block (N x N) for the pairing part
    # Delta_{j,j+1} = delta (for c_j c_{j+1})
    # Delta_{j+1,j} = -delta (for -c_{j+1}^dag c_j^dag, from -H.c. of c_j c_{j+1})
    Delta = np.zeros((N, N), dtype=complex)
    Delta += np.diag(delta * np.ones(N - 1, dtype=complex), k=1)
    Delta += np.diag(-delta * np.ones(N - 1, dtype=complex), k=-1)

    # Construct the full BdG Hamiltonian
    # H_BdG = [ H_0     Delta   ]
    #         [ Delta^dag -H_0^* ]
    H_BdG = np.block([
        [H0, Delta],
        [Delta.conj().T, -H0.conj()]
    ])

    return H_BdG

def compute_majorana_modes(N: int, mu: float, t: float, delta: float) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Computes eigenvalues and eigenvectors for the Kitaev chain Hamiltonian.
    """
    H_obc = build_kitaev_hamiltonian_obc(N, mu, t, delta)
    energies, wavefunctions = la.eigh(H_obc)

    sorted_indices = np.argsort(np.abs(energies))
    sorted_energies = energies[sorted_indices]
    sorted_wavefunctions = wavefunctions[:, sorted_indices]

    mzm_indices = np.where(np.abs(sorted_energies) < 1e-6)[0]
    
    if len(mzm_indices) == 0 and N > 0:
        print(f"No exact zero modes found. Taking the two lowest absolute energy modes: {sorted_energies[0]:.2e}, {sorted_energies[1]:.2e}")
        mzm_indices = [0, 1] if len(sorted_energies) >= 2 else []
    
    mzm_energies = sorted_energies[mzm_indices]
    mzm_wavefunctions = sorted_wavefunctions[:, mzm_indices]

    return energies, sorted_wavefunctions, mzm_energies, mzm_wavefunctions

def plot_majorana_modes(energies: np.ndarray, wavefunctions: np.ndarray, N: int, mu: float, t: float, delta: float, plot_all_states: bool = False) -> None:
    """
    Plots the energy spectrum and spatial probability distribution of selected wavefunctions.
    """
    fig, axes = plt.subplots(1, 2, figsize=(16, 6))

    axes[0].scatter(range(2 * N), energies, s=10, c='k')
    axes[0].axhline(y=0, color='r', linestyle='--', linewidth=0.8, label='Zero Energy')
    axes[0].set_title(f'Energy Spectrum (N={N}, $\\mu$={mu}, $\\Delta$={delta}, t={t})')
    axes[0].set_xlabel('Eigenvalue Index')
    axes[0].set_ylabel('Energy')
    axes[0].legend()
    axes[0].grid(True, linestyle=':', alpha=0.7)
    axes[0].set_xticks([])

    ax_wave = axes[1]
    site_indices = np.arange(N) + 1
    
    plot_indices = []
    if plot_all_states:
        plot_indices = range(wavefunctions.shape[1])
    else:
        mzm_candidates = np.where(np.abs(energies) < 1e-3)[0]
        if len(mzm_candidates) > 0:
            plot_indices = mzm_candidates
        else:
            positive_energies_idx = np.where(energies >= 0)[0]
            negative_energies_idx = np.where(energies < 0)[0]
            if len(positive_energies_idx) > 0:
                plot_indices.append(positive_energies_idx[0])
            if len(negative_energies_idx) > 0:
                plot_indices.append(negative_energies_idx[-1])
            
            if len(positive_energies_idx) > 1:
                plot_indices.append(positive_energies_idx[1])
            if len(negative_energies_idx) > 1:
                plot_indices.append(negative_energies_idx[-2])

    if len(plot_indices) > 0:
        for i, idx in enumerate(plot_indices):
            psi = wavefunctions[:, idx]
            prob_density = np.abs(psi[:N])**2 + np.abs(psi[N:])**2
            
            ax_wave.plot(site_indices, prob_density / np.max(prob_density), 
                         label=f'E = {energies[idx]:.2e}', linewidth=1.5, alpha=0.7)
        ax_wave.set_xlabel('Site Index (j)')
        ax_wave.set_ylabel('Normalized Probability Density (|ψ_j|^2 + |ψ_{j+N}|^2)')
        ax_wave.set_title(f'Selected Wavefunctions (N={N}, $\\mu$={mu}, $\\Delta$={delta}, t={t})')
        ax_wave.legend()
        ax_wave.grid(True, linestyle=':', alpha=0.7)
        ax_wave.set_xlim(0.5, N + 0.5)
    else:
        ax_wave.text(0.5, 0.5, "No states selected for plotting", horizontalalignment='center', verticalalignment='center', transform=ax_wave.transAxes)
        ax_wave.set_title('Selected Wavefunctions')
        ax_wave.set_xlabel('Site Index (j)')
        ax_wave.set_ylabel('Probability Density')

    plt.tight_layout()
    plt.show()

def compute_phase_diagram_gap(N_sites: int, t_val: float, mu_vals: np.ndarray, delta_vals: np.ndarray) -> np.ndarray:
    """
    Computes the minimum absolute energy gap for a range of mu and delta values.
    """
    gap_matrix = np.zeros((len(mu_vals), len(delta_vals)))
    for i, mu in enumerate(mu_vals):
        for j, delta in enumerate(delta_vals):
            H_obc = build_kitaev_hamiltonian_obc(N_sites, mu, t_val, delta)
            energies = la.eigvalsh(H_obc)
            gap_matrix[i, j] = np.min(np.abs(energies))
    return gap_matrix

def plot_phase_diagram(gap_matrix: np.ndarray, mu_vals: np.ndarray, delta_vals: np.ndarray, t_val: float) -> None:
    """
    Plots the topological phase diagram based on the energy gap.
    """
    fig, ax = plt.subplots(figsize=(9, 7))

    norm = Normalize(vmin=gap_matrix.min(), vmax=gap_matrix.max())
    cmap = get_cmap('viridis')

    im = ax.imshow(gap_matrix.T, origin='lower',
                   extent=[mu_vals.min(), mu_vals.max(), delta_vals.min(), delta_vals.max()],
                   aspect='auto', cmap=cmap, norm=norm)

    ax.axvline(-2 * t_val, color='r', linestyle='--', linewidth=1.5, label=r'$|\mu| = 2t$')
    ax.axvline(2 * t_val, color='r', linestyle='--', linewidth=1.5)

    ax.set_title(f'Kitaev Chain Topological Phase Diagram (N={gap_matrix.shape[0]}, t={t_val})')
    ax.set_xlabel('Chemical Potential $\\mu$')
    ax.set_ylabel('Pairing Potential $\\Delta$')
    plt.colorbar(im, ax=ax, label='Minimum Energy Gap')
    ax.legend()
    plt.tight_layout()
    plt.show()

def bloch_hamiltonian(k: float, mu: float, t: float, delta: float) -> np.ndarray:
    """
    Returns the 2x2 Bloch Hamiltonian H(k) for the Kitaev chain with PBC
    in the basis (c_k, c_{-k}^dag)^T.

    H(k) = (-mu - 2t cos(k)) sigma_z + (2 delta sin(k)) sigma_y
    """
    h_z = -mu - 2 * t * np.cos(k)
    h_y = 2 * delta * np.sin(k)

    sigma_z = np.array([[1, 0], [0, -1]], dtype=complex)
    sigma_y = np.array([[0, -1j], [1j, 0]], dtype=complex)

    return h_z * sigma_z + h_y * sigma_y

def compute_winding_number(mu: float, t: float, delta: float, k_points: int = 500) -> int:
    """
    Computes the winding number for the Kitaev chain.
    The winding number is defined by the winding of f(k) = d_z(k) + i d_y(k)
    around the origin in the complex plane as k goes from 0 to pi.
    """
    if delta == 0:
        return 0 
    
    k_vals = np.linspace(0, np.pi, k_points)
    
    d_z_k = -mu - 2 * t * np.cos(k_vals)
    d_y_k = 2 * delta * np.sin(k_vals)

    f_k = d_z_k + 1j * d_y_k

    if np.any(np.abs(f_k) < 1e-9):
        return 0

    phase_angles = np.arctan2(d_y_k, d_z_k)
    unwrapped_phase = np.unwrap(phase_angles)

    total_phase_change = unwrapped_phase[-1] - unwrapped_phase[0]
    winding_num = round(total_phase_change / (2 * np.pi))

    return int(winding_num)

def plot_winding_number_vs_mu(mu_vals: np.ndarray, t_val: float, delta_val: float) -> None:
    """
    Plots the winding number as a function of chemical potential mu.
    """
    winding_numbers = [compute_winding_number(mu, t_val, delta_val) for mu in mu_vals]

    fig, ax = plt.subplots(figsize=(8, 5))
    ax.plot(mu_vals, winding_numbers, 'o-', linewidth=2, markersize=6, color='darkblue')

    ax.axvline(-2 * t_val, color='r', linestyle='--', linewidth=1, label=r'$|\mu| = 2t$')
    ax.axvline(2 * t_val, color='r', linestyle='--', linewidth=1)

    ax.set_title(f'Winding Number vs. $\\mu$ (t={t_val}, $\\Delta$={delta_val})')
    ax.set_xlabel('Chemical Potential $\\mu$')
    ax.set_ylabel('Winding Number')
    ax.set_yticks([0, 1])
    ax.grid(True, linestyle=':', alpha=0.7)
    ax.legend()
    plt.tight_layout()
    plt.show()

if __name__ == "__main__":
    N_sites = 50
    t_default = 1.0
    delta_default = 0.5

    print(f"--- Kitaev Chain Simulation (N={N_sites}, t={t_default}) ---")

    print("\n--- Computing and Plotting Majorana Zero Modes ---")
    
    mu_topological = 0.5
    print(f"Parameters for topological phase: mu={mu_topological}, delta={delta_default}")
    energies_top, wfs_top, mzm_e_top, mzm_wf_top = compute_majorana_modes(N_sites, mu_topological, t_default, delta_default)
    plot_majorana_modes(energies_top, wfs_top, N_sites, mu_topological, t_default, delta_default)

    mu_trivial = 2.5
    print(f"Parameters for trivial phase: mu={mu_trivial}, delta={delta_default}")
    energies_triv, wfs_triv, mzm_e_triv, mzm_wf_triv = compute_majorana_modes(N_sites, mu_trivial, t_default, delta_default)
    plot_majorana_modes(energies_triv, wfs_triv, N_sites, mu_trivial, t_default, delta_default)

    mu_critical = 2.0
    print(f"Parameters for critical point: mu={mu_critical}, delta={delta_default}")
    energies_crit, wfs_crit, mzm_e_crit, mzm_wf_crit = compute_majorana_modes(N_sites, mu_critical, t_default, delta_default)
    plot_majorana_modes(energies_crit, wfs_crit, N_sites, mu_critical, t_default, delta_default)

    print("\n--- Computing and Plotting Topological Phase Diagram ---")
    mu_range = np.linspace(-4, 4, 100)
    delta_range = np.linspace(0.1, 2.0, 50)
    
    print(f"Calculating gap for {len(mu_range)} mu values and {len(delta_range)} delta values...")
    gap_matrix = compute_phase_diagram_gap(N_sites, t_default, mu_range, delta_range)
    plot_phase_diagram(gap_matrix, mu_range, delta_range, t_default)

    print("\n--- Verifying Bulk-Boundary Correspondence with Winding Number ---")
    mu_winding_range = np.linspace(-4, 4, 100)
    
    print(f"Calculating winding number for {len(mu_winding_range)} mu values (delta={delta_default})...")
    plot_winding_number_vs_mu(mu_winding_range, t_default, delta_default)
    
    print(f"\nWinding Number (mu={mu_topological:.1f}, delta={delta_default:.1f}): {compute_winding_number(mu_topological, t_default, delta_default)}")
    print(f"Winding Number (mu={mu_trivial:.1f}, delta={delta_default:.1f}): {compute_winding_number(mu_trivial, t_default, delta_default)}")
    print(f"Winding Number (mu={mu_critical:.1f}, delta={delta_default:.1f}): {compute_winding_number(mu_critical, t_default, delta_default)} (critical point)")
    print(f"Winding Number (mu=0.0, delta={delta_default:.1f}): {compute_winding_number(0.0, t_default, delta_default)} (deep topological)")
    print(f"Winding Number (mu=5.0, delta={delta_default:.1f}): {compute_winding_number(5.0, t_default, delta_default)} (deep trivial)")