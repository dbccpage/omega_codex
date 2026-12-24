"""
--- yaml
title: qb_fmo_lindblad
file_name: qb_fmo_lindblad.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/qb_fmo_lindblad.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import scipy.linalg as sla
from scipy.integrate import solve_ivp
import matplotlib.pyplot as plt
from typing import List, Tuple

# Constants and FMO Parameters
N_SITES = 7

# Conversion factor: 1 cm^-1 = 0.12398 meV
CM_INV_TO_MEV = 0.12398

# Planck constant in meV*ps (hbar = 1 in meV*ps if time is in ps and energy in meV)
HBAR_MEV_PS = 0.6582173

# Site energies for the 7 bacteriochlorophylls in cm^-1
SITE_ENERGIES_CM_INV = np.array([
    12410,  # Site 1
    12530,  # Site 2
    12220,  # Site 3
    12320,  # Site 4
    12380,  # Site 5
    12480,  # Site 6
    12300   # Site 7 (Reaction Center-proximal site)
])

# Inter-site couplings in cm^-1
COUPLINGS_CM_INV = np.array([
    [0.0, -87.7, 5.5, -5.9, 6.5, -6.2, 6.1],
    [-87.7, 0.0, 36.7, 8.2, 0.7, -13.7, 1.2],
    [5.5, 36.7, 0.0, -2.4, -4.0, 1.3, -8.4],
    [-5.9, 8.2, -2.4, 0.0, 32.6, 7.1, -2.5],
    [6.5, 0.7, -4.0, 32.6, 0.0, 11.0, -0.6],
    [-6.2, -13.7, 1.3, 7.1, 11.0, 0.0, 30.5],
    [6.1, 1.2, -8.4, -2.5, -0.6, 30.5, 0.0]
])


def build_fmo_hamiltonian(site_energies_cm_inv: np.ndarray, couplings_cm_inv: np.ndarray) -> np.ndarray:
    """
    Constructs the 7-site FMO excitonic Hamiltonian in the site basis.

    Args:
        site_energies_cm_inv: 1D array of N site energies in cm^-1.
        couplings_cm_inv: N x N matrix of inter-site couplings in cm^-1.

    Returns:
        N x N excitonic Hamiltonian matrix in meV.
    """
    H_cm_inv = np.diag(site_energies_cm_inv) + couplings_cm_inv
    H_meV = H_cm_inv * CM_INV_TO_MEV
    return H_meV


def build_lindblad_operators(N: int, dephasing_rate_mev: float, trapping_rate_mev: float,
                             trapping_site_idx: int) -> List[Tuple[np.ndarray, np.ndarray, np.ndarray]]:
    """
    Constructs a list of Lindblad jump operators L_k, their Hermitian conjugates L_k†,
    and the product L_k†L_k for an open quantum system.

    Operators include site-local dephasing and a trapping mechanism at the reaction center.

    Args:
        N: Number of sites.
        dephasing_rate_mev: The dephasing rate γ for each site, in meV.
                            If 0, no dephasing operators are created.
        trapping_rate_mev: The trapping rate κ at the reaction center, in meV.
                           If 0, no trapping operator is created.
        trapping_site_idx: The 0-indexed site representing the reaction center where trapping occurs.

    Returns:
        A list of tuples, where each tuple contains (L_k, L_k†, L_k†L_k) for each jump operator.
        L_k is constructed as sqrt(rate) * projection_operator, such that the Lindblad
        superoperator D[L_k](ρ) correctly incorporates the given rate.
    """
    L_operators_data: List[Tuple[np.ndarray, np.ndarray, np.ndarray]] = []

    # Site-local dephasing operators: L_k = sqrt(gamma) |k><k|
    if dephasing_rate_mev > 0:
        sqrt_gamma = np.sqrt(dephasing_rate_mev)
        for k in range(N):
            L_k = np.zeros((N, N), dtype=complex)
            L_k[k, k] = sqrt_gamma
            # For diagonal operators |k><k|, L_k† = L_k and L_k†L_k = L_k @ L_k = gamma * |k><k|
            L_k_dag = L_k
            L_k_dag_L_k = np.zeros((N, N), dtype=complex)
            L_k_dag_L_k[k, k] = dephasing_rate_mev
            L_operators_data.append((L_k, L_k_dag, L_k_dag_L_k))

    # Trapping operator at the reaction center: L_trap = sqrt(kappa) |trapping_site><trapping_site|
    if trapping_rate_mev > 0:
        sqrt_kappa = np.sqrt(trapping_rate_mev)
        L_trap = np.zeros((N, N), dtype=complex)
        L_trap[trapping_site_idx, trapping_site_idx] = sqrt_kappa
        # Similar to dephasing, for a diagonal operator, L_trap† = L_trap and L_trap†L_trap = kappa * |trapping_site><trapping_site|
        L_trap_dag = L_trap
        L_trap_dag_L_trap = np.zeros((N, N), dtype=complex)
        L_trap_dag_L_trap[trapping_site_idx, trapping_site_idx] = trapping_rate_mev
        L_operators_data.append((L_trap, L_trap_dag, L_trap_dag_L_trap))

    return L_operators_data


def lindblad_rhs(t: float, rho_flat: np.ndarray, H: np.ndarray,
                 L_operators_data: List[Tuple[np.ndarray, np.ndarray, np.ndarray]]) -> np.ndarray:
    """
    Calculates the right-hand side of the Lindblad master equation for time evolution
    of the density matrix ρ.

    The equation is: dρ/dt = -i/hbar [H,ρ] + Σ_k (L_k ρ L_k† - 1/2 {L_k†L_k, ρ}).
    For simplicity, we assume hbar = 1, requiring all energies and rates to be in consistent units (meV).

    Args:
        t: Current time (a required argument for solve_ivp, even if H and L are time-independent).
        rho_flat: The flattened density matrix (1D array of N*N complex values).
        H: The N x N Hamiltonian matrix (in meV).
        L_operators_data: A list of tuples, each containing (L_k, L_k†, L_k†L_k) for an operator.

    Returns:
        The flattened derivative of the density matrix (drho/dt_flat).
    """
    N = H.shape[0]
    rho = rho_flat.reshape((N, N))

    # Coherent evolution term: -i[H,ρ] = -i(Hρ - ρH)
    drho_dt_coherent = -1j * (H @ rho - rho @ H)

    # Dissipative Lindblad terms: Σ_k (L_k ρ L_k† - 1/2 {L_k†L_k, ρ})
    drho_dt_dissipative = np.zeros((N, N), dtype=complex)
    for L_k, L_k_dag, L_k_dag_L_k in L_operators_data:
        # Lindblad superoperator term
        drho_dt_dissipative += (L_k @ rho @ L_k_dag) - 0.5 * (L_k_dag_L_k @ rho + rho @ L_k_dag_L_k)

    drho_dt = drho_dt_coherent + drho_dt_dissipative
    return drho_dt.flatten()


def initial_density_matrix(N: int, initial_site_idx: int) -> np.ndarray:
    """
    Creates an initial density matrix representing a localized excitation on a specific site.

    Args:
        N: Number of sites.
        initial_site_idx: The 0-indexed site where the excitation is initially localized.

    Returns:
        The N x N initial density matrix (ρ(0) = |initial_site><initial_site|).
    """
    rho0 = np.zeros((N, N), dtype=complex)
    rho0[initial_site_idx, initial_site_idx] = 1.0
    return rho0


def simulate_fmo_dynamics(H: np.ndarray, L_operators_data: List[Tuple[np.ndarray, np.ndarray, np.ndarray]],
                          rho0: np.ndarray, t_span: Tuple[float, float], t_eval: np.ndarray) \
        -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Simulates the time evolution of the FMO complex's density matrix using `scipy.integrate.solve_ivp`.

    Args:
        H: N x N Hamiltonian matrix (in meV).
        L_operators_data: List of tuples (L_k, L_k†, L_k†L_k) for Lindblad jump operators.
        rho0: N x N initial density matrix.
        t_span: A tuple `(t_start, t_end)` defining the time interval for integration.
        t_eval: An array of time points at which to store the computed solution.

    Returns:
        A tuple: (time_points, populations, total_population, efficiency)
            - time_points: Array of time points corresponding to `t_eval`.
            - populations: N x len(t_eval) array, where `populations[k, j]`
                           is the population on site `k` at time `t_eval[j]`.
            - total_population: 1D array, `total_population[j]` is `Tr(rho)`
                                at time `t_eval[j]`.
            - efficiency: 1D array, `efficiency[j]` is `1 - Tr(rho)` at time `t_eval[j]`,
                          representing the accumulated population trapped by the RC.
    """
    N = H.shape[0]
    rho0_flat = rho0.flatten()

    solution = solve_ivp(
        lindblad_rhs,
        t_span,
        rho0_flat,
        args=(H, L_operators_data),
        t_eval=t_eval,
        method='RK45',
        rtol=1e-6,
        atol=1e-8
    )

    if not solution.success:
        print(f"Integration failed: {solution.message}")
        # For production code, consider raising an exception here (e.g., RuntimeError)
        # instead of returning Nones, for more explicit error handling.
        return np.array([]), np.array([]), np.array([]), np.array([])

    rhos_at_times = solution.y.T.reshape(-1, N, N)

    populations = np.array([np.diag(rho).real for rho in rhos_at_times]).T
    total_population = np.array([np.trace(rho).real for rho in rhos_at_times])
    efficiency = 1 - total_population

    return solution.t, populations, total_population, efficiency


def plot_populations(time_points: np.ndarray, populations_coherent: np.ndarray, populations_assisted: np.ndarray,
                     total_pop_coherent: np.ndarray, total_pop_assisted: np.ndarray,
                     title_suffix: str = "", trapping_site_idx: int = None):
    """
    Plots the time evolution of site populations, total population, and transfer efficiency
    for both coherent and environmentally assisted transport scenarios.
    """
    N = populations_coherent.shape[0]

    plt.figure(figsize=(16, 8))

    ax1 = plt.subplot(121)
    colors = plt.cm.viridis(np.linspace(0, 1, N))

    for i in range(N):
        site_label = f'Site {i+1}'
        if trapping_site_idx is not None and i == trapping_site_idx:
            site_label += ' (RC)'

        ax1.plot(time_points, populations_coherent[i], label=f'{site_label} Coherent',
                 linestyle='--', color=colors[i], alpha=0.7)
        ax1.plot(time_points, populations_assisted[i], label=f'{site_label} Assisted',
                 linestyle='-', color=colors[i])

    ax1.set_xlabel('Time (ps)')
    ax1.set_ylabel('Site Population')
    ax1.set_title(f'Site Populations vs. Time {title_suffix}')
    ax1.legend(loc='center left', bbox_to_anchor=(1, 0.5), fontsize='small', ncol=1)
    ax1.grid(True, linestyle=':', alpha=0.6)
    ax1.set_ylim(-0.05, 1.05)

    ax2 = plt.subplot(122)

    ax2.plot(time_points, total_pop_coherent, label='Total Pop (Coherent)',
             color='darkblue', linestyle='--', linewidth=2)
    ax2.plot(time_points, total_pop_assisted, label='Total Pop (Assisted)',
             color='darkblue', linestyle='-', linewidth=2)

    ax2.plot(time_points, 1 - total_pop_coherent, label='Efficiency (Coherent)',
             color='darkred', linestyle='--', linewidth=2)
    ax2.plot(time_points, 1 - total_pop_assisted, label='Efficiency (Assisted)',
             color='darkred', linestyle='-', linewidth=2)

    ax2.set_xlabel('Time (ps)')
    ax2.set_ylabel('Total Population / Efficiency')
    ax2.set_title(f'Total Population & Trapped Efficiency {title_suffix}')
    ax2.legend(loc='center left', bbox_to_anchor=(1, 0.5), fontsize='small')
    ax2.grid(True, linestyle=':', alpha=0.6)
    ax2.set_ylim(-0.05, 1.05)

    plt.tight_layout(rect=[0, 0, 0.88, 1])
    plt.suptitle("Exciton Transport in FMO Complex: Coherent vs. Environmentally Assisted", fontsize=16, y=1.02)
    plt.show()


if __name__ == "__main__":
    print("--- FMO Exciton Transport Simulation ---")

    H_fmo_mev = build_fmo_hamiltonian(SITE_ENERGIES_CM_INV, COUPLINGS_CM_INV)
    print("\nConstructed FMO Hamiltonian (meV):\n", H_fmo_mev.round(2))

    eigenenergies, _ = sla.eigh(H_fmo_mev)
    print("\nExciton Eigenenergies (meV):\n", eigenenergies.round(3))

    # Simulation Parameters
    initial_site = 0    # Exciton starts on Site 1 (0-indexed)
    trapping_site = 6   # Trapping occurs at Site 7 (0-indexed), representing the reaction center connection

    time_end = 2.0      # Simulation duration in picoseconds (ps)
    num_time_points = 500
    t_span = (0, time_end)
    t_eval = np.linspace(t_span[0], t_span[1], num_time_points)

    # Environmental parameters (rates):
    # Dephasing rate (gamma)
    gamma_dephasing_T2_ps = 0.1 # ps (Typical T2 for FMO at physiological temperatures is ~100 fs = 0.1 ps)
    gamma_dephasing_mev_assisted = HBAR_MEV_PS / gamma_dephasing_T2_ps

    # Trapping rate (kappa)
    kappa_trapping_T_trap_ps = 1.0 # ps (Typical trapping time ~1 ps)
    kappa_trapping_mev = HBAR_MEV_PS / kappa_trapping_T_trap_ps

    print(f"\n--- Environmental Parameters ---")
    print(f"Dephasing time (T2) for assisted transport: {gamma_dephasing_T2_ps} ps")
    print(f"  -> Dephasing rate (gamma): {gamma_dephasing_mev_assisted:.3f} meV")
    print(f"Trapping time (T_trap) at Site {trapping_site+1}: {kappa_trapping_T_trap_ps} ps")
    print(f"  -> Trapping rate (kappa): {kappa_trapping_mev:.3f} meV")
    print(f"Initial excitation on Site {initial_site+1}, trapping at Site {trapping_site+1}.")

    rho0 = initial_density_matrix(N_SITES, initial_site)

    # Coherent Transport Simulation (gamma = 0)
    print("\n--- Simulating Coherent Transport (gamma = 0) ---")
    # Only trapping operator is active; no dephasing.
    L_operators_coherent_data = build_lindblad_operators(N_SITES,
                                                         dephasing_rate_mev=0.0,
                                                         trapping_rate_mev=kappa_trapping_mev,
                                                         trapping_site_idx=trapping_site)

    t_coherent, populations_coherent, total_pop_coherent, efficiency_coherent = \
        simulate_fmo_dynamics(H_fmo_mev, L_operators_coherent_data, rho0, t_span, t_eval)

    if t_coherent.size > 0:
        print(f"Coherent simulation finished. Final accumulated trapped efficiency: {efficiency_coherent[-1]:.4f}")

    # Environmentally Assisted Transport Simulation (gamma > 0)
    print("\n--- Simulating Environmentally Assisted Transport (gamma > 0) ---")
    # Both dephasing and trapping operators are active.
    L_operators_assisted_data = build_lindblad_operators(N_SITES,
                                                         dephasing_rate_mev=gamma_dephasing_mev_assisted,
                                                         trapping_rate_mev=kappa_trapping_mev,
                                                         trapping_site_idx=trapping_site)

    t_assisted, populations_assisted, total_pop_assisted, efficiency_assisted = \
        simulate_fmo_dynamics(H_fmo_mev, L_operators_assisted_data, rho0, t_span, t_eval)

    if t_assisted.size > 0:
        print(f"Assisted simulation finished. Final accumulated trapped efficiency: {efficiency_assisted[-1]:.4f}")

    # Comparison and Plotting
    if t_coherent.size > 0 and t_assisted.size > 0:
        plot_populations(t_eval, populations_coherent, populations_assisted,
                         total_pop_coherent, total_pop_assisted,
                         title_suffix=f" (Initial: Site {initial_site+1}, Trapping: Site {trapping_site+1})",
                         trapping_site_idx=trapping_site)
    else:
        print("\nSkipping plotting due to simulation failure in one or both scenarios.")