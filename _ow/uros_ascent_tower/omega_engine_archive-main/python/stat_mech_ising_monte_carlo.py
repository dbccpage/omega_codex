"""
--- yaml
title: stat_mech_ising_monte_carlo
file_name: stat_mech_ising_monte_carlo.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/stat_mech_ising_monte_carlo.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt
import time
from typing import List, Tuple

# --- Constants and Parameters ---
N: int = 32                      # Linear size of the NxN lattice
J: float = 1.0                     # Exchange coupling constant (J > 0 for ferromagnetic)
kB: float = 1.0                    # Boltzmann constant (set to 1 for simplicity)

# Temperature sweep parameters
T_min: float = 1.0                 # Minimum temperature
T_max: float = 4.0                 # Maximum temperature
num_T_steps: int = 20            # Number of temperature steps
temperatures: np.ndarray = np.linspace(T_min, T_max, num_T_steps)

# Monte Carlo sweep parameters
eq_sweeps: int = 1000            # Number of equilibration sweeps
meas_sweeps: int = 4000          # Number of measurement sweeps
total_sweeps_per_T: int = eq_sweeps + meas_sweeps

# Onsager's exact critical temperature for 2D Ising model
ONSAGER_TC: float = 2 / np.log(1 + np.sqrt(2))

print(f"Ising Model Simulation Parameters:")
print(f"Lattice size: {N}x{N}")
print(f"J = {J}, kB = {kB}")
print(f"Temperature range: {T_min:.1f} to {T_max:.1f} in {num_T_steps} steps")
print(f"Equilibration sweeps per T: {eq_sweeps}")
print(f"Measurement sweeps per T: {meas_sweeps}\n")
print(f"Onsager's critical temperature (exact): {ONSAGER_TC:.3f} K\n")

# --- Ising Model Core Functions ---

def initialize_lattice(N: int) -> np.ndarray:
    """
    Initializes an NxN lattice with random spins (+1 or -1).
    Uses np.int8 for memory efficiency as spins are only -1 or 1.
    """
    return np.random.choice([-1, 1], size=(N, N)).astype(np.int8)

def calculate_total_energy(lattice: np.ndarray, J: float) -> float:
    """
    Calculates the total energy of the lattice using periodic boundary conditions.
    E = -J * sum(s_i * s_j) over all nearest neighbors.
    Each unique bond <i,j> is summed exactly once.
    """
    # Sum over horizontal bonds (s_x,y * s_x,y+1)
    horizontal_bonds = np.sum(lattice * np.roll(lattice, shift=1, axis=1))
    # Sum over vertical bonds (s_x,y * s_x+1,y)
    vertical_bonds = np.sum(lattice * np.roll(lattice, shift=1, axis=0))
    
    # The sum (horizontal_bonds + vertical_bonds) correctly accumulates
    # sum_{<i,j>} s_i * s_j for all unique nearest-neighbor bonds.
    # The total energy is E = -J * sum_{<i,j>} s_i * s_j
    return -J * (horizontal_bonds + vertical_bonds)

def calculate_total_magnetization(lattice: np.ndarray) -> float:
    """
    Calculates the total magnetization of the lattice.
    M = sum(s_i) over all spins.
    """
    return float(np.sum(lattice)) # Ensure float return type for consistency

def metropolis_flip_attempt(lattice: np.ndarray, J: float, T: float, kB: float) -> Tuple[float, float]:
    """
    Attempts to flip a single random spin using the Metropolis algorithm.
    Returns the change in energy (delta_E) and magnetization (delta_M) if a flip occurs,
    otherwise returns (0.0, 0.0).
    The lattice is modified in place if a flip is accepted.
    """
    N = lattice.shape[0]
    x, y = np.random.randint(N, size=2) # Choose a random spin

    old_spin = lattice[x, y]

    # Calculate sum of neighbors for the chosen spin (with periodic boundary conditions)
    neighbors_sum = (lattice[(x + 1) % N, y] +
                     lattice[(x - 1 + N) % N, y] +
                     lattice[x, (y + 1) % N] +
                     lattice[x, (y - 1 + N) % N])

    # Calculate the change in energy if the spin were to flip
    # ΔE = E_new - E_old = 2 * J * old_spin * neighbors_sum
    delta_E = 2 * J * old_spin * neighbors_sum

    if delta_E < 0:
        lattice[x, y] *= -1 # Accept the flip
        delta_M = -2 * old_spin # Magnetization changes by -2 * old_spin
        return delta_E, delta_M
    else:
        # If energy increases or stays the same, accept with probability exp(-ΔE / kT)
        if np.random.rand() < np.exp(-delta_E / (kB * T)):
            lattice[x, y] *= -1 # Accept the flip
            delta_M = -2 * old_spin
            return delta_E, delta_M
    return 0.0, 0.0 # No flip, no change in energy or magnetization

# --- Main Simulation Loop ---
print("Starting Monte Carlo simulation...")
start_time = time.time()

# Data storage for results
avg_magnetizations: List[float] = []
avg_specific_heats: List[float] = []
avg_susceptibilities: List[float] = []

# Initialize lattice once. It will be carried over (used as the starting state)
# for subsequent temperatures, improving equilibration efficiency.
current_lattice: np.ndarray = initialize_lattice(N)

for T_idx, T in enumerate(temperatures):
    print(f"  Simulating T = {T:.3f} K ({T_idx + 1}/{num_T_steps})...")

    # Initialize current E and M for the current temperature by a full calculation.
    # This is done based on the `current_lattice`, which is either newly random (first T)
    # or the equilibrated state from the previous temperature step.
    current_E: float = calculate_total_energy(current_lattice, J)
    current_M: float = calculate_total_magnetization(current_lattice)

    # Lists to store measurements for this temperature
    energies_at_T: List[float] = []
    magnetizations_at_T: List[float] = []

    # Monte Carlo Sweeps
    for sweep in range(total_sweeps_per_T):
        # A "sweep" means N*N flip attempts
        for _ in range(N * N):
            dE, dM = metropolis_flip_attempt(current_lattice, J, T, kB)
            current_E += dE
            current_M += dM

        # After equilibration, start measuring
        if sweep >= eq_sweeps:
            energies_at_T.append(current_E)
            magnetizations_at_T.append(current_M)

    # Convert lists to numpy arrays for efficient calculation of averages
    energies_arr: np.ndarray = np.array(energies_at_T)
    mags_arr: np.ndarray = np.array(magnetizations_at_T)

    # --- Compute Thermodynamic Quantities ---
    avg_E = np.mean(energies_arr)
    avg_E2 = np.mean(energies_arr**2)
    avg_M = np.mean(mags_arr)
    avg_M2 = np.mean(mags_arr**2)
    avg_abs_M = np.mean(np.abs(mags_arr))

    # Magnetization per spin: |<m>| = <|M|> / N^2
    magnetization_per_spin = avg_abs_M / (N * N)
    avg_magnetizations.append(magnetization_per_spin)

    # Specific Heat: C(T) = ( <E^2> - <E>^2 ) / T^2
    specific_heat = (avg_E2 - avg_E**2) / (kB * T**2)
    avg_specific_heats.append(specific_heat)

    # Magnetic Susceptibility: chi(T) = ( <M^2> - <M>^2 ) / T
    susceptibility = (avg_M2 - avg_M**2) / (kB * T)
    avg_susceptibilities.append(susceptibility)

end_time = time.time()
print(f"\nSimulation completed in {end_time - start_time:.2f} seconds.\n")

# --- Identify Critical Temperature ---
# Find the temperature at which susceptibility is maximum
idx_Tc: int = np.argmax(avg_susceptibilities)
critical_T_MC: float = temperatures[idx_Tc]

print(f"--- Critical Temperature Analysis ---")
print(f"The maximum susceptibility occurs at T = {critical_T_MC:.3f} K.")
print(f"Onsager's exact critical temperature for 2D Ising model: Tc_exact ≈ {ONSAGER_TC:.3f} K.")
print(f"Our MC estimate for Tc: {critical_T_MC:.3f} K (from peak of susceptibility curve).")
print(f"Difference from Onsager's exact value: {abs(critical_T_MC - ONSAGER_TC):.3f} K.\n")

# --- Plotting Results ---
plt.style.use('seaborn-v0_8-darkgrid')
fig, (ax1, ax2, ax3) = plt.subplots(3, 1, figsize=(10, 15), sharex=True)

# Plot 1: Magnetization |<m>| vs T
ax1.plot(temperatures, avg_magnetizations, 'o-', color='blue', label='|⟨m⟩|')
ax1.axvline(x=critical_T_MC, color='gray', linestyle='--', label=f'MC $T_c$={critical_T_MC:.2f}')
ax1.axvline(x=ONSAGER_TC, color='purple', linestyle=':', label=f'Onsager $T_c$={ONSAGER_TC:.3f}')
ax1.set_ylabel('Absolute Magnetization per Spin', fontsize=12)
ax1.set_title(f'2D Ising Model Monte Carlo (N={N})', fontsize=14)
ax1.legend(fontsize=10)
ax1.grid(True, linestyle='--', alpha=0.7)

# Plot 2: Specific Heat C(T) vs T
ax2.plot(temperatures, avg_specific_heats, 'o-', color='red', label='C(T)')
ax2.axvline(x=critical_T_MC, color='gray', linestyle='--')
ax2.axvline(x=ONSAGER_TC, color='purple', linestyle=':')
ax2.set_ylabel('Specific Heat C(T)', fontsize=12)
ax2.legend(fontsize=10)
ax2.grid(True, linestyle='--', alpha=0.7)

# Plot 3: Magnetic Susceptibility χ(T) vs T
ax3.plot(temperatures, avg_susceptibilities, 'o-', color='green', label='χ(T)')
ax3.axvline(x=critical_T_MC, color='gray', linestyle='--')
ax3.axvline(x=ONSAGER_TC, color='purple', linestyle=':')
ax3.set_xlabel('Temperature (T)', fontsize=12)
ax3.set_ylabel('Magnetic Susceptibility χ(T)', fontsize=12)
ax3.legend(fontsize=10)
ax3.grid(True, linestyle='--', alpha=0.7)

plt.tight_layout()
plt.show()