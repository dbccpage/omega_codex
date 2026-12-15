import numpy as np
import matplotlib.pyplot as plt
from scipy.linalg import eigh
from typing import Tuple, List, Union

# --- Constants ---
B0: float = 10.0  # Magnetic field strength (arbitrary units, absorbed into H)
T_period: float = 100.0  # Period for adiabatic evolution (must be large for adiabaticity)
dt: float = 0.01  # Time step for numerical integration
hbar: float = 1.0  # Set hbar to 1 for simplicity in Schrödinger equation d|ψ⟩/dt = -i H(t)|ψ⟩

# --- Pauli Matrices ---
sigma_x: np.ndarray = np.array([[0, 1], [1, 0]], dtype=complex)
sigma_y: np.ndarray = np.array([[0, -1j], [1j, 0]], dtype=complex)
sigma_z: np.ndarray = np.array([[1, 0], [0, -1]], dtype=complex)

# --- Magnetic Field and Hamiltonian Functions ---
def get_magnetic_field(t: float, theta: float, T_period_val: float) -> np.ndarray:
    """
    Calculates the magnetic field vector B(t) = B₀(sinθ cosφ, sinθ sinφ, cosθ).
    φ varies adiabatically from 0 to 2π over T_period_val.
    """
    phi = (2 * np.pi / T_period_val) * t  # Azimuthal angle φ(t)
    
    Bx = B0 * np.sin(theta) * np.cos(phi)
    By = B0 * np.sin(theta) * np.sin(phi)
    Bz = B0 * np.cos(theta)
    
    return np.array([Bx, By, Bz])

def get_hamiltonian(t: float, theta: float, T_period_val: float) -> np.ndarray:
    """
    Calculates the Hamiltonian H(t) = - B(t) ⋅ σ.
    (Assumes gμ_B/2 = 1 for simplicity)
    """
    B_vec = get_magnetic_field(t, theta, T_period_val)
    H_t = -(B_vec[0] * sigma_x + B_vec[1] * sigma_y + B_vec[2] * sigma_z)
    return H_t

def get_ground_state_at_t0(theta: float) -> np.ndarray:
    """
    Returns the ground state eigenvector of the initial Hamiltonian H(t=0).
    At t=0, phi=0, so B(0) = B₀(sinθ, 0, cosθ).
    The ground state is the spin-up state aligned with this initial magnetic field.
    Its representation in the standard z-basis is [cos(θ/2), sin(θ/2)]^T.
    """
    return np.array([np.cos(theta / 2), np.sin(theta / 2)], dtype=complex)

# --- RK4 Solver for Time-Dependent Schrödinger Equation ---
def solve_schrodinger_rk4(theta_val: float, initial_state: np.ndarray) -> float:
    """
    Numerically integrates the Schrödinger equation d|ψ⟩/dt = -i/hbar H(t)|ψ⟩
    using the 4th-order Runge-Kutta method.
    Returns the Berry phase.
    """
    num_steps = int(T_period / dt)
    time_points = np.linspace(0, T_period, num_steps + 1)

    psi = initial_state.copy()
    psi_initial_ref = initial_state.copy()
    
    for t in time_points[:-1]:
        H_t = get_hamiltonian(t, theta_val, T_period)
        
        k1 = -1j/hbar * H_t @ psi
        
        H_t_half = get_hamiltonian(t + dt/2, theta_val, T_period) # Calculate once
        k2 = -1j/hbar * H_t_half @ (psi + dt/2 * k1)
        k3 = -1j/hbar * H_t_half @ (psi + dt/2 * k2) # Reuse H_t_half
        
        H_t_full = get_hamiltonian(t + dt, theta_val, T_period)
        k4 = -1j/hbar * H_t_full @ (psi + dt * k3)
        
        psi_new = psi + (dt / 6) * (k1 + 2*k2 + 2*k3 + k4)
        psi = psi_new / np.linalg.norm(psi_new)

    psi_final = psi
    
    # --- Calculate Phases ---
    # 1. Total relative phase: Φ_total = arg(⟨ψ(0)|ψ(T_period)⟩)
    #    This is the phase difference between the initial and final states after a full cycle.
    total_phase = np.angle(np.vdot(psi_initial_ref, psi_final))
    
    # 2. Dynamical phase: Φ_dyn = -(1/hbar) ∫_0^T E_ground(t') dt'
    #    For H = -B0 * (n ⋅ σ), eigenvalues are ±B0. The ground state energy is always -B0.
    #    So, E_ground(t') = -B0 (constant).
    #    Φ_dyn = -(1/hbar) * Integral(-B0 dt') = (B0 / hbar) * T_period.
    dynamical_phase = (B0 / hbar) * T_period
    
    # 3. Berry phase: γ = Φ_total - Φ_dyn
    berry_phase_numerical_raw = total_phase - dynamical_phase
    
    # Adjust Berry phase to the range [-2*pi, 0) for comparison with the analytical formula.
    # The analytical formula γ_Berry = -π(1 - cosθ) ranges from 0 (θ=0) to -2π (θ=π).
    berry_phase_numerical_adjusted = (berry_phase_numerical_raw + 2 * np.pi) % (2 * np.pi)
    if berry_phase_numerical_adjusted > 0:
        berry_phase_numerical_adjusted -= 2 * np.pi
    
    return berry_phase_numerical_adjusted

# --- Main Simulation Loop ---
# Theta values to test: a linspace distribution combined with specific requested points.
base_theta_values = np.linspace(0, np.pi, 20)
requested_thetas_exact: List[float] = [0.3, 0.7, 1.0, 1.4]
theta_values: np.ndarray = np.unique(np.sort(np.concatenate((base_theta_values, requested_thetas_exact))))

numerical_berry_phases: List[float] = []
analytical_berry_phases: List[float] = []

print("--- Simulating Berry Phase for Spin-1/2 System ---")
print(f"B0={B0}, T_period={T_period}, dt={dt}, hbar={hbar}\n")

for theta in theta_values:
    initial_state = get_ground_state_at_t0(theta)
    
    gamma_numerical = solve_schrodinger_rk4(theta, initial_state)
    numerical_berry_phases.append(gamma_numerical)
    
    gamma_analytical = -np.pi * (1 - np.cos(theta))
    analytical_berry_phases.append(gamma_analytical)
    
    # Print results for specific requested theta values, checking for exact match
    if theta in requested_thetas_exact:
        print(f"Theta = {theta:.3f} rad:")
        print(f"  Numerical Berry Phase: {gamma_numerical:.6f} rad")
        print(f"  Analytical Berry Phase: {gamma_analytical:.6f} rad")
        print(f"  Difference: {gamma_numerical - gamma_analytical:.2e} rad\n")

# --- Plotting Results ---
plt.figure(figsize=(10, 6))
plt.plot(theta_values, analytical_berry_phases, 'o-', label=r'Analytical Berry Phase: $-\pi(1 - \cos\theta)$', color='blue', alpha=0.7)
plt.plot(theta_values, numerical_berry_phases, 'x--', label='Numerical Berry Phase (Schrödinger Integration)', color='red', alpha=0.7)

# Highlight requested theta values on the plot
for i, r_theta in enumerate(requested_thetas_exact):
    idx = np.where(theta_values == r_theta)[0][0] # Find exact index
    plt.plot(theta_values[idx], numerical_berry_phases[idx], 'D', markersize=7, color='green', 
             label=f'Numerical at {r_theta:.1f} rad' if i == 0 else None)
    plt.plot(theta_values[idx], analytical_berry_phases[idx], 's', markersize=7, color='purple', 
             label=f'Analytical at {r_theta:.1f} rad' if i == 0 else None)

plt.xlabel(r'$\theta$ (radians)')
plt.ylabel(r'Berry Phase $\gamma$ (radians)')
plt.title('Berry Phase in a Spin-½ System (Adiabatic Evolution)')
plt.grid(True, linestyle='--', alpha=0.7)
plt.legend(loc='lower left')

plt.axhline(0, color='gray', linestyle=':', linewidth=0.8)
plt.axhline(-np.pi, color='gray', linestyle=':', linewidth=0.8)
plt.axhline(-2*np.pi, color='gray', linestyle=':', linewidth=0.8)
plt.text(theta_values[-1] + 0.05, 0.05, '0', color='gray')
plt.text(theta_values[-1] + 0.05, -np.pi + 0.05, r'$-\pi$', color='gray')
plt.text(theta_values[-1] + 0.05, -2*np.pi + 0.05, r'$-2\pi$', color='gray')

plt.xlim([-0.1, np.pi + 0.1])
plt.ylim([-2.2*np.pi, 0.1])
plt.tight_layout()
plt.show()

# --- Optional: Verification of Adiabaticity ---
def check_adiabaticity(theta_val_for_check: float) -> None:
    """
    Plots the square of the overlap between the numerically evolved state |ψ(t)⟩
    and the instantaneous ground state |n(t)⟩. For adiabatic evolution, this
    overlap should remain very close to 1 throughout the evolution.
    """
    num_steps = int(T_period / dt)
    time_points = np.linspace(0, T_period, num_steps + 1)
    
    psi = get_ground_state_at_t0(theta_val_for_check)
    overlap_history: List[float] = []

    for i, t in enumerate(time_points):
        B_vec_t = get_magnetic_field(t, theta_val_for_check, T_period)
        H_t = -(B_vec_t[0] * sigma_x + B_vec_t[1] * sigma_y + B_vec_t[2] * sigma_z)
        
        eigenvalues, eigenvectors = eigh(H_t)
        ground_state_idx = np.argmin(eigenvalues)
        instantaneous_ground_state = eigenvectors[:, ground_state_idx]
        
        overlap = np.vdot(instantaneous_ground_state, psi)
        overlap_history.append(np.abs(overlap)**2)
        
        if i < num_steps:
            k1 = -1j/hbar * H_t @ psi
            H_t_half = get_hamiltonian(t + dt/2, theta_val_for_check, T_period) # Calculate once
            k2 = -1j/hbar * H_t_half @ (psi + dt/2 * k1)
            k3 = -1j/hbar * H_t_half @ (psi + dt/2 * k2) # Reuse H_t_half
            H_t_full = get_hamiltonian(t + dt, theta_val_for_check, T_period)
            k4 = -1j/hbar * H_t_full @ (psi + dt * k3)
            
            psi_new = psi + (dt / 6) * (k1 + 2*k2 + 2*k3 + k4)
            psi = psi_new / np.linalg.norm(psi_new)

    plt.figure(figsize=(9, 5))
    plt.plot(time_points, overlap_history)
    plt.xlabel('Time $t$')
    plt.ylabel(r'$|\langle n(t)|\psi(t)\rangle|^2$')
    plt.title(f'Adiabaticity Check: Overlap for $\\theta = {theta_val_for_check:.2f}$ rad')
    plt.ylim(0.999, 1.0001)
    plt.grid(True, linestyle='--', alpha=0.7)
    plt.show()

print("\n--- Performing Adiabaticity Check ---")
print("This plot shows the square of the overlap between the numerical state and the instantaneous")
print("ground state. If it remains close to 1, the adiabatic condition is well-met.\n")
check_adiabaticity(1.0)