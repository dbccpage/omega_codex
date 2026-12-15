import numpy as np
import matplotlib.pyplot as plt
from scipy.optimize import minimize, Bounds

# --- Global Pauli Matrices and Identity (addressing critique point 2) ---
# Define Pauli matrices once at a higher scope to avoid redundant computations.
SIGMA_X = np.array([[0, 1], [1, 0]], dtype=complex)
SIGMA_Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
SIGMA_Z = np.array([[1, 0], [0, -1]], dtype=complex)
IDENTITY = np.array([[1, 0], [0, 1]], dtype=complex)

# --- 1. Initial Bell State ---
def bell_state_phi_plus() -> np.ndarray:
    """
    Constructs the density matrix for the polarization-entangled Bell state
    |Φ+⟩ = (|HH⟩ + |VV⟩)/√2.
    In the |H⟩=|0⟩, |V⟩=|1⟩ basis, this is (|00⟩ + |11⟩)/√2.
    """
    # Basis states: |00>, |01>, |10>, |11> (or |HH>, |HV>, |VH>, |VV>)
    phi_plus_ket = np.array([1/np.sqrt(2), 0, 0, 1/np.sqrt(2)], dtype=complex)
    rho_phi_plus = np.outer(phi_plus_ket, phi_plus_ket.conj())
    return rho_phi_plus

# --- 2. Quantum Channel Models (Kraus Operators) ---
def kraus_amplitude_damping(gamma: float) -> list[np.ndarray]:
    """
    Returns Kraus operators for a single-qubit amplitude damping channel.
    gamma is the damping parameter (0 <= gamma <= 1).
    Note: transmissivity η = 1 - gamma.
    """
    K0 = np.array([[1, 0], [0, np.sqrt(1 - gamma)]], dtype=complex)
    K1 = np.array([[0, np.sqrt(gamma)], [0, 0]], dtype=complex)
    return [K0, K1]

def kraus_depolarizing(p: float) -> list[np.ndarray]:
    """
    Returns Kraus operators for a single-qubit depolarizing channel.
    p is the depolarization probability (0 <= p <= 1).
    """
    # Ensure arguments for sqrt are non-negative due to floating point arithmetic
    # Use global Pauli matrices
    K0 = np.sqrt(max(0, 1 - 3*p/4)) * IDENTITY
    K1 = np.sqrt(max(0, p/4)) * SIGMA_X
    K2 = np.sqrt(max(0, p/4)) * SIGMA_Y
    K3 = np.sqrt(max(0, p/4)) * SIGMA_Z
    return [K0, K1, K2, K3]

def apply_kraus_channel(rho: np.ndarray, kraus_ops_list: list[np.ndarray]) -> np.ndarray:
    """
    Applies a quantum channel defined by a list of Kraus operators to a density matrix.

    Args:
        rho (np.ndarray): Input density matrix.
        kraus_ops_list (list): A list of Kraus operators {K_i}.

    Returns:
        np.ndarray: Evolved density matrix, normalized for numerical stability.
    """
    rho_evolved = np.zeros_like(rho, dtype=complex)
    for K in kraus_ops_list:
        rho_evolved += K @ rho @ K.conj().T
    
    # Normalization: While Kraus channels are theoretically trace-preserving,
    # numerical precision in simulations can lead to slight deviations.
    # Normalizing after each channel application ensures numerical robustness
    # and that subsequent calculations operate on a valid density matrix.
    trace_rho = np.trace(rho_evolved)
    if trace_rho <= 1e-12: # Check for near-zero trace, indicating complete loss
        return np.zeros_like(rho, dtype=complex) # Return null state
    return rho_evolved / trace_rho

# --- 3. Channel Evolution Function ---
def evolve_noisy_state(rho_initial: np.ndarray, distance: float, params: dict) -> np.ndarray:
    """
    Evolves a two-photon density matrix under atmospheric/free-space loss
    (amplitude damping) and turbulence-induced depolarizing noise.

    Args:
        rho_initial (np.ndarray): Initial 2-qubit density matrix.
        distance (float): Transmission distance (e.g., in km).
        params (dict): Dictionary of physical parameters.

    Returns:
        np.ndarray: Evolved 2-qubit density matrix.
    """
    atm_height: float = params['atm_height_km']
    distance_atm: float = min(distance, atm_height)
    distance_fs: float = max(0.0, distance - atm_height)

    # Calculate Amplitude Damping Parameters
    # Convert dB/km to linear transmissivity (eta = 10^(-dB_total/10))
    # Damping parameter gamma = 1 - eta
    
    # Qubit A path
    total_loss_dB_A = params['alpha_atm_dB_per_km_A'] * distance_atm + \
                      params['alpha_fs_dB_per_km_A'] * distance_fs
    transmissivity_A = 10**(-total_loss_dB_A / 10)
    gamma_A = 1 - transmissivity_A

    # Qubit B path (can be asymmetric)
    total_loss_dB_B = params['alpha_atm_dB_per_km_B'] * distance_atm + \
                      params['alpha_fs_dB_per_km_B'] * distance_fs
    transmissivity_B = 10**(-total_loss_dB_B / 10)
    gamma_B = 1 - transmissivity_B

    # Ensure gamma is within valid range [0, 1]
    gamma_A = np.clip(gamma_A, 0.0, 1.0)
    gamma_B = np.clip(gamma_B, 0.0, 1.0)

    # Apply Amplitude Damping to both qubits
    # The channel for two independent qubits is a tensor product of their individual Kraus operators.
    kraus_A_ad = kraus_amplitude_damping(gamma_A)
    kraus_B_ad = kraus_amplitude_damping(gamma_B)

    kraus_AD_combined = [np.kron(KA, KB) for KA in kraus_A_ad for KB in kraus_B_ad]
    
    rho_evolved = apply_kraus_channel(rho_initial, kraus_AD_combined)

    # Apply Depolarizing Noise
    # This simulates turbulence-induced decoherence affecting the overall state.
    # The depolarization probability 'p' is related to distance.
    depol_prob = 1 - np.exp(-params['beta_depol_per_km'] * distance)
    depol_prob = np.clip(depol_prob, 0.0, 1.0) # Ensure probability is valid [0, 1]

    kraus_A_depol = kraus_depolarizing(depol_prob)
    kraus_B_depol = kraus_depolarizing(depol_prob) # Assuming symmetric depolarization for both photons

    kraus_DEP_combined = [np.kron(KD_A, KD_B) for KD_A in kraus_A_depol for KD_B in kraus_B_depol]
    
    rho_evolved = apply_kraus_channel(rho_evolved, kraus_DEP_combined)

    return rho_evolved

# --- 4. Entanglement Measures ---
def concurrence(rho: np.ndarray) -> float:
    """
    Computes the concurrence for a 2-qubit density matrix.
    Formula: C(rho) = max(0, lambda_1 - lambda_2 - lambda_3 - lambda_4)
    where lambda_i are the square roots of the eigenvalues of R = rho * rho_tilde,
    sorted in decreasing order.
    rho_tilde = (sigma_y kron sigma_y) * rho^* * (sigma_y kron sigma_y)
    """
    sigma_y_kron_sigma_y = np.kron(SIGMA_Y, SIGMA_Y)

    rho_tilde = sigma_y_kron_sigma_y @ rho.conj() @ sigma_y_kron_sigma_y
    R = rho @ rho_tilde

    eigenvalues_R = np.linalg.eigvals(R)
    
    # Sort the square roots of the absolute values of eigenvalues in decreasing order.
    lambdas = np.sort(np.sqrt(np.abs(eigenvalues_R)))[::-1] # Sort descending

    C = max(0.0, lambdas[0] - lambdas[1] - lambdas[2] - lambdas[3])
    return float(C)

def logarithmic_negativity(rho: np.ndarray) -> float:
    """
    Computes the logarithmic negativity for a 2-qubit density matrix.
    E_N(rho) = log2(||rho_PT||_1) = log2(sum_i |lambda_i|) where lambda_i are eigenvalues
    of the partial transpose of rho.
    """
    # Partial Transpose for a 2-qubit state (transpose second qubit)
    rho_pt = rho.copy()
    rho_pt[[1, 2], :] = rho_pt[[2, 1], :] # Swap rows corresponding to |01> and |10>
    rho_pt[:, [1, 2]] = rho_pt[:, [2, 1]] # Swap columns corresponding to |01> and |10>

    # rho_pt is always Hermitian, so we can use eigvalsh
    eigenvalues_pt = np.linalg.eigvalsh(rho_pt)
    
    # The negativity is related to the sum of absolute values of eigenvalues of rho_PT.
    # For separable states, Tr(|rho_PT|) <= 1. For entangled states, Tr(|rho_PT|) > 1.
    negativity_sum_abs_eigs = np.sum(np.abs(eigenvalues_pt))
    
    # If the state is not entangled, Tr(|rho_PT|) is 1 (or less, due to numerical issues).
    # In these cases, logarithmic negativity is 0.
    if np.isclose(negativity_sum_abs_eigs, 1.0) or negativity_sum_abs_eigs < 1.0:
        return 0.0
    else:
        return np.log2(negativity_sum_abs_eigs)

# --- 5. Bell Inequality Violation (CHSH) ---
def _observable_op(theta: float) -> np.ndarray:
    """
    Returns a single-qubit measurement operator M = cos(theta)*sigma_z + sin(theta)*sigma_x.
    This restricts measurements to the X-Z plane on the Bloch sphere (phi=0),
    which is sufficient for maximizing CHSH for |Φ+⟩ states.
    """
    return np.cos(theta) * SIGMA_Z + np.sin(theta) * SIGMA_X

def chsh_parameter(rho: np.ndarray, theta_A1: float, theta_A2: float, theta_B1: float, theta_B2: float) -> float:
    """
    Calculates the CHSH parameter S for given measurement settings.
    Settings are angles (theta) for the measurement operators for two observers (A and B),
    each with two settings (1 and 2).
    """
    A1 = _observable_op(theta_A1)
    A2 = _observable_op(theta_A2)
    B1 = _observable_op(theta_B1)
    B2 = _observable_op(theta_B2)

    # Expectation value E(X, Y) = Tr[rho * (X kron Y)]
    E_A1B1 = np.trace(rho @ np.kron(A1, B1))
    E_A1B2 = np.trace(rho @ np.kron(A1, B2))
    E_A2B1 = np.trace(rho @ np.kron(A2, B1))
    E_A2B2 = np.trace(rho @ np.kron(A2, B2))

    S = E_A1B1 + E_A1B2 + E_A2B1 - E_A2B2
    return float(np.real(S)) # S should be a real value

def max_chsh_violation(rho: np.ndarray) -> float:
    """
    Finds the maximum CHSH parameter S by numerically optimizing measurement settings.
    Uses scipy.optimize.minimize to search for optimal angles.
    """
    def objective(thetas: np.ndarray) -> float:
        theta_A1, theta_A2, theta_B1, theta_B2 = thetas
        return -chsh_parameter(rho, theta_A1, theta_A2, theta_B1, theta_B2)

    # Initial guess for the angles (e.g., standard Bell measurement angles that maximize S for |Φ+⟩)
    initial_guess = np.array([0, np.pi/2, np.pi/4, -np.pi/4])

    # Bounds for the angles (-pi to pi is sufficient for unique angles in this context)
    bounds = Bounds([-np.pi]*4, [np.pi]*4)

    result = minimize(objective, initial_guess, method='SLSQP', bounds=bounds,
                      options={'disp': False, 'maxiter': 100})

    max_S = -result.fun
    return float(max_S)

# --- Main Simulation Script ---
def run_satellite_quantum_link_simulation():
    print("Welcome to the Quantum Optics in Space Simulator: Satellite-Based Entangled Photon Distribution")
    print("This simulation models channel loss and decoherence on entangled photon pairs.")

    # Simulation Parameters
    max_distance_km: float = 1200 # Max distance for simulation (e.g., LEO satellite orbit)
    num_distances: int = 100 # Number of distance points for the sweep
    distances = np.linspace(0.0, max_distance_km, num_distances)

    # Channel parameters (illustrative values based on typical scenarios)
    channel_params: dict[str, float] = {
        'atm_height_km': 10.0, # Approximate height of the dense atmosphere layer
        'alpha_atm_dB_per_km_A': 0.5, # Atmospheric loss coefficient for photon A
        'alpha_atm_dB_per_km_B': 0.5, # Atmospheric loss coefficient for photon B (can be made asymmetric)
        'alpha_fs_dB_per_km_A': 0.0001, # Free space loss coefficient for photon A (very low, but non-zero)
        'alpha_fs_dB_per_km_B': 0.0001, # Free space loss coefficient for photon B
        'beta_depol_per_km': 0.002 # Depolarization rate due to turbulence etc. (per km)
    }
    
    # Create initial Bell state |Φ+⟩
    rho_initial = bell_state_phi_plus()
    print("\nInitial Bell state (|Φ+⟩) density matrix:\n", np.round(rho_initial, 3))
    print(f"Initial Concurrence: {concurrence(rho_initial):.3f}")
    print(f"Initial Log Negativity: {logarithmic_negativity(rho_initial):.3f}")
    print(f"Initial Max CHSH: {max_chsh_violation(rho_initial):.3f} (Max theoretical is 2√2 ≈ 2.828)")

    # Lists to store results for plotting
    concurrence_values: list[float] = []
    log_negativity_values: list[float] = []
    chsh_values: list[float] = []

    print(f"\nSimulating quantum link for distances from 0 to {max_distance_km} km with {num_distances} steps...")
    for i, d in enumerate(distances):
        rho_evolved = evolve_noisy_state(rho_initial, d, channel_params)
        
        # If the state has completely decayed, entanglement measures are 0.
        if np.trace(rho_evolved) < 1e-9:
            C, EN, S = 0.0, 0.0, 0.0
        else:
            C = concurrence(rho_evolved)
            EN = logarithmic_negativity(rho_evolved)
            S = max_chsh_violation(rho_evolved)

        concurrence_values.append(C)
        log_negativity_values.append(EN)
        chsh_values.append(S)

        if i % (num_distances // 10) == 0 or i == num_distances - 1:
            print(f"Distance: {d:.2f} km | Concurrence: {C:.3f} | Log Negativity: {EN:.3f} | CHSH: {S:.3f}")

    # Convert results to numpy arrays for easier manipulation
    concurrence_values_arr = np.array(concurrence_values)
    log_negativity_values_arr = np.array(log_negativity_values)
    chsh_values_arr = np.array(chsh_values)

    # Determine maximum CHSH violation distance
    # Find the first distance where CHSH drops below the classical bound of 2
    idx_chsh_threshold = np.where(chsh_values_arr < 2.0)[0]
    if len(idx_chsh_threshold) > 0:
        max_chsh_distance = distances[idx_chsh_threshold[0] - 1] if idx_chsh_threshold[0] > 0 else 0.0
        print(f"\nMaximum distance for CHSH violation (S > 2) is approximately: {max_chsh_distance:.2f} km")
    else:
        print(f"\nCHSH violation (S > 2) maintained throughout the entire {max_distance_km} km range.")
        max_chsh_distance = max_distance_km

    # --- Plotting Results ---
    plt.figure(figsize=(14, 6))

    plt.subplot(1, 2, 1)
    plt.plot(distances, concurrence_values_arr, label='Concurrence (C)', color='blue')
    plt.plot(distances, log_negativity_values_arr, label='Logarithmic Negativity (E_N)', color='green', linestyle='--')
    plt.axhline(y=0.0, color='red', linestyle=':', label='Entanglement Border (C, E_N = 0)')
    plt.xlabel('Transmission Distance (km)', fontsize=12)
    plt.ylabel('Entanglement Measure', fontsize=12)
    plt.title('Entanglement Measures vs. Distance', fontsize=14)
    plt.legend(fontsize=10)
    plt.grid(True, linestyle='--', alpha=0.7)
    plt.ylim([-0.1, 1.1])

    plt.subplot(1, 2, 2)
    plt.plot(distances, chsh_values_arr, label='CHSH Parameter (S)', color='purple')
    plt.axhline(y=2.0, color='red', linestyle='--', label='Classical Bound (S=2)')
    plt.axhline(y=2*np.sqrt(2), color='darkgreen', linestyle='--', label='Quantum Bound (S=2√2 ≈ 2.828)')
    plt.axvline(x=max_chsh_distance, color='gray', linestyle=':', 
                label=f'S > 2 till {max_chsh_distance:.2f} km')
    plt.xlabel('Transmission Distance (km)', fontsize=12)
    plt.ylabel('CHSH Parameter (S)', fontsize=12)
    plt.title('Bell Inequality Violation (CHSH) vs. Distance', fontsize=14)
    plt.legend(fontsize=10)
    plt.grid(True, linestyle='--', alpha=0.7)
    plt.ylim([0, 2*np.sqrt(2) + 0.1])

    plt.suptitle('Quantum Entangled Photon Distribution via Satellite Link', fontsize=16, fontweight='bold')
    plt.tight_layout(rect=[0, 0.03, 1, 0.95])
    plt.show()

if __name__ == "__main__":
    run_satellite_quantum_link_simulation()