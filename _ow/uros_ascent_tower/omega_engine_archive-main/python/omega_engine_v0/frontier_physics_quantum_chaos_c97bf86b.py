"""
--- yaml
title: frontier_physics_quantum_chaos_c97bf86b
file_name: frontier_physics_quantum_chaos_c97bf86b.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/frontier_physics_quantum_chaos_c97bf86b.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import scipy.linalg as la
from scipy.stats import norm
import matplotlib.pyplot as plt
import itertools

# --- Configuration Parameters ---
N: int = 20           # Number of Majorana fermions (must be even)
q: int = 4            # Number of interacting fermions in each term (must be even, >= 4)
J: float = 1.0          # Coupling strength (sets the energy scale)
D: int = 2**(N // 2)  # Hilbert space dimension

# Thermal parameters for OTOC
T: float = 0.1 * J      # Temperature (in units of J)
beta: float = 1.0 / T   # Inverse temperature

# Time evolution parameters for OTOC
t_max: float = 25.0 / J
num_t_points: int = 100
t_points: np.ndarray = np.linspace(0, t_max, num_t_points)

# Operators for OTOC (typically different Majorana operators)
V_op_idx: int = 0
W_op_idx: int = 1

# --- Pauli Matrices and Identity ---
pauli_x: np.ndarray = np.array([[0, 1], [1, 0]], dtype=complex)
pauli_y: np.ndarray = np.array([[0, -1j], [1j, 0]], dtype=complex)
pauli_z: np.ndarray = np.array([[1, 0], [0, -1]], dtype=complex)
identity_2x2: np.ndarray = np.array([[1, 0], [0, 1]], dtype=complex)

# --- Helper function for Kronecker product ---
def kron_product_list(operators: list[np.ndarray]) -> np.ndarray:
    """Computes the Kronecker product of a list of operators."""
    if not operators:
        return np.array([[1]], dtype=complex) # Identity for an empty list
    result = operators[0]
    for op in operators[1:]:
        result = np.kron(result, op)
    return result

# --- Majorana Operator Construction (Jordan-Wigner Transformation) ---
def get_majorana_operator(k: int) -> np.ndarray:
    """
    Constructs the k-th Majorana fermion operator gamma_k for N fermions
    using the Jordan-Wigner transformation.
    N_qubits = N // 2
    gamma_j = P_0 x P_1 x ... x P_{N_qubits-1}
    where P_l is:
    - P_l = sigma_z for l < j // 2
    - P_{j // 2} = sigma_x if j is even
    - P_{j // 2} = sigma_y if j is odd
    - P_l = I for l > j // 2
    """
    if not (0 <= k < N):
        raise ValueError(f"Majorana index k must be between 0 and {N-1}")

    num_qubits = N // 2
    op_list = []
    qubit_idx = k // 2

    for i in range(num_qubits):
        if i < qubit_idx:
            op_list.append(pauli_z)
        elif i == qubit_idx:
            if k % 2 == 0: # Even index -> sigma_x
                op_list.append(pauli_x)
            else: # Odd index -> sigma_y
                op_list.append(pauli_y)
        else: # i > qubit_idx
            op_list.append(identity_2x2)
    
    return kron_product_list(op_list)

# --- Hamiltonian Construction ---
print(f"Building Hamiltonian for N={N}, q={q}...")
H = np.zeros((D, D), dtype=complex)

# Variance for Gaussian couplings J_j1...jq in SYK
# J_syk = J * sqrt((q-1)! / N^(q-1))
sigma_J = J * np.sqrt(np.math.factorial(q-1) / (N**(q-1)))

# Pre-factor i^(q/2). For q=4, this is i^2 = -1
prefactor = (1j)**(q // 2)

# Generate all unique combinations of q distinct indices from 0 to N-1
majorana_indices_combinations = list(itertools.combinations(range(N), q))

# Pre-compute Majorana operators to avoid recomputing in the loop
majorana_ops = [get_majorana_operator(i) for i in range(N)]

for combo in majorana_indices_combinations:
    # Random coupling J_j1...jq from N(0, sigma_J^2)
    coupling = norm.rvs(loc=0, scale=sigma_J) # Real Gaussian random variable

    # Product of Majorana operators: gamma_j1 * gamma_j2 * ... * gamma_jq
    term_op = majorana_ops[combo[0]]
    for i in range(1, q):
        term_op = term_op @ majorana_ops[combo[i]]
    
    H += prefactor * coupling * term_op

# Explicitly enforce hermitian property to counteract potential numerical inaccuracies
H = (H + H.conj().T) / 2

print("Hamiltonian built.")

# --- (1) Spectral Density ---
print("Calculating spectral density...")
eigenvalues = la.eigvalsh(H) # eigvalsh for Hermitian matrices returns real eigenvalues
print("Eigenvalues calculated.")

plt.figure(figsize=(12, 5))

plt.subplot(1, 2, 1)
plt.hist(eigenvalues, bins=50, density=True, alpha=0.7, color='skyblue', edgecolor='black')
plt.title(f'Spectral Density (N={N}, q={q})')
plt.xlabel('Energy E / J')
plt.ylabel('Probability Density')
plt.grid(True, linestyle='--', alpha=0.6)

# Level spacing statistics for quantum chaos (GUE for complex Hermitian H)
sorted_eigenvalues = np.sort(eigenvalues)
level_spacings = np.diff(sorted_eigenvalues)

# Normalize spacings by their mean
mean_spacing = np.mean(level_spacings)
normalized_spacings = level_spacings / mean_spacing if mean_spacing != 0 else level_spacings

plt.subplot(1, 2, 2)
plt.hist(normalized_spacings, bins=np.linspace(0, 3, 50), density=True, alpha=0.7, color='lightcoral', edgecolor='black')
plt.title('Normalized Level Spacing Distribution')
plt.xlabel('s / <s_mean>')
plt.ylabel('Probability Density')
plt.grid(True, linestyle='--', alpha=0.6)
# For N=20 and a complex Hermitian Hamiltonian, we expect Gaussian Unitary Ensemble (GUE) statistics,
# which indicates quantum chaotic behavior. This is a common diagnostic for SYK.

plt.tight_layout()
plt.show()

# --- (2) OTOC C(t) = <[V(t),W(0)]^2> and (3) Lyapunov exponent lambda_L and Chaos Bound ---
print("Calculating OTOC...")

# Operators for OTOC
gamma_V = majorana_ops[V_op_idx]
gamma_W = majorana_ops[W_op_idx]

# Thermal density matrix rho = exp(-beta H) / Z
rho_unnorm = la.expm(-beta * H)
Z = np.trace(rho_unnorm)
rho = rho_unnorm / Z

otoc_values = []

for t in t_points:
    # Time evolution operator U(t) = exp(iHt)
    U_t = la.expm(1j * H * t)
    
    # Evolved operator V(t) = U(t) V U(t)^dagger
    Vt = U_t @ gamma_V @ U_t.conj().T
    
    # Commutator [V(t), W(0)]
    commutator = Vt @ gamma_W - gamma_W @ Vt
    
    # [V(t), W(0)]^2
    commutator_squared = commutator @ commutator
    
    # C(t) = Tr(rho * [V(t), W(0)]^2)
    otoc_val = np.real(np.trace(rho @ commutator_squared))
    otoc_values.append(otoc_val)

otoc_values = np.array(otoc_values)

plt.figure(figsize=(10, 6))
plt.plot(t_points * J, otoc_values, label='OTOC C(t)') # Scale time by J for unit consistency
plt.yscale('log') # OTOC typically grows exponentially
plt.xlabel('Time tJ')
plt.ylabel('C(t) (log scale)')
plt.title(f'Out-of-Time-Ordered Correlator (N={N}, q={q}, T={T/J:.2f}J)')
plt.grid(True, linestyle='--', alpha=0.6)

# Extract Lyapunov exponent (lambda_L) from the exponential growth phase
# This is a heuristic fit. The chosen range is often system-dependent.
# We'll fit the log of C(t) assuming C(t) ~ A * exp(lambda_L * t) in the chaotic regime.
fit_start_idx = num_t_points // 10 # Start fitting after initial oscillations
fit_end_idx = num_t_points // 2   # End before saturation

if fit_start_idx >= fit_end_idx or otoc_values[fit_start_idx:fit_end_idx].min() <= 0:
    print("Warning: Insufficient range or non-positive values for log-linear fit. Skipping Lyapunov exponent calculation.")
    lambda_L = np.nan
else:
    log_otoc = np.log(otoc_values[fit_start_idx:fit_end_idx])
    fit_times = t_points[fit_start_idx:fit_end_idx]

    try:
        # np.polyfit returns coefficients [slope, intercept] for log_otoc = slope * t + intercept
        slope, intercept = np.polyfit(fit_times, log_otoc, 1)
        lambda_L = slope
        
        plt.plot(fit_times * J, np.exp(slope * fit_times + intercept), '--r', label=f'Fit: $\\lambda_L$ = {lambda_L/J:.3f} J')
        print(f"Extracted Lyapunov exponent (lambda_L): {lambda_L/J:.3f} J")

        # --- (3) Verify Chaos Bound ---
        # Chaos bound: lambda_L <= 2 * pi * T / hbar. Assuming hbar = 1.
        chaos_bound = 2 * np.pi * T
        print(f"Chaos bound (2 * pi * T): {chaos_bound/J:.3f} J")
        
        if lambda_L <= chaos_bound:
            print(f"Chaos bound verified: {lambda_L/J:.3f} J <= {chaos_bound/J:.3f} J")
        else:
            print(f"Chaos bound NOT verified: {lambda_L/J:.3f} J > {chaos_bound/J:.3f} J. This might be due to finite N effects, fitting range, or statistical fluctuations for a single realization.")
            
    except np.linalg.LinAlgError:
        print("Warning: Linear regression failed. Skipping Lyapunov exponent calculation.")
        lambda_L = np.nan
    
plt.legend()
plt.show()

print("SYK model simulation complete.")