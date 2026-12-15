import numpy as np
from scipy.linalg import expm
import json

def get_pauli_matrices():
    """Returns the Pauli matrices sigma_x, sigma_y, sigma_z."""
    sigma_x = np.array([[0, 1], [1, 0]], dtype=complex)
    sigma_y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sigma_z = np.array([[1, 0], [0, -1]], dtype=complex)
    return sigma_x, sigma_y, sigma_z

def verify_su2_algebra(sigma_i, sigma_j, sigma_k, eps_ijk):
    """Verifies [sigma_i, sigma_j] = 2i eps_ijk sigma_k"""
    commutator = np.dot(sigma_i, sigma_j) - np.dot(sigma_j, sigma_i)
    expected = 2j * eps_ijk * sigma_k
    return np.allclose(commutator, expected)

def rotation_operator(n_vec, theta):
    """Builds rotation operator R_n(theta) = exp(-i theta n.sigma / 2)"""
    sigma_x, sigma_y, sigma_z = get_pauli_matrices()
    n_dot_sigma = n_vec[0] * sigma_x + n_vec[1] * sigma_y + n_vec[2] * sigma_z
    return expm(-1j * theta * n_dot_sigma / 2.0)

def calculate_expectation(state, operator):
    """Calculates <psi|O|psi>"""
    return np.dot(state.conj().T, np.dot(operator, state)).real[0, 0]

def build_singlet_state():
    """Builds the singlet state |psi-> = (|up down> - |down up>) / sqrt(2)"""
    # |up> = [1, 0]^T, |down> = [0, 1]^T
    up_down = np.array([0, 1, 0, 0]).reshape(4, 1) # Tensor product of |up> and |down>
    down_up = np.array([0, 0, 1, 0]).reshape(4, 1)
    return (up_down - down_up) / np.sqrt(2)

def verify_total_spin_zero(singlet):
    """Verifies S_total^2 |singlet> = 0"""
    sigma_x, sigma_y, sigma_z = get_pauli_matrices()
    I = np.eye(2)
    
    # S = (hbar/2) sigma, we set hbar=1
    S1x = np.kron(sigma_x/2, I)
    S1y = np.kron(sigma_y/2, I)
    S1z = np.kron(sigma_z/2, I)
    
    S2x = np.kron(I, sigma_x/2)
    S2y = np.kron(I, sigma_y/2)
    S2z = np.kron(I, sigma_z/2)
    
    Sx = S1x + S2x
    Sy = S1y + S2y
    Sz = S1z + S2z
    
    S2_total = np.dot(Sx, Sx) + np.dot(Sy, Sy) + np.dot(Sz, Sz)
    
    result = np.dot(S2_total, singlet)
    return np.allclose(result, np.zeros((4, 1)))

def run_lambda():
    sigma_x, sigma_y, sigma_z = get_pauli_matrices()
    
    su2_verified = (
        verify_su2_algebra(sigma_x, sigma_y, sigma_z, 1.0) and
        verify_su2_algebra(sigma_y, sigma_z, sigma_x, 1.0) and
        verify_su2_algebra(sigma_z, sigma_x, sigma_y, 1.0)
    )
    
    singlet = build_singlet_state()
    spin_zero_verified = verify_total_spin_zero(singlet)
    
    # Rotation test
    R = rotation_operator([0, 0, 1], np.pi)
    
    # Random state expectation
    state = np.array([[1], [1j]]) / np.sqrt(2)
    exp_z = calculate_expectation(state, sigma_z)
    
    return {
        "lambda_id": "bounty_051_spin_systems_su2",
        "su2_algebra_verified": bool(su2_verified),
        "singlet_spin_zero_verified": bool(spin_zero_verified),
        "rotation_operator_pi_sz_trace": float(np.trace(R).real),
        "expectation_sz_random_state": float(exp_z)
    }

if __name__ == "__main__":
    result = run_lambda()
    print(json.dumps(result, indent=2))
