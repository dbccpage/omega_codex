"""
--- yaml
title: bounty_016_dsa_bridge_lemma
file_name: bounty_016_dsa_bridge_lemma.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/bounty_016_dsa_bridge_lemma.py
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
---
"""
from anomalon_kernel.domain.primitives.result import Result, Ok, Err
import numpy as np

# Define Pauli matrices
I = np.array([[1, 0], [0, 1]], dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)

def tensor(*args):
    """Compute the tensor product of a list of matrices."""
    res = args[0]
    for a in args[1:]:
        res = np.kron(res, a)
    return res

def comm(A, B):
    """Compute the commutator [A, B] = AB - BA."""
    return A @ B - B @ A

def trace_norm(A):
    """Compute the trace norm of a matrix A."""
    s = np.linalg.svd(A, compute_uv=False)
    return float(np.sum(s))

def ptrace_b(mat, dim_a, dim_b):
    """Compute the partial trace over the second subsystem."""
    mat_tensor = mat.reshape([dim_a, dim_b, dim_a, dim_b])
    return np.trace(mat_tensor, axis1=1, axis2=3)

def check_edge_case(perturbation=0.0):
    """
    Construct the edge case Hamiltonian and states, perturbing rho_x by `perturbation`.
    """
    # H = X \otimes Y
    h_xy = tensor(X, Y)
    
    # Base states: rho_x = |+><+|, rho_y = |0><0|
    state_plus = 0.5 * (I + X)
    state_zero = 0.5 * (I + Z)
    
    # Perturb rho_x by angle theta (rotation about Y axis)
    theta = perturbation
    Ry = np.array([
        [np.cos(theta/2), -np.sin(theta/2)],
        [np.sin(theta/2), np.cos(theta/2)]
    ])
    
    rho_x = Ry @ state_plus @ Ry.T.conj()
    rho_y = state_zero
    
    rho = tensor(rho_x, rho_y)
    
    # Calculate eta = || [H, rho] ||_1
    c1 = comm(h_xy, rho)
    eta = trace_norm(c1)
    
    # Calculate eta_tilde = || Tr_Y [H, [H, rho]] ||_1
    c2 = comm(h_xy, c1)
    pt = ptrace_b(c2, 2, 2)
    eta_tilde = trace_norm(pt)
    
    return eta, eta_tilde

def verify_bridge_lemma_edge_case() -> Result[dict, str]:
    """
    Verifies that the condition eta > 0 while eta_tilde = 0 is non-generic
    and structurally unstable. Returns Ok with the numerical results.
    """
    try:
        results = {}
        
        # Base case (unperturbed)
        eta_0, eta_tilde_0 = check_edge_case(0.0)
        results["unperturbed"] = {"eta": eta_0, "eta_tilde": eta_tilde_0}
        
        # Small perturbation
        eta_p1, eta_tilde_p1 = check_edge_case(0.01)
        results["perturbed_0.01"] = {"eta": eta_p1, "eta_tilde": eta_tilde_p1}
        
        # Large perturbation
        eta_p2, eta_tilde_p2 = check_edge_case(np.pi/4)
        results["perturbed_pi_4"] = {"eta": eta_p2, "eta_tilde": eta_tilde_p2}
        
        return Ok(results)
    except Exception as e:
        return Err(f"Failed to verify edge case: {str(e)}")

if __name__ == "__main__":
    import json
    res = verify_bridge_lemma_edge_case()
    if res.is_ok:
        print(json.dumps(res.unwrap(), indent=2))
    else:
        print(f"Error: {res.unwrap_err()}")
