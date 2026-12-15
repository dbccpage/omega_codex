"""
--- yaml
title: bounty_001_hilbert_space
file_name: bounty_001_hilbert_space.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/hardened_lambdas/bounty_001_hilbert_space.py
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
---
"""

import numpy as np
from typing import List, Tuple

class HilbertSpace:
    """1. Generic HilbertSpace enforcing dimensionality."""
    def __init__(self, n: int, state: np.ndarray):
        if state.shape != (n, 1):
            raise ValueError(f"State must be column vector of dimension {n}")
        self.n = n
        self.state = state

    @staticmethod
    def gram_schmidt(basis: List[np.ndarray]) -> List[np.ndarray]:
        """8. Gram-Schmidt orthonormalization preserving numerical stability."""
        ortho = []
        for v in basis:
            u = v.copy()
            for e in ortho:
                # Inner product: <e|u> = e^H * u
                proj = np.dot(e.conj().T, u) * e
                u = u - proj
            norm = np.linalg.norm(u)
            if norm > 1e-12:
                ortho.append(u / norm)
        return ortho

    @staticmethod
    def verify_completeness(basis: List[np.ndarray]) -> bool:
        """9. Verify completeness relation Σ|n⟩⟨n| = I for a given basis."""
        if not basis:
            return False
        n = basis[0].shape[0]
        sum_outer = np.zeros((n, n), dtype=complex)
        for v in basis:
            sum_outer += v @ v.conj().T
        identity = np.eye(n, dtype=complex)
        return np.linalg.norm(sum_outer - identity) < 1e-10


class DensityMatrix:
    def __init__(self, rho: np.ndarray):
        if rho.shape[0] != rho.shape[1]:
            raise ValueError("Density matrix must be square.")
        self.rho = rho
        self.dim = rho.shape[0]

    def tensor_product(self, other: 'DensityMatrix') -> 'DensityMatrix':
        """2. Build tensor product ⊗ for composite systems with automatic dimension calculation."""
        return DensityMatrix(np.kron(self.rho, other.rho))

    def partial_trace_b(self, dim_a: int, dim_b: int) -> 'DensityMatrix':
        """3. Partial trace over subsystem B in a bipartite system ρ_AB → ρ_A."""
        if self.dim != dim_a * dim_b:
            raise ValueError("Dimension mismatch")
        
        rho_tensor = self.rho.reshape(dim_a, dim_b, dim_a, dim_b)
        rho_a = np.trace(rho_tensor, axis1=1, axis2=3)
        return DensityMatrix(rho_a)

    def is_pure(self) -> bool:
        """4. Verify that Tr(ρ²) ≤ 1 for any density matrix (purity bound)."""
        tr_rho2 = np.trace(self.rho @ self.rho).real
        return tr_rho2 <= 1.0 + 1e-10

    def purity(self) -> float:
        return np.trace(self.rho @ self.rho).real

    def von_neumann_entropy(self) -> float:
        """6. Calculate von Neumann entropy S(ρ) = -Tr(ρ log ρ) handling the 0·log(0) case."""
        eigenvalues = np.linalg.eigvalsh(self.rho)
        s = 0.0
        for val in eigenvalues:
            if val > 1e-12:
                s -= val * np.log2(val)
        return s

    def is_projector(self) -> bool:
        """7. Build projector algebra: verify P² = P for projection operators."""
        p2 = self.rho @ self.rho
        return np.linalg.norm(self.rho - p2) < 1e-10


def schmidt_decomposition(state: np.ndarray, dim_a: int, dim_b: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """5. Schmidt decomposition for bipartite pure states."""
    if state.size != dim_a * dim_b:
        raise ValueError("Dimension mismatch")
    
    psi_mat = state.reshape(dim_a, dim_b)
    U, S, Vh = np.linalg.svd(psi_mat, full_matrices=False)
    return S, U, Vh


class BlochSphere:
    """10. Implement the Bloch sphere representation for qubit states with round-trip verification."""
    
    SIGMA_X = np.array([[0, 1], [1, 0]], dtype=complex)
    SIGMA_Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    SIGMA_Z = np.array([[1, 0], [0, -1]], dtype=complex)

    @staticmethod
    def state_to_bloch(state: np.ndarray) -> Tuple[float, float, float]:
        rho = state @ state.conj().T
        rx = np.trace(rho @ BlochSphere.SIGMA_X).real
        ry = np.trace(rho @ BlochSphere.SIGMA_Y).real
        rz = np.trace(rho @ BlochSphere.SIGMA_Z).real
        return rx, ry, rz

    @staticmethod
    def bloch_to_density_matrix(rx: float, ry: float, rz: float) -> np.ndarray:
        identity = np.eye(2, dtype=complex)
        rho = 0.5 * (identity + rx * BlochSphere.SIGMA_X + ry * BlochSphere.SIGMA_Y + rz * BlochSphere.SIGMA_Z)
        return rho

    @staticmethod
    def verify_round_trip(state: np.ndarray) -> bool:
        rx, ry, rz = BlochSphere.state_to_bloch(state)
        rho_rebuilt = BlochSphere.bloch_to_density_matrix(rx, ry, rz)
        rho_orig = state @ state.conj().T
        return np.linalg.norm(rho_orig - rho_rebuilt) < 1e-10

if __name__ == "__main__":
    print("Hardened Lambda 001 - Hilbert Space Foundations Local Checks.")
    # Quick structural tests
    psi = np.array([[1.0], [0.0]], dtype=complex)
    hs = HilbertSpace(2, psi)
    assert BlochSphere.verify_round_trip(psi), "Bloch round trip failed"
    print("All checks passed.")
