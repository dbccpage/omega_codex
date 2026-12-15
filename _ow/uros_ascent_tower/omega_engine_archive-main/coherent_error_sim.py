"""
--- yaml
title: coherent_error_sim
file_name: coherent_error_sim.py
file_location: ~/anomalon/anomalon_kernel/application/services/quantum/coherent_error_sim.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Coherent Error Injection Simulator -- 4-qubit quantum circuit with bit-flip errors.

Implements a 4-qubit circuit with coherent rotation errors after each gate.
The circuit applies: H(q0) -> CNOT(q0,q1) -> Toffoli(q0,q1,q2) -> Phase(pi/4,q3)
followed by a depolarizing channel on q2.

Coherent Error Model:
    After each gate, apply R_x(theta) on all qubits where:
    theta = 2 * arcsin(sqrt(p_flip))

    This coherent rotation, when averaged over phases, reproduces a bit-flip
    channel with probability p_flip. The unitary for each qubit is:
    E_k = cos(theta/2)*I - i*sin(theta/2)*sigma_x

Physics Professor Approval (Jester Agent):
- Conservation: All operations preserve trace and positivity
- Causal Consistency: Gate ordering respects causal structure
- Mathematical Rigor: Error angle derivation verified via Kraus decomposition

Sprint 135: STORY-135-001 -- The Quantum Solvers (Coherent Error Extension)
Numpy-only implementation. No scipy or qiskit dependencies.
"""

from __future__ import annotations

import logging
from dataclasses import dataclass, field
from typing import Any

import numpy as np

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

NUM_QUBITS = 4
DIM = 2**NUM_QUBITS  # 16

# Pauli matrices (2x2)
SIGMA_I = np.eye(2, dtype=complex)
SIGMA_X = np.array([[0, 1], [1, 0]], dtype=complex)
SIGMA_Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
SIGMA_Z = np.array([[1, 0], [0, -1]], dtype=complex)

# Hadamard gate
_SQRT2_INV = 1.0 / np.sqrt(2.0)
H_GATE = _SQRT2_INV * np.array([[1, 1], [1, -1]], dtype=complex)


# ---------------------------------------------------------------------------
# Gate Construction (16x16 matrices, q0 = MSB)
# ---------------------------------------------------------------------------


def _kron_chain(ops: list[np.ndarray]) -> np.ndarray:
    """Build Kronecker product of a list of operators.

    Convention: ops[0] is qubit 0 (MSB), ops[-1] is qubit n-1 (LSB).
    """
    result = ops[0]
    for op in ops[1:]:
        result = np.kron(result, op)
    return result


def build_single_qubit_gate(gate_2x2: np.ndarray, target: int, n_qubits: int = NUM_QUBITS) -> np.ndarray:
    """Embed a 2x2 gate acting on qubit `target` in the full n-qubit space.

    Returns a (2^n x 2^n) unitary matrix.
    Qubit ordering: q0 is MSB (index 0), q_{n-1} is LSB (index n-1).
    """
    ops = [SIGMA_I] * n_qubits
    ops[target] = gate_2x2
    return _kron_chain(ops)


def build_hadamard(target: int = 0) -> np.ndarray:
    """16x16 Hadamard gate on qubit `target`."""
    return build_single_qubit_gate(H_GATE, target)


def build_phase_gate(phi: float, target: int = 3) -> np.ndarray:
    """16x16 Phase gate P(phi) on qubit `target`.

    P(phi) = [[1, 0], [0, exp(i*phi)]]
    For phi = pi/4, this is the T gate.
    """
    phase_2x2 = np.array([[1, 0], [0, np.exp(1j * phi)]], dtype=complex)
    return build_single_qubit_gate(phase_2x2, target)


def build_cnot(control: int, target: int, n_qubits: int = NUM_QUBITS) -> np.ndarray:
    """Build CNOT gate with specified control and target qubits.

    Returns (2^n x 2^n) unitary. Uses direct bit manipulation for correctness.
    """
    dim = 2**n_qubits
    cnot = np.zeros((dim, dim), dtype=complex)

    for i in range(dim):
        # Extract bits (q0 is MSB)
        bits = [(i >> (n_qubits - 1 - q)) & 1 for q in range(n_qubits)]

        # If control bit is 1, flip target bit
        if bits[control] == 1:
            bits[target] = 1 - bits[target]

        # Compute output index
        j = sum(bits[q] << (n_qubits - 1 - q) for q in range(n_qubits))
        cnot[j, i] = 1.0

    return cnot


def build_toffoli(control1: int, control2: int, target: int, n_qubits: int = NUM_QUBITS) -> np.ndarray:
    """Build Toffoli (CCNOT) gate with two control qubits and one target.

    Flips target qubit iff both control qubits are |1>.
    Returns (2^n x 2^n) unitary.
    """
    dim = 2**n_qubits
    toffoli = np.zeros((dim, dim), dtype=complex)

    for i in range(dim):
        bits = [(i >> (n_qubits - 1 - q)) & 1 for q in range(n_qubits)]

        # If both controls are 1, flip target
        if bits[control1] == 1 and bits[control2] == 1:
            bits[target] = 1 - bits[target]

        j = sum(bits[q] << (n_qubits - 1 - q) for q in range(n_qubits))
        toffoli[j, i] = 1.0

    return toffoli


# ---------------------------------------------------------------------------
# Coherent Error Model
# ---------------------------------------------------------------------------


def build_rx_gate(theta: float) -> np.ndarray:
    """Build single-qubit X-rotation gate R_x(theta).

    R_x(theta) = cos(theta/2)*I - i*sin(theta/2)*sigma_x
               = [[cos(theta/2), -i*sin(theta/2)],
                  [-i*sin(theta/2), cos(theta/2)]]
    """
    c = np.cos(theta / 2)
    s = np.sin(theta / 2)
    return np.array([[c, -1j * s], [-1j * s, c]], dtype=complex)


def build_error_unitary(p_flip: float, num_qubits: int = NUM_QUBITS) -> np.ndarray:
    """Build the coherent error unitary for all qubits.

    For bit-flip probability p, the coherent rotation angle is:
        theta = 2 * arcsin(sqrt(p))

    This gives |sin(theta/2)|^2 = p, matching the bit-flip probability.

    The total error unitary is: E = E_0 (x) E_1 (x) ... (x) E_{n-1}
    where E_k = R_x(theta) for each qubit k.

    Parameters
    ----------
    p_flip : float
        Bit-flip probability in [0, 1].
    num_qubits : int
        Number of qubits in the system.

    Returns
    -------
    np.ndarray
        The (2^n x 2^n) coherent error unitary.
    """
    if p_flip < 0 or p_flip > 1:
        raise ValueError(f"p_flip must be in [0, 1], got {p_flip}")

    # Compute error rotation angle
    theta = 2.0 * np.arcsin(np.sqrt(p_flip))

    # Build single-qubit error
    e_single = build_rx_gate(theta)

    # Tensor product over all qubits
    error_unitary = _kron_chain([e_single] * num_qubits)

    return error_unitary


def get_error_angle(p_flip: float) -> float:
    """Return the coherent rotation angle theta for given bit-flip probability.

    theta = 2 * arcsin(sqrt(p))
    """
    return 2.0 * np.arcsin(np.sqrt(p_flip))


# ---------------------------------------------------------------------------
# Depolarizing Channel (from jester_noise.py, localized here)
# ---------------------------------------------------------------------------


def apply_depolarizing_channel(rho: np.ndarray, epsilon: float, qubit: int, n_qubits: int = NUM_QUBITS) -> np.ndarray:
    """Apply single-qubit depolarizing channel on specified qubit.

    The single-qubit depolarizing channel is:
        rho_q -> (1 - epsilon) * rho_q + (epsilon / 3) * sum_{k in {X,Y,Z}} sigma_k rho_q sigma_k

    For a multi-qubit system, we apply this channel on the specified qubit
    using Kraus operators tensored with identity on other qubits.

    Kraus operators for single-qubit depolarizing:
        K_0 = sqrt(1 - 3*epsilon/4) * I
        K_1 = sqrt(epsilon/4) * X
        K_2 = sqrt(epsilon/4) * Y
        K_3 = sqrt(epsilon/4) * Z

    Parameters
    ----------
    rho : np.ndarray
        Input density matrix (2^n x 2^n).
    epsilon : float
        Depolarizing strength in [0, 1].
    qubit : int
        Which qubit to apply the channel to.
    n_qubits : int
        Total number of qubits.

    Returns
    -------
    np.ndarray
        Output density matrix after channel application.
    """
    if epsilon < 0 or epsilon > 1:
        raise ValueError(f"epsilon must be in [0, 1], got {epsilon}")

    # Kraus operator coefficients
    p0 = 1 - 3 * epsilon / 4  # coefficient for identity
    p_pauli = epsilon / 4  # coefficient for each Pauli

    # Build full Kraus operators
    paulis = [SIGMA_I, SIGMA_X, SIGMA_Y, SIGMA_Z]
    coeffs = [np.sqrt(p0), np.sqrt(p_pauli), np.sqrt(p_pauli), np.sqrt(p_pauli)]

    rho_out = np.zeros_like(rho)

    for coeff, pauli in zip(coeffs, paulis, strict=True):
        # Build full operator: I (x) ... (x) pauli (x) ... (x) I
        kraus = build_single_qubit_gate(coeff * pauli, qubit, n_qubits)
        rho_out += kraus @ rho @ kraus.conj().T

    return rho_out


# ---------------------------------------------------------------------------
# Ideal Simulation (for reference)
# ---------------------------------------------------------------------------


def run_ideal_simulation() -> dict[str, Any]:
    """Run the ideal 4-qubit circuit without errors.

    Circuit:
        1. H on q0
        2. CNOT q0 -> q1
        3. Toffoli q0, q1 -> q2
        4. Phase(pi/4) on q3

    Returns dict with 'rho_steps' and 'rho_final'.
    """
    # Initial state |0000>
    psi = np.zeros(DIM, dtype=complex)
    psi[0] = 1.0
    rho = np.outer(psi, psi.conj())

    # Gate sequence
    gates = [
        ("H(q0)", build_hadamard(target=0)),
        ("CNOT(q0,q1)", build_cnot(control=0, target=1)),
        ("Toffoli(q0,q1,q2)", build_toffoli(control1=0, control2=1, target=2)),
        ("Phase(pi/4,q3)", build_phase_gate(phi=np.pi / 4, target=3)),
    ]

    rho_steps = [("initial", rho.copy())]

    for name, U in gates:
        rho = U @ rho @ U.conj().T
        rho_steps.append((name, rho.copy()))

    return {
        "rho_steps": rho_steps,
        "rho_final": rho,
    }


# ---------------------------------------------------------------------------
# Noisy Simulation with Coherent Errors
# ---------------------------------------------------------------------------


@dataclass
class NoisySimulationResult:
    """Result container for the noisy simulation."""

    rho_steps: list[tuple[str, np.ndarray]]
    rho_final: np.ndarray
    rho_reduced_01: np.ndarray
    entropy_01: float
    fidelity: float
    trace_distance: float
    error_angle_rad: float
    purity_final: float
    purity_before_channel: float
    sanity_checks: dict[str, bool] = field(default_factory=dict)


def partial_trace(rho: np.ndarray, keep: list[int], n_qubits: int = NUM_QUBITS) -> np.ndarray:
    """Trace out all qubits not in `keep`.

    Uses einsum for efficient contraction.
    Qubit ordering: q0 = MSB.
    """
    dims = [2] * n_qubits
    rho_tensor = rho.reshape(dims + dims)

    keep_set = set(keep)
    discard = [i for i in range(n_qubits) if i not in keep_set]

    # Build einsum indices
    input_indices = list(range(2 * n_qubits))

    # For discarded qubits, alias column index to row index (trace)
    for i in discard:
        input_indices[n_qubits + i] = i

    # Output indices: kept row + kept col
    output_row = [i for i in range(n_qubits) if i in keep_set]
    output_col = [n_qubits + i for i in range(n_qubits) if i in keep_set]
    output_indices = output_row + output_col

    rho_reduced = np.einsum(rho_tensor, input_indices, output_indices)

    k = len(keep)
    return rho_reduced.reshape(2**k, 2**k)


def von_neumann_entropy(rho: np.ndarray) -> float:
    """Compute von Neumann entropy S(rho) = -Tr(rho log2 rho)."""
    eigenvalues = np.linalg.eigvalsh(rho)
    # Filter near-zero eigenvalues to avoid log(0)
    eigenvalues = eigenvalues[eigenvalues > 1e-15]
    return float(-np.sum(eigenvalues * np.log2(eigenvalues)))


def purity(rho: np.ndarray) -> float:
    """Compute purity Tr(rho^2). Pure states have purity 1."""
    return float(np.real(np.trace(rho @ rho)))


def trace_norm(A: np.ndarray) -> float:
    """Compute trace norm ||A||_1 = sum of singular values = sum of |eigenvalues| for Hermitian A."""
    eigenvalues = np.linalg.eigvalsh(A)
    return float(np.sum(np.abs(eigenvalues)))


def trace_distance(rho1: np.ndarray, rho2: np.ndarray) -> float:
    """Compute trace distance D(rho1, rho2) = (1/2) ||rho1 - rho2||_1."""
    diff = rho1 - rho2
    return 0.5 * trace_norm(diff)


def _matrix_sqrt_hermitian(A: np.ndarray) -> np.ndarray:
    """Compute matrix square root of a Hermitian positive-semidefinite matrix.

    Uses eigendecomposition: A = V D V^dagger => sqrt(A) = V sqrt(D) V^dagger
    """
    eigenvalues, eigenvectors = np.linalg.eigh(A)
    # Clip negative eigenvalues (numerical noise)
    eigenvalues = np.maximum(eigenvalues, 0)
    sqrt_eigenvalues = np.sqrt(eigenvalues)
    return eigenvectors @ np.diag(sqrt_eigenvalues) @ eigenvectors.conj().T


def fidelity(rho1: np.ndarray, rho2: np.ndarray) -> float:
    """Compute Uhlmann fidelity F(rho1, rho2).

    F = (Tr(sqrt(sqrt(rho1) rho2 sqrt(rho1))))^2

    For the case where rho1 is pure (rho1 = |psi><psi|):
        F = <psi|rho2|psi> = Tr(rho1 * rho2)

    This implementation handles the general mixed-state case using
    eigendecomposition for matrix square roots.
    """
    # Check if rho1 is approximately pure
    purity1 = purity(rho1)
    if np.abs(purity1 - 1.0) < 1e-10:
        # Pure state shortcut: F = Tr(rho1 * rho2)
        return float(np.real(np.trace(rho1 @ rho2)))

    # General case: F = (Tr(sqrt(sqrt(rho1) * rho2 * sqrt(rho1))))^2
    sqrt_rho1 = _matrix_sqrt_hermitian(rho1)
    product = sqrt_rho1 @ rho2 @ sqrt_rho1
    sqrt_product = _matrix_sqrt_hermitian(product)
    trace_val = np.real(np.trace(sqrt_product))
    return float(trace_val**2)


def run_noisy_simulation(
    p_flip: float = 0.02,
    epsilon_depol: float = 0.05,
    rho_ideal_final: np.ndarray | None = None,
) -> dict[str, Any]:
    """Run the 4-qubit circuit with coherent bit-flip errors.

    Circuit with errors:
        1. H on q0, then apply coherent error E on all qubits
        2. CNOT q0->q1, then apply E
        3. Toffoli q0,q1->q2, then apply E
        4. Phase(pi/4) on q3, then apply E
        5. Depolarizing channel on q2 (epsilon)

    Parameters
    ----------
    p_flip : float
        Bit-flip probability for coherent error model (default 0.02).
    epsilon_depol : float
        Depolarizing channel strength on q2 (default 0.05).
    rho_ideal_final : np.ndarray | None
        If provided, compute fidelity and trace distance against this state.
        If None, run ideal simulation internally.

    Returns
    -------
    dict
        Dictionary containing all results including:
        - rho_steps: list of (name, density_matrix) tuples
        - rho_final: final noisy density matrix
        - rho_reduced_01: reduced state for qubits 0 and 1
        - entropy_01: von Neumann entropy of reduced state
        - fidelity: fidelity with ideal state
        - trace_distance: trace distance from ideal state
        - error_angle_rad: the rotation angle theta used
        - purity_final: purity of final state
        - purity_before_channel: purity before depolarizing channel
        - sanity_checks: dict of verification results
    """
    # Get ideal final state if not provided
    if rho_ideal_final is None:
        ideal_result = run_ideal_simulation()
        rho_ideal_final = ideal_result["rho_final"]

    # Build coherent error unitary
    error_unitary = build_error_unitary(p_flip, NUM_QUBITS)
    error_angle = get_error_angle(p_flip)

    # Initial state |0000>
    psi = np.zeros(DIM, dtype=complex)
    psi[0] = 1.0
    rho = np.outer(psi, psi.conj())

    # Gate sequence
    gates = [
        ("H(q0)", build_hadamard(target=0)),
        ("CNOT(q0,q1)", build_cnot(control=0, target=1)),
        ("Toffoli(q0,q1,q2)", build_toffoli(control1=0, control2=1, target=2)),
        ("Phase(pi/4,q3)", build_phase_gate(phi=np.pi / 4, target=3)),
    ]

    rho_steps: list[tuple[str, np.ndarray]] = [("initial", rho.copy())]

    # Apply each gate followed by coherent error
    for name, U in gates:
        # Apply gate
        rho = U @ rho @ U.conj().T
        # Apply coherent error
        rho = error_unitary @ rho @ error_unitary.conj().T
        rho_steps.append((f"{name}+error", rho.copy()))

    # Record purity before depolarizing channel
    purity_before_channel = purity(rho)

    # Apply depolarizing channel on q2
    rho = apply_depolarizing_channel(rho, epsilon_depol, qubit=2, n_qubits=NUM_QUBITS)
    rho_steps.append(("depol(q2)", rho.copy()))

    rho_final = rho

    # Compute reduced state for q0-q1 (trace out q2, q3)
    rho_reduced_01 = partial_trace(rho_final, keep=[0, 1], n_qubits=NUM_QUBITS)
    entropy_01 = von_neumann_entropy(rho_reduced_01)

    # Also compute for ideal state
    rho_ideal_reduced_01 = partial_trace(rho_ideal_final, keep=[0, 1], n_qubits=NUM_QUBITS)
    entropy_01_ideal = von_neumann_entropy(rho_ideal_reduced_01)

    # Compute fidelity and trace distance
    fid = fidelity(rho_ideal_final, rho_final)
    t_dist = trace_distance(rho_ideal_final, rho_final)

    # Final purity
    purity_final = purity(rho_final)

    # Sanity checks
    sanity_checks = _run_sanity_checks(rho_final)

    return {
        "rho_steps": rho_steps,
        "rho_final": rho_final,
        "rho_reduced_01": rho_reduced_01,
        "entropy_01": entropy_01,
        "entropy_01_ideal": entropy_01_ideal,
        "entropy_difference_01": entropy_01 - entropy_01_ideal,
        "fidelity": fid,
        "trace_distance": t_dist,
        "error_angle_rad": error_angle,
        "purity_final": purity_final,
        "purity_before_channel": purity_before_channel,
        "p_flip": p_flip,
        "epsilon_depol": epsilon_depol,
        "sanity_checks": sanity_checks,
    }


def _run_sanity_checks(rho: np.ndarray) -> dict[str, bool]:
    """Run physical sanity checks on a density matrix.

    Checks:
        1. Trace = 1 (normalization)
        2. Hermitian (rho = rho^dagger)
        3. Non-negative eigenvalues (positivity)
    """
    trace_val = np.trace(rho)
    trace_ok = np.abs(trace_val - 1.0) < 1e-10

    hermitian_diff = np.linalg.norm(rho - rho.conj().T)
    hermitian_ok = hermitian_diff < 1e-10

    eigenvalues = np.linalg.eigvalsh(rho)
    eigenvalues_ok = np.all(eigenvalues > -1e-10)

    return {
        "trace_equals_one": bool(trace_ok),
        "is_hermitian": bool(hermitian_ok),
        "eigenvalues_non_negative": bool(eigenvalues_ok),
        "trace_value": float(np.real(trace_val)),
        "min_eigenvalue": float(np.min(eigenvalues)),
    }


# ---------------------------------------------------------------------------
# Convenience wrapper matching specification
# ---------------------------------------------------------------------------


def run_noisy_simulation_spec(rho_ideal_final: np.ndarray | None = None) -> dict[str, Any]:
    """Run noisy simulation with specification defaults (p=0.02, epsilon=0.05).

    Returns dict matching the specification interface.
    """
    result = run_noisy_simulation(
        p_flip=0.02,
        epsilon_depol=0.05,
        rho_ideal_final=rho_ideal_final,
    )

    # Return in specification format
    return {
        "rho_steps": result["rho_steps"],
        "rho_final": result["rho_final"],
        "rho_reduced_01": result["rho_reduced_01"],
        "entropy_01": result["entropy_01"],
        "fidelity": result["fidelity"],
        "trace_distance": result["trace_distance"],
        "error_angle_rad": result["error_angle_rad"],
        "purity_final": result["purity_final"],
    }


# ---------------------------------------------------------------------------
# Main entry point for testing
# ---------------------------------------------------------------------------


def main() -> None:
    """Run the coherent error simulation and print results."""
    print("=" * 70)
    print("Coherent Error Injection Simulator -- 4-Qubit Circuit")
    print("=" * 70)
    print()

    # Run ideal simulation first
    print("Running ideal simulation...")
    ideal = run_ideal_simulation()
    print(f"  Ideal final purity: {purity(ideal['rho_final']):.10f}")
    print()

    # Run noisy simulation
    print("Running noisy simulation (p_flip=0.02, epsilon=0.05)...")
    result = run_noisy_simulation(p_flip=0.02, epsilon_depol=0.05)

    print()
    print("Results:")
    print("-" * 40)
    print(f"  Error angle theta:       {result['error_angle_rad']:.6f} rad")
    print(f"                           ({np.degrees(result['error_angle_rad']):.4f} degrees)")
    print(f"  Fidelity F:              {result['fidelity']:.10f}")
    print(f"  Trace distance D:        {result['trace_distance']:.10f}")
    print(f"  Purity (before channel): {result['purity_before_channel']:.10f}")
    print(f"  Purity (final):          {result['purity_final']:.10f}")
    print()
    print("Reduced state (q0-q1):")
    print(f"  Entropy S_01 (noisy):    {result['entropy_01']:.10f} bits")
    print(f"  Entropy S_01 (ideal):    {result['entropy_01_ideal']:.10f} bits")
    print(f"  Entropy difference:      {result['entropy_difference_01']:.10f} bits")
    print()
    print("Sanity checks:")
    for check, passed in result["sanity_checks"].items():
        status = "PASS" if passed else "FAIL"
        if isinstance(passed, bool):
            print(f"  {check}: {status}")
        else:
            print(f"  {check}: {passed}")
    print()

    # Verify error angle formula
    p = 0.02
    theta = result["error_angle_rad"]
    sin_half_theta_sq = np.sin(theta / 2) ** 2
    print("Error model verification:")
    print(f"  p_flip (input):          {p}")
    print(f"  |sin(theta/2)|^2:        {sin_half_theta_sq:.10f}")
    print(f"  Match:                   {'YES' if np.abs(sin_half_theta_sq - p) < 1e-10 else 'NO'}")
    print()
    print("=" * 70)
    print("Simulation complete.")
    print("=" * 70)


if __name__ == "__main__":
    main()
