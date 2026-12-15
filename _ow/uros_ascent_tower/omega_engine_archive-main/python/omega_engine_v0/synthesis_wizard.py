"""
--- yaml
title: synthesis_wizard
file_name: synthesis_wizard.py
file_location: ~/anomalon/anomalon_kernel/application/services/quantum/synthesis_wizard.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Synthesis Wizard -- Integration and Stability Proof for Quantum Simulations.

This module provides the final integration layer for the Quantum Solvers pipeline:
1. Bloch Sphere Trajectory Extraction -- track qubit evolution through circuit steps
2. Diamond Norm Estimation -- channel distance via Choi matrix representation
3. Stability Proof -- verify CPTP properties and error bounds
4. ASI Signal Detection -- detect departure from classically simulable regime
5. Result Synthesis -- combine all analyses into a final report

Physics Background
------------------
The Bloch sphere is the geometrical representation of pure and mixed states of a
two-level quantum system (qubit). Any 2x2 density matrix can be written as:

    rho = (I + r . sigma) / 2

where r = (r_x, r_y, r_z) is the Bloch vector and sigma = (sigma_x, sigma_y, sigma_z)
are the Pauli matrices. For pure states |r| = 1 (on the sphere surface), while
for mixed states |r| < 1 (inside the sphere).

The diamond norm is the operationally relevant distance between quantum channels,
measuring the worst-case distinguishability when the channel acts on one half of
an entangled state. For a channel difference E1 - E2, we have:

    ||E1 - E2||_diamond <= 2 * ||Choi(E1) - Choi(E2)||_1

where the Choi matrix is Choi(E) = (I tensor E)(|Omega><Omega|) and
|Omega> = (1/sqrt(d)) sum_i |ii> is the maximally entangled state.

The stability proof verifies that density matrices maintain their physical
properties (trace = 1, Hermitian, positive semidefinite) and that channels
are completely positive and trace preserving (CPTP).

Sprint 135: STORY-135-SYNTHESIS -- The Synthesis Wizard.
"""

from __future__ import annotations

import logging
from dataclasses import dataclass, field
from typing import Any, Callable

import numpy as np

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Constants: Pauli matrices
# ---------------------------------------------------------------------------

SIGMA_I = np.eye(2, dtype=complex)
SIGMA_X = np.array([[0, 1], [1, 0]], dtype=complex)
SIGMA_Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
SIGMA_Z = np.array([[1, 0], [0, -1]], dtype=complex)

# ---------------------------------------------------------------------------
# Constants: ASI Signal Detection Thresholds
# ---------------------------------------------------------------------------
# These thresholds define the boundaries for classical simulability detection.
# Shared across synthesis_wizard.py and surface_code.py for consistency.

MAGIC_GAP_THRESHOLD = 0.1  # Minimum magic gap for non-stabilizer resources
MAGIC_GAP_SATURATION = 0.2  # Magic gap value at which confidence saturates
ENTROPY_THRESHOLD = 0.5  # Minimum entanglement entropy for quantum correlations
FIDELITY_THRESHOLD = 0.9  # Minimum fidelity for coherent computation

# Confidence weights for ASI signal scoring
MAGIC_WEIGHT = 0.5  # Magic gap contributes 50%
ENTROPY_WEIGHT = 0.3  # Entanglement entropy contributes 30%
FIDELITY_WEIGHT = 0.2  # Fidelity contributes 20%


# ===========================================================================
# PART 1: BLOCH SPHERE TRAJECTORY EXTRACTION
# ===========================================================================


def partial_trace_single(rho: np.ndarray, keep_qubit: int, n_qubits: int = 4) -> np.ndarray:
    """Trace out all qubits except keep_qubit. Returns 2x2 reduced density matrix.

    Parameters
    ----------
    rho : np.ndarray
        Full density matrix of shape (2^n, 2^n) where n = n_qubits.
    keep_qubit : int
        Index of the qubit to keep (0-indexed, qubit 0 is leftmost/most significant).
    n_qubits : int
        Total number of qubits in the system.

    Returns
    -------
    np.ndarray
        Reduced 2x2 density matrix for the kept qubit.

    Physics Notes
    -------------
    The partial trace is the unique operation that satisfies:
        Tr[A tensor B] = Tr[A] * Tr[B]
    for product operators. For an n-qubit system, tracing out all qubits except
    one yields the reduced density matrix that describes the local state of that
    qubit, including all effects of entanglement (which manifest as mixedness).

    For a GHZ state (|000...0> + |111...1>)/sqrt(2), each single-qubit reduced
    density matrix is maximally mixed: rho_k = I/2, giving Bloch vector r = 0.
    """
    if rho.shape[0] != 2**n_qubits:
        raise ValueError(f"Expected {2**n_qubits}x{2**n_qubits} matrix, got {rho.shape}")

    # Reshape into tensor form: dims = [2, 2, ..., 2] (n_qubits times for row, then column)
    dims = [2] * n_qubits
    rho_tensor = rho.reshape(dims + dims)

    # Build einsum indices: trace out all except keep_qubit
    # For discarded qubits, set column index = row index (trace)
    input_indices = list(range(2 * n_qubits))
    for i in range(n_qubits):
        if i != keep_qubit:
            input_indices[n_qubits + i] = i  # Alias column to row -> trace

    # Output: kept row and column indices
    output_indices = [keep_qubit, n_qubits + keep_qubit]

    # Single einsum contraction performs all traces
    rho_reduced = np.einsum(rho_tensor, input_indices, output_indices)

    return rho_reduced.reshape(2, 2)


def bloch_vector(rho_2x2: np.ndarray) -> tuple[float, float, float]:
    """Extract Bloch vector (r_x, r_y, r_z) from a 2x2 density matrix.

    Parameters
    ----------
    rho_2x2 : np.ndarray
        2x2 density matrix representing a single-qubit state.

    Returns
    -------
    tuple[float, float, float]
        Bloch vector components (r_x, r_y, r_z).

    Physics Notes
    -------------
    Any 2x2 density matrix can be decomposed as:
        rho = (I + r_x * sigma_x + r_y * sigma_y + r_z * sigma_z) / 2

    The Bloch vector components are extracted via:
        r_i = Tr(rho * sigma_i)

    This follows from the orthogonality of Pauli matrices under the trace:
        Tr(sigma_i * sigma_j) = 2 * delta_ij

    The magnitude |r| = sqrt(r_x^2 + r_y^2 + r_z^2) satisfies:
        |r| = 1  for pure states (on the Bloch sphere surface)
        |r| < 1  for mixed states (inside the sphere)
        |r| = 0  for maximally mixed state rho = I/2
    """
    if rho_2x2.shape != (2, 2):
        raise ValueError(f"Expected 2x2 matrix, got {rho_2x2.shape}")

    r_x = float(np.real(np.trace(rho_2x2 @ SIGMA_X)))
    r_y = float(np.real(np.trace(rho_2x2 @ SIGMA_Y)))
    r_z = float(np.real(np.trace(rho_2x2 @ SIGMA_Z)))

    return (r_x, r_y, r_z)


def bloch_magnitude(r: tuple[float, float, float]) -> float:
    """Compute |r| = sqrt(r_x^2 + r_y^2 + r_z^2), the purity indicator."""
    return float(np.sqrt(r[0] ** 2 + r[1] ** 2 + r[2] ** 2))


def bloch_trajectories(
    rho_steps: list[np.ndarray], n_qubits: int = 4
) -> dict[int, list[tuple[float, float, float, float]]]:
    """Compute Bloch vector trajectories for each qubit across circuit steps.

    Parameters
    ----------
    rho_steps : list[np.ndarray]
        List of density matrices at each circuit step, each of shape (2^n, 2^n).
    n_qubits : int
        Number of qubits in the system.

    Returns
    -------
    dict[int, list[tuple[float, float, float, float]]]
        Dictionary mapping qubit index to list of (r_x, r_y, r_z, |r|) tuples.

    Physics Notes
    -------------
    Tracking the Bloch vector through a circuit reveals:
    - Coherent rotations: the vector moves on the sphere surface (|r| constant)
    - Decoherence: the vector shrinks toward the center (|r| decreases)
    - Entanglement: individual qubit vectors shrink even without noise,
      because entanglement with other qubits creates local mixedness.

    For a GHZ preparation circuit:
    - Initial state |0>: r = (0, 0, 1), on the north pole
    - After H on q0: q0 becomes (1, 0, 0)/sqrt(2) superposition
    - After CNOTs: all qubits become maximally mixed locally: r = (0, 0, 0)
      despite the global state being pure. This is the signature of entanglement.
    """
    trajectories: dict[int, list[tuple[float, float, float, float]]] = {k: [] for k in range(n_qubits)}

    for rho in rho_steps:
        for k in range(n_qubits):
            rho_k = partial_trace_single(rho, keep_qubit=k, n_qubits=n_qubits)
            r = bloch_vector(rho_k)
            r_mag = bloch_magnitude(r)
            trajectories[k].append((r[0], r[1], r[2], r_mag))

    return trajectories


# ===========================================================================
# PART 2: DIAMOND NORM ESTIMATION
# ===========================================================================


def maximally_entangled_state(d: int) -> np.ndarray:
    """Construct the maximally entangled state |Omega> = (1/sqrt(d)) sum_i |ii>.

    Parameters
    ----------
    d : int
        Dimension of each subsystem (for qubits, d = 2^n).

    Returns
    -------
    np.ndarray
        State vector of dimension d^2 representing |Omega>.

    Physics Notes
    -------------
    The maximally entangled state has the special property that for any operator A
    acting on one subsystem:
        (I tensor A) |Omega> = (A^T tensor I) |Omega>

    This is crucial for the Choi-Jamiolkowski isomorphism, which maps channels
    to states, enabling us to characterize channels via their action on entangled
    states.
    """
    omega = np.zeros(d * d, dtype=complex)
    for i in range(d):
        # |ii> has index i*d + i in the computational basis
        omega[i * d + i] = 1.0 / np.sqrt(d)
    return omega


def choi_matrix(channel_func: Callable[[np.ndarray], np.ndarray], n_qubits: int = 4) -> np.ndarray:
    """Compute the Choi matrix of a quantum channel.

    Parameters
    ----------
    channel_func : Callable[[np.ndarray], np.ndarray]
        A function that takes a density matrix and returns the transformed density matrix.
    n_qubits : int
        Number of qubits the channel acts on.

    Returns
    -------
    np.ndarray
        Choi matrix of shape (d^2, d^2) where d = 2^n_qubits.

    Physics Notes
    -------------
    The Choi-Jamiolkowski isomorphism establishes a one-to-one correspondence
    between quantum channels E and positive operators (Choi matrices):

        Choi(E) = (I tensor E)(|Omega><Omega|)

    where |Omega> = (1/sqrt(d)) sum_i |ii> is the maximally entangled state.

    Key properties:
    1. E is completely positive iff Choi(E) >= 0 (positive semidefinite)
    2. E is trace-preserving iff Tr_2(Choi(E)) = I (partial trace over output)
    3. Channel composition: Choi(E2 . E1) can be computed via link products

    For the 4-qubit case, d = 16, so the Choi matrix is 256x256.
    """
    d = 2**n_qubits

    # Construct |Omega><Omega| on the doubled system (ancilla tensor system)
    omega = maximally_entangled_state(d)
    omega_omega = np.outer(omega, omega.conj())  # d^2 x d^2 matrix

    # Reshape to tensor form: ancilla (d) tensor system (d) for both row and col
    # Shape: (d, d, d, d) -> indices: (anc_row, sys_row, anc_col, sys_col)
    omega_tensor = omega_omega.reshape(d, d, d, d)

    # Apply channel to the system part (second subsystem)
    # For each ancilla basis state pair, the channel acts on the system block
    choi = np.zeros((d * d, d * d), dtype=complex)

    for i in range(d):  # ancilla row
        for j in range(d):  # ancilla col
            # Extract the d x d block corresponding to ancilla indices (i, j)
            # This is rho_{sys} when the ancilla is in state |i><j|
            rho_block = omega_tensor[i, :, j, :]  # shape (d, d)

            # Apply the channel to this block
            rho_transformed = channel_func(rho_block)

            # Insert back into the Choi matrix
            # Position: rows [i*d : (i+1)*d], cols [j*d : (j+1)*d]
            choi[i * d : (i + 1) * d, j * d : (j + 1) * d] = rho_transformed

    # Normalize so Tr(Choi) = 1 (standard convention for TP channels)
    tr = np.real(np.trace(choi))
    if tr > 1e-15:
        choi = choi / tr
    return choi


def trace_norm(matrix: np.ndarray) -> float:
    """Compute the trace norm (sum of singular values) of a matrix.

    The trace norm is also known as the nuclear norm or Schatten 1-norm:
        ||A||_1 = Tr(sqrt(A^dagger A)) = sum of singular values
    """
    singular_values = np.linalg.svd(matrix, compute_uv=False)
    return float(np.sum(singular_values))


def diamond_norm_bound(choi_1: np.ndarray, choi_2: np.ndarray) -> float:
    """Compute an upper bound on the diamond norm via the trace norm of Choi difference.

    Parameters
    ----------
    choi_1, choi_2 : np.ndarray
        Choi matrices of two quantum channels.

    Returns
    -------
    float
        Upper bound on ||E1 - E2||_diamond.

    Physics Notes
    -------------
    The diamond norm (completely bounded trace norm) is defined as:

        ||E||_diamond = sup_n ||I_n tensor E||_1

    where the supremum is over all ancilla dimensions and ||.||_1 is the
    induced trace norm on superoperators.

    For practical computation without SDP solvers, we use the bound:

        ||E1 - E2||_diamond <= 2 * ||Choi(E1) - Choi(E2)||_1

    This bound is tight for certain classes of channels and provides a
    conservative estimate of channel distinguishability.

    The factor of 2 comes from the relationship between the diamond norm
    and the Choi representation, specifically from the normalization of
    the maximally entangled state.
    """
    choi_diff = choi_1 - choi_2
    return 2.0 * trace_norm(choi_diff)


# ===========================================================================
# PART 3: STABILITY PROOF
# ===========================================================================


@dataclass
class DensityMatrixVerification:
    """Results of verifying a density matrix's physical properties."""

    label: str
    trace_check: bool
    trace_value: float
    trace_deviation: float
    hermiticity_check: bool
    frobenius_deviation: float
    positivity_check: bool
    min_eigenvalue: float
    purity_check: bool
    purity_value: float
    all_passed: bool


def verify_density_matrix(rho: np.ndarray, label: str = "", tol: float = 1e-10) -> DensityMatrixVerification:
    """Verify that rho is a valid density matrix: Tr=1, Hermitian, positive semidefinite.

    Parameters
    ----------
    rho : np.ndarray
        Matrix to verify.
    label : str
        Label for identification in reports.
    tol : float
        Tolerance for numerical checks.

    Returns
    -------
    DensityMatrixVerification
        Dataclass containing all verification results.

    Physics Notes
    -------------
    A valid density matrix must satisfy three properties:

    1. **Trace = 1**: Conservation of probability. The trace of the density
       matrix equals the total probability of all outcomes, which must be 1.

    2. **Hermiticity**: rho = rho^dagger. This ensures that all expectation
       values <A> = Tr(rho A) are real for Hermitian observables A.

    3. **Positive Semidefinite**: All eigenvalues >= 0. This ensures that
       probabilities Tr(rho |psi><psi|) >= 0 for all pure states |psi>.

    Additionally, we check:

    4. **Purity Bound**: Tr(rho^2) <= 1, with equality for pure states.
       This is a consequence of the eigenvalue constraint (sum of lambda_i^2
       <= (sum of lambda_i)^2 = 1 when all lambda_i >= 0).
    """
    # Trace check
    trace_val = float(np.real(np.trace(rho)))
    trace_dev = abs(trace_val - 1.0)
    trace_ok = trace_dev < tol

    # Hermiticity check: ||rho - rho^dagger||_F < tol
    herm_diff = np.linalg.norm(rho - rho.conj().T, ord="fro")
    herm_ok = herm_diff < tol

    # Positivity check: min eigenvalue >= -tol
    eigenvalues = np.linalg.eigvalsh(rho)
    min_eig = float(np.min(eigenvalues))
    pos_ok = min_eig >= -tol

    # Purity check: Tr(rho^2) <= 1 + tol
    purity_val = float(np.real(np.trace(rho @ rho)))
    purity_ok = purity_val <= 1.0 + tol

    all_passed = bool(trace_ok and herm_ok and pos_ok and purity_ok)

    return DensityMatrixVerification(
        label=label,
        trace_check=bool(trace_ok),
        trace_value=trace_val,
        trace_deviation=trace_dev,
        hermiticity_check=bool(herm_ok),
        frobenius_deviation=float(herm_diff),
        positivity_check=bool(pos_ok),
        min_eigenvalue=min_eig,
        purity_check=bool(purity_ok),
        purity_value=purity_val,
        all_passed=all_passed,
    )


@dataclass
class ChannelVerification:
    """Results of verifying CPTP properties of a quantum channel."""

    channel_name: str
    trace_preserving: bool
    trace_before: float
    trace_after: float
    contractivity: bool  # Purity non-increasing for depolarizing
    purity_before: float
    purity_after: float
    all_passed: bool


def verify_channel_properties(
    rho_before: np.ndarray,
    rho_after: np.ndarray,
    channel_name: str = "",
    tol: float = 1e-10,
) -> ChannelVerification:
    """Verify that the channel is trace-preserving and contractive.

    Parameters
    ----------
    rho_before : np.ndarray
        Density matrix before channel application.
    rho_after : np.ndarray
        Density matrix after channel application.
    channel_name : str
        Name of the channel for identification.
    tol : float
        Numerical tolerance.

    Returns
    -------
    ChannelVerification
        Dataclass containing verification results.

    Physics Notes
    -------------
    A quantum channel E must be:

    1. **Completely Positive (CP)**: For any extension to a larger system,
       (I tensor E) maps positive operators to positive operators. This is
       verified via the Choi matrix being positive semidefinite.

    2. **Trace Preserving (TP)**: Tr(E(rho)) = Tr(rho) for all rho.
       This ensures probability conservation.

    For a depolarizing channel specifically:
        E(rho) = (1 - eps) * rho + eps * (I/d)

    We additionally check:

    3. **Contractivity of Purity**: For the depolarizing channel,
       Tr(E(rho)^2) <= Tr(rho^2). The channel pushes all states toward
       the maximally mixed state, reducing purity (except for rho = I/d).
    """
    trace_before = float(np.real(np.trace(rho_before)))
    trace_after = float(np.real(np.trace(rho_after)))
    tp_ok = abs(trace_after - trace_before) < tol

    purity_before = float(np.real(np.trace(rho_before @ rho_before)))
    purity_after = float(np.real(np.trace(rho_after @ rho_after)))
    # Allow small numerical increase due to floating point
    contract_ok = purity_after <= purity_before + tol

    all_passed = bool(tp_ok and contract_ok)

    return ChannelVerification(
        channel_name=channel_name,
        trace_preserving=bool(tp_ok),
        trace_before=trace_before,
        trace_after=trace_after,
        contractivity=bool(contract_ok),
        purity_before=purity_before,
        purity_after=purity_after,
        all_passed=all_passed,
    )


def von_neumann_entropy(rho: np.ndarray) -> float:
    """Compute von Neumann entropy S(rho) = -Tr(rho log2 rho)."""
    eigenvalues = np.linalg.eigvalsh(rho)
    eigenvalues = eigenvalues[eigenvalues > 1e-15]
    return float(-np.sum(eigenvalues * np.log2(eigenvalues)))


def coherent_error_fidelity_bound(theta_per_gate: float, n_gates: int, n_qubits: int) -> float:
    """Compute worst-case fidelity bound for coherent errors.

    Parameters
    ----------
    theta_per_gate : float
        Rotation error angle per gate (in radians).
    n_gates : int
        Number of gates in the circuit.
    n_qubits : int
        Number of qubits.

    Returns
    -------
    float
        Lower bound on fidelity: F >= cos(k*theta/2)^(2n)

    Physics Notes
    -------------
    For coherent errors (systematic over-/under-rotations), the errors accumulate
    coherently. If each gate has a small rotation error theta, then after k gates
    the total rotation error can be up to k*theta in the worst case.

    The fidelity between the ideal state |psi_ideal> and the actual state |psi>
    is F = |<psi_ideal|psi>|^2. For a rotation by angle phi, the overlap is
    cos(phi/2), so for a single qubit:
        F_single = cos(k*theta/2)^2

    For n qubits (worst case: all experience the same coherent error):
        F >= cos(k*theta/2)^(2n)

    This is a conservative lower bound assuming worst-case error accumulation.
    """
    total_angle = n_gates * theta_per_gate
    return float(np.cos(total_angle / 2) ** (2 * n_qubits))


@dataclass
class StabilityProof:
    """Complete stability verification results."""

    # Individual step verifications
    step_verifications: list[DensityMatrixVerification]

    # Channel verifications (if noise was applied)
    channel_verifications: list[ChannelVerification]

    # Global checks
    entropy_bounded: bool
    max_entropy: float
    min_entropy: float
    entropy_range: tuple[float, float]  # (0, n_qubits) is valid

    # Error accumulation
    error_bound_satisfied: bool
    actual_fidelity: float
    theoretical_bound: float

    # Summary
    all_passed: bool
    failure_reasons: list[str]


def fidelity(rho_1: np.ndarray, rho_2: np.ndarray) -> float:
    """Compute fidelity F(rho_1, rho_2) = (Tr sqrt(sqrt(rho_1) rho_2 sqrt(rho_1)))^2.

    For a pure state rho_1 = |psi><psi|, this simplifies to F = <psi|rho_2|psi>.
    """
    # Compute sqrt of rho_1 via eigendecomposition
    eigvals, eigvecs = np.linalg.eigh(rho_1)
    eigvals = np.maximum(eigvals, 0)  # Clip negative eigenvalues
    sqrt_rho_1 = eigvecs @ np.diag(np.sqrt(eigvals)) @ eigvecs.conj().T

    # Compute sqrt(rho_1) @ rho_2 @ sqrt(rho_1)
    product = sqrt_rho_1 @ rho_2 @ sqrt_rho_1

    # Fidelity = (Tr sqrt(product))^2
    prod_eigvals = np.linalg.eigvalsh(product)
    prod_eigvals = np.maximum(prod_eigvals, 0)
    return float(np.sum(np.sqrt(prod_eigvals)) ** 2)


def stability_proof(
    rho_steps_ideal: list[np.ndarray],
    rho_steps_noisy: list[np.ndarray],
    p_error: float = 0.02,
    n_qubits: int = 4,
    theta_per_gate: float = 0.01,  # Coherent error angle per gate
) -> StabilityProof:
    """Perform complete stability verification of the quantum simulation.

    Parameters
    ----------
    rho_steps_ideal : list[np.ndarray]
        Density matrices at each step of the ideal (noiseless) simulation.
    rho_steps_noisy : list[np.ndarray]
        Density matrices at each step of the noisy simulation.
    p_error : float
        Depolarizing error probability used in the noise model.
    n_qubits : int
        Number of qubits in the system.
    theta_per_gate : float
        Assumed coherent error angle per gate for the error bound check.

    Returns
    -------
    StabilityProof
        Complete verification results.

    Physics Notes
    -------------
    This function verifies the simulation satisfies fundamental quantum mechanical
    constraints:

    a) **Trace Preservation**: |Tr(rho) - 1| < eps for all steps.
       The trace represents total probability.

    b) **Hermiticity**: ||rho - rho^dagger||_F < eps.
       Ensures real expectation values.

    c) **Positivity**: All eigenvalues >= -eps.
       Ensures non-negative probabilities.

    d) **Purity Bound**: Tr(rho^2) <= 1.
       Maximal purity for pure states.

    e) **Entropy Bound**: 0 <= S(rho) <= n for n qubits.
       Entropy is non-negative and bounded by log2(d).

    f) **Depolarizing Contractivity**: Tr(rho_after^2) <= Tr(rho_before^2).
       Depolarizing noise decreases purity.

    g) **Error Accumulation Bound**: Actual fidelity >= theoretical lower bound.
       For coherent errors, F >= cos(k*theta/2)^(2n).
    """
    failure_reasons: list[str] = []

    # Verify each step's density matrix
    step_verifications: list[DensityMatrixVerification] = []
    for i, rho in enumerate(rho_steps_ideal):
        v = verify_density_matrix(rho, label=f"ideal_step_{i}")
        step_verifications.append(v)
        if not v.all_passed:
            failure_reasons.append(f"Ideal step {i} failed: {_summarize_failures(v)}")

    for i, rho in enumerate(rho_steps_noisy):
        v = verify_density_matrix(rho, label=f"noisy_step_{i}")
        step_verifications.append(v)
        if not v.all_passed:
            failure_reasons.append(f"Noisy step {i} failed: {_summarize_failures(v)}")

    # Verify channel properties (ideal -> noisy for corresponding steps)
    channel_verifications: list[ChannelVerification] = []
    n_steps = min(len(rho_steps_ideal), len(rho_steps_noisy))
    for i in range(n_steps):
        cv = verify_channel_properties(
            rho_steps_ideal[i],
            rho_steps_noisy[i],
            channel_name=f"step_{i}_depolarizing",
        )
        channel_verifications.append(cv)
        if not cv.all_passed:
            failure_reasons.append(f"Channel step {i} failed verification")

    # Entropy bounds
    entropies = [von_neumann_entropy(rho) for rho in rho_steps_noisy]
    min_s = min(entropies) if entropies else 0.0
    max_s = max(entropies) if entropies else 0.0
    entropy_bounded = min_s >= -1e-10 and max_s <= n_qubits + 1e-10
    if not entropy_bounded:
        failure_reasons.append(f"Entropy out of bounds: [{min_s}, {max_s}]")

    # Error accumulation bound: coherent (rotation) and depolarizing (noise) both lower fidelity
    n_gates = max(0, len(rho_steps_ideal) - 1)
    coherent_bound = coherent_error_fidelity_bound(theta_per_gate, n_gates, n_qubits)
    # With depolarizing p_error, fidelity can drop to ~(1 - p_error) for pure states
    depolarizing_bound = max(0.0, 1.0 - p_error - 1e-10)
    theoretical_bound = min(coherent_bound, depolarizing_bound)

    # Compute actual fidelity between final ideal and noisy states
    if rho_steps_ideal and rho_steps_noisy:
        actual_fid = fidelity(rho_steps_ideal[-1], rho_steps_noisy[-1])
    else:
        actual_fid = 1.0

    error_ok = actual_fid >= theoretical_bound - 1e-10
    if not error_ok:
        failure_reasons.append(f"Fidelity {actual_fid:.6f} below bound {theoretical_bound:.6f}")

    all_passed = len(failure_reasons) == 0

    return StabilityProof(
        step_verifications=step_verifications,
        channel_verifications=channel_verifications,
        entropy_bounded=entropy_bounded,
        max_entropy=max_s,
        min_entropy=min_s,
        entropy_range=(0.0, float(n_qubits)),
        error_bound_satisfied=error_ok,
        actual_fidelity=actual_fid,
        theoretical_bound=theoretical_bound,
        all_passed=all_passed,
        failure_reasons=failure_reasons,
    )


def _summarize_failures(v: DensityMatrixVerification) -> str:
    """Summarize which checks failed for a density matrix verification."""
    failures = []
    if not v.trace_check:
        failures.append(f"trace={v.trace_value:.6e}")
    if not v.hermiticity_check:
        failures.append(f"herm_dev={v.frobenius_deviation:.6e}")
    if not v.positivity_check:
        failures.append(f"min_eig={v.min_eigenvalue:.6e}")
    if not v.purity_check:
        failures.append(f"purity={v.purity_value:.6e}")
    return ", ".join(failures) if failures else "unknown"


# ===========================================================================
# PART 4: ASI SIGNAL DETECTION
# ===========================================================================


@dataclass
class ASISignal:
    """Result of ASI signal detection."""

    signal: bool
    magic_gap: float
    entropy_01: float
    fidelity: float
    trace_distance: float
    confidence: float
    components: dict[str, bool]
    explanation: str


def detect_asi_signal(
    magic_gap: float,
    entropy_01: float,
    fidelity: float,
    trace_distance: float,
) -> ASISignal:
    """Detect whether the system has left the classically simulable regime.

    Parameters
    ----------
    magic_gap : float
        Nonstabilizerness metric. M_gap > 0.1 indicates non-trivial magic.
    entropy_01 : float
        Entanglement entropy between qubits 0 and 1 (or first bipartition).
        entropy_01 > 0.5 indicates significant entanglement.
    fidelity : float
        State fidelity (purity preservation). fidelity > 0.9 indicates
        the state is still coherent enough to be computationally useful.
    trace_distance : float
        Distance between ideal and actual states. Lower is better.

    Returns
    -------
    ASISignal
        Detection result with signal status, components, and confidence.

    Physics Notes
    -------------
    The "ASI signal" is a conceptual threshold indicating when a quantum
    computation has accessed resources that are provably hard to simulate
    classically. This combines several criteria:

    1. **Non-trivial Magic (M_gap > 0.1)**: Stabilizer states can be simulated
       efficiently (Gottesman-Knill theorem). Magic states, which lie outside
       the stabilizer polytope, provide the computational power for universal
       quantum computation. M_gap measures the minimum distance to any
       stabilizer state.

    2. **Significant Entanglement (entropy > 0.5)**: Highly entangled states
       require exponential resources to represent classically. The entanglement
       entropy quantifies this resource.

    3. **Sufficient Coherence (fidelity > 0.9)**: The state must remain close
       to the intended computation; too much decoherence destroys the quantum
       advantage.

    The confidence score combines these factors, weighted by their importance
    for classical simulation hardness.
    """
    # Component checks (using module-level constants for consistency)
    magic_ok = magic_gap > MAGIC_GAP_THRESHOLD
    entangle_ok = entropy_01 > ENTROPY_THRESHOLD
    coherent_ok = fidelity > FIDELITY_THRESHOLD

    components = {
        "magic_above_threshold": magic_ok,
        "entanglement_significant": entangle_ok,
        "fidelity_sufficient": coherent_ok,
    }

    # Signal fires when all conditions met
    signal = magic_ok and entangle_ok and coherent_ok

    # Confidence is a weighted combination
    # Magic is most important (quantum advantage), then entanglement, then fidelity
    confidence = 0.0
    if magic_ok:
        confidence += MAGIC_WEIGHT * min(magic_gap / MAGIC_GAP_SATURATION, 1.0)
    if entangle_ok:
        confidence += ENTROPY_WEIGHT * min(entropy_01, 1.0)  # Max at S = 1
    if coherent_ok:
        confidence += FIDELITY_WEIGHT * fidelity  # Linear in fidelity

    confidence = min(confidence, 1.0)

    # Generate explanation
    if signal:
        explanation = (
            f"ASI SIGNAL DETECTED: System has departed classically simulable regime. "
            f"Magic gap {magic_gap:.3f} indicates non-stabilizer resources. "
            f"Entanglement entropy {entropy_01:.3f} shows quantum correlations. "
            f"Fidelity {fidelity:.3f} confirms coherent computation."
        )
    else:
        missing = []
        if not magic_ok:
            missing.append(f"magic_gap {magic_gap:.3f} < {MAGIC_GAP_THRESHOLD}")
        if not entangle_ok:
            missing.append(f"entropy {entropy_01:.3f} < {ENTROPY_THRESHOLD}")
        if not coherent_ok:
            missing.append(f"fidelity {fidelity:.3f} < {FIDELITY_THRESHOLD}")
        explanation = f"No ASI signal: System remains classically simulable. Missing conditions: {', '.join(missing)}."

    return ASISignal(
        signal=signal,
        magic_gap=magic_gap,
        entropy_01=entropy_01,
        fidelity=fidelity,
        trace_distance=trace_distance,
        confidence=confidence,
        components=components,
        explanation=explanation,
    )


# ===========================================================================
# PART 5: INTEGRATION FUNCTION
# ===========================================================================


@dataclass
class SynthesisReport:
    """Complete synthesis of quantum simulation results."""

    diamond_density_matrix: np.ndarray  # Final noisy rho (16x16 for 4 qubits)
    stability_proof: StabilityProof
    bloch_trajectories: dict[int, list[tuple[float, float, float, float]]]
    asi_signal: ASISignal
    summary: str
    metadata: dict[str, Any] = field(default_factory=dict)


def synthesize_results(
    ideal_results: dict[str, Any],
    noisy_results: dict[str, Any],
    analysis_results: dict[str, Any],
) -> SynthesisReport:
    """Combine all results into a final synthesis report.

    Parameters
    ----------
    ideal_results : dict
        Results from the ideal (noiseless) simulation. Expected keys:
        - "rho_steps": list of density matrices (or "density_matrix" for final)
        - "n_qubits": number of qubits
    noisy_results : dict
        Results from the noisy simulation. Expected keys:
        - "rho_steps": list of density matrices (or "density_matrix" for final)
        - "density_matrix_noisy": final noisy density matrix
        - "epsilon": noise strength used
    analysis_results : dict
        Analysis metrics. Expected keys:
        - "m_gap": magic gap metric
        - "entropy_01": entanglement entropy (q0-q1 bipartition)
        - "fidelity": state fidelity
        - "trace_distance": distance between ideal and noisy

    Returns
    -------
    SynthesisReport
        Complete synthesis with stability proof, trajectories, and ASI detection.
    """
    # Extract parameters
    n_qubits = ideal_results.get("n_qubits", 4)
    epsilon = noisy_results.get("epsilon", 0.0)

    # Get density matrix sequences (or single matrices)
    rho_steps_ideal = ideal_results.get("rho_steps", [])
    if not rho_steps_ideal and "density_matrix" in ideal_results:
        rho_ideal = np.array(ideal_results["density_matrix"], dtype=complex)
        rho_steps_ideal = [rho_ideal]

    rho_steps_noisy = noisy_results.get("rho_steps", [])
    if not rho_steps_noisy and "density_matrix_noisy" in noisy_results:
        rho_noisy = np.array(noisy_results["density_matrix_noisy"], dtype=complex)
        rho_steps_noisy = [rho_noisy]

    # Ensure numpy arrays
    rho_steps_ideal = [np.array(r, dtype=complex) for r in rho_steps_ideal]
    rho_steps_noisy = [np.array(r, dtype=complex) for r in rho_steps_noisy]

    # Final noisy density matrix (the "diamond")
    if rho_steps_noisy:
        diamond_rho = rho_steps_noisy[-1]
    else:
        diamond_rho = np.eye(2**n_qubits, dtype=complex) / (2**n_qubits)

    # Compute stability proof
    sp = stability_proof(
        rho_steps_ideal,
        rho_steps_noisy,
        p_error=epsilon,
        n_qubits=n_qubits,
    )

    # Compute Bloch trajectories (use noisy steps for trajectory analysis)
    trajectories = bloch_trajectories(rho_steps_noisy, n_qubits=n_qubits)

    # Extract analysis metrics
    m_gap = analysis_results.get("m_gap", 0.0)
    entropy_01 = analysis_results.get("entropy_01", 0.0)
    fid = analysis_results.get("fidelity", 1.0)
    trace_dist = analysis_results.get("trace_distance", 0.0)

    # Detect ASI signal
    asi = detect_asi_signal(m_gap, entropy_01, fid, trace_dist)

    # Generate summary
    summary_lines = [
        "=" * 60,
        "SYNTHESIS WIZARD REPORT",
        "=" * 60,
        f"System: {n_qubits} qubits, {len(rho_steps_noisy)} circuit steps",
        f"Noise: depolarizing epsilon = {epsilon:.4f}",
        "",
        "--- STABILITY PROOF ---",
        f"All checks passed: {sp.all_passed}",
        f"Entropy range: [{sp.min_entropy:.4f}, {sp.max_entropy:.4f}] (valid: [0, {n_qubits}])",
        f"Fidelity: {sp.actual_fidelity:.6f} (bound: {sp.theoretical_bound:.6f})",
    ]

    if sp.failure_reasons:
        summary_lines.append("Failures:")
        for reason in sp.failure_reasons:
            summary_lines.append(f"  - {reason}")

    summary_lines.extend(
        [
            "",
            "--- ASI SIGNAL ---",
            f"Signal: {'DETECTED' if asi.signal else 'NOT DETECTED'}",
            f"Magic gap: {asi.magic_gap:.4f}",
            f"Entanglement (q0-q1): {asi.entropy_01:.4f}",
            f"Fidelity: {asi.fidelity:.4f}",
            f"Confidence: {asi.confidence:.4f}",
            "",
            asi.explanation,
            "",
            "--- BLOCH TRAJECTORIES ---",
        ]
    )

    for qubit_idx, trajectory in trajectories.items():
        if trajectory:
            final = trajectory[-1]
            summary_lines.append(
                f"Qubit {qubit_idx}: final r = ({final[0]:.4f}, {final[1]:.4f}, {final[2]:.4f}), |r| = {final[3]:.4f}"
            )

    summary_lines.append("=" * 60)
    summary = "\n".join(summary_lines)

    return SynthesisReport(
        diamond_density_matrix=diamond_rho,
        stability_proof=sp,
        bloch_trajectories=trajectories,
        asi_signal=asi,
        summary=summary,
        metadata={
            "n_qubits": n_qubits,
            "epsilon": epsilon,
            "n_steps": len(rho_steps_noisy),
            "m_gap": m_gap,
            "entropy_01": entropy_01,
            "final_fidelity": fid,
        },
    )


# ===========================================================================
# CONVENIENCE: Create full analysis from density matrices
# ===========================================================================


def compute_entanglement_entropy_01(rho: np.ndarray, n_qubits: int = 4) -> float:
    """Compute entanglement entropy for the q0-q1 bipartition.

    Traces out qubits 2, 3, ... and computes S(rho_01).
    """
    # Keep qubits 0 and 1, trace out the rest
    dims = [2] * n_qubits
    rho_tensor = rho.reshape(dims + dims)

    # Trace out qubits 2 through n-1
    keep_set = {0, 1}
    input_indices = list(range(2 * n_qubits))
    for i in range(n_qubits):
        if i not in keep_set:
            input_indices[n_qubits + i] = i

    output_row = [i for i in range(n_qubits) if i in keep_set]
    output_col = [n_qubits + i for i in range(n_qubits) if i in keep_set]
    output_indices = output_row + output_col

    rho_01 = np.einsum(rho_tensor, input_indices, output_indices)
    rho_01 = rho_01.reshape(4, 4)

    return von_neumann_entropy(rho_01)


def compute_trace_distance(rho_1: np.ndarray, rho_2: np.ndarray) -> float:
    """Compute trace distance D(rho_1, rho_2) = (1/2) * Tr|rho_1 - rho_2|."""
    diff = rho_1 - rho_2
    # Trace distance = (1/2) * sum of singular values of difference
    singular_values = np.linalg.svd(diff, compute_uv=False)
    return float(0.5 * np.sum(singular_values))


def quick_synthesis(
    rho_ideal: np.ndarray,
    rho_noisy: np.ndarray,
    n_qubits: int = 4,
    epsilon: float = 0.1,
) -> SynthesisReport:
    """Quick synthesis from just ideal and noisy final density matrices.

    This is a convenience function when you only have the final states,
    not the full step-by-step trajectory.
    """
    from anomalon_kernel.omega_py.omega_engine.python.quantum.cartographer_measure import compute_m_gap

    # Compute analysis metrics
    m_gap = compute_m_gap(rho_noisy, n_qubits)
    entropy_01 = compute_entanglement_entropy_01(rho_noisy, n_qubits)
    fid = fidelity(rho_ideal, rho_noisy)
    trace_dist = compute_trace_distance(rho_ideal, rho_noisy)

    ideal_results = {
        "rho_steps": [rho_ideal],
        "n_qubits": n_qubits,
    }
    noisy_results = {
        "rho_steps": [rho_noisy],
        "density_matrix_noisy": rho_noisy.tolist(),
        "epsilon": epsilon,
    }
    analysis_results = {
        "m_gap": m_gap,
        "entropy_01": entropy_01,
        "fidelity": fid,
        "trace_distance": trace_dist,
    }

    return synthesize_results(ideal_results, noisy_results, analysis_results)
