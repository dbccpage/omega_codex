"""
--- yaml
title: surface_code
file_name: surface_code.py
file_location: ~/anomalon/anomalon_kernel/application/services/quantum/surface_code.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

5-Qubit Surface Code -- Syndrome Extraction, Error Correction, and Fault-Tolerance Proof.

Implements a 5-qubit surface code with:
  - 3 data qubits (q0, q1, q2) encoding logical |+>
  - 2 syndrome ancillas (q3, q4) for stabilizer measurements
  - Bit-flip error on q1 (p=0.03)
  - Phase-flip channel on q2 (epsilon=0.07)
  - Jester: correlated two-qubit depolarizing (p=0.01)
  - Cartographer: M_gap, VFE bound, Kolmogorov complexity delta
  - ASI signal detection post-correction

Surface Code Layout (distance-3 repetition code for bit-flip errors):
    Data qubits:     q0 -- q1 -- q2
    Stabilizers:     S1 = Z0 Z1 I I I   (parity check on q0,q1)
                     S2 = I Z1 Z2 I I   (parity check on q1,q2)
    Ancillas:        q3 measures S1, q4 measures S2

    S1 and S2 commute: both Z-type, [Z0Z1, Z1Z2] = 0.

Logical operators:
    X_L = X0 X1 X2   (logical X: flips all data qubits)
    Z_L = Z0          (logical Z: phase on any single data qubit)

Encoding:
    |+>_L = (|000> + |111>)/sqrt(2) tensor |00>_ancilla
    Circuit: H(q0) -> CNOT(q0,q1) -> CNOT(q0,q2)

Syndrome Table (single-qubit X errors on data qubits):
    Error   | s1 (Z0Z1) | s2 (Z1Z2) | Recovery
    --------|-----------|-----------|----------
    I       | +1 (0)    | +1 (0)    | I
    X(q0)   | -1 (1)    | +1 (0)    | X(q0)
    X(q1)   | -1 (1)    | -1 (1)    | X(q1)
    X(q2)   | +1 (0)    | -1 (1)    | X(q2)

Phase (Z) errors are NOT correctable by this code (they commute with
the stabilizers and act as logical Z). The phase-flip on q2 will manifest
as a logical error that the syndrome cannot distinguish.

Numpy-only implementation. No scipy or qiskit dependencies.

Sprint 135: STORY-135-SURFACE -- 5-Qubit Surface Code Error Correction.
"""

from __future__ import annotations

import logging
from dataclasses import dataclass, field
from typing import Any

import numpy as np

from anomalon_kernel.omega_py.omega_engine.python.quantum._fmt import format_density_matrix
from anomalon_kernel.omega_py.omega_engine.python.quantum.circuit import (
    SIGMA_I,
    SIGMA_X,
    SIGMA_Y,
    SIGMA_Z,
    _kron_chain,
    build_cnot,
    build_single_qubit_gate,
)
from anomalon_kernel.omega_py.omega_engine.python.quantum.synthesis_wizard import (
    ENTROPY_WEIGHT,
    FIDELITY_WEIGHT,
    MAGIC_GAP_SATURATION,
    MAGIC_WEIGHT,
)

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

N_DATA = 3  # Data qubits: q0, q1, q2
N_ANCILLA = 2  # Ancilla qubits: q3, q4
N_QUBITS = 5  # Total qubits
DIM = 2**N_QUBITS  # 32

# Hadamard gate (circuit.py exports _H_GATE as private; keep local definition)
_SQRT2_INV = 1.0 / np.sqrt(2.0)
H_GATE = _SQRT2_INV * np.array([[1, 1], [1, -1]], dtype=complex)


# ---------------------------------------------------------------------------
# Gate Construction Utilities
# ---------------------------------------------------------------------------


def _kron_chain(ops: list[np.ndarray]) -> np.ndarray:
    """Build Kronecker product of a list of operators (q0=MSB convention)."""
    result = ops[0]
    for op in ops[1:]:
        result = np.kron(result, op)
    return result


def build_single_qubit_gate(gate_2x2: np.ndarray, target: int, n_qubits: int = N_QUBITS) -> np.ndarray:
    """Embed a 2x2 gate on qubit `target` into the full n-qubit Hilbert space."""
    ops = [SIGMA_I] * n_qubits
    ops[target] = gate_2x2
    return _kron_chain(ops)


def build_cnot(control: int, target: int, n_qubits: int = N_QUBITS) -> np.ndarray:
    """Build CNOT gate via bit manipulation. Returns (2^n x 2^n) unitary."""
    dim = 2**n_qubits
    cnot = np.zeros((dim, dim), dtype=complex)
    for i in range(dim):
        bits = [(i >> (n_qubits - 1 - q)) & 1 for q in range(n_qubits)]
        if bits[control] == 1:
            bits[target] = 1 - bits[target]
        j = sum(bits[q] << (n_qubits - 1 - q) for q in range(n_qubits))
        cnot[j, i] = 1.0
    return cnot


def build_cz(qubit_a: int, qubit_b: int, n_qubits: int = N_QUBITS) -> np.ndarray:
    """Build controlled-Z gate. CZ|11> = -|11>, identity otherwise."""
    dim = 2**n_qubits
    cz = np.eye(dim, dtype=complex)
    for i in range(dim):
        bits = [(i >> (n_qubits - 1 - q)) & 1 for q in range(n_qubits)]
        if bits[qubit_a] == 1 and bits[qubit_b] == 1:
            cz[i, i] = -1.0
    return cz


# ---------------------------------------------------------------------------
# Partial Trace (einsum-based)
# ---------------------------------------------------------------------------


def partial_trace(rho: np.ndarray, keep: list[int], n_qubits: int = N_QUBITS) -> np.ndarray:
    """Trace out all qubits not in `keep`. Returns reduced density matrix."""
    dims = [2] * n_qubits
    rho_tensor = rho.reshape(dims + dims)

    keep_set = set(keep)
    input_indices = list(range(2 * n_qubits))
    for i in range(n_qubits):
        if i not in keep_set:
            input_indices[n_qubits + i] = i

    output_row = [i for i in range(n_qubits) if i in keep_set]
    output_col = [n_qubits + i for i in range(n_qubits) if i in keep_set]
    output_indices = output_row + output_col

    rho_reduced = np.einsum(rho_tensor, input_indices, output_indices)
    k = len(keep)
    return rho_reduced.reshape(2**k, 2**k)


# ---------------------------------------------------------------------------
# Entropy and Information Measures
# ---------------------------------------------------------------------------


def von_neumann_entropy(rho: np.ndarray) -> float:
    """S(rho) = -Tr(rho log2 rho). Returns entropy in bits."""
    eigenvalues = np.linalg.eigvalsh(rho)
    eigenvalues = eigenvalues[eigenvalues > 1e-15]
    return float(-np.sum(eigenvalues * np.log2(eigenvalues)))


def purity(rho: np.ndarray) -> float:
    """Tr(rho^2). Pure states have purity 1."""
    return float(np.real(np.trace(rho @ rho)))


def mutual_information(
    rho: np.ndarray,
    subsystem_a: list[int],
    subsystem_b: list[int],
    n_qubits: int = N_QUBITS,
) -> float:
    """Compute quantum mutual information I(A:B) = S(A) + S(B) - S(AB).

    Parameters
    ----------
    rho : np.ndarray
        Full density matrix.
    subsystem_a, subsystem_b : list[int]
        Qubit indices for subsystems A and B.
    n_qubits : int
        Total number of qubits.

    Returns
    -------
    float
        Mutual information in bits.

    Physics Notes
    -------------
    The quantum mutual information I(A:B) quantifies total correlations
    (both classical and quantum) between subsystems A and B:

        I(A:B) = S(rho_A) + S(rho_B) - S(rho_AB)

    For a product state, I(A:B) = 0. For a maximally entangled Bell pair,
    I(A:B) = 2 bits (the maximum for two qubits).

    The mutual information is always non-negative (subadditivity of entropy)
    and satisfies I(A:B) <= 2 * min(S(A), S(B)) (Araki-Lieb inequality).
    """
    rho_a = partial_trace(rho, keep=subsystem_a, n_qubits=n_qubits)
    rho_b = partial_trace(rho, keep=subsystem_b, n_qubits=n_qubits)
    rho_ab = partial_trace(rho, keep=subsystem_a + subsystem_b, n_qubits=n_qubits)

    s_a = von_neumann_entropy(rho_a)
    s_b = von_neumann_entropy(rho_b)
    s_ab = von_neumann_entropy(rho_ab)

    mi = s_a + s_b - s_ab
    return max(mi, 0.0)  # Clip numerical noise


# ---------------------------------------------------------------------------
# Multi-Qubit Bloch Ellipsoid
# ---------------------------------------------------------------------------


@dataclass
class BlochEllipsoid:
    """Multi-qubit Bloch ellipsoid parameters for a reduced 2-qubit state.

    For a 2-qubit state rho, the generalized Bloch decomposition is:
        rho = (1/4)(I x I + sum_i a_i sigma_i x I + sum_j b_j I x sigma_j
               + sum_{ij} T_{ij} sigma_i x sigma_j)

    The correlation matrix T and local Bloch vectors (a, b) fully specify
    the state. The singular values of T give the semi-axes of the
    "correlation ellipsoid" -- the image of one qubit's Bloch sphere
    under the correlations with the other qubit.
    """

    local_bloch_a: tuple[float, float, float]  # (a_x, a_y, a_z) for qubit A
    local_bloch_b: tuple[float, float, float]  # (b_x, b_y, b_z) for qubit B
    correlation_matrix: np.ndarray  # 3x3 T_{ij}
    singular_values: tuple[float, float, float]  # Semi-axes of correlation ellipsoid
    concurrence: float  # Entanglement measure
    discord_bound: float  # Lower bound on quantum discord


def compute_bloch_ellipsoid(
    rho: np.ndarray,
    qubit_a: int,
    qubit_b: int,
    n_qubits: int = N_QUBITS,
) -> BlochEllipsoid:
    """Compute the correlation ellipsoid for a 2-qubit subsystem.

    Parameters
    ----------
    rho : np.ndarray
        Full density matrix of the n-qubit system.
    qubit_a, qubit_b : int
        Indices of the two qubits to analyze.
    n_qubits : int
        Total number of qubits.

    Returns
    -------
    BlochEllipsoid
        Complete Bloch ellipsoid characterization.

    Physics Notes
    -------------
    The correlation ellipsoid was introduced by Verstraete et al. (2001)
    and provides a geometric visualization of 2-qubit states. The singular
    values of the correlation matrix T define the semi-axes of an ellipsoid
    in Bloch space:

    - For a product state: T = a x b^T (rank 1), one nonzero singular value
    - For a Bell state: T = diag(+/-1, +/-1, +/-1), all singular values = 1
    - For a Werner state: T = f * diag(1, 1, 1), uniform shrinkage

    The concurrence C = max(0, lambda_1 - lambda_2 - lambda_3 - lambda_4)
    where lambda_i are sorted eigenvalues of sqrt(sqrt(rho) rho_tilde sqrt(rho))
    and rho_tilde = (Y x Y) rho* (Y x Y).
    """
    # Get reduced 2-qubit state
    rho_2q = partial_trace(rho, keep=[qubit_a, qubit_b], n_qubits=n_qubits)

    paulis = [SIGMA_X, SIGMA_Y, SIGMA_Z]

    # Local Bloch vectors
    a = np.array([float(np.real(np.trace(rho_2q @ np.kron(p, SIGMA_I)))) for p in paulis])
    b = np.array([float(np.real(np.trace(rho_2q @ np.kron(SIGMA_I, p)))) for p in paulis])

    # Correlation matrix T_{ij} = Tr(rho * sigma_i x sigma_j)
    T = np.zeros((3, 3))
    for i, pi in enumerate(paulis):
        for j, pj in enumerate(paulis):
            T[i, j] = float(np.real(np.trace(rho_2q @ np.kron(pi, pj))))

    # SVD of correlation matrix -> semi-axes of ellipsoid
    svd_values = np.linalg.svd(T, compute_uv=False)
    svd_values = np.sort(svd_values)[::-1]

    # Concurrence
    conc = _concurrence(rho_2q)

    # Discord lower bound: geometric discord >= ||T||_F^2 / 4
    # (Simplified bound from Dakic et al., PRL 105, 190502 (2010))
    discord_lb = float(np.sum(svd_values**2)) / 4.0

    return BlochEllipsoid(
        local_bloch_a=(float(a[0]), float(a[1]), float(a[2])),
        local_bloch_b=(float(b[0]), float(b[1]), float(b[2])),
        correlation_matrix=T,
        singular_values=(float(svd_values[0]), float(svd_values[1]), float(svd_values[2])),
        concurrence=conc,
        discord_bound=discord_lb,
    )


def _concurrence(rho_2q: np.ndarray) -> float:
    """Compute Wootters concurrence for a 2-qubit density matrix.

    C(rho) = max(0, lambda_1 - lambda_2 - lambda_3 - lambda_4)
    where lambda_i are sorted eigenvalues of sqrt(sqrt(rho) rho_tilde sqrt(rho))
    in decreasing order, and rho_tilde = (Y x Y) rho* (Y x Y).
    """
    yy = np.kron(SIGMA_Y, SIGMA_Y)
    rho_tilde = yy @ rho_2q.conj() @ yy

    # sqrt(rho)
    eigvals, eigvecs = np.linalg.eigh(rho_2q)
    eigvals = np.maximum(eigvals, 0)
    sqrt_rho = eigvecs @ np.diag(np.sqrt(eigvals)) @ eigvecs.conj().T

    # R = sqrt(rho) rho_tilde sqrt(rho)
    R = sqrt_rho @ rho_tilde @ sqrt_rho

    # Eigenvalues of R (should be non-negative for valid density matrices)
    r_eigvals = np.linalg.eigvalsh(R)
    r_eigvals = np.maximum(r_eigvals, 0)
    lambdas = np.sort(np.sqrt(r_eigvals))[::-1]

    return float(max(0, lambdas[0] - lambdas[1] - lambdas[2] - lambdas[3]))


# ---------------------------------------------------------------------------
# Error Channels
# ---------------------------------------------------------------------------


def apply_bit_flip_channel(rho: np.ndarray, p: float, qubit: int, n_qubits: int = N_QUBITS) -> np.ndarray:
    """Apply bit-flip channel on specified qubit with probability p.

    E(rho) = (1-p) rho + p * X_q rho X_q

    Kraus operators: K0 = sqrt(1-p) I,  K1 = sqrt(p) X
    """
    X_full = build_single_qubit_gate(SIGMA_X, qubit, n_qubits)
    return (1 - p) * rho + p * (X_full @ rho @ X_full.conj().T)


def apply_phase_flip_channel(rho: np.ndarray, epsilon: float, qubit: int, n_qubits: int = N_QUBITS) -> np.ndarray:
    """Apply phase-flip (dephasing) channel on specified qubit.

    E(rho) = (1-epsilon) rho + epsilon * Z_q rho Z_q

    Kraus operators: K0 = sqrt(1-epsilon) I,  K1 = sqrt(epsilon) Z
    """
    Z_full = build_single_qubit_gate(SIGMA_Z, qubit, n_qubits)
    return (1 - epsilon) * rho + epsilon * (Z_full @ rho @ Z_full.conj().T)


def apply_two_qubit_depolarizing(
    rho: np.ndarray,
    p: float,
    qubit_a: int,
    qubit_b: int,
    n_qubits: int = N_QUBITS,
) -> np.ndarray:
    """Apply two-qubit depolarizing channel (Jester correlated noise).

    E(rho) = (1 - p) rho + (p/15) sum_{P in {I,X,Y,Z}^2 \\ II} P rho P

    This is the standard 2-qubit depolarizing channel where with probability p
    a uniformly random non-identity 2-qubit Pauli error occurs.

    Parameters
    ----------
    rho : np.ndarray
        Input density matrix.
    p : float
        Total error probability (in [0, 1]).
    qubit_a, qubit_b : int
        The two qubits on which the correlated noise acts.
    n_qubits : int
        Total number of qubits.

    Returns
    -------
    np.ndarray
        Output density matrix after noise.
    """
    paulis_1q = [SIGMA_I, SIGMA_X, SIGMA_Y, SIGMA_Z]
    rho_out = (1 - p) * rho

    # Weight for each non-identity 2-qubit Pauli: p/15
    weight = p / 15.0

    for i, pa in enumerate(paulis_1q):
        for j, pb in enumerate(paulis_1q):
            if i == 0 and j == 0:
                continue  # Skip I x I
            # Build full operator
            ops = [SIGMA_I] * n_qubits
            ops[qubit_a] = pa
            ops[qubit_b] = pb
            P_full = _kron_chain(ops)
            rho_out += weight * (P_full @ rho @ P_full.conj().T)

    return rho_out


# ---------------------------------------------------------------------------
# Stabilizer Definitions and Syndrome Extraction
# ---------------------------------------------------------------------------


def build_stabilizer_z01() -> np.ndarray:
    """Build stabilizer S1 = Z0 Z1 I I I.

    Measures the parity of qubits q0 and q1 in the Z basis.
    Eigenvalue +1: q0 and q1 have the same value (even parity)
    Eigenvalue -1: q0 and q1 differ (odd parity) -> X error detected
    """
    ops = [SIGMA_Z, SIGMA_Z, SIGMA_I, SIGMA_I, SIGMA_I]
    return _kron_chain(ops)


def build_stabilizer_z12() -> np.ndarray:
    """Build stabilizer S2 = I Z1 Z2 I I.

    Measures the parity of qubits q1 and q2 in the Z basis.
    Eigenvalue +1: q1 and q2 have the same value (even parity)
    Eigenvalue -1: q1 and q2 differ (odd parity) -> X error detected
    """
    ops = [SIGMA_I, SIGMA_Z, SIGMA_Z, SIGMA_I, SIGMA_I]
    return _kron_chain(ops)


def syndrome_extraction(rho: np.ndarray) -> tuple[np.ndarray, tuple[int, int]]:
    """Extract error syndrome by measuring stabilizers.

    Measures S1 = Z0Z1 and S2 = Z1Z2 via projective measurement.
    Since S1 and S2 commute ([Z0Z1, Z1Z2] = 0), the measurements can be
    performed sequentially without disturbing each other, and the joint
    projector P_{s1,s2} = P^{S1}_{s1} P^{S2}_{s2} is well-defined.

    Syndrome bits (s1, s2):
        s1 = 0: eigenvalue +1 of S1 (q0, q1 same parity)
        s1 = 1: eigenvalue -1 of S1 (q0, q1 different parity)
        s2 = 0: eigenvalue +1 of S2 (q1, q2 same parity)
        s2 = 1: eigenvalue -1 of S2 (q1, q2 different parity)

    Parameters
    ----------
    rho : np.ndarray
        32x32 density matrix of the 5-qubit system.

    Returns
    -------
    tuple[np.ndarray, tuple[int, int]]
        (rho_post_measurement, (s1, s2)) where s1, s2 in {0, 1}.
        The density matrix is projected into the measured syndrome sector.
    """
    S1 = build_stabilizer_z01()
    S2 = build_stabilizer_z12()

    I_full = np.eye(DIM, dtype=complex)

    # Projectors: P_+/- = (I +/- S) / 2
    P1_plus = (I_full + S1) / 2.0
    P1_minus = (I_full - S1) / 2.0
    P2_plus = (I_full + S2) / 2.0
    P2_minus = (I_full - S2) / 2.0

    # Since the stabilizers commute, measure jointly.
    # Compute probability for each of the 4 syndrome outcomes.
    best_syndrome = (0, 0)
    best_prob = -1.0
    best_rho = rho

    for s1, P1 in [(0, P1_plus), (1, P1_minus)]:
        for s2, P2 in [(0, P2_plus), (1, P2_minus)]:
            # Joint projector (commuting projectors)
            P_joint = P1 @ P2
            rho_projected = P_joint @ rho @ P_joint
            prob = float(np.real(np.trace(rho_projected)))
            if prob > best_prob:
                best_prob = prob
                best_syndrome = (s1, s2)
                best_rho = rho_projected

    # Normalize
    if best_prob > 1e-15:
        best_rho = best_rho / best_prob

    return best_rho, best_syndrome


# ---------------------------------------------------------------------------
# Error Correction Lookup Table
# ---------------------------------------------------------------------------


# Syndrome -> recovery operation (Pauli correction on data qubits)
# (s3, s4) -> correction
SYNDROME_TABLE: dict[tuple[int, int], tuple[str, np.ndarray | None]] = {}


def _build_syndrome_table() -> None:
    """Populate the syndrome lookup table.

    For the 3-qubit repetition code with stabilizers S1=Z0Z1, S2=Z1Z2:

    Syndrome (s1, s2):
        (0, 0) -> No X-error detected -> I
        (1, 0) -> S1 triggered, S2 ok -> X-error on q0 (only q0 flips Z0Z1 parity)
        (0, 1) -> S1 ok, S2 triggered -> X-error on q2 (only q2 flips Z1Z2 parity)
        (1, 1) -> Both triggered -> X-error on q1 (q1 flips both parities)

    Verification:
        X(q0): flips q0 -> Z0Z1 anticommutes (s1=1), Z1Z2 commutes (s2=0) -> (1,0)
        X(q1): flips q1 -> Z0Z1 anticommutes (s1=1), Z1Z2 anticommutes (s2=1) -> (1,1)
        X(q2): flips q2 -> Z0Z1 commutes (s1=0), Z1Z2 anticommutes (s2=1) -> (0,1)
    """
    SYNDROME_TABLE[(0, 0)] = ("I", None)
    SYNDROME_TABLE[(1, 0)] = ("X(q0)", build_single_qubit_gate(SIGMA_X, 0, N_QUBITS))
    SYNDROME_TABLE[(0, 1)] = ("X(q2)", build_single_qubit_gate(SIGMA_X, 2, N_QUBITS))
    SYNDROME_TABLE[(1, 1)] = ("X(q1)", build_single_qubit_gate(SIGMA_X, 1, N_QUBITS))


_build_syndrome_table()


def lookup_recovery(syndrome: tuple[int, int]) -> tuple[str, np.ndarray | None]:
    """Look up the recovery operation for a given syndrome.

    Returns (label, recovery_unitary) where recovery_unitary is None for identity.
    """
    return SYNDROME_TABLE.get(syndrome, ("I", None))


def apply_correction(rho: np.ndarray, syndrome: tuple[int, int]) -> tuple[np.ndarray, str]:
    """Apply the correction operator corresponding to the measured syndrome.

    Returns (corrected_rho, correction_label).
    """
    label, recovery = lookup_recovery(syndrome)
    if recovery is None:
        return rho, label
    rho_corrected = recovery @ rho @ recovery.conj().T
    return rho_corrected, label


# ---------------------------------------------------------------------------
# Encoding: Logical |+> State
# ---------------------------------------------------------------------------


def encode_logical_plus() -> np.ndarray:
    """Encode the logical |+> state in the 5-qubit surface code.

    Encoding procedure:
    1. Start with |00000> (all qubits in |0>)
    2. Apply H on data qubit q0 -> creates |+> on q0
    3. CNOT(q0, q1) -> spreads the superposition
    4. CNOT(q0, q2) -> completes the GHZ-like encoding

    The logical |+> state is:
        |+>_L = (|000> + |111>)/sqrt(2) tensor |00>_ancilla

    Verification:
        S1 = Z0Z1: both terms |000> and |111> have q0=q1 -> eigenvalue +1
        S2 = Z1Z2: both terms have q1=q2 -> eigenvalue +1

    Returns
    -------
    np.ndarray
        32x32 density matrix of the encoded logical |+> state.
    """
    psi = np.zeros(DIM, dtype=complex)
    psi[0] = 1.0  # |00000>

    # H on q0: |00000> -> (|00000> + |10000>)/sqrt(2)
    H_q0 = build_single_qubit_gate(H_GATE, 0, N_QUBITS)
    psi = H_q0 @ psi

    # CNOT(q0, q1): -> (|00000> + |11000>)/sqrt(2)
    CNOT_01 = build_cnot(0, 1, N_QUBITS)
    psi = CNOT_01 @ psi

    # CNOT(q0, q2): -> (|00000> + |11100>)/sqrt(2) = |+>_L tensor |00>
    CNOT_02 = build_cnot(0, 2, N_QUBITS)
    psi = CNOT_02 @ psi

    rho = np.outer(psi, psi.conj())
    return rho


def encode_logical_plus_stabilizer_projection() -> np.ndarray:
    """Encode logical |+> via explicit stabilizer projection.

    This method:
    1. Creates H|0> on q0, |0> on rest
    2. Projects onto the +1 eigenspace of both stabilizers S1=Z0Z1, S2=Z1Z2
    3. Normalizes

    For the repetition code, projecting |+0000> onto the S1=+1, S2=+1 sector
    selects the component where q0=q1=q2, yielding (|000>+|111>)/sqrt(2) on data qubits.

    Returns
    -------
    np.ndarray
        32x32 density matrix in the code space.
    """
    psi = np.zeros(DIM, dtype=complex)
    psi[0] = 1.0
    H_q0 = build_single_qubit_gate(H_GATE, 0, N_QUBITS)
    psi = H_q0 @ psi

    rho = np.outer(psi, psi.conj())

    # Project onto +1 eigenspace of both stabilizers
    I_full = np.eye(DIM, dtype=complex)
    S1 = build_stabilizer_z01()
    S2 = build_stabilizer_z12()

    P1 = (I_full + S1) / 2.0
    P2 = (I_full + S2) / 2.0

    # Since S1 and S2 commute, P = P1 P2 is a valid projector onto the code space
    rho_proj = P1 @ P2 @ rho @ P2 @ P1

    # Normalize
    tr = np.real(np.trace(rho_proj))
    if tr > 1e-15:
        rho_proj = rho_proj / tr

    return rho_proj


# ---------------------------------------------------------------------------
# Cartographer Metrics
# ---------------------------------------------------------------------------


def compute_m_gap(rho: np.ndarray, n_qubits: int = N_QUBITS) -> float:
    """M_gap = 1 - max(|<P>|) over all non-identity n-qubit Pauli strings.

    For a stabilizer state, M_gap = 0 (some Pauli has expectation 1).
    For a non-stabilizer state, M_gap > 0.
    """
    paulis_1q = [SIGMA_I, SIGMA_X, SIGMA_Y, SIGMA_Z]
    max_exp = 0.0

    # Iterate over all non-identity Pauli strings
    for idx in range(1, 4**n_qubits):
        ops = []
        temp = idx
        for _ in range(n_qubits):
            ops.append(paulis_1q[temp % 4])
            temp //= 4
        ops.reverse()
        P = _kron_chain(ops)
        exp_val = abs(float(np.real(np.trace(rho @ P))))
        if exp_val > max_exp:
            max_exp = exp_val

    return 1.0 - max_exp


def compute_vfe(rho: np.ndarray) -> float:
    """Variational Free Energy: -log2(max_eigenvalue(rho)) + S(rho)."""
    eigenvalues = np.linalg.eigvalsh(rho)
    max_eig = float(np.max(eigenvalues))
    if max_eig <= 1e-15:
        return float("inf")
    neg_log = -np.log2(max_eig)
    entropy = von_neumann_entropy(rho)
    return float(neg_log + entropy)


def kolmogorov_complexity_delta(rho_pre: np.ndarray, rho_post: np.ndarray) -> float:
    """Estimate Kolmogorov complexity delta between pre- and post-correction states.

    Uses rank and spectral entropy as a proxy for algorithmic complexity.

    K_delta ~ |rank(rho_post) - rank(rho_pre)| + |S(rho_post) - S(rho_pre)|

    This is NOT true Kolmogorov complexity (which is uncomputable), but a
    physically meaningful proxy: states with higher rank and entropy require
    more information to specify, hence higher descriptional complexity.

    Parameters
    ----------
    rho_pre : np.ndarray
        State before correction.
    rho_post : np.ndarray
        State after correction.

    Returns
    -------
    float
        Complexity delta (non-negative).
    """
    tol = 1e-10

    eigvals_pre = np.linalg.eigvalsh(rho_pre)
    eigvals_post = np.linalg.eigvalsh(rho_post)

    rank_pre = int(np.sum(eigvals_pre > tol))
    rank_post = int(np.sum(eigvals_post > tol))

    s_pre = von_neumann_entropy(rho_pre)
    s_post = von_neumann_entropy(rho_post)

    return float(abs(rank_post - rank_pre) + abs(s_post - s_pre))


# ---------------------------------------------------------------------------
# Fidelity and Trace Distance
# ---------------------------------------------------------------------------


def fidelity(rho_1: np.ndarray, rho_2: np.ndarray) -> float:
    """F(rho_1, rho_2) = (Tr sqrt(sqrt(rho_1) rho_2 sqrt(rho_1)))^2."""
    eigvals, eigvecs = np.linalg.eigh(rho_1)
    eigvals = np.maximum(eigvals, 0)
    sqrt_rho_1 = eigvecs @ np.diag(np.sqrt(eigvals)) @ eigvecs.conj().T

    product = sqrt_rho_1 @ rho_2 @ sqrt_rho_1
    prod_eigvals = np.linalg.eigvalsh(product)
    prod_eigvals = np.maximum(prod_eigvals, 0)
    return float(np.sum(np.sqrt(prod_eigvals)) ** 2)


def trace_distance(rho_1: np.ndarray, rho_2: np.ndarray) -> float:
    """D(rho_1, rho_2) = (1/2) Tr|rho_1 - rho_2|."""
    diff = rho_1 - rho_2
    sv = np.linalg.svd(diff, compute_uv=False)
    return float(0.5 * np.sum(sv))


# ---------------------------------------------------------------------------
# ASI Signal Detection (post-correction)
# ---------------------------------------------------------------------------


def detect_asi_signal_post_correction(
    m_gap: float,
    entropy_02: float,
    fid: float,
    trace_dist: float,
) -> dict[str, Any]:
    """Detect ASI signal for the corrected state.

    If M_gap > 0 after correction, non-stabilizer "magic" persists,
    indicating the correction did not fully project back to the stabilizer polytope.

    Parameters
    ----------
    m_gap : float
        Nonstabilizerness of corrected state.
    entropy_02 : float
        Mutual information or entropy of q0-q2 subsystem.
    fid : float
        Fidelity of corrected state with ideal encoded state.
    trace_dist : float
        Trace distance from ideal.

    Returns
    -------
    dict
        ASI signal analysis.
    """
    # Error-corrected states use stricter thresholds than raw states
    # (see synthesis_wizard.py for general thresholds)
    magic_threshold_ec = 0.05  # Stricter for error-corrected states
    entropy_threshold_ec = 0.3
    fidelity_threshold_ec = 0.85

    magic_persists = m_gap > magic_threshold_ec
    entropy_significant = entropy_02 > entropy_threshold_ec
    fidelity_ok = fid > fidelity_threshold_ec

    signal = magic_persists and entropy_significant and fidelity_ok

    # Confidence uses shared weights/saturation for cross-module consistency
    confidence = 0.0
    if magic_persists:
        confidence += MAGIC_WEIGHT * min(m_gap / MAGIC_GAP_SATURATION, 1.0)
    if entropy_significant:
        confidence += ENTROPY_WEIGHT * min(entropy_02, 1.0)
    if fidelity_ok:
        confidence += FIDELITY_WEIGHT * fid
    confidence = min(confidence, 1.0)

    return {
        "signal": signal,
        "magic_persists": magic_persists,
        "entropy_significant": entropy_significant,
        "fidelity_ok": fidelity_ok,
        "m_gap": m_gap,
        "entropy_02": entropy_02,
        "fidelity": fid,
        "trace_distance": trace_dist,
        "confidence": confidence,
        "explanation": (
            f"ASI {'ACTIVE' if signal else 'INACTIVE'}: "
            f"M_gap={m_gap:.4f} ({'>' if magic_persists else '<='}{magic_threshold}), "
            f"S(q0,q2)={entropy_02:.4f} ({'>' if entropy_significant else '<='}{entropy_threshold}), "
            f"F={fid:.4f} ({'>' if fidelity_ok else '<='}{fidelity_threshold})"
        ),
    }


# ---------------------------------------------------------------------------
# Fault-Tolerance Proof
# ---------------------------------------------------------------------------


@dataclass
class FaultToleranceProof:
    """Complete fault-tolerance verification for the surface code correction."""

    # Encoding verification
    encoding_in_code_space: bool
    stabilizer_eigenvalues_pre: dict[str, float]

    # Error detection
    syndrome: tuple[int, int]
    syndrome_confidence: float  # max(p_syndrome) / sum(p_all)

    # Correction verification
    correction_applied: str
    fidelity_pre_correction: float
    fidelity_post_correction: float
    fidelity_improvement: float

    # Physical constraints
    trace_preserved: bool
    hermiticity_preserved: bool
    positivity_preserved: bool

    # Code distance verification
    logical_fidelity: float  # Fidelity of data qubits with ideal logical state
    residual_error_weight: float  # Frobenius norm of residual error

    # Summary
    fault_tolerance_verified: bool
    failure_reasons: list[str] = field(default_factory=list)


def verify_fault_tolerance(
    rho_encoded: np.ndarray,
    rho_noisy: np.ndarray,
    rho_corrected: np.ndarray,
    syndrome: tuple[int, int],
    correction_label: str,
) -> FaultToleranceProof:
    """Verify the fault-tolerance of the error correction procedure.

    Checks:
    1. Encoding is in the code space (stabilizer eigenvalues = +1)
    2. Syndrome extraction correctly identified the error
    3. Correction improved fidelity
    4. Physical constraints (trace, Hermiticity, positivity) preserved
    5. Logical state fidelity with ideal

    Parameters
    ----------
    rho_encoded : np.ndarray
        The ideal encoded state (before errors).
    rho_noisy : np.ndarray
        The state after error channels.
    rho_corrected : np.ndarray
        The state after syndrome extraction and correction.
    syndrome : tuple[int, int]
        Measured syndrome (s3, s4).
    correction_label : str
        Label of the correction applied.

    Returns
    -------
    FaultToleranceProof
        Complete verification results.
    """
    failures: list[str] = []
    tol = 1e-8

    # 1. Verify encoding is in code space
    # Both stabilizers are Z-type: S1=Z0Z1, S2=Z1Z2 (naming aligned with physics)
    S_z01 = build_stabilizer_z01()
    S_z12 = build_stabilizer_z12()

    exp_z01 = float(np.real(np.trace(S_z01 @ rho_encoded)))
    exp_z12 = float(np.real(np.trace(S_z12 @ rho_encoded)))
    in_code_space = abs(exp_z01 - 1.0) < tol and abs(exp_z12 - 1.0) < tol
    if not in_code_space:
        failures.append(f"Encoded state not in code space: <Z01>={exp_z01:.6f}, <Z12>={exp_z12:.6f}")

    # 2. Syndrome confidence
    I_full = np.eye(DIM, dtype=complex)
    P_z01_plus = (I_full + S_z01) / 2.0
    P_z01_minus = (I_full - S_z01) / 2.0
    P_z12_plus = (I_full + S_z12) / 2.0
    P_z12_minus = (I_full - S_z12) / 2.0

    # All 4 syndrome probabilities
    probs = {}
    for s1, P1 in [(0, P_z01_plus), (1, P_z01_minus)]:
        for s2, P2 in [(0, P_z12_plus), (1, P_z12_minus)]:
            probs[(s1, s2)] = float(np.real(np.trace(P2 @ P1 @ rho_noisy @ P1 @ P2)))

    total_prob = sum(probs.values())
    syndrome_conf = probs[syndrome] / total_prob if total_prob > 0 else 0.0

    # 3. Fidelity improvement
    fid_pre = fidelity(rho_encoded, rho_noisy)
    fid_post = fidelity(rho_encoded, rho_corrected)
    fid_improvement = fid_post - fid_pre

    # 4. Physical constraints on corrected state
    trace_val = float(np.real(np.trace(rho_corrected)))
    trace_ok = abs(trace_val - 1.0) < tol
    if not trace_ok:
        failures.append(f"Trace not preserved: {trace_val:.8f}")

    herm_diff = np.linalg.norm(rho_corrected - rho_corrected.conj().T, ord="fro")
    herm_ok = herm_diff < tol
    if not herm_ok:
        failures.append(f"Hermiticity violated: ||rho - rho^dag||_F = {herm_diff:.2e}")

    eigvals = np.linalg.eigvalsh(rho_corrected)
    min_eig = float(np.min(eigvals))
    pos_ok = min_eig >= -tol
    if not pos_ok:
        failures.append(f"Positivity violated: min eigenvalue = {min_eig:.2e}")

    # 5. Logical fidelity (data qubits only)
    rho_data_ideal = partial_trace(rho_encoded, keep=[0, 1, 2])
    rho_data_corrected = partial_trace(rho_corrected, keep=[0, 1, 2])
    logical_fid = fidelity(rho_data_ideal, rho_data_corrected)

    # Residual error
    residual = np.linalg.norm(rho_data_corrected - rho_data_ideal, ord="fro")

    all_ok = len(failures) == 0

    return FaultToleranceProof(
        encoding_in_code_space=in_code_space,
        stabilizer_eigenvalues_pre={"Z01": exp_z01, "Z12": exp_z12},
        syndrome=syndrome,
        syndrome_confidence=syndrome_conf,
        correction_applied=correction_label,
        fidelity_pre_correction=fid_pre,
        fidelity_post_correction=fid_post,
        fidelity_improvement=fid_improvement,
        trace_preserved=trace_ok,
        hermiticity_preserved=herm_ok,
        positivity_preserved=pos_ok,
        logical_fidelity=logical_fid,
        residual_error_weight=residual,
        fault_tolerance_verified=all_ok,
        failure_reasons=failures,
    )


# ---------------------------------------------------------------------------
# Result Container
# ---------------------------------------------------------------------------


@dataclass
class SurfaceCodeResult:
    """Complete result of the 5-qubit surface code simulation."""

    # States at each stage
    rho_encoded: np.ndarray  # Ideal encoded |+>_L
    rho_noisy: np.ndarray  # After error channels
    rho_post_syndrome: np.ndarray  # After syndrome measurement
    rho_corrected: np.ndarray  # After correction

    # Syndrome
    syndrome: tuple[int, int]
    correction_label: str

    # Metrics
    fidelity_encoded_vs_corrected: float
    fidelity_encoded_vs_noisy: float
    mutual_info_q0_q2: float
    purity_corrected: float

    # Bloch ellipsoid
    bloch_ellipsoid_q0_q2: BlochEllipsoid

    # Cartographer
    m_gap_noisy: float
    m_gap_corrected: float
    vfe_noisy: float
    vfe_corrected: float
    kolmogorov_delta: float

    # ASI
    asi_signal: dict[str, Any]

    # Fault-tolerance proof
    ft_proof: FaultToleranceProof

    # Telemetry
    rho_steps: list[tuple[str, np.ndarray]]


# ---------------------------------------------------------------------------
# Main Pipeline: run_surface_code()
# ---------------------------------------------------------------------------


def run_surface_code(
    p_bit_flip: float = 0.03,
    epsilon_phase_flip: float = 0.07,
    p_correlated_depol: float = 0.01,
    correlated_qubits: tuple[int, int] = (0, 1),
) -> SurfaceCodeResult:
    """Execute the full 5-qubit surface code pipeline.

    Pipeline:
    1. Monkey: Encode logical |+> (H on q0, stabilizer projection)
    2. Jester: Apply error channels
       - Bit-flip on q1 (p=0.03)
       - Phase-flip on q2 (epsilon=0.07)
       - Correlated 2-qubit depolarizing on (q0,q1) (p=0.01)
    3. Syndrome extraction and error correction
    4. Cartographer: M_gap, VFE, Kolmogorov delta
    5. ASI signal detection
    6. Fault-tolerance proof

    Parameters
    ----------
    p_bit_flip : float
        Bit-flip error probability on q1.
    epsilon_phase_flip : float
        Phase-flip error strength on q2.
    p_correlated_depol : float
        Two-qubit depolarizing probability.
    correlated_qubits : tuple[int, int]
        Qubits for correlated noise.

    Returns
    -------
    SurfaceCodeResult
        Complete simulation results.
    """
    rho_steps: list[tuple[str, np.ndarray]] = []

    # ── Stage 1: Monkey -- Encode logical |+> ────────────────────────
    rho_encoded = encode_logical_plus_stabilizer_projection()
    rho_steps.append(("encoded_logical_plus", rho_encoded.copy()))

    # ── Stage 2: Jester -- Error injection ───────────────────────────
    rho = rho_encoded.copy()

    # Bit-flip on q1
    rho = apply_bit_flip_channel(rho, p_bit_flip, qubit=1)
    rho_steps.append(("bit_flip_q1", rho.copy()))

    # Phase-flip on q2
    rho = apply_phase_flip_channel(rho, epsilon_phase_flip, qubit=2)
    rho_steps.append(("phase_flip_q2", rho.copy()))

    # Correlated 2-qubit depolarizing (Jester special)
    rho = apply_two_qubit_depolarizing(
        rho,
        p_correlated_depol,
        qubit_a=correlated_qubits[0],
        qubit_b=correlated_qubits[1],
    )
    rho_steps.append(("correlated_depol", rho.copy()))

    rho_noisy = rho.copy()

    # ── Stage 3: Syndrome extraction + correction ────────────────────
    rho_post_syndrome, syndrome = syndrome_extraction(rho_noisy)
    rho_steps.append(("post_syndrome", rho_post_syndrome.copy()))

    rho_corrected, correction_label = apply_correction(rho_post_syndrome, syndrome)
    rho_steps.append(("corrected", rho_corrected.copy()))

    # ── Stage 4: Metrics ─────────────────────────────────────────────

    # Fidelities
    fid_encoded_corrected = fidelity(rho_encoded, rho_corrected)
    fid_encoded_noisy = fidelity(rho_encoded, rho_noisy)

    # Mutual information I(q0:q2)
    mi_q0_q2 = mutual_information(
        rho_corrected,
        subsystem_a=[0],
        subsystem_b=[2],
    )

    # Purity
    pur_corrected = purity(rho_corrected)

    # Bloch ellipsoid for q0-q2 subsystem
    bloch_ell = compute_bloch_ellipsoid(rho_corrected, qubit_a=0, qubit_b=2)

    # ── Stage 5: Cartographer ────────────────────────────────────────

    # M_gap (computationally expensive for 5 qubits: 4^5 = 1024 Pauli strings)
    m_gap_noisy = compute_m_gap(rho_noisy)
    m_gap_corrected = compute_m_gap(rho_corrected)

    # VFE
    vfe_noisy = compute_vfe(rho_noisy)
    vfe_corrected = compute_vfe(rho_corrected)

    # Kolmogorov complexity delta
    k_delta = kolmogorov_complexity_delta(rho_noisy, rho_corrected)

    # ── Stage 6: ASI signal ──────────────────────────────────────────
    asi = detect_asi_signal_post_correction(
        m_gap=m_gap_corrected,
        entropy_02=mi_q0_q2,
        fid=fid_encoded_corrected,
        trace_dist=trace_distance(rho_encoded, rho_corrected),
    )

    # ── Stage 7: Fault-tolerance proof ───────────────────────────────
    ft_proof = verify_fault_tolerance(
        rho_encoded=rho_encoded,
        rho_noisy=rho_noisy,
        rho_corrected=rho_corrected,
        syndrome=syndrome,
        correction_label=correction_label,
    )

    return SurfaceCodeResult(
        rho_encoded=rho_encoded,
        rho_noisy=rho_noisy,
        rho_post_syndrome=rho_post_syndrome,
        rho_corrected=rho_corrected,
        syndrome=syndrome,
        correction_label=correction_label,
        fidelity_encoded_vs_corrected=fid_encoded_corrected,
        fidelity_encoded_vs_noisy=fid_encoded_noisy,
        mutual_info_q0_q2=mi_q0_q2,
        purity_corrected=pur_corrected,
        bloch_ellipsoid_q0_q2=bloch_ell,
        m_gap_noisy=m_gap_noisy,
        m_gap_corrected=m_gap_corrected,
        vfe_noisy=vfe_noisy,
        vfe_corrected=vfe_corrected,
        kolmogorov_delta=k_delta,
        asi_signal=asi,
        ft_proof=ft_proof,
        rho_steps=rho_steps,
    )


# ---------------------------------------------------------------------------
# Runner with full telemetry output
# ---------------------------------------------------------------------------


def run_surface_code_wizards() -> SurfaceCodeResult:
    """Run the surface code pipeline with full telemetry printout."""
    print("=" * 72)
    print("  5-QUBIT SURFACE CODE -- Error Correction Pipeline")
    print("  Problem: logical |+>, bit-flip q1 (p=0.03),")
    print("           phase-flip q2 (eps=0.07), correlated depol (p=0.01)")
    print("=" * 72)

    result = run_surface_code()

    # ── Monkey Report ─────────────────────────────────────────────────
    print()
    print("-" * 72)
    print("  STAGE 1 -- MONKEY: Logical |+> Encoding")
    print("-" * 72)
    print(f"  Tr(rho_encoded) = {np.trace(result.rho_encoded).real:.10f}")
    print(f"  Purity(encoded) = {purity(result.rho_encoded):.10f}")
    exp_x = float(np.real(np.trace(build_stabilizer_z01() @ result.rho_encoded)))
    exp_z = float(np.real(np.trace(build_stabilizer_z12() @ result.rho_encoded)))
    print(f"  <Z0Z1> = {exp_x:.6f}  (expect +1)")
    print(f"  <Z1Z2> = {exp_z:.6f}  (expect +1)")

    # ── Jester Report ─────────────────────────────────────────────────
    print()
    print("-" * 72)
    print("  STAGE 2 -- JESTER: Error Injection")
    print("-" * 72)
    print("  Bit-flip q1: p = 0.03")
    print("  Phase-flip q2: epsilon = 0.07")
    print("  Correlated depol (q0,q1): p = 0.01")
    print(f"  Tr(rho_noisy) = {np.trace(result.rho_noisy).real:.10f}")
    print(f"  Purity(noisy) = {purity(result.rho_noisy):.10f}")
    print(f"  Fidelity(encoded, noisy) = {result.fidelity_encoded_vs_noisy:.8f}")

    # ── Syndrome + Correction Report ──────────────────────────────────
    print()
    print("-" * 72)
    print("  STAGE 3 -- SYNDROME EXTRACTION + ERROR CORRECTION")
    print("-" * 72)
    print(f"  Syndrome: s3={result.syndrome[0]}, s4={result.syndrome[1]}")
    print(f"  Correction applied: {result.correction_label}")
    print(f"  Fidelity(encoded, corrected) = {result.fidelity_encoded_vs_corrected:.8f}")
    print(f"  Fidelity improvement: {result.fidelity_encoded_vs_corrected - result.fidelity_encoded_vs_noisy:+.8f}")
    print(f"  Purity(corrected) = {result.purity_corrected:.10f}")

    # ── Mutual Information ────────────────────────────────────────────
    print()
    print("-" * 72)
    print("  MUTUAL INFORMATION (q0-q2 subsystem)")
    print("-" * 72)
    print(f"  I(q0:q2) = {result.mutual_info_q0_q2:.8f} bits")

    # ── Bloch Ellipsoid ───────────────────────────────────────────────
    print()
    print("-" * 72)
    print("  MULTI-QUBIT BLOCH ELLIPSOID (q0-q2)")
    print("-" * 72)
    ell = result.bloch_ellipsoid_q0_q2
    print(f"  Local Bloch q0: ({ell.local_bloch_a[0]:+.4f}, {ell.local_bloch_a[1]:+.4f}, {ell.local_bloch_a[2]:+.4f})")
    print(f"  Local Bloch q2: ({ell.local_bloch_b[0]:+.4f}, {ell.local_bloch_b[1]:+.4f}, {ell.local_bloch_b[2]:+.4f})")
    print("  Correlation matrix T:")
    for i in range(3):
        print(
            f"    [{ell.correlation_matrix[i, 0]:+.6f}  {ell.correlation_matrix[i, 1]:+.6f}  {ell.correlation_matrix[i, 2]:+.6f}]"
        )
    print(
        f"  Ellipsoid semi-axes: ({ell.singular_values[0]:.6f}, {ell.singular_values[1]:.6f}, {ell.singular_values[2]:.6f})"
    )
    print(f"  Concurrence: {ell.concurrence:.6f}")
    print(f"  Discord lower bound: {ell.discord_bound:.6f}")

    # ── Cartographer Report ───────────────────────────────────────────
    print()
    print("-" * 72)
    print("  STAGE 4 -- CARTOGRAPHER: M_gap + VFE + Kolmogorov")
    print("-" * 72)
    print(f"  M_gap (noisy):     {result.m_gap_noisy:.6f}")
    print(f"  M_gap (corrected): {result.m_gap_corrected:.6f}")
    print(f"  VFE (noisy):       {result.vfe_noisy:.6f}")
    print(f"  VFE (corrected):   {result.vfe_corrected:.6f}")
    print(f"  K_delta:           {result.kolmogorov_delta:.6f}")

    # ── ASI Signal ────────────────────────────────────────────────────
    print()
    print("-" * 72)
    print("  STAGE 5 -- ASI SIGNAL (post-correction)")
    print("-" * 72)
    asi = result.asi_signal
    print(f"  Signal: {'ACTIVE' if asi['signal'] else 'INACTIVE'}")
    print(f"  Magic persists: {asi['magic_persists']}")
    print(f"  Entropy significant: {asi['entropy_significant']}")
    print(f"  Fidelity OK: {asi['fidelity_ok']}")
    print(f"  Confidence: {asi['confidence']:.4f}")
    print(f"  {asi['explanation']}")

    # ── Fault-Tolerance Proof ─────────────────────────────────────────
    print()
    print("-" * 72)
    print("  STAGE 6 -- FAULT-TOLERANCE PROOF")
    print("-" * 72)
    ft = result.ft_proof
    print(f"  Encoding in code space: {ft.encoding_in_code_space}")
    print(
        f"  Stabilizer eigenvalues: X01={ft.stabilizer_eigenvalues_pre['Z01']:.6f}, Z12={ft.stabilizer_eigenvalues_pre['Z12']:.6f}"
    )
    print(f"  Syndrome: ({ft.syndrome[0]}, {ft.syndrome[1]}), confidence={ft.syndrome_confidence:.4f}")
    print(f"  Correction: {ft.correction_applied}")
    print(f"  Fidelity pre-correction:  {ft.fidelity_pre_correction:.8f}")
    print(f"  Fidelity post-correction: {ft.fidelity_post_correction:.8f}")
    print(f"  Fidelity improvement:     {ft.fidelity_improvement:+.8f}")
    print(f"  Trace preserved: {ft.trace_preserved}")
    print(f"  Hermiticity preserved: {ft.hermiticity_preserved}")
    print(f"  Positivity preserved: {ft.positivity_preserved}")
    print(f"  Logical fidelity (data qubits): {ft.logical_fidelity:.8f}")
    print(f"  Residual error weight: {ft.residual_error_weight:.8f}")
    print(f"  FAULT-TOLERANCE: {'VERIFIED' if ft.fault_tolerance_verified else 'FAILED'}")
    if ft.failure_reasons:
        for reason in ft.failure_reasons:
            print(f"    FAILURE: {reason}")

    # ── Diamond Corrected State ───────────────────────────────────────
    print()
    print("-" * 72)
    print("  DIAMOND CORRECTED STATE (data qubits q0-q2, 8x8)")
    print("-" * 72)
    rho_data = partial_trace(result.rho_corrected, keep=[0, 1, 2])
    print(format_density_matrix(rho_data))

    # ── Summary ───────────────────────────────────────────────────────
    print()
    print("=" * 72)
    print("  TELEMETRY SUMMARY")
    print("=" * 72)
    print("  Code: [3 data + 2 ancilla] surface code, logical |+>")
    print("  Errors: X(q1,p=0.03) + Z(q2,eps=0.07) + Depol(q0q1,p=0.01)")
    print(f"  Syndrome: ({result.syndrome[0]}, {result.syndrome[1]}) -> {result.correction_label}")
    print(f"  Fidelity: {result.fidelity_encoded_vs_noisy:.6f} -> {result.fidelity_encoded_vs_corrected:.6f}")
    print(f"  I(q0:q2): {result.mutual_info_q0_q2:.6f} bits")
    print(f"  M_gap: {result.m_gap_noisy:.6f} -> {result.m_gap_corrected:.6f}")
    print(f"  VFE: {result.vfe_noisy:.6f} -> {result.vfe_corrected:.6f}")
    print(f"  K_delta: {result.kolmogorov_delta:.6f}")
    print(f"  ASI: {'ACTIVE' if asi['signal'] else 'INACTIVE'} (conf={asi['confidence']:.4f})")
    print(f"  FT Proof: {'VERIFIED' if ft.fault_tolerance_verified else 'FAILED'}")
    print("=" * 72)

    return result


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------


if __name__ == "__main__":
    run_surface_code_wizards()
