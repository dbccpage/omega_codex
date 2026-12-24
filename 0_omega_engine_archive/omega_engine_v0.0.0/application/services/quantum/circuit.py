"""
--- yaml
title: circuit
file_name: circuit.py
file_location: ~/anomalon/anomalon_kernel/application/services/quantum/circuit.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Quantum circuit primitives: Pauli matrices, GHZ circuit, statevector evolution.

Provides the minimal API expected by synthesis_wizard tests and other quantum
engine consumers: Pauli matrices, build_ghz_gates, run_circuit, statevector_to_density_matrix.

Convention: q0 is MSB (most significant bit); statevector is (2**n,) column-like.
"""

from __future__ import annotations

import numpy as np

# ---------------------------------------------------------------------------
# Pauli matrices (2x2)
# ---------------------------------------------------------------------------

SIGMA_I = np.eye(2, dtype=complex)
SIGMA_X = np.array([[0, 1], [1, 0]], dtype=complex)
SIGMA_Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
SIGMA_Z = np.array([[1, 0], [0, -1]], dtype=complex)

_SQRT2_INV = 1.0 / np.sqrt(2.0)
_H_GATE = _SQRT2_INV * np.array([[1, 1], [1, -1]], dtype=complex)


def _kron_chain(ops: list[np.ndarray]) -> np.ndarray:
    """Kronecker product of operators; q0 = MSB."""
    result = ops[0]
    for op in ops[1:]:
        result = np.kron(result, op)
    return result


def build_single_qubit_gate(gate_2x2: np.ndarray, target: int, n_qubits: int) -> np.ndarray:
    """Embed a 2x2 gate on qubit `target` into n-qubit space."""
    ops = [SIGMA_I] * n_qubits
    ops[target] = gate_2x2
    return _kron_chain(ops)


def build_cnot(control: int, target: int, n_qubits: int) -> np.ndarray:
    """CNOT with control and target qubit indices; q0 = MSB."""
    dim = 2**n_qubits
    cnot = np.zeros((dim, dim), dtype=complex)
    for i in range(dim):
        bits = [(i >> (n_qubits - 1 - q)) & 1 for q in range(n_qubits)]
        if bits[control] == 1:
            bits[target] = 1 - bits[target]
        j = sum(bits[q] << (n_qubits - 1 - q) for q in range(n_qubits))
        cnot[j, i] = 1.0
    return cnot


def build_ghz_gates(n_qubits: int) -> list[np.ndarray]:
    """Build gate list for n-qubit GHZ: H(0) then CNOT(0,1), CNOT(0,2), ..., CNOT(0, n-1).

    Result: (|0...0> + |1...1>) / sqrt(2).
    """
    gates: list[np.ndarray] = []
    gates.append(build_single_qubit_gate(_H_GATE, 0, n_qubits))
    for t in range(1, n_qubits):
        gates.append(build_cnot(0, t, n_qubits))
    return gates


def run_circuit(gates: list[np.ndarray], n_qubits: int) -> np.ndarray:
    """Apply gate sequence to |0...0>; return statevector (2**n_qubits,) complex."""
    dim = 2**n_qubits
    state = np.zeros(dim, dtype=complex)
    state[0] = 1.0
    for U in gates:
        state = U @ state
    return state


def statevector_to_density_matrix(statevector: np.ndarray) -> np.ndarray:
    """Pure state density matrix rho = |psi><psi| from statevector |psi>."""
    return np.outer(statevector, statevector.conj())
