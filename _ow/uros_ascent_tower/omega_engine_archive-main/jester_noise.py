"""
--- yaml
title: jester_noise
file_name: jester_noise.py
file_location: ~/anomalon/anomalon_kernel/application/services/quantum/jester_noise.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Jester noise model: depolarizing channel (single-qubit).

Re-exports / thin wrapper for the depolarizing channel used by synthesis_wizard
and surface-code tests. Defaults qubit=0 and n_qubits inferred from rho shape
when not specified.
"""

from __future__ import annotations

import numpy as np

from anomalon_kernel.omega_py.omega_engine.python.quantum.circuit import SIGMA_I, SIGMA_X, SIGMA_Y, SIGMA_Z, build_single_qubit_gate


def apply_depolarizing_channel(
    rho: np.ndarray,
    epsilon: float,
    qubit: int = 0,
    n_qubits: int | None = None,
) -> np.ndarray:
    """Apply single-qubit depolarizing channel on the specified qubit.

    rho -> (1 - epsilon)*rho + (epsilon/3) * sum_{k in {X,Y,Z}} sigma_k rho sigma_k

    Parameters
    ----------
    rho : np.ndarray
        Density matrix (2^n x 2^n).
    epsilon : float
        Depolarizing strength in [0, 1].
    qubit : int
        Qubit index to apply the channel to (default 0).
    n_qubits : int, optional
        Total qubits; inferred from rho.shape[0] if None.

    Returns
    -------
    np.ndarray
        Output density matrix.
    """
    if epsilon < 0 or epsilon > 1:
        raise ValueError(f"epsilon must be in [0, 1], got {epsilon}")
    if n_qubits is None:
        n_qubits = int(round(np.log2(rho.shape[0])))
        if 2**n_qubits != rho.shape[0]:
            raise ValueError(f"rho shape {rho.shape} is not 2^n x 2^n")
    p0 = 1 - 3 * epsilon / 4
    p_pauli = epsilon / 4
    paulis = [SIGMA_I, SIGMA_X, SIGMA_Y, SIGMA_Z]
    coeffs = [np.sqrt(p0), np.sqrt(p_pauli), np.sqrt(p_pauli), np.sqrt(p_pauli)]
    rho_out = np.zeros_like(rho)
    for coeff, pauli in zip(coeffs, paulis, strict=True):
        kraus = build_single_qubit_gate(coeff * pauli, qubit, n_qubits)
        rho_out += kraus @ rho @ kraus.conj().T
    return rho_out
