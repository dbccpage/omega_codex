"""
--- yaml
title: qm_teleportation
file_name: qm_teleportation.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/qm_teleportation.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np

# --- 1. Define basic single-qubit gates (2x2 matrices) ---
I2: np.ndarray = np.array([[1, 0], [0, 1]], dtype=complex)
H: np.ndarray = 1 / np.sqrt(2) * np.array([[1, 1], [1, -1]], dtype=complex)
X: np.ndarray = np.array([[0, 1], [1, 0]], dtype=complex)
Z: np.ndarray = np.array([[1, 0], [0, -1]], dtype=complex)

# Define computational basis states
zero_state: np.ndarray = np.array([1, 0], dtype=complex)
one_state: np.ndarray = np.array([0, 1], dtype=complex)

# --- 2. Helper functions for multi-qubit operations ---

def tensor_product(*matrices: np.ndarray) -> np.ndarray:
    """
    Computes the tensor product (Kronecker product) of multiple matrices or vectors.
    Applies np.kron iteratively from left to right: (mat1 kron mat2) kron mat3 ...
    For example, tensor_product(A, B, C) computes (A kron B) kron C.
    The resulting matrix/vector represents a state or operator acting on
    qubits ordered from left to right (MSB to LSB).
    E.g., tensor_product(q_N-1_state, ..., q_1_state, q_0_state) for state vector |q_N-1 ... q_1 q_0⟩.
    """
    if not matrices:
        raise ValueError("At least one matrix/vector must be provided.")
    
    result = matrices[0]
    for i in range(1, len(matrices)):
        result = np.kron(result, matrices[i])
    return result

def get_n_qubit_gate(gate: np.ndarray, num_qubits: int, target_qubit: int) -> np.ndarray:
    """
    Embeds a single-qubit gate into an N-qubit identity matrix.
    The `target_qubit` index refers to the position in the tensor product,
    where `q0` is the rightmost (LSB) and `q_N-1` is the leftmost (MSB).
    E.g., for num_qubits=3:
      target_qubit=0 is |q2 q1 gate_q0> (tensor_product(I, I, G))
      target_qubit=1 is |q2 gate_q1 q0> (tensor_product(I, G, I))
      target_qubit=2 is |gate_q2 q1 q0> (tensor_product(G, I, I))
    """
    if not (0 <= target_qubit < num_qubits):
        raise ValueError(f"Target qubit {target_qubit} is out of bounds for {num_qubits} qubits.")

    factors = []
    for i in range(num_qubits - 1, -1, -1): # Iterate from num_qubits-1 down to 0 (MSB to LSB)
        if i == target_qubit:
            factors.append(gate)
        else:
            factors.append(I2)
            
    return tensor_product(*factors)

def get_cnot_gate(num_qubits: int, control_qubit: int, target_qubit: int) -> np.ndarray:
    """
    Constructs an N-qubit CNOT gate.
    The control and target qubit indices follow the MSB-LSB convention (q0 is LSB, q_N-1 is MSB).
    """
    if not (0 <= control_qubit < num_qubits and 0 <= target_qubit < num_qubits):
        raise ValueError("Control or target qubit index out of bounds.")
    if control_qubit == target_qubit:
        raise ValueError("Control and target qubits cannot be the same.")

    dim = 2**num_qubits
    cnot_matrix = np.eye(dim, dtype=complex)

    for i in range(dim):
        # Check if the control qubit is in state |1>
        if (i >> control_qubit) & 1:
            # If control is 1, flip the target qubit
            flipped_i = i ^ (1 << target_qubit)
            cnot_matrix[i, i] = 0
            cnot_matrix[i, flipped_i] = 1
    return cnot_matrix

# --- 3. Teleportation Protocol Implementation ---

def run_teleportation() -> None:
    num_qubits_total = 3
    
    # Qubit mapping for clarity:
    # q0: Qubit to be teleported (Alice's initial qubit) - LSB
    # q1: Alice's qubit for entanglement (part of the Bell pair)
    # q2: Bob's qubit for entanglement (part of the Bell pair) - MSB

    print("--- Quantum Teleportation Protocol Simulation ---")
    print(f"Total system size: {num_qubits_total} qubits (Hilbert space dimension {2**num_qubits_total})")
    print(f"Qubit convention: |q2 q1 q0⟩ (MSB to LSB)\n")

    # 4. Define the arbitrary state |ψ⟩ to teleport
    alpha = 0.6
    beta = 0.8j
    psi_to_teleport: np.ndarray = np.array([alpha, beta], dtype=complex)
    psi_to_teleport = psi_to_teleport / np.linalg.norm(psi_to_teleport) # Ensure normalization
    
    print(f"1. Initial state to teleport (|ψ⟩_q0): {psi_to_teleport}")
    print(f"   (Magnitude squared: {np.sum(np.abs(psi_to_teleport)**2):.4f})\n")

    # Initial 3-qubit state: |q2⟩ |q1⟩ |q0⟩ = |0⟩ |0⟩ |ψ⟩
    initial_full_state: np.ndarray = tensor_product(zero_state, zero_state, psi_to_teleport)
    print("2. Initial 3-qubit system state (|q2 q1 q0⟩ = |0 0 ψ⟩):\n", initial_full_state)
    print(f"   (Magnitude squared: {np.sum(np.abs(initial_full_state)**2):.4f})\n")

    # --- Step 1: Create Bell pair between q1 (Alice) and q2 (Bob) ---
    print("3. Entangling q1 and q2 (Alice's and Bob's qubits)...")
    H_q1 = get_n_qubit_gate(H, num_qubits_total, 1) # H on q1
    CNOT_12 = get_cnot_gate(num_qubits_total, 1, 2) # CNOT with control q1, target q2

    state_after_entanglement: np.ndarray = CNOT_12 @ H_q1 @ initial_full_state
    print("   State after H_q1 and CNOT_12:\n", state_after_entanglement)
    print(f"   (Magnitude squared: {np.sum(np.abs(state_after_entanglement)**2):.4f})\n")

    # --- Step 2: Alice's operations on q0 and q1 ---
    print("4. Alice performs operations on q0 and q1...")
    CNOT_01 = get_cnot_gate(num_qubits_total, 0, 1) # CNOT with control q0, target q1
    H_q0 = get_n_qubit_gate(H, num_qubits_total, 0) # H on q0

    state_after_alice_ops: np.ndarray = H_q0 @ CNOT_01 @ state_after_entanglement
    print("   State after CNOT_01 and H_q0:\n", state_after_alice_ops)
    print(f"   (Magnitude squared: {np.sum(np.abs(state_after_alice_ops)**2):.4f})\n")

    # --- 5. Simulate all 4 measurement outcomes and apply corrections ---
    print("5. Simulating Alice's measurement outcomes and Bob's corrections:\n")

    # Loop through all 4 possible measurement outcomes for Alice's qubits (q1, q0)
    # Outcome (m1, m0)
    measurement_outcomes = [(0, 0), (0, 1), (1, 0), (1, 1)]
    correction_gates = {
        (0, 0): I2,
        (0, 1): X,
        (1, 0): Z,
        (1, 1): X @ Z # Applies Z then X. This is the correct composite gate XZ.
    }

    for m1, m0 in measurement_outcomes:
        print(f"--- Alice measures (q1, q0) = ({m1}, {m0}) ---")
        
        # Extract Bob's (q2) unnormalized state based on Alice's measurement
        # The 8-dim vector is |q2 q1 q0⟩
        # We look at amplitudes where q1 and q0 match the current outcome
        # (q2=0, q1=m1, q0=m0) and (q2=1, q1=m1, q0=m0)
        
        # Calculate the index corresponding to |0 m1 m0⟩ and |1 m1 m0⟩
        idx_q2_0 = (0 << 2) | (m1 << 1) | (m0 << 0) # q2=0, q1=m1, q0=m0
        idx_q2_1 = (1 << 2) | (m1 << 1) | (m0 << 0) # q2=1, q1=m1, q0=m0
        
        psi_bob_unnormalized: np.ndarray = np.array([
            state_after_alice_ops[idx_q2_0],
            state_after_alice_ops[idx_q2_1]
        ], dtype=complex)
        
        prob_outcome = np.sum(np.abs(psi_bob_unnormalized)**2)
        
        if prob_outcome < 1e-9: # Handle very small probabilities due to floating point
            print(f"  This outcome has a negligible probability: {prob_outcome:.6e}. Bob's state not applicable.")
            continue

        # Normalize Bob's state
        psi_bob_measured: np.ndarray = psi_bob_unnormalized / np.sqrt(prob_outcome)
        print(f"  Probability of this outcome: {prob_outcome:.4f}")
        print(f"  Bob's state before correction (|ψ_q2⟩): {psi_bob_measured}")

        # Apply correction gate based on Alice's measurement
        correction_gate = correction_gates[(m1, m0)]
        psi_bob_teleported: np.ndarray = correction_gate @ psi_bob_measured
        gate_name = ""
        if (m1,m0) == (0,0): gate_name = "I"
        elif (m1,m0) == (0,1): gate_name = "X"
        elif (m1,m0) == (1,0): gate_name = "Z"
        elif (m1,m0) == (1,1): gate_name = "XZ"
        print(f"  Bob applies correction gate ({gate_name}) to q2.")
        print(f"  Bob's final state (|ψ_out⟩_q2): {psi_bob_teleported}")

        # 6. Verify fidelity
        fidelity = np.abs(np.vdot(psi_to_teleport, psi_bob_teleported))**2
        print(f"  Fidelity F = |⟨ψ_in|ψ_out⟩|²: {fidelity:.8f}")

        # Check if fidelity is close to 1.0
        if np.isclose(fidelity, 1.0):
            print("  Fidelity check PASSED! The teleportation was successful for this outcome.\n")
        else:
            print("  Fidelity check FAILED! Something went wrong.\n")

    # Thermodynamic Consideration (added based on critique):
    # The current approach uses explicit dense matrices (2^N x 2^N) for gates
    # and vectors (2^N) for states. While clear and correct for small N (like N=3),
    # this approach becomes computationally and memory-intensively unfeasible
    # for larger N (e.g., N > 10-15 qubits), as resources grow exponentially.
    # For a scalable quantum simulator, sparse matrix representations, tensor networks,
    # or other abstract gate representations would be necessary.

if __name__ == "__main__":
    run_teleportation()