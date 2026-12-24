--- yaml
title: fermion_sign_problem_constrained_path
file_name: fermion_sign_problem_constrained_path.md
file_location: ~/anomalon_kernel/.cognition/prep_area/
status: Goo
invariance_level: Tier 0
logic_system: Hilbert Space / Fermionic Algebra
substrate: Markdown
content_hash: b05e72104479c46e333a2a1c05e4045b1b2673981879f9d75de8f8f43c9a9a39
version: 1
---

--- jsonl
{"perception": {"geometry": "quantum_dynamics_auxiliary_field", "lambda_range": ["L80", "L113", "K-1"], "tags": ["quantum_monte_carlo", "constrained_path", "hubbard_model", "hubbard_stratonovich"]}}
{"forensics": {"failure_patterns": ["H^1 semantic detachment: incomplete_definition - forgetting to mathematically define the Hubbard-Stratonovich transform", "H^1 semantic detachment: omitting the explicit definition of the trial wavefunction for the constrained path condition"], "poison_phrases": ["assuming the transform is understood", "omitting math"]}}
---

### Intent
Compute the exact ground state energy of a 2-site Hubbard model with t=1, U=4 via Auxiliary-Field Quantum Monte Carlo (AFQMC) with the Constrained-Path method, preventing negative walkers.

### Topological Boundary Conditions
*   **Hamiltonian Matrix (Local Section):** Construct the 4x4 non-interacting (H_K) and interacting (H_V) parts computationally. Use `nalgebra` crate.
*   **Morphism Constraint 1 (Decomposition):** Apply exact Hubbard-Stratonovich Transformation mathematically to H_V.
*   **Morphism Constraint 2 (Walker Phase):** Define trial wavefunction |psi_T>, and implement the overlap <psi_T | phi> > 0 check before propagating to continuous time. Reject negative logic tears (walkers).
*   **Global Section Extraction:** Calculate ground state energy by aggregating importance-sampled walkers.
*   **Proof Constraint:** Include Rust unit tests comparing AFQMC result vs Exact Diagonalization of H.

### Execution Request
Generate the algorithmic logic morphism mapping the non-interacting initial state to the correlated ground state.
Create the complete executable Rust (`.rs`) section without unproven gaps (d^2=0).
