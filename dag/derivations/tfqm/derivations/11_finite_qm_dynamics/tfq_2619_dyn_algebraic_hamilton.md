# [TFQ-2619] An adjoint-preserving matrix derivation is Hamiltonian

AuthorityEffect: None.

Stage: `FINITE_QM_DYNAMICS`. Status: `CONDITIONAL`. DAG node: `DYN-ALGEBRAIC-HAMILTON`.
Parent record: `TFQ-1002`. Parent is an index link; all prerequisites below apply.

## Statement

Every Q(i)-linear adjoint-preserving derivation of the full algebra M_d(Q(i)), for positive d, has the form delta(A)=-i[H,A] for a Hermitian H, unique modulo a rational scalar identity.

## Prerequisites and imports

- `L1-WDP-REALIFICATION-J`
- Supplied: full matrix algebra over Q(i).
- Supplied: positive dimension.
- Supplied: Leibniz derivation.
- Supplied: adjoint preservation.

## Argument or unresolved obligation

Set S=sum_j delta(E_j1)E_1j. Leibniz on E_ab E_j1 shows [S,E_ab]=delta(E_ab). Adjoint preservation makes S+S adjoint central, so replace S by its anti-Hermitian part. H=iS works. The commutant of the full matrix algebra is scalar, and Hermitian scalars in Q(i) are rational. This gives no time parameter or flow.

## Evidence

[Combined source and derivation](dynamics_hamilton_noether.md#algebraic-hamiltonian).
Finite-shadow multi-tier witnesses (continuum regularity and topology remain supplied):
- Lean 4: `fm/lean/Sciences/Physics/Quantum/FiniteQM.lean::FiniteQM.algebraic_commutator_derivation_leibniz_and_scalar_gauge`
- Lean 4: `fm/lean/Sciences/Physics/Quantum/FiniteQM.lean::FiniteQM.weyl_heisenberg_finite_trace_obstruction`
- Rust: `code/rust/src/qm/campaigns/heisenberg_unique.rs::check_schroedinger_representation_law`
- Rust: `code/rust/src/qm/dag_witnesses.rs::verify_tranche3_emergence_dynamics_heisenberg_and_qec_witness`
- Python: `code/rust/math/finite_probability/dynamics_exact.rs::evaluate`
- Python: `code/python/src/qm/heisenberg_unique.py::check_schroedinger_representation_law`
- Python: `code/rust/math/finite_probability/dynamics_exact.rs::dynamics_path`
