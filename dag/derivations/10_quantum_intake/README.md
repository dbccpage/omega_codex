# Quantum intake (audit of 2026-11-16)

This folder holds the results recovered by the full read of `dag/derivations` on
2026-11-16 that belong to the quantum line.

- `hilbert_lift_completion/`: DER-9700, the finite Hilbert-lift completion of the
  TFQM paper QM_020 (Born normalization and conditional Hilbert lift).
- `born_normalization_laws/`: DER-9701, the remaining finite statements of QM_020
  Theorems 1, 2a and 7 and the trace-form supplement.

The claims that the audit found and that no node states are registered as OWED
nodes under the hub OWE-3000, in the band "Recovered claims awaiting registration"
of `dag/codex_spine.json`. Each such node records where the claim was read and
what is known about it. The per-file receipts (hash, who added the file, who read
it, what was found and why it is here) are in `../FILE_RECEIPTS.tsv`, and
`code/rust/checks/checks_g09/tests/test_file_receipts.rs` fails when a file under
`dag/derivations` has no row or its hash has changed.

What QM_020 still leaves open (each an intake node): Theorem 2b for real p,
Theorem 6.1 as one statement, Theorem 6.2 (Gleason, d >= 3), the Theorem 4
certificate names, the 2^n sign-list form of Theorem 5, and the QLevelLGGRBridge
family of Theorem 7.

- `booked_phase/`: the booked-phase artifact (AQ evaluator, Clifford and Clifford+CCZ
  compilers, certified lower bounds, map equivalence up to a phase, scaled unitarity), a
  standalone Lean 4.33 core-only project copied from the laptop folder
  `booked_phase_round0` at HEAD 87784a4 on 2026-11-16. Not registered and not in the root
  lakefile. Read `booked_phase/llm.txt` before changing or removing anything there.
