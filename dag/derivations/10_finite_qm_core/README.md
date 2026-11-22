# Finite quantum mechanics

Start with the [guide map](finite_qm_guide_map.md), [finite quantum mechanics paper](finite_quantum_mechanics.md), [source notes](finite_quantum_mechanics_source_notes.md), and [measurement update paper](qm_021_measurement_update_as_idempotent_conditioning.md).

## Quantum intake of 2026-11-16

This folder holds the results recovered by the full read of `dag/derivations` on
2026-11-16 that belong to the quantum line.

- `hilbert_lift_completion/`: DER-9700, the finite Hilbert-lift completion of the
  TFQM paper QM_020 (Born normalization and conditional Hilbert lift).
- `born_normalization_laws/`: DER-9701, the remaining finite statements of QM_020
  Theorems 1, 2a and 7 and the trace-form supplement.
- `born_observer/`: Milestone 4 (Born weights and the observer). DER-12400, the diagonal
  retraction on Z[i] matrices (slice 4.1): dephasing after inclusion is the identity, the
  diagonal map is a phase-invariant positive conditional expectation, and the phase sum is
  its count times the diagonal part.

The claims that the audit found and that no node states are registered as OWED
nodes under the hub OWE-3000, in the band "Recovered claims awaiting registration"
of `dag/codex_spine.json`. Each such node records where the claim was read and
what is known about it. The per-file receipts (hash, who added the file, who read
it, what was found and why it is here) are in `../FILE_RECEIPTS.tsv`, and
`code/rust/src/checks/checks_g09/tests/test_file_receipts.rs` fails when a file under
`dag/derivations` has no row or its hash has changed.

What QM_020 still leaves open (each an intake node): Theorem 2b for real p,
Theorem 6.1 as one statement, Theorem 6.2 (Gleason, d >= 3), the Theorem 4
certificate names, the 2^n sign-list form of Theorem 5, and the QLevelLGGRBridge
family of Theorem 7.

- `booked_phase/`: the booked-phase artifact (AQ evaluator, Clifford and Clifford+CCZ
  compilers, certified lower bounds, map equivalence up to a phase, scaled unitarity), a
  standalone Lean 4.33 core-only project copied from the laptop folder
  `booked_phase_round0` at HEAD 87784a4 on 2026-11-16. It is not in the root lakefile and is
  checked by a retention test. Run `./build.sh` in the [standalone Lean project](../../../lean4/DerivationSources/10_finite_qm_core/booked_phase/lean). The [original project notes](booked_phase/llm.txt) record its retention terms.
- `booked_phase_registered/`: DER-9800 to DER-9818, the registration of those 18 modules as
  namespaced copies in `lean4/BookedPhase/` (known results, verified), plus checked
  equivalence wrappers (DER-9818), the fresh standalone axiom census and the review notes.
- `cheap_phases/`: DER-9820 to DER-9824, which booked phases keep a presentation cheap to
  simulate (attack plan M1 to M5, known results recovered from the booked half steps): the
  Clifford group and its symplectic presentation, Gottesman–Knill weights, the eighth-turn
  boundary, and qutrit Wigner fixtures. Lean modules in `lean4/CheapPhases/`.
- `schrodinger_from_terms.md`: how far the finite chain gets toward the Schrödinger
  equation (2026-11-17): each step from presentation to dynamics with its node and status,
  the four obstructions mapped to nodes and owed items, a finite example of a functional,
  and a scratch census on Z/p (p = 3, 5, 7) where mass keeping forces a quadratic step
  cost. Registers no node; names the next obligation.
- `phase_kernels/`: DER-11500 to DER-11508 (milestone 5.1, 5.2, 5.4 and 5.6), the
  registration of the phase-kernel results of that write-up's §6 and §7 (mass keeping for
  every odd prime, the cycle period, the root order, the reduced phase denominator, the p = 5
  place cost), the new Gauss-sum norm `G · G⁻ = p`, site-dependent costs with a potential (the
  potential is free at one step; the quadratic coefficient must be uniform), and the Euler
  step against the Cayley step with signed against absolute transfer sums (discharging
  OWE-4699, OWE-4705, OWE-4809 and OWE-4944). Lean in `lean4/PhaseKernels/`, Rust in
  `code/rust/src/spine/information/phase_kernels/`; owed OWE-9500 to OWE-9504. The swarm
  files of PR #293 were moved there (their replay is recorded in
  `experiments/swarm3/review_293.md`).
