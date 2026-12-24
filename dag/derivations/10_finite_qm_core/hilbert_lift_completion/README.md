# DER-9700: Hilbert lift, finite part

Node DER-9700 registers `WitnessedDifference.HilbertLiftCompletion`
([Lean](../../../../fm/lean/Math/WitnessedDifference/HilbertLiftCompletion.lean)), a core-only port of
the exact finite half of the TFQM QM-020 Hilbert-lift construction (TFQ-1021). It states zero
padding between finite stages, finite Cauchy-Schwarz through the Lagrange identity,
Bessel-type truncation, the norm chain sup² ≤ ℓ²² ≤ ℓ¹², and a harmonic witness over the
constructive rationals that is ℓ²-Cauchy and not ℓ¹-Cauchy. The continuum completion is out
of scope and IMG-03 stays open.

- Receipt: [lean.json](evidence/lean.json) (53 theorems, `propext` and `Quot.sound`).
- Rust: `code/rust/checks/checks_g07/tests/test_hilbert_lift_completion.rs` and the statement
  mutations `code/rust/checks/checks_g09/tests/test_hilbert_lift_completion_mutations.rs`
  (run with `OMEGA_TEST_LEAN_MUTATIONS=1`).
