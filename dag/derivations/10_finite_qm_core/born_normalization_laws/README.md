# DER-9701: Born normalization laws

Node DER-9701 registers `WitnessedDifference.BornNormalizationLaws`
([Lean](../../../../fm/lean/Math/WitnessedDifference/BornNormalizationLaws.lean)), a core-only
reconstruction of TFQM QM-020 Theorems 1, 2a and 7 and the 2026-10-20 supplement: the
normalization laws over the constructive rationals, the finite ℓ¹ additivity defect, the
natural-power identity and witness-root strict step, the parametric Hadamard witness, and the
Frobenius trace form on Herm₂ over the Gaussian rationals. It imports DER-9154 and DER-263. It
does not derive the Born rule, the Hilbert lift or Theorem 2b.

- Receipt: [lean.json](evidence/lean.json) (63 theorems, `propext` and `Quot.sound`).
- Rust: `code/rust/checks/checks_g07/tests/test_born_normalization_laws.rs` and the statement
  mutations `code/rust/checks/checks_g09/tests/test_born_normalization_laws_mutations.rs`
  (run with `OMEGA_TEST_LEAN_MUTATIONS=1`).
