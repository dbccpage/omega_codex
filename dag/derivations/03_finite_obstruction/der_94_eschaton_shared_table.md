# DER-94: A shared table and its eight-context control

- **Statement** A natural-number assignment on the 18 supplied ray labels cannot sum to one in each of the nine listed contexts. There is a binary valuation meeting the first eight row constraints.

- **Holds On (Terms)** `S0_lean_core_host`, the particular coordinates and incidence table, a single value per ray and the unit row sum. The accompanying interference exercise additionally supplies a biadditive form on its amplitude carrier.

- **Discharges / Extends** The shared table makes the parity count visible. Removing the ninth context yields a positive control. S7.2 compares these results with the distinct finite interference and commutator statements.

- **Counterexamples / Excluded Scope** Independently choosing a mark for each row permits answers that fail the sharing rule. The map from a primitive residual to weights and a justified Hilbert representation remain open.

- **Lean / Rust / Receipt Pointers** `lean4/WitnessedDifference/CabelloParity.lean` (historical source) · [Compiler receipt](../integration/evidence/lean_receipts/wdp_cabello_parity_verification.json) · [Rust obstruction module](../../../code/rust/wdp/obstruction.rs) · [Rust WDP chapter tests](../../../code/rust/tests/port/wdp/chapters.rs) · [Open obligation](../07_l1_emergence/tfq_0355_stop_at_the_open_residual_to_weight_gap_and_do_not_import_a_hilbert.md) · `education/004_u1_genesis/primitives/omega_codex_eschaton/Finite_Quantum_Fixtures.md` (archived lesson).

countermodel: With context 8 removed, mark labels 9, 10, 15, 16 and 17. The first eight sums are all one. Context 8 then sums to two.

obstructs: The contradiction for the nine-context table cannot be inferred from its first eight rows.

countermodel: Choosing one ray independently per context (ignoring ray-sharing across rows) yields a spurious row-wise assignment meeting every unit-sum constraint locally while failing global shared-valuation consistency.

obstructs: Row-by-row independent selection cannot certify global non-contextual shared ray assignments (`CabelloParity` nine-context parity contradiction).
