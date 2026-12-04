# DER-193: Signed tensor crossing and the model-count readout

**Statement** A three-bit crossing can be contracted as two signed pieces. For each boundary assignment their sum equals twice the crossing. The unnormalized Hadamard–phase–Hadamard zero-to-zero entry gives the signed sum of a Boolean polynomial.

**Holds On (Terms)** `S0_lean_core_host` supplies Lean 4.33.0 core. The crossing uses four ordered three-bit slots and integer coefficients. The model-count interface requires a well-formed polynomial on its declared variables. Rank uses rational factorization. A resource comparison requires a named graph, valid contraction trees and an explicit charge.

**Discharges / Extends** Extends the readout of `DER-193` and finite projection in `DER-44992`. The conditional width-three compiler charges a supplied counting procedure. `OWE-51` stays open. AuthorityEffect None.

**Counterexamples / Excluded Scope** countermodel: At (000, 000, 001, 001) the target is zero and its two signed contributions are −1 and +1. obstructs: Summing their magnitudes would return two for a boundary readout that must cancel.

**Lean / Rust / Receipt Pointers** `two_crossing3_eq_add`, `crossingDPR_sound` and `hadamardDiagHadamard_zero_zero_eq_signedSum` state the identities. [Root Lean](../../../fm/lean/Math/Computation/SignedTensorCrossing.lean) · [Monograph Lean](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/SignedTensorReframing.lean) · [Rust](../../../code/rust/spine/signed_tensor_crossing.rs) · [Finite replay](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/docs/evidence/signed_tensor_reframing_receipt.json)
