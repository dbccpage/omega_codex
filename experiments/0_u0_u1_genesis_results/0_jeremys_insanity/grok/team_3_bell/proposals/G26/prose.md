# G26

AuthorityEffect: None. Reader 2, Team 3. This note is a side draft. It does not discharge a register row, and it does not edit the monograph.

## What the parties can check

Three correlator tuples are different objects. They can share one CHSH sum.

On the combination `e00 + e01 + e10 − e11`:

- Q2, recorded in the receipt, is `(3/5, 3/5, 4/5, −4/5)`. The sum is `3/5 + 3/5 + 4/5 − (−4/5) = 14/5`.
- Section 19.11 is `(4/5, 4/5, 4/5, −2/5)`. The sum is `4/5 + 4/5 + 4/5 − (−2/5) = 14/5`.
- The Wigner test record is `(3/5, 4/5, 4/5, −3/5)`. The sum is `3/5 + 4/5 + 4/5 − (−3/5) = 14/5`.

The check in this packet is the second line, together with the formal distinction from the first. The third line is named so that "the other tuple with the same sum" is not left as a single rival. Pairwise, the first components `4/5` and `3/5` already separate section 19.11 from Q2. The second components `4/5` and `3/5` separate the Wigner record from Q2. The first components `4/5` and `3/5` separate section 19.11 from the Wigner record.

These are ordered rationals and one rational arithmetic combination. This packet does not multiply Pauli matrices. The Q2 receipt stores operator labels beside the four numbers; storing a label is not this sum. An arithmetic sum is not that product.

## Terms

The parties share the four-place combination above, arithmetic in the rationals, and the three tuples as separately recorded lists. The section 19.11 list is the monograph's correlation fixture, not a Hilbert state. The monograph also writes that fixture as `3/5` of the PR box plus `1/5` of the shared-bit model `a = b` plus `1/5` of uniform noise. That mixture is part of the same paragraph. It is not a hypothesis this packet needs in order to add four rationals, and it is not optional if someone wants to read the sum as a quantum representation.

## What the check does not support

Sharing `14/5` does not identify the three tuples. It does not identify either tuple with the constant-loss isotropic score, with `14 * 14 < 8 * 25`, or with `14 > 2 * 5`.

A value below `2√2` does not place the section 19.11 fixture in the quantum set. The monograph says so in the same subsection. This packet does not attain Tsirelson's `2√2`, does not select the Born rule, and does not turn `chsh(1, 1, 1, −1) = 4` into a quantum bound. The integer comparison `14 * 14 < 8 * 25` is not a density matrix.

The neighboring drafts under `gemini/` and `glm/` were read as from-scratch notebooks. They are not the source of these three lists.

## Sources opened

- `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md`, lines 7873–7886 (section 19.11 tuple, the sum `14/5`, the mixture, and the sentence that a value below `2√2` does not place the model in the quantum set).
- `atlas/archive/001_witnessed_difference_programme/evidence/q2_reconstruction_package_receipt.json`, lines 15–20 and 39 (Q2 correlators and `chsh` `14/5`).
- `atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/derivations/ch18_o01_q2_reconstruction_package.md`, lines 123–131 (the same Q2 sum written out).
- `code/rust/sciences/physics/quantum_physics/verification/quantum_import_finite_maps/finite_qm_expressibility_and_measurement.rs`, lines 1041–1042 (Wigner correlators and CHSH value `14/5`).
- `code/rust/wdp/dag_witnesses.rs`, lines 453–456 (the Wigner sum with no operators).
- `documentation/grok_passes/grok_passes_5_plus_results.md`, lines 22 and 127 (the five 14/5 objects stay distinct).
