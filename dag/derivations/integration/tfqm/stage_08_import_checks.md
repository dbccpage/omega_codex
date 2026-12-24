# Finite examples for the Stage 08 imports

TFQM records a complex field, continuous phases, a Gleason-type law, tensor composition, a CPTP class, continuous time and a continuum Hilbert carrier as additional terms. Seven registry records (TFQ-1029 through TFQ-1035) carry those terms. TFQ-1003 records the separate open phase-selector question. The eight reference checkers ran on their original bytes at TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`. Their outputs and digests are alongside the corresponding Rust tests and historical Lean receipts. [Source and replay index](stage_08_import_checks.json)

| Record | What the source proves or checks |
|---|---|
| [Complex field](../../../../fm/lean/Math/Algebra/ComplexFieldImport.lean) | The matrix with rows (0,1) and (1,1) has no nonzero eigenvector with Gaussian-integer eigenvalue and Gaussian-integer coordinates. The Rust check verifies its characteristic residual and the 1,250 bounded products by 1+i. |
| [Circle phases](../../../../fm/lean/Math/GroupTheory/CircleU1Import.lean) | Two signs square to one, the Gaussian unit i squares to −1, and a permutation on three labels returns to its starting point after three steps. |
| [Modulo-seven selector](../../../../fm/lean/Math/GroupTheory/L1U1SelectorOtherSegment.lean) | The powers of (2,2) exhaust the eight norm-one pairs modulo 7. The Rust port compares signed and padded natural subtraction on all 2,401 pairs of residues and checks the failure of that extension outside the residue range. |
| [Gleason-type law](../../../../lean4/GleasonImport.lean) | Two labels cannot supply three distinct outcomes. The direct and swapped effects both read 5 on the unit effect and read 4 and 1 on a single-label indicator. |
| [Tensor composition](../../../../fm/lean/Math/Tensor/TensorProductImport.lean) | Two bilinear maps agree with their respective basis tags. The pointwise map and the map that drops the right tag give 1 and 0 on one delta pair. |
| [CPTP class](../../../../fm/lean/Math/QuantumInfo/CptpClassImport.lean) | A Boolean collapse has exactly four reversible extensions with a prepared false ancilla in this four-point model. The Rust port enumerates all 256 maps. |
| [Continuous time](../../../../fm/lean/Math/QuantumInfo/ContinuousTimeImport.lean) | None of the four Boolean self-maps squares to the toggle. Two distinct Gaussian-integer interpolants on a supplied larger carrier both square to four times the swap. |
| [Continuum Hilbert carrier](../../../../lean4/ContinuumHilbertImport.lean) | The finite sums satisfy the identity `3 S(n) + 1 = 4ⁿ`, where `S(n)` sums the first n powers of four. The native window check covers lengths zero through 40. For the window (8,4,2,1) the squared entries sum to 85. |

The Rust port uses exact coefficient checks for the scalar and bilinear identities. A polynomial of degree at most two in each variable is determined on the three-value grid in those variables. The bilinear residuals are multilinear in the two input pairs and scalar, so their values on the 512 Boolean assignments determine all coefficients. The port also runs the original 625 integer tensor samples. [Field and composition tests](../../../../code/rust/tests/tfqm_finite_hilbert/tests/field_and_composition.rs) · [Phase and time tests](../../../../code/rust/tests/tfqm_finite_hilbert/tests/phase_and_time.rs)

From the repository root, run both targets with one Cargo job.

```text
cargo test --locked --offline --jobs 1 --manifest-path code/rust/tests/tfqm_finite_hilbert/Cargo.toml --test phase_and_time --test field_and_composition
```

The eight Lean sources retain their pinned bytes. Their historical replay receipts identify 110 declarations, including definitions, with the same source SHA-256 before and after each recorded build. The circle, Gleason and modulo-seven declarations have empty axiom lists throughout. The other receipts report subsets of `propext`, `Quot.sound` and `Classical.choice`. Only the complex-field receipt reports `Classical.choice`. The index links each module to its original per-declaration audit. The standalone Lean target lists just these eight roots and pins Lean 4.35.0. This migration ran zero Lean builds. [Lean target](../../../../lean4/TfqmStage08Imports/lakefile.toml)
