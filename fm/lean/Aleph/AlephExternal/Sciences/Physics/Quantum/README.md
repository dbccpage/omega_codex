<!-- Moved verbatim from fm/lean/Sciences/Physics/Quantum/README.md (pin abc966fa) when the
fm/lean/Sciences folder was eliminated (no shims). AuthorityEffect: None.
Original sha256: 691f209938224b72b66721e3d56584e855494ee41f5bb6fb46c99bd5f6a28f0a -->
# Quantum physics

This is the Lean home for the theory of finite quantum mechanics (TFQM) and for Gleason results about physical measurements. The corresponding Rust crates live under [quantum physics](../../../../../code/rust/sciences/physics/quantum_physics/).

The [TFQM Atlas](../../../../../atlas/reconstruction_tfqm.tsv) links the programme to its claims. The [Lean source register](../../../SourceTaxonomy.tsv) records where existing modules live and which source editions they represent.

Use `import GleasonRationalPlane` for the binary frame function on the rational plane. Its values sum to one on every orthogonal pair of nonzero vectors, and no rational quadratic form represents it. The Rust tests check each of the 168 nonzero integer vectors in `[-6, 6]²` against its perpendicular. At (1, 2) the binary function gives 1 and the forced quadratic form gives 3/5. [Lean proof](GleasonRationalPlane.lean) · [Rust tests](../../../../../code/rust/tests/finite_frame_and_quotient.rs)

In dimension three, `GleasonReal.gleason_real` and `GleasonComplex.gleason_complex` assume a frame function continuous away from zero. Each gives an orthonormal basis in which the function is a normalized diagonal quadratic form on nonzero vectors. The proofs live in `Math/QuantumInfo`. Use `import GleasonRealSphere` or `import GleasonComplexSphere` in the Lean 4.35.0 TFQM Born readout package. [Real theorem](../../../Math/QuantumInfo/GleasonRealSphere.lean) · [Complex theorem](../../../Math/QuantumInfo/GleasonComplexSphere.lean) · [Lake package](../../../../../lean4/TfqmBornReadout/lakefile.toml)

TFQ-1060 considers a nonnegative ℚ-valued frame function on ℚ(i)³ whose three values sum to one on every orthogonal frame. Under uniform ray continuity, it has a unique continuous extension to complex rays, represented by a positive semidefinite trace-one matrix. TFQ-1057 leaves open whether pointwise continuity supplies the uniformity term. The FM bridge reuses `GaussianTomography.hermCross`. The imported compiler receipt identifies the earlier coordinate-formula edition by its digest. [FM bridge](../../../GleasonGaussianBridge.lean) · [Imported bridge](../../../../../lean4/GleasonGaussianBridge.lean) · [Born completion](../../../GleasonBornCompletion.lean) · [Quadratic frame calculation](../../../Math/QuantumInfo/Measurements/GleasonTheorem.lean)

Nine anchor readings recover a Gaussian-rational Hermitian form. If each reading changes by at most ε, Lean bounds the change in the reconstructed Rayleigh quotient by 27ε on every nonzero Gaussian-rational ray. Rust checks the decoder and a perturbation attaining 27ε in the coefficient norm. The nine readings also admit a nonquadratic frame function. It agrees with the maximally mixed state on all nine and gives 2/3 at (1, 1, 1), where that state gives 1/3. [Shadow theorems](GleasonContinuumShadow.lean) · [Rust checks](../../../../../code/rust/sciences/physics/quantum_physics/verification/gleason_checks/shadow.rs)

The signed Lean residual `s3` and Rust's `padic::s3` give −1 at (1+2i, 1+2i, 1+i). Its squared norm is 12, so the valuation-parity rule gives +1. The historical shadow receipt uses rays where both rules agree for its aliasing check. [Lean signed witness](../../../../../lean4/BornGaussianTomographyReduction.lean#L2162) · [Rust signed residual](../../../../../code/rust/sciences/physics/quantum_physics/verification/gleason_checks/padic.rs) · [Shadow receipt](../../../../../dag/derivations/evidence/lean_receipts/gleason_continuum_shadow_receipt.json)

For every nonzero 3 × 3 Gaussian-rational matrix B, Lean proves that `B B† / tr(B B†)` is a positive semidefinite trace-one state. Rust checks two factors on five vectors. Lean's Rayleigh error bound sums the complex moduli of the matrix-entry differences. The development receipt uses the rational upper bound `|Re z| + |Im z|` per entry. For 3+4i these contributions are 5 and 7, respectively. [Development theorems](GleasonContinuumDevelopment.lean) · [Rust checks](../../../../../code/rust/sciences/physics/quantum_physics/verification/gleason_checks/development.rs) · [Development receipt](../../../../../dag/derivations/evidence/lean_receipts/gleason_continuum_development_receipt.json)

Build the two continuum modules with `lake build GleasonContinuum` from `lean4/TfqmBornReadout`, which selects Lean 4.35.0 and its pinned Mathlib. From the repository root, the first command below reproduces all four finite Rust receipts. The second checks the archived compiler output against the recorded source digests. The audit checks 19 Lean sources, 1,078 declaration reports, and the original toolchain, Lake configuration and dependency manifest. [Historical compiler replay](../../../../../dag/derivations/evidence/lean_receipts/gleason_lean_audit_replay_2026_11_17b/replay.json)

```sh
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p tfqm_gleason_checks -- all --check
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p tfqm_gleason_checks -- \
  lean-audit verify --root . --lean-output \
  dag/derivations/evidence/lean_receipts/gleason_lean_audit_replay_2026_11_17b/lean_output.stdout.txt
```
