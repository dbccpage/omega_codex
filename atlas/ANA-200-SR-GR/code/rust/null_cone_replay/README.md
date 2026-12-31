# Null-cone quantization replay

This package reproduces calculations from the review of Venkatesa Chandrasekaran’s *An algebraic quantization of gravity from the null cone*, arXiv:2611.34924v1. The reference Python is the reviewers’ reconstruction. The native executable runs the 32 reference checks and nine additional controls. It emits the measured values and returns a nonzero exit status if a check fails. [Manuscript, v1](https://arxiv.org/abs/2611.34924v1)

## Compare two boundary measurements

The monograph adds an exact finite experiment for Chandrasekaran’s v1 equation (5.71). For each filling, supply its state coordinates in one common orthonormal basis and its boundary operator in another fixed orthonormal basis. The example computes both the state Gram matrix and the Hilbert–Schmidt Gram matrix, including off-diagonal phases. It outputs their entrywise difference in that order. The two sets of input coordinates can be varied independently.

From the directory containing this README, run

```sh
cargo run --locked --example boundary_gluing -- fixtures/boundary_gluing.json
```

In the JSON fixture, a real scalar is a quoted integer or fraction. A complex scalar is a pair of those strings in real, imaginary order. The two supplied matrices act on a two-dimensional cap. The fifth state coordinate contributes one extra complex direction. The example prints the rank-one difference with diagonal entries 1 and off-diagonal entries +i and −i, then exits 1. Set the last state entry to `"0"` in each filling and run again to obtain a zero difference and exit 0. Invalid input exits 2. The result applies to linear combinations of the supplied fillings. The source archive also contains `lean/BoundaryGluing.lean`. Running `lean BoundaryGluing.lean` in its Lean directory checks the same four complex entries in both cases by kernel reduction. The physical gluing map and completeness over gravitational fillings remain inputs to the proposed factorization.

## Calculate from physical inputs

Run the characteristic evolution, finite quantum clock, Schwarzschild heat coefficient, two-polarization AdS thermal trace and plane-wave backreaction with the Rust library and two examples. The guide specifies the boundary conditions, editable inputs and independent checks. [Native calculations and results](NATIVE_CALCULATIONS.md)

## Run the original comparison

From the package directory with stable Rust and Cargo installed:

```sh
cargo test --locked -p null-cone-replay
cargo run --quiet --locked -p null-cone-replay > results.json
cargo run --quiet --locked -p null-cone-replay -- gram fixtures/gram_example.json
```

Cargo downloads the locked crates on first use. Add `--offline` when they are already cached. The Rust executable needs neither Python nor Lean. The separate Gram command accepts a square positive-semidefinite matrix, encoded as integer JSON values or exact rational strings, and a count of leading product preparations. It returns the independent product indices, ranks and the residual Gram matrix. For this fixture, the product block has rank two. The full matrix has rank three and the residual is `[[0,0,0],[0,1,2],[0,2,4]]`. This is a statement about those six preparations.

## Reproduce the comparison

The standalone distribution includes the original reconstruction script, its exact Gram implementation and fixture under `verification/reference/`. The comparison checks their hashes, executes all 32 original assertions, and compares each native result with Python. Exact rational values and matrix entries must match exactly. Numeric comparisons use a relative tolerance of `3e-13` and absolute tolerances recorded in the comparator, including `3e-20` for the small-coupling amplitude. The original in-repository reference can also be selected with `--reference DIRECTORY`.

```sh
python -m pip install -r verification/requirements.txt
python verification/compare.py results.json
(cd lean && lean 8_proofs.lean)
```

When running inside the monograph checkout, pass `--reference ../../algebraic_quantization_of_gravity_from_the_null_cone` to the comparison and use the review’s `8_proofs.lean` with the paper’s pinned Lean. The source archive supplies the default `verification/reference/` and `lean/` directories. In PowerShell 5, write JSON from the native command with UTF-8 encoding or use the monograph’s Python runner.

The reference environment used Python 3.12. The Lean file uses core Lean 4.33.0. Its 18 printed dependency reports are in [lean-axioms.txt](verification/lean-axioms.txt). For example, the spectral Markov helper bounds low-energy rank given a finite spectral carrier, orthonormal weights and an expectation cap. The Gram helper checks the residual for the displayed integer fixture. The audited declarations use combinations of `propext` and `Quot.sound`, with some using neither. [Recorded Rust values](verification/rust-results.json)

## What is compared

| Rows | Calculation | Method and scope |
|---|---|---|
| 1–7 | JT clock endpoints, dilaton, Weyl expectation, Raychaudhuri equation and DeWitt metric | The numerical Weyl check differentiates the complex wave function on the original 2,000-point grid. The ODE and metric checks use exact rational identities on interpolation grids of sufficient degree after clearing denominators. |
| 8–11 | Pair amplitude for one angular harmonic and all radial modes | Direct finite sums are compared with an independent evaluation of the dilogarithm by Euler reflection. The checks use the absolute tail bound, the small-coupling expansion and exact cubic harmonic coefficients. |
| 12–18 | Bounded-area traces, relative boost, Gauss equation and Schwarzschild coefficient | Finite compressions and exact ratios. The spin-2 and ghost curvature traces now supply the local anomaly coefficient. The calculation then gives the measure shift, the fixed-mass coefficient and the compatible limiting ratio. |
| 19–22 | Two-sided horizon correlator and transverse focusing weight | The alternating residue series is checked against its rational sum. Independent composite Simpson integration at two resolutions checks the horizon integral, including equal arms. The integration ends at 35, matching the Python reference. |
| 23–29 | Clock support diagnostics, two cutoffs, spectral Markov bound and closed gluing | Exact finite probabilities, ranks and signed sums. The matrices for noncommuting projections are a specified example. |
| 30–32 | Product-sector completeness and kernel preservation | Symmetric elimination computes the rational residual even for a singular product block. Enlarging a product sample can remove an apparent defect. |
| 33–41 | Affine rescaling, entropy moments, thermal cylinder, rank-one sandwich, Wick moment, second variation, angular multiplicity, Parseval and proper clock support | Additional checks drawn from the longer mathematical audit and the follow-up discussion. |

For the cylinder control, take energies `n = 1, 2, …`, degeneracy `2^n` and inverse temperature `log 2`. Each shell contributes exactly one, so the trace through level `N` is `N`. Every bounded energy window is finite while the unrestricted thermal trace diverges. The example isolates the distinction used in Appendix E. A proof for the proposed gravitational system would have to establish its own convergence. The questions of Gaussian support after removing the field regulators and of a renormalized coincident graviton tensor also remain open.

## Source and attribution

The Python checks, Lean file and finite fixture were taken from the Omega Codex review at revision `cb99e5b259612dbc20867cbd98bad1114af8ea86`. The Omega Codex reviewers supplied the original Rust implementation of those calculations. The boundary_gluing example, its two-filling input, and its tests were added for Jeremy H. Carroll’s monograph. Venkatesa Chandrasekaran authored the underlying physics paper. The source package includes its original [license](LICENSE). The manuscript and its transcription are available separately. A reader with the pinned Markdown transcription can run `cargo run --locked -p null-cone-replay -- source PATH/3_paper.md` to verify the edition hash and nine cited passages. The resulting report concerns source attribution. [Review source](https://github.com/dbccpage/omega_codex/tree/cb99e5b259612dbc20867cbd98bad1114af8ea86/experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone)
