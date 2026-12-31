# Change log

## 2026-12-27 — Audit repair of `000_problem_rust_the_victoria_conundrum.rs`

Delivered on branch `victoria-p-spectral-repair` (one PR, open/unmerged at
the time of this entry; merge is Jeremy's).

Finding recorded first: at pin `7f5f329d` and on `main`, `paper.md` and
`paper_claim_ledger.md` were empty files (0 bytes, blob `e69de29`), as was
this change log. The audit that commissioned this repair assumed claims in
those documents needed correcting; in fact every claim it targeted lived
only in the Rust file's header and doc comments, and the corrections below
landed there. No substantive paper or ledger content has been authored by
this entry — the files remain empty apart from this log.

What changed in the Rust file:

- Removed `find_cohomological_holes`. Its sign-flip count is basis-dependent
  inside degenerate eigenspaces (for `Gamma = I_2`: standard basis 0,
  Hadamard basis 1) and changes with the spacing `d` at fixed threshold
  (`N = 8`, `theta = 0.5`: 3 at `d = 1/4`, 0 at `d = 1/2`), so it is neither
  a matrix invariant nor a topological quantity. The counting rule survives
  only as a test-only replica so the charges stay checkable.
- Replacement: `subradiant_subspace` / `SpectralReport` — eigenvalue
  multiset, subradiant dimension with multiplicity, and the spectral
  projector, all basis-independent by construction.
- `VictoriaEngine::new` and the report functions now return `Result`:
  zero atoms, negative or non-finite spacing, empty, non-square,
  non-finite, and dimension-mismatched matrices are rejected. Dimensions
  are read from the matrix itself, not from `num_atoms` indexing.
- `d = 0` now yields the all-ones matrix: the diagonal (and every
  zero-distance entry) is computed as the limit `sinc(0) = 1` instead of
  `sin(0)/0 = NaN` off the diagonal and an assigned `1.0` on it.
- Header metadata corrected: the "Tier 1" invariance label and the
  "Complex Probability Amplitudes (ℂ)" logic-system claim are removed (the
  computation is entirely `f64` over the reals); the unused `Complex` and
  `serde` imports are removed; "identifying topology" / "Cohomological
  Holes" language is replaced by what the spectral report establishes.

Checks: `cargo test` for the new standalone crate in this folder (test list
includes the two legacy-counterexample tests above; f64 "identity matrix"
assertions are tolerance-based float checks and are labelled as such).
`flip2_sketch.lean` is the only Lean artifact compiled (Lean v4.35.0, core
only, illustration of the basis-dependence charge); all other Lean
obligations for this folder remain UNCOMPILED.
