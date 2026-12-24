# DER-12400 · Diagonal retraction on Z[i] matrices

Milestone 4 (Born weights and the observer), slice 1, of
[`top_ten_milestones.md`](../../08_spine/milestones/top_ten_milestones.md): "construct matrix
dephasing and diagonal inclusion over the declared coefficient host, and prove their
retraction law; reuse DER-263's finite phase-average identities with normalization explicit."

- Lean: [`../../../../fm/lean/Math/BornObserver/DiagonalRetraction.lean`](../../../../fm/lean/Math/BornObserver/DiagonalRetraction.lean),
  27 theorems, imports `WitnessedDifference.ShadowPhaseBlindDescent` (DER-263), axioms within
  `propext` and `Quot.sound`. Receipt: [`evidence/lean.json`](evidence/lean.json).
- Rust: [`diagonal_retraction.rs`](../../../../code/rust/math/information_theory/information/diagonal_retraction.rs),
  test [`test_diagonal_retraction.rs`](../../../../code/rust/checks/checks_g07/tests/test_diagonal_retraction.rs)
  (7 tests), mutations
  [`test_diagonal_retraction_mutations.rs`](../../../../code/rust/checks/checks_g09/tests/test_diagonal_retraction_mutations.rs)
  (8 statement mutations, each fails to compile).
- Holds on: `S0_lean_core_host` (OWE-01). Feeds IMG-04 without discharging
  `frame_additivity_terms`.

## Carrier and maps

Square matrices `Fin n → Fin n → Z[i]` and population vectors `Fin n → Z[i]`, with the
Gaussian integers of `ClassicalCorner`. No division: an average over `|G|^n` phases is a sum
with its count written beside it.

| map | Lean | meaning |
|---|---|---|
| `dephase rho` | `fun j => rho j j` | read the diagonal |
| `incl p` | diagonal matrix of `p` | put a population back as a matrix |
| `cexp rho` | `incl (dephase rho)` | keep the diagonal, zero the rest |

## What is checked

1. **Retraction.** `dephase (incl p) = p`. Hence `cexp` is idempotent, fixes exactly the
   diagonal matrices, keeps every diagonal entry (so the trace) and keeps Hermitian matrices
   Hermitian.
2. **Conditional-expectation laws.** `cexp` is additive; `cexp (diag a · rho · diag b) =
   diag a · cexp rho · diag b`; `cexp (D rho D*) = cexp rho` for every diagonal `D` with unit
   entries of `Z[i]`.
3. **Positivity.** With `quadRe rho v = Re Σ conj(v_j) rho_jk v_k`: a form nonnegative on all
   of `Z[i]^n` has `Re rho_jj ≥ 0` (unit vectors), and `quadRe (cexp rho) v = Σ |v_j|² Re rho_jj`,
   so `cexp` keeps positivity.
4. **Normalization explicit.** For a declared phase list `G` (unit entries, zero sum),
   `Σ_{g ∈ G^n} D_g rho D_g* = |G|^n · cexp rho` entrywise (from DER-263
   `phase_average_dephases`). If `G` is nonempty the phase sums determine `cexp rho`. The
   empty list also satisfies the `PhaseList` fields; its sums are zero for every matrix, so
   the nonempty term is needed (`empty_phase_list_loses_cexp`).

## What is not given (each with a fixture)

- **The report is not inverted.** `[[1,1],[1,1]]` and `I` have the same population `(1,1)`,
  so `dephase` has no left inverse on `2 × 2` matrices (`dephase_no_left_inverse`).
- **Dynamics need not descend.** Conjugation by the integer Hadamard `[[1,1],[1,-1]]` sends
  those two matrices to populations `(4,0)` and `(2,2)`, so no map `f` on populations has
  `dephase (H rho H) = f (dephase rho)` (`hadamard_dynamics_not_descend`). Diagonal
  multiplication does descend (law 2); that is the only dynamics this node covers.

## Terms and limits

- The Born reading of the diagonal is not made here. Jeremy's reading, that L1 weights are
  Born weights, is the target of slice 4.2 (two-outcome quadratic readout on declared terms),
  which must state its interpretation terms first.
- Not carried: Gaussian rationals and division by `|G|^n`; measurement; frame additivity
  (`frame_additivity_terms`, IMG-04); statements free of `n`.
- No minimum or bound is claimed.
- Rust checks are finite evidence: every `2 × 2` matrix with entries in `{-1,0,1} + i{-1,0,1}`
  (6561), sampled matrices up to `4 × 4`, every `mu4` diagonal unitary up to `n = 3`, phase
  sums over `mu4^n` and `mu2^n` (`n ≤ 3`) enumerated term by term, and Gram matrices `A A*`.

## Source

New derivation. DER-263's module docstring listed "the conditional-expectation laws of the
diagonal map" as not carried (checked in exact Python in TFQM at the time); this node
checks them in Lean core.
