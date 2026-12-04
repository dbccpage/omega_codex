# Exact comparison propagation

This slice implements the supplied comparison-propagation handoff. The general
theorems are conditional on an admitted symmetric rational kernel, positivity
of every finite Gram form, and (where stated) comparison invariance. The Rust
checker certifies a declared **finite closed carrier**. Neither result asserts
that an unobserved physical comparison family satisfies these premises.

## Source and reuse audit

- Source: user attachment `2f5d0d86-94d0-4906-9eda-488d21225313/Pasted text.txt`,
  titled *Codex implementation handoff: exact comparison propagation*.
  SHA-256: `007213a435951dee3427dd47111b963da9ed75face62880918a74eb9bfd3f33e`.
- Checkout HEAD at implementation: `33531f7eb06f688db347c9317b2142afc592b0d3`.
  The working tree already contained unrelated changes. This slice does not
  certify that whole working tree or modify its historical evidence.
- Inspected `fm/lean/Math/WitnessedDifference/DaggerObserverPairing.lean` and
  `FiniteHermitianization.lean`. Their integer observer/sum-of-squares and
  supplied-complex-structure constructions do not prove this arbitrary rational
  PSD kernel propagation theorem. No theorem was relabelled as doing so.
- Reused `code/rust/src/po/core_types.rs::RationalMatrix` for exact RREF, rank,
  nullspace and matrix multiplication after inspecting those implementations.
  Arithmetic uses the existing `num_bigint::BigInt` and
  `num_rational::BigRational` dependencies. No new dependencies or Python.
- Lean is core only on the repository's **4.33.0** pin, with no Mathlib and no
  `Std`. Scalars are the constructive rational quotient `Q` of
  `FiniteHermitianization.lean`. The first version used core `Rat` and `grind`;
  core `Rat` lemmas (`Rat.add_assoc`, `Rat.mul_comm`, ...) already depend on
  `Classical.choice`, so every theorem did. The module was ported to `Q` with
  hand proofs (`rat_ring` and explicit rewrites) on 2026-11-16.

## Proof review

For a symmetric rational PSD bilinear form, let `B(u,u)=0`,
`beta=B(u,w)` and `gamma=B(w,w)`. Positivity of `B(tu+w,tu+w)` gives
`0 <= gamma + 2*t*beta` for every rational `t`. If `beta != 0`, setting
`t=-(gamma+1)/(2*beta)` makes the right side `-1`. Thus `B(u,w)=0`
for every finite combination `w`. This uses the actual enlarged combination;
the conclusion is not built into the premise.

Comparison invariance `K(Sx,Sy)=K(x,y)` implies invariance under every iterate.
It therefore preserves the zero quadratic value, and the lemma makes every
transformed reference pairing zero. Repeated preparation labels are allowed.
No inverse, surjectivity or topology is used.

Let `F` be the free rational vector space on the labels. Its radical is exactly
the zero-quadratic set by the lemma, hence is a subspace. The quotient `F/N`
has a positive-definite bilinear form. The linear extension of `S` preserves
the form and radical, so induces a linear isometry. A zero image has zero
quadratic value, so its preimage class is zero: the action is injective.

The Lean implementation constructs this quotient directly from finite lists
of coefficient/label pairs, equating two lists when all comparison functionals
agree. Append and coefficient scaling descend to this quotient. The module
proves the rational vector-space identities, symmetric bilinearity, positivity,
definiteness, preservation of addition/scalars, isometry, and injectivity.
It does not assert that distinct labels represent distinct quotient points.

In finite dimension, an injective linear endomorphism is surjective by
rank-nullity. This statement does not require label-surjectivity; the constant
map on a two-label all-ones kernel induces the identity on its one-dimensional
quotient. Without finite dimension, take `X=Nat`, `K(i,j)=delta(i,j)` and
`S(i)=i+1`. Grouping repeated labels gives `B(u,u)=sum_k u_k^2`, proving PSD;
successor preserves the Kronecker kernel. Every image has coefficient zero at
label zero, whereas `e_0` has coefficient one. Thus it is not surjective.
The Lean `infinite_shift_misses_initial_class` theorem quantifies over every
finite input list on `Nat`, without truncating the carrier. The delta kernel's
PSD argument and the general finite-dimensional rank-nullity corollary are
written proofs here, not separately formalized Lean results.

For a finite closed carrier, `J[j,i]=1` when `j=S(i)` and zero otherwise.
Coefficient pushforward adds multiple preimages. Symmetry and PSD give
`a^T K a=0` iff `K a=0`. Hence zero-relation propagation is exactly
`ker K <= ker(KJ)`, or `K J N0=0` for a **complete** kernel basis `N0`.
Completeness cannot be replaced by checking a few supplied null vectors.
One-step kernel preservation gives every iterate. Full invariance
`J^T K J=K` is sufficient but stronger; descent alone gives neither isometry
nor injectivity. Under descent, the induced map's image dimension is
`rank(KJ)`, so injectivity and bijectivity are both equivalent to
`rank(KJ)=rank(K)` in this finite setting.

Fixture B's failure is minimal in **number of labels**, among **symmetric
normalized kernels and bijective label maps**, for the task of destroying a
zero comparison relation. One label cannot fail. On two labels a kernel has
the form `[[1,c],[c,1]]`; identity and swap both preserve every entry for every
rational `c`. The Lean theorem `normalized_two_invariant` proves this general
statement (even without needing PSD); no sampled `c` grid replaces the proof.
Three labels suffice by B.

The Groq substitution `t=-g/(2h)` in `2tg+t^2h` gives
`-3g^2/(4h)`, not `-g^2/(4h)`. This identity is also checked in Lean for
`h != 0`. For `h>0` the sign is negative; alternatively `t=-g/h` yields
`-g^2/h`. The preliminary examples `K(x,y)=x` and `-xy` do not isolate the
claimed missing hypotheses. Fixtures C and D provide the required failures.

## Implemented API and certificates

`code/rust/src/comparison_propagation.rs` exposes `check(&Input) -> Receipt`.
`Input` has a square matrix of numerator/denominator `Fraction`s, one optional
successor index per label, a `Scope`, and an optional proposed nullspace basis.
Zero denominators are rejected before constructing a rational; negative
denominators are normalized. No floating-point representation is used.

The receipt separates input validity, symmetry, PSD, full invariance,
propagation, rank, quotient injectivity/bijectivity, and scope. `None` means a
property was not certified; it does not mean false. In particular:

- Nonsymmetric inputs are invalid, with `psd=None`.
- Symmetric indefinite inputs have `psd=Some(false)` and `propagation=None`.
- Missing, malformed, out-of-bounds or prefix-only operations are
  `OutOfScope`, with an `OUT_OF_SCOPE` explanation and no propagation result.
- Invariance failure does not determine the propagation result.
- An empty carrier and the all-zero kernel are valid degenerate cases.

PSD uses exact Schur-complement elimination. A negative pivot fails; a zero
pivot with a nonzero residual row fails. Each positive pivot records a row
`c` and positive rational `d`, yielding `K=sum d*c*c^T`. `verify_factor`
independently reconstructs all entries of that certificate. For a zero kernel
the empty factorization is valid. No irrational square roots are needed.

The complete nullspace is computed by exact RREF. An optional certificate must
have valid fractions, the correct dimension `m-rank(K)`, independent vectors,
and kernel membership. An incomplete or dependent list is rejected. The checker
uses its computed basis for propagation even when a supplied basis is valid.

A failure receipt contains `a`, reference index `y`, and the exact nonzero
pairing. `verify_failure` independently checks `Ka=0`, constructs `Ja` by
accumulation, and checks `(KJa)[y]` against the recorded value. For symmetric
`K` this equals `(Ja)^T K e_y`. Verification of a failure receipt alone is
not a PSD certificate; the full receipt supplies that separately.

`consolidate` combines repeated labels. `push` accumulates multiple preimages.
`verify_relation` checks a relation in a fully supplied finite PSD Gram matrix
without claiming closure or a total operation.

## Fixtures and observational boundary

| Fixture | PSD | Invariant | Propagation | Quotient injective |
|---|---|---|---|---|
| A: diagonal `(1,0)`, swap | yes | no | no; pairing `1` | not reported |
| B: three normalized labels, cycle | yes | no | no; pairing `1`, transformed quadratic `2` | not reported |
| C: `[[0,1],[1,0]]`, identity | no; witness quadratic `-2` | yes | not certified | not reported |
| D: antisymmetric off-diagonal matrix | rejected as nonsymmetric | yes | not certified | not reported |
| E: diagonal `(1,1,0)`, map `(0,0,2)` | yes | no | yes | no |
| F: four signed coordinate directions, cycle | yes, rank `2` | yes | yes | yes, hence bijective |

For three unit-norm orbit labels with adjacent comparison `c` and second
comparison `d=2c^2-1`, the relation
`[x2]-2c[x1]+[x0]` has quadratic value `2*(1+d-2*c^2)=0`.
The general propagation theorem yields, conditional on global PSD and
comparison invariance,

```text
K(y,x[n+2]) = 2*c*K(y,x[n+1]) - K(y,x[n])
K(x0,x3) = 4*c^3 - 3*c.
```

Both claims are formalized in Lean. For `c=3/5`, `d=-7/25` and the third
comparison is `-117/125`. Rust verifies the supplied model-generated points
`(125,0), (75,100), (-35,120), (-117,44)` with comparison denominator
`15625`, and both relations `[5,-6,5,0]` and `[0,5,-6,5]`.

The four-point prefix has no supplied successor for its last label. It is
therefore **OUT_OF_SCOPE for the closed-carrier theorem**, even though its
fully supplied Gram matrix and local relations can be checked. These
coordinates are a test model, not observed physical vectors. Withholding
`K(x0,x3)` leaves enlarged PSD as an admissibility premise or conditional
completion problem. Feeding the predicted entry to the model test verifies
consistency of that supplied model; it does not independently certify a
prediction about a missing observation. The test also rejects a changed
comparison rather than replacing it with the prediction.

## Lean theorem and axiom ledger

`fm/lean/Math/WitnessedDifference/ComparisonPropagation.lean` is registered as a root
in the existing `WitnessedDifference` Lake library. Principal declarations:

| Declaration | Actual content |
|---|---|
| `affine_nonnegative_forall_forces_zero` | Rational witness forces the affine slope to zero |
| `null_pairing`, `finite_sum_reference` | Zero quadratic pairs to zero with an arbitrary enlarged finite combination/reference |
| `psd_iff_indexed` | List formulation equivalent to all finite indexed double sums |
| `indexed_propagation` | Indexed finite-sum propagation for every natural iterate and reference |
| `radical_iff_zero_quadratic` | Radical equals zero-quadratic set under symmetry and PSD |
| `form_positive`, `form_definite` | Positive-definite induced quotient form |
| `action_add`, `action_smul`, `action_isometric`, `action_injective` | Constructed quotient action is linear, isometric and injective |
| `zero_quadratic_iff_kernel`, `finite_matrix_criterion` | Exact finite zero-quadratic/kernel criterion |
| `complete_basis_criterion` | Testing a complete spanning family is equivalent to testing the entire kernel |
| `matVec_pushVector` | Summed-preimage coefficient pushforward equals the `KJ` column formula |
| `descent_all_iterates` | Kernel preservation propagates to all iterates without invariance |
| `infinite_shift_misses_initial_class` | Arbitrary finite-support successor images on `Nat` miss `e0` |
| `recurrence_all_iterates`, `third_comparison` | Conditional exact recurrence and cubic prediction |
| `normalized_two_invariant` | General two-label normalized symmetric permutation invariance |

`matVec` uses comparison-column sums `sum_i a_i*K(i,y)`, equal to the
conventional `Ka` under the explicit symmetry premise. `matVec_pushVector`
verifies the orientation and accumulation identity. `complete_basis_criterion`
requires explicit kernel membership and spanning; it does not assume an
unverified certificate is complete. Linear independence is unnecessary for
that theorem, though the Rust certificate validator additionally checks it.

All 19 printed principal axiom audits (the 18 above plus
`groq_arithmetic_correction`) report exactly `[propext, Quot.sound]`. There is
no `Classical.choice`, no custom axiom, `sorry`, admitted declaration, or
native-decide trust shortcut. Helper lemmas added by the port (`row`,
`pair_cons`, `row_cons`, `row_map`, `sumOn_cons`, `sumOn_congr`,
`push_difference`) are definitional unfoldings or list bookkeeping. The Rust algorithms themselves are not extracted from
or formally verified by these Lean theorems.

## Executed validation

Run from the repository root:

```powershell
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test comparison_propagation -j 1
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test port_po rational_matrix_gaussian_elimination -j 1
cargo build --offline --manifest-path code/rust/Cargo.toml --workspace -j 1
lake build WitnessedDifference.ComparisonPropagation
lake build
```

Observed on 2026-11-16 for the first (core `Rat`, Lean 4.35.0) version:

- Focused Rust test suite: **11 passed; 0 failed; 0 ignored**. This includes
  A–F, recurrence values/relations, repeated labels, zero/empty carriers,
  constant noninjective operations, invalid denominators/shapes/operations,
  incomplete/dependent bases, and mutations of factor/failure receipts.
- Offline Rust workspace build: exit **0**, `Finished dev profile` in
  **3m 33s**, using one compiler job. An existing unused `gcd` warning in
  `src/spine/succession/quadratic_path_sum.rs` remains unrelated to this slice.
- Existing exact-elimination regression: **1 passed; 0 failed; 81 filtered
  out** (`unit::rational_matrix_gaussian_elimination`).
- Scoped Lake target: exit **0**, `Build completed successfully (2 jobs)`;
  the 18 principal axiom audits above were printed by the actual build.
- Full default Lake build: exit **1**. First failure:
  `fm/lean/Math/WitnessedDifference/TseitinParity.lean:227:17` and `:228:17`,
  `Unknown identifier h3`. That file has no working-tree diff and does not
  depend on the new module. The fail-fast run subsequently reported bad
  imports in `TsirelsonOperatorSOS`, `ExchangeSignCharacter`,
  `RationalRepairMinima`, `GammaReconciliation`, `HornAbovePointConverse`, and
  `PathSumExtensions`; many jobs were canceled. These follow-on import errors
  have not been independently classified. The full build is **not passing**.
  Local log: `.lake/comparison-propagation/full-lake.log`.

The full Rust workspace test suite and separate hardware/product execution
gates were not run. No physical simulation, device action, repository
publication, PR merge, or hosted GitHub Actions run is part of this slice.
The handoff's earlier 211 JavaScript assertions remain historical preparation
evidence; the Rust and Lean results above were executed independently here.

Source SHA-256 values for this run:

| File | SHA-256 |
|---|---|
| `code/rust/src/comparison_propagation.rs` | `94645fd8b59da570b9188a126f7c4b96111be1388a842b3a9b0e703b1685cc39` |
| `code/rust/tests/comparison_propagation.rs` | `1cae24a7e234e6404aee6370d22ce517060b93c3d6f0f934fb0da2ff842e0e39` |
| `fm/lean/Math/WitnessedDifference/ComparisonPropagation.lean` | `04c0c247f25ef95da4f4c19e613d08a1833c60ed493570894cbebc5b6275a085` |

### Constructive port verification

After the port to `Q`, merged with main `d46f4ada`, on Lean 4.33.0:

- `lake env lean fm/lean/Math/WitnessedDifference/ComparisonPropagation.lean`: no
  errors or warnings; all 19 axiom audits `[propext, Quot.sound]`.
- Full `lake build`: **Build completed successfully (481 jobs)**. The earlier
  `TseitinParity.lean` failure does not occur on this base.
- New Lean source SHA-256: `a6a2477fed876525f90c00bf3fbb09d09c1dc90c0e198d8273ded5e03f3938ab`. The Rust sources are unchanged by the port.

### PR branch verification

For publication, this six-file slice was applied to main commit
`00bf1c089ed52576bce8cdb9d73acad1b8951fc0` in an existing clean review checkout.
The Rust and Lean source hashes above are unchanged. On that exact branch,
the focused Rust suite passed again (**11 passed, 0 failed**) and
the Lean 4.35.0 scoped build of the first version passed again (**2 jobs**,
the same 18 axiom reports). The existing Cargo cache
was reused through `CARGO_TARGET_DIR`.

The earlier full-workspace Rust success and full-Lake failure describe the
original research checkout identified above; those broad checks were not
rerun on the newer PR base. The unrelated working-tree changes were not
included in the PR.
