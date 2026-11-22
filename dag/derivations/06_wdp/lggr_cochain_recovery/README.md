# LGGR C15-C18: cochains, weighted cycles and forest exactness

This package recovers all conjuncts of the five cited LGGR Lean theorems and
their four JSON fixtures using existing Omega results. It also closes the
mathematical rational-weight gap in the single-cycle minimum. **No new DAG
nodes or production solvers are introduced.**

The source revision is `ddaf6a6c0fda30783b1f1fec1a8f4bc32819254c`.
[Source obligations](source_claims.json), [byte custody](source_custody.json),
[claim correspondence](recovery.json), and [execution evidence](execution/summary.json)
are distinct records. Existing imported Lean and Rust files are reused in place;
only four original JSON fixtures are newly copied. No LGGR file or published
edition is modified or deleted.

## What is recovered

| Claim | Exact source scope and recovery | Existing home |
| --- | --- | --- |
| C15 | All three triangle optimality conjuncts, including dual annihilation for every integer potential and attainment at `(0,1,2)` | DER-51 certificate inequality, referenced from DER-114 |
| C16 | All four filled-triangle conjuncts: `D1 D0=0`, closure charge one, budget coboundary, zero residual | DER-51 |
| C17 | Integer circulation obstruction; all three closed/nonexact four-vertex conjuncts; unfilled triangle; arbitrary finite rational weighted-cycle minimum with arbitrary edge orientations | DER-51, DER-114, DER-208 |
| C18 | All three two-edge-chain conjuncts reuse the unchanged source proof; rational exactness for any supplied leaf-peeling order extends DER-214 | DER-214 |

The original C15 fixture `(1,1,1)` has minimum **one**. DER-51's older worked
fixture `(1,1,0)` has minimum two; the recovery instantiates the general
certificate theorem and does not identify these different inputs.

The C17 four-vertex cochain is `(0,0,0,1,0)` on edges
`(01,12,02,23,03)`, with only face `(0,1,2)` filled. It is closed on that face
and cannot be a coboundary because of the unfilled `(0,2,3)` loop. This is an
explicit closed/nonexact witness; it does not silently identify closure with
exactness or add a new general cohomology construction.

## Rational weighted cycles

DER-114 already supplies the integer theorem. `../../../../lean4/DerivationSources/06_wdp/lggr_cochain_recovery/RationalCycle.lean` transports
it through `MinimaxRecovery.finite_common_scale`, which constructs a common
positive denominator without `Classical.choice`. Claims, weights and each
candidate potential are all included in the finite scaling table. Weighted
cost scales by the **square** of that denominator. The argument covers every
rational potential, not only integer potentials or a sampled grid.

For a nonempty cycle, a supplied minimum-weight index `j`, and nonnegative
minimum weight, the result is:

`min_u sum_e w_e * |h_e - (D0 u)_e| = w_j * |sum_e oriented(h_e)|`.

The theorem gives both a lower bound for every rational potential and an
attaining rational potential. The index condition `j < k`, minimum-weight
inequalities and nonnegativity remain explicit. Reversing an edge changes both
its cochain sign and coboundary orientation; a checked bridge preserves cost.
Nonzero rational circulation rules out an exact repair.

The source monitor and canonical LP admit strictly positive weights; the Lean
formula also permits zero weights. A single-cycle minimum is not a formula for
adding minima over overlapping fundamental cycles: the runtime counterexample
has two individual costs of one and a total graph optimum of one, not two.

## Forest boundary

`RationalForest.rational_forest_exact` applies DER-214's integer exactness to a
scaled rational cochain on a supplied leaf-peeling order. The structural premise
does not assume a potential or exactness. `peelB_iff` connects the executable
peeling predicate with the actual Lean premise, and the native oracle checks
that the reported order contains every source edge exactly once.

**Still open:** a general translation from an independently defined graph
acyclicity predicate to existence of a leaf-peeling order. DER-214 does not
provide that equivalence, and this package does not claim it. The source's
actual two-edge Lean theorem and tested tree instance are fully recovered;
an unrestricted graph-theoretic reading of C18 keeps this explicit obligation.

## Performed checks

Thirteen actual Lean declarations are checked: six source recoveries, five
rational cycle statements, rational forest exactness and peeling-predicate
soundness. Their axiom dependencies are `propext, Quot.sound`; no `sorryAx`,
`Classical.choice`, new axioms or assumed optimum is used.

The Rust check reuses Omega's exact LP, cochain matrices and C14 certificate
checker, then compares against unchanged LGGR Rust:

- 1,116 rational cycles of lengths one through five, all edge orientations,
  six rational cochain profiles and three positive weight profiles;
- 603 rational forest cases: all 38 forests on four labelled vertices,
  all edge orientations, and three rational value profiles;
- all four original JSON fixtures, both exact source cycle-monitor examples,
  the four-vertex hole and the original tree stream;
- certificates, alternative potentials, nonpositive-weight refusals,
  nonforest rejection, and the overlapping-cycle counterexample.

Actual constructed-rational Lean execution independently checks all 1,719
cycle/forest rows. Six changed proofs and two corrupted comparison tables
are rejected. This is finite executable evidence alongside general Lean
mathematics, not a Lean correctness proof of the LP or streaming implementation.
The LP's existing pivot-budget refusal remains part of its contract.

The [51-input manifest](inputs.json) includes the repository Lean import closure
and the reused Rust kernels; `Init`/`Init.Grind` come from the pinned Lean 4.33
toolchain. The native receipt binds the test, which pins that manifest. Earlier
failed compilation/admission attempts remain in `execution/` and are not passes.

```powershell
$env:OMEGA_TEST_LEAN_MUTATIONS='1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --test test_lggr_cochain_recovery -- --nocapture --test-threads=1
```

The harness builds the scoped dependencies and compiles every source and
recovery module into fresh scratch outputs. It prints actual theorem types
and axiom reports before running the oracle. Full CLI/library migration,
publication custody, consumers and repository retirement remain separate;
deletion stays disabled.
