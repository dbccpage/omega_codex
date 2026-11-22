# C14: rational weighted-L1 certificates

LGGR-C14 states three consequences of a supplied dual vector: a lower bound for
every potential, optimality when the supplied potential attains that bound, and
nonrepairability when the bound is positive. The source record cites a triangle-grid Rust
test and no general Lean theorem. [RationalDuality.lean](../../../../lean4/DerivationSources/09_information/lggr_rational_duality/RationalDuality.lean)
now proves all three for arbitrary finite rational matrices and vectors. This
closes the mathematical weak-duality component of LGGR-O02; its multi-point
minimax component remains open.

This extends existing DER-115 without adding a DAG node. DER-115's original
`GeneralCertificate.lean` proves the integer/natural-weight statement; its
`weak_duality_of_box_cocycle` derives the bound instead of accepting the bound
as a certificate field. DER-218 scales integer systems and potentials. Neither
provides the present arbitrary rational matrix/weight/dual correspondence.
The new proof reuses DER-344 finite-sum laws, DER-9125 absolute-value laws and
DER-9124's constructed rational field. Three explicit edges register these
dependencies for DER-115's rational extension. The original integer proof and
its receipt remain unchanged; they are not imported or rerun by this extension.

## Statement and derivation

Let `D : Fin m -> Fin n -> Q` and `h, w, z : Fin m -> Q`, with `Q` the existing
`FiniteHermitianization.Q` quotient and its checked field/order instances.
Let `C(x) = sum_e w_e * |h_e - sum_j D_ej*x_j|`. Assume
`|z_e| <= w_e` and `sum_e z_e*D_ej = 0` for every coordinate. Then:

1. `rational_weak_duality`: `sum_e z_e*h_e <= C(x)` for every `x`.
2. `zero_gap_optimal`: if `C(xstar) = sum_e z_e*h_e`, then `C(xstar) <= C(x)`
   for every `x`. Its generic ordered-field theorem applies directly to this Q.
3. `positive_dual_obstructs_repair`: a positive `sum_e z_e*h_e` rules out any
   `x` with `h = D*x`. This conclusion needs annihilation and positivity only;
   box feasibility is unnecessary for this stronger algebraic obstruction.

`transpose_pairing` swaps the finite sums to identify `z.(D*x)` with
`(D^T*z).x`; `matrix_annihilation` makes it zero. Hence `z.h = z.(h-D*x)`.
The existing absolute-value product law gives
`z_e*r_e <= |z_e*r_e| = |z_e|*|r_e| <= w_e*|r_e|`; summation proves the bound.
Substituting an attained bound proves optimality. Exact repair would make
`z.h = z.(D*x) = 0`, contradicting positivity. No optimization solver,
existence of a certificate, or strong-duality assumption occurs in the proof.

The generic theorems use supplied finite lists and a decidably ordered field.
The rational specialization enumerates all `Fin m`/`Fin n` coordinates.
Empty dimensions and zero weights are permitted mathematically; box feasibility
implies nonnegative weights. This is a finite rational result, not a construction
of a real host. It does not remove the Lean core/type-theoretic host admission.

Actual axiom output is preserved in [execution/proof.txt](execution/proof.txt):
`transpose_pairing` and `matrix_annihilation` are axiom-free;
`sum_mono` and `positive_dual_obstructs_repair` use `propext`;
`term_bound`, `weak_duality`, `zero_gap_optimal` and `rational_weak_duality`
use `propext` and `Quot.sound`. There is no `sorryAx` or `Classical.choice`.

## Runtime correspondence and custody

[The production adapter](../../../../code/rust/src/po/lggr_l1.rs) preserves the
typed LGGR Rust `verify_l1` contract. It reuses `RationalMatrix` operations and,
for an attained bound, the existing `verify_dual_witness_certificate` routine,
which recomputes the certificate's values and feasibility. It does not search
for a potential or a dual. The source's nonempty rectangular matrices,
strictly positive weights, dimension checks, refusal order, result categories,
optional lower bound and `repair_impossible` flag are retained.

The [custody map](source_custody.json) records unchanged complete source Rust
files at LGGR `ddaf6a6c0fda30783b1f1fec1a8f4bc32819254c`. The comparison test
compiles that source independently. Other functions in those files are not
promoted. The mathematical statement in `lggr/linear.py` agrees, but that
Python wrapper additionally emits JSON diagnostics, hashes, residuals and
metadata with its own validation order. Those interfaces, its parser, CLI,
cochain solver and complete publication editions are outside this recovery.
They are not claimed equivalent to the typed Rust API or eligible for removal.

## Executed checks

[The Rust test](../../../../code/rust/checks/checks_g05/tests/test_lggr_rational_duality.rs)
binds [inputs.json](inputs.json), compares source and destination runtime
results with independent exact arithmetic, freshly compiles the proof, checks
its eight actual axiom reports and runs [Oracle.lean](../../../../lean4/DerivationSources/09_information/lggr_rational_duality/Oracle.lean) on the same
7,294 cases. These include genuinely rational matrices, weights, potentials
and duals; invalid boxes/annihilators; empty dimensions; zero weights; and a
triangle optimum. The Lean oracle independently recomputes all numeric values
and predicates using the constructed Q field.

The census has 3,109 feasible mathematical duals, 4,185 infeasible ones, 663
zero-gap mathematical cases and 731 runtime refusals. These categories overlap:
some mathematically valid empty/zero-weight inputs are refused by the source API.
Four altered proof statements/definitions must fail compilation for semantic
reasons, and an altered exact dual value must fail the executable Lean oracle.
Two explicit runtime counterexamples show false bounds if box feasibility or
annihilation is omitted. Finite replay supports the exercised implementations;
the compiled generic theorems establish the unbounded mathematical statements.

Run from Omega with its pinned toolchain on PATH:

```powershell
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --test test_lggr_rational_duality -- --nocapture
```

This explicitly builds the canonical dependencies and scoped proof; default
`lake build` alone does not include the scoped module. Without the environment
flag, native replay is skipped and must not be reported as verified.
The original failed elaboration attempt is retained in
[execution/first-failed.txt](execution/first-failed.txt).

[Recovery metadata](recovery.json) retains the exact C14 and O02 source records,
the conjunction-by-conjunction correspondence, source pins and remaining gaps.
LGGR deletion remains disabled. No complete Python/CLI/publication migration,
whole-repository recovery, or O02 minimax completion is claimed.

The [standard execution receipt](../../integration/verification/evidence/gated_execution_receipts/test_lggr_rational_duality.json) records two passing tests with no skips at commit cee2c54096f3e5ac504a56e74f848a683efee53d. Its check-source hash binds the 23-file manifest. After integrating main 4f1dcb2473269e29b13a7fb70654f09c721e003d, all 23 proof/runtime inputs still match. [Final validation](execution/validation.json) records the required workspace build, Fisher test compilation, 42 repository regressions, five existing runtime regressions, and successful DAG/Atlas/audit/catalog checks. This does not claim a full workspace test run. The older DER-115 integer mutation receipt retains its historical Python status; the new native execution evidence is specifically C14.
