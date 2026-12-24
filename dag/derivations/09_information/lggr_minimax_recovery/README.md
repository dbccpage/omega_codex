# Finite rational minimax: LGGR C21, C22, C37 and O02

This package recovers one minimax family through existing **DER-219**, adding
no derivation node. DER-219 already computes finite fibre extrema and an
attaining maximal-gap pair. Its integer-scale theorem did not itself construct
common-denominator coverage for arbitrary rational data. The
[transport proof](../../../../fm/lean/Derivations/Studies/N09Information/LggrMinimaxRecovery/MinimaxRecovery.lean) supplies that bridge and integer
rounding; it does not duplicate the finite extrema derivation.

## Exact mathematical scope

For a finite list of states, a report with decidable equality and any target
in the constructed `FiniteHermitianization.Q`, `rational_minimax` constructs
a report decoder and width. Its output `Minimax` contains:

- Nonnegative maximal same-report gap, zero for an empty list.
- A bound on every listed same-report gap and an attaining pair for a nonempty list.
- Attained endpoints for every occupied fibre, with their rational midpoint decoder.
- Error at most half the width at every listed state under that decoder.
- A proof that every nonnegative error bound for every other rational report
  decoder is at least half the width.

This is an **attained least uniform error bound**, the finite minimax content
of C22. No real supremum, completeness axiom or supplied minimax certificate
occurs. Off-image reports do not affect the objective. Repetitions are allowed;
the state carrier need not be finite outside the listed states.
`integer_decoder_bound` embeds integer decoders using `Q.ofInt`.

`finite_common_scale` uses quotient and list induction to construct a positive
denominator without `Classical.choice`. `minimax_of_scale` transports DER-219's
`lo_le_hi_bounds`, `bounds_attained`, `pair_le_maxWidth` and `maxWidth_witness`.
Scalar absolute-value/order laws come from DER-9125 on DER-9124's constructed
rational field. Two dependency edges record those additional dependencies.

For all integer a <= b, `integer_optimum_is_ceiling` says floor((a+b)/2)
attains ceil((b-a)/2), and every integer prediction has at least that error.
Euclidean division handles negative sums. `odd_sum_integer_gap` gives the
strict gap above half-width when a+b is odd. The source's [-5,5] Rust census
thus becomes an unbounded Int theorem. This still admits Lean core and the
stated carriers; it does not construct a real host or infinite-history result.

## Source proof reuse

[SourceBridge.lean](../../../../fm/lean/Derivations/Studies/N09Information/LggrMinimaxRecovery/SourceBridge.lean) imports the already preserved
`LggrVII.lean` and `LggrVIII.lean`, freshly compiled during replay. It translates
`absInt` into canonical `qabs` and applies the existing source theorem,
retaining **all four conjuncts** and its even-sum premise. It also derives
C21's doubled maximum equality. For the second cited declaration it translates
min/max and applies DER-153's `addObs_spread_mono`, preserving both monotonicity
and nonnegativity.

The [claim map](recovery.json) records the exact source statements, assumptions,
conjuncts, pins and limits. [Custody](source_custody.json) reuses the existing
complete Lean files and license and adds an unchanged copy of the standalone
source Rust minimax module. Published papers are untouched. O02's C14 half is
already remote-verified in [PR #213](https://github.com/dbccpage/omega_codex/pull/213);
[its recovery record](../lggr_rational_duality/recovery.json) remains historical.

## Runtime and native evidence

[The checked adapter](../../../../code/rust/math/information_theory/information/lggr_minimax.rs)
forms an exact BigInt common denominator and calls the unchanged DER-219
integer kernels. It checks conversion, fibre-width subtraction, midpoint
addition and every doubled-error intermediate before the calls. Inputs outside
that safe i64 domain are refused explicitly; this is not the unchecked source
program's overflowing behavior. Denominators themselves are unbounded BigInt.
The integer two-point adapter widens to i128 before arithmetic and returns a
u64 radius, including the full i64 endpoint range.

[The Rust check](../../../../code/rust/checks/checks_g05/tests/test_lggr_minimax_recovery.rs)
compares the compiled original source, target adapter, independent exact
pairwise oracle and [native Lean Q calculations](../../../../lean4/DerivationSources/N09Information/LggrMinimaxRecovery/Oracle.lean). The 2,113 tables
include all binary-report tables of length 0 through 3 with targets -2 through
2, three-state heterogeneous-denominator variants, denominator 2^100, and a
repeated-row table. It checks 52,825 rational decoder instances. Negative/odd
sums, empty/singleton cases, translated report labels, full i64 endpoints,
five overflow refusal cases and three semantic counterexamples have explicit
checks. The original C37 grid contributes 66 ordered endpoint pairs.

Four semantic proof mutants and a corrupted exact-output table must fail.
Finite replay is implementation evidence; generic compiled Lean theorems
establish the mathematical quantifiers. [Integration input bindings](integration_inputs.json) cover
the proof/import and runtime inputs. [Native proof output](execution/MinimaxRecovery.txt)
and [source bridges](execution/SourceBridge.txt) record types and actual axioms.
All eleven audited result declarations use only `propext` and `Quot.sound`,
with no `sorryAx` or `Classical.choice`.

Run from Omega with its pinned toolchain:

```powershell
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --test test_lggr_minimax_recovery -- --nocapture --test-threads=1
```

The check builds canonical dependencies and explicitly compiles scoped proofs
and preserved source modules. Default `lake build` alone does not include this
package. Without the environment flag native execution is skipped. The ordinary
Rust test still runs exact source/target comparisons. Initial failed elaboration
and Rust type-inference attempts are retained under `execution/`; those are not
successful proof evidence.

## Integration and limits

Atlas, claim ledger and DAG link this package under DER-219. Its original
integer module and receipt remain unchanged. This addresses C21/C22/C37 and
the minimax half of O02; C14 is reused. The new scoped receipt does not upgrade
old Python-era mutation receipts.

Remote integration, complete publication editions, Python/CLI interfaces and
other source claims remain separate. No LGGR deletion or retirement is
authorized. PR #202 remains open. The execution validation record reports
actual checks; no full workspace test run is claimed.

The [first native receipt](execution/pre-integration-gated-receipt.json) records two passing tests with zero skips at commit d1bd840bf4783e4adbf7c1390da0fc5502652499 and binds the [original inputs](inputs.json). The [integration receipt](../../integration/verification/evidence/gated_execution_receipts/test_lggr_minimax_recovery.json) records a new run. The integration manifest repeats the 26 input bindings with one updated hash for the shared Rust module index, which now includes the F2 score-bounds module. A custody failure caused by recursive formatting was retained and repaired with a formatting exclusion; the restored source matches its pinned Git blob. [The committed run](execution/committed-run/) preserves the final native axiom reports and negative-control diagnostics. The checked rational API does not replace every historical per-fiber or Python/CLI interface.

[Final validation](execution/validation.json) records the required Rust workspace build and Fisher test compilation, 42 repository regressions, eight existing decoder runtime tests, and successful DAG/Atlas/audit/catalog checks. The canonical integer proof, receipt and runtime kernel are unchanged. No blocking review findings remain for this stated scope.
