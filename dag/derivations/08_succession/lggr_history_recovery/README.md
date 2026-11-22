# LGGR C06-C10 recovered through DER-208

This package connects five LGGR history claims to the existing
`WitnessedDifference.PrefixEndpointAdmissibility` derivation. It adds **no DAG
nodes or edges**. The canonical Lean and Rust kernels are unchanged.

Source: [LGGR ddaf6a6c](https://github.com/dbccpage/local_green_global_red_lggr/tree/ddaf6a6c0fda30783b1f1fec1a8f4bc32819254c).
[The correspondence record](recovery.json) retains the original claim records;
[source custody](source_custody.json) binds nine original files. The two source
Lean modules, canon and streaming Rust modules, and license are reused from the
already merged collision package. Only history.rs and three original JSON
fixtures are newly archived here. Published papers remain unchanged in LGGR.

## Claim correspondence

| Claim | Existing DER-208 result | Source recovery |
|---|---|---|
| C06: signed increments telescope | `sum_signedSteps` | `recover_telescoping`, `recover_two_step`, `recover_three_step` |
| C07: locally bounded steps can violate the endpoint budget | `steps_not_endpoint` | `recover_local_not_endpoint`; exact [0,1,2], budget 1, displacement 2 |
| C08: every-prefix implies endpoint, with strict separation | `prefix_implies_endpoint`, `endpoint_not_implies_prefix` | `recover_prefix_implies_endpoint`, `recover_prefix_strict`, `recover_tuple_prefix_strict`; both conjuncts retained |
| C09: unsigned collision, signed separation | `unsigned_report_collision`, `signed_report_fiber_constant` | `recover_stream_collision`, `recover_tuple_collision`, `recover_signed_separation` |
| C10: a prefix breach persists under extension | `prefix_breach_persists` | `recover_breach_persistence` |

[HistoryRecovery.lean](../../../../lean4/DerivationSources/08_succession/lggr_history_recovery/HistoryRecovery.lean) compiles against the actual preserved
source definitions. It establishes absolute-value, endpoint, signed/unsigned
report, query and predicate bridges before applying the canonical theorems.
[Statements.lean](../../../../lean4/DerivationSources/08_succession/lggr_history_recovery/Statements.lean) prints the checked types; they are retained
in the execution evidence. Ten result declarations depend only on `propext` and
`Quot.sound`; the fixed tuple collision is axiom-free. No `sorryAx` or
`Classical.choice` is accepted by the test. These are Int statements over arbitrary
finite lists, with supplied budgets and the empty-history convention.

## Runtime correspondence and the baseline boundary

[The adapter](../../../../code/rust/src/spine/succession/lggr_history.rs) validates
i64 subtraction, absolute value and summation before calling unchanged canonical
functions. It preserves source results on its admitted domain and refuses unsafe
arithmetic. Monitor overflow refusal leaves its state unchanged.

The source full-history functions include the baseline. Its streaming
`PrefixMonitor` starts with no alert and checks only after a step. For example,
history `[7]` with budget `-1` fails at state index 0, while the new monitor has no
alert until its first step; a zero step then alerts at step 1. Agreement between
the monitor and the full-history predicate requires a nonnegative budget. The
tuple source prefix predicate omits the baseline, but its nonempty conjunction
already forces a nonnegative budget; its bridge adds no assumption.

The test compares 23,436 cases (all histories over -2..2 of length 0..5, each
budget -1..4), 117,180 one-state extensions, and every monitored step against
the unchanged source. Independent i128 differences check first-violation indices.
[Oracle.lean](../../../../lean4/DerivationSources/08_succession/lggr_history_recovery/Oracle.lean) independently reads the same cases and compares
canonical/source reports, telescope, verdicts and post-step alert sequences.
The operational monitor sequence has finite replay coverage; the universal Lean
claim is mathematical prefix persistence, not a verified Rust state machine.

All three original JSON fixtures are parsed. The bad-history fixture also runs
through the unchanged source audit and produces its expected sole obstruction.
This one fixture does **not** migrate the full witness/policy/authority audit API.
That interface, malformed-input handling, Python callers, CLI/cookbook behavior,
other claims in shared source files and publication-edition custody remain
separate obligations. This package is not permission to retire LGGR.

## Reproduce and inspect

With the pinned Lean toolchain and cached Rust dependencies:

```powershell
$env:OMEGA_TEST_LEAN_MUTATIONS='1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --test test_lggr_history_recovery -- --nocapture --test-threads=1
```

The native test builds the canonical dependency and recompiles both source
modules and the bridge into a fresh directory. It rejects four altered theorem
statements and a corrupt oracle verdict. Runtime boundary checks exercise five
overflow refusals and the negative-budget distinction. Without the environment
flag the native test is skipped; that run is not native verification.

[inputs.json](inputs.json) binds the proof/runtime source closure and fixtures;
its digest is embedded in the Rust test. The [gated receipt](../../integration/verification/evidence/gated_execution_receipts/test_lggr_history_recovery.json)
binds that test to a Git commit. [Execution evidence](execution/summary.json) distinguishes the final
native run, repository integration checks and preserved failed attempts. Earlier
DER-208 and source receipts are unchanged. Hosted Actions are not used here.

## Current-main integration

[The later integration record](execution/integration_8de3b2e5.json) records main at
`8de3b2e5`, the unchanged 24-input native proof/runtime closure, conflict resolution,
and 51 passing combined regressions. Earlier execution evidence is preserved.
The recovery changes only DER-208 and adds no nodes or edges to the 603-node,
1,931-edge graph. The integration record also distinguishes externally merged
PRs from actions performed by this recovery.
