# Finite mathematics retained from learn and lggr_guard

AuthorityEffect: None. This is source consolidation, not a new theorem or an Omega import.
The user requested removal of application code from these two trees. All 63 source
files are inventoried with their pre-removal SHA-256 in
[component_retirement.json](component_retirement.json).

LGGR uses the same identifier for a DAG node and its Atlas claim row. The retained
Rust files have explicit identifiers, reverse source links in the
[DAG](../../derivation_dag.json), and executed evidence in the
[claim ledger](../../../atlas/atlas_claim_ledger.md).

| Former component | Retained mathematical content | Existing node / claim IDs | Rust location and checks |
|---|---|---|---|
| Lessons 01, 06; collision recipe | Original two handoff observations, collision persistence, supplied refinement and bounded stage history | C01, C02, C11, C29, C31 | `code/rust/src/finite_cases.rs`; `retained_handoff_collision_and_refinement` |
| Lesson 02; guard composition demo | Defect panel and two transformations that pass separately and fail together | C05 | `finite_cases.rs`; `retained_defect_and_guard_composition` |
| Lesson 03; guard threshold demo | Prefix vs endpoint distinction, latched excursion, exact 80/100 anchor with three 3/100 reductions and 5/100 budget | C07, C08, C10 | `finite_cases.rs`; `retained_prefix_and_threshold_excursions` |
| Lesson 04 | Triangle circulation and explicit exact coboundary | C16, C17 | Existing `linear.rs`, `streaming.rs`, `practitioner.rs`; `c16_filled_triangle_closure_vs_exactness_examples`, `c17_incremental_cycle_closure_certificate` |
| Lesson 05 | Retraction and the supplied lossy projection | C19, C20 | Existing `transport.rs`; `c19_transport_examples` |
| Lesson 07 | Coarse errors 1, 1/2, 1 and refined error 0 | C22, C23 | `finite_cases.rs`, existing `minimax.rs`; `retained_rational_fiber_ceiling` |
| Lesson 08 | Three underlying obstructions | C01, C10, C17 | Reuse the cases above; the receipt-name presentation is removed |
| Lesson 09; authority recipe | Existing changed-authority, open-obligation and policy-digest computations | C12, C13 | Existing `history.rs`, `canon.rs`; `c12_history_examples_audit_outcomes`, `c13_policy_digest_replays` |
| Check-selector recipe | First opposite-verdict pair, affordable separating check, worst-case pair reduction per cost | C32, C34 | `selectors.rs`, `finite_cases.rs`; `retained_selector_all_worlds_and_budgets`, `retained_selector_exact_ties_and_invalid_inputs` |

IDs in the table have the prefix `LGGR-`. All Rust paths are under `code/rust/src/`.
Selection scores now use exact rationals rather than floating division. Cost and
name break ties as before. Invalid Boolean tables, zero costs, duplicate check
names and duplicate observations are rejected. The four original hypothesis rows
and the schema-then-fee demo are retained. No optimal-selector or performance
theorem is asserted: C32 concerns faithful observations in a declared space; C34
concerns whether surviving verdict pairs remain. C33 retains the out-of-model limit.

## Removed application responsibilities

Removed the lesson runner, editable exercises, diagrams, guides, trace files,
JSON-lines sidecar, C# client and harness bindings. Lesson 00's declaration schema
is application validation. Its strings do not establish a mathematical theorem.

Removed the authority wrapper and checked-memory CRUD, persistence, stale-record
labels and obligation API. Their policy choices are not new derivations. Existing
C12/C13 audit checks remain, but they are not a replacement application API.
Historical empirical memory/selector results remain in their workflow evidence.

Removed the guard's Git/worktree/subprocess integrations, branch CLI, contract
registry, persistent ledger/log services, hosted-reviewer replay and frozen-case
store. General callback composition, undeclared-effect policy, blame/minimal-set
search and merge permissions are discontinued. The two-change mathematical
counterexample and fixed-anchor drift case remain executable in Rust.

Removed `tests/test_learn_path.py`, `tests/test_lggr_guard.py` and
`tests/test_lggr_guard_ledger.py`, which imported the retired application packages.
Their mathematical cases are covered by the Rust evidence above. No application
compatibility or full API port is claimed. No new DAG nodes, edges or proof-status
promotions are introduced, and published paper packages remain unchanged.

## Replay

From the repository root:

```console
cargo test --offline --locked --manifest-path code/rust/Cargo.toml
```

`tests/finite_cases.rs` also checks the retained-file/DAG/Atlas bindings and that
the two retired folders are absent. Native Rust checks are finite computational
evidence; this change does not introduce or rebuild a Lean proof.

## Validation on 2026-11-15

- Full offline locked Rust suite: 78 passed, zero failed or ignored.
- Python discovery: 781 tests, nine skipped. The first run found only manifest ordering, which was repaired. The second run passed that check but hit the existing 30-second nested-core-suite timeout. Both the nested-core-suite test and manifest-order test subsequently passed together in a focused retry (6.642 seconds), without changing the timeout. No wholly green final full Python run is claimed.
- All 662 DAG nodes, dependency edges and proof statuses are preserved. New evidence references attach to existing claims.
- No remaining imports or executable commands target the removed packages; published archive integrity checks passed.
