# Root Python test retirement

AuthorityEffect: None. The root `tests/` folder is retired at the user's request. The [file inventory](test_retirement.json) records hashes and disposition for 17 Python files containing 781 test methods at removal time. These hashes identify the working-tree versions after prior cleanup edits. Git history retains the original sources. This is selective mathematical reuse, not a port of all 781 methods.

| Former coverage | Current disposition |
|---|---|
| Descent, witnesses, transport, linear cochains, streaming | Reuse existing `code/rust/tests/derivations.rs`, `boundary.rs`, `examples.rs` and `finite_cases.rs`; add four exact boundary tests in `retained_boundaries.rs`. Python API and monitor behaviors outside those kernels are retired. |
| Martingale receipt arithmetic | Two tests in `stopped_tree.rs` retain finite applicability/conservation/loss examples and add 11,664 weighted rational cases checked against four-path enumeration. Receipt parsing and application interfaces are retired. Existing optional-stopping Lean theorem retains its narrower scope. |
| Rounding Jacobian proposal | Three tests in `rounding_witness.rs` replay 300 original fresh-tree inputs, 50 nonfresh controls and sharp quarter-turn instances. Still unadmitted; no new DAG node or Lean theorem. |
| Stress/multicycle suite | Selected parallel-edge and self-loop primal/dual checks retained in `retained_boundaries.rs`. The remaining broad application monitor/merge suite is retired. |
| CLI, E2E, concurrent/live/code-engineering/RSI swarms, live benchmarks and review replay | Application suites retired. Existing Rust fixture/receipt checks continue, but do not replace these suites. Original benchmark receipts are retained as historical artifacts; their full semantic replay is not currently covered. |

The retained boundary tests are attached to existing Atlas/DAG claims LGGR-C02, LGGR-C14, LGGR-C17 and LGGR-C19. The stopping tests attach to existing record `LGGR-L-LggrVIII-optional_stopping_expectation_conservation_vs_skew`. Rounding is only motivated by LGGR-P003-C6; that claim does not prove its proposed Jacobian result. No DAG nodes, dependency edges, theorem claims or statuses are promoted.

Run all active tests from the repository root:

```console
cargo test --offline --locked --manifest-path code/rust/Cargo.toml
```

The root Python CI job is removed. Rust and native Lean CI checks remain. Published paper packages and the 112 byte-preserved relocated proposal/receipt files are unchanged by this test retirement.

Validation on 2026-11-15: the full offline locked Rust suite passed 88 tests. Review tightened the duplicate-ID negative control and dimension checks; all seven affected tests passed again. `git diff --check` passed. All 112 original relocated proposal/receipt hashes match, published `atlas/archive/` files have no changes, and all 662 DAG node IDs/statuses and dependency edges match HEAD. Native Lean was not rerun for this test-only change.
