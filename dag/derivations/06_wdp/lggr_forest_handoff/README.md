# LGGR stopping checkpoint for Claude

The user paused the migration goal on 2026-11-15 and requested a reviewed, merged stopping point. This handoff preserves the unfinished general forest extension without giving it DAG completion credit. Nothing in LGGR or its published editions is removed.

## Verified family work

- PR #220: C19/C20 transport and chord-drop recovery through existing DER-38/208.
- PR #222: scoped C15-C18 recovery through DER-51/114/214, including the arbitrary rational weighted single-cycle minimum. Its 13 result audits, 1719 native comparisons and 51 regressions are recorded in the cochain package.
- The minimax family is already on main through PR #216; reuse DER-219 and its rational common-denominator helper.

See [the remaining-DAG report](remaining.md) and its [machine-readable accounting](remaining_dag.json). PR #222 is merged at 4be88e5f7f4beb38c2b5242d09039f7bbedc7c9f; the final PR #220 integration records its accepted commit on GitHub. A PR label or the generic PERFECTED audit status is not semantic equivalence or deletion authorization.

## Unfinished forest extension

The files in [forest_draft](forest_draft/) are inert draft artifacts. They are not new canonical DAG results, and the unfinished Rust file is deliberately outside Cargo's test discovery.

- [ForestAcyclicity.lean](../../../../lean4/Handoffs/LggrForest/ForestAcyclicity.lean) compiles with the pinned Lean 4.33 toolchain. Nine result audits are preserved in relocated_compile.txt: seven use propext/Quot.sound, two closed fixtures use no axioms. Failed drafts, including an unwanted Classical.choice helper that was repaired, are retained separately.
- It reuses DER-192's component roots/paths to connect root equality to undirected connectivity. Acyclic means that removing any edge occurrence leaves no return walk between its endpoints; no potential or peeling order is assumed. The graph condition is independent of weights, includes disconnected carriers and arbitrary orientations, and rejects loops and parallel-edge cycles.
- The integer potential shifts an entire target component; the rational theorem transports through DER-219's constructive denominator helper. An explicit unordered path satisfies this graph predicate while failing the supplied-order Peel predicate. This direct graph-to-exactness route addresses C18 without needing a separate leaf-order existence theorem.
- [ForestOracle.lean](../../../../lean4/Handoffs/LggrForest/ForestOracle.lean) and forest_graph_harness.rs.draft (retired 2026-12-31, see [old_ideas_retirement_2026-12-31.md](../../integration/old_ideas_retirement_2026-12-31.md)) are UNFINISHED and UNEXECUTED. The harness contains only shared setup, no completed tests and a PENDING input digest. There is no forest input manifest, native comparison receipt or runtime completion claim. [ForestStatements.lean](../../../../lean4/Handoffs/LggrForest/ForestStatements.lean) lists the intended declaration checks.

To finish, build a separate source-bound supplement rather than rewriting old manifests: enumerate graphs independently using BFS/DSU, compare the graph-only predicate and constructed potential in native Lean, reuse the existing exact LP/certificate and unchanged LGGR monitor, exercise loops/digons/order/orientation changes and reject semantic mutants. Suggested corpus: all 729 oriented graphs on four vertices (three rational profiles for forests, a unit cycle witness otherwise), all 1024 simple five-vertex graphs, small ordered multigraphs and all orders/orientations of a four-edge path. Actual counts must come from execution, not this plan. Then add DER-192 -> DER-214 only if still absent, connect the Atlas/claim correspondence/evidence, regenerate audit/catalog, run required local gates and review the resulting PR. No new DAG node appears necessary.

The existing C18 recovery remains scoped until that supplement is actually replayed and integrated. Do not claim the draft's Rust checks passed. Keep graph acyclicity separate from NaturalSectionHolonomy.Forest (supplied walk data) and AdmissionAcyclicity (state transitions).

## Broader remaining work

Finish claim-level equivalence grouping across 19 published papers, resolve the remaining real-host/real-exponential and contextuality optimization obligations using current Omega work, complete runtime/CLI and consumer parity, and verify every publication edition byte-for-byte. Preserve empirical claims as empirical. Whole-repository retirement remains disabled until all of those obligations are met.
