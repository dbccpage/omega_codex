# Collision claims as applications of the existing fiber obstruction

C01, C03, C04 and C11 share one obstruction: a deterministic report cannot distinguish two states with the same report and different required answers. [CollisionRecovery.lean](../../../../fm/lean/Derivations/Studies/N09Information/LggrCollisionRecovery/CollisionRecovery.lean) recovers all seven source declarations cited by these four records using existing DER-153 results and equality congruence. No new DAG node or edge is introduced.

| Source | Recovery |
|---|---|
| C01 | Existing no_exact_evaluator_of_collision rules out the source FactorsThrough decoder. |
| C03 | Equality congruence preserves the collision after deterministic postprocessing, on a pair or a trace. C01 then rules out a decoder. |
| C04 | Existing verdict_ceiling_comp and streaming_verdict_ceiling give the exact pair/trace statements; a two-case indicator bridge gives the original integer error bound. |
| C11 | Existing trace_collision_mono transports a witness along the supplied trace inclusion. |

The [source custody map](source_custody.json) preserves complete original LggrVII/LggrVIII modules and the three Rust files required for independent source comparison. None of their unrelated theorems is promoted. Both unchanged Lean modules compile under Omega's pinned Lean 4.33. All seven new bridges are axiom-free; Lean core, equality, the supplied functions, finite lists and DecidableEq on outputs remain admissions. This does not derive those admissions from a primitive cut.

## Runtime reuse and preservation

[The adapter](../../../../code/rust/checks/checks_g07/src/lggr_collision.rs) calls existing Omega verify_report_collision_obstruction, report_fiber_decoder and error_states. It reuses the original canonical JSON implementation verbatim. Batch analysis retains stable state-ID ordering; the streaming adapter retains one representative per canonical report and latches the first observed witness. It does not retain the entire event history. Arbitrary-precision serde_json numbers remain enabled: converting them into Omega WDP Value would change the admitted input domain. The archived source is independently compiled into the comparison test.

State labels are opaque. The original monitor accepts reused labels, so its returned pair may contain the same label twice. This behavior is preserved. To identify labels with mathematical states, callers must supply uniqueness and fixed report/query semantics; otherwise the formal states are observations/occurrences. No identity validation absent from the source is silently introduced.

## Actual verification

[The test](../../../../code/rust/checks/checks_g07/tests/test_lggr_collision_recovery.rs) checks literal input hashes, freshly compiles the original source and all bridges, audits actual axiom output, and executes [the Lean oracle](../../../../lean4/DerivationSources/N09Information/LggrCollisionRecovery/Oracle.lean). Independent Rust compares 15,552 pair/evaluator observations. Runtime parity covers 9,331 tables, 44,790 prefix updates, 15,552 error counts, 3,645 postprocessing equalities and 100 typed JSON pairs, including large numeric values, Unicode and DEL. Four broken theorem controls must fail for substantive Lean diagnostics. [Replay](execution/replay.txt), [proof output](execution/proof.txt) and [controls](execution/controls.json) preserve evidence. The initial failed oracle run is retained; it lacked explicit finite decision instances and is not successful evidence.

The finite checks support the generic proved statements and the exercised implementation domain; they are not proof of arbitrary operational environments. C02 constructive decoder extraction is a separate claim. Original parser and CLI interfaces are preserved as source references, not declared migrated APIs. [Recovery metadata](recovery.json) retains each full source DAG record. LGGR deletion remains disabled.

The source-bound replay at 4be6a1d1b7c34833af603a294f6d809921205411 passed both tests with no skips. [The standard receipt](../../integration/verification/evidence/gated_execution_receipts/test_lggr_collision_recovery.json) binds the test and canonical inputs; the test's literal hashes bind the preserved source, adapters and oracle.

[Final validation](execution/validation.json): required workspace build and Fisher test compilation, source-bound replay, generated audit/catalog, all 42 focused regressions, DAG and Atlas checks passed. There are no added graph nodes/edges; only DER-153 artifact references change. Full workspace test execution and unrelated product gates are not claimed. This branch is independent of PR #202.
