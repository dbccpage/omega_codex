# PR #184 review

Reviewed head `04691c0606bd9bca28f314d0ed81d48ed2e9ad27` against main
`cd70d38d21a186f01206cd780baf7a773c29bcf8`. The review repairs registration
metadata and documentation; it changes no mathematical source or theorem.

## Findings and repairs

1. The Atlas integration displaced DER-383's crash-window explanation with the
   F2 paragraph. Restore the explanation in the Engine section and place F2 in
   its calculus section. Correct the new change-log entry from 591 to 592 nodes.
2. DER-9127's generated catalog entry reported zero incoming edges although the
   DAG supplies three. The generator was retaining default zero counts when no
   authored review existed. Pending entries now read their edge counts from the
   current DAG. Reviewed entries retain their historical review inputs.
3. Pending entries carried a canned assertion-hardening assessment without an
   authored review. They now explicitly say the assessment is pending, separate
   from execution evidence. The existing automatic execution-status rows remain
   checked against the audit.

The new regression rejected the old catalog (exit 101, DER-373's zero count
against its actual one). The generator and artifact regressions now check all
pending counts against the graph and explicitly pin DER-9127's three incoming
edges. Regeneration changed only the twelve pending entries DER-373 through
DER-383 and DER-9127; all authored review entries are unchanged. Independent
adversarial review remains pending.

## Fresh verification

The commands reuse the existing Cargo cache, with `OMEGA_CODEX_ROOT` set to this
checkout, `CARGO_BUILD_JOBS=1`, `LEAN_NUM_THREADS=2`, a writable temporary
directory and `OMEGA_TEST_LEAN_MUTATIONS=1`. The transcript in
[review_execution.txt](evidence/review_execution.txt) includes the executed commands and
outputs; the large default Lean build output is represented by its final lines.
[review.json](evidence/review.json) binds the repaired inputs and transcript.

| Check | Result |
| --- | --- |
| Offline locked Rust workspace build, after code repairs | Pass |
| Pinned default `lake build` | Pass, 434 jobs |
| Explicit registration / interval / previous F2 tests | 2 / 5 / 5 passed, none ignored |
| Registered interval types and axiom output | All 24 replayed |
| Interval controls | Eight rejected Lean mutants, 40 exact rows, 19 rejected table corruptions |
| LocalCalculus and ActivationScore receipts | Both verified unchanged |
| EngineEvidence / EffectAckCrash tests | 10 / 2 passed; both Lean receipts verified |
| Graph and census regressions | 247 passed across ten targets |
| Catalog generator unit/regression target | Nine passed |
| DAG and Atlas | 592 nodes, 375 modules, 10,087 registered theorems |
| Required Fisher compilation gate | Both test targets compiled; not executed |

The first graph attempt was interrupted when the disk filled; its partial log
is not counted as a successful check. No process remained running. Three build
outputs were losslessly compressed with NTFS compression; no files were deleted.
The full graph command subsequently passed after regeneration. The Rust build
was repeated after the code repairs; Lean and F2 source bytes did not change.

The interval receipt still reports seven theorems with `propext`, one with no
axioms and sixteen with `propext` plus `Quot.sound`. The theorem hypotheses still
supply the ordered field and derivative premises. No real carrier, completeness
or optimum-existence theorem follows from these dependency counts.

## Evidence limits

The original interval proof, oracle, manifest, evidence and previous F2 receipts
are unchanged. Incoming Engine/crash source and evidence, the shared gate
catalog and earlier registration validation records are unchanged. All existing
correspondence-audit classifications are unchanged.

No full Rust workspace test sweep, full replay of all registered Lean receipts,
external Anomalon process replay or fresh correspondence-audit execution is
claimed. The current catalog was regenerated and its regressions executed.
The repository uses local gates; GitHub reported no hosted status or workflow
runs for the reviewed head, which is not a claim of green hosted CI.

DER-9127 remains `NON_PERFECTED` because standard schema-2 gated-execution
receipts are absent. The explicit Lean replay above does not manufacture those
receipts. Real-host and native analysis compatibility, default-library
promotion, optimum existence/sufficiency/uniqueness and the other F2 gaps remain
open. `complete_f2_import` and `lggr_deletion_eligible` remain false. No next
calculus slice, compiler or hardware work is implemented by this review.
