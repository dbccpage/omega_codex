# Functional contract recovery and certified-mass checkpoint

AuthorityEffect: None.

These are two distinct clean-source Windows checkpoints. Later fixture-path
repairs and subsequent implementation are not certified by these earlier runs.

| Source | Python passed | Rust executed | Rust passed | Rust failed |
| --- | ---: | ---: | ---: | ---: |
| 36b362c8207070e3f02ddeecfd3cec5b5b3b5465 | 68 | 10 | 9 | 1 |
| 1441bad82bd310965a33c1328c7e68b606db5c79 | 67 | 216 | 202 | 14 |

## Meaning of the results

The dependency checkpoint restores fourteen pinned identities. Its complete
named math population and dependency lookup now execute; the authored
Gamma2/Phi1 lifecycle disagreement remains a failed gate. Six restored
identities still lack behavioral definitions and enforcement. There are
73 reviewed projections and 258 unresolved inputs; strict completion refuses.
The full-input binding audit remains STATIC_INCOMPLETE.

The certified-mass checkpoint passes all 180 native library tests. Its
versioned wire replays complete primal-dual evidence, rejects malformed
input and exposes immutable evidence. Caller-supplied identity labels are
not authenticated by this module. The documentation test is a compile-time
private-field witness, not a native host workload.

Fourteen integration tests failed while trying to read retired/absent
contract or archive-fixture paths. These are test fixture setup failures:
they earn no runtime behavior or mutation-kill credit. All-target Clippy
also fails on an inherited ten-argument observer test helper. Both failures
are retained verbatim rather than omitted from the owning-package results.

## Isolated bypasses and restoration

At the dependency source, missing-unreconciled-output and source-digest
bypasses each fail the specifically named Python negative fixture.
Byte-identical restoration passes all 63 projection tests.

At the certified-mass source, schema, zero-carrier, dual-value and rational
denominator bypasses each fail one named, completed Rust test body.
Byte-identical restoration passes all 180 native library tests. Each
receipt pins its changed anchor, raw output, binary, source tree, toolchain
and lockfile. Rejected patch attempts earn no kill credit.

## Nonclaims and replay

No operational-completeness, whole-workspace, actor-licensing, live-provider,
Linux, native-host workload, campaign-completion or release claim is made.
M1-M5 remain open. Run the retained drivers at their own clean source commits;
mutation drivers observe exact externally applied changes in an isolated
worktree and never edit source themselves. The index hashes every retained
artifact except itself. Historical red receipts remain historical.
