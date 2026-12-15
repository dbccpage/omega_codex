# M1 canonical consumer-gate checkpoint

AuthorityEffect: None.

Source `0893132095c4506fc7f1162d214728c7fe36a5ba`, tree
`e63aec58bbb89749928db1bce25cd443e90519f2`. Windows/MSVC, offline,
one package and one Cargo compilation lane, debug information disabled.
No global toolchain changes, tool installations, downloads or provider calls.

## Changes and exact replay

| Consumer | Change | Executed result |
| --- | --- | --- |
| Packet coverage | Cargo metadata supplies canonical members; both registry homes are read; no ungated-member allowlist | 4 passed / 2 failed |
| Lift contract population | Exact two identities, complete accounting and duplicate refusal replace a guessed count | 2 passed |
| Rust binding declarations | AST parsing and declared-module traversal replace crate-wide substring matches and silent YAML skips | 6 passed / 1 failed |

All 15 selected test nodes executed; no skips or empty populations. All-target
Clippy passed with warnings denied. Five existing projection/key receipt-custody
tests passed in the same clean source checkout, eight Python workers, importlib
mode and an external writable basetemp. The complete governance suite was not
rerun or declared green. The earlier full-package 12-failure receipt remains
bound to its original source, not relabelled to this checkpoint.

The lockfile change adds one dev-dependency edge to already-locked and cached
`syn 2.0.119`; no package versions change. Source AST checks cannot establish
type correctness, macro expansion, cfg/feature execution, re-export target
resolution, or behavioral-contract satisfaction. Conditional/custom module
paths remain explicit unreviewed findings, not successful resolutions.

## Findings preserved by the repaired consumers

- Cargo metadata resolves **39 actual workspace members**; all 39 lack an
  exact whole-crate mapping in the existing packet registry. Every missing
  prefix and packet in its 12 mapping rows is retained in the raw diagnostics.
- The two registry copies currently have identical bytes. Both describe a
  historical commit-hook connection that the current commit-msg hook does not
  invoke. Registry parity is not evidence of active enforcement or ownership.
- The native binding census accounts for **221 v1 and 68 recognized non-v1**
  documents in this Rust-local consumer. Non-v1 accounting earns no v1 or
  operational validation credit. Missing native crates/modules/symbols remain
  named failures. Declarations in files not wired from a library root no longer
  satisfy the gate by accident.
- The old “known-good” InvariantDefectProfile native crate is absent. The
  harness now uses actual CertificateBoundary code for its positive, while the
  missing InvariantDefectProfile obligation remains a whole-corpus finding.
- Loading the two lift documents validates their declared shape/identities;
  it does not execute their licensing machinery.

The selected test-file population changes from 13 to 15 nodes: packet tests
2 to 6, lift tests remain 2, and the old 9 substring tests become 7 AST/module
tests. The new cases preserve identifier/comment/real-symbol witnesses and add
multiline comments, raw/quoted strings, nested scopes, re-export aliases,
module separation, path rejection and strict schema dispatch.

## Isolated gate bypasses

| Changed gate anchor | Named decisive witness | Observed |
| --- | --- | --- |
| Accept a longer file prefix as whole-crate coverage | `whole_member_mapping_is_required_and_missing_members_remain_failures` | One assertion fails, Cargo 101 |
| Accept a nested module's symbol in its parent's namespace | `comments_strings_and_nested_modules_are_not_top_level_bindings` | One assertion fails, Cargo 101 |

These are active gate-implementation mutations, not mutations of the workload
runtime. Both changed predicates are consumed by the whole-corpus gate. Each
experiment has one unique anchored change and one executed named failure,
with no setup/compilation-error credit. Both files were restored byte-for-byte
to the exact source Git blobs; both targeted witnesses then passed.

## Custody and replay

`exact-source-001/receipt.json` and the three mutation receipts retain raw
stdout/stderr digests, source/tree, dirty state, host, tools, lockfile, commands,
timestamps, producer exits, counts and executed test-binary identities.
The Python receipt includes raw JUnit and controller collection metadata.

Use the commands and process-local environment in each receipt from the exact
source in an owned linked Windows worktree. `checkpoint_driver.py` performs no
mutations. `mutation_driver.py` requires the operator to apply only the named
anchor separately, verifies its exact bytes, and refuses unrelated dirty
paths; restore and run its restored mode before doing anything else in that
worktree. Neither driver installs dependencies or invokes providers.

`test_canonical_consumer_gate_receipts.py` independently checks custody,
populations, retained failures and Git-blob mutation reconstruction. It is not
a substitute for replaying the native commands or compiler attestation.

M1 corpus reconciliation, ownership and operational enforcement remain open;
M2-M5 are not complete. No bulk retirement, merge, release, publication,
licensing, mathematical authority, Linux or live-service claim follows.
