# M1 projection parity and configured-key refusal checkpoint

AuthorityEffect: None.

## Exact scope and result

Windows-only, offline source `84f85f4f6fbd763a9530002210633bc284ebda8f`,
tree `e6c1c09e58d6ae52f5d95341e38bee9f71509f6b`. The clean checkpoint
executed 82 contract-core tests successfully. The complete `omega_contracts`
package command executed 255 tests: 243 passed and 12 failed. Its one empty
test target earns no acceptance credit. All-target Clippy passed with warnings
denied. Six existing complete-input custody tests also passed at this source.
This is a red, partial governance checkpoint, not M1 or campaign acceptance.

`exact-source-001/receipt.json` retains commands, raw stream digests, source
and tree, dirty-state checks, MSVC Rust/Cargo versions, lockfile hash, timestamps,
exit codes, test populations, and executed test-binary identities. The binaries
are not compiler-attested by these receipts. Historical receipts keep their
tested source identity; this evidence commit does not retroactively change it.

## Production repairs and decisive bypasses

The build consumes one explicitly reviewed AuthorityMinting projection from
governance and checks exact identity and raw-byte parity before loading it.
That parity check does not validate every claim in the contract: the broader
math-binding gate exposes its still-invalid declared symbol, listed below.
No legacy compatibility module was created or deleted.

Malformed configured MAC keys now refuse instead of selecting the publicly
known constant `[0x42; 32]`. This remains a keyed-MAC protocol, not asymmetric
operator signing. Whole authorization-protocol soundness is unproven.

| Isolated production mutation | Required failing test | Observed |
| --- | --- | --- |
| Disable authoritative/projection byte comparison | `registry::v1_loader::tests::reviewed_projection_requires_exact_identity_and_raw_bytes` | One executed assertion failure, Cargo 101 |
| Restore constant-key fallback for malformed configured keys | `authorization_basis::tests::malformed_configured_key_cannot_use_the_old_constant_key_fallback` | One executed assertion failure, Cargo 101 |

Both targets were restored byte-for-byte to their Git blobs. The restored
registry and authorization populations passed 12 and 8 tests respectively.
Each retained mutation receipt binds a unique original/replacement anchor,
source hashes, command, named failure, raw output and executed binary. Setup
failures do not count as kills. The `-002` projection replay used the final
driver after its unused key-case anchor was corrected for rustfmt layout;
the earlier narrow replay remains external, not relabelled or overwritten.

## Open gate findings

All twelve names and original diagnostics remain in the full-package output.
No baseline, skip, grandfathering rule, or invented implementation closes them.

| Gate | Required repair or investigation |
| --- | --- |
| `test_governance_rules` | Two contracts bind `omega_functional::quantum_gaps`; the native module is absent. Reconcile owners and actual consumers. |
| `no_math_contract_is_unbound_beyond_the_recorded_baseline` | Governance's AuthorityMinting declaration names a symbol its deprecated module does not define. Preserve identity; reconcile the binding. |
| `survey_packet_total_matches_the_corpus` | Its historical survey path is absent. Recover provenance or replace the live census expectation with an independently derived current population. |
| `test_all_workspace_crates_mapped` | Uses retired workspace path and an obsolete ungated-member list. Read canonical workspace metadata and report complete coverage failures without a ratchet. |
| `test_registry_prefixes_and_packets_exist` | Uses retired registry path. Pin the live consumer and account for both registry homes before migration. |
| `lift_license_loads_and_validates` | A one-document expectation encounters two documents. Check identities, not a guessed new count. |
| `promoted_math_contracts_are_active` | Expected contract is absent. Reconcile lifecycle claims against governance. |
| `v1_math_urn_dependencies_resolve_to_v1_math_contracts` | `closed_sector` dependency does not resolve. |
| `recent_math_batch_is_v1_and_validates` | Expected `closed_sector` document is absent. |
| `the_gate_has_teeth_a_missing_symbol_does_not_resolve` | The purported positive fixture names an absent native crate/symbol, not just a moved path. Use a real canonical binding for the harness positive while preserving the missing contract as a corpus finding. |
| `every_v1_rust_binding_symbol_resolves_in_code` | Multiple absent council/functional bindings remain. |
| `trichotomy_declares_floating_firewall_and_negative_test` | Required floating-firewall law is missing. |

Additional authorization review obligations remain: public construction of a
type labelled verified, unframed concatenation of variable-length identity
fields, and asymmetric-signature terminology for a symmetric MAC. Their
consumers and wire-compatibility implications need review; this key-length
repair does not silently certify them.

## Replay and nonclaims

Use the commands and process-local environment in the exact-source receipt,
from a clean owned Windows worktree at the stated SHA. One Cargo lane,
`--offline --locked -j 1`, debug info disabled; no installation or global
toolchain changes. The mutation driver never edits production files: apply
only its declared anchor in a separate owned worktree, execute the witness,
then restore and verify exact source bytes before continuing.

Run `test_projection_key_refusal_receipts.py` with the configured interpreter,
eight workers, importlib mode, and an external writable basetemp to check
retained custody. This does not rerun the native commands by itself.

Complete source-contract coverage, all operational schemas, councils/NKVD,
actor licensing, M2-M5 integration and retirement remain open. Linux, live
providers, release, merge, publication, and mathematical authority are nonclaims.
