---
id: "DER-20"
code: "EVIDENCE-SEED-AUDIT-BASELINE"
title: "evidence_seed_audit_baseline"
stage: "01_pregenesis"
status: "DERIVED"
uuid: "31505795-047f-5884-a2db-0c54a94e3006"
parents:
  - "OWE-01"
children: []
ledger_rows:
  - "N00"
  - "N12"
  - "N24"
lean_module: "NONE"
lean_theorems: []
rust_oracle: "code/rust/checks/checks_g08/src/genesis_record.rs"
test_tiers:
  unit: "code/rust/checks/checks_g08/tests/test_verify_genesis_record.rs"
  integration: "code/rust/checks/checks_g08/tests/test_verify_genesis_record.rs"
  e2e: "code/rust/checks/checks_g08/tests/test_verify_genesis_record.rs"
  mutation: "code/rust/checks/checks_g08/tests/test_verify_genesis_record.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-20: Anchored Historical Seed Audit Record and Hash Manifest

## §1. Mathematical Statement

The [Atlas custody claim](../../../atlas/claims/01_pregenesis/genesis_seed_audit.md)
corresponds to `DER-20` in the [DAG JSON](../../derivation_dag.json).
The 76 archived files match their first published Omega Codex record at
`1864f8671706b0aa82db2dff8feeec29d440c2fc`. The Rust check verifies the exact
file set and checksums, the 25 recorded prompt and answer associations, the
nine separate conversation histories, and the audit and source-chat coverage.
The anchor establishes custody relative to that publication.

## §2. Formal Proof Correspondence

DER-20 is a historical record claim with Rust evidence. Its DAG entry has
no Lean module. The audit's individual judgments and examples retain their
original scope.

## §3. Computational Complexity / Mechanics

- [Frozen archive](der_20_seed_audit/seed_audit_2026-11-01/README.md) and its two SHA-256 manifests.
- [Publication inventory](der_20_seed_audit/migration_inventory.json) and [migration record](der_20_seed_audit/migration.md).
- [Rust verifier](../../../code/rust/checks/checks_g08/src/genesis_record.rs) and [CLI](../../../code/rust/checks/checks_g08/src/bin/verify_genesis_record.rs).

The verifier checks the inventory against the anchored Git snapshot and maps
the inventory's original archive prefix to the relocated directory. It checks
each mapped member's size and digest, exact inventory coverage, both manifests,
and consistency between protocol, requests, responses, and the reconstructed
report. The historical Python scripts are archived evidence. Verification
runs entirely in Rust, offline.

```text
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g08 --bin verify_genesis_record --
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_verify_genesis_record
```

## §4. Falsification Criteria / Negative Controls

The [Rust regression tests](../../../code/rust/checks/checks_g08/tests/test_verify_genesis_record.rs)
check that changed evidence, swapped answers with regenerated hashes, and an
altered archive with regenerated hashes are rejected. They also compare all
76 working archive files byte for byte with their first-publication Git blobs.

The publication anchor establishes the state of the Omega Codex record at
first publication. Earlier provenance relies on the preserved migration account.
