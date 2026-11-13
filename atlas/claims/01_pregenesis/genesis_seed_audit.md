# DER-20 · Genesis seed audit custody

The 76 files of the Genesis seed audit match their first published Omega Codex
record at commit `1864f8671706b0aa82db2dff8feeec29d440c2fc`. The Rust verifier
checks the anchored inventory, the exact archived file set and byte hashes, and
both archived SHA-256 manifests. It also verifies the 25 prompt-to-answer
associations, nine separate conversation histories, and the coverage of the
audit and source chat.

The publication is the custody anchor. The migration record supplies the
earlier provenance. This is a historical record claim and Lean proof is
inapplicable.

- [DAG JSON, node DER-20](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/01_pregenesis/der_20_evidence_seed_audit_baseline.md).
- Rust `checks_g08` target [`verify_genesis_record`](../../../code/rust/checks/checks_g08/src/bin/verify_genesis_record.rs) and [`test_verify_genesis_record`](../../../code/rust/checks/checks_g08/tests/test_verify_genesis_record.rs). The tests include current archive validation, reconstruction from the publication, and rejection of altered records.
- [Archived Atlas source](../../finite_obstruction_calculus/genesis_seed_audit.md) and [custody evidence](../../../dag/derivations/01_pregenesis/der_20_seed_audit/migration.md).
