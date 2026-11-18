# DER-20. Genesis seed audit custody

The 76-file Genesis seed audit under DER-20 matches the first published Omega
Codex record at `1864f8671706b0aa82db2dff8feeec29d440c2fc`. The Rust verifier
checks the publication inventory, archive file set and hashes, and both
archived SHA-256 manifests. It also checks the 25 recorded prompt and answer
associations, the nine separate conversation histories, and the audit and
source-chat coverage. The replay uses archived files without contacting a
model provider.

The claim concerns record custody and the specified finite checks. The
experiment's individual judgments remain in the audit. The first publication
is the provenance anchor for Omega Codex. Earlier provenance relies on the
historical migration record, and the custody claim has no Lean theorem.

[DAG entry](../../dag/derivation_dag.json) ·
[DER-20 derivation and checks](../../dag/derivations/01_pregenesis/der_20_evidence_seed_audit_baseline.md) ·
[Archived audit](../../dag/derivations/01_pregenesis/der_20_seed_audit/seed_audit_2026-11-01/audit.md)
