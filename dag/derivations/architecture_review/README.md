# Architecture review evidence

The [foundations report](2026-11-13/report/architecture_foundations_review_2026-11-13.md) covers seven pinned repositories. Its [DAG checkpoint](../../derivation_dag.json) records 64 files here with `authority_effect` set to `None`. Use the named proof owner and its receipt for each mathematical result.

The retained checkpoint includes both the short report and its expanded appendix, the spine and custody records, and twelve gzip data files. Eleven expand to JSON and one to JSON Lines. They record cross-repository copies, LGGR development snapshots, Lean binder and schema identities, release tools, Python definitions, packages and exports, and tower paths and stage attachments. Each compressed file remains at the checkpoint path so its stored bytes and decoded records can be checked separately.

Of the 64 local checkpoint files, 53 match the recorded SHA-256 at [the layout review revision](https://github.com/dbccpage/omega_codex/tree/5644280510ac1d984746fdd5a947d2436e9efcb1/dag/derivations/architecture_review). The following eleven already differ at that revision. The checkpoint retains its original digests.

- [2026-11-13/architecture_foundations_review_2026-11-13.md](2026-11-13/architecture_foundations_review_2026-11-13.md)
- [2026-11-13/spine_nodes.json](2026-11-13/spine_nodes.json)
- [2026-11-13/evidence/scholarly_metadata/receipt.json](2026-11-13/evidence/scholarly_metadata/receipt.json)
- [2026-11-13/evidence/declared_markdown_provenance/receipt.json](2026-11-13/evidence/declared_markdown_provenance/receipt.json)
- [2026-11-13/evidence/spine_axiom_completion/receipt.json](2026-11-13/evidence/spine_axiom_completion/receipt.json)
- [2026-11-13/evidence/python_rename_context/receipt.json](2026-11-13/evidence/python_rename_context/receipt.json)
- [2026-11-13/evidence/paper_release_tool_custody/receipt.json](2026-11-13/evidence/paper_release_tool_custody/receipt.json)
- [2026-11-13/evidence/python_definition_context/receipt.json](2026-11-13/evidence/python_definition_context/receipt.json)
- [2026-11-13/evidence/lean_binder_correspondence/receipt.json](2026-11-13/evidence/lean_binder_correspondence/receipt.json)
- [2026-11-13/evidence/lean_binder_correspondence/core_propositions_receipt.json](2026-11-13/evidence/lean_binder_correspondence/core_propositions_receipt.json)
- [2026-11-13/evidence/lean_binder_correspondence/structural_candidates_receipt.json](2026-11-13/evidence/lean_binder_correspondence/structural_candidates_receipt.json)

The [clock audit](2026-11-13/u0_to_clock_starting_point.md) supplies the starting point cited by OWE-3286 through OWE-3288 and OWE-4193 through OWE-4195. The [M1 receipt](2026-11-13/evidence/m1_starting_point_receipt.json) supplies the inputs checked by the [Rust audit](../../../code/rust/tests/m1_starting_point_audit.rs).

The integration notes retain links to the detailed runs for [PRs #127–159](reviews/2026-11-14_open_pr_review.md) and [PRs #160–161](reviews/2026-11-14_pr160_pr161.md).
