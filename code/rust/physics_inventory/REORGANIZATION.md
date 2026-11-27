# Rust layout reorganization

This prerequisite PR reorganizes physics and quantum chemistry, transfers
18 generic mathematical modules to existing math crates, and removes
the authored Rust workspace's src directory layers. It does not perform the
Phase 1 math-ownership audit.

The physics move relocates 728 files. The subsequent flattening relocates
5523 files and removes 74 source-directory layers. Cargo source entry
points are explicit. General math stays in the mathematical crates; quantum
chemistry stays with chemistry.

The [first relocation ledger](relocation_map.jsonl) maps original paths to
intermediate locations. The [flattening ledger](flattening_map.jsonl) maps
those intermediate locations to their final folders.

The [publication record](publication_files.jsonl) binds the published source
changes to Git objects from the PR base. The
[publication manifest](publication_manifest.json) declares that base, source
record count and exact metadata scope.

Use [verify_publication.py](verify_publication.py) at the publication revision
to verify the Git objects and declared path scope. Local preimage and payload
ZIPs are ignored and are not required by that verifier. The one-shot migration
scripts retain the mechanical method; their local replay artifacts are not a
standalone current-tree validation interface.

The original [physics scan](HISTORICAL_SCAN.md), physics_files.jsonl,
scan_coverage.jsonl, review_notes.jsonl and validation.json remain observations
of the earlier shared working tree. They can include local source differences
not published here. Match both path and before-hash before associating an old
scan row with this clean-base replay; do not relabel unmatched observations.

Historical receipts and governance records keep their original identities.
Current source paths and imports changed; compilation, tests and current
receipt/governance bindings remain follow-up checks. Cargo metadata resolution
is not a compilation or mathematical-correctness result.

The [Phase 1 plan](../../../governance/rust/math_ownership/PHASE_1.md) specifies
the next four slices. Slice 1 starts only after review and merge of this
prerequisite.
