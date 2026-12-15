# Availability proof (next 3)

Source: `dag/next_owed.md` at PR parent `9d6efb99b74a00e78dacf41bb5e572a4074d8a7b` (reviewer re-read; counts and ordering confirmed). Original search-index ref: `97193d98`.
Rule (next_owed.md): "An open obligation is ready when every input node (derives, extends_to or motivates_bridge) is DERIVED... Start at the top: the main line first, then the bands, then intake."
Counts: open 1352, ready 1069, blocked 283.

Next 3 in stated order:
1. OWE-200 (R2, 5 inputs, unblocks 0)
2. OWE-08 (R6, 4 inputs, unblocks 3)
3. OWE-350 (R6, 2 inputs, unblocks 0)

Input verification from dag/v2 node shards (bucket/status_detail):
- OWE-200: DER-14102 DERIVED/LEAN4_AND_RUST_VERIFIED; DER-16120 DERIVED/LEAN4_AND_RUST_VERIFIED; DER-400 DERIVED/LEAN4_AND_RUST_VERIFIED; DER-402 DERIVED/LEAN4_AND_RUST_VERIFIED; DER-800 DERIVED/LEAN4_VERIFIED (gate APPROVED; others LEGACY_UNATTESTED). supplies_terms OWE-01 is not a readiness input kind.
- OWE-08: DER-03, DER-16040, DER-25, DER-56 all DERIVED/LEAN4_AND_RUST_VERIFIED, gate LEGACY_UNATTESTED.
- OWE-350: DER-14302, DER-701 DERIVED/LEAN4_AND_RUST_VERIFIED, gate LEGACY_UNATTESTED.

Access route: derivation_dag.json (16,933,210 B) not downloaded; dag/v2 sharded node JSON + next_owed.md via connector get_file_contents. No raw download retried.


Review re-read: all eleven input shards at the pinned parent carry the stated verified status details; the three target shards carry `OPEN_PROOF_OBLIGATION`. This confirms readiness metadata, not a new proof of the upstream declarations. The DER-14102 shard was recovered during review (blob `358cacd0c1f8e77d9b70c644b999d943f291a9d4`); its external host non-derivability transfer remains open in OWE-200.
