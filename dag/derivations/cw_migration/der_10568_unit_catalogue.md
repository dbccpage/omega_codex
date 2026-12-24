# DER-10568 · Unit catalogue: row counts and member-ID partition

Code: `CW-M17-CATALOGUE`  
Terms (`holds_on`): `S0_lean_core_host`  
Input: `dag/derivations/cw_migration/source/derivation_unit_catalogue.json`  
Schema: `1.1.0`  
Bytes: `3951242`  
SHA-256: `d383e851190f0904dab69d6685054f0191804286e0efb25adec09cb94d646fdb`  
Byte record: `source_receipts.md` (file_id `file-1qakCXfcH3nFwye6uTH4vS`).

## What is counted

The unit of the two header histograms is a group, not a member ID.
In header order by class name, the counts are 1,129 archive administration,
2,079 derivation candidate, 937 executable evidence, 3,487 expository
context, 233 literature scope and 661 model contract. They sum to 8,526.
Counting the same rows by kind gives 5,271 source groups and 3,255 standalone
rows.

The Rust check reads every `member_ids` list. It requires a positive
`members` value equal to that list's length and rejects an ID on its second
occurrence, including a repeat within one row. The expected sum and distinct
count are both 27,073: 26,970 SRC, 60 REV, 41 AUD and 2 CLAIM. The partition
is of the IDs listed in this file.

Each standalone row must have `member_ids == [source_group]`. There are also
259 source groups with one member. Thus 3,514 rows have one member, but only
3,255 carry the standalone tag. The link split has all 8,526 rows on the
`graph_links == 0` side and none on the positive side.

## Checks and their scope

Lean module: `CognitiveWarfare.Source.UnitCatalogue` (namespace `UnitCatalogue`).  
Rust target: `code/rust/cognitive_warfare/tests/unit_catalogue.rs`.

| Layer | Theorem or test | Scope |
|---|---|---|
| Lean | `class_total`, `kind_total`, `prefix_total`, `snapshot_gap` | Arithmetic of the named marginals and the two snapshot sizes. |
| Lean | `split_lengths`, `split_membership`, `kind_partition` | Row occurrences are counted once; membership in either output is characterized by the tag. |
| Lean | `standalone_shape`, `singleton_source_ok`, `singleton_counterexample` | The standalone implication on valid lists and a valid singleton list witnessing failure of the converse based on size alone. |
| Lean | `split_all_left`, `graph_partition_iff`, `graph_partition_nonempty`, `graph_counts_at_pin` | The zero-link output is the input list itself; at length 8,526 the output lengths are 8,526 and 0. |
| Lean | `triage_ignores_flags`, `triage_not_evidence` | A label is compatible with both external flags off. The flags are not catalogue fields. |
| Rust | `pinned_catalogue_shape` | Raw bytes, digest, schema, both header maps against row tallies, arities, full ID strings, prefixes, singleton counts, link fields and snapshot gap. |
| Rust | `rejects_changed_counts` | A redistribution within either header keeps its total but fails parity. A changed row arity fails the list-length check. |
| Rust | `rejects_cross_group_duplicate` | Replacing one SRC ID by an earlier SRC ID in a different group preserves lengths and prefix counts but fails uniqueness. |
| Rust | `rejects_link_and_wrong_standalone_id` | One nonzero link fails; a standalone row with the wrong group ID fails even at arity one. |

## Relation to the atlas spine

The DER-10535 atlas-spine series uses 27,109 as the reviewed-node numeral.
Specifically, DER-10538 carries the ledger arithmetic in
`CognitiveWarfare.AtlasSpineLinks`; individual ledger rows remain separate
at OWE-8022 (`atlas/documentation/claims_and_dag/atlas_claim_ledger.md`, file_id
`file-RuFRCgPM5xSJwqBmrAAsDw`). This catalogue counts 27,073 distinct
listed member IDs. The difference in cardinality is 36:
`27073 + 36 = 27109`. No reviewed-node ID list is joined to the catalogue.
The difference therefore identifies neither a subset nor 36 particular
omissions. No DER-10535 series numeral changes.

## Claim hygiene

1. **What it supports:** A byte-bound census of the stated fields and
   conditional Lean results about lists of the corresponding row shapes.
2. **What it does not support:** A proof or endorsement of a member claim,
   coverage of the reviewed-node set, or absence of edges in another graph.
3. **Narrowest defensible claim:** On a passing Rust run, these bytes contain
   8,526 nonempty groups partitioning their own 27,073 listed member IDs.
   Lean supplies the arithmetic and row implications, not the JSON read.
4. **Next test needed:** In `lean4/`, run
   `lake env lean CognitiveWarfare/Source/UnitCatalogue.lean` with Lean 4.33.0
   and retain the per-theorem output, accepting only dependencies within
   `{propext, Quot.sound}`. From the repository root, run the replay below.
   To explain the gap by ID, separately pin the reviewed ID list, specify
   the common key, and compute both directed set differences.

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.UnitCatalogue --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/unit_catalogue_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test unit_catalogue
```

