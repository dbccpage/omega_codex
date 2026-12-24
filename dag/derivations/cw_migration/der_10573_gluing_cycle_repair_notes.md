# DER-10573 — Gluing, cycle, and cochain repair: note bindings and their limits

**Status:** DERIVED / LEAN4_AND_RUST_VERIFIED  
Code: `CW-M22-READMES`. Layer: `3_POST_SEAL_SEPARATION_AND_RETENTION`.
Research map: `N15`. Host terms: `S0_lean_core_host`.

## What is being compared

The unit of the inventory is one `source/<directory>/README.md` under
`dag/derivations/cw_migration/`. The M22 list in `der_10568_bulk_registration.md`
selects the directories. The copy ledger `source_receipts.md` records source
digests and destinations. Byte lengths and bindings below record the checked
host inventory. The target of the reader is the raw repository file, not a
search excerpt or a Markdown rendering.

A binding has three keys. `L` follows `../../../lean4/` in the note,
`S` follows `../../../code/rust/src/`, and `T` follows
`../../../code/rust/tests/`. The three key tables below give the full suffixes.
Archived paths are compared as text; only then is the suffix looked up under
the corresponding current root. Each listed directory contains one regular
`README.md` and no sibling entries.

## Note bindings

|Row|Directory|Bytes|SHA-256|L|S|T|
|---:|---|---:|---|---:|---:|---:|
|1|archived_born_support|3904|3cf1c3afadd43340cc61710790bfdac68a1b70ccb3823233aa40ac7584819900|1|0|0|
|2|archived_ray_parity|3078|a6be7eb98cea293d9a345e50427f0bbde375569c85a22398d12b323b0a2d4676|1|1|8|
|3|bag_decomposed_probabilistic_repair|3066|bd96559661a6a57a951ea439d6e09a1f1c2ae2ad21af2ff16b21e2e420b05c05|0|2|9|
|4|biased_cycle_feasibility|3805|cdccc374316cf03bacb353587b9a29d8f8eac5cca1376fd836c7374c3817c352|0|3|1|
|5|biased_cycle_parity_reduction|3314|d3a4cf813352ee8f0e5c65e75c900ca6a813dc29e447084f6e2a91f03a5be1ab|0|3|1|
|6|binary_cycle_feasibility|3744|25ce0138e6cbe1d2b2dc41cccb615bde73a641b6ff4d5cbd1d1d9c662843b811|2|4|2|
|7|cap_bounded_elimination|2206|f6c5a25b6ef254986c5d10ccb8ca1822e31894f36da8ee905a81cb978a63d2eb|6|5|9|
|8|cochain_exactness|3042|5b4644ef5175f47108f26bd0ba29b5205b8f038e18193eb8ef3ef892ef29b729|3|6|3|
|9|cochain_rewiring|2929|7f27161a3ea3af2be575e68f4979ff49195cbab267caa7bd95dd77b910ac2840|3|6|3|
|10|common_separator_probabilistic_repair|3459|3d9f0ecf4b98e9b34ba929b5d887c0bca47f447103f4d49c19410ccb4b8f61f3|0|7|9|
|11|complete_cycle_repair|3665|59f1dfd88e244022215638ccba233f81499eb4133e22a1fe6cb32984bfe452f2|2|4|2|
|12|componentwise_probabilistic_repair|3209|78e0ff1aef6e28283eb660eb0f8ed5a396e162e09178225f802a98d9bf372757|0|8|9|
|13|context_graph_boundary|4822|37692d890f125ea0e75949d91a69c117556e24eaa8be46fe0945236cfc168548|7|9|5|
|14|cycle_contextual_fraction|3532|580c32689f5d109f8eb4cb21aa7a0ff3af2cf0ca0eaf04e22099c5935fcaac37|2|4|2|
|15|delayed_cochain_defect|2825|4c74eb946f95596b1426dfd14b0d84129f5dbca07fe90b6f0ce56b8d6a8cdfb8|3|6|3|
|16|elimination_bags_probabilistic_repair|3244|48a6ed6599cc8f470c28338191a766057b6b764e1fbf434e9c0caaf72a7fa3ea|0|5|9|
|17|fill_free_elimination|1613|c7acfab62d79444db72463faff7f92420e3397beb8e05ce9bf7bf66185365705|0|5|9|
|18|finite_support_gluing|4331|84c36ec8e000307299a890633749b671bf0b4d1235a9d79c5c9ccb3188e1edcc|5|10|6|
|19|fractional_separator_packing|3245|076658a2a2bc5ceb5e2840fc986895e979a3f87d743985b8fb90b9be4133bb26|0|11|9|
|20|odd_cycle_repair|3775|7de91c3341d26b05c2f02e95a6d943c8c9f562b890bb37c8ab4617a731d67fe2|4|12|7|
|21|one_click_matching|4141|ff30bfd449212aa1f95b28b5e55249598b50649f2263e12239684a9200bcf390|1|1|8|
|22|pairwise_global_obstruction|1576|abc2ff481334c5b244db85dbdb2d6355ce5b1e4a39e90dab031cdbddb88fbfda|8|13|4|
|23|probabilistic_gluing|4168|ba9b9eb98c91840ab6c8b49b3e3027011089814c45eeaf81cad6c13625dbebde|0|14|9|
|24|probabilistic_running_intersection|3740|65d64cac694183e732017d94cd6d5e96b2af60dd58e03d0c8d04779072321712|0|15|9|
|25|rational_chsh_gluing|4864|3078afd03fffd9e8f9e3c8120f34c4bbfab8278ff3dcf6aa3bccd6884b8b8e53|4|16|10|
|26|running_intersection_gluing|3265|4fb561bf75766d1159138de9b2a0b79dee5e5b5cee8b001e0438db1bc5556e21|5|10|6|
|27|running_intersection_local_repair|3619|30626b1d2799ce50cfad08db8025245f9ae439067ad018a0c22ff2fa445a172b|0|2|9|
|28|two_context_probabilistic_repair|3092|c0dcb791260ce8d72a8e13c437ed4b1caa8c09aab5caf3f4b2469a6bf50e291e|0|15|9|

## Lean partition

Presence is relative to `lean4/CognitiveWarfare/Source/`, not to an archive
or to a search index. A later port would change this inventory and should
cause the present test to fail until the record is revised.

|L|Filename|Host inventory|Node|Rows|Count|
|---:|---|---|---|---|---:|
|0|WeightedProfileDefect.lean|absent|OWE-8032|3,4,5,10,12,16,17,19,23,24,27,28|12|
|1|OneClickGluing.lean|absent|OWE-8032|1,2,21|3|
|2|BinaryCycleFeasibility.lean|absent|OWE-8032|6,11,14|3|
|3|CochainExactness.lean|absent|OWE-8032|8,9,15|3|
|4|RationalChshGluing.lean|absent|OWE-8032|20,25|2|
|5|FiniteSupportGluing.lean|present|DER-10593|18,26|2|
|6|CapBoundedElimination.lean|present|DER-10587|7|1|
|7|ContextGraphBoundary.lean|present|DER-10578|13|1|
|8|PairwiseGlobalObstruction.lean|present|DER-10577|22|1|

Four ported names account for five notes. Five core-`Rat` names account
for the other 23 (`OWE-8032`). The inventory module `GluingCycleRepairNotes` is
not a tenth cited name.

## Rust source partition

Root: `code/rust/cognitive_warfare/`. All 17 paths are present in the checkout.
The nested file `biased_cycle.rs` has its own suite; the other nested sources
in this table cite the shared probabilistic suite.

|S|Source suffix|Rows|Bindings|
|---:|---|---|---:|
|0|archived_born_support.rs|1|1|
|1|one_click_gluing.rs|2,21|2|
|2|deficiency_lp/probabilistic_gluing/forest_repair.rs|3,27|2|
|3|deficiency_lp/probabilistic_gluing/biased_cycle.rs|4,5|2|
|4|binary_cycle_feasibility.rs|6,11,14|3|
|5|deficiency_lp/probabilistic_gluing/elimination.rs|7,16,17|3|
|6|cochain_exactness.rs|8,9,15|3|
|7|deficiency_lp/probabilistic_gluing/common_separator.rs|10|1|
|8|deficiency_lp/probabilistic_gluing/componentwise.rs|12|1|
|9|context_graph_boundary.rs|13|1|
|10|finite_support_gluing.rs|18,26|2|
|11|deficiency_lp/probabilistic_gluing/separator_packing.rs|19|1|
|12|odd_cycle_repair.rs|20|1|
|13|constraint_triangle.rs|22|1|
|14|deficiency_lp/probabilistic_gluing.rs|23|1|
|15|deficiency_lp/probabilistic_gluing/running_intersection.rs|24,28|2|
|16|rational_chsh_gluing.rs|25|1|
| |Total| |28|

## Rust test partition

Root: `code/rust/cognitive_warfare/tests/`. All 11 cited files are present.
`atlas/documentation/claims_and_dag/atlas_claim_ledger.md` (DER-10573) reports that these suites passed on
2026-11-17. The count in the last column is added once per file, not multiplied
by the number of notes.

|T|Test suffix|Rows|Bindings|Historical cases|
|---:|---|---|---:|---:|
|0|archived_born_support.rs|1|1|3|
|1|biased_cycle.rs|4,5|2|4|
|2|binary_cycle_feasibility.rs|6,11,14|3|8|
|3|cochain_exactness.rs|8,9,15|3|9|
|4|constraint_triangle.rs|22|1|2|
|5|context_graph_boundary.rs|13|1|5|
|6|finite_support_gluing.rs|18,26|2|9|
|7|odd_cycle_repair.rs|20|1|5|
|8|one_click_gluing.rs|2,21|2|7|
|9|probabilistic_gluing.rs|3,7,10,12,16,17,19,23,24,27,28|11|32|
|10|rational_chsh_gluing.rs|25|1|4|
| |Total| |28|88|

## Formal statements and file checks

The module `CognitiveWarfare.Source.GluingCycleRepairNotes` uses the namespace
`GluingCycleRepairNotes`. Its inventory is finite data. The mathematical
statements do not use file digests:

- For `a = b`, `b = c`, `c ≠ a`, each pair has a Boolean witness and the
  triple has none. More generally, an odd number of bit flips cannot return
  the initial bit.
- For an integer potential, the oriented edge value is the destination
  value minus the source value. Its sum on a path is the end value minus
  the start value, so its closed-path sum is zero.
- For a child bag, every variable it shares with older bags must occur in
  its parent. Agreement with that parent then preserves every older row
  when the child is added. A new root must be disjoint from older bags.
  For two supports, a joint section exists when two supported rows agree on
  their shared variables.
- `note_reference_not_check` uses a counterexample record: all references,
  all historical counts and the entire missing-port list are present, but
  the list of successful note reads is empty.

The Rust target is `m22_gluing_cycle_repair_notes`. Its reader compares raw
bytes, headings, archived destinations, and current paths. Its separate ledger
test compares the dated per-suite counts. Its controls change length, encoding,
heading, ordinary text and each of the three code links in memory. A valid text
edit can pass the structural checks and still fail the digest; a same-length
link edit fails even with no digest comparison.

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.GluingCycleRepairNotes --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/gluing_cycle_repair_notes_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test m22_gluing_cycle_repair_notes
```

## Claim Hygiene

1. **What it supports:** A per-note comparison to this inventory, plus the
   stated Boolean, integer coboundary, and support-gluing section results on
   their named terms.
2. **What it does not support:** A verification of each README's prose, a
   probability extension from support agreement alone, a new run of the 88
   historical cases, or any of the five missing `OWE-8032` ports.
3. **Narrowest defensible claim:** The 28 named README files have the pinned
   bytes and listed bindings (`4` ported Lean modules across 5 notes and `5`
   absent core-`Rat` modules across 23 notes under `OWE-8032`); Lean checks
   the finite table and section results with receipt stored in
   `dag/derivations/cw_migration/evidence/lean_receipts/gluing_cycle_repair_notes_verification.json`.
4. **Next test needed:** Re-run `validate_derivation_dag.exe` and
   `next_owed.exe --write`; rational port reconstruction remains open under
   `OWE-8032`.
