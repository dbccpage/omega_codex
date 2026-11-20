# Shared integration evidence

The [November 9 legacy integration package](legacy_2026-11-09/) collects work used by multiple derivations. It includes the [integration plan](legacy_2026-11-09/PLAN.md), [unit manifest](legacy_2026-11-09/units/MANIFEST.json), [claim registry](legacy_2026-11-09/claim_registry.json), and [Wave 4 open obligations](legacy_2026-11-09/WAVE4_OWED.md).

All 132 original files retain their bytes, including the unit maps, verification records, and registry output. The historical package uses paths from its original layout. For those links and instructions, open the [package at the relocation base](https://github.com/dbccpage/omega_codex/tree/791ac3c6756d78eb28e5e895e7f55f4d5ce1218f/research/integration/legacy_2026-11-09).

The current [Mark I and Mark II provenance record](mark_i_mark_ii_witness/README.md) links its conceptual note to the historical registry entry. From the repository root, replay the finite checks with `cargo test --offline --manifest-path dag/derivations/integration/mark_i_mark_ii_witness/code/Cargo.toml` and `lake -d dag/derivations/integration/mark_i_mark_ii_witness/lean4 build`.

From the repository root, verify the current registry with:

```text
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --bin build_registry -- --check
```

This checks the unit manifest and reproduces the stored registry. The unit verification records describe work at their recorded source revisions.

## Recovered sources

The [recovered-source package](recovered_sources/README.md) contains 375 files preserved from the former `research/recovered_sources/` directory. The [digest list](recovered_sources/SHA256SUMS.txt), [external source map](recovered_sources/external_sources/source-map.json), and [paper source inventory](recovered_sources/papers_lean_recovery/inventory.json) retain their recorded bytes.

To resolve a package file named in a historical record, replace the leading `research/recovered_sources/` with `dag/derivations/integration/recovered_sources/`. Resolve relative manifest entries from the directory containing the manifest. The same mapping applies to source comments in the live Lean tree, whose bytes are bound by verification receipts. The [pre-move tree](https://github.com/dbccpage/omega_codex/tree/4729e960e2baed7fcc4e2c09bcdaf746ed9af5e4/research/recovered_sources) preserves the original paths for historical references.

The move was verified against all 375 Git blobs and 731 manifest and inventory hash entries. These checks establish custody of the recovered bytes.

## Speculative programme routing

[The 2026-11-10 speculative source-packet research programme](speculative_source_packet_research_program_2026_11_10.md) retains only topic-level routing for possible future work. It is not evidence, a result, or a claim ledger.
