# Shared integration evidence

The [November 9 legacy integration package](legacy_2026-11-09/) collects work used by multiple derivations. It includes the [integration plan](legacy_2026-11-09/PLAN.md), [unit manifest](legacy_2026-11-09/units/MANIFEST.json), [claim registry](legacy_2026-11-09/claim_registry.json), and [Wave 4 open obligations](legacy_2026-11-09/WAVE4_OWED.md).

All 132 original files retain their bytes, including the unit maps, verification records, and registry output. The historical package uses paths from its original layout. For those links and instructions, open the [package at the relocation base](https://github.com/dbccpage/omega_codex/tree/791ac3c6756d78eb28e5e895e7f55f4d5ce1218f/research/integration/legacy_2026-11-09).

The current [Mark I and Mark II provenance record](../../../research/conceptual/mark_i_mark_ii_witness/README.md) links its conceptual note to the historical registry entry.

From the repository root, verify the current registry with:

```text
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --bin build_registry -- --check
```

This checks the unit manifest and reproduces the stored registry. The unit verification records describe work at their recorded source revisions.
