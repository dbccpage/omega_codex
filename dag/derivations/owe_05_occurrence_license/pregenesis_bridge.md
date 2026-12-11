---
id: "OWE-05"
code: "PG-R-GAP-DIAMOND-TO-ROOT"
title: "pregenesis_bridge"
stage: "01_pregenesis"
status: "OPEN"
lean_module: "PreGenesisOwe05Bridge"
lean_theorems:
  - "receive_exact"
  - "inscription_underdetermines_floor"
  - "licensed_induced_initial"
  - "licensed_induced_iso_oneOcc_and_d2"
  - "licensed_models_beginning_and_iso_oneOcc"
  - "acceptsIndexed_models_beginning"
  - "bytes_underdetermine_occurrence"
  - "dropping_unique_fibers_collapses_relation"
  - "pregenesis_running_pair"
rust_oracle: "code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-05: Pre-Genesis Mark-to-Occurrence Bridge (`<>` <-> `Beginning.lean`)

- **Statement** Receiving the raw two-byte mark `markBytes = [0x3C, 0x3E]` (`"<>"`) alone underdetermines `Ends` and `beginningBill`, whereas supplying `Licensed` terms (`frame = markBytes`, `receiptScope = reportScope`, carrier `X : Type`, `report : X → Bool`, `UniqueFibers report`) constructs an irreflexive pointed witnessed relation `inducedPtdRel` modeling `beginningBill` that is isomorphic in `PtdRel` to `oneOcc` and `d2` and denotes a unique `UnorderedOccurrence X`. The external semantic license supplying `(X, report, UniqueFibers report)` from raw `<>` remains explicitly `OPEN`.
- **Holds On (Terms)** `pg_r_gap_diamond_to_root_terms`, supplemented for the conditional bridge by `frame = [0x3C, 0x3E]`, matching `receiptScope = reportScope : Nat`, supplied carrier `X : Type`, readout `report : X → Bool`, and `UniqueFibers report` (plus `Fin bits.length` for `acceptsIndexed`).
- **Discharges / Extends** Connects `BoundaryReceipt` (`DER-9148`), `FirstThings` (`DER-9143`), `ReceiptAdmission` (`DER-9149`), and `BridgeObligationReductions` (`DER-56`) directly to `PointedInitiality` (`DER-102`), `PointingFloor` (`DER-331`), and `Beginning` (`DER-333`) inside a self-contained Lean `4.33.0` `Init`-only target; preserves `OWE-05`'s root open obligation (`OPEN_PROOF_OBLIGATION`).
- **Counterexamples / Excluded Scope** Finite checks and Lean witnesses cover `[0x3C, 0x3F]` (`"<?"`), `Unit` (`y = ("<>", Unit, const false)`), constant `Bool` (`fun _ => false`), third-occupant `[false, true, false]`, self-loops, and symmetric `s2`; raw bytes alone do not supply `X` or `report`.
- **Lean / Rust / Receipt Pointers** [Self-contained Lean bridge](../../../atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/lean4/PreGenesisOwe05Bridge.lean) · [Rust control](../../../code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs) · [ANA-000 paper](../../../atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/paper.md) · [ANA-000 ledger](../../../atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/paper_claim_ledger.md) · [Pinned Beginning](../../../fm/lean/Aleph/0.0.2.0.1.OccurrenceSupport.lean)

countermodel: The running pair `x = (markBytes, Bool, id)` and `y = (markBytes, Unit, const false)` shares identical raw frame receipt `receive markBytes = some .mark`, while `x` yields a `beginningBill` model isomorphic to `oneOcc` and `y` admits no irreflexive inhabited relation on `Unit` (and constant `Bool` `fun _ => false` collapses `inducedRel` to everywhere-false).
obstructs: Inferring `UniqueFibers`, `TwoPointCarrier`, `beginningBill`, or an isomorphism to `oneOcc` solely from `receive frame = some .mark` or `Irrefl` without supplied `Terms` and orientation.

## §1. Transition Summary & Pinned Provenance

| Stage / Item | Pinned Source | Role in Pre-Genesis Slice |
| --- | --- | --- |
| Frame recognition (`receive`) | `fm/lean/AnomalonCosmos/loose_files/BoundaryReceipt.lean` | Exact acceptance of `[0x3C, 0x3E]` (`<>`); refusal of `"<?"` (`[0x3C, 0x3F]`). |
| Inscription underdetermination | `fm/lean/AnomalonCosmos/WitnessedDifference/FirstThings.lean` | `inscription_underdetermines_floor` separates `Bool` from `Unit` on `"<>"`. |
| Scoped fiber license (`Licensed`) | `fm/lean/AnomalonCosmos/WitnessedDifference/ReceiptAdmission.lean` | `UniqueFibers report` + `receiptScope = reportScope` + `acceptsIndexed`. |
| Singleton obstruction | `fm/lean/AnomalonCosmos/WitnessedDifference/BridgeObligationReductions.lean` | `indexed_unit_relation_and_profile_irrefl_obstruction` rules out `Unit` irreflexive edges. |
| Pointed initiality & `oneOcc` | `fm/lean/Aleph/0.0.2.0.0.PointedInitiality.lean`, `fm/lean/Aleph/0.0.2.0.1.OccurrenceSupport.lean` | `PtdRel`, `d2`, `oneOcc`, `beginningBill`, `oneOcc_iso_d2`. |

## §2. Conditional Bridge & Axiom Footprint

Under `leanprover/lean4:v4.33.0` (`-DwarningAsError=true`), `PreGenesisOwe05Bridge` compiles `Init`-only with zero `sorry`, zero `Classical.choice`, and zero custom axioms:
- `receive_exact`, `inscription_underdetermines_floor`, `bytes_underdetermine_occurrence`: no axioms (`[]`).
- `licensed_induced_initial`, `licensed_induced_iso_oneOcc_and_d2`, `licensed_models_beginning_and_iso_oneOcc`, `pregenesis_running_pair`: `[Quot.sound]`.
- `acceptsIndexed_models_beginning`, `dropping_unique_fibers_collapses_relation`: `[propext, Quot.sound]`.
