# ANA-000-PREGEN Claim Ledger

- **Level ID:** `ANA-000`
- **Status:** Active claims are the rows in [`../canonical_aleph_claim_crosswalk.tsv`](../canonical_aleph_claim_crosswalk.tsv). `OWE-05` stays `OPEN`.
- **AuthorityEffect:** None.

The table below is the historical bridge receipt. `PreGenesisOwe05Bridge.lean` is not the active mathematical owner. `fm/lean/Aleph` is. Rust finite bit lists are not the Lean `Type` carriers. Reading order is not a proof dependency.

---

## 1. Planned & Active Claim Bands

| Band ID | Concept / Source | Expected Owner (`lean4/` / `code/`) | Intake Disposition | Notes / Open Boundaries |
| --- | --- | --- | --- | --- |
| `ANA000-GND` | Containerless ground `<>`, `OWE-05` conditional bridge to `Beginning.oneOcc` / `d2`, running pair `(x, y)` | [PreGenesisOwe05Bridge.lean](lean4/PreGenesisOwe05Bridge.lean) / [pregenesis_owe05_slice.rs](../../../../code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs) | `M1_POPULATED` | Conditional bridge receipt stands as previously recorded; not re-run here. `OWE-05` stays `OPEN`: closure needs a licensed interpretation from the received inscription to the occurrence structure that preserves the required distinctions. A host-constructed `(X, report, UniqueFibers)` alone does not discharge it. |
| `ANA000-DK` | Difference kernel `(X, D, Z)`, apartness, `unary_descends_iff` | `TBD` | `PENDING` | Source: `Ch01_GroundAndDiff.lean` / `ZeroEquivalence.lean` (queued for M2/M4). |
| `ANA000-G3` | Non-transitive 3-point control & `S2` / pointed `D2` | `TBD` | `PENDING` | Source: `PrimitiveDifference.lean` / `G3` witness (queued for M2/M4). |
| `ANA000-U1` | `U0` cut, initial-admission transition, `U1` lex cost `(2, 1)` inside the declared `R2L` repair language | `TBD` | `PENDING` | Not an absolute minimum cost of a distinction. Must supply initial admission handoff compatible with [`ANA-001-SN`](../ANA-001-SN/paper.md). |

---

## 2. Milestone 1 Populated Claims (`ANA000-GND-01` .. `ANA000-GND-04`)

All Milestone 1 Lean declarations compile in the self-contained `Init`-only package [lean4/PreGenesisOwe05Bridge.lean](lean4/PreGenesisOwe05Bridge.lean) under `leanprover/lean4:v4.33.0` (`-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0` custom axioms) and mirror the pinned checkout modules in `fm/lean/AnomalonCosmos/`. Matching Rust unit checks live in [code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs](../../../../code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs).

| Claim ID | Stage | Claim Summary | Terms (`holds_on`) | Lean 4 Declaration (`PreGenesisOwe05Bridge`) & `#print axioms` | Rust Entry Point / Test (`pregenesis_owe05_slice`) | Status / Reason Missing |
| --- | --- | --- | --- | --- | --- | --- |
| `ANA000-GND-01` | Pre-Genesis (`DER-9148`) | `receive frame = some .mark` iff `frame = [0x3C, 0x3E]` (`"<>"`); malformed frames return `none` | `frame : List UInt8`, fixed `markBytes = [0x3C, 0x3E]` | `receive_exact` (`none`), `refused_frame_none`, `malformed_bytes_refused`; mirrors `BoundaryReceipt.lean` | `receive`, `receive_accepts_mark_bytes_and_refuses_malformed_frames` | `DERIVED_CONSTRUCTIVE` + `FINITE_CONTROL` |
| `ANA000-GND-02` | Pre-Genesis (`OWE-05` / `DER-56`) | Raw `<>` underdetermines `Ends`; `Unit` admits no `beginningBill` model; the constant-false report fails `UniqueFibers` and `inducedRel` holds of no pair on that report | Host types `Unit`, `Bool`, `String`; `PtdRel`, `Irrefl` | `inscription_underdetermines_floor` (`none`), `bytes_underdetermine_occurrence` (`none`), `indexed_unit_relation_and_profile_irrefl_obstruction`, `dropping_unique_fibers_collapses_relation` (`[propext, Quot.sound]`), `s2_no_hom_to_d2`; mirrors `FirstThings.lean`, `BridgeObligationReductions.lean` | `check_unique_fibers`, `FinitePtdRel::try_new`, `adversarial_refusals_catch_scope_empty_singleton_constant_duplicate_loop_and_s2` | `STRUCTURAL_OBSTRUCTION` + `FINITE_CONTROL`; `inscription_underdetermines_floor` has no Rust `String -> Bool` quantifier (Lean-only) |
| `ANA000-GND-03` | Pre-Genesis (`OWE-05` ↔ `Beginning`) | Supplied `Licensed` terms induce a `beginningBill` model isomorphic in `PtdRel` to `oneOcc` and `d2`, and denote a unique `UnorderedOccurrence X` | `frame = markBytes`, `receiptScope = reportScope`, `X : Type`, `report : X → Bool`, `UniqueFibers report` | `licensed_induced_initial` (`[Quot.sound]`), `licensed_induced_iso_oneOcc_and_d2` (`[Quot.sound]`), `licensed_models_beginning_and_iso_oneOcc` (`[Quot.sound]`), `acceptsIndexed_models_beginning` (`[propext, Quot.sound]`), `licensed_has_unique_occurrence` (`[Quot.sound]`), `oneOcc_iso_d2` (`[Quot.sound]`), `flip_preserves_license`; mirrors `ReceiptAdmission.lean`, `Beginning.lean`, `PointedInitiality.lean` | `evaluate_pregenesis_offer`, `FinitePtdRel::check_iso_to_d2_and_one_occ`, `licensed_bool_id_and_flipped_induce_beginning_model_iso_to_d2` | `DERIVED_CONSTRUCTIVE` (conditional); `OWE-05` stays `OPEN`. A host-constructed `(X, report, UniqueFibers)` does not discharge it |
| `ANA000-GND-04` | Pre-Genesis Running Pair `(x, y)` | `x = ("<>", Bool, id)` and `y = ("<>", Unit, const false)` share `R(x) = R(y) = some .mark` while `A(x) = true ≠ false = A(y)` | Old report `R = receive`, target `A = Licensed ∧ ∃ P, beginningBill P` | `pregenesis_running_pair` (`[Quot.sound]`) | `pregenesis_running_pair_x_vs_y_shares_report_but_splits_answer` | `DERIVED_CONSTRUCTIVE` + `FINITE_CONTROL` |
