# ANA-000: Pre-Genesis — Containerless Ground, `OWE-05` <-> `Beginning.lean` Bridge, and First-Admission Boundary

- **Level ID:** `ANA-000`
- **Status:** `MILESTONE 1 ACTIVE (OWE-05 <-> Beginning.lean BRIDGE POPULATED; DK / G3 / U1 PENDING)`
- **Depends On:** None (`Terms` and host supplies declared explicitly)
- **Holds On (Terms):** Explicit frame recognition (`markBytes = [0x3C, 0x3E]`), scope equality (`receiptScope = reportScope`), supplied carrier `X : Type`, total readout `report : X → Bool` with `UniqueFibers report`; difference kernel `(X, D, Z)` and `U0`/`U1` slices remain queued in `ANA000-DK`..`ANA000-U1`
- **Education & Encyclopedia Strands:** [`levels/`](levels/README.md) *(original-system encyclopedia, `6` files)* · [`docs/pre_genesis_sources_and_listed_history.md`](docs/pre_genesis_sources_and_listed_history.md) *(composed primary sources and listed-history note)* · [`grammar/`](grammar/README.md) *(`pre_genesis.ebnf` and conformance cases, `3` files)* · [`rewriting/`](rewriting/rewriting_strategies_pregen_wire.md) *(wire rewriting strategies)* · [`education/`](education/README.md) *(retaining `sources/`, `audio_transcripts/`, `code/`, `lean4/`, and chapters `01..05`, `20` files)*
- **AuthorityEffect:** None.

---

## 1. Core Question & Target Scope

`ANA-000` remains **Pre-Genesis**. Its first slice answers the shortest question before arithmetic or `U0` begins: starting from the two-byte frame `<>` (`[0x3C, 0x3E]`), what must the parties supply—and what can they derive from those `Terms`—before handing over a checkable witness of one occurrence with two comparable, unglued ends?

Across `ANA-000`, every construction separates four layers:
1. **Formal distinction:** `PtdRel`, `Hom`, `Initial`, `oneOcc`, `d2`, and `beginningBill` (`Irrefl P.r`) in Lean core (`Init`-only).
2. **Structural obstruction:** `inscription_underdetermines_floor`, `bytes_underdetermine_occurrence`, and `dropping_unique_fibers_collapses_relation`.
3. **Operational specification:** `receive`, `acceptsIndexed`, and `Licensed` checking frame bytes, scope equality, and `UniqueFibers`.
4. **Performed witnessing:** executing `evaluate_pregenesis_offer` on a concrete `PreGenesisOffer` to emit an `OccurrenceWitness` or a typed `BridgeRefusal`.

Remaining `ANA-000` intake bands (`ANA000-DK` difference kernel `(X, D, Z)`, `ANA000-G3` 3-point indiscernibility, and `ANA000-U1` `U0`/`U1` cut) are preserved as queued targets in §3 and [paper_claim_ledger.md](paper_claim_ledger.md).

---

## 2. Worked Pre-Genesis Bridge: `<>` -> `OWE-05` <-> `Beginning.lean`

### 2.1 Transition Table (`<>` Report to Conditional `oneOcc` / `d2` Model)

| Transition Field | Specification in This Slice |
| --- | --- |
| **Old report** | Raw byte frame `markBytes := [0x3C, 0x3E]` (`inscription := "<>"`) recognized by `receive frame = some .mark`. |
| **Failed demand** | Distinguish two endpoints (`P.a ≠ P.b`) and inhabit an irreflexive occurrence (`beginningBill P := Irrefl P.r`, `P.w : P.r P.a P.b`), supporting an initial pointed witnessed relation isomorphic to `oneOcc` and `d2`. |
| **Counterexample exposing failure** | `y = ("<>", Unit, fun _ => false)` returns the identical frame receipt `receive markBytes = some .mark`, yet no `PtdRel` on `Unit` satisfies `beginningBill` (`bytes_underdetermine_occurrence`), and `inscription_underdetermines_floor` blocks any classifier `String → Bool` from separating `Bool` from `Unit`. Dropping `UniqueFibers` on `Bool` (`fun _ => false`) collapses `inducedRel` to everywhere-false (`dropping_unique_fibers_collapses_relation`), and adding a third occupant (`[false, true, false]`) breaks fiber uniqueness. |
| **Proposed change (`Terms`)** | Require explicit caller `Terms`: matched scope (`receiptScope = reportScope`), supplied carrier `X : Type`, total readout `report : X → Bool`, and `UniqueFibers report` (exactly one `false`-occupant and one `true`-occupant). |
| **Argument that the change works** | Under `Licensed frame receiptScope reportScope report`, `UniqueFibers` supplies distinct witnesses `(a, b)` with `report a = false`, `report b = true`, covering every `x : X`. Setting `inducedRel report x y := report x = false ∧ report y = true` yields `inducedPtdRel report a b ha hb`, which satisfies `Irrefl` (`beginningBill`) and `Initial` via `x ↦ cond (report x) T.b T.a` (requiring neither `DecidableEq X` nor `Classical.choice`), inducing explicit inverse `PtdRel` morphisms to `oneOcc` and `d2` (`licensed_models_beginning_and_iso_oneOcc`) and a unique `UnorderedOccurrence X` (`licensed_has_unique_occurrence`). |
| **Open boundary (`OWE-05`)** | **External semantic license remains `OPEN`:** nothing in `receive`, `Licensed`, or `Beginning` constructs `(X, report, UniqueFibers report)` from the raw bytes `<>` alone without an external supplier. |

### 2.2 Five-Field Claim Cards (`ANA000-GND-01` .. `ANA000-GND-04`)

#### OWE-05: Exact Frame Recognition vs. Malformed Bytes (`ANA000-GND-01`)

- **Statement** `receive frame` returns `some .mark` if and only if `frame = [0x3C, 0x3E]` (`markBytes`), and returns `none` for every other byte list, including `[0x3C, 0x3F]` (`"<?"`), `[]`, and `[0x3C, 0x3E, 0x00]`.
- **Holds On (Terms)** Byte-list input `frame : List UInt8` (`&[u8]` in Rust) and fixed literal frame `[0x3C, 0x3E]`. No carrier `X` or occurrence sort is supplied at this stage.
- **Discharges / Extends** Faithfully mirrors `WitnessedDifference.BoundaryReceipt` (`fm/lean/AnomalonCosmos/loose_files/BoundaryReceipt.lean`, lines 8–53) and feeds `Licensed` (`ANA000-GND-03`); does not settle `OWE-05` semantic occurrence supply.
- **Counterexamples / Excluded Scope** `receive` inspects bytes only; `receive_accepts_mark_bytes_and_refuses_malformed_frames` refuses `"<?"` (`[0x3C, 0x3F]`), while passing `[0x3C, 0x3E]` carries zero carrier endpoints.
- **Lean / Rust / Receipt Pointers** [PreGenesisOwe05Bridge.lean](lean4/PreGenesisOwe05Bridge.lean) (`receive_exact`, `malformed_bytes_refused`; `#print axioms`: none); [pregenesis_owe05_slice.rs](../../../../code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs) (`receive_accepts_mark_bytes_and_refuses_malformed_frames`).

countermodel: Supplying `frame = [0x3C, 0x3F]` (`"<?"`) fails `receive` (`none` / `InvalidFrame`), whereas supplying `frame = [0x3C, 0x3E]` returns `some .mark` on both a `Bool` carrier and a `Unit` carrier.
obstructs: Reading `receive frame = some .mark` as an occurrence witness or carrier separation.

#### OWE-05: Raw Inscription and `Unit` Carrier Underdetermine Occurrence (`ANA000-GND-02`)

- **Statement** No total classifier `String → Bool` separates `Bool` (`Nonempty (Ends Bool)`) from `Unit` (`Nonempty (Ends Unit)`) on `"<>"`, and no binary relation on `Unit` is simultaneously irreflexive (`beginningBill`) and inhabited (`P.w : P.r P.a P.b`). Dropping `UniqueFibers` (e.g., constant `fun _ : Bool => false`) collapses `inducedRel` to everywhere-false even when `frame = markBytes` and `receiptScope = reportScope`.
- **Holds On (Terms)** Host types `Unit`, `Bool`, `String`, and `PtdRel` (`fm/lean/AnomalonCosmos/loose_files/PointedInitiality.lean`, lines 99–157).
- **Discharges / Extends** Mirrors `FirstThings.inscription_underdetermines_floor` (`fm/lean/AnomalonCosmos/WitnessedDifference/FirstThings.lean`, lines 56–62) and `BridgeObligationReductions.indexed_unit_relation_and_profile_irrefl_obstruction` (`fm/lean/AnomalonCosmos/WitnessedDifference/BridgeObligationReductions.lean`, lines 915–929).
- **Counterexamples / Excluded Scope** Finite adversarial checks cover `[false]`, `[true]`, `[false, false]`, `[true, true]`, `[false, true, false]`, self-loops on `2` vertices, and symmetric `s2` (`edges = [[false, true], [true, false]]`), which satisfies `beginningBill` (`Irrefl`) yet admits no `Hom` to `d2`.
- **Lean / Rust / Receipt Pointers** [PreGenesisOwe05Bridge.lean](lean4/PreGenesisOwe05Bridge.lean) (`inscription_underdetermines_floor`, `bytes_underdetermine_occurrence`, `dropping_unique_fibers_collapses_relation`, `s2_no_hom_to_d2`; `#print axioms`: none / `[propext, Quot.sound]`); [pregenesis_owe05_slice.rs](../../../../code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs) (`adversarial_refusals_catch_scope_empty_singleton_constant_duplicate_loop_and_s2`).

countermodel: A constant Boolean report `fun _ : Bool => false` passes `receive markBytes = some .mark` and scope equality `0 = 0`, yet `inducedRel` has zero edges; a symmetric relation `s2` satisfies `Irrefl` yet has no morphism to `d2`.
obstructs: Deriving `beginningBill` or `oneOcc` initiality from frame bytes, scope equality, or `Irrefl` alone without `UniqueFibers` and orientation.

#### OWE-05: Conditional Bridge from `Licensed` to `beginningBill` and `oneOcc` / `d2` (`ANA000-GND-03`)

- **Statement** Whenever `Licensed frame rScope repScope report` holds on supplied `Terms`, there exist distinct endpoints `a, b : X` (`report a = false`, `report b = true`) such that `inducedPtdRel report a b ha hb` models `beginningBill`, satisfies `Initial`, and carries explicit inverse `PtdRel` morphisms to both `oneOcc` (`Beginning.lean`) and `d2` (`PointedInitiality.lean`), while denoting a unique `UnorderedOccurrence X`. Complementing `report` preserves `Licensed`.
- **Holds On (Terms)** Supplied `frame : List UInt8` (`= markBytes`), matching `receiptScope = reportScope : Nat`, carrier `X : Type`, readout `report : X → Bool`, and `UniqueFibers report`.
- **Discharges / Extends** Bridges `ReceiptAdmission` (`fm/lean/AnomalonCosmos/WitnessedDifference/ReceiptAdmission.lean`, lines 8–73) to `Beginning` (`fm/lean/AnomalonCosmos/Beginning.lean`, lines 229–392) and `PointedInitiality`; keeps `OWE-05`'s external license to supply `(X, report, UniqueFibers report)` from raw bytes explicitly `OPEN`.
- **Counterexamples / Excluded Scope** Does not produce `(X, report)` from `"<>"` alone; swapping `false`/`true` reverses orientation (`flip_preserves_license`) while preserving `UnorderedOccurrence X`.
- **Lean / Rust / Receipt Pointers** [PreGenesisOwe05Bridge.lean](lean4/PreGenesisOwe05Bridge.lean) (`licensed_induced_initial`, `licensed_induced_iso_oneOcc_and_d2`, `licensed_models_beginning_and_iso_oneOcc`, `acceptsIndexed_models_beginning`; `#print axioms`: `[Quot.sound]` / `[propext, Quot.sound]`); [pregenesis_owe05_slice.rs](../../../../code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs) (`licensed_bool_id_and_flipped_induce_beginning_model_iso_to_d2`).

countermodel: Dropping `receiptScope = reportScope` (`receipt_scope = 0, report_scope = 1`) or replacing `[false, true]` by `[false, true, false]` causes refusal (`ScopeMismatch` / `DuplicateFiber`), breaking the unique isomorphism to `oneOcc` and `d2`.
obstructs: Claiming the conditional bridge holds without matched scope or fiber uniqueness, or claiming the bridge closes `OWE-05` unconditionally.

#### Pre-Genesis Running Discriminating Pair `(x, y)` (`ANA000-GND-04`)

- **Statement** The two offers `x = (markBytes, 0, 0, Bool, id)` and `y = (markBytes, 0, 0, Unit, fun _ => false)` produce identical raw mark receipts `R(x) = R(y) = some .mark` (`[0x3C, 0x3E]`), while `x` satisfies `Licensed` and induces a `beginningBill` model isomorphic to `oneOcc` (`A(x) = true`), and `y` fails `Licensed` and admits no `beginningBill` model on `Unit` (`A(y) = false`).
- **Holds On (Terms)** Raw frame comparison `receive : List UInt8 → Option Receipt` as the old report `R`, and `Licensed` + `beginningBill` existence as the target question `A`.
- **Discharges / Extends** Anchors the Milestone 1 end of the single transported `(x, y)` discriminating example carried forward into `U0`/`U1`, `S(n)`, `MSS-N`, `Genesis`, and `WDP`.
- **Counterexamples / Excluded Scope** `(x, y)` shows that `R(x) = R(y)` with `A(x) ≠ A(y)` already occurs at `<>` before arithmetic; no lower bound over arbitrary encodings is claimed without fixing the interface `R`.
- **Lean / Rust / Receipt Pointers** [PreGenesisOwe05Bridge.lean](lean4/PreGenesisOwe05Bridge.lean) (`pregenesis_running_pair`; `#print axioms`: `[Quot.sound]`); [pregenesis_owe05_slice.rs](../../../../code/rust/wdp/tests/derivation_controls/pregenesis_owe05_slice.rs) (`pregenesis_running_pair_x_vs_y_shares_report_but_splits_answer`).

countermodel: `x` (`bits = [false, true]`) and `y` (`bits = [false]`) share identical frame bytes `[0x3C, 0x3E]` and equal `receive` output (`Ok(Receipt::Mark)`), yet `evaluate_pregenesis_offer` accepts `x` and returns `Err(BridgeRefusal::SingletonCarrier)` on `y`.
obstructs: Any decoder or verifier that decides occurrence licensing solely from `receive(frame)`.

---

## 3. Typed Handoff to `ANA-001-SN` and Queued `ANA-000` Bands

Pending `ANA-000` bands (`ANA000-DK`, `ANA000-G3`, `ANA000-U1`) remain scheduled for intake from:
- [`ANA-003-GEN/`](../ANA-003-GEN/README.md) (`Ch01_GroundAndDiff.lean`, `Ch02_FibersAndU1.lean`),
- [`fm/lean/AnomalonCosmos/`](../../../../fm/lean/SourceTaxonomy.md) (`ZeroEquivalence`, `MinimalSeparation`, `PrimitiveDifference`, `U0/`, `U1/`),
- [`dag/derivations/01_pregenesis/`](../../../../dag/derivations/01_pregenesis/) and [`02_genesis/`](../../../../dag/derivations/02_genesis/README.md),
- [`experiments/0_u0_u1_genesis_results/`](../../../../experiments/0_u0_u1_genesis_results/GENESIS.md).

Handoff invariants preserved for [`ANA-001-SN`](../ANA-001-SN/paper.md):
- Must define an initial-admission transition moving from an empty expression carrier to an inhabited expression stage without reusing an unchanged total forgetting map (`empty_expr_no_lawful_lift_to_unit` in `ANA-001-SN`).
- Preserves `OWE-05` (semantic occurrence supply from `<>` alone) and host univalence obstruction (`OWE-350`) explicitly `OPEN`.

---

## 4. Claim-Hygiene Summary

1. **What it supports:** A self-contained, Init-only Lean `v4.33.0` proof (`PreGenesisOwe05Bridge.lean`, `0 sorry`, `0 Classical.choice`, `0` custom axioms) and matching Rust executable check (`pregenesis_owe05_slice.rs`) constructing the conditional bridge from `OWE-05`'s supplied `Licensed` terms to `Beginning.oneOcc` / `PointedInitiality.d2` / `beginningBill`, together with negative witnesses (`Unit`, constant `Bool`, 3-point duplicate fiber, self-loop, `s2`, malformed `"<?"`) and the Pre-Genesis running pair `(x, y)`.
2. **What it does not support:** Unconditional derivation of `(X, report, UniqueFibers report)` from the raw bytes `<>`, or completed intake of `ANA000-DK`, `ANA000-G3`, and `ANA000-U1` (`PAPER` bands `DK`/`G3`/`U1` remain `PENDING`).
3. **Narrowest defensible claim:** Given explicit `Terms` `(frame = [0x3C, 0x3E], receiptScope = reportScope, report : X → Bool, UniqueFibers report)`, the induced oriented two-point relation on `X` models `beginningBill` and is isomorphic in `PtdRel` to `oneOcc` and `d2`, whereas raw bytes `<>` alone underdetermine both `Ends` and `beginningBill`.
4. **Next test needed:** Ingest `ANA000-DK`, `ANA000-G3`, and `ANA000-U1` into `ANA-000` / `fm/lean/AnomalonCosmos/` (`D`/`Z` quotient descent, 3-point transitivity obstruction, and `U0`/`U1` renewal) and verify the full `AnomalonCosmos` `Init`-only Spine build under Lean `4.33.0` (`-DwarningAsError=true`).
