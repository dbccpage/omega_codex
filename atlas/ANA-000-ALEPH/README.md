# ANA-000-ALEPH — Consolidated Foundational Mathematics (AlephCore, Aleph, Aleph IR, WDP Nucleus)

**AuthorityEffect:** None (`certified_implies_authorized: false`).
**Toolchain:** `leanprover/lean4:v4.35.0` · Rust `rustc 1.99.0` (verified live; zero Mathlib).

## Canonical Consolidation Map

- **Authoritative manuscript:** [paper.md](paper.md)
- **Verified dependency DAG:** [foundational_dag.md](foundational_dag.md)
- **Deduplicated claim ledger:** [paper_claim_ledger.md](paper_claim_ledger.md)
- **Rust reference map:** [paper_rust_reference_map.yaml](paper_rust_reference_map.yaml)
- **Lean reference map:** [paper_lean_reference_map.yaml](paper_lean_reference_map.yaml)
- **Source-to-destination migration ledger:** [migration_ledger.md](migration_ledger.md)
- **ANA-004-WDP archive (final consolidation, 2026-12-27):** [archive_historical/ANA-004-WDP/](archive_historical/ANA-004-WDP/) — the retained WDP downstream tree (monograph, flattened `docs/` tree, dated Mathlib `lean4/` edition, scripts, and the WD2 standalone evidence edition), moved byte-identical from `atlas/ANA-004-WDP/`; accounting in [docs/ana004_wdp_consolidation_2026_12_27.md](docs/ana004_wdp_consolidation_2026_12_27.md) and [migration_ledger.md](migration_ledger.md) §5.
- **Consolidated operations & antibodies:** [operads_and_antibodies.md](operads_and_antibodies.md)
- **Change log:** [paper_change_log.md](paper_change_log.md)
- **Canonical Lean modules ([fm/lean/Aleph/Core/](../../fm/lean/Aleph/Core.lean)):**
  - [0.2.FoundationalEquivalences.lean](../../fm/lean/Aleph/Core/0.2.FoundationalEquivalences.lean) (renamed from `000_FoundationalEquivalences.lean`) — Definitional-equivalence bridges (`AlephCore`/`Aleph`/`AuthIncompleteness`/`ZeroEquivalence`/`KernelCongruence`/report-decoder fiber law) and separation controls
  - [0.3.TwoRulesObstructionAlgebra.lean](../../fm/lean/Aleph/Core/0.3.TwoRulesObstructionAlgebra.lean) & [0.4.RepairMinimality.lean](../../fm/lean/Aleph/Core/0.4.RepairMinimality.lean) (split from `010_TwoRulesObstructionAlgebra.lean`) — `RR-10` lexicographic `Acc` termination + 6 independence countermodels, `AB33`, `AB34`, `AB36` minimality chain
  - [0.5.LiftForgetUnderdetermination.lean](../../fm/lean/Aleph/Core/0.5.LiftForgetUnderdetermination.lean), [0.6.CutLawsAndResiduals.lean](../../fm/lean/Aleph/Core/0.6.CutLawsAndResiduals.lean), & [0.7.OperadAndLocalBounds.lean](../../fm/lean/Aleph/Core/0.7.OperadAndLocalBounds.lean) (split from `020_LiftForgetAndOperadBoundaries.lean`) — `UAWD003`, `SpkUawdSnippet`, `RR-5`, `RR-6`, `RR-8`, `A29`, `A30`, scoped `no_local_pr_box`
  - [0.8.ExecutableObstructionSearch.lean](../../fm/lean/Aleph/Core/0.8.ExecutableObstructionSearch.lean), [0.9.HostBoundaryControls.lean](../../fm/lean/Aleph/Core/0.9.HostBoundaryControls.lean), & [0.10.AlignmentObstruction.lean](../../fm/lean/Aleph/Core/0.10.AlignmentObstruction.lean) (split from `030_HostCommitmentsAndBoundary.lean`) — executable `findObstructionList`, Below/Above/Outside-Lean controls, and finite alignment obstruction
  - [HistoricalMinusOne.lean](../../fm/lean/Aleph/Core/HistoricalMinusOne.lean) — viable non-duplicate axiom-free declarations extracted from lines 1–2233 of historical `MinusOneToToe.lean` (lines 2234–5544 recorded `HISTORICAL_UNCOMPILABLE`)
  - [AlephCheckMain.lean](../../fm/lean/Aleph/Core/AlephCheckMain.lean) — differential binary `aleph-lean-check`
- **Shared canonical Lean library ([fm/lean/](../../fm/lean/lakefile.toml)):** `fm/lean/Aleph/`, `fm/lean/Aleph/Core/`, `fm/lean/AlephIR/` (duplicates `FiniteLiftObstruction.lean` and `MarkedPartition.lean` retired), and `fm/lean/Math/WitnessedDifference/` (7 zero-Mathlib WDP modules migrated, fixing `FiniteProcessComposition`). The 3 legacy forwarding shims (`3.3.IrLedgerCore`, `3.4.IrLedgerCounterexamples`, `9.0.PhysicsAscent`) were retired on 2026-12-27; importers point directly to `Aleph.IrLedgerCore`, `Aleph.IrLedgerCounterexamples`, and `Aleph.PhysicsAscent`.
- **Canonical Rust crates ([src/](../../src/)):**
  - `src/aleph/` (`A1`–`A2` structured `AlephError` & fail-closed wire serialization, `exact_rational`, `stage024`, `exact_linear_algebra`, `cochain_obstruction`, `finite_algebra`, `quantum_state_transfer`, `simplicial_gauge_gravity`, `chapter_controls`, `grammar_codec`, `observation_construction`, `sn_kernel`, `genesis_controls`, `sheaf_hott_regge_controls`, `finite_models`) — `108/108` tests pass (`cargo test --manifest-path src/aleph/Cargo.toml --offline`).
  - `src/alephir/` (`F1`–`F4` clean architecture partitioning `domain/`, `application/`, `infrastructure/` + `generalize`/`detect`/`compress` CLI subcommands + `distinctions_parity`) — `58/58` tests pass (`cargo test --manifest-path src/alephir/Cargo.toml --offline`).
  - `src/normal_forms/src/cochain/hodge_zfnf.rs` (canonical SNF / integral cochain owner) — `5/5` tests pass (`cargo test --manifest-path src/normal_forms/Cargo.toml --offline --test cochain_switching_hodge_tests`).
- **Build receipt (`v4.35.0`):** `lake --dir fm/lean build AlephCore aleph-lean-check AlephIR` exits `0` (`122` jobs; zero `sorryAx`, zero `admit`, zero custom axioms; verified via `py -3 fm/lean/Aleph/check_import_boundary.py`).
- **Retired staging directories:** `atlas/ANA-000-ALEPH/lean4/` and `atlas/ANA-000-ALEPH/code/` were retired and removed from disk on 2026-12-27 after M1–M3 builds and both YAML reference maps passed verification (see [migration_ledger.md](migration_ledger.md)).

---

## Historical Overview & Pre-Consolidation Notes

The unified manuscript is [paper.md](paper.md), with historical Core Boundary (v0.0.0.9), Aleph, and Aleph IR components; its [claim ledger](paper_claim_ledger.md) and [change log](paper_change_log.md) retain their distinct source streams. On the **terms** (`Terms`, `holds_on`) stated there, nothing further follows from the Core Boundary saying (recorded in [paper.md](paper.md#part-i-core-boundary)). The Lean package's [Core.lean](../../fm/lean/Aleph/Core.lean) entry point aggregates the `Aleph.Core` modules alongside `fm/lean/Aleph` and `fm/lean/AlephIR`. The Rust finite-model mirror in [src/aleph/src/finite_models.rs](../../src/aleph/src/finite_models.rs) (consolidated from historical `atlas/ANA-000-ALEPH/code/aleph_finite_models.py`, retired 2026-12-27) implements finite examples and executable checks; it does not translate or replace the unbounded Lean statements. (`code/muse_ir_005_oracle.py`, a tombstoned sealed answer key, was removed on 2026-12-25.)

## Carried external statements

The Lift. Forget. notes were copied into `paper.md`, section Carried external statements, and then removed. The copy lists 52 Lean declarations, all written with the keyword `theorem`, the prose headings that restate them, and two citations (Zorn's Lemma, Lambek's lemma). Status `UNCOMPILED_EXTERNAL`. They are not premises of the reading. The ledger is [paper_claim_ledger.md](paper_claim_ledger.md).

A later query, `docs/fugu_one_residue_prompt.md` (historical; not in the current tree), asked what remains of those seven shapes after every refused clause is deleted. The reply, `docs/fugu_one_residue_reply.md` (historical; not in the current tree), is `EMPTY` for each shape and for the common remainder. Status `MODEL_REPLY`. It is not a host check.

`paper.md` section CORE-EXT-LATER, placed immediately after CORE-EXT-RING, states that on a supplied finite code every binary demand factors through the realized codes exactly when the code is injective. The elaboration lives in [fm/lean/Aleph/Core/1.0.Core.lean](../../fm/lean/Aleph/Core/1.0.Core.lean) as `AlephCore.Kernel.every_binary_demand_factors_iff_injective` (absorbed from the former standalone `lean4/LaterDemand.lean`, historical path retired). It is not a consequence of the saying, and it is not one of the twelve host readings.

`paper.md` section CORE-EXT-RING keeps the prompt's obstruction list, the review's dispute among three formulations, and the open problems. The full original research transcript (historical `docs/one_ring_to_rule_them_all.md`, blob `2771226359b478b04dde948fd21dc12a8d2578f6`; not in the current tree) (prompt, five model responses, and review) was preserved verbatim, relocated from the former `_ow/` path; it is not in the current tree and its evidence status is downgraded accordingly. Its mathematical claims and Lean sketches remain `UNCOMPILED_EXTERNAL`; the transcript is not a premise or a host receipt. The label Lift. Forget. Refuse. is not the saying.

## Checks

Live Lean build and import-boundary check (from repo root, toolchain `leanprover/lean4:v4.35.0`):

```text
lake --dir fm/lean build AlephCore aleph-lean-check AlephIR
py -3 fm/lean/Aleph/check_import_boundary.py
```

Historical local-mirror receipt (2026-12-17, prior to the 2026-12-27 migration to `fm/lean/Aleph/Core/`): `lake build AlephCore` (historical path `atlas/ANA-000-ALEPH/lean4/`, retired 2026-12-27) exit 0 at pinned Lean 4.33.0 (12 linter warnings, 11 in `1.5.FaithfulNormalization`, no errors), with 139 `#print axioms` principals depending only on subsets of `propext`, `Classical.choice`, and `Quot.sound` (no `sorryAx`).

Live Rust checks (from repo root, offline cache):

```text
cargo test --manifest-path src/aleph/Cargo.toml --offline
cargo test --manifest-path src/alephir/Cargo.toml --offline
cargo test --manifest-path src/normal_forms/Cargo.toml --offline --test cochain_switching_hodge_tests
```

Historical Python finite checks (prior to 2026-12-27 Rust consolidation): `code/tests/finite_models/test_aleph_finite_models.py` (historical path, retired 2026-12-27; canonical target: `src/aleph/tests/ported_finite_models.rs`) ran 8/8 passing directly, and `code/observation_construction.py` (historical path, retired 2026-12-27; canonical target: `src/aleph/src/observation_construction.rs`) ran 9/9 passing directly.

## Rust & Python mirror scope

- **Source:** the finite definitions and witnesses in [1.0.Core.lean](../../fm/lean/Aleph/Core/1.0.Core.lean) and [1.1.Aleph.lean](../../fm/lean/Aleph/Core/1.1.Aleph.lean), especially `AlephCore.Fence`, `Aleph.Models`, and `Aleph.Finite`.
- **Assumption:** the Rust crate (`src/aleph/`) is an executable finite-model mirror; Lean remains the source of unbounded theorem statements.
- **Intended result:** independently calculate selected finite examples and check them against the replay vectors declared in Lean (`src/aleph/tests/lean_rust_differential.rs` against `aleph-lean-check`).
- **Checks:** `cargo test --manifest-path src/aleph/Cargo.toml --offline` (108/108) and `lake --dir fm/lean build AlephCore aleph-lean-check AlephIR`.
- **Unresolved:** the finite-model tests do not establish general equivalence across unbounded carriers without the Lean proofs.

## Claim hygiene

1. **What it supports.** A host boundary: in a declared class of twelve encodings, each encoding uses a refused item; a fieldless carrier does not select the numeral 1, a report, an irreflexive pair, or a continuation to `Unit`; a type with no constructor has no consequence to offer.
2. **What it does not support.** A reading of AlephCore as a number, a singleton, a totality, a substance, a state, an object, or a unity of parts. A derivation of `Aleph.Mark` from the saying. The carried Lift. Forget. statements as consequences of the saying, or as host checks.
3. **Narrowest defensible claim.** On these terms the saying is not an encoding, and the checked host statements do not produce one.
4. **Not done.** The Rust mirror is not a proof translation, and selected finite replay checks do not establish equivalence for all inputs.

## Recovery and repair

[Part IV](paper.md#part-iv-recovery-construction-and-stable-use) gives the source map and counterexamples. [1.4.Consolidation.lean](../../fm/lean/Aleph/Core/1.4.Consolidation.lean) (migrated from historical `lean4/AlephCore/1.4.Consolidation.lean`, retired 2026-12-27) extends the existing proofs. Run `lake --dir fm/lean build AlephCore aleph-lean-check` for the combined Lean audit and differential binary.

## Symbol Game interface

The partial-rewrite bridge in [1.2.AlephIR.lean](../../fm/lean/Aleph/Core/1.2.AlephIR.lean) (migrated from historical `lean4/AlephCore/1.2.AlephIR.lean`, retired 2026-12-27) specializes IR-3 to explicit absorbing refusal and derives its corresponding IR-1 obstruction. It aligns with `ANA-051-PFP-SYMGAME/lean/GrammarRewriting.lean` (external package reference). SG-AIR-01/02 (`AlephCore.IR.SymbolGame.*`) were replayed at pinned Lean 4.33.0 and 4.35.0 (axiom-free). SG-AIR-03 (`GrammarRewriting.lean`, ANA-051, outside this package) replayed CHECKED at Lean 4.33.0 on 2026-12-18 (182 cases, 0 mismatches; completeness/fuel bound open).

## Closure census (2026-12-18, historical HEAD `c51b680f`; migrated 2026-12-27)

Historical census preserved for provenance: `Future`/`RepairBoundaries`/`NormalFormCountermodels` (canonical targets: `fm/lean/Aleph/Core/{1.5.FaithfulNormalization,3.0.RepairBoundaries,3.1.NormalFormCountermodels}.lean`) contain 344 theorems / 481 declarations (343 theorems / 480 declarations introduced vs base; 94 axiom-free, 114 `Classical.choice`, `sorryAx` 0). Adversarial controls in `3.2.RegressionControls.lean` + `src/aleph/tests/ported_chapter_controls.rs` (consolidated from historical `docs/test_regression_controls.py`). Receipt-vs-authority remains enforced via `AuthorityEffect::None` and `certified_implies_authorized: false`. RREF uniqueness remains conditional on `RREFUniquenessObligation`.
