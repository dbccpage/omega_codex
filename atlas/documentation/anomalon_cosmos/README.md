# Anomalon Cosmos (`atlas/papers/000_anomalon_cosmos/`)

**AuthorityEffect:** None.  
**Status:** Extended Cosmos Spine (`ANA-000-PREGEN` -> `ANA-001-SN` -> `ANA-002-MSSN` -> `ANA-003-GEN` -> `ANA-004-WDP` -> `ANA-005-LGGR` -> `ANA-006-COGOPS`), plus registers [`ANA-007-FIN-OBS-CALC`](../../ANA-007-FIN-OBS-CALC/README.md) and [`ANA-008-PROJ-OBS`](../../ANA-008-PROJ-OBS/README.md) for the finite-obstruction and projection-obstruction bands. Note (2026-12-25): the unified finite foundational nucleus of One, Aleph, Aleph IR, `006_below_above_outside_lean`, and `ANA-004-WDP` now lives canonically at [`atlas/ANA-000-ONE-ALEPH/`](../../ANA-000-ONE-ALEPH/paper.md) (shared Lean ownership in `fm/lean/`); `ANA-004-WDP/` retains downstream Mathlib/analytic companions. The early Cosmos proofs in Aleph and the active Moscow/swarm runtime track under `experiments/anomalon/`.  
**Primary Sources:** [`ANA-003-GEN/`](ANA-003-GEN/README.md) *(8-chapter `GenesisAtlas`)*, [`ANA-004-WDP/`](../../ANA-004-WDP/README.md) *(WDP edition 2.4.5)*, [`ANA-005-LGGR/`](../../ANA-005-LGGR/README.md) *(LGGR Volumes I–IX; original source)*, [`ANA-006-COGOPS/`](../../ANA-006-COGOPS/README.md) *(cognitive operations, institutional warrant & inquiry)*, [`ANA-001-SN/lean4/SnArithmetic.lean`](ANA-001-SN/lean4/SnArithmetic.lean), [Cosmos proofs in Aleph](../../../fm/lean/Aleph/README.md#cosmos-provenance), [`fm/lean/SourceTaxonomy.md`](../../../fm/lean/SourceTaxonomy.md), [`code/rust/ARCHITECTURE.md`](../../../code/rust/ARCHITECTURE.md), [`dag/`](../../../dag/README.md), [`experiments/0_u0_u1_genesis_results/GENESIS.md`](../../../experiments/0_u0_u1_genesis_results/GENESIS.md), and [`experiments/anomalon/README.md`](../../../experiments/anomalon/README.md).

This folder houses the Anomalon Cosmos reconstruction from Pre-Genesis (`<>`) through the Witnessed Difference Programme (`ANA-004-WDP`), the Local Green, Global Red series (`ANA-005-LGGR`), and Cognitive Operations & Institutional Inquiry (`ANA-006-COGOPS`), plus the relocated genesis provenance studies inside their matching level `docs/` folders. All claims and transitions hold strictly **on terms** (`Terms`, `holds_on`, `supplies_terms`) and record what was checked in a typed `Receipt`. Nothing here assigns final standing off the declared terms, and every result keeps four layers separate: **(1) formal distinction**, **(2) structural obstruction**, **(3) operational specification**, and **(4) performed witnessing**.

Reusable mathematics for ANA-000 through ANA-003 is `fm/lean/Aleph`. The papers explain that library. Reading order is not a proof dependency. The alignment register is [`CANONICAL_ALEPH_ALIGNMENT.md`](CANONICAL_ALEPH_ALIGNMENT.md). The mark does not generate a later paper's carriers.

CODA, ANA-100 through ANA-110, develops consequences on separately supplied terms. It does not own a second cosmos beside `fm/lean/Aleph`. The CODA reading map in the alignment register is not a proof dependency. ANA-666 One does not supply those terms.

The [ANA-670 Mark to Computation manuscript](../../ANA-670-MARK-TO-COMPUTATION/README.md) sits here; its 32-node computation DAG and source evidence remain in `007_computation_and_information/000_aleph_to_computation`.

The `ANA-001` arithmetic appendix (§7) studies what a signed prime sum can detect about the zeros of zeta and where the independent cancellation argument stops: [Signed prime sums at modulus one](ANA-001-SN/docs/signed_sum_audit.md).

---

## 1. Core Compressed Answer (`<>` to a Checkable Witness)

Starting from the raw two-byte mark `<>` (`[0x3C, 0x3E]`), **what must parties supply (`Terms`), and what can they derive, before handing over a checkable witness that a difference matters?**

1. **What raw `<>` alone gives:** Exact byte recognition (`receive frame = some .mark` iff `frame = [0x3C, 0x3E]`). It does **not** supply a carrier `X`, two distinct endpoints, an orientation, or an occurrence (`inscription_underdetermines_floor`, `bytes_underdetermine_occurrence`).
2. **What parties must supply (`Terms`):**
   - *Host and orientation (`OWE-01`, `OWE-05`):* A host type theory (`S0`), matched `receiptScope = reportScope`, a carrier `X : Type`, a total readout `report : X → Bool` with `UniqueFibers report`, and—to pass from raw bytes to an occurrence—an external semantic license (`OWE-05`, explicitly `OPEN`).
   - *Difference and retention (`OWE-02`, `OWE-03`):* A difference map `D : X → X → R`, zero predicate `Z : R → Prop`, irreflexivity (`Irrefl`), retention/distinctness/renewal conditions (`U0` -> `U1`), and—for lower bounds—an explicit **(task, allowed reports, comparison class, cost measure)** quadruple.
   - *Cochain, gluing, and authority separation (`GEN-WDP-*`):* Explicit finite 2-complex / covering sieve data (`d1 * d0 = 0`), a declared anchor (`f(0)`), and an external authorization verifier distinct from internal derivation (`Layer8Fda`).
3. **What parties can derive on those `Terms`:**
   - Constructive isomorphism from `Licensed` offers to `beginningBill` (`oneOcc` / `d2`), separating `x = ("<>", Bool, id)` from `y = ("<>", Unit, const false)`.
   - Exact report-factorization criteria (`q` descends through `p` iff `q` is constant on every `p`-fiber), finite pigeonhole and `S(n)` stage bounds (`ANA-001-SN`), grammar/horizon/one-copy bounds (`ANA-002-MSSN`), multi-observer gluing and authorization boundaries (`ANA-003-GEN`), and dual-certified `l^1` cochain / presheaf / source-bound replay checks (`ANA-004-WDP`).
4. **Where each paper explains a concept** (`fm/lean/Aleph` owns the reusable mathematics):
   - Pre-Genesis `<>` <-> `oneOcc` bridge and `(X, D, Z)` ground: [`ANA-000-PREGEN`](ANA-000-PREGEN/paper.md).
   - `S(n)` reporting towers, `LawfulLift`, `HasCapacity`, arithmetic completions (`Tally`, `BalInt`, `SnGauss`, `SnGaussRat`), and `SubsetSchedule`: [`ANA-001-SN`](ANA-001-SN/paper.md).
   - `MSS-N` 101-row specification atlas, Ascent Triad, EBNF alphabets/starts, `MssnObstructionDetector`, finite horizon (`SameReportTree`), and endogenous limits: [`ANA-002-MSSN`](ANA-002-MSSN/paper.md).
   - Recomposed 8-chapter Genesis-to-WDP spine (`GCA-C1`..`GCA-C8`, `255` Lean theorems): [`ANA-003-GEN`](ANA-003-GEN/paper.md).
   - Witnessed Difference Programme (finite cochains, presheaves, observer completion, `Layer8Fda`, `authority_gap`, `authorization_incompleteness`, and source-bound replay): [`ANA-004-WDP`](../../ANA-004-WDP/README.md).
   - Local Green, Global Red (path kernels, gluing, completion-relative obstructions, projection residuals, and observer-fiber minimax error floors): [`ANA-005-LGGR`](../../ANA-005-LGGR/README.md).
   - Cognitive Operations & Limits of Knowing (contextual prediction, institutional warrant, bounded correction, and embedded observers): [`ANA-006-COGOPS`](../../ANA-006-COGOPS/README.md).
   - Finite obstruction calculus (repair and certification of a supplied finite record, kept apart from the action a supplied authority allows). Paper 080 lives in [`ANA-007-FIN-OBS-CALC`](../../ANA-007-FIN-OBS-CALC/README.md); the other manuscripts stay in band 002.
   - Projection obstruction (a supplied map descends through a supplied report exactly when it carries each report fiber into one report fiber). Paper 000 lives in [`ANA-008-PROJ-OBS`](../../ANA-008-PROJ-OBS/README.md); the other manuscripts stay in band 003.
   - Early Cosmos proofs, finite checks and pinned editions: [Cosmos proofs in Aleph](../../../fm/lean/Aleph/README.md#cosmos-provenance).
   - Active runtime/swarm engineering companion track (Moscow 7-component architecture & Woland swarm replay): [`experiments/anomalon/`](../../../experiments/anomalon/README.md).

---

## 2. Resolved Disk Layout & Outline Reconciliation

Level 5 also contains [`ANA-005-SMPLX`](../../ANA-005-SMPLX/README.md), relocated in full from the former band `001_simplex_cosmos`. The original LGGR source is retained; its consolidated manuscript is also deposited as [Volume IX (`ANA-098-LGGR-IX`)](../../ANA-098-LGGR-IX/paper.md).

The prior draft outline stopped at `ANA-004-WDP` (`?` resolved as `ANA-003-GEN`, `tentative` resolved as `ANA-004-WDP`). The extended layout consolidates `ANA-005-LGGR`, `ANA-006-COGOPS`, and level-matched `genesis_results` folders (`u0_eschaton_archive`, `u0_decision_memory`, `authorization_incompleteness`) alongside the five base levels: `ANA-007-COSMOS-LADDER` is already on disk and keeps the bare level id `ANA-007`. [`ANA-007-FIN-OBS-CALC`](../../ANA-007-FIN-OBS-CALC/README.md) holds paper 080 from [`002_finite_obstruction_calculus`](../002_finite_obstruction_calculus/README.md); the other manuscripts in that band stay there. [`ANA-008-PROJ-OBS`](../../ANA-008-PROJ-OBS/README.md) holds paper 000 from [`003_projection_obstruction`](../003_projection_obstruction/README.md); the other manuscripts in that band stay there.

```text
atlas/papers/000_anomalon_cosmos/
├── README.md                    # Master index, canonical reading path, and compressed answer
├── COSMOS_ASSEMBLY.md           # First working assembly route (engine_wdp --bin cosmos_assembly) & Star Map summary
├── CLAIM_LEDGER.md              # Unified Claim ID -> Terms -> Lean 4 -> Rust ledger (M6)
├── ESTATE_INVENTORY.md          # Tracked estate, crate retirement & provenance inventory
├── ANA-000-PREGEN/              # Level 0: Pre-Genesis (<> -> OWE-05 <-> Beginning.lean) + levels/ + education/ (41 files excl. .lake/)
│   ├── paper.md
│   ├── paper_claim_ledger.md
│   ├── paper_change_log.md
│   ├── lean4/                   # PreGenesisOwe05Bridge.lean (Init-only Lean 4.33.0)
│   ├── code/test/
│   ├── docs/                    # pre_genesis_sources_and_listed_history.md (composed primary sources + listed-history note)
│   ├── levels/                  # Original-system encyclopedia (README.md + 01..05, integrating exercises, transcripts & EBNF)
│   ├── grammar/                 # pre_genesis.ebnf + pre_genesis_conformance_cases.json + README.md
│   ├── rewriting/               # rewriting_strategies_pregen_wire.md
│   └── education/               # sources/ (3), chapters 01..05 + README.md (9 files)
├── ANA-001-SN/                  # Level 1: S(n) reports, counting, capacity, arithmetic ladder + education/ (175 files)
│   ├── paper.md
│   ├── paper_claim_ledger.md
│   ├── paper_change_log.md
│   ├── lean4/                   # SnPresentation Lake package (6 modules, Init-only Lean v4.35.0)
│   ├── code/test/
│   ├── docs/                    # ANA-001_Sn.md, ANA-001_Sn_Suite.zip (14 modules, 416 theorems), signed_sum_audit.md
│   └── education/
├── ANA-002-MSSN/                # Level 2: MSS-N atlas (TFQ-0528..0535), horizon & endogenous limits + education/ (353 files)
│   ├── paper.md
│   ├── paper_claim_ledger.md
│   ├── paper_change_log.md
│   ├── lean4/
│   ├── code/test/
│   ├── docs/
│   └── education/
├── ANA-003-GEN/                 # Level 3: Steady-state 8-chapter GenesisAtlas (255 Lean theorems; 387 files excl. cache)
│   ├── README.md
│   ├── paper.md                 # Chapters 1-8 (GCA-C1-01..GCA-C8-06)
│   ├── claim_ledger.md          # 48 canonical claims
│   ├── change_log.md
│   ├── lean4/GenesisAtlas/      # Ch01..Ch08 + Audit_AllAxioms.lean
│   ├── code/                    # verify_lean4_atlas.py, verify_atlas_bindings.py, controls, tests
│   ├── docs/                    # refuted_and_open_register.md, provenance_crosswalk.tsv, u0_decision_memory/ (5 files)
│   └── education/
├── ANA-004-WDP/                 # Level 4: WDP edition 2.4.5 + authorization_incompleteness/ (2,726 files excl. cache)
│   ├── README.md
│   ├── CONTENTS.md
│   ├── witnessed_difference_programme.md
│   ├── witnessed_difference_programme_claim_ledger.md
│   ├── docs/04_roadmap_and_gaps/genesis_bridge_register.md
│   ├── docs/authorization_incompleteness/ # Relocated from experiments/0_u0_u1_genesis_results/ (48 files)
│   ├── lean4/                   # Pinned Lean v4.35.0 + Mathlib 56a005855e (excluded from v4.33.0 Init-only spine build)
│   └── code/
├── ANA-005-SMPLX/               # Simplex Cosmos: normal forms, AutoP, architecture
├── ANA-098-LGGR-IX/             # LGGR Volume IX: distinction, composition, repair
├── ANA-005-LGGR/                # Retained foundational LGGR source; series I–IX
│   └── README.md
├── ANA-006-COGOPS/              # Level 6: Cognitive Warfare & Limits of Knowing library (1,657 files)
│   └── README.md
├── ANA-007-COSMOS-LADDER/       # On-disk ladder; bare level id ANA-007
│   └── README.md
├── ANA-007-FIN-OBS-CALC/        # Register for band 002; manuscripts stay there
│   └── README.md
└── ANA-008-PROJ-OBS/            # Paper 000 lives here; the other band 003 manuscripts stay in place
    ├── README.md
    └── 000_projection_obstruction/
```

### Hard Compression & Lean Rules

1. **Init-Only Core Spine (`v4.33.0` / `v4.35.0`):** `ANA-000-PREGEN/lean4/`, `ANA-001-SN/docs/ANA-001_Sn_Suite.zip`, `ANA-003-GEN/lean4/`, and `fm/lean/AnomalonCosmos/` compile under `leanprover/lean4:v4.33.0` (`-DwarningAsError=true`) with zero `sorry`, zero `Classical.choice`, and zero custom axioms (`propext` and `Quot.sound` only where needed); `ANA-001-SN/lean4/` compiles `Init`-only under `leanprover/lean4:v4.35.0`. `ANA-004-WDP/lean4/` pins `leanprover/lean4:v4.35.0` + Mathlib `56a005855e` and stays isolated from the `Init`-only core spine build.
2. **Rust Crate Boundaries:** Sovereign Rust checks live in [`code/rust/wdp/`](../../../code/rust/wdp/lib.rs) (`engine_wdp`), [`code/rust/core/`](../../../code/rust/core/), `code/rust/genesis_tm/`, and `code/rust/presentation/`. Legacy `code/rust/auth_incompleteness/` and `code/rust/core/omega_codex_kernels/` (retired in PR #1085) are excluded from live bindings.
3. **Downstream Parking Lot:** Continuum completions (`R_Cauchy`, `C`), Hilbert-space QM / Born selection, Regge spin-frame gravity, and analytic zeta/RH routes (including the separate classical analytic appendix in `ANA-001-SN` §7) lie outside `ANA-000..004` core foundations and are not treated as Anomalon Cosmos prerequisites.

---

## 3. Canonical Reading Path (`ANA-000` -> `ANA-006-COGOPS`, then two band registers)

Follow this single indexed reading path from `<>` through `ANA-006-COGOPS`, then the two band registers, paired with the companion lesson path in [`experiments/0_u0_u1_genesis_results/reading_path/`](../../../experiments/0_u0_u1_genesis_results/reading_path/00_who_is_in_scope.md), the unified ledger [`CLAIM_LEDGER.md`](CLAIM_LEDGER.md), and [`ESTATE_INVENTORY.md`](ESTATE_INVENTORY.md):

| Step | Level & Primary Document | Core Focus & First-Need `Terms` | Companion Reading-Path Link | Status |
| --- | --- | --- | --- | --- |
| **1** | [`ANA-000-PREGEN/paper.md`](ANA-000-PREGEN/paper.md) | Raw `<>` (`[0x3C, 0x3E]`) -> `OWE-05` conditional bridge (`frame`, `receiptScope = reportScope`, `X`, `report : X → Bool`, `UniqueFibers`) -> `beginningBill` / `oneOcc` / `d2`; `(X, D, Z)` & `U0` -> `U1`; [levels/](ANA-000-PREGEN/levels/README.md), & [docs/](ANA-000-PREGEN/docs/pre_genesis_sources_and_listed_history.md). | [00 · Who is in scope?](../../../experiments/0_u0_u1_genesis_results/reading_path/00_who_is_in_scope.md) · [01 · One report, two futures](../../../experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md) | `M1_ACTIVE` (`OWE-05` external license `OPEN`; `DK/G3/U1` queued) |
| **2** | [`ANA-001-SN/paper.md`](ANA-001-SN/paper.md) | **`S(n)`** strictly separated from `MSS-N`: `FirstReports`, `Tally` / `BalInt` / `SnGauss` / `SnGaussRat`, `(task, allowed reports, comparison class, cost measure)` triples, `SubsetSchedule` (`2^S - S` bounded to subset-naming family), and `heron_step_residual` (`x = 1/10`). | [02 · Whose answer reached me?](../../../experiments/0_u0_u1_genesis_results/reading_path/02_whose_answer_reached_me.md) (`S(n)` vs `MSS-N` note) | `ACTIVE_RECONSTRUCTED` (`416` theorems in `ANA-001_Sn_Suite.zip` + `6` `Init`-only modules in `lean4/`) |
| **3** | [`ANA-002-MSSN/paper.md`](ANA-002-MSSN/paper.md) | **`MSS-N`** separated from `S(n)`: 101-row atlas (`MSS-0..100`, `MSS-2 != S(2)`), Ascent Triad (`declared != candidate != licensed`), `Gamma38`/`Sigma36` vs semantics (`TFQ-0530..0532`), Rows 1–6 (`TFQ-0533`), `MssnObstructionDetector` circulation (`TFQ-0534`), `l^1` cuts vs `l^2` Hodge (`TFQ-0535`), finite horizon & one-copy disturbance (`Ch04`). | [03 · When two endings agree](../../../experiments/0_u0_u1_genesis_results/reading_path/03_when_two_endings_agree.md) | `ACTIVE_POPULATED` (`TFQ-0514` item-to-glyph `OPEN`) |
| **4** | [`ANA-003-GEN/paper.md`](ANA-003-GEN/paper.md) | Unified 8-chapter `GenesisAtlas` (`GCA-C1`..`GCA-C8`, `255` Lean theorems): Ch. 1–3 active core (`(X, D, Z)`, `G3`, `markedAlpha`/`markedOmega`, `BypassContact`, `S(n)`/`MSS-N`, `docs/u0_decision_memory/`); Ch. 4–8 deferred scope (Horizon, FOC/Gluing, Signed Bell `W <= 2N`, Auth Triad, `WD2` / `WDP` handoff). | [04 · One repair for every completion](../../../experiments/0_u0_u1_genesis_results/reading_path/04_one_repair_for_every_completion.md) · [05 · What survives a loop?](../../../experiments/0_u0_u1_genesis_results/reading_path/05_what_survives_a_loop.md) | `STEADY_STATE` (`13` `.openObligation` frontier items `OPEN`) |
| **5** | [`../../ANA-004-WDP/README.md`](../../ANA-004-WDP/README.md) | WDP ed. 2.4.5 + [`docs/authorization_incompleteness/`](../../ANA-004-WDP/docs/authorization_incompleteness/README.md): `Q^1` / `H^1` linear repair, `presheaf` gluing (`DER-52`), `question_preserving_encoding`, `Layer8Fda` authorization firewall, `authority_gap`, `genesis_report_runtime` replay, and `reconstruction_certificate` limits. | [06 · What the model supplies](../../../experiments/0_u0_u1_genesis_results/reading_path/06_what_the_model_supplies.md) | `ACTIVE_CORE_WDP` (`GEN-WDP-O01..O05` `OPEN`) |
| **6** | [`../../ANA-005-LGGR/README.md`](../../ANA-005-LGGR/README.md) | **LGGR Volumes I–IX:** Boolean evaluator defects (`Delta_E`), local-green/global-red organizational gluing, completion-relative obstructions, projection residuals, and observer-fiber minimax error floors (`hidden_chord_square.md`, `editable_chord_square.md`). | [LGGR Index](../../ANA-005-LGGR/local_green_global_red_monograph_index.md) | `MERGED_SERIES` (`370` files; `lggr_derivations` compiles, joins `cosmos_assembly`, and passes `repo::tests::map_round_trips`, `2 passed; 0 failed`) |
| **7** | [`../../ANA-006-COGOPS/README.md`](../../ANA-006-COGOPS/README.md) | **Cognitive Operations & Limits of Knowing (`010`–`247`):** embedded observers (`EmbeddedLimits.lean`), contextual prediction, institutional warrant (`institutional_darkening/`, `institutional_knowledge_transfer/`), and assertion auditing. | [CogOps Reader Guide](ANA-006-COGOPS/reading_guide.md) | `MERGED_LIBRARY` (`1,657` files; frozen SHA-256 `reading_edition.json` predates current `110_.../paper.md`) |
| **8** | [`../../ANA-007-FIN-OBS-CALC/README.md`](../../ANA-007-FIN-OBS-CALC/README.md) | Finite obstruction calculus. Paper 080, the conditional density lift, lives in this folder. A finite check can settle an evidence question while a supplied authority term leaves the action open. | [Band 002](../002_finite_obstruction_calculus/README.md) | `MOVED` for paper 080; the other band 002 manuscripts remain in place. `ANA-007-COSMOS-LADDER` keeps bare `ANA-007`. |
| **9** | [`../../ANA-008-PROJ-OBS/README.md`](../../ANA-008-PROJ-OBS/README.md) | Projection obstruction. Paper 000, the anchor manuscript, lives in this folder. Descent through a supplied report holds exactly when the supplied map carries each report fiber into one report fiber. | [Band 003](../003_projection_obstruction/README.md) | `MOVED` for paper 000; the other band 003 manuscripts remain in place. |

Cross-estate pointers: [`COSMOS_ASSEMBLY.md`](COSMOS_ASSEMBLY.md) (first working `engine_wdp --bin cosmos_assembly` route & 4-label Star Map summary) · [`CLAIM_LEDGER.md`](CLAIM_LEDGER.md) (unified `Claim ID -> Terms -> Lean 4 -> Rust` map) · [`ESTATE_INVENTORY.md`](ESTATE_INVENTORY.md) (provenance, crate retirement, and copy grouping) · [`dag/derivations/owe_05_occurrence_license/README.md`](../../../dag/derivations/owe_05_occurrence_license/README.md) (`OWE-05` dossier).

---

## 4. Unified Running Discriminating Example `(x, y)` Across All Levels

Every level transports **one two-history pair `(x, y)`** sharing the old report `R(x) = R(y)` while requiring distinct answers `A(x) != A(y)`:

| Level | Realization of `(x, y)` | Shared Old Report `R(x) = R(y)` | Required Split `A(x) != A(y)` | Extra `Terms` Needed to Separate |
| --- | --- | --- | --- | --- |
| **`ANA-000` (`<>`)** | `x = ("<>", Bool, id)` vs `y = ("<>", Unit, const false)` | `receive [0x3C, 0x3E] = some .mark` | `x` models `beginningBill` (`A(x) = true`); `y` has no irreflexive edge (`A(y) = false`) | `receiptScope = reportScope`, carrier `X`, total `report : X → Bool`, `UniqueFibers report` (external supply `OWE-05` open) |
| **`U0` / `U1`** | `liveWired` (`x`) vs `servoWired` (`y`) | Identical original grip/joint report (`false`) | `Answered` holds on `liveWired` (`true`) and fails on `servoWired` (`false`) | Bypass-flag coordinate (`BypassContact.minimum_at_live`), occasion-bound peer/selection fields |
| **`ANA-001` (`S(n)`)** | `{x, y}` embedded into a 1-bit `ReportBoundary` task (`q(x) = q(y) = 0`) | Single-bit report `q(x) = q(y) = 0` | Protected question `A(x) != A(y)` | One separating coordinate (no post-processing of `q` recovers `A`; distinct from `SigmaRepImage` witness smuggling) |
| **`ANA-002` (`MSS-N`)** | Two strings/histories colliding under `raw_glyphs` or `SameReportTree` depth `<= T` | Same depth-`T` observation tree / `MSS-N` syntax check | Opposite depth-`T+1` or semantic XOR answer | Explicit start (`suffix_path` / `label_path`), depth `T+1` query (`strict_horizon_separation`), or non-erasing channel |
| **`ANA-003` (`Genesis`)** | `hist_x` (recorded datum `"a"` preserved) vs `hist_y` (datum forgotten/absent) | Collapsed `Report::Forgotten` (`R(x) = R(y)`) | `ProtectedQuestion::HasDatum("a")` gives `A(x) = true != false = A(y)` | Fact-preserving report column, plus `Ch05` multi-window gluing & `Ch07` anchored authorization (`ReportCollision`) |
| **`ANA-004` (`WDP`)** | Transported `C^0` cochains `x = [0, 0, 0]` (`f_x(t) = 0`) vs `y = [1, 1, 1]` (`f_y(t) = 1`), or `haltedBlank` vs `haltedMarked` (`authorization_incompleteness`) | Unanchored `C^1` differences `R(x) = R(y) = edges([0, 0, 0])`, or control report `stay` | `Task::ValueAtZero` requires `A(x) = 0 != 1 = A(y)` (or blank vs marked tape cell) | `C^0` anchor `f(0)`, 3-window compatibility (`DER-52` / `presheaf`), `Layer8Fda` external verifier, and `authority_gap` + `genesis_report_runtime` / `tfqm_auth_incompleteness` replay |
| **`ANA-005` (`LGGR`)** | Local-green chords/paths passing local edge/desk checks vs obstructed global circuit (`hidden_chord_square`) | Identical local green checks and equal scalar repair cost | Distinct global repairs required (`e01` vs `e32`; nonzero `Delta_E` / minimax floor) | Separating chord/path coordinate, explicit completion target, and `DualWitnessCertificate` |
| **`ANA-006` (`COGOPS`)** | `blind_source` / `institutional_darkening` pairs (`live` vs `trusted_misreport`, capable vs erased review desk) | Identical public score/count report or summary table | Opposite warrant or external correction status | Bound execution receipt matching target snapshot, independent lineage root, and probe oracle session |
| **`ANA-007-FIN-OBS-CALC`** | Evidence settled by a finite check, action still open (`160` authority firewall) | The finite record answers the evidence question | The action is not licensed by that answer | A separate authority term. This row points at band 002; it does not move the manuscripts. |
| **`ANA-008-PROJ-OBS`** | Two carrier points in one report fiber whose images do not share a report | `p(x) = p(y)` | `p(T x)` differs from `p(T y)` | The map `T` is supplied. A section-selected map is not descent. Paper 000 lives in this folder. |

### Active Runtime & Swarm Companion Track (`experiments/anomalon/`)

The active runtime/swarm engineering companion track lives outside this static paper tree in [`experiments/anomalon/README.md`](../../../experiments/anomalon/README.md) (`880` files), organizing the Moscow 7-component decomposition (`cog_ops`, `eis`, `operads`, `operating_system`, `pciv`, `pfp`, `woland`) alongside [`experiments/anomalon/swarm/`](../../../experiments/anomalon/swarm/README.md). In direct test execution during this merge:

- `experiments/anomalon/tests` (`7 passed`) and `cog_ops/tests` (`6 passed`) passed (`exit = 0`).
- `experiments/anomalon/swarm/code/replay.py` exited `0` (`authority_effect: "None"`, `target_cards_through_length_five: 63`).
- `eis`, `operating_system`, `pciv`, `woland`, `operads`, and `pfp` unit checks mostly passed while `test_wave1_*` manifest-count tests reported `1` failure each due to the prior removal of `code/rust/anomalon/crates_rs/` and active working-tree deltas in `code/rust/protocol/pfp_operads/` (`174` vs `170`) and `experiments/pfp/` (`2349` vs `2273` raw files); exact per-suite counts are recorded in [`ESTATE_INVENTORY.md`](ESTATE_INVENTORY.md).

---

## 5. Disposition of Earlier Results (`Preserved`, `Qualified`, `Refuted`, `Open`)

| Result / Item | Status | Notes |
| --- | --- | --- |
| **`OWE-05` (`PG-R-GAP-DIAMOND-TO-ROOT`)** | `OPEN` (conditional bridge `PRESERVED`) | `PreGenesisOwe05Bridge` derives `beginningBill` / `oneOcc` from supplied `Licensed` terms; external license supplying `(X, report, UniqueFibers)` from raw `<>` remains `OPEN`. |
| **`DER-04` (`MirrorNonIdentification`)** | `QUALIFIED` | As noted in [`GENESIS.md`](../../../experiments/0_u0_u1_genesis_results/GENESIS.md) and [`der_04`](../../../dag/derivations/01_pregenesis/der_04_n11_mirror_non_identification.md), compares two supplied models (one referent on `Unit` vs two on `Bool`) sharing the accessible table; does not construct an external participant's observation. |
| **`TFQ-0520` (Postnikov `S(n)` tower)** | `REFUTED` | `postnikov_preserves_pi0_refutes_sn_tower` (`snPi0 0 = 0 != 1 = snPi0 1`). |
| **`MSS-2 = S(2)` & `SnCarrier` formula** | `REFUTED` | `mss2_ne_s2_base`, `table_ne_base_stage_zero`, `no_alphabet_matches_stages_one_two` (`ANA-002-MSSN`, `ANA-003-GEN`). |
| **`SubsetSchedule` (`2^S - S`)** | `QUALIFIED` | Strictly scoped to the declared subset-naming family (`TowerPolicies.lean`); fails for arbitrary schedules and unrestricted self-counting repertoires (`{0, 1, 3}`). |
| **`heron_step_residual`** | `QUALIFIED` | Exact algebraic identity `(H(x))^2 - 2 = (x^2 - 2)^2 / (4 x^2)` only; `x = 1/10` increases residual from `199/100` to `39601/400` (`ANA-001-SN`). |
| **`markedAlpha` / `markedOmega` (`Ch02`)** | `QUALIFIED` | Renamed from `U0`/`U1` in `Ch02_FibersAndU1.lean` (`markedAlpha_markedOmega_datum_swap_iso`); two marked alternatives of `R2L`, not foundational `U_0 -> U_1`. |
| **`reconstruction_certificate.rs`** | `PRESERVED` | Preserves acceptance of indefinite nondegenerate symmetric forms (e.g., `diag(1, -1)`) while rejecting singular or asymmetric matrices. |
| **`Layer8Fda` & `GEN-WDP-O01..O05`** | `OPEN` | `Layer8Fda::evaluate_with_grant` refuses unverified external grants (`EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`); `GEN-WDP-O01..O05`, `OWE-350`, `OWE-4264`, `TFQ-0330`, `R7`/`IMG-10` stay `OPEN`. |

---

## 6. Per-Level Paper Template (`ANA-NNN/paper.md`)

Every active level paper under `atlas/papers/000_anomalon_cosmos/` adheres to:

1. Five-field claim headers (`Statement`, `Holds On (Terms)`, `Extends / Discharges`, `Counterexamples / Excluded Scope`, `Proof and Receipt Pointers` + `countermodel:` / `obstructs:`).
2. Five-step transition entries **(1) old report, (2) failed demand, (3) counterexample exposing failure, (4) proposed change (`Terms` stated at first need), (5) argument that the change works**.
3. Explicit **(task, allowed reports, comparison class, cost measure)** on every minimum or lower bound, plus Claim Hygiene (no unhedged hype verbs; `Terms` instead of informal assumption/axiom phrasing).

---

## 7. Claim-Hygiene Summary

1. **What it supports:** One reconciled directory layout and indexed reading path across `ANA-000-PREGEN`, `ANA-001-SN`, `ANA-002-MSSN`, `ANA-003-GEN`, `ANA-004-WDP`, `ANA-005-LGGR`, `ANA-006-COGOPS`, the on-disk `ANA-007-COSMOS-LADDER`, and the band registers `ANA-007-FIN-OBS-CALC` and `ANA-008-PROJ-OBS` (with level-matched genesis provenance folders and a companion index to `experiments/anomalon/`), carrying the running pair `(x, y)` and recording preserved, qualified, refuted, and open statuses across levels.
2. **What it does not support:** Discharging `OWE-05`'s external occurrence license, bridging `TFQ-0514` item cost `(2, 1)` to glyph counts, authorizing external grants in `Layer8Fda`, treating historical `reading_edition.json` hashes or `lggr_derivations` (`selectors.rs:2` compile failure) as green, or treating Moscow Wave 1 manifest-count failures as passing.
3. **Narrowest defensible claim:** Serves as the `AuthorityEffect: None` canonical reading index and structural map for `ANA-000`..`ANA-006-COGOPS`, the on-disk `ANA-007-COSMOS-LADDER`, and the registers `ANA-007-FIN-OBS-CALC` and `ANA-008-PROJ-OBS`. Paper 080 has moved into `ANA-007-FIN-OBS-CALC`. Paper 000 has moved into `ANA-008-PROJ-OBS`. The other band 002 and band 003 manuscripts stay where they are. `experiments/anomalon/` stays the separate runtime/swarm companion track.
4. **Next test needed:** Verify all updated relative Markdown links resolve on disk, re-run `ANA-003-GEN` tests/bindings plus scoped Cargo checks (`tfqm_auth_incompleteness`, `codex_check_common`, `inquiry-boundary`, `checks_g08`, `checks_g09`, `checks_g06`), and separately track repairs for `code/rust/lggr/selectors.rs` and Moscow Wave 1 manifest drift.
