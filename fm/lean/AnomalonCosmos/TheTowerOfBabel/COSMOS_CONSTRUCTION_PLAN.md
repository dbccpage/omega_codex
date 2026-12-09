# Anomalon Cosmos Construction Plan, Star Map & Retired Intake Provenance

**AuthorityEffect:** None. **GenesisEffect:** None.  
**Lean Hub:** [CosmosAssemblyGate.lean](../TheLibraryOfBabel/CosmosAssemblyGate.lean) · [GenesisDiscoveries.lean](../TheLibraryOfBabel/GenesisDiscoveries.lean) · [aleph_001.lean](../TheLibraryOfBabel/aleph_001.lean) · [DistinctionKernel.lean](../TheLibraryOfBabel/DistinctionKernel.lean) · [RsabreakTower.lean](../TheLibraryOfBabel/RsabreakTower.lean)  
**Tower Inventory:** [fm_lean_cosmos_inventory.yaml](fm_lean_cosmos_inventory.yaml)  
**Rust Assembly Driver:** [COSMOS_ASSEMBLY.md](../../../../atlas/papers/000_anomalon_cosmos/COSMOS_ASSEMBLY.md) · [cosmos_assembly.rs](../../../../code/rust/wdp/bin/cosmos_assembly.rs)

This document consolidates the architecture, Star Map ontology, terminology crosswalk, kept vs. resolved contradictions, ordered construction and deduplication queues, and pinned pre-deletion custody provenance from the retired `experiments/grok_cosmos_intake/` intake package (pinned baseline commit `8719c7fdefbd94d23939c9a26d1910395d2e36c8`). Model outputs and navigation links never discharge open obligations or mint authority (`AuthorityEffect: None`).

---

## §1. Integrated Star Map Ontology & Core Assembly Route

### Scales, Link Kinds & Four-Label Discipline

The Star Map (`41` nodes, `42` links at the `8719c7fdef` snapshot) classifies cosmos artifacts without conflating citation with derivation (`citation_is_derivation: false` on every link):

- **Six Scales (`CosmosAssemblyGate.StarScale`):** `galactic` (cosmos paper tree, derivation DAG, `fm/lean/AnomalonCosmos` spine, `engine_wdp` crate, `experiments/anomalon` companion swarm, intake workers), `constellation` (`ANA-000-PREGEN`..`ANA-006-COGOPS`, 7 codex rungs, taxonomy summary), `system` (running pair `(x, y)`, `DdcOp` alphabet, `F2` agent contract, `Layer8Fda`, MUB runner, twin primitive crates, `cosmos_assembly` joins), `stellar` (`OWE-05`, `TFQ-0520`, `MSS-2 = S(2)` refutation, `DER-52`, `GEN-WDP-O01..O05`, ledger scope), `molecular` (`UniqueFibers` supplied terms, `d1 ∘ d0 = 0`, active `E/R/I/M/T`), and `quark` (mark bytes `[0x3C, 0x3E]`, non-`F2` refusal, baseline pin discrepancy `0f84e121`, count split `4,802` DAG nodes vs. `3,401` spine assignments).
- **Ten Star Map Link Kinds (`CosmosAssemblyGate.StarLinkKind`):** `derivation`, `supplied_terms`, `formalization`, `implementation`, `checking`, `transport`, `composition`, `counterexample`, `historical_provenance`, and `proposed_connection` (with `status` in `{existing, proposed}`).
- **Four Assembly Link Labels (`CosmosAssemblyGate.AssemblyLinkLabel`):** `mathematical derivation`, `implementation`, `source reference`, and `open bridge` (enforced via `CosmosAssemblyGate.wellFormedLink` and `cosmosAssemblyStarLinks_wellFormed`). Calling multiple owners from one Rust binary is an `implementation` join, never a mathematical derivation between their domains.

### Four-Layer Separation & `OWE-05` One-Way Barrier

All Cosmos modules keep four layers pairwise distinct (`CosmosAssemblyGate.cosmosLayer_pairwise_distinct`):

1. **Formal distinction** (`ANA-000`..`ANA-003`, `TheLibraryOfBabel`)
2. **Structural obstruction** (`Collision`, `SheafGluingObstruction`, `MssnObstructionDetector`, `LGGR`)
3. **Operational specification** (`agent_contract.rs`, `DdcTapeParser`, `CosmosAssemblyGate.evaluateDdcPacket`)
4. **Performed witnessing** (source-bound replay with explicit `Terms`; guarded by `operationalGate_never_closes_owe05` so operational success never discharges `OWE-05`)

### End-to-End Assembly Route (`engine_wdp --bin cosmos_assembly` ↔ Lean Hub)

The shortest live route carries the shared-report / split-answer running pair `(x, y)` from `[0x3C, 0x3E]` through `S(n)` (kept strictly distinct from `MSS-N`), anchored `C^0 -> C^1` cochains, 3-window sheaf gluing, `Layer8Fda`, and deterministic `cosmos_assembly` execution (`stdout` SHA-256 `E4F7DA489A3B2F50CB04703A05B209EB7568EDAD41BB6A2B9A63747C217CBFAC`), paired with Core Lean `v4.33.0` (`Init`-only) verification in [aleph_001.lean](../TheLibraryOfBabel/aleph_001.lean) and [CosmosAssemblyGate.lean](../TheLibraryOfBabel/CosmosAssemblyGate.lean):

- `Foundation`: `edges_x = [0, 0, 0]` (`anchor_x = 0`, `Ok(true)`), `edges_y = [0, 0, 0]` (`anchor_y = 1`, `Ok(false)`).
- `Report collision & replay`: `Decision::Collision` for `(hist_x, hist_y)` under report `forgotten` across `now` and `regen-wrapper` (`repair_steps = 1`).
- `Obstruction`: `SheafGluingObstruction` at `x0` (`value_i = 0`, `value_j = 1`, `is_compatible = false`).
- `DDC / CODA / Prime / Layer8`: tape letter `T`, `initial_phi1 = 1/10`, `AuthorityEffect::None`; `F2` packet (`E,I,M,T`) accepted while letter `C` is refused; `Layer8Fda` returns `RouteClosedResidual` (`token = None`) without grant and `RouteRefused` (`EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`) with grant; Prime returns `DIAGNOSTIC_ONLY`, `laws_passed = false`.
- `LGGR / Institution / Finite QM / Swarm`: `lggr_derivations::finite_cases::composition_case` returns `singles = [true, true]`, `global = false`, `evaluator_defect = -1`; `Institution::sig_eq(0,0) = true`, `sig_eq(0,1) = false`; `FiniteQmContractV1` matches smoke fixture SHA-256 (no `MUB(6)` classification minted); `swarm_kernel` accepts `E` (`AuthorityEffect::None`) and refuses `Z`.

---

## §2. Terminology Crosswalk & Registration Boundaries

- **Canonical `Terms` Vocabulary:** `Terms`, `holds_on`, and `supplies_terms` remain canonical across prose and Lean interfaces. The historical quoted phrase `"before admission and demand"` is preserved verbatim as a non-rename check (never treated as a synonym for `Terms`, `holds_on`, `supplies_terms`, or `OWE-05`).
- **Four Distinct Demand / License Records (`CosmosAssemblyGate.DemandRecordKind`):**
  1. `OWE-05` (`pg_r_gap_diamond_to_root_terms`, rung `R1`): external semantic license supplying `(X, report, UniqueFibers)` from raw `<>`.
  2. `ANA-000` failed demand (`ANA-000-PREGEN/paper.md`): transition-table field distinguishing endpoints and inhabiting `beginningBill` when explicit `Terms` are supplied.
  3. `B10` step demand (`FIRST_50_STEPS.md:217, 266`, `DER-92 require`, no tag): step-level demand paired with external schedule/tie selection (`OWE-07`/`OWE-13`).
  4. `OWE-21` stake demand (`dag/derivations/witnessed_difference/README.md`, discharged by `DER-14851`): downstream stake record.
  - `PGW-ADMISSION-BEFORE-DISTINCTION` (`ANA-003-GEN/education/foundations/this_repo.md:60`) concerns `<a>` vs. `<ab>` and remains distinct from all four records above.
- **Four-Condition Difference Vocabulary (`VOCAB-FOUR`, `CosmosAssemblyGate` §5):** `NoSameness` (`¬ Z (D x y)`), `Sameness` (`Z (D x y)`), `Nothingness` (`(∃ x, offer x) ∧ ∀ x y, offer x → offer y → Z (D x y)`), and host `Identity` (`x = y`). `ZeroRelation` (`R → Prop`) does not erase points or readouts, and `sameness_does_not_entail_eq` gives an explicit `Bool` countermodel.
- **Explicit Build Registration (Cargo & Lake):**
  - `code/rust/wdp/Cargo.toml` sets `autobins = false`, `autoexamples = false`, `autotests = false` (`lib.rs` library root, `8` explicit `[[bin]]` targets, `4` explicit `[[test]]` targets, plus `cosmos_assembly` registered explicitly). Presence of a file under `tests/` or `bin/` is never evidence that Cargo builds or runs it.
  - There is no Lake package named `AnomalonCosmos`. Instead, [fm/lean/lakefile.toml](../../lakefile.toml) declares package `Eschaton` (with default targets `CosmosCheckpoint`, `SpineReplays`, `U1Foundations`, `GenesisFoundations`, `GenesisPrototype`, `U1ContactChecks`, `LegacyU1Imports`) hosting `[[lean_lib]] name = "AnomalonCosmos"` (`srcDir = "AnomalonCosmos"`), and repo-root [lakefile.toml](../../../../lakefile.toml) mirrors `AnomalonCosmos` inside package `omega_codex`.
- **Twin Nominal Primitive Crates:** Both `omega_ooutwire_primitives` (`code/rust/core/ooutwire_primitives/`) and `engine_wire_primitives` (`code/rust/core/wire_primitives/`) stay live because their `Event` types are nominally distinct (`WireCrateId.omegaOoutwire ≠ WireCrateId.engineWire`; `convertOoutwireEventIfBound` refuses implicit coercion).

---

## §3. Contradictions Kept vs. Reconciled

| Topic | Reconciled Status | Remaining Split / Open Record |
| --- | --- | --- |
| **Ledger scope (`ANA-004` vs. `ANA-005..006`)** | Reconciled in [CLAIM_LEDGER.md](../../../../atlas/papers/000_anomalon_cosmos/CLAIM_LEDGER.md) §4 (`AC-05-01`..`AC-06-03`) without modifying §1's `<> -> ANA-004-WDP` table. | §1 header still preserves `ANA-000 -> ANA-004` scope and `0f84e121` commit pin for historical trace continuity. |
| **DAG vs. Spine node counts** | Reconciled in `CLAIM_LEDGER.md` §5: `4,802` canonical DAG nodes (`11,231` edges), `3,401` `codex_spine.json` assignments (`0` orphans, leaving `1,401` unsorted: `1,303 DERIVED`, `98 OWED`), vs. `4,790` in historical `codex_spine.md` (`12` later nodes). | Theorem-level review of the `1,401` unassigned nodes remains an extension (`E1`/`E5`). |
| **`diag(1, -1)` vs. Witt `[[0, 1], [1, 0]]`** | Reconciled by `reconstruction_certificate_guard` (`4 passed`): Toeplitz indefinite Witt `[[0, 1], [1, 0]]` is accepted while literal non-Toeplitz `diag(1, -1)` is refused (`NotIsometric`). | Recorded alongside historical `ANA-004-WDP/README.md` notes. |
| **`lggr_derivations` crate & `ANA-005` prose** | `code/rust/lggr/repo.rs` fixed (`LGGR_ARCHIVE = LGGR_COSMOS_ARCHIVE = atlas/papers/000_anomalon_cosmos/ANA-005-LGGR`, `lggr_derivations --lib`: `2 passed`). | `ANA-005-LGGR/README.md` retains legacy `omega_epk` path label and unaveraged `I–VII` / `six` / `I–VIII` volume-count prose split. |
| **DDC 8-letter alphabet vs. `F2` contract** | Live verifier (`agent_contract.rs`) accepts `{E, R, I, M, T}` on `F2`, routes carrier-changing ops to `OracleNeeded`, refuses non-`F2` rings (mechanized in `CosmosAssemblyGate`). | `{C, Lambda, D}` activation laws and non-`F2` rings stay inactive (`E2`/`E3`/`E4`). |
| **`SwarmClaimLedgerContract` & `SelfUpdateAdoptionGate`** | Both registered in `fm/lean/lakefile.toml` & root `lakefile.toml`, verified (`48` public theorems, `{propext, Quot.sound}` only, `0` `Classical.choice`, `0` `sorry`). | Joining `experiments/anomalon` runtime into `ANA-006-COGOPS` remains a `proposed_connection`. |
| **MUB `run_swarm.py` vs. intake provider mix** | Both kept separate: `run_swarm.py` seats stay `astra`, `fugu`, `groq`, `deepseek`, `sonnet_router`, `sonnet`, `kimi`, `nemotron` (no Gemini/`fugu-max`/free-OpenRouter mixed in). | Intake model receipts stay provenance only (`E6`) and never modify MUB runner config. |
| **Refuted & Open frontier baselines** | `TFQ-0520` (`snPi0 0 = 0 ≠ 1 = snPi0 1`) and `MSS-2 = S(2)` stay `REFUTED`. | `OWE-05`, `Layer8Fda` external grant, and `GEN-WDP-O01..O05` remain `OPEN`. |

---

## §4. Unified Construction & Deduplication Queue

### Completed Foundations (Ready for Downstream Consumers)

- `diag(1, -1)` vs. Witt guard (`reconstruction_certificate_guard`), `CLAIM_LEDGER.md` §§4–5 extension + `4,802`/`3,401`/`4,790` reconciliation, `code/rust/lggr/repo.rs` fix, and `SwarmClaimLedgerContract` / `SelfUpdateAdoptionGate` Lean builds.
- `TheLibraryOfBabel` Core Lean `v4.33.0` Spine: [DistinctionKernel.lean](../TheLibraryOfBabel/DistinctionKernel.lean), [RsabreakTower.lean](../TheLibraryOfBabel/RsabreakTower.lean), [CosmosAssemblyGate.lean](../TheLibraryOfBabel/CosmosAssemblyGate.lean), and deduplicated hub [aleph_001.lean](../TheLibraryOfBabel/aleph_001.lean) (Deduplication **Wave 1** completed over `TheAleph.aleph`).
- First working deterministic assembly driver `engine_wdp --bin cosmos_assembly` (`AuthorityEffect: None`, stopping cleanly at `Decision::Collision`, `Layer8Fda`, and `OWE-05=OPEN`).

### Active Stop Conditions (Never Bypass)

- Stop on `OWE-05` (`external license` for `(X, report, UniqueFibers)` from raw `<>` remains `OPEN`).
- Stop on `Layer8Fda` / `PrimeDescentCoordinator` with `AuthorityEffect = None`, `token = None`, and `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE` until a verified external grant verifier exists; never close `GEN-WDP-O01..O05` via flags.
- Preserve `Terms`, `holds_on`, `supplies_terms`, and the unrenamed `"before admission and demand"` reference; never conflate `S(n)` with `MSS-N`.
- Preserve `fm/lean/SourceTaxonomy.tsv`, `fm/lean/Math/MUB/source_map.tsv`, `dag/lean4_fm_placement.tsv`, `dag/derivation_layout.tsv`, and `fm/lean/_licenses/source_notices.tsv` custody rows during any cleanup wave.

### Active Next Construction & Cleanup Queue

1. **Lean Cosmos Deduplication Wave 2 (Unpinned/Unregistered `AnomalonCosmos`):** Replace or retire unregistered clones listed in [fm_lean_cosmos_inventory.yaml](fm_lean_cosmos_inventory.yaml) (`Beginning` vs. `WitnessedDifference/Beginning`, `RungRegimes`/`WdpBatch9`, `RungSuccession`/`WdpBatch11`, `WdpBatch10`/`ComplexDimensionAndRungSymmetry`, `U1` vs. `U1/19L57G1` duplicates, `38` forwarding stubs) after verifying root/fm Lake targets and Rust callers.
2. **Lean Archive Deduplication Wave 3 (Unpinned `Archive` -> Ledger-Coordinated Cleanup):** Remove unpinned `Archive/` duplicates first, then coordinate ledger updates before retiring any `SourceTaxonomy.tsv`/`source_map.tsv`-bound `preserve_historical` rows (`235+` overlapping pairs).
3. **`ANA-005` Volume Prose & `selectors.rs` Repair Track:** Resolve the volume-count prose split (`I–VII` / `six` / `I–VIII`) and legacy `omega_epk` reference inside `ANA-005-LGGR`.
4. **Open Extension Queue (`E1`–`E6` Deferred Beyond Assembly):**
   - `E1` / `E5`: Incremental theorem-reviewed audit of the `1,401` unassigned DAG nodes and open evidence-intake slots for `OWE-05`, `Layer8Fda`, and `GEN-WDP-O01..O05`.
   - `E2` / `E3` / `E4`: Per-letter activation specifications (`C`, `Lambda`, `D`), non-`F2` ring verifiers, and typed `OracleNeeded` request/response validators (each behind `AuthorityEffect: None` checks).
   - `E6`: Optional swarm provenance capture without overriding `run_swarm.py`'s snapshot roster.

---

## §5. Retired `experiments/grok_cosmos_intake/` Provenance Digest

Per user request, `experiments/grok_cosmos_intake/` (`21` files in this worktree) has been integrated here and into [CosmosAssemblyGate.lean](../TheLibraryOfBabel/CosmosAssemblyGate.lean), and deleted from disk in this worktree after verification.

- **Pinned Git Revision:** `8719c7fdefbd94d23939c9a26d1910395d2e36c8`
- **Tracked Path Counts Across the 4 Surveyed Roots (`18,261` total / `17,047` distinct Git blobs / `1,214` duplicate paths in `722` groups / `11,747` substantive blobs):**
  - `atlas/papers/000_anomalon_cosmos`: `5,720` paths (`ESTATE_INVENTORY.md` earlier baseline at `0f84e121`: `3,617` base, `5,720` post-merge)
  - `dag/derivations`: `11,416` paths (`0f84e121`: `11,412`)
  - `fm/lean/AnomalonCosmos`: `706` paths (`0f84e121`: `698`)
  - `code/rust/wdp`: `419` paths (`0f84e121`: `416`)
- **Semantic Review Coverage Snapshot:** `11` fully reviewed, `33` partially reviewed, `118` inaccessible binary/PDF rows, `18,099` not yet interpreted. Continuation pointer: `atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/docs/pre_genesis_sources_and_listed_history.md`.
- **SHA-256 Digests of Retired Top-Level Documents:**
  - `GROK_COSMOS_HANDOFF.md` (body excluding Content identities): `c21ce65b9e9733bd6dfa4c8eb912f9a2c56580e366ff312c5f372f7dda8ee629`
  - `STAR_MAP.md`: `5918c0e2ae2b8bf71ac33e75a71da0c698d704babb0655523dd4c9185b575096`
  - `STAR_MAP.json`: `453ad2966db4f7d7077c6a7945b0c5a7b574be4cec3285ed4772c065029d355c`
  - `CORPUS_REVIEW.jsonl`: `586b61bb766e292309a3b901753a2235bae4104f83b3d2f9084d428575a31277`
  - `CLAIM_AND_INTERFACE_INDEX.jsonl`: `26b17323cdc4866ad1a6d429841797993a038f533db1929d44e8c954c517882d`
  - `CONSTRUCTION_QUEUE.md`: `bd6079c33785cccb3cb69a4851fcc21839965166954b0cbbd8edfbefe43d785f`
- **Provider & Swarm Intake Receipt Summary (Evidence Only, Not DAG Nodes):**
  - Swarm workers `w1-gemini` (`gemini-3.5-flash-lite`, HTTP 200, id `uM4Xa8jXMtOfytMP6NSVgAI`), `w2-hydrogen` (`gemini-4-hydrogen`, HTTP 200, id `qcsXa9OEEfn8wbUP1dmlOA`), `w3-nvidia-nemotron` (`nvidia/nemotron-3-ultra-550b-a55b`, HTTP 200, id `chatcmpl-cfcd714a-8d64-4e6c-b501-d1afc802fc39`), `w4-openrouter-nemotron-free` (`nvidia/nemotron-3-ultra-550b-a55b:free`, HTTP 200, id `gen-1796721577-HPFi9oIWlTHfp3dooeUW`), `w5-fugu-max` (`fugu-max`, HTTP 200, id `resp-71554125fbd7`), `w6-fugu-ultra-v2` (`fugu-ultra-v2.0`, HTTP 200, id `resp-b57f73c05d0f`), plus local readers `w7-lean-rust-reader` and `w8-interface-reader`.
  - Assembly build checks (`receipts/build/summary.json`, bound to `cosmos_assembly` stdout SHA-256 `E4F7DA489A3B2F50CB04703A05B209EB7568EDAD41BB6A2B9A63747C217CBFAC`): Gemini (`gemini-3.5-flash-lite`, HTTP 200, id `t9kXa6L4CNru5NoPs6LQ4Qc`), OpenRouter free (`nvidia/nemotron-3-ultra-550b-a55b:free`, HTTP 200, cost `0`, id `gen-1796725203-A36sEE5y0edeDba2ukaM`), Fugu Max (`fugu-max`, HTTP 200, id `resp-2fd0f8f13f5f`), and Fugu Ultra (`fugu-ultra-v2.0`, `http_status: 0`, empty `response_id`, `32768`/`16384`/`4096` read timeouts left incomplete with no fabricated output).

### §5B. Retired Vendored `code/rust/anomalon/omega_engine/evidence/` & Canonical `PricedObservation` Integration

- **Useful mathematical core retained without copying:** The Core Lean `v4.33.0` (`Init`-only) module [PricedObservation.lean](../../Math/InformationTheory/PricedObservation.lean) (`1,610` lines, `SHA-256 5be31df843a1369d9d6b57c0c8615df596b68393743c4700d835c0d406d54d1d`, `DER-340` / `GEN-WDP-47`) was registered directly in [fm/lean/lakefile.toml](../../lakefile.toml#L102-L105) (`[[lean_lib]] name = "PricedObservation"`, `srcDir = "Math/InformationTheory"`) and bridged into [aleph_001.lean](../TheLibraryOfBabel/aleph_001.lean) (`section PricedObservationBridge` and `AlephZero.unified_cosmos_full_bundle`) via `unresolved_iff_aleph_collision`, `sufficient_suite_resolves_all_collisions`, `badPair_blocks_suite_strategy_and_decoder`, and `priced_observation_adaptive_vs_fixed_witness` (`fourState` `4 < 7`, `fano` `3`, `submittedInfeasible` `∞`).
- **Redundant vendored folder deleted (`8` files in active worktree):** `code/rust/anomalon/omega_engine/evidence/` held a byte-identical clone (`priced_observation_lean/PricedObservation.lean`), path-superseded copies of `observation_cost_pilot.obl04_record.json` and `statement_digests.codex.json`, and standalone wrapper files (`Obl04Eval.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `priced_observation.lean_pin.json`) with zero live callers. Per user instruction, all `8` files were deleted after integration, while canonical [fm/lean/Math/InformationTheory/PricedObservation.lean](../../Math/InformationTheory/PricedObservation.lean) and [DER-340 evidence](../../../../dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md) remain intact.

### §5C. Experimental Genesis Discoveries Integration (Stages `01`–`08` & Reading Path Ch. `00`–`06`)

- **Core Lean `v4.33.0` (`Init`-only) module added and registered:** [GenesisDiscoveries.lean](../TheLibraryOfBabel/GenesisDiscoveries.lean) (`TheLibraryOfBabel.GenesisDiscoveries` in [fm/lean/lakefile.toml](../../lakefile.toml#L682-L686)) mechanizes the new experimental discoveries from [01_08_genesis_results_condensed.md](../../../../experiments/0_u0_u1_genesis_results/01_08_genesis_results_condensed.md) and [reading_path/check_slices.py](../../../../experiments/0_u0_u1_genesis_results/reading_path/check_slices.py) without duplicating `PreGenesis`, `CosmosLadder`, `SN`, `DistinctionKernel`, or `CosmosAssemblyGate`:
  - **Stage `01` & Ch. `00`:** exhaustive `16`-relation `Bool × Bool → Bool` census selecting the three irreflexive inhabited relations, singleton impossibility, scope-coverage `false`-fiber collision (`1 ≠ 2`), `owe05_woland_run` nine-bit uplift refusal (`4` pass, `5` fail, `[C, I, R, I, M]`), and exact `2×`-scaled WIR constant-decoder lower bound (`Phi1 = 1/1`) plus dual witness `y = (1, -1)`.
  - **Stage `02` (`DER-08`, `DER-16419`, `TFQ-0385`, `RT-09`):** `R2L` fresh-target exhaustion vs. unseparated `(0, 1)`, `TFQ-0385` `ruleAll` erasure collision, and `RT-09` 3-element re-collapse (`classCount` constant `2 -> 2`).
  - **Stage `03` & Ch. `01` (`DER-07`, `TFQ-0514`, `RT-01`):** single-glyph `Fin 3 → Fin 2` collision vs. `Fin 3` (`2` fresh glyph types), complete-word `0` fresh glyph separation vs. boundary-erasure collision, and `RT-01` zero-weight cost-`0` separation.
  - **Stage `04` (`DER-11`, `TFQ-0519`):** keep-ID stance summary collision (`cardLiv0Tom1` vs. `cardTom0Liv1`) blocking withdrawal decoders and off-image `NON_DESCENT` extension underdetermination.
  - **Stage `05` & Ch. `02` (`BypassContact` & `PartnerOrbitCoverage`):** five-term `BypassTermsAll` soundness (`bypass_quiet_sound`), `liveHist` vs. `servoHist` collision, single-term removal `LooksLive` controls (`unaccountedPathHist`, `replayHist`, `tappedHist`, `earlierStrokeHist`, `cueStrokeHist`), `idleHist`, `livePlusBypassMotorHist`, and `partnerStep` orbit containment.
  - **Stages `06`–`08` (`decision_memory`, `07_mub-leaf` `b2312`, `DER-9304`):** `16`-history census (`13` `verified`, `4` write, `36` write-opposite pairs), execution gate & `missing_ack` controls; exact `b2312` `16`-leaf table (`23` `CLASSIFIED`, `maskFiberConstant mask = mask.2.2.1`, `(0000, 0010)` collision, `(0010, 0011)` multiplicity collision `4 ≠ 1`, `cellContained` control); and `DER-9304` concrete swap involution while keeping open obligations explicit.
  - **Ch. `03`–`06` (`check_slices.py` Tests 2–6):** 3-axis gluing table (`edge`, `triangle`, `square`, `selfLink`), `C^0` anchor split (`[0, 0, 0]` vs. `[1, 1, 1]`), 3-team pairwise overlap resolved by `1` tag bit, `64`-case sign-frame loop holonomy, priced negative-triangle repairs (`(1, 2, 3) ↦ edge 1`, `(3, 2, 1) ↦ edge 3`), quadratic Hamiltonian velocity split `(0, 0)` vs. `(0, -4)` (`4×`), regular tetrahedron dihedral cosine `1/3` + Chebyshev multiples, and `WdpExternalSupplyObligation` stop boundary.
- **Preserved experiment sources:** Because Lean `v4.33.0` compiled cleanly, [01_08_genesis_results_condensed.md](../../../../experiments/0_u0_u1_genesis_results/01_08_genesis_results_condensed.md) and `experiments/0_u0_u1_genesis_results/reading_path/` remain intact in place with zero files moved or deleted.
- **Bridged into hub:** Imported in [aleph_001.lean](../TheLibraryOfBabel/aleph_001.lean) via `section GenesisDiscoveriesBridge` and folded into `AlephZero.unified_cosmos_full_bundle`.

---

## §6. Claim Hygiene Summary

1. **What it supports:** Preserves the Star Map ontology, four-layer separation, `OWE-05` one-way operational barrier, DDC `F2` capability gate, Layer 8 / Prime authority conservation, `VOCAB-FOUR` non-identity countermodel, twin-crate boundary, kept contradictions, ordered construction/dedup queues, pre-deletion `8719c7fd` intake provenance, canonical `PricedObservation` (`DER-340` / `GEN-WDP-47`) integration, and experimental Genesis Stages `01`–`08` / Reading Path Ch. `00`–`06` finite controls inside versioned Lean (`CosmosAssemblyGate.lean` + `GenesisDiscoveries.lean` + `PricedObservation` + `aleph_001.lean`) and planning docs (`COSMOS_CONSTRUCTION_PLAN.md`, `COSMOS_ASSEMBLY.md`, `fm_lean_cosmos_inventory.yaml`).
2. **What it does not support:** Does not discharge `OWE-05`, authorize external grants (`Layer8Fda`, `GEN-WDP-O01..O05`), close open `DER-9304` or `ANA-005+` obligations, extend `agent_contract.rs` to `{C, Lambda, D}` or non-`F2` rings, execute the remaining `18,099` unread corpus rows, or delete the separate main-repo copies of `experiments/grok_cosmos_intake` and `code/rust/anomalon/omega_engine/evidence` outside this worktree.
3. **Narrowest defensible claim:** Provides an `AuthorityEffect: None` Lean gate, `PricedObservation` bridge, and `GenesisDiscoveries` module alongside a consolidated planning/provenance index covering the retired `experiments/grok_cosmos_intake/` snapshot, redundant `code/rust/anomalon/omega_engine/evidence/` vendored copy, and preserved `experiments/0_u0_u1_genesis_results/` documentation.
4. **Next test needed:** Run `verify_step5.py --allow-dirty` across all five `TheLibraryOfBabel` modules with `-DwarningAsError=true`, run `check_slices.py -v`, verify zero broken relative Markdown links in `COSMOS_CONSTRUCTION_PLAN.md` and `COSMOS_ASSEMBLY.md`, and re-validate `fm_lean_cosmos_inventory.yaml` with `yaml.CSafeLoader`.
