# ANA-666 — Unified change log

**AuthorityEffect: None (`certified_implies_authorized: false`).**

The historical change streams are grouped by component; their original dates and sources are preserved.

2026-12-27 — ANA-004-WDP final consolidation (Phase 1 + Phase 2):

- **Phase 1 (PR #1749, merged):** `experiments/wd2_standalone/` (11 files, blob-identical at the pinned commit `7b4c95f8` and at the move base) moved byte-identical into `atlas/ANA-004-WDP/docs/03_deletion_and_archive/source_archive/wd2_standalone/`, the Quadrant 3 home ANA-004's own documents specify, plus one new evidence-edition `README.md` there. WD2 Lean census: the standalone `FiniteDistinction.lean` is a declaration-level subset of canonical `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean`; Python tests 3/3 and the standalone Lean edition elaborates under `leanprover/lean4:v4.35.0`.
- **Intervening restructuring (Jeremy, `8faf768637` "consol-atlas-10"):** the ANA-004 tree was flattened on `main` — 86 byte-identical renames collapsing the `docs/` quadrant folders into `docs/` and `lean4/WitnessedDifference/` into `lean4/` — and two README/index files were deleted deliberately. Phase 2 preserves that restructuring and does not resurrect the deleted files.
- **Phase 2:** the whole resulting `atlas/ANA-004-WDP/` tree (128 files) moved byte-identical into `atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/`; `atlas/ANA-004-WDP/` retired as a folder, no forwarding stub left. Custody recorded in `paper.md` (closing consolidation section), `paper_claim_ledger.md` (final consolidation correspondence), `migration_ledger.md` §5, `consolidation_ledger.md`, and the full accounting record `docs/ana004_wdp_consolidation_2026_12_27.md`. No claim ID renumbered, no claim status changed, canonical `fm/lean` ownership unchanged. Fences: dated Mathlib `lean4/` edition archived unbuilt; reference scripts' base state recorded, not repaired; depth-escaping relative links in the moved tree recorded with their prefix mapping, not edited.

2026-12-27 — Milestones 1–4 Consolidation, Native Rust Ports, `fm/lean` Migration, & Staging Directory Elimination:

- **M1 (`src/alephir` `F1`–`F4`, `src/aleph` `A1`–`A2`):** Partitioned `src/alephir` into `domain/` (`expr`, `ir_keys`, `inventory`, `component_boundary`), `application/` (`dag_ops`, `corpus_ops`, `inventory_ops`), and `infrastructure/` (`jsonl`, `sqlite_ffi`, `store`, `tree_scanner`), isolating raw `libsqlite3-sys` FFI behind `#![deny(unsafe_code)]`, removing `.expect`/`.unwrap` panics, and separating pure graph logic from `git ls-tree`. Added structured `AlephError` and fail-closed `wire.rs` result serialization in `src/aleph` (`5/5` `wire_error_tests`).
- **M2 (`src/alephir` R2 ports):** Ported `generalize` (`domain/generalize.rs`, `application/generalize_op.rs`), `detect` (`domain/detect.rs`, `application/detect_op.rs`), and `compress` (`domain/compress.rs`, `application/compress_op.rs`) with `omega_engine/alephir/aleph_ir/infrastructure/engine_client.py` wrappers and differential parity suite `test_r2_rust_parity.py`.
- **M3 (`fm/lean/Aleph/Core/` + `src/aleph` + `src/alephir` + YAML reference maps):**
  - Migrated all viable `AlephCore` modules (`0.1`–`0.10`, `1.0`–`1.9`, `2.0`–`2.3`, `3.0`–`3.2`, `4.0`, `5.4`–`5.5`, `6.0`–`6.1`, `7.0`–`7.4`, `8.1`, `AlephCheckMain.lean`, `Core.lean`) to `fm/lean/Aleph/Core/` and wired `AlephCore` + `aleph-lean-check` into `fm/lean/lakefile.toml` (`lake --dir fm/lean build AlephCore aleph-lean-check AlephIR` exit `0`, `122` jobs on `leanprover/lean4:v4.35.0`, zero Mathlib, `check_import_boundary.py` exit `0`).
  - Extracted viable non-duplicate axiom-free declarations from `Historical/MinusOneToToe.lean` lines `1–2233` into `fm/lean/Aleph/Core/HistoricalMinusOne.lean` (`HIST-M1-VIABLE`) and recorded lines `2234–5544` as `HISTORICAL_UNCOMPILABLE` (`L2234 unknown namespace _root_.Historical.MinusOneToTOE.One`, `L2466 Unknown identifier FiberConstant`, `L2472 KernelO`, `L2473 Factors`).
  - Retired the 3 forwarding shims (`3.3.IrLedgerCore`, `3.4.IrLedgerCounterexamples`, `9.0.PhysicsAscent`), rewriting importers directly to `Aleph.IrLedgerCore`, `Aleph.IrLedgerCounterexamples`, and `Aleph.PhysicsAscent`.
  - Consolidated `code/` (historical directory, retired 2026-12-27) into `src/aleph` (`108/108` tests across `exact_rational`, `stage024`, `exact_linear_algebra`, `cochain_obstruction`, `finite_algebra`, `quantum_state_transfer`, `simplicial_gauge_gravity`, `chapter_controls`, `grammar_codec`, `observation_construction`, `sn_kernel`, `genesis_controls`, `sheaf_hott_regge_controls`, `finite_models`), `src/alephir/tests/distinctions_parity.rs` (`58/58` `src/alephir` tests), and canonical SNF in `src/normal_forms/src/cochain/hodge_zfnf.rs` (`5/5` tests).
  - Populated `paper_rust_reference_map.yaml` (`116` claims) and `paper_lean_reference_map.yaml` (`238` claims).
- **M4 (Elimination & doc consolidation):**
  - Preserved audit facts from historical `lean4/CLAIMS_AUDIT.md` (`CA-01`..`CA-15`, retired 2026-12-27) and historical `lean4/RENAME_LEDGER.md` (`209`-decl rename `000`–`030` -> `0.2`–`0.10`, retired 2026-12-27), recorded retirement of `code/gen/demos__demo_01..04.py`, `code/gen/omega_codex_eschaton__{audit_coverage,generate_handout}.py`, `code/gen/tests/test_audit_coverage.py`, and `code/{verify_atlas_bindings,verify_chunk0_custody,verify_lean4_atlas}.py` + `code/tests/test_atlas_bindings.py`, and deleted `atlas/ANA-000-ALEPH/lean4/` and `atlas/ANA-000-ALEPH/code/` from disk.
  - Updated `paper_rust_reference_map.yaml`, `paper_lean_reference_map.yaml`, 6 source doc-comment headers (`src/aleph`, `src/alephir`, `fm/lean/Aleph`), and `atlas/ANA-000-ALEPH/` documentation.

2026-12-25 — Added Anhypostatic Calculus `v002.md` and `v003.md` and integrated Rounds 1–4 review (branch `consolidate/foundational-mathematics`):

- Tracked `experiments/006_below_above_outside_lean/anhypostatic_calculus/{v002.md,v003.md}` alongside `{v000.md,v001.md}` and updated `experiments/006_below_above_outside_lean/README.md` and `atlas/ANA-000-ALEPH/migration_ledger.md` (38 files accounted for; 4 retained).
- Updated `paper.md` §17 and §19, `foundational_dag.md`, and `paper_claim_ledger.md` Part XII (`ANHYP-02`) with the Rounds 1–4 verdict table, the four separated research targets (`AC-0`..`AC-3`, non-linear), the parser/representation commitments imported by `v003.md`'s Symbol Game experiment, and the finite alignment obstruction ($B_{\min} = \lceil \log_2(n!) \rceil$ bits for $n!$ bijective alignments).
- Updated `operads_and_antibodies.md` with the crosswalk mapping `AC-AB01`–`AC-AB10` onto `FAB-01`–`FAB-16` plus one distinct procedural control `FAB-17` (*Foundational regression*). No Lean files edited; `AuthorityEffect: None`.

2026-12-25 — Foundational mathematics consolidation (branch `consolidate/foundational-mathematics`, base `268bd07f6a`):

- **Shared `fm/lean/` repairs:** Migrated 7 zero-Mathlib WDP Lean modules from `atlas/ANA-004-WDP/lean4/` into `fm/lean/Math/WitnessedDifference/` (`FiniteStateEffectReadout`, `DistinctImageCompletion`, `QuantumImports`, `CARResponseWitness`, `TrotterCharPoly`, `WdpSyntax`, `WdpParser`), repairing Lean `v4.35.0` proofs in `FiniteStateEffectReadout` (zero `sorry`, zero `Classical.choice`) and fixing the live broken import in `FiniteProcessComposition`. Retired `fm/lean/AlephIR/{FiniteLiftObstruction,MarkedPartition}.lean` and removed their roots from `fm/lean/lakefile.toml` per `B1_B3_HYGIENE_CENSUS.md`.
- **`ANA-000-ALEPH/lean4/` repairs:** Fixed broken `Eschaton` path (`../../../../../fm/lean` → `../../../fm/lean`) in `lakefile.toml` and `lake-manifest.json`. Removed custody breach `code/muse_ir_005_oracle.py` (tombstoned sealed answer key SHA-256 `c39da5e6...0907f8`). Deleted 7 verified 100%-duplicated Lean files (`5.6`, `7.5`, `5.0`–`5.3`, `1.10`) after exact decl-name diffs; rewired `7.1.GenesisCapacityAndHorizon.lean` directly to `Aleph.«0.1.5.5.0.LiftSchedules»`. Conservatively retained `4.0.ConstructiveSynthesis.lean` (146 unmapped decls), `5.4.SnSyntaxDescent.lean` (12 unmapped decls), and `Historical/MinusOneToToe.lean` (177 unmapped decls).
- **Four new consolidated Lean modules:** Added `AlephCore/{000_FoundationalEquivalences,010_TwoRulesObstructionAlgebra,020_LiftForgetAndOperadBoundaries,030_HostCommitmentsAndBoundary}.lean` and wired 69 new `#print axioms` checks plus `DefectCoupling` and `PhysicsAscent` into `AlephCore.lean`. Build: `lake build AlephCore` under `leanprover/lean4:v4.35.0` exit `0` (106 jobs, zero `sorryAx`, zero `Classical.choice` across all 69 new theorems).
- **Canonical docs:** Created `foundational_dag.md`, `migration_ledger.md`, `operads_and_antibodies.md`; updated `paper.md`, `paper_claim_ledger.md` (fixed duplicate `## Part VI`, added Part XII), `README.md`, and `consolidation_ledger.md`.
- **RED/BLUE adversarial review (pre-deletion):**
  - *RED findings:* `0` Lean hygiene hits (`sorry`/`admit`/`axiom`/`opaque`/`unsafe`/`native_decide`/`Mathlib`) across all 12 new/migrated Lean files; `3` pre-existing stale filename links in `README.md` (`Core.lean`, `Consolidation.lean`, `AlephIR.lean`); `3` phrasing hits (`proves` / `universal` in negative disclaimers); `0` live code/build/CI callers of planned deletions (only historical JSON snapshots in `dag/derivations/`).
  - *BLUE dispositions:* Repaired all 3 `README.md` links to `1.0.Core.lean`, `1.4.Consolidation.lean`, `1.2.AlephIR.lean`; tightened phrasing in `paper.md` §7 and `operads_and_antibodies.md`; verified zero broken links across all new canonical docs; confirmed Phase 5 deletion safety.
- **Source retirement (post-RED/BLUE verification):** Retired 34 verified migrated/redundant files in `experiments/006_below_above_outside_lean/` (retaining `anhypostatic_calculus/{v000,v001}.md` + pointer `README.md`) and verified redundant files in `atlas/ANA-004-WDP/` (retaining `README.md`, `paper.md`, `paper_change_log.md`, `paper_claim_ledger.md`, `docs/{01,02,04}`, top-level `docs/`, and the 12 Mathlib-backed `.lean` companions).

2026-12-25 — Research nuggets RN-001–RN-010 integrated into ANA-000
(base main `60b87d577abdc9937ac31da1b70d9c9ff7d839a3`; PR #1638, the
AlephIR rename, was still open at integration time — this entry and the
paper/ledger Part XI sections are new separate sections touching
disjoint text, and the intended merge order is #1638 first):

Integrated `paper.md` closing section "Research nuggets RN-001–RN-010:
integration and disposition (2026-12-25)", `paper_claim_ledger.md`
Part XI claim rows, and one new Lean file
`fm/lean/AlephIR/KernelCongruence.lean` (namespace
`AlephIR.KernelCongruence`; 37 declarations: 23 theorems, 14
definitions/structures; added as a root of the `AlephIR` library in
`fm/lean/lakefile.toml`). All ten RN rows were removed from
`experiments/research_nuggets.md`; RN-011–RN-030 and that file's
witness sections are unchanged. No status label from the nuggets table
was carried over without an owner or a proof.

Disposition ledger (verdict → owner / new claim → evidence):

| RN | Verdict | Owner / claim | Evidence |
| --- | --- | --- | --- |
| RN-001 | OWNED | `ALEPH-C03`; `Aleph.Obstruction.O`, `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` | The nugget is the owner's definition verbatim (single demand function). Nothing added. |
| RN-002 | INTEGRATED-AS-DISTINCTION | `RN-002` | Paper Part XI §RN-002; boundary witness `agree_not_injective`. No wiring formalism claimed. |
| RN-003 | OWNED in corrected form (label downgraded) | `bytes_underdetermine_occurrence`; obligation `OWE-05` | The unrestricted sentence is a distinction; the formalized receipt is the named theorem's scope, and inscription-alone determination is recorded *not established* under OWE-05. |
| RN-004 | CORRECTED-AND-INTEGRATED | `RN-004a`, `RN-004b`, `RN-004c` | `ThetaFam`, `thetaFam_equivalence`, `thetaFam_antitone`, `thetaFam_context_antitone`, `thetaFam_preserves`, `CtxOf`, `thetaFam_congr`, `thetaFam_largest` (axiom-free); refutation of the unspecified/all-functions reading: `thetaFam_univ_collapse` (axiom-free). Single-observation coarsest quotient remains owned by `AIR-C02` / `DA-01`, cross-referenced. |
| RN-005 | INTEGRATED-AS-PROVED (elementary) | `RN-005` | `thetaFam_union` (axiom-free), common-codomain form; refinement corollary `thetaFam_antitone`. |
| RN-006 | INTEGRATED-AS-PROVED (finite witness) | `RN-006` | `repF_repG_same_kernel`, `repF_attains_one`, `repG_never_one`, `repF_repG_range_ne`, `repG_additive`, `repF_not_additive` (⊆ `{propext}`). |
| RN-007 | INTEGRATED-AS-DISTINCTION | `RN-007` | Paper Part XI §RN-007. No complexity claim made. |
| RN-008 | INTEGRATED-AS-PROVED (verified finite witness built here; claimed witness not located in the estate) | `RN-008` | `agree_not_injective`, `agree_attains`, `composable_injective`, `composable_pair_injective`, `composable_no_unit` (⊆ `{propext, Quot.sound}`). Joint minimum 2 classes vs composable 4 distinguished joint inputs on `Bool × Bool`. |
| RN-009 | INTEGRATED-AS-DISTINCTION | `RN-009` | Paper Part XI §RN-009; finite mechanism is the RN-008 witness. |
| RN-010 | REFUTED-DELETED as stated; corrected conditional integrated | `RN-010`, `RN-010-C` | Countermodel `no_complete_lift_in_countermodel`, `unit_not_bij_bool` (axiom-free); corrected conditional `bij_of_common_target` (axiom-free). "Isomorphic" was undefined in the nugget; read as explicit bijection (`Bij`). |

Verification on the exact integrating tree: standalone
`lean -DwarningAsError=true fm/lean/AlephIR/KernelCongruence.lean`
exit 0 under Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`);
`lake build AlephIR` success (8 jobs) with the new root;
`#print axioms` audit covers all 37 declarations of the new file
exactly once — footprints empty or ⊆ `{propext, Quot.sound}`, no
`sorryAx`, no `Classical.choice`; the file has no imports, no
`sorry`/`admit`/`axiom`, and no Mathlib dependency. No claim status
outside Part XI was changed; `AuthorityEffect: None`.

2026-12-19: Integrated `papers/{pregen,sn,mssn,gen}.md`, `papers/{pregen,sn,mssn,gen}_claim_ledger.md`, and `papers/{pregen,sn,mssn,gen}_change_log.md` as Parts VI–IX of `paper.md`, `paper_claim_ledger.md`, and `paper_change_log.md`, shifting imported headings by +2 levels (outside code fences), repointing verified post-consolidation links to `lean4/AlephCore/`, `code/`, `docs/`, and in-document Part anchors, and downgrading retired/absent historical paths to plain-text provenance notes and retired `papers/` per author instruction after integration. No claim status promoted; `AuthorityEffect: None`.

2026-12-16: Consolidated the three manuscripts, ledgers and change logs, and added the explicit partial-rewrite observation boundary.

2026-12-17 — Completion pass (Slice C, PR #1509): evidence-custody repairs
against main `a66b2e00` — LaterDemand repointed to its `AlephCore/Core.lean` owner,
`experiments/alephir` pinned as historical at PR #1499 head `5434b4cd`,
GrammarRewriting link corrected, observation evidence repointed to
`docs/observation_construction.py`, Rust `code/one` and retired `docs/`
records downgraded to historical receipts, README exit-0 claim downgraded
(combined build unverified; SG-AIR is 4.35.0-only evidence against the
4.33.0 pin). Decoding uniqueness qualified (realized-image determination;
off-image freedom codomain-dependent; subsingleton counterexample; five
decoding levels). Audit results integrated into the paper spine
(witnessed distinction → demand → kernel → stable future → normalization →
separating → admitted reconstruction → lift/refusal), with reachability
collapse beside lift/forget and maximal-vs-greatest beside normal-form
existence. No claim promoted; `AuthorityEffect: None`.

2026-12-17 — Integrated the six standalone Lean sources by reusing existing proofs, restoring missing results and extending the finite replay. Added [Part IV](paper.md#part-iv-recovery-construction-and-stable-use) and pinned the experimental provenance before retiring the source directory. The combined Lean 4.33.0 build remains unverified.

## Part I: Core Boundary

Historical source: `paper_change_log.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

### ANA-000-CORE Change Log

**AuthorityEffect:** None.

| Date | Change | Author / Source |
| --- | --- | --- |
| `2026-12-13` | Created `ANA-000-CORE` directory, `README.md`, and `one_rule_fugu_ultra_v2.md` from `fugu-ultra-v2.0` (`llm_call.py`) output. | Antigravity / `fugu-ultra-v2.0` |
| `2026-12-13` | Added historical `code/`, `code/tests/`, `docs/`, `lean4/` subdirectories (retired 2026-12-27). | Antigravity |
| `2026-12-13` | Added `paper.md`, `paper_claim_ledger.md`, and `paper_change_log.md`. | Antigravity |
| `2026-12-13` | Preserved that manuscript at `docs/prior_lift_forget_manuscript.md`. Replaced `paper.md` with the reading of the saying under the refusals. Added `lean4/AlephCore.lean` and `code/one`. Ledger rows `CORE-SAY-01` through `CORE-GRM-09` record the host checks. Rows `CORE-C01` through `CORE-C05` stay historical. | working manuscript |
| `2026-12-13` | Sent `docs/fugu_one_guide_prompt.md` to `fugu-ultra-v2.0`. Verbatim reply is `docs/fugu_one_guide_reply.md` (`finish=stop`, 10869 chars). Not adopted into `paper.md`. | working manuscript |
| `2026-12-13` | Removed the unadopted guide pair `docs/fugu_one_guide_prompt.md` and `docs/fugu_one_guide_reply.md`. | working manuscript |
| `2026-12-13` | Copied every theorem-shaped declaration, lemma-shaped declaration, and prose theorem heading from `docs/prior_lift_forget_manuscript.md` and `docs/one_rule_fugu_ultra_v2.md` into `paper.md` section Carried external statements, status `UNCOMPILED_EXTERNAL`. 52 Lean names, all declared with the keyword `theorem`. No declaration used the keyword `lemma`. Zorn's Lemma and Lambek's lemma are citations. Ledger and README retargeted. The two source notes were then removed. | working manuscript |
| `2026-12-13` | RGB pass 1, Red. The sixty-second list stated the sketches in the indicative. Patched: each shape is attributed, citations are not counted as derivations, and CORE-EXT-00's countermodel excludes the citation rows. Terminal before the patch: `RGB: REJECT UNTIL PATCHED`. | working manuscript |
| `2026-12-13` | RGB pass 2, Green. Added one classical sentence for the seven shapes, defined `Fact` and `Ker` in words, and split the finite separations so the section has one object. The lettered sentences are the same seven shapes with hypotheses, not an eighth claim. Terminal before the patch: `RGB: REJECT UNTIL PATCHED`. | working manuscript |
| `2026-12-13` | RGB pass 3, Blue. Removed the doubled opener. Corrected the quotient direction: a finer invariant relation induces a unique map into the stable quotient, not the other way. Ledger pointers for CORE-C01 and CORE-C02 no longer sit inside the mathematics as a second voice. Not a public post. After the three patches the working manuscript is held: `RGB: HOLD`. The external sketches have no Lean export, and the gate does not post. | working manuscript |
| `2026-12-13` | Sent `docs/fugu_one_residue_prompt.md` to `fugu-ultra-v2.0` (`--max-tokens 32768`, `--allow-paid`). Verbatim reply `docs/fugu_one_residue_reply.md` (`finish=stop`, 656 characters). Each of S, D, I, A, G, Q, N is `EMPTY` / `NO`. The common remainder is `EMPTY`. Recorded as `CORE-EXT-RES`, status `MODEL_REPLY`. Not adopted as a host theorem. | working manuscript |
| `2026-12-13` | Copied from `_ow/one_ring_to_rule_them_all.md` the prompt's obstruction list, the review's three formulations, the open problems, the Muse failure table, the four-way physical split, and the five evidence conditions. Recorded as `CORE-EXT-RING`. Sharpened Sentence I with `Rvac`: `Bool`, equality, `Good` true of both. The 52 Lean names were already indexed. The review's empty-Gemini sentence was not copied. The source file was then removed. | working manuscript |

| `2026-12-14` | `v0.0.0.6`. The carried-section prose in `paper.md` now points at the ledger index. The host checks CORE-SAY-01 through CORE-GRM-09 are unchanged. The index is not deleted. No host theorem was added. | working manuscript |
| `2026-12-14` | `v0.0.0.7`. Sentence D keeps the collision obstruction, the section-sufficiency direction, and the effective-epimorphism biconditional as separate carried formulations. None is identified with `induced_iff_factors`. No host theorem was added. | working manuscript |
| `2026-12-15` | `v0.0.0.8`. Relocated the full original `_ow/one_ring_to_rule_them_all.md` transcript to `docs/one_ring_to_rule_them_all.md` without changing its Git blob (`2771226359b478b04dde948fd21dc12a8d2578f6`). The source was present again at the integration base; its old path is removed in the same commit. CORE-EXT-RING, the README and the ledger now point to the preserved transcript. No host theorem added; no new build receipt; `AuthorityEffect: None`. | manuscript consolidation |
| `2026-12-15` | `v0.0.0.9`. Added `CORE-EXT-LATER` immediately after `CORE-EXT-RING`. On a supplied finite code, every binary demand factors through realized codes exactly when the code is injective. Elaborated historical `lean4/LaterDemand.lean` (canonical target: `fm/lean/Aleph/Core/1.0.Core.lean`) under Lean 4.33.0 with axioms `propext` and `Quot.sound`. The twelve-reading census and `code/one` are unchanged. The visible-bit counts \((1,0,0,1)\) and \((2,0,0,2)\) differ as values and share a numerical kernel. Not a consequence of the saying. The republication gate was not run. | Jeremy H. Carroll / Grok |

## Part II: Aleph

Historical source: `paper_aleph_change_log.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

### ANA-668-ALEPH Change Log

**AuthorityEffect:** None.

| Date | Change | Author / Source |
| --- | --- | --- |
| `2026-12-13` | Initialized `ANA-668-ALEPH` layout (historical `code/`, `code/tests/`, `docs/`, `lean4/`, `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`). | Antigravity |
| `2026-12-13` | Moved the on-disk contents of `_ow/aleph` into `docs/`. Began `paper.md` at `v0.0.0.2` from a source reading of `fm/lean/Aleph` at `42607a7a8c6c53acd568642aa23d3c509e53c6df`: address tree, filename census, and twelve claims (`ALEPH-C01`–`ALEPH-C12`). No `lake build`. | Jeremy H. Carroll / Grok |
| `2026-12-14` | `v0.0.0.3` at parent `a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831`. Regenerated the address tree and `aleph_dag.json`. Stated the definitional, propositional, and separating descent relations. Added `ALEPH-C13`. Did not run `lake build`. | Jeremy H. Carroll / Grok |
| `2026-12-14` | `v0.0.0.4`. Moved the two named statements into `TransformationDescent` and `CyclePeriod` and deleted `DescentRelation.lean`. Corrected the `Factors` boundary, the `Stable` conjunction, the census against the parent node list, and the family pass. Item 14.3 stays incomplete. The DAG content gate exits 1 while Mathlib and unresolved imports remain. Did not run `lake build`. | Jeremy H. Carroll / Grok |
| `2026-12-14` | `v0.0.0.5`. `factors_empty_report_empty_demand` is the case where a total decoder exists. The separation is `fiberConstant_not_factors_empty_demand`. `adequate_iff_quotient` stays an endomorphism of `Image p`. The FiberWidth boundary is unchanged. | Jeremy H. Carroll / Grok |
| `2026-12-15` | Ordered Fugu/OpenRouter debate retained at `docs/debate_20261215/`. Three usable model replies converged on the finite report/refusal boundary; provider failures remain explicit. Added and focused-checked `no_total_source_decoder_of_collision`, a source-recovery obstruction for equal reports of distinct points. No Ruliad, all-observer, or all-horizons claim was promoted. | Codex / Fugu and OpenRouter model replies |
| `2026-12-15` | Corrected the debate synthesis: “One” is treated as internal ultimate compression, not absence of meaning, a container, or a view from nowhere. The source-recovery theorem remains a local report obstruction and is not a refutation of internal compression. | Jeremy H. Carroll correction |
| `2026-12-15` | Added the host-ceiling statement: Lean formalizes selected shadows and constraints, not Aleph or One themselves. Host theorem success is not capture or completion of the source principle. | Jeremy H. Carroll correction |
| `2026-12-15` | `v0.0.0.6`. Added `ALEPH-C14`: observational equivalence agrees with equality of constructive closures exactly when the closure of every finite family is the set of tests recoverable from it. Recorded the \(\mathbb N_0^3\) witness for \(U\), \(V\), and \(\{110,101\}\), and the capped decision procedure for \(S(A)\). The finite regression reports \(128\) families, \(16384\) ordered comparisons per readout, and box counts \(55,125,35\). No new declaration in `fm/lean/Aleph`. `factors_iff_recoverable_and_nonempty_of_nonempty_report` was not restated. No characteristic-wide canonicality dichotomy. The republication gate was not run. | Jeremy H. Carroll / Grok |

## Part III: Aleph IR

Historical source: `paper_aleph_ir_change_log.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

### ANA-667-ALEPH-IR Change Log

**AuthorityEffect:** None.  
**Disposition:** SLICE 0.

| Date | Change | Author / Source |
| --- | --- | --- |
| `2026-12-13` | Initialized `ANA-667-ALEPH-IR` layout (historical `code/`, `code/tests/`, `docs/`, `lean4/`, `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`). | Antigravity |
| `2026-12-13` | Replaced `paper.md` from `_ow/paper.md` (*When must Aleph remember a distinction? — Aleph IR research plan and decisions B1–B6*) and moved 8 supporting files (`ideas.md`, `ideas_prompts.md`, `ideas_review_plan.md`, `ir_0.md`, `ir_1.md`, `ir_2.md`, `MUSE-IR-005.md`, `MUSE_IR_005_oracle.py`) from `_ow/ir/` into `docs/`. | Antigravity |
| `2026-12-13` | Aligned `paper_claim_ledger.md` (`AIR-C01`–`AIR-C06`) and `paper_change_log.md` to the moved `paper.md` and `docs/` contents. | Antigravity |
| `2026-12-13` | Slice 0: five-path component boundary in historical `lean4/ComponentBoundary.lean` (canonical target: `fm/lean/Aleph/Core/1.3.ComponentBoundary.lean`), `omega_engine/alephir/aleph_ir/component_boundary.py`, and `src/aleph/ir`. `canon_module` is unchanged. The sealed answer key `docs/MUSE_IR_005_oracle.py` stays out of the commit. | Jeremy, via this session |
| `2026-12-13` | Consolidated the five notes into `docs/aleph_ir_notes.md` (historical; not in current tree). The former paths are sections: `ir_0.md` (historical IR notes section; not in current tree), `ir_1.md` (historical IR notes section; not in current tree), `ir_2.md` (historical IR notes section; not in current tree), `ideas.md` (historical IR notes section; not in current tree), `MUSE-IR-005.md` (historical IR notes section; not in current tree). | Jeremy, via this session |
| `2026-12-15` | Recorded the repaired-parser source inventory at `079cb43ad88` as `AIR-C07` and `AIR-C08`. Aleph: 920 files, 536 complete certificates. bignum-main: 42 files, 16 complete certificates. External `import all`: 218 lines in 127 files, text parse only. No elaboration and no External union rebuild. | this session |
| `2026-12-15` | Elaborated the two size-2 pairs with Lean 4.33.0 (`d8b18978322de05a8f3dba51ef03cf5461676c17`) as `AIR-C09`. Four files, exit 0, `.olean` files outside the repository. `finite_nested_attains_infCriterion` and four bignum theorems depend on `propext`, `Classical.choice`, and `Quot.sound`. No `lake` build, no detect, no verify, no External union rebuild. | this session |
| `2026-12-17` | Differential audit vs nine attachments: DIFFERENTIAL_AUDIT.md ledger, historical `lean4/AlephCore/DifferentialAudit/` three standalone verified modules (canonical targets: `fm/lean/Aleph/Core/{1.5.FaithfulNormalization,3.0.RepairBoundaries,3.1.NormalFormCountermodels}.lean`), paper section + DA-01..DA-10 ledger rows. PR #1499 already merged, patch not re-applied. AuthorityEffect/GenesisEffect: None. | Arlo |
| `2026-12-17` | Final integration: DifferentialAudit modules re-owned on `One.Core`/`One.Aleph`/`AlephCore.Future`/`AlephCore.LocalCuts` (no parallel owners where importable; fm/lean transports statement-level), imported by historical `lean4/AlephCore.lean` (canonical target: `fm/lean/Aleph/Core.lean`) with 17 added axiom principals. Local-mirror receipt at pinned 4.33.0: `lake build AlephCore` exit 0 (16 jobs, 11 FutureKernel linter warnings), `lake env lean -DwarningAsError=true AlephCore.lean` exit 0, 132 principals ⊆ {propext, Classical.choice, Quot.sound}, no sorryAx; SG-AIR-01/02 pinned replay discharged, SG-AIR-03 still 4.35.0-only. DA-01..DA-12 updated to final declarations; DA-12 rehomed (`no_largest`, `no_natural_representative`, `kernel_agreement`). Python: finite-model 8/8 direct; `docs/observation_construction.py` unparseable as committed, extracted tests 6/6, split owed. AuthorityEffect/GenesisEffect: None. Not pushed by this pass. | Arlo |
| `2026-12-17` | PR #1509 final repair (staged, not pushed): `docs/observation_construction.py` split from `docs/test_observation_construction.py` (mid-file `__future__`/self-import removed; `py_compile` exit 0; 9/9 tests direct incl. 3 degenerate; pytest not installed). Greatest stable kernel corrected to future-profile kernel construction, not intersection closure: `AlephCore.Future.futureReport_greatest_five` + degenerate cases (empty alphabet/word, constant observation, zero costs, disabled transitions) in historical `lean4/AlephCore/Future.lean` §12 (canonical target: `fm/lean/Aleph/Core/1.5.FaithfulNormalization.lean`), with canonical fm correspondence and collapse/persistence-atom vs endpoint fence (no Genesis promotion). RREF: truncated row-space invariant proved (`spanW_rowEquivalent`); uniqueness reduced to exact open shape obligation `RREFUniquenessObligation`; soundness/completeness/existence/uniqueness/production kept separate. Stale `kernel_agreement` axiom principal repaired to `kernel_retains_no_obstruction`. Local-mirror receipt at pinned 4.33.0: `lake build AlephCore` exit 0, 139 principals ⊆ {propext, Classical.choice, Quot.sound}, no sorryAx, 12 linter warnings (11 in `AlephCore/Future.lean`). pr-fast stale paths pre-existing per local-mirror workflow text, not re-verified on current main. AuthorityEffect/Genesis: None. | Arlo |

| `2026-12-18` | Closure repair: census corrected (134 not 135; 343 introduced theorems, 139 principals, full axiom audit sorryAx 0, 114 Classical.choice), decoder uniqueness iff surjective-or-subsingleton proved with controls, adversarial RegressionControls, SG-AIR-03 CHECKED at 4.33.0 (182/0). Custody tombstone: `docs/MUSE_IR_005_oracle.py` (7,290 B, sha256 `c39da5e6…0907f8`, blob `5e7264588d47…` on main `a66b2e00`) removed from tree, not restored, content not reproduced; present on main despite Slice 0 instruction, so key treated exposed in history, rotation owner decision. Orphan FutureKernel deletion owed. AuthorityEffect/GenesisEffect: None. | Arlo |
| `2026-12-19` | Integrated `experiments/ir_and_grsrqmbell/review.md` and deduplicated `ir_discussion_v001.md` (merged from `v001a.md`, `v001b.pdf`, `v001c.md`, since deleted). Added pure core Lean 4.33.0 modules `lean4/AlephCore/3.3.IrLedgerCore.lean` (`One.IrLedger`: `M01–M03`, `M05–M06`, `E05–E06`, `E08–E09`, `W01–W03`, `W06–W09`, `A01–A14`) and `lean4/AlephCore/3.4.IrLedgerCounterexamples.lean` (`One.IrLedgerCounterexamples`: `C01, C03–C05, C07–C11, C15–C17`, Part 4 3-history witness), wired into `lean4/AlephCore.lean` with 56 new `#print axioms` principals. Receipts: standalone `experiments/ir_and_grsrqmbell/lean` `lake build` exit 0 (14 jobs) and `AxiomAudit.lean` exit 0; ANA-666 `lake build AlephCore` exit 0 (43 jobs); `-DwarningAsError=true` exit 0 on both new modules; zero `sorry`/`admit`/custom axioms; all 56 new principals ⊆ `{propext, Classical.choice, Quot.sound}`. Added Part VI to `paper.md` (with TOC entry) and `paper_claim_ledger.md` (`IRL-M01..M11`, `IRL-E01..E11`, `IRL-W01..W11`, `IRL-A01..A14`, `IRL-C01..C17`, `IRL-P4-01..P4-03`), adopting Part 4 novelty verdicts (`A01` confirmed `REDISCOVERED` as Słomiński `Syn(R_D)`; Freuder 1982 comparison owed for `W10`; relativistic/Dirac compatibility fenced as established physics). Parts I–V unchanged. `AuthorityEffect: None.` | Jeremy / Antigravity |

## Part VI: Pre-Genesis (ANA-000-PREGEN)

Historical source: `papers/pregen_change_log.md` (consolidated from `ANA-000-PREGEN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### ANA-000-PREGEN Change Log

**AuthorityEffect:** None.

---

#### 2026-12-15 — Register reconciliation

- Kept `OWE-05` `OPEN`. The crosswalk remaining-obligation cell for `ANA000-OWE-05` now records five statuses: inscription recognition established; a two-endpoint host model established; conditional construction under `Licensed` established; inscription alone determining an occurrence structure not established; an explicit semantic interpretation that preserves the required distinctions open. No interpretation was added.
- Named [`fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean`](../../fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean) as the active owner of the `PreMssnListed` declarations. The `PreMssnListed` bodies of that file and [`fm/lean/Aleph/Core/1.7.ListedRecon.lean`](../../fm/lean/Aleph/Core/1.7.ListedRecon.lean) were compared and matched. The package file stays as history. `Aleph.LicensedFrames` still defines the same six names in its own section. [`fm/lean/Math/Tfqm/PregenConstructive.lean`](../../fm/lean/Math/Tfqm/PregenConstructive.lean) stays an independent structural-recursion algorithm; it was not ported.
- In `ANA-000-PREGEN/lean4`, `lake build ListedHistorySummary` on `leanprover/lean4:v4.33.0` exited 0. Each of `recon_of_fiberConstant`, `fiberConstant_of_recon`, `listed_history_report_criterion`, `recon_eq_none_iff`, `recon_eq_none_of_off_image`, `off_image_of_recon_eq_none`, `recon_unique`, and `listed_factor_exists` printed that it does not depend on any axioms. Lake printed `Build completed successfully (3 jobs)`. The `ListedHistorySummary` library root was then removed. The file was not built again after that removal.
- Cited the three decoder-domain theorems that are in `ImageFactorBridge`, and `realized_fiber_decode_iff` from `Obstruction`, where it is declared. `ANA000-DK` records the `ZeroEquivalence` coverage that was read and stays short of `PORTED`. `ANA000-G3` keeps `g3_not_transitive` and also cites `no_exact_labels_of_nontransitive`. `ANA000-Genesis` stays open unconditionally and records the sufficient `SnRenewal` package. A boundary with [`ANA-000-CORE`](paper.md#part-i-core-boundary) was added. Dead `AnomalonCosmos` links named in the review were retargeted where a live declaration or the commit `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4` was checked.

#### 2026-12-15 — Education condensation and review repairs

- Condensed `education/README.md` and chapters `01`–`05` into ``docs/pre_genesis_teaching.md`` (historical path `docs/pregen/pre_genesis_teaching.md`, absent at `HEAD`). Copied `design_derivation_v0.md` and `analysis_derivation_v1.md` verbatim into ``docs/pre_genesis_primary_sources.md`` (historical path `docs/pregen/pre_genesis_primary_sources.md`, absent at `HEAD`), with a short index. Removed `education/` with `git rm -r`. Left ``docs/pre_genesis_sources_and_listed_history.md`` (historical path `docs/pregen/pre_genesis_sources_and_listed_history.md`, absent at `HEAD`) in place and retargeted live links.
- Corrected the `OWE-05` closure wording in [`paper.md`](paper.md#part-vi-pre-genesis-ana-000-pregen), [`paper_claim_ledger.md`](paper_claim_ledger.md), and the levels that repeated the old criterion. `OWE-05` stays `OPEN`. Requirement B is stronger than Requirement A only through `inducedRel`, and Boolean completeness stays on the `oneOcc`/`d2` bridge.
- Set the rewriting status to "Host-side protocol specification over Pre-Genesis inscriptions." PG1 now distinguishes no successor from a self-transition. The eight strategies remain and are not stated as endogenous laws.
- Qualified the `(2, 1)` lex attainment and the chapter 04 pair-separation bound by the declared repair language, a fixed finite population, and preservation of earlier separations.
- Aligned the four grammar states on absent input, `""`, `<>`, and `{}`, and replaced the obsolete Genesis grammar path in `grammar/pre_genesis.ebnf` (`../ANA-051-PFP-SYMGAME/rewriting/pre_genesis.ebnf`, historical; not in current tree).
- Added `PG_031`–`PG_040` and extended [`src/aleph/tests/ported_grammar_tests.rs`](../../src/aleph/tests/ported_grammar_tests.rs). `py -3.12` on [`src/aleph/src/grammar_codec.rs`](../../src/aleph/src/grammar_codec.rs) reported `PASS: 40 cases`. `pytest` on the grammar test reported `60 passed`. Lean was not compiled. `ListedHistorySummary.recon` was not changed.

#### 2026-12-15 — Verbatim audio transcripts removed

- Removed the five files under `education/audio_transcripts/`. §5 of ``docs/pre_genesis_sources_and_listed_history.md`` (historical path `docs/pregen/pre_genesis_sources_and_listed_history.md`, absent at `HEAD`) remains the record of those four discussions.

#### 2026-12-15 — Checker move

- Moved [`src/aleph/src/grammar_codec.rs`](../../src/aleph/src/grammar_codec.rs) out of `education/code/` and [`src/aleph/tests/ported_grammar_tests.rs`](../../src/aleph/tests/ported_grammar_tests.rs) out of `education/code/tests/`. The checker now resolves `grammar/` from `ANA-000-PREGEN/`.

#### 2026-12-14 — Audio condensation and listed-history Lean move

- Condensed the four `education/audio_transcripts/` discussions into §5 of ``docs/pre_genesis_sources_and_listed_history.md`` (historical path `docs/pregen/pre_genesis_sources_and_listed_history.md`, absent at `HEAD`), leaving the verbatim files in place, and moved [`ListedHistorySummary.lean`](../../fm/lean/Aleph/Core/1.7.ListedRecon.lean) out of `education/lean4/` (`leanprover/lean4:v4.35.0`) into [`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml) beside `PreGenesisOwe05Bridge.lean` (`leanprover/lean4:v4.33.0`) as a second library root. The `v4.35.0` receipt was not re-run after the move.

#### 2026-12-11 — Aleph ownership

- Active mathematics is `fm/lean/Aleph`. The bridge file stays historical.
- The paper now starts from `Aleph.Mark.Presentation`, separates Requirement A from `UniqueFibers`, and explains `Denotes` as spelling plus uniqueness.
- `OWE-05` stays `OPEN`. Three collision witnesses stay distinct. Transcripts were not rewritten.



#### 2026-12-07 — Initial Folder Skeleton

- Created `atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/` with historical `lean4/`, `code/`, `code/test/`, and `docs/` placeholders (retired 2026-12-27).
- Added skeleton [`paper.md`](paper.md#part-vi-pre-genesis-ana-000-pregen), [`paper_claim_ledger.md`](paper_claim_ledger.md), and `paper_change_log.md`.
- Kept `ANA-000` scoped to Pre-Genesis; `S(n)` and `MSS-N` capacity material lives in [`../ANA-001-SN/`](paper.md#part-vii-sn-ana-001-sn) pending downstream split/integration review with [`../ANA-002-MSSN/`](paper.md#part-viii-mss-n-ana-002-mssn).

#### 2026-12-07 — Relocate `education/001_pregenesis/` to `ANA-000-PREGEN/education/`

- **Moved educational Pre-Genesis strand (`22` files) via `git mv`:** `education/001_pregenesis/` -> ``education/`` (historical path `docs/pregen/pre_genesis_teaching.md`, absent at `HEAD`).
- **Updated depth-sensitive Python repo-root lookup after moving from depth 2 to depth 5:**
  - `education/code/check_pre_genesis.py` — replaced fixed `HERE.parents[2]` with `_find_repo_root` scanning ancestor directories for `atlas/papers/000_genesis/code/grammar`.
- **Updated active navigation links:** [`../README.md`](../documentation/anomalon_cosmos/README.md), [`paper.md`](paper.md#part-vi-pre-genesis-ana-000-pregen), and former top-level `education/README.md` (since retired), leaving historical provenance manifests, `dag/`, `000_genesis/`, and experimental logs untouched.
- **Local verification after move:** Checked `education/code/check_pre_genesis.py` and `education/code/tests/` (`pytest -q`).

#### 2026-12-08 — Restructure `ANA-000-PREGEN` with Top-Level `levels/`, `docs/`, `grammar/`, and `rewriting/`

- **Composed primary sources and listed-history note:** Created ``docs/pre_genesis_sources_and_listed_history.md`` (historical path `docs/pregen/pre_genesis_sources_and_listed_history.md`, absent at `HEAD`) from ``education/sources/`` (historical path `docs/pregen/pre_genesis_primary_sources.md`, absent at `HEAD`) and the prior `education/docs/listed_history_summary_note.md`, replacing the prior `docs/u0_eschaton_archive/` placeholder and removing `education/docs/`.
- **Built and reviewed the original-system encyclopedia:** Created `levels/` (`levels/README.md`, historical; not in current tree) (`README.md` plus `01`–`05`) integrating the twelve exercises, the four discussions under `education/audio_transcripts/`, and `grammar/pre_genesis.ebnf` (`../ANA-051-PFP-SYMGAME/rewriting/pre_genesis.ebnf`, historical; not in current tree), reviewed and approved through Team 1 and independent Team 2 opposition and sign-off before removing `education/levels/`.
- **Relocated grammar and rewriting directories directly under `ANA-000-PREGEN/`:** Moved `education/grammar/` to `grammar/` (`../ANA-051-PFP-SYMGAME/rewriting/ANA-000-PREGEN_README.md`, historical; not in current tree) and `education/rewriting/` to `rewriting/rewriting_strategies_pregen_wire.md` (`../ANA-051-PFP-SYMGAME/rewriting/rewriting_strategies_pregen_wire.md`, historical; not in current tree), removed `education/curriculum/`, retained ``education/sources/`` (historical path `docs/pregen/pre_genesis_primary_sources.md`, absent at `HEAD`), `education/audio_transcripts/`, `education/code/`, `education/lean4/`, and chapters `01`–`05`, and updated `education/code/check_pre_genesis.py` (`PREGEN_ROOT / "grammar"`).
- **Updated referencing links:** Updated [`paper.md`](paper.md#part-vi-pre-genesis-ana-000-pregen), [`../README.md`](../documentation/anomalon_cosmos/README.md), `../ESTATE_INVENTORY.md` (historical; not in current tree), [`../ANA-003-GEN/docs/decision_memory/README.md`](docs/gen/decision_memory/README.md), ``../ANA-004-WDP/docs/authorization_incompleteness/README.md`` (historical path `../ANA-004-WDP/docs/authorization_incompleteness/README.md`, absent at `HEAD`), and `../../../../experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md` (historical; not in current tree).


## Part VII: S(n) (ANA-001-SN)

Historical source: `papers/sn_change_log.md` (consolidated from `ANA-001-SN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### ANA-001-SN Change Log

**AuthorityEffect:** None.

---

#### 2026-12-15 — Manuscript reconciliation: abstract costs, two contracts, Q-01, Q-06, located owners, absent suite paths (`ANA-001-SN`)

- **Quantities:** Near the `S(n)` convention, `P_n`, `S^n = g(P_n)`, `Lambda_n`, `E_n`, `k_n`, and `m` are named. `S^{n+1} = S^n` does not imply `P_{n+1} = P_n`. `same_repair_different_rule` stays one `Bool` readout.
- **`Q-10`:** `Response.fresh` and the stage index `g` are abstract response costs, not a witnessed glyph collection. No third accounting system was added. `SnKernel.lean` was not edited.
- **Contracts:** `SnKernel` feasibility preserves old report distinctions. `Aleph.ReportCapacity.LawfulLift` additionally asks for glyph embed, retract, forget, and the other fields in `0.1.5.0.0.ReportCapacity.lean`. The contracts are not identified. No converse theorem was found.
- **`Q-08`:** On a `Tower`, `NovelSummary` only needs the current summary to differ from the prefix summaries given by `tower_mem_prefix`. `LengthSeparating` remains the hypothesis of `tower_novel`. No new Lean theorem was added.
- **`Q-03`:** Stays open. The compiled bound remains `history_advances_le_image_gap`.
- **`Q-01`:** Two questions. A weaker-map extension of an empty carrier can be expressed with supplied host structure. Whether `<>` itself generates the initial admission stays open.
- **`Q-06`:** Names `realized_fiber_decode_iff`, `subtype_decoder_of_section`, `subtype_decoder_iff_fiber_constant`, both `listed_factor_exists` declarations, and `witness_carrying_image_has_decoder`. Constructive representative selection without a supplied section, listing, or source witness remains. The band is not closed.
- **Owners:** The listed Aleph files are located owners, not declaration-by-declaration equivalence. The `SnCarrier` and `SnPresentation` namespace bodies match the Aleph copies compared. Paper-local `old_image_base` uses `decide_eq_true`. `fm/lean/Aleph/0.4.4.0.125.SnTheorems.lean` still uses `beq_self_eq_true`. The proof was not ported.
- **Paths:** `docs/ANA-001_Sn_Suite.zip`, `docs/ANA-001_Sn.md`, `docs/sn_definition_and_review_notes.md`, `docs/signed_sum_audit.md`, `docs/sn.md`, and `education/README.md` are absent. Live manuscript links no longer tell the reader to unpack the zip. Present code entry points are `code/sn_single.py` and `code/test/test_sn_single.py`.
- **§7:** The Gaussian-smoothed signed prime sum is not derived from `S(n)`. It is a downstream application. The section was not deleted.
- **Not done:** No Lean edit, no new theorem, no build in this pass.

#### 2026-12-15 — One `S(n)`, Rule I admission, image-gap bound, renewal sufficiency, Heron docstring, `old_image_base` (`ANA-001-SN`)

- **`S(n)`:** §1.4's meaning is used in §6.1. `P_n` is the presentation, `S^n = g(P_n)` is glyph stock, and `k_n` is the fresh-glyph increment when `F` is nonempty. Established infeasibility sets `m_{A,c} = +∞` and does not supply a `k_n`. §1.7 adds `g_readmitted`. `readmit_live` already states `live' = surviving (live) 1 0` and `fresh' = fresh`. `SnAntiAdmission.lean` was not edited.
- **Rule I:** `same_repair_different_rule` in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean). One `Bool` identity readout at `fresh = 0` is internal under `identityAdmittedPolicy` and not under `newOperationPolicy`. `EvolutionStep.minimalLift` requires `0 < k`. `EvolutionStep.eliminate` remains the zero-cost constructor and does not test prior admission.
- **Image gap:** `history_advances_le_image_gap` compiled (`[propext]`). With `ReportDec`, an initially separated list, and a nodup card, `History.advances h + reps.length ≤ card`, including zero-glyph advances. This is not a bare `|X| - |im r_0|` on every `History`. `History` was not extended. The bridge from repertoire growth to the next stage's cases or obligations is not proved. `Q-03` stays open.
- **`Q-08`:** `(Tower, LengthSeparating, TowerExpressible)` stays a sufficient package with the existing omission countermodels. `consecutive_prefix_renews_without_pairwise_length_separation` (`[propext, Quot.sound]`) shows pairwise `LengthSeparating` is not necessary for the `List.range` tower in `prefixSummaryRegime`. `tower_novel`'s hypothesis was not changed.
- **Heron:** the `heron_step_residual` docstring states the identity and the `x = 1/10` growth from `199/100` to `39601/400`. It does not claim contraction or convergence.
- **Axioms:** `SnTheorems.old_image_base` is proved by `decide_eq_true` and `#print axioms` reports `[propext]`. `lake build SnKernel` exit `0` (`30` prints: `23` `[]`, `6` `[propext]`, `1` `[propext, Quot.sound]`; `0 sorryAx`; no `Classical.choice` in the log, which replays `SnArithmetic`). `lake build SnRenewal` exit `0` (`16` prints: `2` `[]`, `1` `[propext]`, `13` `[propext, Quot.sound]`; `0 sorryAx`; no `Classical.choice` in that log). The `SnOffImage` prints in the same toolchain show no `Classical.choice`. No package-wide zero is claimed. `SnAntiAdmission.lean` was not rebuilt.

#### 2026-12-12 — Compile & Axiom-Audit `Q-08` Renewal Package (`SnRenewal.lean`) & `Q-09` Anti-Admission Calculus (`SnAntiAdmission.lean`) (`ANA-001-SN`)

- **Added [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`Q-08`):**
  - Formalized the 3-term renewal package (`Tower`, `LengthSeparating`, `TowerExpressible`), showing `tower_novel`, `renewal_package_forces_novel_and_renew`, `tower_extends`, `renewal_unbounded`, and `package_supplies_first_admission` (bridging to `SnArithmetic.FirstAdmission`).
  - Checked that `Unit` / subsingleton carriers block `LengthSeparating ∧ TowerExpressible` (`subsingleton_blocks_renewal`, `mark_carrier_blocks_renewal`) and that each of the three terms can fail while the other two hold (`mark_sustains_first_step_only`, `mark_const_renews_without_novelty`, `cm_drop_tower`). `Q-08` remains `OPEN` from bare `<>`.
- **Added [`fm/lean/Aleph/Core/1.9.ErasureLedger.lean`](../../fm/lean/Aleph/Core/1.9.ErasureLedger.lean) (`Q-09`):**
  - Formalized a declared finite-universe four-status (`absent`, `admitted`, `withdrawn`, `prohibited`) / four-event (`admit`, `withdraw`, `prohibit`, `readmit`) calculus with typed refusals, showing `withdrawal_reversible_prohibition_permanent`, `readmit_zero_fresh`, `run_preserves_closed`, `run_keeps_protected`, per-event `surviving` laws (`admit_live`, `withdraw_live`, `readmit_live`, `prohibit_live`), `run_accounting` (`live + retired ≤ fresh`), `demand_erasure_is_not_satisfaction`, `satisfaction_needs_admitted_witness`, and finite witness `bool_run_receipt` / `bool_refusals`.
- **Registered & compiled (`lakefile.lean`, `lake build SnRenewal SnAntiAdmission`, `leanprover/lean4:v4.35.0`, `Init`-only, exit `0`, zero warnings on both new files):**
  - `SnRenewal.lean`: `15` audited declarations (`2` `[]`, `1` `[propext]`, `12` `[propext, Quot.sound]`; `0 sorryAx`, `0 Classical.choice`, `0` custom axioms).
  - `SnAntiAdmission.lean`: `29` audited declarations (`22` `[]`, `7` `[propext, Quot.sound]`; `0 sorryAx`, `0 Classical.choice`, `0` custom axioms).
- **Updated [`paper.md`](paper.md#part-vii-sn-ana-001-sn) and [`paper_claim_ledger.md`](paper_claim_ledger.md)** with the observed compilation receipts, `Unit`-mark obstruction, and scope boundaries.

---

#### 2026-12-12 — Compile & Axiom-Audit `(C, S)` Kernel (`SnKernel.lean`, `Q-10` Discharged) & `Q-08` Narrowing (`ANA-001-SN`)

- **Added [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) and registered `` `SnKernel `` in [`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml):**
  - Implemented the `(C, S)` comparison/sameness kernel (`Same`, `distinct_of_receipts`, `apart_without_diagonal_no_distinct`), general and equality obstructions (`RelO`, `relO_blocks_respecting_factor`, `EqO`, `eqO_blocks_factor`), certified step kernel (`Stage`, `Demand`, `O`, `Response`, `Preserves`, `Resolves`, `Policy`, `Feasible`, `Step`, `History`, `S_hist`, `S_additive`, `rule_one_blocks_unnecessary_fresh_glyph`), concrete step witnesses (`first_minimal_lift_step`, `zero_glyph_growth_step`, `zero_glyph_growth_gains_distinction`), continuation countermodel (`separated`, `separated_no_obstruction`, `separated_no_step`, `self_containing_repertoire_halts`), `Q-08` renewal investigation against `SnArithmetic.FirstAdmission` (`first_admission_forces_eqO_on_constant_report`, `EndogenousRegime`, `NovelSummary`, `RenewAt`, `minimal_renewal_forces_fresh_report`, `minimal_renewal_forces_obstruction_on_collapse`, `cm_drop_novel_summary_self_containing`, `first_admission_four_term_independence_bundle`), and `Q-09` boundary checks (`surviving`, `retention_branch_additive`, `erasure_breaks_monotonicity`).
  - Compiled via `lake build SnKernel` under pinned `leanprover/lean4:v4.35.0` (`Init`-only, exit `0`): `18` audited declarations report `does not depend on any axioms` (`[]`) and `first_minimal_lift_step` reports `[propext]` (`0 sorryAx`, `0 Classical.choice`, `0` custom axioms).
- **Updated [`paper.md`](paper.md#part-vii-sn-ana-001-sn) and [`paper_claim_ledger.md`](paper_claim_ledger.md):**
  - Recorded the `SnKernel.lean` compilation and `#print axioms` receipts, marked `Q-10` as `DISCHARGED`, and recorded the narrowed `Q-08` boundary (`NovelSummary ∧ RenewAt` forces `r_new ∉ L`, while deriving those terms from bare `<>` stays `OPEN`).

---

#### 2026-12-12 — Canonical $S^n$ Definition, `(C, S)` Notation, and Continuation Obstruction (`ANA-001-SN`)

- **Updated [`paper.md`](paper.md#part-vii-sn-ana-001-sn):**
  - Integrated the canonical, structure-independent definition of $S^n := g(P_n)$ across §1.1–§1.7 using `(C, S)` comparison-and-sameness notation (replacing `(D, Z)`, with `Pol` for `Policy P` in `Step` and explicit disambiguation between bare `S` / `S_R` / `S_Q` sameness predicates and `S^n` / `S(n)` / `S(h)` / `S_hist` glyph stock).
  - Added the 7-row foundational commitment table, opaque-inscription and first-admission `(C, S)` non-sameness section (§1.2), first obstruction $O(a, b) := S_R(C_R(r_a, r_b)) \land \neg S_Q(C_Q(q_a, q_b))$ and Rule I / Rule II sufficiency-and-necessity commitments (§1.3), additive law $S^{n+1} = S^n + k_n$ under retention alongside $m_{\mathcal A, c}(P, \nu)$ (§1.4), $\Gamma = \{A\}$ zero-glyph-cost structural growth table and symbol disambiguation (§1.5), proposed certified-step kernel (`Step`, `History`, `S_additive`) marked explicitly as an **uncompiled specification candidate** (§1.6), and the `separated_no_obstruction` two-case countermodel, candidate retained-repertoire renewal, anti-admission erasure equation $g_{\mathrm{surviving}}'$, and complete generative cycle (§1.7).
  - Added Five-Field Claim Card `ANA001-DEF-01` in §4, added `ANA001-DEF-01` (`SPECIFICATION_CANDIDATE (UNCOMPILED)`) and `Q-08..Q-10` (`OPEN`) in §5, appended priority 5 in §6, and updated §8's Claim-Hygiene Summary while leaving `Q-01..Q-07`, `MSS-2 != S(2)`, §6.1, §7, and archived suite receipt metrics intact.
- **Updated [`paper_claim_ledger.md`](paper_claim_ledger.md):**
  - Added the `(C, S)` Notation Fence, §1a (`ANA001-DEF` inventory cross-linking compiled `Aleph` / `SnPresentation` counterparts vs. uncompiled kernel items and metatheoretic modeling notes), and open frontier obligations `Q-08` (endogenous renewal), `Q-09` (general anti-admission / erasure calculus), and `Q-10` (kernel compilation and axiom audit).

---

#### 2026-12-11 — Aleph ownership

- Active arithmetic and grammar minima point at `fm/lean/Aleph`.
- The suite zip stays historical. `Q-01` through `Q-07` stay open.
- The `SnArithmetic.lean` header no longer defers the `S(n)` assignment. Proofs were not changed.
- Repair is not identified with minimality. The bounded three-and-five class count was not replayed.



#### 2026-12-07 — Suite Ingestion & Paper Scaffold (`ANA-001-SN`)

- **Created folder structure:** `atlas/papers/000_anomalon_cosmos/ANA-001-SN/` with [`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml), `code/` (`code/.gitkeep`, historical; not in current tree), `code/test/` (`code/test/.gitkeep`, historical; not in current tree), and `docs/`.
- **Moved/copied supplied attachments into `docs/` (`docs/ANA-001_Sn.md`, historical; not in current tree):**
  - `docs/ANA-001_Sn.md` (historical; not in current tree) (`32,358` bytes, SHA-256 `f2e72a40e803fd8d1b8d6882e8b4b969b3f9ccc559841dd9a812ee3a481a22c1`) — byte-identical to upload `ANA-001_Sn.md`.
  - `docs/ANA-001_Sn_Suite.zip` (historical; not in current tree) (`170,237` bytes, SHA-256 `eb188849b466544b8af88ed2df9122caf16a42ff530210002ac19311bb5a5a4b`) — byte-identical to upload `ANA-001_Sn_Suite.zip`.
- **Authored suite paper, claim ledger, and changelog:**
  - [`paper.md`](paper.md#part-vii-sn-ana-001-sn) — incorporates suite summary, 12+2 module map, separation of commitments, five substantive fixes, archive Lean `4.33.0` receipt metrics (`14` modules, `416` explicit public theorems, `908` total audited constants, `7` Python check groups, `0` custom/`sorryAx`/`Classical.choice`), and top follow-up priorities.
  - [`paper_claim_ledger.md`](paper_claim_ledger.md) — registers `ANA001-PRE` through `ANA001-OPT`, renamed theorems, and open questions `Q-01..Q-07`.
  - [`paper_change_log.md`](paper_change_log.md) — this log.
- **Recorded upstream corrections carried inside `ANA-001_Sn_Suite.zip` (prior to local unpacking):**
  1. Excluded duplicate `SnTower_legacy.lean` and incomplete stub `PrimitiveDifference(4).lean`; added direct self-contained proofs in `ReportBoundary.lean`.
  2. Repaired first-report independence witness (`cm_fa_drop_report_only_singleton`).
  3. Replaced vacuous starting-stage example with `empty_expr_no_lawful_lift_to_unit`.
  4. Renamed three image-absence theorems (`neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image`).
  5. Clarified `witness_carrying_image_has_decoder` and paired `heron_step_residual` with the `x = 1/10` residual-growth finite control.
- **Pending next step (historical 2026-12):** Decide whether to extract `ANA-001_Sn_Suite.zip` modules directly into historical `lean4/` & `code/` (and run local `verify.py`) or refactor into compressed single-file targets, and resolve open questions `Q-01`..`Q-03` (resolved 2026-12-27 in `fm/lean/Aleph/Core/` & `src/aleph/src/sn_kernel.rs`).

#### 2026-12-07 — Relocate `education/002_sn/` to `ANA-001-SN/education/`

- **Moved educational `S(n)` strand (`166` files) via `git mv`:** `education/002_sn/` -> `education/` (`education/README.md`, historical; not in current tree).
- **Updated depth-sensitive Python repo-root lookup after moving from depth 2 to depth 5:**
  - `education/code/check_sn.py` (historical; not in current tree) — replaced fixed `HERE.parents[2]` with `_find_repo_root` scanning ancestor directories for `atlas/papers/000_genesis/code/grammar`.
  - `education/code/tests/test_sn_audit.py` (historical; not in current tree) — replaced fixed `HERE.parents[3]` with `_find_repo_root` scanning ancestor directories for `atlas/papers/000_genesis`.
  - `education/code/README.md` (historical; not in current tree) — updated example commands to `atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/...`.
- **Updated active navigation links:** [`../README.md`](../documentation/anomalon_cosmos/README.md), [`paper.md`](paper.md#part-vii-sn-ana-001-sn), and `../../../../education/README.md` (historical; not in current tree), leaving historical provenance manifests, `dag/`, `000_genesis/`, and experimental logs untouched.
- **Local verification after move:** Checked `education/code/check_sn.py`, `education/code/check_mirror_witnesses.py`, and `education/code/tests/` (`pytest -q`).

#### 2026-12-07 — Review of the signed prime-sum derivation

Integrated the submitted sharp dyadic argument with the modulus-one Gaussian derivation in the existing ANA-001 paper. The review records multiplicities in both residue formulas, proves the Gaussian endpoint exponent, and gives counterexamples to the shortened Vaughan identity and prime-only positivity. All three arguments are in prose. Reviewed appendix and original submission (`docs/signed_sum_audit.md`, historical; not in current tree)

#### 2026-12-07 — Apply the checked critical-line theorem

Section 7 credits the Alpöge–Sernau proof and derives the uniform modulus-one Gaussian bound. The appendix carries it through the unit-window identity and both range estimates. [Modulus-one corollary](paper.md#part-vii-sn-ana-001-sn) · Rust kernel receipt (`../../../../experiments/riemann_hypo/docs/grh-rust-replay.json`, historical; not in current tree)

Fugu’s final review enlarged the short-shift cutoff. The appendix now derives the leading diagonal coefficient from the prime number theorem and states the corresponding signed cancellation on every sufficiently large window. Diagonal and shift estimates (`../../../../experiments/riemann_hypo/docs/grh-fugu-attempt2/signed_shift_ranges.md`, historical; not in current tree)

#### 2026-12-07 — Integrate `education/lean4` and `SnArithmetic.lean` into `ANA-001-SN/lean4`

- Moved all 8 files from `ANA-001-SN/education/lean4/` (`SnSyntax.lean`, `SnCarrier.lean`, `SnTheorems.lean`, `SnOffImage.lean`, `MirrorWitnessTransport.lean`, `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`) into [`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml) via `git mv`, removed `lean4/.gitkeep`, and deleted the now-empty `education/lean4/` directory.
- Moved `experiments/anomalon_cosmos/sn_arithmetic/SnArithmetic.lean` into [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), registered `` `SnArithmetic `` in [`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml), and deleted `experiments/anomalon_cosmos/sn_arithmetic/`.
- Verified `lake build` inside `atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4/` (`leanprover/lean4:v4.35.0`, all 6 roots built, exit 0). The package-wide zero-`Classical.choice` reading of this sentence is withdrawn; see the 2026-12-15 entry. `SnTheorems.old_image_base` is now proved without `beq_self_eq_true`, and `#print axioms` reports `[propext]`. Active links were updated across `education/README.md`, `education/code/README.md`, `education/docs/mirror_witnesses_20261204/README.md`, `../README.md`, `paper.md`, `paper_claim_ledger.md`, and `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/README.md`.

#### 2026-12-11 — First-admission alignment with `Aleph.ANA001`

- The integrated module [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) now assigns `ANA-001` to `S(n)` on `leanprover/lean4:v4.35.0`.
- `first_four_terms_force_second_distinct_report` forces two distinct reports `r1 ≠ r0`, with the retained report still labelled `cZero` and the renewed report labelled `cOne`.
- `cm_fa_drop_report_only_singleton` is the one-element repair: that carrier fails only the report term, while retain, distinct, and renew hold.
- `cm_fa_drop_report_empty` is the empty-carrier boundary: report and renew both fail, and retain and distinct hold.
- `cm_fa_drop_retain_external` fails only retain. It does not state that `T_report` of the empty carrier equals itself. `cm_fa_drop_distinct_rebind` and `cm_fa_drop_renew_one_shot` each fail only that one term on a one-element carrier.
- [`paper.md`](paper.md#part-vii-sn-ana-001-sn), `docs/ANA-001_Sn.md` (historical; not in current tree), `docs/sn_definition_and_review_notes.md` (historical; not in current tree), and [`paper_claim_ledger.md`](paper_claim_ledger.md) cite those live theorems. Gaussian integers, Gaussian rationals, `heron_step_residual` at `x = 1/10`, `SubsetSchedule`, the signed prime-sum appendix, and the cost-one `LawfulLift` / `HasCapacity` step are unchanged.

#### 2026-12-07 — `S(n)` Definition, Review Corrections & Applications Notes (`ANA-001-SN`)

- Added `docs/sn_definition_and_review_notes.md` (historical; not in current tree) recording the obstruction-guided presentation formulation $(P_n, g_n, \delta_n, m_{\mathcal A, c})$, the five corrections to the earlier `S(n)` review (`g3_binary_width_lower_bound`, single-step `ch03_counting_forces_minimal_lift`, fixed-start `a/b/c` control, `zeroCost_can_gain_report_information`, and `TFQ-0510` parameter fixing), graph-coloring / canonical-refinement / arithmetic / physics (`TFQ-0526` E20) / agentic (`TFQ-0519`) applications, source-version drift across `paper.md` / `docs/ANA-001_Sn.md` / `lean4/SnArithmetic.lean`, the §7 vs. `MirrorWitnessTransport.lean` analytic boundary, and the four-part next mathematical slice.
- Updated [`paper.md`](paper.md#part-vii-sn-ana-001-sn) (header artifacts list, §1 obstruction-guided presentation summary, §4 bounds table, and §6 next-slice priorities) and [`paper_claim_ledger.md`](paper_claim_ledger.md) (§3 header-drift note and §3a review-note bindings), leaving preserved archive files `docs/ANA-001_Sn.md` (historical; not in current tree) and `docs/ANA-001_Sn_Suite.zip` (historical; not in current tree) untouched.


## Part VIII: MSS-N (ANA-002-MSSN)

Historical source: `papers/mssn_change_log.md` (consolidated from `ANA-002-MSSN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### ANA-002-MSSN Change Log

**AuthorityEffect:** None.

---

#### 2026-12-11 — Aleph crosswalk and bounded horizon certificate

- Added a crosswalk that keeps the tuple-based circulation and four-gate owners,
  and distinguishes conditional report collisions from grammar acceptance.
- Added the Aleph `horizonCert` for the Ch04 unit-action system at `d ≤ T`,
  a decoder refusal, and the existing `T + 1` strategy result. Added compatible
  restriction and joint-report controls, including a non-surjective counterexample.
- Checked the Aleph aggregate and the two new modules with the pinned Lean
  toolchain. These results do not discharge `TFQ-0514`, the atlas verifier
  specifications, a sheaf-theoretic ascent, or arithmetic/physical claims.
- Retained `D = 0` and the separation of MSS-2 from S(2).


#### 2026-12-07 — Initial Folder Skeleton

- Created `atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/` with historical `lean4/`, `code/`, `code/test/`, and `docs/` placeholders (retired 2026-12-27).
- Added skeleton [`paper.md`](paper.md#part-viii-mss-n-ana-002-mssn), [`paper_claim_ledger.md`](paper_claim_ledger.md), and `paper_change_log.md`.
- Documented boundary relative to [`../ANA-001-SN/`](paper.md#part-vii-sn-ana-001-sn), which currently carries the packaged `Framework.lean`, `TowerPolicies.lean`, and optional `PacketContracts.lean` modules.

#### 2026-12-07 — Relocate `education/003_mssn/` to `ANA-002-MSSN/education/`

- **Moved educational `MSS-N` strand (`346` files) via `git mv`:** `education/003_mssn/` -> `education/` (`education/README.md`, historical; not in current tree).
- **Updated depth-sensitive Python repo-root lookup and links after moving from depth 2 to depth 5:**
  - `education/code/check_mssn.py` (historical; not in current tree) — replaced fixed `HERE.parents[2]` with `_find_repo_root` scanning ancestor directories for `atlas/papers/000_genesis/code/grammar`.
  - `education/code/README.md` (historical; not in current tree) — updated cross-reference to `../../../ANA-001-SN/education/code/README.md` and CLI examples to `atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/education/code/...`.
- **Updated active navigation links:** [`../README.md`](../documentation/anomalon_cosmos/README.md), [`paper.md`](paper.md#part-viii-mss-n-ana-002-mssn), and `../../../../education/README.md` (historical; not in current tree), leaving historical provenance manifests, `dag/`, `000_genesis/`, and experimental logs untouched.
- **Local verification after move:** Checked `education/code/check_mssn.py` and `education/code/tests/` (`pytest -q`).


## Part IX: Genesis Atlas (ANA-003-GEN)

Historical source: `papers/gen_change_log.md` (consolidated from `ANA-003-GEN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### Change Log — ANA-003-GEN

`atlas/papers/000_genesis/` is the historical name of this directory.

#### 2026-12-11 — Aleph ownership

- The 255 theorems and 48 claim rows stay historical. They are not automatic Aleph owners.
- Chapters 1-3 remain the historical active core. Chapters 4-8 remain deferred.
- The WDP frontier stays open. Refutations were not withdrawn.

---

### Earlier log (`atlas/papers/000_genesis/`)

**AuthorityEffect:** None.
**Pinned Lean Toolchain:** `leanprover/lean4:v4.33.0` (`lean-toolchain`).

---

#### Cutover PR — 2026-12-06 (Legacy Subtree Retirement, Steady-State Layout & External Caller Retargets)

- **Branch:** `genesis-cosmos-atlas-cutover` off `origin/main` (`d0dd225b6e`).
- **Authorized Cutover Summary:**
  1. Preserved shared EBNF recognizer [src/aleph/src/grammar_codec.rs](../../src/aleph/src/grammar_codec.rs), retargeted [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs) & [src/aleph/tests/ported_chapter_controls.rs](../../src/aleph/tests/ported_chapter_controls.rs) to `experiments/0_u0_u1_genesis_results/decision_memory/`, and made `experiments/0_u0_u1_genesis_results/decision_memory/replay.py` self-contained.
  2. Retired legacy subtrees (`000_u0_eschaton/`, `001_pregenesis_mssn/`, `002_sn_mssn/`, `003_u1_genesis/`, `004_genesis_ongoing/`, `paper/`, legacy `code/`/`lean4/`/`docs/` files, and `.gitkeep`), promoted steady-state [README.md](README.md) (`34` total files under `atlas/papers/000_genesis/`), and updated `code/verify_chunk0_custody.py` (historical script, retired 2026-12-27) Phase B for post-cutover steady-state enforcement.
  3. Retargeted live external callers across `.gitattributes`, Rust checks (`checks_g02`, `checks_g03`, `checks_g07`), `dag/derivations/integration/tfqm/mssn/lakefile.toml`, `education/` scripts & YAMLs, and `554` editable Markdown links across `163` files while keeping all `34` `frozen_or_hash_locked` paths and `2` excluded `education/9_*` paths untouched; left `dag/taxonomy/` untouched because `operations/dag/taxonomy/catalogue.py check --revision origin/main` exits `1` upstream (`ValueError: Compared statement changed for OWE-18: DER-14801`).

#### Chunk 6 — 2026-12-06 (Worked Examples Appendix, Cutover Runbook & Final Full `--check-callers` Audit)

- **Branch:** `genesis-cosmos-atlas-chunk-6` stacked on Chunk 5 (`44092a54f9`).
- **Changeset (`2` new Chunk 6 files added, `3` Chunk 0–5 files updated, `0` baseline legacy files modified or deleted):**
  1. [docs/worked_examples_appendix.md](docs/gen/worked_examples_appendix.md) — Worked finite-model and exact numerical control table across Chapters 1–8 linking historical `code/controls/` and `lean4/GenesisAtlas/Ch01..Ch08` (retired 2026-12-27).
  2. docs/cutover_runbook.md (historical; not in current tree) — Ordered post-PR steady-state cutover checklist covering `354` `editable_active` external paths, non-mutation fences for `34` `frozen_or_hash_locked` paths and `2` excluded `education/9_*` paths, removal sequencing for the `2,537` legacy files once approved, and disposition of legacy `test_witness_tower.py`.
  3. [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) (updated status banner, `Appendices & Cutover Custody` links, and closing summary) & `code/verify_chunk0_custody.py` (historical script, retired 2026-12-27) (`EXPECTED_ADDITIVE_FILES` updated to `32` Chunk 0–6 files).

#### Chunk 5 — 2026-12-06 (Cross-Artifact Binding Verifier, Mutation Controls & Permanent Lean CI Runner)

- **Branch:** `genesis-cosmos-atlas-chunk-5` stacked on Chunk 4 (`fd47c4d4c9`).
- **Changeset (`3` new Chunk 5 files added, `2` Chunk 0–4 files updated, `0` baseline legacy files modified or deleted):**
  1. `code/verify_atlas_bindings.py` (historical script, retired 2026-12-27) — Deterministic cross-artifact binding verifier checking `48/48` claim ID bijection across [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) and [claim_ledger.md](paper_claim_ledger.md), `251/251` public Lean theorems (`Ch01`–`Ch08`) paired 1-to-1 with `#print axioms` directives in [Audit_AllAxioms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) and zero `sorry` / `axiom` / `opaque` declarations, bidirectional theorem citations, `16/16` cited `test_chunk*.py` unit tests, and preservation of all `13` mandatory boundary tokens in docs/refuted_and_open_register.md (historical; not in current tree).
  2. `code/tests/test_atlas_bindings.py` (historical script, retired 2026-12-27) — `2` unittest methods covering the live `48`/`251`/`16`/`13` repository binding summary plus `6` fail-closed mutation scenarios (tampered claim ID, dropped `#print axioms` line, phantom theorem citation, injected `sorry`, missing test reference, altered `PGM-031`).
  3. `code/verify_lean4_atlas.py` (historical script, retired 2026-12-27) — Self-contained Lean 4 compiler & `#print axioms` gate building `Ch01`–`Ch08` + `Audit_AllAxioms.lean` into a temporary `.olean` directory (leaving zero artifacts inside `atlas/papers/000_genesis/`) with `-DwarningAsError=true` on pinned `leanprover/lean4:v4.33.0` (`0 Classical.choice`, `0 sorryAx`) and optional `--also-v435` transparent check.
  4. `code/verify_chunk0_custody.py` (historical script, retired 2026-12-27) (`EXPECTED_ADDITIVE_FILES` updated to `30` Chunk 0–5 files).

#### Chunk 4 — 2026-12-06 (Chapters 7–8 Lean, `Audit_AllAxioms`, Auth/OpenTerms/WDP Controls, `paper.md` Ch. 7–8)

- **Branch:** `genesis-cosmos-atlas-chunk-4` stacked on Chunk 3 (`e528ed253b`).
- **Changeset (`5` new Chunk 4 files added, `4` Chunk 0–3 files updated, `0` baseline legacy files modified or deleted):**
  1. [fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) (`46` public theorems under pinned `v4.33.0`: `18` `[none]`, `17` `[propext]`, `11` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
  2. [fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) (`22` public theorems under pinned `v4.33.0`: `14` `[none]`, `2` `[propext]`, `6` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`; exports all `13` `FrontierId` obligations typed `.openObligation`).
  3. [fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) (imports `Ch01`–`Ch08` and emits `#print axioms` across all `251` public theorems: `0` `Classical.choice`, `0` `sorryAx`, `0` custom `axiom`s on pinned `v4.33.0`; `11/251` theorems pick up `Classical.choice` transitively through `v4.35.0` `Init` internals while compilation `-DwarningAsError=true` succeeds on both).
  4. [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs) & [src/aleph/tests/ported_chapter_controls.rs](../../src/aleph/tests/ported_chapter_controls.rs) (`3` mutation-sensitive unit tests covering the `16`-cell agent capability grid `(3, True, 2, 1)` & `0` replay wins, `inspectBounded(3)` vs `4`, `coupled_solution_count=0`, `gen_wdp_73_count=29771`, `TFQ-0581` branches, `TFQ-0555` antisymmetry/broken loop, and `13` open frontier items).
  5. [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) (Chapters 7–8 `GCA-C7-01..06` and `GCA-C8-01..06`), [claim_ledger.md](paper_claim_ledger.md) (`48/48` canonical claims populated), and `code/verify_chunk0_custody.py` (historical script, retired 2026-12-27) (`EXPECTED_ADDITIVE_FILES` updated to `27` Chunk 0–4 files).

#### Chunk 3 — 2026-12-06 (Chapters 5–6 Lean, FOC Gluing/Monodromy & Signed Bell Controls, `paper.md` Ch. 5–6)

- **Branch:** `genesis-cosmos-atlas-chunk-3` stacked on Chunk 2 (`0677155560`).
- **Changeset (`4` new Chunk 3 files added, `4` Chunk 0–2 files updated, `0` baseline legacy files modified or deleted):**
  1. [fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) (`36` public theorems: `15` `[none]`, `11` `[propext]`, `10` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
  2. [fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) (`15` public theorems: `7` `[none]`, `8` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`; separates five `14/5` CHSH objects with Tsirelson attainment kept `OPEN`).
  3. [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs) & [src/aleph/tests/ported_chapter_controls.rs](../../src/aleph/tests/ported_chapter_controls.rs) (`2` mutation-sensitive unit tests covering `0` twisted vs. `2` flat sections, `0/8` 2-tag sender-view colorings, open-path `0` vs. `C₃` `ℓ¹ = 6` on `(2, 2, 2)`, `codexSignedPR` `W=16, N=8`, and `4` distinct exact `Fraction(14, 5)` correlator tuples with `16` positive Q2 cells).
  4. [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) (Chapters 5–6 `GCA-C5-01..06` and `GCA-C6-01..06`), [claim_ledger.md](paper_claim_ledger.md) (`GCA-C5..C6` populated), and `code/verify_chunk0_custody.py` (historical script, retired 2026-12-27) (`EXPECTED_ADDITIVE_FILES` updated to `22` Chunk 0–3 files).

#### Chunk 2 — 2026-12-06 (Chapters 3–4 Lean, `S(n)`/Capacity/Endogenous Controls & `paper.md` Ch. 3–4)

- **Branch:** `genesis-cosmos-atlas-chunk-2` off merged Chunk 1 `origin/main` (`2908430856`, PR `#1031`).
- **Pre-Check:** Ran `python -B atlas/papers/000_genesis/code/verify_chunk0_custody.py --check-callers` on `2908430856` (`exit 0`, all `2,537` crosswalk rows and `419` caller rows verified).
- **Changeset (`4` new Chunk 2 files added, `4` Chunk 0–1 files updated, `0` baseline legacy files modified or deleted):**
  1. [fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) (`49` public theorems: `20` `[none]`, `9` `[propext]`, `20` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`; replaced `List.erase` with pure monomorphic `eraseNat` and `Classical.choice` in `unequal_finite_alphabets_not_iso` with constructive `fin_pigeonhole`).
  2. [fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) (`17` public theorems: `7` `[none]`, `8` `[propext]`, `1` `[Quot.sound]`, `1` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
  3. [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs) & [src/aleph/tests/ported_chapter_controls.rs](../../src/aleph/tests/ported_chapter_controls.rs) (`4` mutation-sensitive unit tests covering Sense a/b/tower separation, `0/200` `carrierCard` vs. `1 + g + 3*g^2` matches at stages `0` and `2`, finite pigeonhole & `2^n - n` debt table, strict horizon separation `T = 0..4`, `0/128` depth-2 `disturbSys` XOR solvers under erasure, and `ambientSys` / `MirrorState` controls).
  4. [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) (Chapters 3–4 `GCA-C3-01..06` and `GCA-C4-01..06`), [claim_ledger.md](paper_claim_ledger.md) (populated `GCA-C3..C4` rows), and `code/verify_chunk0_custody.py` (historical script, retired 2026-12-27) (`EXPECTED_ADDITIVE_FILES` updated to `18` Chunk 0–2 files).

#### Chunk 1 — 2026-12-06 (Chapters 1–2 Lean, Rungs 0–1 Controls & `paper.md` Ch. 1–2)

- **Branch:** `genesis-cosmos-atlas-chunk-1` off merged Chunk 0/0.1 `origin/main` (`4936560c97`).
- **Pre-Check:** Ran `python -B atlas/papers/000_genesis/code/verify_chunk0_custody.py --check-callers` on `4936560c97` (`exit 0`, all `2,537` crosswalk rows and `419` caller rows verified).
- **Changeset (`5` new Chunk 1 files added, `3` Chunk 0/custody files updated, `0` baseline legacy files modified or deleted):**
  1. [fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) (`32` public theorems: `19` `[none]`, `13` `[propext]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under both `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
  2. [fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) (`34` public theorems: `17` `[none]`, `9` `[propext]`, `1` `[Quot.sound]`, `7` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under both `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
  3. [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs) & [src/aleph/tests/ported_chapter_controls.rs](../../src/aleph/tests/ported_chapter_controls.rs) (`7` mutation-sensitive unit tests covering `<>` 4-state split, `G3`/`nearCm` `0/27` quotient block, Q12/L6 `6/27` bijective maps on `g=(0,2,1)`, real Unpointed decision-memory JSON census `16`/`13`/`4`/`36`, constructive `Fin n` factorization vs. `first_lost`, `R2L` cost-1 insufficiency & `(2,1)`/`(2,2)`/`(3,2)` & `newRuleAll 0` erasure, and `BypassContact` 4-defeat controls).
  4. [paper.md](paper.md#part-ix-genesis-atlas-ana-003-gen) (Abstract, 8-chapter Executive Map with Chapters 3–8 `[PLANNED]`, Chapters 1–2 `GCA-C1-01..06` and `GCA-C2-01..06` with 5-field headers and explicit `(task, comparison class, cost measure)` triples), [claim_ledger.md](paper_claim_ledger.md) (populated `GCA-C1..C2` rows), and `code/verify_chunk0_custody.py` (historical script, retired 2026-12-27) (`EXPECTED_ADDITIVE_FILES` updated to `14` Chunk 0–1 files).

- **Review replay.** On Lean 4.33.0 both chapters compiled with warnings treated as errors. The dependency census covered all 66 public theorems. The Python controls now evaluate each plugged context against the full instance set, use the diagonal binary fixture, and implement the seven-field contact predicate. All seven tests passed. A separate comparison with Lean agreed on 384 contact-predicate results and 40 finite regimes.

#### Chunk 0.1 — 2026-12-06 (Review Corrections, Per-File Caller TSV, Custody Verifier & Recoverable Rejection Records)

- **Branch:** `genesis-cosmos-atlas-chunk-0-corrections` off merged Chunk 0 `origin/main` (`786d6cfd1f`).
- **Changeset (`3` verbatim rejection records committed, `1` Python verifier + `1` caller TSV added, `5` Chunk 0 `.md` files updated; `0` baseline legacy files modified or deleted):**
  1. **Three wording/preservation corrections:**
     - Split `PGM-031` out of the blanket withdrawal row in docs/refuted_and_open_register.md (historical; not in current tree) into `WITHDRAWN; FINITE DIFFUSION RETAINED` matching `paper/paper_claim_ledger.md` line 144 (SHA-1 pinned in docs/provenance_crosswalk.tsv (historical; not in current tree)).
     - Clarified in Table B that $\neg Z(D(x, y)) \Rightarrow x \neq y$ (`noSameness_ne`) is the contrapositive of diagonal zero ($x = y \Rightarrow Z(D(x, y))$), not of $Z(D(x, y)) \Rightarrow x = y$.
     - Updated [docs/architecture_blueprint.md](docs/gen/architecture_blueprint.md) line 19 from `0 custom declarations` to `0` custom `axiom` declarations.
  2. **Regenerated caller census & per-file TSV:** Re-ran the pinned `10f3346a48` census adding the `"000_genesis"` pattern, emitted docs/caller_impact_audit.tsv (historical; not in current tree) (`419` rows), and reconciled docs/caller_impact_audit.md (historical; not in current tree) with zero area truncation (`354` `editable_active` files across all `28` areas summing to `419` total).
  3. **Committed baseline vs. current-tree custody verifier:** Added `code/verify_chunk0_custody.py` (historical script, retired 2026-12-27) separating Phase A (`10f3346a48` baseline parity) from Phase B (current-tree `2,537`-file preservation and Markdown hygiene checks).
  4. **Mandatory rejection records tracked in Git:** Added verbatim `documentation/grok_passes/` files (`grok_passes_0-4_results.md`, `grok_passes_5_plus_results.md`, `slice_1_tfq_0581_covering_bound.md`) and linked them directly from docs/refuted_and_open_register.md (historical; not in current tree) and [docs/architecture_blueprint.md](docs/gen/architecture_blueprint.md).

#### Chunk 0 — 2026-12-06 (Corpus Census, Architecture Blueprint, Crosswalk, Open Register & Caller Audit)

- **Baseline:** Branched cleanly as `genesis-cosmos-atlas-chunk-0` from `origin/main` at `10f3346a481c132021f9f1745357cba772fbfb43` (`Record why the GRH error budget is paid once (#1025)`).
- **Changeset (`7` new files added under `atlas/papers/000_genesis/`, `0` files modified, `0` files deleted):**
  1. [docs/architecture_blueprint.md](docs/gen/architecture_blueprint.md) — 10-root authorized source corpus table (excluding `education/9_omega_engine_documentation/`), 8-chapter unified `paper.md` outline (`Unpointed` -> WDP), historical target `lean4/` module DAG (`Ch01`–`Ch08` + `Audit`, retired 2026-12-27), historical `code/` layout (retired 2026-12-27), and 6-chunk stop-and-PR schedule.
  2. docs/provenance_crosswalk.md (historical; not in current tree) — Subtree custody summary (`2,537` files, `17,572,063` bytes across `11` top-level entries under `atlas/papers/000_genesis/`) and Chunk 5 cutover checklist.
  3. docs/provenance_crosswalk.tsv (historical; not in current tree) — Deterministic 1-to-1 per-file manifest (`2,537` data rows + header) recording path, legacy subtree, `git_blob_sha1`, byte size, Chunk 5 disposition, target chunk, and rationale.
  4. docs/refuted_and_open_register.md (historical; not in current tree) — Anti-inflation firewall consolidating withdrawn proposals, witnessed refutations (`G3`, `TFQ-0520`, `SnCarrier`, `TFQ-0581`, `TFQ-0570`, five `14/5` CHSH objects, `TFQ-0555`, off-line zeta `s = 3/4`, Gate E), open obligations (`OWE-05`, `02_genesis_original_open`, `S(2)->S(3)`, `15` partial pin `e38945d` seeds, `GEN-WDP-O01..O05`, `OWE-4264`, `OWE-350`, `R7`/`IMG-10`), and `Classical.choice` dependency boundaries.
  5. docs/caller_impact_audit.md (historical; not in current tree) — Full-repo reference census (`395` matching files classified into `347` `editable_active`, `26` `frozen_or_hash_locked`, `18` `internal_000_genesis_other`, `2` `generated_inventory_or_manifest`, `2` `excluded_education_9_out_of_scope`, `1` `internal_000_genesis_tests`), flagging the `16` high-priority Rust/Python/Lean/script callers to update before Chunk 5 cutover.
  6. [claim_ledger.md](paper_claim_ledger.md) — Canonical 5-field claim record schema and reserved `GCA-C1-*`..`GCA-C8-*` bands (`0` premature `DERIVED` claims).
  7. `change_log.md` — This Chunk 0 log.
- **Note on Legacy Subtrees:** All pre-existing files under `atlas/papers/000_genesis/` (`000_u0_eschaton/`, `001_pregenesis_mssn/`, `002_sn_mssn/`, `003_u1_genesis/`, `004_genesis_ongoing/`, `paper/`, `code/`, `docs/`, `lean4/`, `README.md`, `.gitkeep`) were preserved unmodified in Chunks 0–6 and retired cleanly in the Cutover PR (`10f3346a48` blobs indexed in docs/provenance_crosswalk.tsv (historical; not in current tree)).
- **Next Gate:** Review and merge Chunk 0 PR #1 to `main`, then branch `genesis-cosmos-atlas-chunk-1` off updated `origin/main` to begin Chunk 1 (`Ch01`–`Ch02` Lean + finite controls + Chapters 1–2 of `paper.md`).

---

#### Claim Hygiene Summary

1. **What it supports:** Post-cutover steady-state package (`34` tracked files under `atlas/papers/000_genesis/`), `251` Lean 4 theorems (`0 Classical.choice`, `0 sorryAx`, `0` custom `axiom`s on pinned `v4.33.0`), `48/48` 1-to-1 claim bindings, `18/18` Atlas unit tests, and retargeted external Rust/Lake/Python/Markdown callers.
2. **What it does not support:** Modifying any `34` `frozen_or_hash_locked` files, `education/9_*` paths, `dag/taxonomy/` (blocked upstream on `origin/main` by `OWE-18: DER-14801`), or discharging any `13` typed `.openObligation` frontier items.
3. **Narrowest defensible claim:** Cutover replaces legacy subtrees under `atlas/papers/000_genesis/` with the `34`-file steady-state package while preserving every legacy SHA-1 at `10f3346a48` and updating active callers.
4. **Next test needed:** Run `verify_lean4_atlas.py --also-v435`, `verify_atlas_bindings.py`, `unittest`, `verify_chunk0_custody.py --check-callers`, `education/` grammar checks, targeted `cargo test`/`build` + `check_grade_two_receiver`, and safety intersection checks before committing.

## 2026-12-25 — AlephIR silo consolidation: `src/aleph/ir` → `src/alephir`

Mechanical path update only: every `src/aleph/ir` string in `paper.md` and
in the evidence columns of `paper_claim_ledger.md` (`ALEPH-C01`, `AIR-C01`,
`AIR-C03`) now reads `src/alephir`, recording the crate rename of the same
date. No claim text, status, or evidence class changed. A new closing
section in `paper.md` ("AlephIR silo consolidation — architecture and
custody status (2026-12-25)") states the current canonical homes and the
bounded verification state. Full ledger:
`omega_engine/alephir/cleanup_ledger_2026_12_25.md`.


## 2027-01-01 — Two Rules consolidation (TRC)

- TRC consolidation (2027-01-01): principal-owner consolidation appended to `paper.md` (§ Two Rules consolidation), TRC-A01..A11 rows to `paper_claim_ledger.md`, candidate operad/antibody crosswalk appended to `operads_and_antibodies.md` (no new FOP/FAB numbers), and new Lean file `fm/lean/Aleph/TwoRulesConsolidation.lean` (TR-017 general separation + finite example, W/A/U status, TR-016 example, TR-018 two-status theorem, E/R countermodels, decoder composition). No existing claim changed or removed.

## 2027-01-01 — TRC repair (PR #1979 review)

- TRC repair (2027-01-01, PR #1979 review): corrected the refinement statement in `paper.md` (replacing `p` by `d` is a refinement iff `ker(d) subset ker(p)`; not necessarily a refinement; TR-017 and a three-state negative control checked). `TwoRulesConsolidation.lean` deduplicated onto the canonical owners (`Aleph.Obstruction` predicates, `Aleph.Refinement.factors_trans`, `Aleph.Discovery.Pfp` vocabulary); the Boolean-flag `statusFor` was replaced by `statusOfSearch` / `statusOfCoveringSearch` bound to `AlephCore.ExecutableObstructionSearch.findObstructionList` (soundness/completeness), so `certifiedAbsent` requires a coverage proof; `demand_change_keeps_original_obstruction` downgraded to an explicit scope fence (tautology); the R countermodel replaced by the three-state `resultTable` (minimal); E separation now owned by `FutureFaithfulCompression.enablement_not_faithful`. Ledger rows TRC-A04/A05/A07/A08/A09 corrected; crosswalk rows in `operads_and_antibodies.md` updated; `paper_lean_reference_map.yaml` gained the retained TRC entries. Lean verified standalone against its import closure (Lean 4.35.0, exit 0; axiom profile unchanged for retained theorems).
