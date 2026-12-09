# Grok Cosmos handoff

Revision read: `8719c7fdefbd94d23939c9a26d1910395d2e36c8`.

This is intake. Nothing here was assembled, compiled, or published. Historical checks are names in the sources. They were not rerun. Semantic review of the four roots is partial. A partial review is not a complete review.

## What the Cosmos already contains

The paper tree `atlas/papers/000_anomalon_cosmos/` is a reading path from a two-byte mark to later programmes. `README.md` lines 5–7 and 26–32 name the owners:

- `ANA-000-PREGEN` holds the mark `<>` (`3C 3E`), the conditional bridge to `beginningBill`, and the open occurrence license `OWE-05`.
- `ANA-001-SN` holds `S(n)`: reporting towers, capacity, and the arithmetic ladder. It is not `MSS-N`.
- `ANA-002-MSSN` holds the MSS-N atlas, the ascent triad, and the finite horizon.
- `ANA-003-GEN` holds the eight-chapter `GenesisAtlas`.
- `ANA-004-WDP` holds the Witnessed Difference Programme, edition 2.4.5 in the README's words, including cochains, presheaves, and `Layer8Fda`.
- `ANA-005-LGGR` holds Local Green, Global Red.
- `ANA-006-COGOPS` holds cognitive operations, institutional warrant, and inquiry.

The same README says claims hold on `Terms`, `holds_on`, and `supplies_terms`, and that four layers stay separate: formal distinction, structural obstruction, operational specification, and performed witnessing.

Live Rust for the programme is the crate `engine_wdp` at `code/rust/wdp/`. Lean for the Init-only spine lives under `fm/lean/AnomalonCosmos/`, as the README states at lines 100–102. `ANA-004-WDP/lean4/` is described there as a separate Lean 4.35 plus Mathlib pin, not part of that Init-only build. This intake did not run Lake or Cargo, so those build claims stay as the README's record.

Registration is data, not a filename. There is no `lakefile.lean` or `lakefile.toml` whose package name is `AnomalonCosmos`. `fm/lean/lakefile.toml` line 1 names package `Eschaton`. Line 3 `defaultTargets` is `CosmosCheckpoint`, `SpineReplays`, `U1Foundations`, `GenesisFoundations`, `GenesisPrototype`, `U1ContactChecks`, and `LegacyU1Imports`. `AnomalonCosmos` is not in that list. Lines 637–639 register `[[lean_lib]]` name `AnomalonCosmos` with `srcDir = "AnomalonCosmos"`. Roots at lines 640–671 include `CosmosSpineChecks`, `Beginning`, `ZeroEquivalence`, `ObsDescent`, `Minimality`, `MinimalSeparation`, `PrimitiveDifference`, `Apartness`, and `ApartnessSchemaPrices`. The repo-root `lakefile.toml` line 1 names package `omega_codex`. Lines 1737–1740 register the same library name with `srcDir = "fm/lean/AnomalonCosmos"`. That library is not a default target of `omega_codex`. A different package, `«LGGR»`, has its own file at `fm/lean/AnomalonCosmos/LGGR/lakefile.lean`. `fm/lean/AnomalonCosmos/PrimitiveDifference.lean` lines 9–10 say a refusal register is an added transition specification, not a consequence of S2. It is a Lean root, not a Cargo target.

The derivation estate is `dag/derivations/` plus the generated files `dag/derivation_dag.json`, `dag/codex_spine.json`, and `dag/taxonomy/summary.json`. Those three generated files sit outside `dag/derivations/` and outside the corpus row set. They were counted, not reread node by node.

## Best existing implementations

Use these, in this order, because the sources name them as owners:

1. `atlas/papers/000_anomalon_cosmos/README.md` is the reading index at this revision.
2. `CLAIM_LEDGER.md` is the claim-to-Lean-to-Rust table for `ANA-000` through `ANA-004`. Its header is still pinned, in its own prose, to commit `0f84e12180488bcec74f097e903b8b11d2851739`.
3. `engine_wdp` (`code/rust/wdp/Cargo.toml`, 152 lines, read whole) is the live WDP crate. `autobins`, `autoexamples`, and `autotests` are false. The lib path is `lib.rs`. Registered bins are `obl04_correspondence`, `coda_cli`, `dda_gate`, `ddc_parse`, `genesis_extension`, `operad_mcp`, `wdp_guarded_history`, and `wdp_guarded_search`. Registered tests are `test_finite_routing`, `test_question_preserving_encoding`, `wdp_discriminating_e2e`, and `reconstruction_certificate_guard`. Twelve `[[example]]` targets are named in the same file, including `question_preserving_encoding`, `genesis_construction`, and `prime_rosetta_report`. A file under `tests/` or `bin/` is not registered unless one of those tables names it. None of those targets was run.
4. `code/rust/core/types/ddc_op.rs` is the alphabet `{E, R, C, I, Λ, D, M, T}`. The file says it is the only definition in the Rust workspace and that a letter does not mint authority (`AuthorityEffect: None`). This file is outside the four corpus roots. It was read through its tests.
5. `code/rust/wdp/ddc/agent_contract.rs` is the packet verifier. It checks an F2 cochain. It is not a second alphabet.
6. `dag/derivations/owe_05_occurrence_license/README.md` is the open-license dossier. It was read through the six-month decision.

Do not start from archived copies under `ANA-004-WDP/docs/03_deletion_and_archive/` when `engine_wdp` already has the live module. Do not start from the MUB runner when the task is the Cosmos spine.

## Shortest working assembly route

Stay on the running pair `(x, y)` that the README draws in section 4. The pair shares an old report and splits the answer. At pre-genesis the pair is `("<>", Bool, id)` against `("<>", Unit, const false)`. At WDP the pair is the anchored cochains `[0,0,0]` and `[1,1,1]`. The ledger's section 2 names the same pattern.

The shortest route a later builder can walk, without new code, is:

1. Quote the mark and the open license (`OWE-05`).
2. Use the conditional bridge only when `Licensed` terms are supplied.
3. Carry the pair into `S(n)` without identifying `MSS-2` with `S(2)`.
4. Require a `C^0` anchor before `question_preserving_encoding` will separate `value_at_zero`.
5. Stop on `Layer8Fda` when the external grant is missing.

The shortest live Rust surface already named by `ANA-004-WDP/README.md` lines 234–238 is four steps inside `engine_wdp`, carrying `(hist_x, hist_y)` from ANA-003:

1. `question_preserving_encoding.rs` and `engine_cochains.rs`: unanchored `C^1` differences coincide, and `Task::ValueAtZero` splits `x = [0,0,0]` from `y = [1,1,1]`. `check` is at `question_preserving_encoding.rs:122`. `encode_cochain` is at line 145.
2. `presheaf.rs`: `solve_observer_descent` at line 107.
3. `coda/pipeline.rs` lines 19–27 and `coda/layer8_fda.rs`: `evaluate_coda_pipeline` calls `evaluate_coda_pipeline_with_grant(problem, None)`. `Layer8Fda::evaluate_with_grant` lines 35–36 refuse a supplied grant because the external verifier is unavailable.
4. `authority_gap.rs` `TraceRecord::canonical_bytes` at line 79, and `genesis_report_runtime.rs` `evaluate` at line 545, which the README says returns `Decision::Collision`.

Profile B in that README, the paper-adapter binary `evaluate_wdp_functionals`, is not a target of live `code/rust/wdp/Cargo.toml`. The paper adapter package is `wdp_finite_witness` (`ANA-004-WDP/code/rust/`). It does not declare `coda`, `question_preserving_encoding`, or `genesis_report_runtime`. `omega_wdp` survives as an alias of `engine_wdp` at `code/rust/anomalon/crates_rs/omega_engines/Cargo.toml:27`. `code/rust/wdp/lib.rs` lines 105–112 still host `coda`, `ddc`, and `prime_algos` inside `engine_wdp`. Paper controls at `lib.rs:418-423` are `cfg(test)` modules, not runtime APIs.

`CONSTRUCTION_QUEUE.md` tasks A1 through A10 are that route, written as checks rather than as patches.

## Exact interfaces and files to connect

- Mark and license: `PreGenesisOwe05Bridge` and `engine_wdp::paper_derivation_controls::pregenesis_owe05_slice`, as `CLAIM_LEDGER.md` `AC-00-03` and `AC-00-04` name them.
- Difference that is not identity: `engine_wdp::difference` and the Lean names `OmegaCodex.ZeroEquivalence` and `ObsDescent` in `AC-00-05`. The ledger says sameness does not entail equality.
- Report collision: `engine_wdp::genesis_report_runtime` and `engine_wdp::question_preserving_encoding` (`AC-01-09`, `AC-04-11`).
- Gluing: `engine_wdp::presheaf` and `DER-52` (`AC-03-01`).
- Authority: `engine_wdp::coda::layer8_fda::Layer8Fda` and `engine_wdp::authority_gap` (`AC-04-10`).
- Alphabet versus contract: `DdcOp` in `code/rust/core/types/ddc_op.rs` and `agent_contract.rs` in `code/rust/wdp/ddc/`. `ACTIVE_OPERATIONS` at `agent_contract.rs:17` is `E, R, I, M, T`.
- DDC parser: `engine_wdp::ddc::DdcTapeParser::parse_jsonl` at `code/rust/wdp/ddc/parser.rs:460`, re-exported from `ddc/mod.rs:20`. Bin `ddc_parse` is a `[[bin]]` at `Cargo.toml:134-136`. The parser body was not executed.
- CODA: `engine_wdp::coda::evaluate_coda_pipeline` at `coda/pipeline.rs:19-21`. Bin `coda_cli` is `Cargo.toml:126-128`.
- Prime algorithms: `engine_wdp::prime_algos::PrimeDescentCoordinator::execute_descent` at `descent_engine.rs:44-49`. `descent_engine.rs:3` says Prime 002 permit/terminalization is not implemented in that file. A supplied grant returns `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE` at lines 59–62. The receipt sets `terminal_status` to `DIAGNOSTIC_ONLY` and `laws_passed` to false at lines 89–93. Example `prime_rosetta_report` is registration only.
- Twin primitives: `omega_ooutwire_primitives` and `engine_wire_primitives`, both dependencies of `engine_wdp`. The estate inventory says their `Event` types are nominally distinct. That inventory was written at an older commit. The current Cargo file still lists both crates. This intake did not diff every module of the pair.
- LGGR on disk is `code/rust/lggr/` package `lggr_derivations`, not the path `omega_engine/crates_rs/omega_local_green_global_red_lggr` named by `ANA-005-LGGR/README.md` lines 41–44. That path is absent here, and no workspace package is named `omega_epk`. Do not treat `selectors.rs:2` as a fresh compile result. The parent README's build-error sentence stays a historical note.

## Which existing checks cover those joins

The ledger names these historical checks. This intake did not run them:

- `pregenesis_owe05_slice::pregenesis_running_pair_x_vs_y_shares_report_but_splits_answer`
- `wdp_discriminating_e2e::cosmos_spine_checks_cross_language_parity`
- `wdp_discriminating_e2e::explicit_refusals_der52_three_window_frustration_and_external_grant`
- `engine_wdp --test reconstruction_certificate_guard`, recorded as four passed in the ledger at its older snapshot
- `ddc_op.rs` unit tests, which were read and not executed

`code/rust/wdp/Cargo.toml` sets `autotests = false`. A file under `tests/` is not, by itself, a check that runs.

## Which new glue, if any, is needed

No new glue is required to point a builder at the existing pair, the F2 refusal, and the grant refusal. New glue would be required only for work this queue postpones: ledger rows for `ANA-005` and `ANA-006`, a non-F2 DDC contract, a reconciled spine-assignment census, and a Gemini / free-OpenRouter / Fugu Max seat inside the MUB runner. Those are extensions in `CONSTRUCTION_QUEUE.md`. They are not the first hour.

## A practical first-hour assembly sequence

Follow `CONSTRUCTION_QUEUE.md` task A10. Read the README sections that state the spine and the pair. Read the ledger rows for the mark and for `Layer8Fda`, and keep the ledger's narrower header in view. Read the Cargo flags before assuming a test runs. Trace one pair from the mark to the anchored cochain. Stop at `OWE-05` and at the missing external grant.

## The next useful extensions

`CONSTRUCTION_QUEUE.md` section Extensions. The useful ones are ledger rows for LGGR and cognitive operations, the still-open occurrence license, a provider mix the MUB runner does not have, a non-F2 contract, and an explanation of which DAG nodes lack a spine assignment. None of those is a ceiling on later work. None of them is done here.

## Integrated picture

The programme starts from a mark that is recognized and from terms that are not yet supplied. `README.md` lines 13–21 say the bytes give exact frame recognition and do not give a carrier, endpoints, an orientation, or an occurrence. Parties then supply a host, a scope match, a carrier, a Boolean report with unique fibers, a difference map, a zero predicate, and retention conditions. From those supplied terms the conditional bridge builds a beginning bill. `OWE-05` is the statement that the license for that supply is still open. The dossier README says the same thing in its own words: receiving `3C 3E` does not by itself entitle the parties to one unordered occurrence with two ends.

`S(n)` then asks what a report tower can separate, and where a signed prime sum stops. `MSS-N` is a different atlas. The README and the ledger both say `MSS-2 = S(2)` is refuted. Genesis carries the pair through gluing, a signed Bell bound, and an authorization triad. WDP is the live cochain, presheaf, and authority crate. LGGR and cognitive operations sit on the README's path as later libraries: local checks that do not settle the global circuit, and institutional warrant around embedded observers. The companion swarm in `experiments/anomalon` is cited beside that path. The citation is not a derivation into `ANA-006`.

Host resources stay on the checker side until a construction uses them. The spine's rung R3 says host `Nat` indexes iteration and host `List` carries histories (`dag/codex_spine.json`, rung R3, field `missing`). That is a price on the host, not an object-level claim that the Cosmos derived the naturals from nothing.

## Terminology crosswalk

`Terms`, `holds_on`, and `supplies_terms` stay the canonical identifiers. Nothing was renamed.

The exact phrase “before admission and demand” was not found as one term. It is not a rename of `Terms`, `holds_on`, `supplies_terms`, or `OWE-05`. Nearby wording stays separate:

- `ANA-000-PREGEN/paper.md` line 14 says “before handing over a checkable witness of one occurrence”. `README.md` line 15 says “before handing over a checkable witness that a difference matters”.
- In that paper, demand is a transition-table field. Failed demand is distinguishing endpoints and inhabiting `beginningBill`. The paper says that field is met by explicit caller `Terms`. The external semantic license stays open (`paper.md` around lines 33–37).
- `FIRST_50_STEPS.md` line 217, step 40, admits B10: “A demand: this pair is to be kept apart.” Line 266 bills B10 as demand with catalog “none: DER-92 `require`, no tag.” Line 120 says demand, schedule, carrier growth, price ledger, and tie selection are supplied from outside the state. Line 126 leaves a source of demand from inside open (`OWE-07`, `OWE-13`). B10 is not `OWE-05`.
- `dag/terms_ledger.md` line 113: catalog key `pg_r_gap_diamond_to_root_terms`, supplier `OWE-05`, status `OPEN_PROOF_OBLIGATION`, one node holding, rung `R1`. `OWE-05` is not labeled B10 demand. This ledger file sits outside the four corpus roots.
- `ANA-003-GEN/education/foundations/this_repo.md` line 60 is a different definition, `PGW-ADMISSION-BEFORE-DISTINCTION`: distinguishability of `<a>` and `<ab>` is not evaluated before admission. The node file behind that pointer was not opened. Line 61, `PGW-ABSENCE-OF-RULE-NOT-IDENTIFICATION`, says absence of a distinguishing rule is not itself an identification. That is also a different definition.
- Archived DDC prose that records a refusal before admission is a third sense. It was not tied to B10 or to `OWE-05`. The live contract is `agent_contract.rs`.
- Later stake demand: `dag/derivations/witnessed_difference/README.md` lines 42–47, `OWE-21`, discharged by `DER-14851`. That is not ANA-000's failed-demand row.

Other distinctions, with the spans that were opened:

- The labels “absence of witnessed difference” and “witnessed nullity” were not found. They are not introduced here. What is named, at `provenance/cosmos/cosmos.md` lines 544–553 and `DifferenceVocabulary.lean` lines 17–41, is four conditions: `NoSameness` is `¬ Z (D x y)`; `Nothingness` is a nonempty offer on which every offered comparison is zero; `Sameness` is `Z (D x y)`, called a relative indistinguishability under this comparison; Identity is `x = y` in the host. `Ch01_GroundAndDiff.lean` lines 71–80 match those definitions. `sameness_does_not_entail_eq` is at lines 111–114 of that chapter. `AC-00-05` is the ledger's separate statement that sameness does not entail equality.
- The phrase “erasing transformation” was not found. `ZeroRelation` at `DifferenceVocabulary.lean` line 18 is `R → Prop`. `cosmos.md` lines 553–554 say it records which readouts count as zero and does not delete the readouts or the points. `ANA-003` paper prose calls `Z : R → Prop` a predicate, not an erasing operation. A different erasure, of a current separation or of a merger, is not this predicate.
- Indistinguishability under `IsApart` is an equivalence in `Apartness.lean` (structure at line 55, `indist_refl` at line 67). `orientations_differ` at line 207 keeps orientation data distinct from that indistinguishability. The running `(x, y)` pair is the report-level witness that a shared report can split the answer. That pair is not the `Apartness.lean` theorem.
- Specification versus performed witnessing: `README.md` line 7 keeps four layers. `Beginning.lean` lines 17–20 say the module is formal distinction throughout and that nothing there is an operational specification or a performed witnessing. `ANA-000-PREGEN/paper.md` lines 16–20 assign operational specification to `receive` / `acceptsIndexed` / `Licensed` and performed witnessing to executing `evaluate_pregenesis_offer`, and still cite `Beginning.lean` as the formal target. Those two texts agree only as a split across artifacts. This intake does not turn a ledger sentence into a fresh receipt.
- The exact pair “operational policy” was not found under `dag/derivations/01_pregenesis`. The checked contrast is a static relation versus an added update. `PrimitiveDifference.lean` lines 9–10: a refusal register is an added transition specification, not a consequence of S2. `d1 ∘ d0 = 0` is a cochain law. A letter in `DdcOp` or a route in `Layer8Fda` is an operation on a packet. The alphabet file says emitting `T` records a terminal status and does not mint authority.
- Lean's `Type`, `Prop`, and `Nat`, and Rust structs, are host resources. `codex_spine.json` rung R1 lists Lean's host logic as admitted (`OWE-01`), not as an object the floor derived. `dag/terms_ledger.md` lines 7–9: one row is one key of the terms catalog; a supplier node `supplies_terms`; the count of nodes is how many list that key in `holds_on`. Identification is the key string.

## Survey items

Each item is marked against this revision.

- Estate inventory may be partial or sampled. **Corrected, and the partial character remains.** `ESTATE_INVENTORY.md` lines 10–14 pin the baseline to `0f84e121`, not to `8719c7fd`. At this HEAD, `git ls-files` counts are atlas 5720, `dag/derivations` 11416, `fm/lean/AnomalonCosmos` 706, `code/rust/wdp` 419, total 18261. The inventory's base table says 3617, 11412, 698, and 416 at the older commit. Its later sentence that the post-merge atlas tree is 5720 matches the current atlas count. The other three roots do not match that older table. The inventory is a historical sample relative to this HEAD.
- Taxonomy summary and generated spine counts may differ. **Verified as a difference of objects, and corrected as a match of two of the three records.** `dag/taxonomy/summary.json` says `canonical_nodes` 4802 and `canonical_edges` 11231. `dag/derivation_dag.json` has `nodes` length 4802 and `edges` length 11231. `dag/codex_spine.json` has 7 rungs, 7 bands, and 3401 assignment keys. Its basis text says no theorem was re-reviewed for the 2026-11-12 sort. 4802 and 3401 are not reconciled here.
- Some paths predate the latest consolidation. **Verified.** The ledger and the inventory still name commit `0f84e121` inside a tree whose HEAD is `8719c7fd`.
- `OWE-05` may still be open. **Verified.** `README.md` line 155 and the owe-05 dossier opening both leave the external license open. The conditional bridge is preserved. It is not a closure.
- The DDC agent contract may check only a particular F2 case. **Verified.** `agent_contract.rs` lines 1–6 and 17, and the refusal when `coefficient_ring` is not `F2`. `ACTIVE_OPERATIONS` is `E, R, I, M, T`. The alphabet in `ddc_op.rs` also has `C`, `Λ`, and `D`. The header says carrier-changing operations route to `OracleNeeded`.
- The existing MUB runner is not already the Gemini / free-OpenRouter / Fugu mix. **Verified.** `run_swarm.py` (185 lines, read whole) lines 17–31 list seats `astra` (`gpt-6.2-astra`), `fugu` (`fugu-ultra-v2.0`), `groq`, `deepseek` (OpenRouter), `sonnet_router` (OpenRouter `anthropic/claude-sonnet-5.5`), `sonnet`, `kimi` (NVIDIA), and `nemotron` (NVIDIA `nvidia/nemotron-3-ultra-550b-a55b`). There is no Gemini model, no `gemini-4-hydrogen`, and no `fugu-max`. The fourth tuple field is reasoning effort, not the token cap. Token caps in `request_for` are 24576 for `astra`, 16384 for `fugu`, 8192 for `groq` and for `nemotron`, 10000 for `sonnet`, and 16384 for the other chat seats. The file does not write a price. HTTP 402 in the nearby README is a status code, not a written price, so freeness is not inferred from that runner. A different sentence, `experiments/anomalon/README.md` line 32, names an opposition panel whose description includes `fugu-max`, Nemotron “on OpenRouter free & NIM”, `nvidia/nemotron-3.5-lightning:free`, and `fugu-ultra-v2.0` timeout receipts. That sentence is about `EXTERNAL_OPPOSITION_REVIEW.md`. It is not `run_swarm.py`.
- Architecture records distinguish deposited sources, active Rust, and copied or unwired components. **Verified in the inventory's own sections.** Group A is the Init-only Lean spine. Group B is the executable Rust crates, with `engine_wdp` named. The twin-crate section keeps both primitive crates because the types do not unify. `omega_codex_kernels` is recorded as retired. Archived DDC text under `source_archive` is not the live `agent_contract.rs`.

## Contradictions kept

- `CLAIM_LEDGER.md` line 3 stops the unified ledger at `ANA-004`. `README.md` line 5 includes `ANA-005` and `ANA-006`. Both files are in this revision. Reading the README last does not erase the ledger header.
- Taxonomy and DAG agree on 4802 nodes. The spine has 3401 assignments. Both counts stand.
- The inventory's older path counts and this HEAD's `git ls-files` counts both stand. They are counts at different commits.
- `DdcOp` has eight letters. The agent contract activates five and refuses a non-F2 ring.
- `ANA-004-WDP/README.md` lines 230 and 263–269 say `reconstruction_certificate::check` accepts `diag(1, -1)`. `code/rust/wdp/tests/reconstruction_certificate_guard.rs` lines 4–9 say non-Toeplitz `diag(1, -1)` is rejected with `NotIsometric` under companion transport, while other indefinite forms are accepted. `CLAIM_LEDGER.md` `AC-04-08` agrees with the rejection wording. The Rust checker was not executed. Both sentences stay.
- `ANA-005-LGGR/README.md` is a table of volumes I–VII and also says “six” deposit directories (line 75). Directory `080_lggr_viii_online_streaming_discovery_and_runtime_gluing/` is on disk and is not in that reproduction table. The parent README line 94 (tree comment) and line 119 say volumes I–VIII. Those counts are not averaged.
- `ANA-005-LGGR/README.md` lines 41–44 name package `omega_epk` at `omega_engine/crates_rs/omega_local_green_global_red_lggr`. That path is not in this worktree. `code/rust/lggr/` package `lggr_derivations` is the tree that is present. The parent index does not mark it green.
- `README.md` line 103 groups `auth_incompleteness` with retired `omega_codex_kernels` as excluded from live bindings. Kernels have zero tracked files. `auth_incompleteness` is still a workspace member. Membership and “live binding” are not the same claim.
- `ANA-003-GEN/README.md` still titles itself `atlas/papers/000_genesis/`. The file on disk is `atlas/papers/000_anomalon_cosmos/ANA-003-GEN/README.md`. The historical path stays an alias.

## Coverage

Corpus rows: 18261 paths, one per tracked file under the four roots, at revision `8719c7fdefbd94d23939c9a26d1910395d2e36c8`.

Distinct content identities (git blobs): 17047. Duplicate paths beyond the first copy of a blob: 1214, in 722 groups. Each duplicate path keeps its own role and points at the shared blob.

Unique substantive sources, defined here as distinct blobs whose role is documentation, code, proof, test, or notebook: 11747. That is a role filter, not a claim that those blobs were read.

Fully reviewed: 11. They are `README.md`, `CLAIM_LEDGER.md`, `ESTATE_INVENTORY.md`, `ANA-000-PREGEN/paper.md`, `ANA-003-GEN/README.md`, `ANA-005-LGGR/README.md`, `ANA-006-COGOPS/reading_guide.md`, `ANA-004-WDP/code/rust/README.md`, `dag/derivations/owe_05_occurrence_license/README.md`, `dag/derivations/witnessed_difference/README.md`, and `code/rust/wdp/Cargo.toml`.

Partially reviewed: 33. Seven are archives whose member names were listed and whose members were not extracted or executed. The other 26 are files where a header or a cited span was read and the rest of the file was not. `agent_contract.rs` (1214 lines), `Beginning.lean` (lines 1–200 of 410), `lib.rs`, the CODA and Prime signatures, and `ANA-004-WDP/README.md` are in that partial set. A partial row is not a complete review.

Inaccessible: 118. These are PDF and other binary rows whose bytes were not interpreted. No Git LFS pointer blobs were found among the small objects that were checked.

Not yet interpreted: 18099.

Continuation position: the first `not_yet_interpreted` row in corpus order is `atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/code/.gitkeep`. `ANA-000-PREGEN/paper.md` has now been read whole, so it is not the resume point. The next useful unread markdown on that reading path is `atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/docs/pre_genesis_sources_and_listed_history.md`. Resume there. Do not restart the skeleton. Semantic review of the four roots remains partial.

`dag/derivation_dag.json` was parsed for lengths only. Its node texts were not reviewed. `dag/codex_spine.json` was counted and its first rungs were read. Later rungs were not a full semantic review.

## Intake swarm

Eight workers. Six of them are external model calls made from the parent process so API keys never enter a subagent transcript. Two are local readers. Worker ids: `w1-gemini`, `w2-hydrogen`, `w3-nvidia-nemotron`, `w4-openrouter-nemotron-free`, `w5-fugu-max`, `w6-fugu-ultra-v2`, `w7-lean-rust-reader`, `w8-interface-reader`. Non-secret receipts are in `experiments/grok_cosmos_intake/receipts/swarm_receipts.json`. Those readings are intake evidence. They are not nodes of `dag/derivation_dag.json`. A failed seat has no invented response id.

Each external call requested 32768 output tokens first. Every seat that returned HTTP 200 accepted 32768. `gemini-pro-latest` returned HTTP 429 at 32768, then at 16384, and then at 8192. Those 429 responses are quota failures. They are recorded because the error text mentions tokens. They are not the accepted cap.

- `w1-gemini` returned text from `gemini-3.5-flash-lite`, HTTP 200, accepted 32768, response id `uM4Xa8jXMtOfytMP6NSVgAI`. Earlier attempts on this seat, kept in the same receipt: `gemini-2.5-pro` at 32768 returned HTTP 404 (no longer available to new users); `gemini-3.8-flash` at 32768 returned HTTP 503 (high demand); `gemini-2.5-flash` at 32768 returned HTTP 404 for new users; `gemini-pro-latest` returned HTTP 429 at 32768, 16384, and 8192 (free-tier quota exceeded for `gemini-3.1-pro`). `gemini-3.5-flash-lite` is the model the `gemini-2.5-flash` 404 named, and it is on the authenticated model list. Hydrogen stayed `gemini-4-hydrogen`.
- `w2-hydrogen` used `gemini-4-hydrogen`, HTTP 200, accepted 32768, response id `qcsXa9OEEfn8wbUP1dmlOA`.
- `w3-nvidia-nemotron` used `nvidia/nemotron-3-ultra-550b-a55b`, HTTP 200, accepted 32768, response id `chatcmpl-cfcd714a-8d64-4e6c-b501-d1afc802fc39`.
- `w4-openrouter-nemotron-free` used `nvidia/nemotron-3-ultra-550b-a55b:free`, HTTP 200, accepted 32768, response id `gen-1796721577-HPFi9oIWlTHfp3dooeUW`. The authenticated model list recorded prompt price `0` and completion price `0` for that id.
- `w5-fugu-max` used `fugu-max`, HTTP 200, accepted `max_output_tokens` 32768, response id `resp-71554125fbd7`.
- `w6-fugu-ultra-v2` used `fugu-ultra-v2.0`, HTTP 200, accepted `max_output_tokens` 32768, response id `resp-b57f73c05d0f`.

`w7-lean-rust-reader` and `w8-interface-reader` did not call a provider. Their notes are local file readings. No Fugu seat was called a second time. Provider prose was not used to overwrite a source span. Hydrogen's short packet marked one survey item as not in that packet; this handoff keeps the file verdict that the ledger and the inventory still name commit `0f84e121`. Fugu Max's short packet did not contain the running `(x, y)` pair; this handoff keeps that pair from `README.md` and `CLAIM_LEDGER.md`.

The estate swarm cited by the README is `experiments/anomalon`, including `experiments/anomalon/swarm/`. From `experiments/anomalon/swarm/README.md` (20 lines) and `experiments/anomalon/README.md`: claim handling is existing (claim verification and a claim ledger, swarm README lines 7 and 12). “A small recursive update with stasis” and “recursive improvement” are stated (swarm README lines 18 and 20). The label “self-updates” is not in that file, so that label is not marked existing. Workers, observations, memory, prompts, routing, and evaluators are not stated in those two READMEs, so they are proposed, not existing. Institutions are not stated as swarm contents. `experiments/anomalon/README.md` line 82 marks `experiments/pfp/institutions/` absent on disk. Institutional warrant on the paper path is `ANA-006`, which is a different tree. The citation of the companion is not a derivation into `ANA-006`.

## Content identities

Semantic review of the four roots is partial. A partial review is not a complete review.

The handoff hash is SHA-256 of this file's bytes before the heading `Content identities`. The identity section is excluded because writing the hash into the file would change a hash of the whole file. The other four outputs are hashed as whole files. Hashes are hex SHA-256.

- `GROK_COSMOS_HANDOFF.md` body, excluding this section: `c21ce65b9e9733bd6dfa4c8eb912f9a2c56580e366ff312c5f372f7dda8ee629`
- `STAR_MAP.md`: `5918c0e2ae2b8bf71ac33e75a71da0c698d704babb0655523dd4c9185b575096`
- `STAR_MAP.json`: `453ad2966db4f7d7077c6a7945b0c5a7b574be4cec3285ed4772c065029d355c`
- `CORPUS_REVIEW.jsonl`: `586b61bb766e292309a3b901753a2235bae4104f83b3d2f9084d428575a31277`
- `CLAIM_AND_INTERFACE_INDEX.jsonl`: `26b17323cdc4866ad1a6d429841797993a038f533db1929d44e8c954c517882d`
- `CONSTRUCTION_QUEUE.md`: `bd6079c33785cccb3cb69a4851fcc21839965166954b0cbbd8edfbefe43d785f`
