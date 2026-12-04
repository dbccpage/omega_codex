# MSS evidence ledger: what the PFP level engine and reach ledger record for each of the 101 MSS levels

Legacy source: `PFP@8050c66900899771766f33e8f5fdd200b7dd9120` (read-only; written `PFP@8050c66:path:line`). Omega paths are at `f74d69d`, the main commit this file was written against. Scope: the three documentation slices PFP-29#1, PFP-33#1 and PFP-38#0, merged into one ledger as the wave 3 plan asks (`research/integration/legacy_2026-11-10/PLAN.md:159`: "One MSS evidence ledger in place of three ... It extends the `level_NN.md` evidence_grades and does not attach to DER-73").

What this file is. Every Omega level file `education/3_minimal_symbol_systems/levels/level_NN.md` carries evidence metadata in its frontmatter (line 9 of each file). This ledger adds, next to that metadata and keyed by level, what the PFP level engine (v1 grade table and v2 evidence bundles) and the PFP reach ledger record for the same level. It does not run a second grading, does not change any `level_NN.md` file and does not change the Omega flags. It adds no DAG node, no Lean module and no formal claim. No row of it is a reach claim, a derivation claim or a lift claim for any level.

## Pinned legacy files

| File at the pin | sha256 of the bytes at 8050c66 | Used for |
| --- | --- | --- |
| `pfp/infrastructure/tower_evidence/level_engine/v1/bindings/generated/grade_table.json` | `ca5ea33cfc050db76d53ff92060eec40ee97b6c7c9f35b0cb15b86f5391539fd` | answer type, evidence ceiling, caps, native share, status (column `g:` gives the line of the row's `challenge_id`) |
| `pfp/infrastructure/tower_evidence/level_engine/v1/bindings/generated/qlevels.json` | `82af3272ae4f7d31484a66565cf63b7bebefeb996d2326cde2aeb5f48142fb57` | quick-win sealed-witness registrations (column `q:` gives the line of the entry's `level`) |
| `pfp/infrastructure/tower_evidence/level_engine/v2/bundles/INDEX.json` | `e9ada6351d2f675ff2bf7a9fe070048becd674d66a8cb976d23ac0fca02844ae` | v2 pins: per challenge, the sha256 of its bundle, `*.evidence.json` (schema `challenge-evidence/2`) and `*.loss.json` (column `i:` gives the line of the challenge's entry) |
| `pfp/infrastructure/tower_research/reach/data/v1/ledger.jsonl` | `702699af253176754de43c2cf2a31dce205a01db15e5d810abcc83395eeb8f35` | reach rows, one line per (carrier, level) (column `l:` gives the line) |
| `pfp/infrastructure/tower_research/reach/data/v1/derived/numbers.json` | `b7dd5b1f25aff706c814e9061ff5fb5334639a18b391f117dd837c994b0ff016` | T, C, A, D per carrier |

The ledger.jsonl hash recomputes to the `ledger_sha256` that numbers.json records (`PFP@8050c66:pfp/infrastructure/tower_research/reach/data/v1/derived/numbers.json:80`).

## What the labels mean

These definitions are binding for every row below.

- **`EXPECTED`** (v1 `status`, v2 `status`): every fixture verdict of the record agrees with the harness's frozen prediction for that fixture. It is agreement with frozen predictions. It is not a reach grade, not a correctness grade for the level, and not evidence that the level's capability was derived. The grade table says so itself: "reach grades are the receiving side's and are not written here" (`PFP@8050c66:pfp/infrastructure/tower_evidence/level_engine/v1/bindings/generated/grade_table.json:3`).
- **Evidence ceiling `LHB` (`LEAN_HARNESS_BUILD`)**: performed witnessing. The harness generated Lean theorems named `pos_*`, `own_neg_*` and so on, each of which decides one fixed fixture by `decide` (for example `FlowCertificate.pos_zero_gap : zeroGap net_pos = true := by decide`, `PFP@8050c66:pfp/infrastructure/tower_evidence/level_engine/v1/payload/flow_certificate/lean/FlowCertificate.lean:94`), and built them. It is instance-level: it records that one input was decided, not a Lean statement of the level's capability.
- **Evidence ceiling `CMP` (`COMPUTED`)**: performed witnessing by harness computation on the fixtures, with no Lean.
- **Evidence ceiling `LCS` (`LEAN_CITED_FROM_SEALED_REPORT`)**: the record cites theorem names and their axioms from a sealed axioms report of another repository; nothing is rebuilt. All 13 such records are `repo_content` rows.
- **Answer type** `M`, `D`, `A`: `M` means the record's value clauses are decided outside the grammar (each such clause carries a `CAP-SUPPLIED` cap); `D` means every clause is decided by derivability over the fixtures; `A` is the single apparatus record (`bare_inscription`, level 0). Declared and computed answer types agree on all 108 v2 records.
- **Caps**: the number of `CAP-SUPPLIED:*` caps, that is clauses whose value is supplied (decided outside the grammar). No record carries a cap of another kind.
- **Clause census** `d/c/a`: v2 `clause_census` counts of `derivability` clauses (the verdict changes on at least one fixture), `decoded` clauses (the verdict changes on none; these are the supplied values) and `apparatus` clauses.
- **Clause evidence** `L/C`: v2 `extra.clause_evidence` counts of clauses graded `LEAN` and `COMPUTED`; `0/0` means the record has no such block.
- **Loss** `P/W/D/U`: counts of `PRESERVED`, `WEAKENED`, `DROPPED` and `UNKNOWN` fields in the record's v2 loss ledger (classification labels assigned by the transport harness).
- **Reach** (from ledger.jsonl): carrier key (`19L57G1` for `repo_content`, `19L57G1+harness` for `harness_computation`), reach grade `R`, carrier-evidence grade `E`, and framing (`SC` supplied challenge, `AP` apparatus). Every row has status ceiling `PROPOSED`, terminal `EVIDENCE_ONLY` and promotion `null`. `E=LEAN` is instance-level in the sense above.
- **Omega grades** (from the level file's frontmatter, line 9): five flags `named`, `syntax`, `computed`, `Lean`, `gated`, written as letters `n s c L g` with `-` for false; or, for levels 79 and 82 to 100, which carry no `evidence_grades` block, the triple `syntax_status/checker_status/mathematical_status` written `v/v/comp` (verified, verified, computed). The Omega catalog states that these flags "are historical catalog metadata, not fresh test or proof receipts" (`education/3_minimal_symbol_systems/levels/README.md:33` to `:34`).

## Census, recounted at the pin

Every number in this section was recounted from the pinned files for this ledger (stdlib Python over the bytes at 8050c66), not copied from the unit maps.

- **Records and levels.** 108 grade-table rows cover 99 levels: levels 0 to 100 except 12 and 20, with two records (twins) at levels 23, 58, 59, 60, 61, 62, 65, 66 and 72. Carrier parts: 86 `harness_computation`, 22 `repo_content`.
- **Status.** All 108 rows are `EXPECTED` in v1; all 108 v2 evidence records are `EXPECTED` with 0 mismatches.
- **Answer types.** M 98, D 9, A 1 (v1 and v2 agree). The 9 D records: `first_separation` (1), `edge_endpoints` (2), `cell_faces` (3), `cell_orientation` (4), `glued_patches` (23), `formal_inverses` (25), `step_squares` (65), `merge_tables` (79), `exact_grants` (80).
- **Evidence ceilings.** LEAN_HARNESS_BUILD 52, COMPUTED 43, LEAN_CITED_FROM_SEALED_REPORT 13. By answer type: M has 52 LHB, 35 CMP and 11 LCS; D has 8 CMP and 1 LCS; A has 1 LCS. By carrier: all 52 LHB and 34 CMP are harness rows; the 22 repo_content rows are 13 LCS and 9 CMP.
- **Caps.** Every M record carries at least one `CAP-SUPPLIED` cap; exactly 10 records carry none (levels 0, 1, 2, 3, 4, 23 `glued_patches`, 25, 65 `step_squares`, 79, 80). Native shares run from 0 of k (21 records, all repo_content: 20 M and the A record) to k of k (8 records; the largest is 20 of 20). Example: L050 `square_one` carries the caps `real_split`, `self_mirrored`, `square_one`, `split_members`, `complete`, `spectral`.
- **Clause census (v2).** 1145 clauses: 651 `derivability` (each changes verdict on at least one fixture), 491 `decoded` (none changes on any fixture), 3 `apparatus`. Clause evidence: 167 `LEAN`, 404 `COMPUTED`.
- **Loss ledgers (v2).** 108 records point to 102 distinct `*.loss.json` files. Summed over the 102 distinct files: WEAKENED 810, PRESERVED 307, UNKNOWN 182, DROPPED 103. Summed over the 108 records, where one file (counts P 3, W 3, D 1, U 2) is shared by the seven D records `cell_faces`, `edge_endpoints`, `exact_grants`, `formal_inverses`, `glued_patches`, `merge_tables` and `step_squares`: WEAKENED 828, PRESERVED 325, UNKNOWN 194, DROPPED 109. Every ledger states "the challenge is supplied; no demand for it is derived"; 98 (the M records) add "values are decided outside the grammar".
- **Hosting-down check (v2).** The 86 harness records carry `hosting_down_check` with 0 defaulted terms (1744 non-descent cases and 872 old-image cases in total); the 22 repo_content records carry none.
- **Intake probes (v2).** Seven probes per record (null, empty list, empty object, lists emptied, flags for data, data plus verdict, verdict only). Six of the seven are refused as `EMPTY_FIXTURE` or `FLAG_ONLY_FIXTURE` on all 108 records. The `lists_emptied` probe is refused on 97 records, returns `ACCEPTED` on 10 (`host_bound_verdict`, `face_walk_products`, `register_squares`, `bounded_mask`, `pairing_certificates`, `first_separation`, `site_checks`, `row_margin`, `positioned_join`, `walk_relabels`) and `PROBE-IDENTICAL-TO-POSITIVE` on 1 (`bare_inscription`).
- **Quick-win sealed-witness levels.** `qlevels.json` registers 28 levels (sealed commit `77ad2a7839aff8c9ec9b0204a5e9d6927fe8ae38`, `qlevels.json:1006`): 20 `BOUND` (each bound to one repo_content record) and 8 `BLOCKED`, listed below.
- **Reach rows.** 108 rows, one per (carrier, level), all `R1`; 22 on `19L57G1`, 86 on `19L57G1+harness`. `E=LEAN` on 52 rows (all harness rows, the same 52 records as LHB) and `E=COMPUTED` on 56 (the 13 LCS records have `E=COMPUTED` on the reach side). Framing `SC` 87, `AP` 21. Recount of C and A from ledger.jsonl: `19L57G1` C 20, A 2 (22 rows); `19L57G1+harness` C 67, A 19 (86 rows); these agree with numbers.json. Every D is 0.

### The eight blocked quick-win levels

| Level | Blocked by | Reason recorded (shortened) | Source |
| --- | --- | --- | --- |
| 12 | `duration_under_changing`, `growth` | the replayed event chain is the sealed branch tree built by the growth policy; its bounded values are round counts along a changing history | `PFP@8050c66:.../v1/bindings/generated/qlevels.json:148` |
| 20 | `duration_under_changing`, `removal` | a full-state revisit needs a removal event, and the sealed grammar is additive | `qlevels.json:377` |
| 22 | `no_sealed_replay` | the named sealed witness (PresentationNaturality's heterogeneous family) is Lean only, with no sealed code that replays it and no identity or composite | `qlevels.json:409` |
| 27 | `tree_witness_off_class` | the research-tree witness is a Lean cell calculus of swap positions; no tree forms the objects the checker reads | `qlevels.json:468` |
| 41 | `tree_witness_off_class` | `dupState_unreachable` is a reachability fact, not a typed derivation tree with use counts | `qlevels.json:586` |
| 44 | `tree_witness_off_class` | the conservation-ladder contract is about integer-point histories, not a Hoare triple of one natural variable | `qlevels.json:659` |
| 55 | `tree_witness_off_class` | the joint table holds weights but no joined row over Q(i) and no near or far split | `qlevels.json:688` |
| 71 | `tree_witness_off_class` | the only convergent sequence held is a periodic floor count, which no ratio of polynomials equals for all large n | `qlevels.json:951` |

Levels 12 and 20 have no grade-table record and no reach row at all. The embargo name `duration_under_changing` for 12 and 20 is the same reading that Omega states with countermodels in `fm/lean/WitnessedDifference/WdpBatch11.lean:127` (`rung7_duration_under_changing_and_gap_countermodels`, node DER-73). That theorem is the Omega counterpart of the embargo reason only; it says nothing about MSS levels, and this ledger is not attached to DER-73.

### Reach numbers and depth

From `PFP@8050c66:pfp/infrastructure/tower_research/reach/data/v1/derived/numbers.json`: T(100) = 101 (`:3` to `:11`; T counts levels with a checker of record whose gated step is in the runner's list); `19L57G1` C = 20, A = 2, 22 rows (`:14` to `:26`); `19L57G1+harness` C = 67, A = 19, 86 rows (`:27` to `:39`); `H3V7N5QF` C = 0 (`:40` to `:52`); the target `the_symbol_game` C = 80, A = 21, 0 rows (`:66` to `:78`). For the target, C is T less its 21 apparatus checker levels (12, 17 and 82 to 100), not a count of rows (`PFP@8050c66:pfp/infrastructure/tower_research/reach/ledger.py:164` to `:170`). Every D and D\_native is 0.

Depth (`PFP@8050c66:pfp/infrastructure/tower_research/reach/ledger.py:124` to `:133`): D is the largest k ≥ 1 such that every level 0..k is in the carrier's coverage set (R1 and not apparatus-framed) and an accepted lift (j, j+1) exists for every j < k; otherwise 0. No lift certificate is accepted in this version, so every D is 0 by construction (`ledger.py:30` to `:31`). Coverage C and depth D are separate numbers and are never joined into one word (`numbers.json:87`).

The reach `E=LEAN` grade is instance-level. Gate K11 (`PFP@8050c66:pfp/infrastructure/tower_research/reach/receipt.py:643` to `:669`) reads a pinned `#print axioms` report (`.../v1/bindings/generated/reach/axioms.reach.txt`), scans the pinned Lean sources for `sorry`, `admit`, `axiom` and `unsafe` by regular expression, and recomputes each theorem's statement hash from the source text; it does not rebuild the Lean. The allowed axiom set is the carrier entry's `allowed_axioms` or the default `ALLOWED_AXIOMS_DEFAULT = STANDARD_LEAN_AXIOMS` (`receipt.py:82`); the spec records it as `propext` and `Quot.sound`, which was not rechecked here. The receipts were not re-verified here (that needs the symbol-game resolver); the recount above is from ledger.jsonl.

### How the PFP columns relate to the Omega grades

The Omega `Lean` flag is catalog metadata and the PFP evidence ceiling is a harness record of performed witnessing; they answer different questions and are not reconciled here. Cross-tabulated over the 108 records: of the 77 levels whose Omega flags read `nsc-g`, 51 records are LHB, 12 LCS and 20 CMP; of the four levels whose flags read `nscLg` (0, 22, 23, 80), level 0 is LCS, 22 is LHB, both level-23 twins are CMP and 80 is CMP; the 20 levels with the status triple are all CMP. So an Omega `Lean: false` sits next to an LHB ceiling on 51 records, and an Omega `Lean: true` sits next to a CMP ceiling on three records. Neither column is evidence for the other. A later slice that wants to revise the Omega flags would have to state what `Lean` means for a level first; this ledger does not.

## DAG attachment

None. The PFP-29#1 and PFP-38#0 slices proposed attaching to DER-73; DER-73 is "WDP Batch 11 Synthesis" (`dag/derivation_dag.json`, node `DER-73`, code `WDP-BATCH-11-OBSTRUCTION-AND-WINDOW-SYNTHESIS`), a Lean node about WdpBatch11 rungs 6 to 10, not about MSS levels. The verifier notes and the plan both reject the attachment.

## Changes against the spec and the unit slices

- **Target.** The three unit slices name `education/3_minimal_symbol_systems/levels/evidence_ledger.json` and `levels/README.md`. Per the plan and the verifier notes, one Markdown ledger is written at `research/integration/legacy_2026-11-10/ledgers/MSS_EVIDENCE_LEDGER.md`; no JSON ledger is added and no file under `education/` is changed.
- **No second grading.** The slices asked for an "evidence ceiling" per level as a new grade. The ledger records the PFP ceilings as legacy columns beside the existing Omega frontmatter and does not grade anything itself.
- **DER-73.** Dropped (see above).
- **PFP-33/hosting-down-and-intake-probes.** The spec says the seven intake probes "are refused as EMPTY or FLAG_ONLY on every record". At the pin, the `lists_emptied` probe returns `ACCEPTED` on 10 records and `PROBE-IDENTICAL-TO-POSITIVE` on 1; the other six probes are refused on all 108.
- **PFP-33/loss-ledgers.** The spec totals (810 / 307 / 182 / 103) hold over the 102 distinct loss files; summed per record (108) the totals are 828 / 325 / 194 / 109. Both are stated above.
- **PFP-38/reach-numbers.** "101 levels" in the PFP-38#0 goal is T(100) = 101 checkers of record; only 99 levels have a reach row (none at 12 and 20). The ledger has one row per record and one row each for levels 12 and 20.
- **PFP-38/depth-definition.** The spec says "R1 at every level 0..k"; the code requires the level to be in the coverage set, which also excludes apparatus-framed rows (`ledger.py:166` and `:128`). At level 0 the only row is apparatus-framed (`AP`), so D is 0 on that ground too.
- **Verifier census (PFP-29#1).** M 98 / D 9 / A 1, ceilings 52 / 43 / 13, and 8 blocked quick-win levels were recounted at the pin and agree.

## Per-level rows

One row per grade-table record (108), plus one row each for levels 12 and 20, which have no record. Columns are as defined above. The `Source` column gives line numbers in the pinned files: `g:` grade_table.json, `i:` v2 INDEX.json, `l:` reach ledger.jsonl, `q:` qlevels.json. A quick-win entry bound to one twin is shown on that twin's row only.

| Level | Omega file | Omega grades | PFP challenge | Answer | Ceiling | Caps | Native share | Clause census d/c/a | Clause evidence L/C | Loss P/W/D/U | Quick win | Reach | Source |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 00 | `level_00_ground.md` | nscLg | `bare_inscription` | A | LCS | 0 | 0 of 1 | 0/0/1 | 0/0 | 3/3/2/1 | — | 19L57G1 R1 E=COMPUTED AP | g:9 i:14 l:1 |
| 01 | `level_01_symbol_genesis.md` | nsc-g | `first_separation` | D | LCS | 0 | 1 of 3 | 1/0/2 | 0/0 | 4/6/1/1 | — | 19L57G1 R1 E=COMPUTED SC | g:39 i:169 l:2 |
| 02 | `level_02_relational_pairings.md` | nsc-g | `edge_endpoints` | D | CMP | 0 | 3 of 3 | 3/0/0 | 0/0 | 3/3/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:69 i:139 l:23 |
| 03 | `level_03_abstract_simplices.md` | nsc-g | `cell_faces` | D | CMP | 0 | 5 of 5 | 5/0/0 | 0/0 | 3/3/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:107 i:49 l:24 |
| 04 | `level_04_simplex_graph_expansions.md` | nsc-g | `cell_orientation` | D | CMP | 0 | 14 of 14 | 14/0/0 | 0/0 | 3/4/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:153 i:54 l:25 |
| 05 | `level_05_regge_metric_simplices.md` | nsc-g | `distance_form` | M | LHB | 2 | 4 of 6 | 4/2/0 | 2/4 | 3/5/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:202 i:129 l:26 |
| 06 | `level_06_tower_extension_retraction.md` | nsc-g | `conservative_embedding` | M | LCS | 7 | 0 of 7 | 0/7/0 | 0/0 | 3/10/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:260 i:99 l:3 q:10 |
| 07 | `level_07_transfer_operators_orbits.md` | nsc-g | `cycle_words` | M | LHB | 3 | 16 of 19 | 16/3/0 | 3/16 | 3/6/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:306 i:119 l:27 |
| 08 | `level_08_monadic_adjunction_cochains.md` | nsc-g | `flow_certificate` | M | LHB | 4 | 13 of 17 | 13/4/0 | 4/13 | 3/7/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:393 i:174 l:28 |
| 09 | `level_09_dagger_monads_reversal.md` | nsc-g | `carried_reversal` | M | LCS | 3 | 0 of 3 | 0/3/0 | 0/0 | 3/6/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:463 i:44 l:4 q:64 |
| 10 | `level_10_spectral_epistemic_quarantine.md` | nsc-g | `scope_fence` | M | LHB | 1 | 9 of 10 | 9/1/0 | 1/9 | 3/4/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:511 i:389 l:29 |
| 11 | `level_11_polygraph_confluence_peaks.md` | nsc-g | `positioned_join` | M | LCS | 3 | 0 of 3 | 0/3/0 | 0/0 | 3/6/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:565 i:319 l:5 q:105 |
| 12 | `level_12_observer_stack_dda.md` | nsc-g | no record | — | — | — | — | — | — | — | BLOCKED: duration_under_changing, growth | no row | q:148 |
| 13 | `level_13_alternation_cycle_detection.md` | nsc-g | `route_replay` | M | LCS | 6 | 0 of 6 | 0/6/0 | 0/0 | 3/9/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:610 i:369 l:6 q:170 |
| 14 | `level_14_bounded_quantifier_grammar.md` | nsc-g | `bounded_mask` | M | LCS | 5 | 0 of 5 | 0/5/0 | 0/0 | 3/8/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:662 i:34 l:7 q:214 |
| 15 | `level_15_rbg_authority_separation.md` | nsc-g | `host_bound_verdict` | M | LCS | 5 | 0 of 5 | 0/5/0 | 0/0 | 3/8/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:706 i:209 l:8 q:244 |
| 16 | `level_16_filtered_ind_objects.md` | nsc-g | `stage_chain` | M | LCS | 5 | 0 of 5 | 0/5/0 | 0/0 | 3/8/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:750 i:459 l:9 q:293 |
| 17 | `level_17_per_lift_dialects.md` | nsc-g | `tagged_digest` | M | LCS | 4 | 0 of 4 | 0/4/0 | 0/0 | 3/7/1/1 | BOUND | 19L57G1 R1 E=COMPUTED AP | g:797 i:484 l:10 q:335 |
| 18 | `level_18_discrete_hodge_decomposition.md` | nsc-g | `three_way_split` | M | LHB | 3 | 9 of 12 | 9/3/0 | 3/9 | 3/6/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:835 i:489 l:30 |
| 19 | `level_19_zeta_spectral_shadow.md` | nsc-g | `table_polynomial` | M | LHB | 3 | 8 of 11 | 8/3/0 | 3/8 | 3/6/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:905 i:474 l:31 |
| 20 | `level_20_autopoietic_reflection.md` | nsc-g | no record | — | — | — | — | — | — | — | BLOCKED: duration_under_changing, removal | no row | q:377 |
| 21 | `level_21_discrete_4d_regge_curvature.md` | nsc-g | `loop_products` | M | LHB | 4 | 11 of 15 | 11/4/0 | 4/11 | 3/7/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:972 i:244 l:32 |
| 22 | `level_22_fibred_dependent_contexts.md` | nscLg | `reindexed_fibres` | M | LHB | 8 | 9 of 17 | 9/8/0 | 1/16 | 3/11/1/2 | BLOCKED: no_sealed_replay | 19L57G1+harness R1 E=LEAN SC | g:1055 i:344 l:33 q:409 |
| 23 | `level_23_sheaf_and_descent.md` | nscLg | `observer_glue` | M | CMP | 4 | 0 of 4 | 0/4/0 | 0/0 | 3/8/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:1168 i:279 l:11 q:442 |
| 23 | `level_23_sheaf_and_descent.md` | nscLg | `glued_patches` | D | CMP | 0 | 10 of 10 | 10/0/0 | 0/0 | 3/3/1/2 | — (quick win bound to the twin) | 19L57G1+harness R1 E=COMPUTED SC | g:1101 i:189 l:34 |
| 24 | `level_24_topos_and_subobject.md` | nsc-g | `recomputed_labels` | M | CMP | 1 | 19 of 20 | 19/1/0 | 0/0 | 3/4/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:1208 i:329 l:35 |
| 25 | `level_25_model_localization.md` | nsc-g | `formal_inverses` | D | CMP | 0 | 20 of 20 | 20/0/0 | 0/0 | 3/3/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:1314 i:184 l:36 |
| 26 | `level_26_operad_and_multiarity.md` | nsc-g | `coloured_slots` | M | CMP | 3 | 19 of 22 | 19/3/0 | 0/0 | 3/6/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:1404 i:74 l:37 |
| 27 | `level_27_higher_coherence.md` | nsc-g | `associator_tables` | M | LHB | 3 | 3 of 6 | 3/3/0 | 2/4 | 3/6/1/2 | BLOCKED: tree_witness_off_class | 19L57G1+harness R1 E=LEAN SC | g:1506 i:9 l:38 q:468 |
| 28 | `level_28_homotopy_type_equivalence.md` | nsc-g | `both_round_trips` | M | CMP | 5 | 22 of 27 | 22/5/0 | 0/0 | 3/8/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:1554 i:19 l:39 |
| 29 | `level_29_derived_obstruction.md` | nsc-g | `boundary_chain` | M | LCS | 4 | 0 of 4 | 0/4/0 | 0/0 | 3/7/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:1665 i:29 l:12 q:495 |
| 30 | `level_30_spectral_sequence_pages.md` | nsc-g | `filtered_pages` | M | LHB | 7 | 4 of 11 | 4/7/0 | 6/5 | 3/10/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:1711 i:164 l:40 |
| 31 | `level_31_cohomology_operations.md` | nsc-g | `class_operations` | M | LHB | 6 | 5 of 11 | 5/6/0 | 3/8 | 3/9/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:1780 i:64 l:41 |
| 32 | `level_32_coarse_graining.md` | nsc-g | `observed_blocks` | M | LCS | 5 | 0 of 5 | 0/5/0 | 0/0 | 3/8/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:1836 i:274 l:13 q:536 |
| 33 | `level_33_renormalization_flow.md` | nsc-g | `scale_steps` | M | LHB | 3 | 12 of 15 | 12/3/0 | 3/12 | 3/6/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:1878 i:384 l:42 |
| 34 | `level_34_statistical_manifolds.md` | nsc-g | `weight_slopes` | M | CMP | 5 | 12 of 17 | 12/5/0 | 0/0 | 3/8/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:1942 i:524 l:43 |
| 35 | `level_35_finite_markov_kernels.md` | nsc-g | `step_weights` | M | LHB | 2 | 3 of 5 | 3/2/0 | 2/3 | 3/5/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2023 i:469 l:44 |
| 36 | `level_36_bayesian_updates.md` | nsc-g | `weighted_update` | M | LHB | 4 | 7 of 11 | 7/4/0 | 4/7 | 3/7/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2070 i:529 l:45 |
| 37 | `level_37_causal_intervention.md` | nsc-g | `forced_differences` | M | LHB | 5 | 5 of 10 | 5/5/0 | 4/6 | 3/8/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2134 i:179 l:46 |
| 38 | `level_38_counterfactuals.md` | nsc-g | `same_background` | M | LHB | 3 | 10 of 13 | 10/3/0 | 3/10 | 3/6/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2184 i:379 l:47 |
| 39 | `level_39_game_strategies.md` | nsc-g | `joint_payoffs` | M | LHB | 1 | 6 of 7 | 6/1/0 | 1/6 | 3/4/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2232 i:219 l:48 |
| 40 | `level_40_equilibrium_evidence.md` | nsc-g | `stable_profiles` | M | LHB | 1 | 6 of 7 | 6/1/0 | 1/6 | 3/4/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2280 i:454 l:49 |
| 41 | `level_41_linear_resources.md` | nsc-g | `use_once_terms` | M | LHB | 7 | 5 of 12 | 5/7/0 | 5/7 | 3/10/1/2 | BLOCKED: tree_witness_off_class | 19L57G1+harness R1 E=LEAN SC | g:2342 i:509 l:50 q:586 |
| 42 | `level_42_session_protocols.md` | nsc-g | `dual_endpoints` | M | LHB | 4 | 7 of 11 | 7/4/0 | 4/7 | 3/7/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2397 i:134 l:51 |
| 43 | `level_43_effect_and_capability.md` | nsc-g | `granted_steps` | M | LCS | 4 | 0 of 4 | 0/4/0 | 0/0 | 3/7/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:2448 i:194 l:14 q:613 |
| 44 | `level_44_refinement_contracts.md` | nsc-g | `witnessed_triples` | M | LHB | 3 | 11 of 14 | 11/3/0 | 3/11 | 3/6/1/2 | BLOCKED: tree_witness_off_class | 19L57G1+harness R1 E=LEAN SC | g:2486 i:539 l:52 q:659 |
| 45 | `level_45_proof_kernel_boundary.md` | nsc-g | `bound_axioms` | M | LHB | 8 | 6 of 14 | 6/8/0 | 4/10 | 3/11/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2557 i:24 l:53 |
| 46 | `level_46_self_host_and_termination.md` | nsc-g | `confirmed_runs` | M | LHB | 4 | 12 of 16 | 12/4/0 | 3/13 | 3/7/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2612 i:94 l:54 |
| 47 | `level_47_exact_complex_scalars.md` | nsc-g | `mirror_pairs` | M | LHB | 3 | 12 of 15 | 12/3/0 | 3/12 | 3/6/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2662 i:254 l:55 |
| 48 | `level_48_finite_hilbert_states.md` | nsc-g | `unit_rows` | M | LHB | 1 | 3 of 4 | 3/1/0 | 1/3 | 3/4/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2706 i:504 l:56 |
| 49 | `level_49_spin_one_half_states.md` | nsc-g | `named_frames` | M | LHB | 3 | 8 of 11 | 8/3/0 | 3/8 | 3/6/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2748 i:264 l:57 |
| 50 | `level_50_pauli_observables.md` | nsc-g | `square_one` | M | LHB | 6 | 6 of 12 | 6/6/0 | 6/6 | 3/9/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2809 i:449 l:58 |
| 51 | `level_51_born_instruments.md` | nsc-g | `split_weights` | M | LHB | 4 | 6 of 10 | 6/4/0 | 4/6 | 3/7/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2868 i:444 l:59 |
| 52 | `level_52_sequential_instruments.md` | nsc-g | `ordered_splits` | M | LHB | 5 | 11 of 16 | 11/5/0 | 5/11 | 3/8/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:2928 i:289 l:60 |
| 53 | `level_53_tensor_product_states.md` | nsc-g | `paired_frames` | M | CMP | 6 | 15 of 21 | 15/6/0 | 0/0 | 3/9/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:3005 i:304 l:61 |
| 54 | `level_54_entanglement_witness.md` | nsc-g | `joint_rank` | M | LHB | 2 | 5 of 7 | 5/2/0 | 2/5 | 3/5/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:3114 i:224 l:62 |
| 55 | `level_55_no_signaling_marginals.md` | nsc-g | `far_blind` | M | LHB | 3 | 8 of 11 | 8/3/0 | 3/8 | 3/6/1/2 | BLOCKED: tree_witness_off_class | 19L57G1+harness R1 E=LEAN SC | g:3164 i:159 l:63 q:688 |
| 56 | `level_56_environment_tracing.md` | nsc-g | `side_reduction` | M | LHB | 4 | 4 of 8 | 4/4/0 | 4/4 | 3/7/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:3223 i:414 l:64 |
| 57 | `level_57_discrete_unitary_dynamics.md` | nsc-g | `size_keeping` | M | LHB | 2 | 7 of 9 | 7/2/0 | 2/7 | 3/5/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:3276 i:439 l:65 |
| 58 | `level_58_contextuality_scenarios.md` | nsc-g | `shared_labels` | M | CMP | 4 | 0 of 4 | 0/4/0 | 0/0 | 3/8/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:3384 i:409 l:15 q:710 |
| 58 | `level_58_contextuality_scenarios.md` | nsc-g | `overlap_choices` | M | LHB | 2 | 4 of 6 | 4/2/0 | 2/4 | 3/5/1/2 | — (quick win bound to the twin) | 19L57G1+harness R1 E=LEAN SC | g:3329 i:299 l:66 |
| 59 | `level_59_bell_correlation_tests.md` | nsc-g | `row_margin` | M | CMP | 5 | 0 of 5 | 0/5/0 | 0/0 | 3/9/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:3500 i:374 l:16 q:747 |
| 59 | `level_59_bell_correlation_tests.md` | nsc-g | `two_party_bound` | M | LHB | 5 | 9 of 14 | 9/5/0 | 5/9 | 3/8/1/2 | — (quick win bound to the twin) | 19L57G1+harness R1 E=LEAN SC | g:3432 i:494 l:67 |
| 60 | `level_60_quantum_error_correction.md` | nsc-g | `site_checks` | M | CMP | 4 | 0 of 4 | 0/4/0 | 0/0 | 3/8/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:3609 i:434 l:17 q:769 |
| 60 | `level_60_quantum_error_correction.md` | nsc-g | `commuting_checks` | M | LHB | 3 | 5 of 8 | 5/3/0 | 3/5 | 3/6/1/2 | — (quick win bound to the twin) | 19L57G1+harness R1 E=LEAN SC | g:3550 i:79 l:68 |
| 61 | `level_61_gauge_connections.md` | nsc-g | `walk_relabels` | M | CMP | 4 | 0 of 4 | 0/4/0 | 0/0 | 3/8/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:3731 i:514 l:18 q:791 |
| 61 | `level_61_gauge_connections.md` | nsc-g | `walk_transport` | M | LHB | 4 | 13 of 17 | 13/4/0 | 4/13 | 3/7/1/2 | — (quick win bound to the twin) | 19L57G1+harness R1 E=LEAN SC | g:3660 i:519 l:69 |
| 62 | `level_62_discrete_lattice_gauge.md` | nsc-g | `face_walk_products` | M | CMP | 3 | 0 of 3 | 0/3/0 | 0/0 | 3/7/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:3831 i:154 l:19 q:838 |
| 62 | `level_62_discrete_lattice_gauge.md` | nsc-g | `face_products` | M | LHB | 3 | 7 of 10 | 7/3/0 | 3/7 | 3/6/1/2 | — (quick win bound to the twin) | 19L57G1+harness R1 E=LEAN SC | g:3773 i:149 l:70 |
| 63 | `level_63_discrete_gravity.md` | nsc-g | `hinge_deficits` | M | LHB | 7 | 5 of 12 | 5/7/0 | 5/7 | 3/10/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:3877 i:204 l:71 |
| 64 | `level_64_discrete_bianchi_tests.md` | nsc-g | `closed_faces` | M | LHB | 7 | 6 of 13 | 6/7/0 | 4/9 | 3/10/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:3939 i:69 l:72 |
| 65 | `level_65_quantum_gravity_interface.md` | nsc-g | `register_squares` | M | CMP | 6 | 0 of 6 | 0/6/0 | 0/0 | 3/10/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:4078 i:339 l:20 q:880 |
| 65 | `level_65_quantum_gravity_interface.md` | nsc-g | `step_squares` | D | CMP | 0 | 20 of 20 | 20/0/0 | 0/0 | 3/3/1/2 | — (quick win bound to the twin) | 19L57G1+harness R1 E=COMPUTED SC | g:3989 i:464 l:73 |
| 66 | `level_66_signed_sum_models.md` | nsc-g | `pairing_certificates` | M | CMP | 4 | 0 of 4 | 0/4/0 | 0/0 | 3/8/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:4188 i:309 l:21 q:907 |
| 66 | `level_66_signed_sum_models.md` | nsc-g | `signed_totals` | M | LHB | 4 | 6 of 10 | 6/4/0 | 4/6 | 3/7/1/2 | — (quick win bound to the twin) | 19L57G1+harness R1 E=LEAN SC | g:4129 i:429 l:74 |
| 67 | `level_67_sign_problem_lower_bounds.md` | nsc-g | `answer_keeping` | M | LHB | 3 | 8 of 11 | 8/3/0 | 3/8 | 3/6/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:4242 i:4 l:75 |
| 68 | `level_68_interval_arithmetic.md` | nsc-g | `outward_bounds` | M | LHB | 4 | 4 of 8 | 4/4/0 | 4/4 | 3/7/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:4305 i:294 l:76 |
| 69 | `level_69_algebraic_real_numbers.md` | nsc-g | `isolated_roots` | M | LHB | 5 | 3 of 8 | 3/5/0 | 4/4 | 3/8/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:4357 i:214 l:77 |
| 70 | `level_70_finite_transfer_spectra.md` | nsc-g | `table_roots` | M | LHB | 2 | 6 of 8 | 6/2/0 | 2/6 | 3/5/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:4410 i:479 l:78 |
| 71 | `level_71_analytic_limit_fences.md` | nsc-g | `rated_limits` | M | LHB | 8 | 4 of 12 | 4/8/0 | 5/7 | 3/11/1/2 | BLOCKED: tree_witness_off_class | 19L57G1+harness R1 E=LEAN SC | g:4469 i:324 l:79 q:951 |
| 72 | `level_72_finite_element_cochains.md` | nsc-g | `chord_square_rim` | M | CMP | 5 | 0 of 5 | 0/5/0 | 0/0 | 3/9/1/1 | BOUND | 19L57G1 R1 E=COMPUTED SC | g:4581 i:59 l:22 q:983 |
| 72 | `level_72_finite_element_cochains.md` | nsc-g | `rim_cochains` | M | LHB | 5 | 4 of 9 | 4/5/0 | 5/4 | 3/8/1/2 | — (quick win bound to the twin) | 19L57G1+harness R1 E=LEAN SC | g:4529 i:364 l:80 |
| 73 | `level_73_continuum_approximation.md` | nsc-g | `refined_sums` | M | LHB | 5 | 3 of 8 | 3/5/0 | 3/5 | 3/8/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:4633 i:334 l:81 |
| 74 | `level_74_relational_query_mapping.md` | nsc-g | `typed_queries` | M | CMP | 4 | 8 of 12 | 8/4/0 | 0/0 | 3/7/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:4684 i:499 l:82 |
| 75 | `level_75_incremental_views.md` | nsc-g | `patched_views` | M | LHB | 9 | 9 of 18 | 9/9/0 | 2/16 | 3/12/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:4732 i:314 l:83 |
| 76 | `level_76_topological_database_cells.md` | nsc-g | `signed_cells` | M | LHB | 3 | 5 of 8 | 5/3/0 | 1/7 | 3/6/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:4782 i:419 l:84 |
| 77 | `level_77_transactional_receipts.md` | nsc-g | `serial_receipts` | M | CMP | 9 | 6 of 15 | 6/9/0 | 0/0 | 3/12/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:4834 i:404 l:85 |
| 78 | `level_78_distributed_event_logs.md` | nsc-g | `ordered_log` | M | LHB | 4 | 4 of 8 | 4/4/0 | 3/5 | 3/7/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:4889 i:284 l:86 |
| 79 | `level_79_convergent_replicated_data.md` | v/v/comp | `merge_tables` | D | CMP | 0 | 6 of 6 | 6/0/0 | 0/0 | 3/3/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:4939 i:249 l:87 |
| 80 | `level_80_scoped_authorization.md` | nscLg | `exact_grants` | D | CMP | 0 | 10 of 10 | 10/0/0 | 0/0 | 3/3/1/2 | — | 19L57G1+harness R1 E=COMPUTED SC | g:4985 i:144 l:88 |
| 81 | `level_81_privacy_boundaries.md` | nsc-g | `budgeted_releases` | M | LHB | 6 | 4 of 10 | 4/6/0 | 3/7 | 3/9/1/2 | — | 19L57G1+harness R1 E=LEAN SC | g:5050 i:39 l:89 |
| 82 | `level_82_security_provenance.md` | v/v/comp | `signed_chains` | M | CMP | 14 | 12 of 26 | 12/14/0 | 0/0 | 3/17/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5111 i:424 l:90 |
| 83 | `level_83_data_lineage.md` | v/v/comp | `lineage_pins` | M | CMP | 6 | 4 of 10 | 4/6/0 | 0/0 | 3/9/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5168 i:239 l:91 |
| 84 | `level_84_llm_tool_calls.md` | v/v/comp | `rerun_calls` | M | CMP | 11 | 5 of 16 | 5/11/0 | 0/0 | 3/14/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5226 i:354 l:92 |
| 85 | `level_85_agent_task_routing.md` | v/v/comp | `narrowing_handoffs` | M | CMP | 6 | 4 of 10 | 4/6/0 | 0/0 | 3/9/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5279 i:269 l:93 |
| 86 | `level_86_multi_agent_traces.md` | v/v/comp | `grounded_traces` | M | CMP | 8 | 5 of 13 | 5/8/0 | 0/0 | 3/11/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5330 i:199 l:94 |
| 87 | `level_87_audit_challenge.md` | v/v/comp | `mutant_challenges` | M | CMP | 6 | 1 of 7 | 1/6/0 | 0/0 | 3/9/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5391 i:259 l:95 |
| 88 | `level_88_sandbox_boundaries.md` | v/v/comp | `limited_runs` | M | CMP | 7 | 2 of 9 | 2/7/0 | 0/0 | 3/10/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5441 i:234 l:96 |
| 89 | `level_89_error_accounting.md` | v/v/comp | `composed_errors` | M | CMP | 6 | 3 of 9 | 3/6/0 | 0/0 | 3/9/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5494 i:89 l:97 |
| 90 | `level_90_natural_language_fidelity.md` | v/v/comp | `covered_clauses` | M | CMP | 8 | 9 of 17 | 9/8/0 | 0/0 | 3/11/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5545 i:114 l:98 |
| 91 | `level_91_typed_translation.md` | v/v/comp | `renamed_formulas` | M | CMP | 16 | 14 of 30 | 14/16/0 | 0/0 | 3/19/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5612 i:349 l:99 |
| 92 | `level_92_proof_extraction.md` | v/v/comp | `resolution_claims` | M | CMP | 7 | 4 of 11 | 4/7/0 | 0/0 | 3/10/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5682 i:359 l:100 |
| 93 | `level_93_compiler_preservation.md` | v/v/comp | `compiled_branches` | M | CMP | 15 | 6 of 21 | 6/15/0 | 0/0 | 3/18/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5744 i:84 l:101 |
| 94 | `level_94_protocol_composition.md` | v/v/comp | `wired_handshakes` | M | CMP | 3 | 7 of 10 | 7/3/0 | 0/0 | 3/6/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5802 i:534 l:102 |
| 95 | `level_95_performance_receipts.md` | v/v/comp | `counted_runs` | M | CMP | 9 | 6 of 15 | 6/9/0 | 0/0 | 3/12/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5858 i:104 l:103 |
| 96 | `level_96_benchmark_trials.md` | v/v/comp | `counted_trials` | M | CMP | 6 | 4 of 10 | 4/6/0 | 0/0 | 3/9/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5915 i:109 l:104 |
| 97 | `level_97_mutation_suites.md` | v/v/comp | `killed_mutants` | M | CMP | 12 | 3 of 15 | 3/12/0 | 0/0 | 3/15/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:5982 i:229 l:105 |
| 98 | `level_98_differential_checking.md` | v/v/comp | `differential_pairs` | M | CMP | 5 | 7 of 12 | 7/5/0 | 0/0 | 3/8/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:6038 i:124 l:106 |
| 99 | `level_99_property_tests.md` | v/v/comp | `seeded_shrinks` | M | CMP | 7 | 1 of 8 | 1/7/0 | 0/0 | 3/10/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:6088 i:399 l:107 |
| 100 | `level_100_open_horizon_and_release.md` | v/v/comp | `scoped_release` | M | CMP | 5 | 4 of 9 | 4/5/0 | 0/0 | 3/8/1/2 | — | 19L57G1+harness R1 E=COMPUTED AP | g:6136 i:394 l:108 |
