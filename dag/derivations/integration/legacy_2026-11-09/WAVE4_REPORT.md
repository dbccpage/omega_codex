# Wave 4 integration report

Date: 2026-11-10 to 2026-11-11 (UTC). Base: origin/main `05bf5eb`, the commit the ids were assigned against. Branch: `claude/project-thread-ihdojj` (the only branch this thread can push to). Legacy sources, read-only: `19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b` and `H3V7N5QF@e38945d146faaa2c60dcae96cb6b6c6c5123bf38`. Brief: slices S50 to S54 of the wave 4 plan (`PLAN.md` section 3).

## 1. Result

All five slices are built. The wave adds text, DAG nodes and Python checks only: no Lean module is added or changed, no existing DAG node text is changed, and no file is deleted.

- **S50.** `ledgers/H3V7N5QF_ledger.md`: 45 rows, with one appended section in `education/6_genesis_foundations/genesis_ongoing.md` that points to it.
- **S51.** `research/reviews/2026-11-10-19L57G1-reconciliation.md`: 155 rows and the status on main of the 56 overclaim entries of `PLAN.md` section 4.
- **S52.** 42 candidates, 29 OWED nodes (`OWE-18` to `OWE-46`), each with one new admission; `WAVE4_OWED.md` has one row per candidate.
- **S53.** `research/reviews/tfqm-proof-review-genesis-derivation.md`: 75 modules (30903 lines, 1673 theorems), 213 findings, 165 carrier pairs; 75 entries appended to `tfqm-proof-review-status.json`.
- **S54.** 11 standard-library check scripts with tests; 8 of them have a DAG node (`DER-165` to `DER-172`).
- **Correction.** Six `target_paths` lines of `wave3.json` named `DER-86`; they now name the ids the slices received.

DAG after integration: 400 nodes (345 DERIVED, 45 OWED, 10 IMAGINED), 1228 edges. The 62 new edges are 39 `motivates_bridge`, 14 `requires_admission` and 9 `derives`. `admissions_catalog` grows from 31 to 60 entries.

## 2. Slice table

| Slice | Output | Size | Independent check | Status |
| --- | --- | --- | --- | --- |
| S50 | H3V7N5QF ledger | 45 rows | every row read a second time against the pinned source and the DAG: 37 confirmed, 8 corrected | **VERIFIED** |
| S51 | 19L57G1 reconciliation | 155 rows, 56 plan entries | every row read a second time: 131 confirmed, 14 wrong and 10 unsure, each of those 24 reread by the integrator and corrected where needed; the 17 plan entries that still stand in Omega were each read at the cited line | **PLAUSIBLE** |
| S52 | OWED nodes | 42 candidates, 29 nodes | two reviewers against OWE-01 to OWE-17 and main (duplicates, already settled, node claims a result): of the 38 drafts 15 held, 20 had their text fixed, 1 changed disposition, 2 were unsure and reread by the integrator; DAG validator | **VERIFIED** |
| S53 | module review | 75 modules | every module row read a second time: 60 confirmed, 15 corrected (34 corrections); declaration and token counts are mechanical | **PLAUSIBLE** |
| S54 | bounded check ports | 11 scripts, 8 nodes | separate reviewer per script with its own recount code; integrator re-run of every script, test and count mutation | **10 VERIFIED, 1 PLAUSIBLE** |

What is missing where the status is PLAUSIBLE:

- **S51.** 27 rows were read on the legacy side only (marked with a dagger in the file), and 5 overclaim rows have the status "not checked" on the Omega side.
- **S53.** The findings are readings of statements against docstrings; the legacy tree was not built in this wave, so "unused hypothesis" and "closed by rfl" lines rest on reading the proof text.
- **S54 natural-section census.** Its relation to `section_iff_loops_fixed` and `section_iff_generators` is "same shape": the assignment census uses one fibre point per object where the Lean module uses a pair bundle. The instance `adjacency_separation_two_labels` was checked by the integrator alone, against the three k = 2 fixture rows. The count mutation run covered 12 of its 433 expected values; the other ten scripts had every expected value mutated.

## 3. Table A: bounded check ports (S54)

Every script uses exact integers or `Fraction`, has a control, at least one refused negative case, and a test that fails when an expected count is changed. "Count" is the value of the cost measure in the default run; no count is a bound on work. A node here has bucket DERIVED, layer and Lean binding of the node it checks, the script and test in `python_checks`, and a statement that begins with FINITE_COMPUTATION.

| Script | Bound | Cost measure | Count | DAG id | Checks | Status |
| --- | --- | --- | --- | --- | --- | --- |
| `scripts/check_two_relation_counts.py` | n <= 3 terms and total <= 6 (orbit counts); rounds r <= 8 with at most two terms (closed form); p + q <= 3 (shortest change sequences) | permutations examined, n! per state | 844103 | none | none: the theorems of DER-88 and DER-99 state costs, not counts | VERIFIED |
| `scripts/check_obstruction_readings_census.py` | at most 3 terms; class closures 6 rounds, written closures 12 rounds | (state, change) pairs examined | 100151 | DER-165 | DER-95 | VERIFIED |
| `scripts/check_exchange_sign_index.py` | all 1098 labelled simple graphs on 2 to 5 sites, two occupants | graphs examined | 1098 | DER-166 | DER-155 | VERIFIED |
| `scripts/check_sharp_observer_census.py` | carriers of 3 and 4 points, 1 or 2 views, all tables; families of at most 2 questions from a pool of 4; (k, d) with k <= 4, d <= 2 | observer-by-actor, family-by-question and colouring cases examined | 208646 | DER-167 | DER-101, DER-100 | VERIFIED |
| `scripts/check_minimum_hitting_set_retraction.py` | 5 hypotheses, all 32 axiom sets, families of at most 3 conflict sets (159744 instances) | subsets examined by the brute force | 916435 | none | none: no merged module defines hypotheses, conflict sets and retraction | VERIFIED |
| `scripts/check_history_depth_selection.py` | 4^9 = 262144 record laws on 3 data at fuel 8, pool of 24 inputs, subsets of size <= 3; depth census on 2 data, depths 0 to 2 | laws and programs enumerated | 268859 | none | none: no merged module defines these objects | VERIFIED |
| `scripts/check_orbit_periodicity_census.py` | 192 runs at fuel 12 on the recorded 3-datum setting; all n^n maps on n <= 5 points | runs examined | 16931 | DER-168 | DER-126 | VERIFIED |
| `scripts/check_natural_section_holonomy_census.py` | Part A: every arrow assignment on P2..P6, triangle, square, star and 2x3 ladder at k = 2, 3 and on P2..P4, triangle, square, star at k = 4; Part B: hop fixtures at k = 2, 3, 4 | assignments examined plus configuration graphs analysed | 665101 | DER-169 | DER-132 | PLAUSIBLE |
| `scripts/check_chord_square_repair_census.py` | Z_N for N = 2, 3, 4: all N^5 assignments, N^4 labellings, N^5 repair targets | labelling checks plus assignment-target comparisons | 339461 | DER-170 | DER-133 | VERIFIED |
| `scripts/check_probe_acquisition_census.py` | partitions of n <= 6 points (minimax); n <= 5 for the second recursion | consistent-family states visited | 320200 | DER-171 | DER-122 | VERIFIED |
| `scripts/check_identification_undo_census.py` | states with at most 4 terms and at most 3 assertions over two relations, ordered pairs u != v (86850 instances) | single changes examined | 1459242 | DER-172 | DER-146 | VERIFIED |

Run time of each script is under 30 s and of each test under 60 s on the 4-core container (longest script: `check_natural_section_holonomy_census.py`, 27.49 s; longest test: `test_check_identification_undo_census.py`, 49.86 s).

Bounds smaller than the legacy run: the two-relation counts stop at n <= 3 and total <= 6 (the legacy receipt goes to n = 5 and total 10); the natural-section assignment census does not run k = 4 on P5, P6 and the ladder. Both for run time.

Not ported, with reason:

- The bound-2 census over 15625 lists and the row census n <= 60 (`WAVE3_REPORT.md:405`, section S39; the wave brief lists them under S33): main already carries both in `scripts/check_certificate_refusal.py` (docstring lines 21 to 23, check at line 296).
- The rectangle transport replay of WdpBatch9 (`WAVE3_REPORT.md:571`): depends on the sealed responder; out of scope by `PLAN.md`.
- Three scripts have no node (first, fifth and sixth row): no merged theorem states their counts, or no merged module defines their objects, so there is no Lean node whose claim they check. Each script and test is still run by `unittest discover`.

## 4. Table B: OWED dispositions (S52)

| Candidates | Nodes made | Merged | Already settled | Dropped | New OWE ids |
| --- | --- | --- | --- | --- | --- |
| 42 | 29 | 5 | 2 | 6 | `OWE-18` to `OWE-46` |

The 42 candidates are the items listed in the wave brief, with grouped items split where one discharge would not settle all parts (CF-18 became four nodes; the stake condition and the exhaustion step-keep became two). `WAVE4_OWED.md` gives, per candidate, the disposition, the node text, the edges, the evidence, and for the 13 without a node the reason. No node claims a result; each names its admission and its discharge condition.

Already settled, no node (2): G1 local-class exclusion, carried in restated form by `g1_class_exclusion` (`fm/lean/LocalStrategyCapacity.lean:660`); and Z-1, the element count across a regime isomorphism, carried for clean regimes and for regimes reached from one base, with a countermodel for the Boolean reading. Merged (5): Y-2 into the stake-condition node; the umbrella items of L57-research-00#3 and L57-research-19#5 into the nodes of their parts; the converse of `acquires_implies_fixes` into the closure-evaluator node; E6 into the stake-rule readings node. Dropped (6): the general fresh-total identity (`PLAN.md:230`); G3 as proposed, which the carried `clears_does_not_imply_not_fires` (`fm/lean/LocalStrategyCapacity.lean:1005`) refutes for the current predicates; G4, R1-X and X, each a census on the sealed responder (out of scope by `PLAN.md` section 5); NB-17 (`PLAN.md:245`).

## 5. Legacy or Omega claims found wrong, with evidence

Each line was checked against the file at the pin or on main.

Omega, still standing on main (not changed here: existing Lean, atlas and education files are out of scope):

- `fm/lean/WitnessedDifference/WdpBatch9.lean:319` and `:348` say E3, E4 and E6 "remain open at transport replay"; `fm/lean/WitnessedDifference/GenesisIsoTransport.lean:242` (`e3_carried`) and `:255` (`carried_e3_iff_e4`) carry the Lean side of E3 and E4. Only E6 is open.
- `fm/lean/WitnessedDifference/WdpBatch7.lean:152-153` says the mu2 class has size 1; `WdpBatch8.lean:99-114` lists 2 unary minima. `WdpBatch8.lean:102-114` filters a literal 6-element list and sets `totalDeclaredCandidates := 111` as a constant; it does not enumerate plans.
- `fm/lean/Studies/InternalMetatheory.lean:6` and `:27` still use the word "initiality" for the constitution result; the DAG text was corrected in an earlier slice.
- `fm/lean/TorsorAndOperations.lean:410-414`: `no_swap_fixed_offdiag_pair` binds the hypothesis `p.1 != p.2` and never uses it.
- `code/python/src/wdp/chapters/ch05_quantum_carriers.py:73`, `:85` and `:100-102` return hardcoded values; `audit/2026-11-05_minimal_chain/10_post_seal_checks.py:406` sets `reqs_after_non_impose = reqs_before` and then asserts on it.
- The atlas claim ledger row at `witnessed_difference_programme_claim_ledger.md:185` says the interference term "vanishes for every set of at least three alternatives"; `fm/lean/Math/WitnessedDifference/Interference.lean:14` states only the orders k = 2 and k = 3.
- `education/4_genesis_primitives/primitives/lean4/StableContent.lean:4` says "Extracted with full fidelity"; the file has 3 definitions and no theorem.
- `education/4_genesis_primitives/source_crosswalk.md:3` and `atlas/finite_obstruction_calculus/genesis/docs/source_coverage.md:4` pin `f1d56c0`, not `217130a`.
- Verbatim atlas copies that `genesis_ongoing.md` lists as Lean theorems without a qualifier: `Tenth/Compare.lean:79` (`tagged_cost_fails`, upper bounds only), `Twelfth/Compare.lean:43` and `:45` (`recorded_cost_is_size` and `toNDSt`, both `rfl`), `Seventeenth/Step.lean:53` (`rfl` by definition); `genesis_ongoing.md:760` repeats the formula two(t) without two(0) = 1.
- `dag/derivation_dag.json`, field `claim_hygiene_scope`: describes a 97-node DAG with 75 derived results and 54 Lean modules. Main has 363 nodes.
- `WAVE3_REPORT.md:86` says every unit of `wave3.json` names "DER-86". Five slices did (S18, S37, S40a, S40c, H01); those lines are corrected here, so the sentence is now stale. Five verifier notes inside `wave3.json` that say DER-86 was free at the time are history and are left.
- `claim_registry.json:6057` records FC-17 as an open conjecture with bounded support; `PLAN.md:230` calls FC-17 and FC-19 classical. The two records disagree; this wave follows the plan line (no OWED node) and the ledger row keeps the legacy status.

Legacy:

- `H3V7N5QF code/ninth/orbits.py:30`: the docstring lists the round counts as 1, 1, 3, 7, 23, 64, 175, 402, 866. The closed form on the line above it, `paper/ninth/paper.md:459` and the brute force of `check_two_relation_counts.py` all give 1, 1, 3, 7, 24, 65, 176, 403, 876. A docstring error; no receipt is affected.
- `19L57G1 lean4/Derivation`: 41 medium findings in 30 of the 75 modules, most of them a docstring or name stronger than the statement (29 and 2), a minimum with no stated class or cost (4), a supplied field returned (2) and an unused hypothesis (2). Examples: `G1Class.clears_does_not_imply_not_fires` (line 41) reduces to the existence of a clearing strategy, because `Fires S` never reads `S` (`LocalStrategy.lean:51`); `PrimDiff.collapse_unobstructed_without_fidelity` (line 217) is the statement that some relation on `Unit` holds at the one point; `CapacityBound.ViewLocal` (line 151) is stated at every index although the ball is truncated for indices i <= d. All 75 files are byte-identical to the atlas entries `genesis/lean4/Derivation/*.lean` of the status file, so each finding also holds for the Omega atlas copy.
- The reconciliation lists 53 overclaim rows that stand in the 19L57G1 tree and the H3V7N5QF ledger 15; these were recorded by the unit maps of earlier waves and are confirmed row by row, not new.

Checked and found right: the legacy exchange index does not claim that site bipartiteness decides rephasing (`research/exchange_coefficients/EXCHANGE_SIGN_INDEX.md:79-80`); the census agrees (177 bipartite graphs are obstructed).

## 6. Integrator decisions

- **Shape of the S54 nodes.** The DAG has no bucket or status for a Python-only finite computation: the correspondence audit accepts a DERIVED node without Lean for `DER-20` only (hardcoded at `scripts/generate_tripartite_correspondence_audit.py:413`). So each S54 node is bound to the Lean file, module and receipt of the node whose claim it checks, lists as `lean_theorems` only the theorems the census instantiates, and has a `derives` edge from that node. The other shape (no Lean fields) needs a change to that generator; see section 7.
- **Three scripts without a node.** See section 3.
- **Split of grouped OWED drafts.** One node per discharge; `WAVE4_OWED.md` section 6 lists the four calls a reader may want to reverse (the de Bruijn construction kept as an admission, the smooth tier kept, the fresh-total identity dropped, NB-17 dropped).
- **Ledger prices.** A row is priced OWED only where a node exists; an open legacy item with no node and no ruling is priced NONCLAIM (open or unported at the pin) and counted in section 8.
- **Status file.** The 75 new entries use the root `19L57G1@217130a...` and the legacy path. The 75 older `atlas` entries for the same bytes are left at `not_yet_proof_reviewed` (append-only rule); see section 7.
- **Generated audit text.** After regeneration `dag/tripartite_correspondence_audit.md` lines 14, 28 and 51 say the 41 open bridge obligations are "OWE-05 through OWE-17". The range text is hardcoded in the generator (lines 508, 567, 590), which is outside this wave's scope and was not edited.

## 7. Out-of-scope proposals

Named in the wave brief as decided separately:

1. **S28 instances.** Make `InternalMetatheory.diagonal_non_exhaustion` (`fm/lean/Studies/InternalMetatheory.lean:479`) and `GaussianIntQuantumReadout.self_hosting_diagonal_obstruction` import the generic lemma of `WitnessedDifference/DiagonalFlip.lean` (DER-108). Today the instance relation is a local restatement checked by matching statements (`WAVE2_REPORT.md:59`, `:867`, `:873`). Changes two existing modules and their receipts.
2. **DER-50 statement.** The node text describes primal-dual cochain repair and holonomy; the module it points at, `WdpBatch9.lean`, holds the rung regime, its step and the stake-rule census (`WAVE2_REPORT.md:66`, `:123`). Rewrite the statement from what the module declares. Changes one existing node text and the regenerated catalogs.
3. **Bridges to DER-15.** S40b and S40c relate to DER-15 in words only; the edges are `extends_to`, not `derives` (`WAVE3_REPORT.md:92`, `:485`). A bridge theorem needs a new module importing `LocalGlobalObstruction`. New Lean.
4. **S44 beyond the well-formed case.** `TwoNessFloor` states the floor for the Boolean reading only under well-formedness; the two readings differ in both directions on decided fixtures, and no theorem links `HoldsTwo` to `holdsTwoBool` otherwise (`WAVE3_REPORT.md:70`, `:631`). New Lean, or a recorded countermodel.

Found in this wave:

5. **Audit generator.** Replace the hardcoded OWED id range at `scripts/generate_tripartite_correspondence_audit.py:508`, `:567` and `:590` by the range computed from the DAG (three lines), and decide whether a Python-only DERIVED node is allowed beside `DER-20` (line 413). With that change the S54 nodes could drop their Lean fields.
6. **Status file.** Mark the 75 `atlas` entries `genesis/lean4/Derivation/*.lean` as reviewed by the new report; their sha256 values equal those of the reviewed legacy files.
7. **Stale comments in existing Lean and text**, each listed with its line in section 5: WdpBatch9 E3/E4, WdpBatch7 class size, InternalMetatheory "initiality", the unused hypothesis in TorsorAndOperations, the `claim_hygiene_scope` field, `WAVE3_REPORT.md:86`.
8. **`fm/lean/Math/InformationTheory/PricedObservation.lean`** is built by the lakefile and is the `lean_file` of no DAG node. `Attachment.le_natMax_of_mem` of the legacy has the same statement as its `le_natMax` (line 125).
9. **FC-17.** Decide between the registry (open conjecture) and the plan (classical), then either add an OWED node or correct the registry row.

## 8. What remains for the 19L57G1 and H3V7N5QF integration

- **34 ledger rows are open or unported at the pin and have no node and no ruling** (11 in the H3V7N5QF ledger, 23 in the reconciliation, listed in its last section). Each needs a ruling: OWED node, NONCLAIM, or out of scope.
- **Items of merged units that no plan line lists and that S52 does not decide:** second_iso Y-1 and Y-3; second_engine G-1, G-2, G-7, G-8, G-9; second_index X-2 and later.
- **Finite computations not ported:** 27 ledger rows are legacy computations with no Omega check (priced NONCLAIM). Those that depend on the sealed responder, mu1/mu2 or the canonical key are out of scope by the plan.
- **Parts of ported censuses left out:** the pooled-observer panels, mutual knowledge and the residual and report items of the two-theorems model (TT-08, TT-11, TT-12, TT-15c, TT-26 to TT-33, TT-41); the legacy postulate audit of the retraction model; k = 4 on the larger graphs of the natural-section census.
- **The 29 new OWED nodes** are obligations, not results. None is discharged here.
- **Decisions for the owner:** the node shape of section 6 with proposal 5, and proposals 1 to 4.

## 9. Mechanical verification

Hosted GitHub Actions is not starting jobs, so every `run:` step of `.github/workflows/verify-genesis.yml` was run locally, one job at a time, each step with `bash -e -c` from the repository root, with Lean 4.33.0 (release archive) on `PATH`. Steps 2 to 12 of the Lean job read only Lean sources and receipts, which this wave does not touch; step 13 and the whole offline job ran after the last change to the DAG, registries, scripts and tests. Step 2 shows 0.2 s because the library was already built (first full build: 287 jobs, 88 s). The toolchain step "Configure curl retries and elan tag fallback" was skipped; the build step of the Lean job was run as `lake build`. Step names are those of the workflow, without a leading verb where the hygiene list excludes it.

Job `offline-verification`:

| Step | Name | Exit code | Seconds |
| --- | --- | --- | --- |
| 1 | Verify preserved record | 0 | 3.3 |
| 2 | Validate derivation DAG | 0 | 0.1 |
| 3 | Test corruption and answer misassociation | 0 | 241.6 |
| 4 | Run code/python/tests suite and verify failing test rejection | 0 | 7.5 |
| 5 | Run Rust kernel test suite (debug and release) | 0 | 10.9 |

Job `primitive-difference`:

| Step | Name | Exit code | Seconds |
| --- | --- | --- | --- |
| 2 | Build the dependency-free Lean module | 0 | 0.2 |
| 3 | Check every theorem and its axiom dependencies | 0 | 263.4 |
| 4 | Strict compiled-artifact coverage and Lean-bound receipt verification | 0 | 12.0 |
| 5 | Receipt gate rejects compilable theorem removal and weakening | 0 | 113.4 |
| 6 | OccurrenceLadder statement mutations fail to compile | 0 | 11.2 |
| 7 | Legacy wave 1 statement mutations fail to compile | 0 | 41.4 |
| 8 | Legacy wave 2 statement mutations fail to compile | 0 | 351.6 |
| 9 | PricedObservation (Codex slice C) statement mutations fail and digests match | 0 | 87.9 |
| 10 | LGGR/PFP/CW wave A statement mutations fail to compile | 0 | 60.7 |
| 11 | Legacy integration wave 3 statement mutations fail to compile | 0 | 546.6 |
| 12 | LGGR/PFP/CW wave B statement mutations fail to compile | 0 | 480.5 |
| 13 | Check Omega admission replay against WDP histories | 0 | 254.5 |

- `python3 scripts/validate_derivation_dag.py --run-checks`: exit code 0, 242 s. Run on the final DAG, registries, scripts and tests (only this report changed afterwards): 400 nodes (345 DERIVED, 45 OWED, 10 IMAGINED), 1228 edges, 523 requires_admission edges, 234 Lean modules, 5795 theorems, 129 Python checks executed.
- `python3 -m unittest discover -s tests -v`: exit code 0, 241.6 s. Step 3 of the offline job: 889 tests, OK, 172 skipped. All 172 skips are the real Lean mutation tests, which the Lean job runs (steps 5 to 12). The clone has full history, so the three shallow-clone failures of test_verify_genesis_record do not occur. The 120 test cases of the 11 new test files are part of this run.

Per-script record for S54 (run by the integrator, separately from the unit tests): each of the 11 scripts exits 0 and prints PASS; each test file passes; with one expected value changed at a time the script fails for every changed value (1 changed value at a time; 12 of 433 values for the natural-section census, all values for the other ten).

Lints on new and changed text: the hygiene word list of `scripts/generate_test_gap_catalog.py`, model names, the retired four-letter label, hex strings of 30 or more characters against the two pins, and line endings (CRLF kept on `dag/derivation_dag.json`, `dag/test_gap_catalog.json`, `dag/test_gap_catalog.md`, `dag/tripartite_correspondence_audit.md`, `research/reviews/tfqm-proof-review-status.json` and the CRLF test files; LF on new files). Left in place: one verbatim legacy status quote in capitals in the reconciliation (line 384), four uses of one listed adjective that belong to the legacy (two result ids, two descriptions), the Mathlib revision id of the legacy lakefile (reconciliation line 474), and the em dashes that the two catalog generators write.
