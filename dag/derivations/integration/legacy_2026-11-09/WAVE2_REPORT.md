# Wave 2 integration report

Date: 2026-11-10. Base: origin/main `2362584`, the commit the ids were assigned against; main `c1ad09e` was merged into the branch afterwards and adds no DAG node. Branch: `claude/project-thread-faj97w`, PR #31. Toolchain: Lean 4.33.0, core only, built with `lake`. Legacy sources, read-only: `19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b` and `H3V7N5QF@e38945d146faaa2c60dcae96cb6b6c6c5123bf38`. Plan: `wave2.json` in this folder.

## 1. Result

All 20 slices of `wave2.json` are built: 19 new core-only Lean modules (1003 theorems, 264 statement mutants) and S25, which corrects two existing modules. Each new module has a receipt written by `scripts/check_primitive_difference.py`, a mutation test, and one DERIVED node (DER-95 to DER-113). No module imports Mathlib. Every theorem's axiom set is within `propext` and `Quot.sound`. No slice was found false as stated, and no independent review ended BROKEN.

Each Lean slice was written by one worker and then attacked by a separate reviewer that did not write it (brief: ten attacks, including statement against claim, vacuity, unused hypotheses, negative fixtures, copy share and mutant quality). Findings went back to the worker. Slices whose proofs were rewritten got a second review.

## 2. Slice table

| Slice | Module | DER id | Theorems | Axioms seen | Mutants | Review | Spec results | Status |
|---|---|---|---|---|---|---|---|---|
| S11 | WitnessedDifference.ObstructionReadings | DER-95 | 83 | 6 none, 4 {propext}, 73 {propext, Quot.sound} | 18 fail | SOUND | 12 V, 3 NC | **VERIFIED** |
| S12 | WitnessedDifference.ObstructionProtocolWitnesses | DER-96 | 28 | 5 none, 8 {propext}, 15 {propext, Quot.sound} | 18 fail | SOUND | 4 V | **VERIFIED** |
| S13 | WitnessedDifference.GaugeCostDistance | DER-97 | 181 | 25 none, 19 {propext}, 137 {propext, Quot.sound} | 24 fail | FIXABLE, then SOUND | 5 V | **VERIFIED** |
| S14 | WitnessedDifference.TriangleBlindness | DER-98 | 19 | 8 none, 1 {propext}, 10 {propext, Quot.sound} | 10 fail | SOUND | 2 V | **VERIFIED** |
| S15 | WitnessedDifference.TwoRelationChangeCost | DER-99 | 39 | 9 none, 4 {propext}, 26 {propext, Quot.sound} | 16 fail | FIXABLE | 5 V, 3 P, 1 NC | **PLAUSIBLE** |
| S16 | LocalStrategyCapacity | DER-100 | 45 | 2 none, 1 {propext}, 42 {propext, Quot.sound} | 20 fail | SOUND | 8 V, 1 P, 3 NC | **PLAUSIBLE** |
| S17 | WitnessedDifference.FamilyKnowledge | DER-101 | 60 | 16 none, 10 {propext}, 34 {propext, Quot.sound} | 13 fail | FIXABLE, then SOUND | 12 V, 1 P | **PLAUSIBLE** |
| S20 | WitnessedDifference.PointedInitiality | DER-102 | 24 | 8 none, 1 {propext}, 7 {Quot.sound}, 8 {propext, Quot.sound} | 12 fail | SOUND | 3 V | **VERIFIED** |
| S21 | WitnessedDifference.NineReadings | DER-103 | 146 | 35 none, 111 {propext} | 12 fail | FIXABLE | 3 V | **VERIFIED** |
| S22 | RuleCoverageBlindness | DER-104 | 19 | 10 none, 2 {propext}, 1 {Quot.sound}, 6 {propext, Quot.sound} | 10 fail | SOUND | 3 V | **VERIFIED** |
| S23 | Regime4Renaming | DER-105 | 63 | 1 none, 16 {propext}, 46 {propext, Quot.sound} | 12 fail | FIXABLE | 2 V, 1 P | **PLAUSIBLE** |
| S24 | WitnessedDifference.RungIso | DER-106 | 112 | 3 none, 33 {propext}, 76 {propext, Quot.sound} | 13 fail | SOUND | 10 V, 1 P, 1 NC | **PLAUSIBLE** |
| S26 | WitnessedDifference.DiscreteNoetherLadder | DER-107 | 41 | 7 none, 1 {propext}, 33 {propext, Quot.sound} | 15 fail | FIXABLE, then SOUND | 6 V, 1 NC | **VERIFIED** |
| S28 | WitnessedDifference.DiagonalFlip | DER-108 | 12 | 5 none, 3 {Quot.sound}, 4 {propext, Quot.sound} | 11 fail | FIXABLE | 1 V, 1 P, 1 NC | **PLAUSIBLE** |
| S29 | WitnessedDifference.ObserverRedundancy | DER-109 | 35 | 13 none, 5 {propext}, 17 {propext, Quot.sound} | 11 fail | SOUND | 4 V | **VERIFIED** |
| S30 | WitnessedDifference.ObserverVisibility | DER-110 | 26 | 11 none, 7 {propext}, 8 {propext, Quot.sound} | 14 fail | SOUND | 6 V | **VERIFIED** |
| S31 | WitnessedDifference.PhaseMultiplicity | DER-111 | 28 | 9 none, 19 {propext, Quot.sound} | 11 fail | FIXABLE, then SOUND | 4 V | **VERIFIED** |
| S34 | HornSoundnessTransfer | DER-112 | 25 | 14 none, 11 {propext} | 15 fail | FIXABLE, then FIXABLE | 6 V | **VERIFIED** |
| S35 | WitnessedDifference.FiniteCommutatorTrace | DER-113 | 17 | 1 none, 6 {propext}, 10 {propext, Quot.sound} | 9 fail | SOUND | 1 V | **VERIFIED** |

S25 has no new module: it edits `WitnessedDifference.WdpBatch9` and `WitnessedDifference.WdpBatch12` (19 theorems each after the edit, 9 mutants in `tests/test_wdp_batch9_12_observables_mutations.py`, review FIXABLE then fixed, status **VERIFIED**). See section 6.

Columns. Axioms seen: number of theorems per axiom set, from the receipt. Review: verdict of each independent round. Spec results: the reviewer's last per-result count against `wave2.json` (V verified, P carried in part, R refuted, NC not carried).

Status rule. **VERIFIED**: mechanical checks pass, the last review left no open medium or high finding, and every spec result is either carried and verified or left OPEN or OWED by the spec itself. **PLAUSIBLE**: the same, except that at least one spec result is carried only in part; the per-slice section says what is missing. **REFUTED**: a carried statement is false. No slice is REFUTED.

## 3. Restatements, and legacy claims found weaker or false

These are differences between what the legacy text says and what compiles here. Each is recorded in the module header as well.

- **S11.** The legacy closes `hasXrx_iff_not_legal`, `m1_iff_m2_of_loopFree` and `Step17.loopFree_out` with excluded middle on finite sets; here they hold on lists without it. The cost bound is derived on `Reach17` directly and fails on `ReachAll` at `oneLoop` (costs 6 and 8 after one change). The base-step embedding is not carried because Omega has no base step on this carrier, and attainment of the bound for every target is OWED. `addedCount` is named as one chosen reading of what is added. `FewestChanges` depends on the order in which a state is listed (fixture).
- **S12.** The cross-relation guard is stated on the `PairExcessCost` carrier and step relation instead of a rebuilt `Step9`. `two_attempt_difference` is a minimum of 2 attempts over sequences of every length, from `givenA` with an empty list only. `blocked_pair_cannot_add` and the two field read-backs (`refusal_preserves_state`, `refusal_accumulates_record`) are not carried. The first version of `second_attempt_performs` gave reachability only and did not need two of its hypotheses; it is restated with both steps explicit.
- **S13.** The legacy `Step.cost3_le` has an unused hypothesis and is split into `step_cost3_le` and `fewest_step_cost_le`; `cost3_three_ge` drops an unused well-formedness hypothesis; `cost3_every_writing` is carried as an iff. The plan's phrase "L1 obstruction distance" is carried only as n plus the least shift sum over ordered pairs; no equality with Phi_1 is stated and that carrier translation stays OWED. That single-term raisings suffice up to three terms is paper-only in the source and is not claimed.
- **S14.** The legacy `cone_decides` carries the hypothesis `c < n`, which is not needed; it is dropped. The four-term converse of `blind_four` is paper-only in the source and its conclusion alone does not give blindness (decided fixture), so only the forward implication is carried.
- **S15.** The relation restriction of the seventh seed does not change the part minimum (`part_minimum_same_with_and_without_restriction`). The eighth-seed named forms (cost additivity, reachability through the r-part) are carried only as their ninth-seed analogues; the named eighth forms stay OWED.
- **S16.** The legacy all-index form of window locality, over the left-clipped ball, makes the exclusion hold at radius 2 and above with the finite-alphabet hypothesis idle (`all_index_locality_collapses`). Locality is restated on the deep interior, where the alphabet bound is used. The legacy sentence that every member of the class "fires" and that no repair cycle exists without a recurring import is not carried: `Fires` does not read the strategy and `RecurringImport` is an unread label. The threshold `k^(2d+1) + 2d + 2` is exact only at radius 0 and at one radius-one instance.
- **S17.** The legacy `demurred_known` clause is not carried. `Knows` is tied to the legacy factoring form by `knows_iff_classRep`.
- **S20.** The legacy sentence that every structure from `ptd_on_every_larger_carrier` admits two distinct morphisms out is false at n = 0 (`wideObj_zero_morphisms_equal`).
- **S21.** The four cells into `Bl` stay OPEN, as the plan requires. The reviewer observed, in scratch probes that are not carried, that each of the four implications holds under excluded middle and that each would yield excluded middle; so no countermodel can be exhibited in Lean and no constructive derivation is expected. This is an observation for the author, not a result of this change.
- **S22.** The converse of the imported `separableWithRules_implies_separable4` is false (`rule_separation_converse_false`).
- **S23.** Only the response half of the legacy step transport is carried, because `Regime4` has no step that inserts a pair into the requirement store. The iff form of image totality is false (decided countermodel, `image_total_iff_fails`).
- **S24.** `Iso.refl` holds only for ordered requirement pairs (fixture). The legacy relabelling action and canonical keys (`IsoCanon`) and the exhaustion step-keep theorems are not carried. Whether a stake condition weaker than Uniform suffices stays OPEN.
- **S25.** `PLAN.md` said E2, E7 and E9 were misassigned in `primaryObservable`. Only E7 and E9 were; E2 was right. Omega's old tie counts 12, 24, 12 disagreed with the source's 16, 32, 16; the new theorem `engine_census_tie_counts` states the latter. E6 stays OPEN.
- **S26.** Only the finite Int identity tier is carried; the smooth tier stays OPEN.
- **S28.** The instance claim for `InternalMetatheory.diagonal_non_exhaustion` is carried as a local restatement of the same proposition; the existing theorem is not rewritten to import the generic lemma.
- **S29.** The spec's counterpart `faithful_completion_iff_joint_fiber_constancy` is not equivalent to `knows_iff_redundancy`; they are kept apart.
- **S31.** The legacy hypothesis `1 <= k` is not needed and `three_needs_four` holds for every N. The node is standalone and makes no claim about IMG-03.
- **S34.** The converse of the above-point identification without `DecidableEq` is neither carried nor refuted; it stays OPEN.

## 4. Anything that contradicts prior project results or DAG text

- **DER-50 statement.** The DER-50 statement describes primal-dual cochain repair and holonomy. `WdpBatch9.lean`, the module DER-50 points at, contains the rung regime, its step and the stake-rule census. This change appends one theorem name to DER-50 and does not rewrite its statement; the mismatch is older than this change.
- **Validator id pattern.** When the slices were integrated, `scripts/validate_derivation_dag.py` checked node references with `(OWE|DER|IMG)-\d{2}`, so a reference to DER-100 or above in a statement or note was not checked. With this wave the DAG has such ids. The script was outside the scope of the integration, so a private lint was run over the new text instead (section 7). A later commit on this branch by the repository owner (`0d2ef5e`) widens the pattern to `\d{2,}` and adds a test; the validator now checks ids of any length and passes on the final tree.
- **`DER-99` used as a missing id.** Two tests in `tests/test_dag_mutations.py` used `DER-99` as an id that does not exist. It exists now, so the edge-source test uses `DER-999`. The title test used `OWE-99` while the validator pattern read two digits only; since commit `0d2ef5e` it uses `DER-999` too.
- **`Same23` of `WdpBatch4` (node TFQ-0391).** Read on whole excess functions, `Same23` is stricter than the seed-23 sameness of states with finitely many terms: pairs with an absent term pin the shift (`same23_needs_window` in S13). The TFQ-0391 statement is not contradicted, but it should not be read as the seed-23 sameness of finite states; S13 bridges to the windowed `MarkedGaugeTransport.SameFixed` instead.
- **`claim_hygiene_scope` counts** in the DAG were already stale on main and are not edited.
- **S25** corrects two tables that existing receipts had covered (see section 3). No existing theorem statement changed.

## 5. Integrator decisions

- **Ids.** DER ids were assigned at integration from main's next free id (DER-95), in slice order. If main gains nodes before merge, they are reassigned by re-running the integration.
- **Edges dropped because they close a cycle.** S20 proposed `SELF -> OWE-02` (motivates_bridge) and S16 proposed `SELF -> OWE-07` and `SELF -> OWE-13`. Each new node derives from a node that already takes an admission edge from that OWED node, so the edge closes a cycle. The narrowing is recorded in the node statement instead.
- **S24 edge to DER-06** is `extends_to`, not `derives`: `MinimalSeparation` is not imported.
- **Receipts regenerated for existing modules:** `WdpBatch9`, `WdpBatch12` (edited) and `WdpBatch10`, `WdpBatch13` (they import the edited modules).
- **Copy share.** The rule is to reconstruct, not to copy. Reviewers measured the share of code lines equal to a legacy line. First versions of S26 (86 percent), S34 (74 percent), S31 (71 percent), S17 (50 percent) and S13 (50 percent) were rewritten from the statements. Shares at each slice's last review: S15 under 5, S12 11, S28 about 15, S13 18, S11 19, S35 10 to 20, S20 about 24, S16 25, S17 26, S31 26, S23 about 27, S24 29, S34 about 30, S30 36, S22 38, S26 39, S21 about 40, S29 45 percent; in S14 three proofs follow the source closely. Every module above 20 percent has a provenance paragraph in its header naming what follows the source closely. In every case the shared lines are mostly definitions and statements.

## 6. Shared registries, counts and S25

- `lakefile.toml`: the new `WitnessedDifference` roots are appended to that library; the root-level modules get their own `[[lean_lib]]` entries and are appended to `defaultTargets`.
- `scripts/check_primitive_difference.py`: one `MODULES` and one `RECEIPTS` entry per new module. Registered modules 164 -> 183.
- `dag/derivation_dag.json`: nodes 293 -> 312, edges 887 -> 961, requires_admission edges 401 -> 430, DERIVED 267 -> 286, theorems 3065 -> 4070, WitnessedDifference Lean files 126 -> 141. Formatting kept (indent 2, CRLF).
- S25 edits to existing nodes: `stake_rule_observables_census` is appended to the WdpBatch9 node and `engine_census_tie_counts` to the WdpBatch12 node, whose statement now says 19 theorems and names `ruleObservables` and the tie counts 16, 32, 16. Note: `research/reviews/2026-11-10-wdpbatch9-12-observable-corrections.md`.
- `scripts/wdp_adversarial_critiques.py`: both adversary tables get one entry per new node.
- Regenerated with the generators, original line endings kept: `dag/test_gap_catalog.{json,md}` and `dag/tripartite_correspondence_audit.{json,md}`. Perfected 262 -> 281, conditionally perfected 4 -> 4, not perfected 27 -> 27, unique Python check scripts 35 -> 54.
- Count assertions updated in `tests/test_derivation_dag.py`, `test_dag_mutations.py`, `test_adversarial_dag_stress.py`, `test_e2e_wdp_suite.py`, `test_tripartite_correspondence_audit.py` and `test_test_gap_catalog.py`.
- `.github/workflows/verify-genesis.yml`: the root-level modules are added to the explicit `lake build` line, the `len(checker.MODULES)` assertion is updated, and a step runs the new mutation tests with `OMEGA_TEST_LEAN_MUTATIONS=1`.

## 7. Checks run

All commands were run in a clone with full history, Lean 4.33.0 on the path, on the tree at branch head `a381580`. That head contains the integration commit `5a5b784`, main `c1ad09e` merged in (`c06df5d`), and two fixes by the repository owner: `0d2ef5e` (the validator reads node ids of two or more digits, with a test) and `a381580` (the mutation tests decode Lean diagnostics as UTF-8). The only later change is this report.

- `git fetch origin main`: main is at `5d18164` when this report is written. `c1ad09e` is merged into the branch; the commits after it add files under `research/` only and merge without conflict. Relative to `2362584`, the commit the ids were assigned against, main changes nothing under `dag/`, `lean4/`, `scripts/`, `tests/`, `.github/` or in `lakefile.toml`, so it adds no DAG node.
- `lake build` (all default targets): success, 232 jobs. No module imports Mathlib.
- `python3 scripts/check_primitive_difference.py --module <M> --receipt <path>` for the 19 new modules and for `WdpBatch9`, `WdpBatch10`, `WdpBatch12`, `WdpBatch13` at integration, then `--module <M> --verify-receipt` for the same 23 on this tree: all pass. Every receipt's axiom set is within `propext` and `Quot.sound`; none contains `Classical.choice` or `sorryAx`. The checker also refuses `sorry`, `admit`, `native_decide`, `axiom` and `opaque` in a source file.
- `python3 scripts/validate_derivation_dag.py`: valid. 312 nodes, 961 edges, 430 requires_admission edges, 183 modules, 4070 theorems. With the widened pattern this now covers every reference to DER-100 and above in the new text.
- `python3 scripts/validate_derivation_dag.py --run-checks`: exit 0, 54 Python checks executed.
- `python3 -m unittest discover -s tests`: 546 tests pass, 67 skipped (the skips are the tests that need `OMEGA_TEST_LEAN_MUTATIONS=1`). The count was 545 at `5a5b784`; commit `0d2ef5e` adds one test. The three `test_verify_genesis_record` failures known from shallow clones do not occur here, because this clone has full history.
- `OMEGA_TEST_LEAN_MUTATIONS=1 python3 -m unittest` on the 20 mutation test files of this wave (19 new modules and S25): 41 test cases pass. Each unmutated module compiles and each of the 264 mutants of the new modules, and the 9 of S25, fails to compile.
- Private lint over the new node and edge text, run at integration when the validator read two-digit ids only: every `OWE-`, `DER-`, `IMG-` and `TFQ-` reference of any length resolves to a node; none of the words the DAG validator forbids occurs; the retired four-letter project label occurs in no new or changed file.
- Line endings: the files that have CRLF on main still have CRLF (`dag/derivation_dag.json`, `dag/test_gap_catalog.*`, `dag/tripartite_correspondence_audit.md`, five test files); the others are unchanged LF.
- CI (`verify-genesis.yml`, jobs `offline-verification` and `primitive-difference`) was green on the three pushes made by the integrator, with 14, 18 and then all 19 modules.

Not run: the legacy repositories' own builds (read-only references, by rule), and a further independent review of the fixes made after each slice's last review round. Those fixes passed the mechanical checks above and were re-read by the integrator; section 9 says, per slice, which rounds ran and what was changed afterwards.

## 8. What remains, ranked

Ranked by how much each blocks later work.

1. **Merge and ids.** The PR is not merged by this change. Ids DER-95 to DER-113 are assigned against main `2362584`. Main `c1ad09e`, merged into the branch since, adds no DAG node, so they stand; if main gains a node before the merge, the integration is re-run and the ids move.
2. **OWED and OPEN items this wave keeps or creates.**
   - S13: the carrier translation between the shift sum over ordered pairs and Phi_1 on edge cochains (OWED). `FilledMarkCost` in wave 3 builds on S13 and should not assume it.
   - S24: whether a stake condition weaker than Uniform suffices (OPEN); the exhaustion step-keep theorems and the canonical keys are not carried. S41 and S46 will need the former.
   - S11: attainment of the cost bound for every loop-free well-formed target (OWED); no base step on this carrier, so no embedding.
   - S15: the eighth-seed named forms of cost additivity and reachability (OWED).
   - S16: OWE-07 and OWE-13 stay OWED; a matching construction for the threshold at general k and d is not carried.
   - S21: the four cells into Bl (OPEN; see section 3 for the reviewer's observation).
   - S34: the converse without `DecidableEq` (OPEN). S26: the smooth tier (OPEN).
3. **Validator id pattern.** Settled on this branch: commit `0d2ef5e` widens `(OWE|DER|IMG)-\d{2}` to `\d{2,}`, so references to DER-100 and above are checked by the validator. Nothing remains here.
4. **DER-50 statement.** Rewrite it from what `WdpBatch9.lean` declares, as was done for other nodes in the wave 1 text corrections.
5. **S28 instances.** Refactor `InternalMetatheory.diagonal_non_exhaustion` and `GaussianIntQuantumReadout.self_hosting_diagonal_obstruction` to import the generic lemma, so the instance relation is checked by Lean and not by matching statements.
6. **Mutant quality.** Every mutant fails to compile, but in nine slices (S16, S20, S22, S24, S26, S30, S31, S34, S35) reviewers found one or more mutants whose failure came from the reused proof script, or whose mutated statement was still true. These went back with the other low findings and the workers reported them replaced; only S31's replacements were checked by a later independent round. In S13 one mutant (M19) reports its first error in a derivation that stays true; it is still killed by statements it makes false and was left as it is. A wave-wide pass that makes each mutant fail on a decided false statement is still worth doing.

Wave 3 candidates unlocked by this wave (from `PLAN.md`):

- On S24: S42 GenesisIsoTransport (E3 and E4 on the Lean side; E6 stays OPEN), then S48 RungAutomorphismMeet; S41 RungRoundCounts, S43 StakeDemandInertia, S44 TwoNessFloor, S45 SeparationNeedsMention, S46 RungSuccessionCount, S47 BinaryVisibility.
- On S17: S18 ProbeAcquisition and S19 ScopedAuthorization.
- On S28: S49a LawfulDiagonal, then S49b InterpreterVerdict.
- On S23: S32 Regime4 uncollapse. On S15: FeedbackRecordCost and IdentificationUndo. On S13: FilledMarkCost.
- Not gated by wave 2: S33, S36 to S40, CarryingMapObstruction, AdditiveReachContainment.

Suggested next step: S42 and S41, because S24 is the largest unlock and S42 gates S48; then S18 and S19.

## 9. Per-slice detail

### S11: WitnessedDifference.ObstructionReadings (DER-95)

- File `fm/lean/WitnessedDifference/ObstructionReadings.lean`, receipt `docs/wdp_obstruction_readings_verification.json`, mutation test `tests/test_obstruction_readings_mutations.py`.
- Theorems: 83. Axioms seen: 6 none, 4 {propext}, 73 {propext, Quot.sound}.
- Review: SOUND. Status: **VERIFIED**. Twelve results verified; the base-step embedding and two computed checks are not carried, and attainment of the cost bound for every target is OWED.
- Carried:
  - H3V-04/step17-unbanned-changes: Seventeenth/Step.lean Step17, Reach17, ReachAll -> Step17, Reach17, ReachAll (definitions), Reach17.toReachAll, ReachAll.zero_eq, ReachAll.one_step; list carrier: mem_dedup, dedup_nodup, dedup_of_nodup, dedup_idem, length_dedup_le, dedup_filter, nodup_filter [VERIFIED] Step17 stays in Type with the four kinds and their presence side-conditions and no ban on x r x; states are lists, not finite sets.
  - H3V-04/m1-iff-m2-loopfree: Seventeenth/Step.lean m1_iff_m2_of_loopFree, adding_xrx_obstructed -> m1_imp_m2, m1_iff_m2_of_loopFree, hasXrx_identify_iff, mem_identify, adding_xrx_obstructed [VERIFIED] Identification case through DER-87's identification_obstructed_iff; M1 implies M2 holds on every state (added), so loop-freeness is only needed for M2 to M1.
  - H3V-04/m1-m2-disagree-loopy: Seventeenth/Step.lean loopy_m1_allows, loopy_m2_obstructs; State.lean loopyWitness, loopyWitness_hasXrx -> loopy_disagree (with loopyWitness, loopyIdentify) [VERIFIED] One statement with three conjuncts; decided.
  - H3V-04/hasxrx-iff-not-legal: Seventeenth/State.lean hasXrx_iff_not_legal, hasXrx_iff_not_loopFree -> hasXrx_iff_any, hasXrx_iff_not_loopFree, loopFree_iff_not_hasXrx [VERIFIED] Constructive restatement: the search for x r x in a list is decidable, so both directions hold with no excluded middle.
  - H3V-04/unobstructed-keeps-loopfree: Seventeenth/Step.lean Step17.loopFree_out, Step17.no_xrx_of_unobstructed, Reach17.loopFree -> Step17.loopFree_out, Reach17.loopFree, no_xrx_unobstructed [VERIFIED] Step17.no_xrx_of_unobstructed is Step17.loopFree_out read through loopFree_iff_not_hasXrx and is not restated separately.
  - H3V-04/step17-invariants: Seventeenth/Step.lean Step17.wf, Step17.nonempty, Step17.names_stay_merged, Reach17.*, ReachAll.* -> Step17.wf, Step17.nonempty, Step17.names_stay_merged, Step17.nodup, ReachAll.wf, ReachAll.nonempty, ReachAll.names_stay_merged, ReachAll.nodup, Reach17.toReachAll [VERIFIED] The Reach17 versions follow by Reach17.toReachAll and are not restated. Step17.nodup is added (the list carrier needs it for St.size to count).
  - H3V-04/base-step-embedding: Seventeenth/Embed.lean Step.toStep17, Step.unobstructed17, Step17.toStep, Reach.toReach17, Reach17.toReach -> (none) [NOT_CARRIED] Omega has no base Step on this carrier, so there is nothing to embed. Reach17 plays the role of the base sequences.
  - H3V-04/add-ara-unreachable-unobstructed: Seventeenth/Perform.lean add_ara_reach, add_ara_hasXrx, add_ara_not_unobstructed -> refusal_does_not_enter, no_xrx_unobstructed, adding_xrx_obstructed [VERIFIED] The three source statements are conjuncts of refusal_does_not_enter; unreachability is for every length n.
  - H3V-04/refusal-does-not-enter: Seventeenth/Answers.lean remove_first_eq_perform_first, perform_first_givenA, perform_first_intermediate_has_xrx, perform_first_not_a_base_step, refusal_does_not_enter -> remove_first_eq_perform_first, remove_first_needs_loopFree, perform_first_givenA, refusal_does_not_enter, identify_given_eq [VERIFIED] perform_first_not_a_base_step is restated without a base Step: the identification is M1-obstructed and oneLoop is reached by no Reach17 of any length. The source's composite perform_first_givenA (two changes along the performed route) is the conjunct ReachAll givenA oneTerm 2. remove_first_needs_loopFree is an added fixture.
  - H3V-04/perform-breaks-cost-bound: Seventeenth/Perform.lean identify_givenA_eq, identify_givenB_eq, cost_not_lower_bound_A, cost_not_lower_bound_B, mergedA_hasXrx; Embed.lean fewest_changes17_lower_A, fewest_changes17_lower_B -> identify_given_eq, Step17.costA_le, Step17.costB_le, Reach17.costA_le, Reach17.costB_le, cost_lower_bound_A, cost_lower_bound_B, cost_bound_fails_A, cost_bound_fails_B, cost_bound_attained [VERIFIED] The bound that fails is costA t <= n + 3 (costB t <= n + 4): it holds on Reach17 and fails on ReachAll at oneLoop after one change (costA 6, costB 8). The Reach17 bound is derived directly, not transferred from a base bound, and is a lower bound only.
  - H3V-04/arb-not-gone-after-merge: Seventeenth/Perform.lean arb_not_gone, names_merged_with_loop -> Reach17.arb_gone, arb_not_gone, perform_first_givenA [VERIFIED] Reach17.arb_gone is the statement the source's arb_not_gone speaks about, carried on unobstructed sequences; arb_not_gone gives the performed identification and a ReachAll countermodel.
  - H3V-04/rename-commutes: Seventeenth/Rename.lean rename, rename_addTerm, rename_addAssertion, rename_remove, merge_rename, rename_identify, Step17.rename, Reach17.rename, ReachAll.rename, loopFree_rename -> rename_commutes, rename_remove, merge_rename, rename_identify, Step17.renamed (definition), Step17.renamed_obstructedM1, Reach17.rename, ReachAll.rename, hasXrx_rename, loopFree_rename, rename_needs_injective, rename_succ_fixture, filter_ne_map, dedup_map, renamePair_injective [VERIFIED] List lemmas are own work (the source uses a finite-set image lemma). loopFree_rename is an iff. rename_needs_injective is an added fixture.
  - H3V-04/additions-not-round-20: Twentieth/Order.lean addedCount, cleared, reach_cleared, added_cleared, added_oneTerm, additions_diverge -> reach_cleared, reach_oneTerm, Step17.merged_names_has_xrx, merged_needs_two, fewest_unique, fewest_cleared, fewest_oneTerm, fewest_depends_on_listing, additions_diverge [VERIFIED] The lower bounds (cleared needs 1, oneTerm needs 2, over all Step17 sequences) are new; the source has the two upper bounds only. addedCount is named as a chosen reading. fewest_depends_on_listing is a decided fixture: the fewest-changes value is a property of a listing (clearedRev has the sets of cleared and is not one change from givenA).
  - H3V-04/order-invariance-20: evidence/twentieth/summary.json -> (none) [NOT_CARRIED] A computed check of the source, not a Lean statement.
  - H3V-04/named-round-equals-cost-18: evidence/eighteenth/summary.json -> (none) [NOT_CARRIED] A computed check of the source, not a Lean statement.
  - Seventeenth/Embed.lean fewest_changes17_A, fewest_changes17_B (attainment for every target) -> cost_bound_attained (two targets only) [NOT_CARRIED] OWED. The source obtains attainment from the base fewest-changes result, which Omega does not have on this carrier.
- Restatements and why:
  - States are lists (terms, asserted pairs) with an own keep-one-copy dedup in St.identify; the source uses finite sets from an external library. A state is a listing: two listings of the same sets are different states, and Step17.nodup states that changes keep listings free of repeats.
  - Constructive restatement: hasXrx_iff_not_loopFree, m1_iff_m2_of_loopFree and Step17.loopFree_out are carried with no excluded middle (the source uses by_contra and double-negation elimination).
  - LoopFree is DER-87's Legal read on the asserted pairs, so the identification case of M1 iff M2 is DER-87's identification_obstructed_iff.
  - cost_not_lower_bound_A/B (not costA t <= 1 + 3 at one state) is restated as cost_bound_fails_A/B: the inequality costA t <= n + 3 that holds on Reach17 is not true of every ReachAll givenA t n; no base lower bound is cited. The Reach17 bound is derived here (Step17.costA_le needs no legality hypothesis).
  - arb_not_gone is paired with Reach17.arb_gone and stated as a ReachAll countermodel to it.
  - The base-step statements of Answers.lean and Perform.lean are restated with Reach17 in place of the base Reach.
  - Rename: the four commutations are one statement (rename_commutes); the step map Step17.renamed is data and Step17.renamed_obstructedM1 states that it keeps the M1 status; loopFree_rename is an iff.
  - additions_diverge carries exact fewest-changes values (FewestChanges: attained in Reach17, lower bound over ReachAll) where the source has upper bounds.
  - Names: ObstructedM1, ObstructedM2, Unobstructed are capitalised; several source lemmas are conjuncts of loopy_disagree, refusal_does_not_enter and perform_first_givenA (listed in the module header).
  - Provenance: the shape of St, St.WF, HasXrx, the Step17 constructors, Reach17, ReachAll, ObstructedM1/M2, the cost formulas, the statements that keep a source name and the case structure of the invariant and cost-step arguments follow the source closely. Count by the independent review (before dedup_of_nodup, dedup_idem and fewest_depends_on_listing were added): 154 of 793 non-comment code lines (19.4 percent) equal a line of the cited source files, 118 of them at most 25 characters (case headers, short closing steps) and about 36 longer (St.WF, HasXrx, the statement of remove_first_eq_perform_first, statements of the renaming lemmas). The same count on the current file gives 159 of 835 (19.0 percent), 121 of them short. An earlier figure of about 90 in this report was too low. The list lemmas, the arguments without excluded middle, the Reach17 cost bound, the ReachAll failure statements, the fewest-changes lower bounds and the fixtures are new. The module header carries the review's figure.
- Admissions: S0_lean_core_host; M3_step_history_dynamics (Reach17, ReachAll); S5_additive_cost_target (cost = number of changes; costA, costB, addedCount additive); chosen carrier List Nat; a state is a listing; chosen names a = 0, b = 1; chosen reading M1 (local cause) for Unobstructed and Reach17; chosen cost formula costA, costB (size plus two for each destroyed given), taken as definitions; chosen reading addedCount (signed size difference to givenA); Function.Injective for every renaming statement; LoopFree where stated.
- Not carried or open:
  - cost_lower_bound_A/B are lower bounds only; attainment for every loop-free well-formed target (fewest_changes17_A/B) is OWED. Attainment is carried at cleared and oneTerm only (cost_bound_attained).
  - Base-step embedding not carried: Omega has no base Step on this carrier.
  - fewest_cleared and fewest_oneTerm are about two listed states (listings), not about states up to reordering of the lists, and the value does change with the order (fewest_depends_on_listing); merged_needs_two and no_xrx_unobstructed do not depend on the listing. Fewest changes for reordered listings beyond one step are not examined.
  - The fewest-changes values are given for two targets from givenA only; no general fewest-changes formula on this carrier.
  - addedCount is one chosen reading of 'what is added'; no other reading is examined.
  - The two computed checks (order-invariance-20, named-round-equals-cost-18) are not carried.
  - Cost statements for givenB stop at the lower bound and its failure; no fewest-changes value from givenB.
- Mutations (18, each fails to compile; the unmutated module compiles):
  - M1_loopy_fixture_without_loop: fails to compile (decide refutes HasXrx loopyWitness)
  - M2_m1_forgets_added_loop: fails to compile (m1_imp_m2 and m1_iff_m2_of_loopFree no longer match the weakened M1)
  - M3_identify_criterion_one_way: fails to compile (statement no longer matches DER-87's two-sided criterion)
  - M4_m1_iff_m2_with_wf_in_place_of_loop_freeness: fails to compile (well-formedness is not loop-freeness; false by the loopy witness)
  - M5_lostA_merged_counts_one: fails to compile (cost step bound and the decided cost values fail)
  - M6_lower_bound_A_tighter: fails to compile (omega cannot close costA t <= n + 2)
  - M7_bound_B_claimed_to_fail_at_seven: fails to compile (decide: costB oneLoop = 8 does not exceed 1 + 7)
  - M8_oneTerm_in_one_change: fails to compile (oneTerm is reached in 2, not 1)
  - M9_added_count_oneTerm: fails to compile (decide: addedCount oneTerm is -2)
  - M10_merged_needs_three: fails to compile (two changes suffice; 3 <= n + 2 not derivable)
  - M11_remove_first_wrong_loop: fails to compile (the loop made is (u, u), not (v, v))
  - M12_measures_agree: fails to compile (decide: -2 < -1, not the reverse)
  - M13_step_cost_without_slack: fails to compile (an added term raises the cost by one)
  - M14_identity_renaming_makes_a_loop: fails to compile (decide: the identity renaming of givenA has no loop)
  - M15_renamed_step_m1_read_as_m2: fails to compile (M1 of the renamed step is not M2 of the step)
  - M16_dedup_gives_back_the_listing: fails to compile (dedup of a listing with repeats is not the listing)
  - M17_reordered_listing_is_the_same_listing: fails to compile (with the terms in the order of cleared the state is one change away)
  - M18_performed_route_in_one_change: fails to compile (the performed route to oneTerm has two changes)
- Review round 1 (SOUND), findings as reported at that round:
  - [low] FewestChanges / fewest_cleared (carrier change): Correct as stated, but the quantity depends on the listing order: clearedRev = <[1,0],[],0,1> has the same sets as cleared and is not reached in one change, so FewestChanges clearedRev 1 is false while the finite-set version of 'cleared' needs 1. merged_needs_two and the cost bounds do not depend on the listing.
  - [low] dedup: mem_dedup (membership) and dedup_nodup are stated; idempotence is not stated but holds
  - [low] perform_first_givenA (docstring): The statement has ReachAll givenA oneLoop 1 and Nonempty (Step17 oneLoop oneTerm) but not the composite ReachAll givenA oneTerm 2; the legacy statement itself is only one step away
  - [low] docstring (Source list / Bounds item 1): The Source list mixes carried and not-carried Embed.lean names (Step.toStep17 etc.), clarified only in 'Not carried'; item 1 says fewest_changes_A/B (base Cost.lean names) where 'Not carried' says fewest_changes17_A/B
  - [low] provenance (hunk report): 154 of 793 non-comment code lines (19.4%) equal a stripped line of the 11 cited legacy files; 118 of these are <=25 chars (case headers, 'omega', 'exact hab'); about 36 longer ones (St.WF, HasXrx, remove_first_eq_perform_first statement, rename lemma statements). Not a bulk copy; the header wording is fair, the report count is low.
- What was done about the findings: Low findings fixed by the worker: listing-order fixture, dedup idempotence, the composite `ReachAll givenA oneTerm 2` statement, header source list and provenance figure.
- Not checked by the reviewer: Did not check reachability (and its fewest count) of reordered listings beyond one step; did not examine IMG-09 edge beyond its statement; DAG node statements read from dag/derivation_dag.json (outside the brief's input list) only for attack 8.

### S12: WitnessedDifference.ObstructionProtocolWitnesses (DER-96)

- File `fm/lean/WitnessedDifference/ObstructionProtocolWitnesses.lean`, receipt `docs/wdp_obstruction_protocol_witnesses_verification.json`, mutation test `tests/test_obstruction_protocol_witnesses_mutations.py`.
- Theorems: 28. Axioms seen: 5 none, 8 {propext}, 15 {propext, Quot.sound}.
- Review: SOUND. Status: **VERIFIED**.
- Carried:
  - H3V-06/p05-refusal-memory-two-attempts: 05-refusal-memory Derivation.lean two_attempt_difference, rootA_one_step_no_loop, two_step_reaches_loop, two_step_reaches_add_loop, perform_unobstructed_loopfree -> two_attempt_difference, one_attempt_no_loop, StepRM.loop_only_by_override, refusal_step_iff, second_attempt_performs, two_attempt_add_loop, perform_loopFree, written_spec, ReachRM.zero_eq, ReachRM.one_step, one_attempt_fixtures [VERIFIED] On the carrier of WitnessedDifference.ObstructionReadings (identification keeps one copy of each pair). The general statements replace the instances at givenA; the lower bound of 2 attempts is over ReachRM sequences of every length, where the source has 'not in one attempt'. second_attempt_performs states the two steps of the route (refused step with the record extended, then the performed step) and the length-2 sequence; refusal_step_iff shows both hypotheses are needed for the first step.
  - 05-refusal-memory Derivation.lean refusal_preserves_state, refusal_accumulates_record -> (none; shape of the StepRM.refusal constructor) [NOT_CARRIED] Both read a constructor field back (rfl and simp on a field). Not restated as theorems, as the brief's statement rules require.
  - (new) refusal memory against the perform reading -> performed_within_double, attempts_exceed_changes, idle_attempt [VERIFIED] Added: every ReachAll sequence of n changes is matched by at most 2 n attempts; the converse fails on listings because written changes carry no presence side-conditions. idle_attempt: an attempt that changes nothing exists, so sequences of attempts can be padded; the lower bound 2 <= n is not affected.
  - H3V-06/p02-guard-blocks-addition: 02-relation-cross-guard Derivation.lean StepG, StepG.toStep9, ReachG.toReach9, s_witness_blocks_s -> StepG, ReachG (definitions), StepG.toStep, ReachG.toReach, guard_blocks_addition [VERIFIED] The embedding lands in DER-88's Step and Reach, not in a rebuilt Step9. guard_blocks_addition is stronger than s_witness_blocks_s: the addition of 0 s 0 is a Step and no StepG joins rLoop to pairState.
  - 02-relation-cross-guard Derivation.lean blocked_pair_cannot_add -> (none) [NOT_CARRIED] Dropped as instructed: it concludes False from a hypothesis and its negation and says nothing about StepG.
  - H3V-06/p02-additions-preserve-disjoint: 02-relation-cross-guard Derivation.lean reach_add_preserves_disjoint, overlapping_unreachable_by_additions, addAssertion_disjoint, overlapping_not_disjoint -> add_keeps_disjoint, StepGEdit.disjoint, ReachGEdit.disjoint, StepG.disjoint_or_identify, overlapping_unreachable_without_identification, disjoint_iff_not_overlapping, StepGEdit.toStepG, ReachGEdit.toReachG [VERIFIED] Stronger class: guarded additions and removals (the source has additions only), from any state with disjoint supports. Guarded additions alone are a part of that class.
  - H3V-06/p02-identification-bypasses-guard: 02-relation-cross-guard Derivation.lean s_pre, s_post, s_pre_disjoint, s_post_overlapping, step_identify_valid, identification_bypasses_guard -> identification_bypasses_guard (with sPre), sPre_reached, overlap_reached_from_empty [VERIFIED] The bypass is one step from sPre, as instructed. New: sPre_reached carries the reachability of sPre from empty (four guarded additions) that the source leaves to prose, and overlap_reached_from_empty is stated on that basis only; 5 is the length of one witness, no minimum is claimed.
  - evidence JSON of both packages (enumeration counts, frontiers) -> (none) [NOT_CARRIED] Computed checks of the source, not Lean statements.
- Restatements and why:
  - Refusal memory is stated on the carrier of WitnessedDifference.ObstructionReadings (imported): its St, four changes, LoopFree, HasXrx, givenA, oneLoop, Step17, Reach17, ReachAll. The source has its own list state whose identification keeps repeated pairs.
  - StepRM is Prop-valued (the source's is Type-valued; no statement tells its constructors apart).
  - Written changes keep the source's shape (no presence side-conditions); written and written_spec tie them to Step17, so the lower bound in two_attempt_difference is over a class that contains every Step17 change.
  - two_attempt_difference is restated as a minimum with task, comparison class and cost measure, with the refuse and perform readings beside it; perform_loopFree, one_attempt_no_loop and second_attempt_performs are general.
  - second_attempt_performs states its route (StepRM from (s, R) to (s, c :: R), then StepRM to (perform s c, [])) and not only reachability in two attempts, because an attempt that changes nothing exists (idle_attempt) and a bare length does not fix the route.
  - The cross-relation guard is stated on DER-88's carrier (PairExcessCost.St, Step, Reach) and not standalone: the source's Step9 has the same four kinds of change and side-conditions, so rebuilding it would re-derive what Omega has. Identification renumbers terms (glue) where the source deletes a name. The guard is a.partner not in G.A.
  - DisjointSupport is kept along StepGEdit (additions and removals) from any disjoint state; the source keeps it along additions from empty.
  - The bypass is one step from sPre; s_post is DER-88's pairState (identification_bypasses_guard states the equation).
  - Provenance: Change, RefusalSt, the three StepRM constructors, ReachRM, rootA, the guard as a side-condition, DisjointSupport and Overlapping follow the source's shape closely. Count by the independent review (before refusal_step_iff and idle_attempt were added): 27 of 251 non-comment code lines (10.8 percent) equal a line of the two source files, about 13 of them generic tactic lines. Carriers, statements and arguments are new or restated. The module header carries the same figure.
- Admissions: S0_lean_core_host; M3_step_history_dynamics (ReachRM, ReachG, ReachGEdit); S4_retention_state_bit (a result carries its list of refused changes); M1_carrier_multiplicity (inherited with the atom-list carrier of DER-88); chosen carriers: listed terms and pairs with names a = 0, b = 1 for refusal memory; numbered terms and listed atoms for the guard; chosen reading M1 (local cause) for Obstructed; chosen reading: every performed change empties the refusal list, a refusal adds one entry; chosen written form: two attempts are the same attempt when their Change values are equal; guard as a side-condition of the addition.
- Not carried or open:
  - No minimum is claimed for the guard: 5 is the length of one witness sequence to pairState.
  - Refusal memory is examined under one reading (every performed change empties the list); other readings of 'kept with that result' are not examined.
  - performed_within_double has no converse on listings (attempts_exceed_changes); whether the two classes reach the same states up to repeats in the listings is OPEN.
  - The two-attempt minimum is from givenA with an empty list only.
  - The guard part is on DER-88's carrier, not on the source's multiplicity-function state; no bridge between the two state types is stated.
  - The source's computed enumeration checks are not carried.
- Mutations (18, each fails to compile; the unmutated module compiles):
  - M1_refusal_not_remembered: fails to compile (a second attempt no longer finds the change on the list)
  - M2_override_without_memory: fails to compile (a loop is then entered by a change that is not on the list)
  - M3_written_form_swaps_the_identified_terms: fails to compile (performing the swapped form is not the step; decide refutes (1, 0) in givenA)
  - M4_obstructed_change_keeps_loop_freeness: fails to compile (an obstructed change does make a loop)
  - M5_loop_in_one_attempt: fails to compile (the witness sequence has length 2, not 1)
  - M6_lower_bound_three_attempts: fails to compile (2 <= n + 2 is not 3 <= n + 2)
  - M7_refusal_memory_costs_no_extra_attempt: fails to compile (omega: an obstructed change costs two attempts)
  - M8_loop_entered_by_a_change_not_on_the_list: fails to compile (the performed change is on the list)
  - M9_guard_looks_at_the_same_relation: fails to compile (the embedding of StepGEdit and the disjointness step fail)
  - M10_addition_keeps_disjoint_under_the_wrong_guard: fails to compile (the partner may already be asserted)
  - M11_overlapping_negated: fails to compile (no longer the negation of DisjointSupport; decided witnesses fail)
  - M12_identification_alternative_degenerate: fails to compile (an identification has two different terms)
  - M13_sPre_already_overlapping: fails to compile (the guard blocks the fourth addition)
  - M14_overlap_in_four_guarded_changes: fails to compile (the witness sequence has length 5, not 4)
  - M15_adding_a_fresh_term_is_not_a_change: fails to compile (decide: adding the fresh term 2 keeps the listing free of repeats)
  - M16_refused_step_does_not_extend_the_record: fails to compile (the refused step puts the change on the list)
  - M17_refused_step_without_the_not_on_list_condition: fails to compile (a change already on the list is not refused again)
  - M18_idle_attempt_enters_the_loop: fails to compile (one attempt from the root does not reach oneLoop)
- Review round 1 (SOUND), findings as reported at that round:
  - [low] second_attempt_performs: The statement only gives ReachRM <s,R> <perform s c,[]> 2. It does not record the route through <s, c :: R>. Because written changes carry no presence side-conditions, a no-op attempt exists (remove of an absent pair, which is unobstructed and empties the list). So the bare conclusion also holds with c already on R (override, then a no-op) or with c unobstru
  - [low] docstring (module name): The header gets the layer right and says the statements are about the two specified step relations only. The module name 'ObstructionProtocolWitnesses' uses 'Witnesses', which can be read as performed-witnessing vocabulary. Nothing in the statements is a performed witnessing.
- What was done about the findings: Low findings fixed by the worker: `second_attempt_performs` restated with its two steps explicit so that both hypotheses are used; the header says that the countermodels are states of two specified step relations, not performed witnessing.
- Not checked by the reviewer: I did not re-verify ObstructionReadings (S11) beyond reading the definitions and lemmas used: St, identify with dedup, Step17, Reach17, ReachAll, givenA, oneLoop, identifyGivenA, given_fixture, ReachAll.nodup. I did not formally check that 5 is the minimum guarded length to pairState; it is not claimed. The dag_node fields (bucket, layer code, status_detail LEAN4_AND_PYTHON_VERIFIED) were not audited.

### S13: WitnessedDifference.GaugeCostDistance (DER-97)

- File `fm/lean/WitnessedDifference/GaugeCostDistance.lean`, receipt `docs/wdp_gauge_cost_distance_verification.json`, mutation test `tests/test_gauge_cost_distance_mutations.py`.
- Theorems: 181. Axioms seen: 25 none, 19 {propext}, 137 {propext, Quot.sound}.
- Review: FIXABLE, then SOUND. Status: **VERIFIED**. All five spec results verified. The carrier translation to Phi_1 stays OWED, as the plan requires.
- Carried:
  - H3V-05/23-cost-l1-distance (Twentythird/Cost.lean cost3_iff, cost3_iff_min; Rename.lean cost3_every_writing) -> cost3_iff, phi_of_same3, state_of_shift, changes_ge_shift, shift_attained, cost3_iff_min, cost3_of_minimiser, cost3_every_writing; helpers phi_le_of_reach_empty, reached_at_phi, Cost3.le_phi, phi_eq_shift, shiftSum_of_diff, reach_fixed_writing; new: shiftSum_minimiser_exists, cost3_exists [VERIFIED] The full exact minimum is carried in core Lean: lower bound for every sequence and every state of the result, attainment by additions for every g. cost3_iff_min is put together from changes_ge_shift and shift_attained. New here: some g attains the least shift sum, so every well-formed state has a cost. cost3_every_writing is an iff. The reading as an L1 distance to coboundaries is carried only as the unit-weight shift sum over ordered pairs with loops.
  - H3V-05/23-cost-l1-distance, omega ref TFQ-0003 (Phi_1 = min_T ||H - d0 T||_1) -> none (docstring section 'Carrier caveat'; edge SELF -> TFQ-0003 extends_to) [NOT_CARRIED] No Phi_1 statement. The shift sum is over n^2 ordered pairs with loops of a table that need not be antisymmetric; ZeroGap is about edge cochains of a declared complex. The carrier translation is OWED.
  - H3V-05/23-gradient-sameness (Twentythird/Same.lean Gen3, Same3, gen3_iff_same3; Rename.lean SameW3, Gen3.wf_iff, genW3_iff_sameW3) -> Gen3, Same3, Gen3.same3, Gen3.wf_iff, gen3_iff_same3, SameW3, GenW3, genW3_iff_sameW3, same3_iff_sameFixed, wf_needed, same23_needs_window; helpers Gen3.closure_le, GenW3.closure_le, GenW3.wf_and_sameW3, same_of_window [VERIFIED] Asked for by the verifier note. Both well-formedness hypotheses are used; wf_needed shows the statement fails for an ill-formed state. Same3 is windowed to the present terms and bridged to MarkedGaugeTransport.SameFixed.
  - H3V-05/23-raising-excess (Twentythird/Raise.lean excess_raise, excess_raiseTo_all, raise_wf, raise_size, excess_out) -> raise, raiseN, raiseTo, excess_raise, excess_raiseN, excess_raiseTo, excess_raiseTo_all, raise_wf, raise_size, excess_out [VERIFIED] Stated on atom lists for present terms, which the cost statements need; the table-level shift lemmas of RootGaugeNormalization and MarkedGaugeTransport are cited, not repeated.
  - H3V-05/23-nothing-certificate (Twentythird/Nothing.lean Same3.loop, Same3.twoWay, Same3.around, same3_nothing_iff) -> Same3.loop, Same3.twoWay, Same3.around, same3_nothing_iff_obstructionFree [VERIFIED] The certificate is read off RootGaugeNormalization.finite_obstruction_certificate_complete, not re-derived. sameW3_nothing_iff and arcThree_not_nothing are not carried.
  - H3V-05/23-cost-closed-forms (Twentythird/Cost.lean cost3_two, phi_ge_around, cost3_three_ge, loops_and_two_way_do_not_fix_the_cost) -> cost3_two, phi_ge_around, cost3_three_ge, triTwelve, triSix, loops_and_two_way_do_not_fix_the_cost; helpers shiftSum_two, shiftSum_two_least, reach_three_ge, cost3_three_of_meets [VERIFIED] cost3_three_ge without the source's unused well-formedness hypothesis. Three terms: lower bound only, no closed form.
  - H3V-05/23-cost-parity-rise (Twentythird/Cost.lean Step.cost3_odd, Step.not_same3, Step.cost3_le, adding_a_term_raises_the_cost) -> step_not_same3, Cost3.parity, step_cost3_odd, step_cost3_le, phi_cost_step_le, fewest_step_cost_le, pairK, adding_a_term_raises_the_cost, fewest_step_fixture, phi_cost_without_fewest; helpers reach_size_parity, reach_parity_same3 [VERIFIED] The source Step.cost3_le carries Cost3 G (phi G) without using it. Here step_cost3_le has no such hypothesis (bound phi G + 1 for every well-formed G). phi_cost_step_le states the rise of at most one under G.WF and Cost3 G (phi G), both used. fewest_step_cost_le is its corollary: Fewest G enters only through G.WF and Cost3 G (phi G), and the no-pair part of Fewest G is not used. phi_cost_without_fewest is a state under the hypotheses of phi_cost_step_le that does not assert the fewest.
  - H3V-05/23-fewest-criterion (Twentythird/Fewest.lean Fewest, Fewest.plain, fewest_iff, fewest_two_iff, four_single_terms_do_not_find_the_fewest) -> Fewest, Fewest.plain, fewest_iff, fewest_two_iff, fourWitness, four_single_terms_do_not_find_the_fewest, fewest_two_fixtures; helpers Fewest.size_le_phi, phi_eq_size_of_plain, natAbs_add_eq_iff; new: shiftSum_exchange, local_min_global, fewest_iff_no_set_lowers [VERIFIED] The criterion by sets of terms raised once (source paper D7; the docstring of the source's Fewest.lean says D5; no Lean name there) is carried in Lean through an exchange inequality for the shift sum. The four-term fixture is read off this criterion with the set {0, 3}.
  - H3V-05/23-fewest-criterion: single-term raisings suffice up to 3 terms (paper/twentythird/paper.md, computed) -> none [NOT_CARRIED] Paper and computation only in the source; not claimed here. Only the two-term criterion and the four-term witness are stated.
  - H3V-05/23-two-additions-undo (Twentythird/Rename.lean two_additions_undo3) -> two_additions_undo3, two_additions_not_undone22 [VERIFIED] The two changes are part of the statement (Reach ... 2); the seed-22 contrast is added.
  - H3V-05/22-exchange (Twentysecond/Swap.lean St.swap, plain_swap, excess_swap, phi_swap, same_swap_iff, swap_wf, Step.swap) -> swap, plain_swap, swap_swap, excess_swap, phi_swap, same_swap_iff, swap_wf, step_swap, reach_swap; helpers count_swap, same_swap, swap_remove, swap_identify; new: same3_swap, cost3_swap [VERIFIED] The exchange is also carried to the seed-23 sameness and cost.
  - H3V-05/22-excess-sameness, generated part (Twentysecond/Same.lean Gen, gen_iff_same) -> Gen, Gen.same, gen_strip, gen_plain, gen_iff_same, Gen.wf_iff; helpers Gen.closure_le, gen_pair, plain_pair_perm [VERIFIED] same_iff_excess is already in PairExcessCost (DER-88) and is used, not restated.
  - Twentysecond/Rename.lean (IsRw, St.rename, plain_rename, phi_rename, Same.rename, SameW, fewest_changes_every_writing); Twentythird/Rename.lean (excess_rename, Same3.rename, Cost3W) -> IsRw, rename, plain_rename, rename_wf, phi_rename, same_rename, excess_rename, SameW, fewest_changes_every_writing, same3_rename, Cost3W, rewriting_fixture; helpers excess_rename_inv, same3_rename_back, mapT_cancel [VERIFIED] No wave2 result id of its own; covered by the slice title (seed-22 swap/rename). A rewriting is given with its inverse on the present terms.
- Restatements and why:
  - Carrier is PairExcessCost.St (wave 1): St, Step, Reach, plain, excess, phi, gridSum and fewest_changes are imported, not repeated; St.swap, St.rename, Step.swap, Same.rename, Same3.rename, Step.not_same3, Step.cost3_odd, Step.cost3_le become swap, rename, step_swap, same_rename, same3_rename, step_not_same3, step_cost3_odd, step_cost3_le.
  - step_cost3_le: the source hypothesis Cost3 G (phi G) is unused in the source derivation and is dropped. phi_cost_step_le is the statement c' <= c + 1 under G.WF and Cost3 G (phi G), both used; fewest_step_cost_le is kept in the Fewest form as its corollary, and its docstring says that Fewest G enters only through G.WF and Cost3 G (phi G), the no-pair part being unused.
  - cost3_three_ge: the unused hypothesis G.WF is dropped.
  - cost3_every_writing: both directions (source has Cost3 G c -> Cost3W G c).
  - adding_a_term_raises_the_cost: pairK k is term 0 raised k times (raiseN), and Step (pairK k) (pairK k).addTerm is a conjunct of the statement.
  - two_additions_undo3: Reach G ... 2 is a conjunct on both sides; two_additions_not_undone22 added.
  - four_single_terms_do_not_find_the_fewest: together fourWitness.A = [] added as a conjunct.
  - same3_nothing_iff of the source is replaced by same3_nothing_iff_obstructionFree, read off RootGaugeNormalization.
  - New against the source's Lean: shiftSum_minimiser_exists, cost3_exists, shiftSum_exchange, local_min_global, fewest_iff_no_set_lowers, changes_ge_shift, shift_attained, same3_swap, cost3_swap, phi_cost_step_le, same3_iff_sameFixed, the closure principles Gen.closure_le, Gen3.closure_le, GenW3.closure_le, and the negative fixtures.
  - Provenance, measured by a line-set comparison (code lines after the namespace line, comments and docstrings left out, trimmed, against the trimmed lines of the nine cited source files): 230 of 1248 code lines (18.4 percent) equal a source line; 43 of 66 definition lines, 48 of 364 statement lines, 139 of 816 derivation lines, of which 56 are longer than twelve characters. With the reviewer's script (docstring lines counted in the total): 230 of 1347, 17.1 percent. The first version had 704 of 1354 (52.0 percent; 49.5 percent with the reviewer's script).
  - Close to the source: the definitions (Gen, Gen3, GenW3, IsRw, raiseAtoms, raise, raiseN, raiseTo, lowBound, lift, Same3, SameW3, Cost3, Cost3W, shiftSum, Fewest, swap, rename, SameW, fourWitness, raiseAllBut, triTwelve, triSix) and the theorem statements that carry a source name. Derivations still close to the source: count_raiseAtoms_r, count_raiseAtoms_s, excess_raise, excess_raiseTo_all (short case splits or one rewrite).
  - Derivations written anew in the revision, except the counts of raised atoms (count_raiseAtoms_r, count_raiseAtoms_s, excess_raise, excess_raiseTo_all) and the case split inside natAbs_add_eq_iff, which still follow the source; no statement changed: closure principles for Gen, Gen3, GenW3 in place of repeated inductions; Same3.refl, Same3.symm, Same3.trans read off same3_iff_sameFixed; the cost section on phi_le_of_reach_empty, reached_at_phi, Cost3.le_phi, phi_eq_shift, shiftSum_of_diff, with cost3_iff_min put together from changes_ge_shift and shift_attained; cost3_two through shiftSum_two and shiftSum_two_least; the three-term bound through reach_three_ge and cost3_three_of_meets; parity through reach_size_parity and reach_parity_same3; the fewest section through phi_eq_size_of_plain, Fewest.size_le_phi, natAbs_add_eq_iff and the set criterion; the rewriting section through excess_rename_inv, same3_rename_back, GenW3.wf_and_sameW3, reach_fixed_writing.
  - Helper theorems added in the revision (48): count_map_injOn, wf_cons, plain_pair_perm, phi_le_of_reach_empty, reach_size_parity, Gen.closure_le, gen_pair, count_swap, same_swap, swap_remove, swap_identify, mapT_cancel, excess_rename_inv, ite_lt_succ, of_pos_ite, length_raiseAtoms_le, length_raiseAtoms_gt, count_out, Gen3.closure_le, Gen3.refl, same_of_window, Cost3.of_same3, reached_at_phi, Cost3.le_phi, shiftSum_of_diff, phi_eq_shift, excess_raiseTo_shift, same3_raiseTo, shiftSum_two, shiftSum_two_least, reach_three_ge, cost3_three_of_meets, wf_of_check, reach_parity_same3, nothing_wf, same3_raiseN, phi_eq_size_of_plain, Fewest.size_le_phi, phi_cost_step_le, natAbs_add_eq_iff, phi_eq_shift_zero, phi_raise_set, same3_rename_back, GenW3.closure_le, GenW3.wf_and_sameW3, reach_fixed_writing, reach_add_add, phi_cost_without_fewest.
  - After the second review (integrator): same3_raiseN no longer assumes the raised term is present (derived by induction from same3_raise), and phi_cost_without_fewest states well-formedness of its fixture as a conjunct.
- Admissions: S0_lean_core_host (Lean 4.33 core; axioms propext and Quot.sound only); S5_additive_cost_target (cost = number of changes along a sequence); M1_carrier_multiplicity (assertions as atom lists counted with multiplicity); M3_step_history_dynamics (results compared through sequences of Step changes); chosen carrier PairExcessCost.St (n terms 0..n-1, List Atom, order of the list not data); inherited readings C-inh (ninth seed's states and changes) and C-J1 (one x r y with one x s y asserted together, x = y allowed); reading C-H1 (any present term may be raised any number of times) and the given raising sentence; chosen readout: integer excess table and unit-weight shift sum over ordered pairs with loops; Cost3 defined as the least change count over all states of the result; Fewest counts atoms; a rewriting is a pair f, g with IsRw n f g (inverse supplied); well-formedness St.WF as a standing hypothesis of the cost statements.
- Not carried or open:
  - OWED: carrier translation between the shift sum (unit weight over all ordered pairs of present terms, loops included, table not antisymmetric) and Phi_1 of TFQ-0003 on edge cochains. No equality is stated; the wave2 phrase 'L1 obstruction distance' is carried only as n + least shift sum.
  - Not claimed: single-term raisings find the fewest with at most three terms (source paper and computation only).
  - Not claimed: a three-term closed form; only the lower bound cost3_three_ge, met by triTwelve and triSix.
  - Not carried: SameW as an equivalence and genW_iff_sameW (seed 22), sameW3_nothing_iff, arcThree_not_nothing, raise_all_gen, readBack and Map.lean, merge_loses3, Merge.lean, Undo.lean, Record, the ninth and seventh seed comparisons; addTerm_not_respected is left to MarkedGaugeTransport.added_term_triangle_obstruction.
  - Well-formedness is a hypothesis of the cost statements. It is shown necessary only for gen3_iff_same3 and step_not_same3 (wf_needed); for cost3_iff_min, cost3_two and the fewest criteria no necessity is claimed.
  - cost3_exists gives existence of a minimiser by descent on the value of the shift sum, with a decidable check over the listed sets of terms at each stage; no function computing the cost is defined.
  - WdpBatch4.Same23 is not the seed-23 sameness of states with finitely many terms when read on whole excess functions (same23_needs_window). The module bridges to the windowed MarkedGaugeTransport.SameFixed. No existing file is changed.
- Mutations (24, each fails to compile; the unmutated module compiles):
  - M01_same3_window_one_too_wide: fails to compile (window of Same3 widened to n + 1: the bridge same3_iff_sameFixed fails first (false for an ill-formed state), then same3_raise (raising a term is no longer a sameness) and gen3_iff_same3; 19 errors)
  - M02_shift_sum_wrong_sign: fails to compile (shift sum with g x + g y: shiftSum_of_diff, phi_eq_shift, the exchange inequality and shiftSum_two fail (rewrite finds no match, mismatch, omega))
  - M03_minimum_without_term_count: fails to compile (minimum stated without the n terms (mismatch in cost3_iff_min against changes_ge_shift and shift_attained))
  - M04_term_sets_half_listed: fails to compile (masks lists half of the term sets: masks_complete fails (mismatch))
  - M05_two_terms_difference_not_sum: fails to compile (two-term closed form with e01 - e10 (mismatch in cost3_two against the least value of shiftSum_two_least; fewest_two_iff fails too))
  - M06_three_terms_bound_too_high: fails to compile (three-term lower bound 4 + ... (mismatch in cost3_three_ge against reach_three_ge))
  - M07_loops_and_two_way_fix_the_cost: fails to compile (triTwelve claimed to cost 6 like triSix (the value phi triTwelve = 12 does not fit))
  - M08_change_moves_cost_evenly: fails to compile (cost sum claimed even after one change (omega fails))
  - M09_fewest_step_no_rise: fails to compile (no rise from a state asserting the fewest (mismatch with phi_cost_step_le))
  - M10_added_term_rise_halved: fails to compile (cost after adding a term claimed 3 + k (the value 3 + 2k does not fit))
  - M11_fewest_two_one_sign_only: fails to compile (two-term criterion with one strict sign (the rewrite with natAbs_add_eq_iff finds no match))
  - M12_four_witness_single_term_lowers: fails to compile (a single raising claimed to lower phi of fourWitness (decide refutes))
  - M13_four_witness_pair_gain_three: fails to compile (pair of raisings claimed to gain 3 (decide refutes))
  - M14_raise_wrong_sign: fails to compile (raising shift with + [v = x] (omega fails in excess_raise))
  - M15_exchange_keeps_excess: fails to compile (exchange claimed to keep the excess (mismatch in excess_swap; same3_swap fails too))
  - M16_two_additions_on_three_terms: fails to compile (two additions claimed to return on three terms (mismatch: the derivation needs two terms))
  - M17_generated_sameness_is_seed22: fails to compile (Gen3 claimed to be seed-22 Same (mismatch in gen3_iff_same3; raising is not a seed-22 sameness))
  - M18_unwindowed_same23_holds: fails to compile (WdpBatch4.Same23 claimed between pairK 1 and nothing (the refutation no longer fits the goal))
  - M19_cost_definition_strict: fails to compile (the strict bound makes Cost3 unsatisfiable, so cost3_two, cost3_exists and fewest_iff become false; the first reported error is the broken derivation of Cost3.unique, which stays true)
  - M20_one_change_no_rise_over_phi: fails to compile (one change claimed to end at cost at most phi G (mismatch with Step.phi_le; phi_cost_step_le fails too))
  - M21_fewest_by_single_terms: fails to compile (fewest criterion by single terms (mismatch; false by fourWitness))
  - M22_rewriting_leaves_table_in_place: fails to compile (rewriting claimed to leave the excess table in place (show fails in excess_rename))
  - M23_flip_not_one_to_one: fails to compile (flip01 sends both terms to 1: flip01_isRw fails (decide refutes))
  - M24_stray_loop_made_well_formed: fails to compile (strayLoop given one term: wf_needed fails (term counts differ))
- Review round 1 (FIXABLE), findings as reported at that round:
  - [medium] docstring (header lines 29-31, provenance sentence): No whole file is copied, but much more than the three named items is line for line the source. About 50% of all code lines after the namespace (704/1421) match a stripped line of the nine cited legacy files exactly. Leaving out lines of 12 characters or fewer (such as `omega`, `· rfl`), 46% match (531/1158). Declarations that are 90-100% identical to the sou
  - [low] fewest_step_cost_le: True as stated. But Fewest G is used only through its consequence Cost3 G (phi G). The together G.A = [] part of Fewest is not needed. The source's reading (hypothesis Cost3 G (phi G)) follows at once from step_cost3_le, and the version with Cost3 G (phi G) in place of Fewest compiles too. So the Omega statement is a little weaker than the most general form 
  - [low] docstring (Carried here and not in the source's Lean): The source paper (paper/twentythird/paper.md item 8) cites the criterion as D7. Only the source's Fewest.lean docstring says D5. The label is inherited from that docstring, but it does not match the paper.
- Review round 2 (SOUND), findings as reported at that round:
  - [low] mutation M19_cost_definition_strict (first failure in Cost3.unique): Under M19 (c < k in Cost3) Cost3 can never hold, so Cost3.unique is vacuously TRUE. Its failure is a broken proof script (Nat.le_antisymm given a strict bound), not a false statement. The mutant is still killed for a real reason: it makes false cost3_two, cost3_exists, cost3_iff_min (right to left), fewest_iff, cost3_every_writing and others, and these error
  - [low] same3_raiseN (new helper): The statement holds without hx. same3_raise (no hx) iterates to Same3 G (raiseN G x m) for every x, because raising an absent term touches no cell inside the window. hx is used only because the proof goes through Gen3.raise. It is an unnecessary hypothesis on a helper and does not affect any result.
  - [low] phi_cost_without_fewest: The statement is Cost3 G (phi G) and not Fewest G for G = <2,[0r0,0s0]>. G.WF, the other hypothesis of phi_cost_step_le, holds (wf_of_check), but it is not a conjunct of the statement. The fixture does show what its docstring says: phi G = 2 = the cost (cost3_two), and not Fewest because the pair 0r0/0s0 is asserted together. A Step from G with costs on both
  - [low] hunk S13.json dag_node statement: The module header's own Provenance section is more accurate: the derivations of count_raiseAtoms_r/_s, excess_raise and excess_raiseTo_all still follow the source. natAbs_add_eq_iff, listed as written for this module, also carries the source fewest_two_iff case split (by_cases ... Or.inr ⟨by omega, by omega⟩) moved into a helper. 139 of 816 derivation lines 
- What was done about the findings: Proofs rewritten from the statements after the first review measured about 50 percent of code lines equal to the source and a header that said otherwise; all 133 statements unchanged, 48 helper theorems added, `fewest_step_cost_le` made a corollary of the sharper `phi_cost_step_le`. Second review: SOUND, 17 to 18 percent. Its low findings were then fixed by the integrator: `same3_raiseN` no longer assumes the raised term is present, `phi_cost_without_fewest` states well-formedness of its fixture, and the slice text no longer says that every derivation is new.
- Not checked by the reviewer: I did not check in Lean whether the WF hypotheses of Cost3.le_phi, Fewest.size_le_phi, cost3_three_of_meets and phi_cost_step_le are removable; I argued it only, and the header does not claim they are needed. The imported PairExcessCost, MarkedGaugeTransport and RootGaugeNormalization were taken as built. The line-set copy measure does not catch near-verbatim lines that differ by renames; the per-declaration reading suggests this adds little now. Round-1 statements were recovered from the round-1 reviewer's probe copy, not from a repository revision.

### S14: WitnessedDifference.TriangleBlindness (DER-98)

- File `fm/lean/Math/WitnessedDifference/TriangleBlindness.lean`, receipt `docs/wdp_triangle_blindness_verification.json`, mutation test `tests/test_triangle_blindness_mutations.py`.
- Theorems: 19. Axioms seen: 8 none, 1 {propext}, 10 {propext, Quot.sound}.
- Review: SOUND. Status: **VERIFIED**.
- Carried:
  - H3V-05/25-blind-classification: Blind.blind_three_iff -> blind_three_iff, blind_triangle, blind_three_not_nothing, arc_not_blind, one_way_not_blind [VERIFIED] Restated as Blind 3 e iff (around 0 1 2 = 0 and two-way total 0) over all ordered triples; the around conjunct is kept and each conjunct has a negative fixture.
  - H3V-05/25-blind-classification: Blind.blind_four, blind_four_not_nothing -> blind_four, blind_four_not_nothing, blind_four_conclusion_not_blind [VERIFIED] Forward implication only.
  - H3V-05/25-blind-classification: Blind.blind_four converse (paper only) -> (none) [NOT_CARRIED] Paper-only in the source; the conclusion of blind_four alone does not give blindness (fixture), so no iff is claimed.
  - H3V-05/25-blind-classification: Blind.blind_five, blind_twoWay_five -> blind_five, three_others, blind_loops_not_nothing [VERIFIED] Zero loops and n>=5; two-way sums derived via blind_triangle on ten triples.
  - H3V-05/25-cone-decides: Blind.cone_decides -> cone_decides, gradient_is_nothing, cone_needs_two_way, cone_needs_loops [VERIFIED] Table-level; carried directly, not via RootGaugeNormalization.
  - H3V-05/25-cone-decides: Blind.two_triples_do_not_decide -> two_triples_do_not_decide [VERIFIED] Concrete n=4 table, decided.
  - H3V-05/25-cone-decides: Same3 against the empty list (exact gradient) -> nothing_iff_gradient [VERIFIED] Table-level equivalence of Nothing with an exact gradient.
- Restatements and why:
  - Legacy St/Same3 states replaced by integer tables Nat->Nat->Int; Nothing is defined by the criterion of the source same3_nothing_iff (loops, two-way sums, sums around all triples zero); the source lemma itself is not carried, the gradient form is.
  - blind_three_iff quantifies over all ordered triples of three different terms (Blind 3 e), the source compared only the two orientations of (0,1,2).
  - blind_five proof uses the triangle identity on ten triples rather than twenty oriented sums.
  - two_triples_do_not_decide states the triples through 0 on pairs {1,2},{1,3} vanish, {2,3} gives 1, in one decided conjunction.
  - cone_decides drops the legacy hypothesis c < n (strengthening; the verifier showed it redundant); gradient_is_nothing now holds for every n.
  - Nothing is carried as equivalent to an exact gradient (nothing_iff_gradient), the legacy Same3-with-empty-list notion; its generation by state changes is not carried.
  - three_others is rederived from a decided finite check (three_others_small) by capping; around_repeat is a new shared helper; blind_five and cone_decides are restructured, not line copies.
- Admissions: S0_lean_core_host; chosen carrier: Nat terms below n, Int entries; chosen readout: loops, two-way sums, sums around triples; Nothing defined by criterion (source equivalence same3_nothing_iff not carried).
- Not carried or open:
  - Legacy Same3 sameness, filled triples and Told are not carried.
  - Four-term converse not carried (paper only).
  - No Omega import: RootGaugeNormalization/BalancePreservingEdits would not shorten the proofs; the cone-versus-normal-at-root link is only mentioned.
  - Legacy Same3 as a relation between states and its generation by state changes remain not carried.
- Mutations (10, each fails to compile; the unmutated module compiles):
  - M1_three_total_nonzero: fails (blind_three_iff statement false: total = 1)
  - M2_blind_three_entry: fails (blindThree no longer blind, decide)
  - M3_four_total_one: fails (blind_four total = 1 not derivable)
  - M4_five_bound_four: fails (omega: n=4 gives no fifth term)
  - M5_two_triples_two_way: fails (two-way sum nonzero, decide)
  - M6_arc_around_zero: fails (sum around 0,1,2 is 1, decide)
  - M7_loop_table_zero: fails (table becomes nothing, decide)
  - M8_blind_four_entry: fails (blindFour no longer blind, decide)
  - M9_third_triple_vanishes: fails (sum around 0,2,3 is 1, decide)
  - M10_nothing_drops_loops: fails (Nothing weakened; blind_five/fixtures no longer typecheck/decide)
- Review round 1 (SOUND), findings as reported at that round:
  - [low] docstring (admission on Nothing): The difference is recorded honestly and the notions coincide. Legacy Same3 (Twentythird/Same.lean:38) is defined directly as 'same n and exists g with excess G x y = excess H x y + (g x - g y)', i.e. against the empty list 'excess is an exact gradient on the n terms'; generation by state changes is the separate Gen3 / gen3_iff_same3. The table form of the le
  - [low] cone_decides: That is true and labelled as such. Moreover hc can be removed: the statement holds for every c. For c >= n, h3 together with the zero two-way sums forces s x = e c x + e x c to satisfy s x + s y = 0 for every pair of different x and y, which makes every sum around three different terms zero. For n <= 2 the hypotheses hl and h2 already give Nothing. The legac
  - [low] three_others, cone_decides, blind_five (second half): three_others has the same case split and witness order as the legacy proof. The proof of cone_decides follows the legacy proof line by line (s2, p, same case split, same final six facts). The non-distinct case split of blind_five matches the legacy one. blind_triangle, blind_five's two-way step (10 triangle identities instead of 20 oriented sums), blind_thre
- What was done about the findings: Low findings fixed: `nothing_iff_gradient` added to tie Nothing to the legacy gradient form, and the unneeded hypothesis `c < n` dropped from `cone_decides`.
- Not checked by the reviewer: I did not check that every Int table on n terms arises as the excess of a legacy St assertion list. It holds by counting, since any integer is a count of r minus a count of s, but it was not formalized, so the table carrier being equivalent to legacy states is argued, not compiled. I did not open or compare RootGaugeNormalization. I did not compile the legacy files themselves.

### S15: WitnessedDifference.TwoRelationChangeCost (DER-99)

- File `fm/lean/WitnessedDifference/TwoRelationChangeCost.lean`, receipt `docs/wdp_two_relation_change_cost_verification.json`, mutation test `tests/test_two_relation_change_cost_mutations.py`.
- Theorems: 39. Axioms seen: 9 none, 4 {propext}, 26 {propext, Quot.sound}.
- Review: FIXABLE. Status: **PLAUSIBLE**. The ninth-seed results are verified. Three results are carried only as ninth-seed analogues and the eighth-seed cost additivity is OWED.
- Carried:
  - H3V-02/ninth-state-model (Ninth/State.lean NDSt, size9_eq) -> PairExcessCost.St, St.size (reused); size_split, size_parts [VERIFIED] Carrier reused from PairExcessCost (atom list, sum reading); multiplicity functions over Finset not rebuilt.
  - H3V-02/first-change-adds-term (first_change_adds_term9) -> PairExcessCost.first_change_adds_term (not restated) [VERIFIED] Already carried by DER-88; cited in the module docstring.
  - H3V-02/size-step-pm1 (Step9.size_step, Reach9.size_parity) -> PairExcessCost.Step.size_step (reused); step_parity, reach_parity [VERIFIED] No WF hypothesis needed on the list carrier.
  - H3V-02/fewest-changes-equals-size (fewest_changes9, reach9_by_additions, fewest_changes9_lower) -> fewest_changes_size, addReach_state, size_le_length, shortest_attained_by_additions [VERIFIED] Stated with IsMin over Reach empty g; exact list equality of the target.
  - H3V-02/shortest-are-additions (shortest_are_additions9) -> shortest_are_additions, addReach_iff_size, non_shortest_uses_removal [VERIFIED] Stronger iff form: additions only iff size rises by the length.
  - H3V-02/cost-not-sum-of-parts (cost_adds_up9, cost_adds_up9_swapped, cost_not_sum_of_parts9, one_term_parts9) -> cost_adds_up, cost_not_sum_of_parts, one_term_costs_not_sum, part_fewest_changes, part_minimum_same_with_and_without_restriction [VERIFIED] Stated for minima of sequences of changes, not rfl on size; both q via q.other; part costs are minima in the single-relation system StepOn (isOn q). The restriction of added atoms to relation q does not change the part minimum (stated with and without it).
  - H3V-02/results-are-wf-states (result9_iff, empty9_is_a_result) -> result_iff [VERIFIED] results_pair9 not stated separately.
  - H3V-01/eighth-cost-additive (costA8_eq) -> cost_adds_up (ninth form) [NOT_CARRIED] Eighth with two given names not carried; ninth analogue carried.
  - H3V-01/eighth-reach-r-part (reach8_iff_r) -> reach_exact_iff, reach_decided_by_part, reach_exact_needs_hp [PLAUSIBLE] Ninth form: reachability is decided by the terms, hence by the q-part; names version not carried.
- Restatements and why:
  - Carrier is PairExcessCost.St (atom list, exact list equality), not NDSt (Finset terms, multiplicity maps).
  - Parity and size step need no well-formedness hypothesis on the list carrier.
  - cost_adds_up9 (rfl) replaced by additivity of minima over sequences.
  - Seventh seed on a part is the restricted change system StepOn (isOn q) on St; NSt, Step7 and the embeddings are not rebuilt.
  - Reachability criterion is stated for exact target states and any restriction p on added atoms.
- Admissions: S0_lean_core_host; S5_additive_cost_target (cost = number of changes); M1_carrier_multiplicity (atom lists); M3_step_history_dynamics (sequences of changes); chosen carrier PairExcessCost.St with exact list equality; sum reading of identification; chosen change system of four changes.
- Not carried or open:
  - Eighth seed with two given names (costA8_eq, reach8_iff_r, givenA4/givenB4) not carried.
  - Relation exchange (swap) and Reach9.proj, ofR embeddings not carried; additivity stated for both q instead.
  - Cycle, symmetry, totality and unboundedness results of Ninth/Reach.lean not carried.
  - DER-18 not used: no monotone-measure theorem from InternalMetatheory is imported.
  - The imported lemmas Reach.size_le and Reach.additions are specialised at the empty start (size_le_length, shortest_are_additions); the new content is fewest_changes_size and addReach_state.
- Mutations (16, each fails to compile; the unmutated module compiles):
  - M1_minimum_off_by_one: fails to compile (minimum claimed g.size+1 (type mismatch with attaining sequence))
  - M2_step_parity_even: fails to compile (parity claimed even (omega fails))
  - M3_reach_parity_odd: fails to compile (sum of sizes and length claimed odd (omega fails))
  - M4_additivity_wrong_total: fails to compile (total of q instead of other relation (size identity mismatch))
  - M5_parts_sum_without_terms: fails to compile (part minima sum without shared terms (mismatch))
  - M6_addition_raises_by_two: fails to compile (addition raises size by two (omega fails))
  - M7_shortest_length_too_long: fails to compile (shortest length g.size+2 (omega fails))
  - M8_criterion_drops_empty_start: fails to compile (reachability criterion without empty start (mismatch))
  - M9_bad_state_made_well_formed: fails to compile (bad state with one term is well formed (decide refutes))
  - M10_pair_state_size_wrong: fails to compile (pairState size 2 (decide refutes))
  - M11_one_term_fixture_size: fails to compile (oneTerm size 2 (decide refutes))
  - M12_part_decided_by_wrong_criterion: fails to compile (reach_decided_by_part with the parts swapped (type mismatch))
  - M13_exact_vs_result_wrong_result_cost: fails to compile (exact_vs_result with result cost 0 (mismatch with phi = 1))
  - M14_part_minimum_off_by_one: fails to compile (part_fewest_changes with minimum size+1 (mismatch with attaining sequence))
  - M15_restricted_class_not_smaller: fails to compile (restricted class renamed to relation s (the s-atom is then a change; goal unsolved))
  - M16_hp_fixture_atom_is_r: fails to compile (hp fixture with an r-atom (no longer unreachable; goal unsolved))
- Review round 1 (FIXABLE), findings as reported at that round:
  - [medium] part_cost_needs_relation_restriction (and header 'Negative fixtures', StepOn/ReachOn docstrings): The statement shows only that StepOn (isOn .r) is a proper subclass of Step: one s-atom addition is in Step and not in StepOn. The restriction carries no weight in any theorem. The part's minimum is the same under the unrestricted four changes, IsMin (Reach empty (part q g)) (part q g).size = fewest_changes_size (part_wf hw). cost_adds_up also holds verbatim
  - [low] docstring (Contents, reach_exact_iff bullet): reach_exact_iff also assumes hp : ∀ a ∈ H.A, p a, and this hypothesis is needed. Without it the iff is false for p = isOn .r and H containing an s-atom. The theorem's own docstring states it; the header bullet does not.
  - [low] shortest_are_additions, addReach_iff_size (reverse direction), size_le_length: Each is a one-line specialisation of PairExcessCost.Reach.additions or Reach.size_le at G = empty. They are honest, since the header says the lower bound is not re-derived, but they add no content beyond the imported module. fewest_changes_size is new content: PairExcessCost.fewest_changes is about phi and a Same-target, not size and the exact target.
  - [low] tests/test_two_relation_change_cost_mutations.py: All 11 mutants fail for a mathematical reason: omega, a type mismatch against the size identity, or decide refuting a fixture value. None fails on an unbound name or a syntax error. No mutant touches reach_decided_by_part, part_fewest_changes, exact_vs_result's statement (3 vs 1), result_iff or the restriction fixture. M10 and M11 mutate internal 'have' line
- What was done about the findings: The mislabelled fixture was renamed and restated (`restricted_step_class_is_smaller`, `part_minimum_same_with_and_without_restriction`, `reach_exact_needs_hp`). The integrator re-read the changed statements; no second independent round.
- Not checked by the reviewer: PairExcessCost was not re-verified; its St, Step, Reach.size_le, Reach.additions and fewest_changes were taken as stated after reading their signatures. The legacy Seventh/Eighth Step systems were not compared constructor by constructor beyond Step9, so the claim that StepOn (isOn q) on q-only states equals the seventh seed's Step7 was checked only informally.

### S16: LocalStrategyCapacity (DER-100)

- File `fm/lean/LocalStrategyCapacity.lean`, receipt `docs/local_strategy_capacity_verification.json`, mutation test `tests/test_local_strategy_capacity_mutations.py`.
- Theorems: 45. Axioms seen: 2 none, 1 {propext}, 42 {propext, Quot.sound}.
- Review: SOUND. Status: **PLAUSIBLE**. The capacity bound and the class exclusion are verified. The 2^w signature bound is carried for abstract signatures only; the source reader and aggregation layer is not modelled.
- Carried:
  - L57-lean4-code/coloured-capacity-bound (CapacityBound.lean: capacity_bound, local_view_blind, encode_inj, encode_lt, colourBall, colourBall_length, colourBall_bounded, ViewLocal) -> colour_window_collision, capacity_bound, local_view_blind, digit_split, encode_lt, encode_inj, colourBall_length, colourBall_bounded, mem_ball_iff, window_on_chain [VERIFIED] Restated: locality on the deep interior only, colour bound on the carrier only, arbitrary view type, view-free window statement split off. The class is larger than the source class, so the statement implies the source one. encode is one fold with the source values; encode_lt and encode_inj keep the source statements and are derived anew through digit_split; colourBall and colourBall_length are carried unchanged (named in the header Provenance section).
  - L57-lean4-code/g1-class-exclusion (LocalStrategy.lean: strategy_capacity_collision, finite_local_not_clears, finite_local_not_identityGrade, g1_local_finite_alphabet_class; G1Class.lean: g1_class_exclusion) -> strategy_capacity_collision, clearing_alphabet_lower_bound, finite_local_not_clears, g1_class_exclusion, identityGrade_implies_clears, baseObstructed_iff, inherited_obstruction_iff [VERIFIED] Class-relative core carried: failure to clear at every chain length from the threshold on, not Clears, not IdentityGrade. LocalStrategy and FiniteDeclaration are ported from LocalStrategy.lean without the import label field.
  - L57-lean4-code/g1-class-exclusion (LocalStrategy.lean: Fires, fires_every_strategy, RecurringImport, OneTimeIdentity; G1Class.lean: local_strategy_cycle_impossible and the first and third conjunct of g1_class_exclusion) -> inherited_obstruction_iff (chain fact only) [NOT_CARRIED] Fires S never reads S, RecurringImport and OneTimeIdentity are values of a label no hypothesis reads, and the third conjunct follows from not Clears. The wave2 wording 'every member Fires ... no cycle without RecurringImport' is the overread the verifier notes warn about; only the chain fact (an inherited obstructed pair exists exactly when 3 <= n) is stated.
  - L57-lean4-code/local-strategy-classification (LocalStrategy.lean: bare_classification, presence_classification, depthTwo_classification, depthTwo_clears_n4, perPair_not_finite, valued_not_finite, valued_clears, bare_not_identityGrade, class_nonvacuity; G1Class.lean: clears_does_not_imply_not_fires) -> bare_classification, presence_classification, depthTwo_classification, stagewise_classification, valued_classification, radiusTwo_classification, class_nonvacuity, clears_does_not_imply_not_fires, structuralColour_lt_eight, bare_clearsOn_iff, presence_same_kernel, depthTwo_clearsOn_iff, clearsOn_of_lt_three, point_code_local, radius_zero_minimum_alphabet [VERIFIED] Restated with exact clearing ranges (bare n < 3, depthTwo n <= 4), presence with an explicit bit, perPairFreshMark replaced by stagewiseFreshMark, valued at every radius, and clears_does_not_imply_not_fires about one named pair. class_nonvacuity gains a radius-2 conjunct and its docstring says that the every-radius inhabitant is constant; radiusTwo_classification (new, no source counterpart) gives a two-colour radius-2 member with a view that is not constant, clearing exactly n < 38.
  - L57-lean4-code/local-strategy-classification (LocalStrategy.lean: presence_eq_bare, perPair_recurring, perPair_identityGrade, valued_oneTimeIdentity) -> - [NOT_CARRIED] presence_eq_bare is rfl on a definition; the other three are facts about the unread import label or about a strategy whose colour and view are those of valued.
  - L57-lean4-code/choice-free-pigeonhole (Pigeonhole.lean: pigeonhole) -> collision_of_lt, collision_forced_iff [VERIFIED] Collision-existence lemma added as asked: any M < N, ordered pair p < q, exactness as an iff. Derived from pigeonhole_inj_le by a bounded decidable search.
  - L57-lean4-code/choice-free-pigeonhole (Pigeonhole.lean: nodup_length_le and its list lemmas, upto) -> ProfilePreorderAndGenerator.pigeonhole_inj_le (not restated) [NOT_CARRIED] Same content as the injection bound already in Omega under DER-26; a second derivation would duplicate it.
  - L57-lean4-code/g1-receipt-check (code/derivation/g1_class_receipt.py, local_strategy.py, run_local_strategy.py) -> - [NOT_CARRIED] The receipt hashes source declarations and the source toolchain, and the replay stops at chain bound 15. Outside this slice's three outputs; the Lean statements here hold at every chain length and the mutation test is the Python-side check.
  - L57-paper-misc/capacity-bound-coloured (separation_capacity_open.md; CapacityBound.capacity_bound) -> capacity_bound, colour_window_collision [VERIFIED] Same restatement as the first row. The source note says no matching lower bound is claimed; here the threshold is exact at radius 0 and one radius-one instance is given.
  - L57-paper-misc/g1-class-exclusion (G1Class.lean: g1_class_exclusion, clears_does_not_imply_not_fires; artifacts/g1_class_receipt.json) -> g1_class_exclusion, clears_does_not_imply_not_fires [VERIFIED] Carried without the 'fires' and 'recurring import' conjuncts (see the NOT_CARRIED row above). The receipt artifact is not carried.
  - L57-paper-misc/capacity-open-residuals, part 1 (general-n correspondence between profile2 and radius-one profileD listed as OPEN) -> ProfilePreorderAndGenerator.radius_one_agrees_with_sealed_depth2 (existing) [REFUTED] The OPEN status is out of date: the source note withdraws that sentence (separation_capacity_open.md, section 3 scope list) and the general-n theorem is in the source Lean and already in Omega. Nothing to add.
  - L57-paper-misc/capacity-open-residuals, part 2 (a repair-strategy-class consequence beyond the declared class) -> - [NOT_CARRIED] Stays OPEN under OWE-13. stagewise_classification, valued_classification and locality_needed show that strategies outside the class are not excluded by this counting.
  - L57-textbook-04/capacity-bound (unit 42; CapacityBound.capacity_bound, local_view_can_separate, capacity_at_one_colour) -> capacity_bound, local_view_can_separate, radius_one_separates_below_threshold, colour_bound_needed, locality_needed, mod_separates [VERIFIED] Below-threshold witness restated from the single instance k = 2, d = 0, n = 3 to an exact criterion for every k >= 1 at radius 0, plus a radius-one instance; each hypothesis has its own countermodel. capacity_at_one_colour (an equation between two values of a constant view) is not carried.
  - L57-textbook-04/finite-local-not-clears (LocalStrategy.finite_local_not_clears; G1Class.g1_class_exclusion) -> finite_local_not_clears, g1_class_exclusion, clearing_alphabet_lower_bound [VERIFIED] Class-relative as in the wave2 row; LocalStrategy and FiniteDeclaration ported from LocalStrategy.lean.
  - L57-research-11/signature-capacity-2-pow-w (FINDINGS.md LIM-G; CLAIM_LEDGER.md LO-11; LimitObserver.lean header: Lean obligation OPEN) -> signature_capacity, signature_capacity_exact, bits_length, bits_inj [VERIFIED] Thin corollary of collision_of_lt, stated for abstract width-w Bool-list signatures with 2 ^ w exact. The source reader, selection and aggregation machinery is not carried, so the sentence 'for every selection and lawful aggregation' is covered only as far as such a reader yields a length-w signature.
  - L57-research-11/width-only-countermodel (CLAIM_LEDGER.md LO-12) -> MinimalSeparation.collapsed4_of_no_insts (existing) [NOT_CARRIED] Duplicate of an existing Omega theorem, as the verifier note says.
- Restatements and why:
  - Pigeonhole: source pigeonhole (B + 1 indices into B values, unordered pair) becomes collision_of_lt for any M < N with p < q, derived from Omega's pigeonhole_inj_le; collision_forced_iff adds exactness. nodup_length_le is not derived again.
  - Locality: source ViewLocal asks v i = g (colourBall colour i d) at every index. With the truncated ball all indices i <= d share one window, so for d >= 2 every such view has v 1 = v 2 and the source exclusion holds with the finite-alphabet hypothesis idle (all_index_locality_collapses). ViewLocal here takes the chain length and asks for the factorisation on the deep interior only; the class is larger and the exclusion stated here implies the source one.
  - Colour bound: on the carrier x <= n only, in capacity_bound and in FiniteDeclaration, instead of at every x.
  - capacity_bound split into the view-free colour_window_collision and the view statement; view type arbitrary.
  - Below-threshold witness: every k >= 1 at radius 0 as an iff at all n, plus one radius-one instance (k = 2, n = 11); the source docstring filed its single instance under locality, and locality and the colour bound now have their own fixtures. capacity_at_one_colour is not carried.
  - LocalStrategy: the importDiscipline field, RecurringImport and OneTimeIdentity are not carried; no hypothesis read them.
  - Firing: no statement says that a strategy fires. The chain fact is inherited_obstruction_iff.
  - g1_class_exclusion: restated as (failure to clear at every chain length from the threshold on) and not Clears and not IdentityGrade, for a member of the class; the source first conjunct did not depend on the strategy and the third followed from the second.
  - Named strategies: presence carries the profile code plus a presence bit (16 colours) with presence_same_kernel; perPairFreshMark is restated as stagewiseFreshMark (colour x % (n - 1) at stage n); valued is given at every radius; classifications carry exact clearing ranges.
  - clears_does_not_imply_not_fires: one named pair that the clearing view separates and that is still an inherited obstruction, at every n >= 3, instead of a conjunction of two unrelated facts.
  - encode: the source structural recursion x + k * encode k t is written as one fold with the same values; encode_lt and encode_inj keep the source statements and are derived anew through digit_split. colourBall, colourBall_length, BaseObstructed, ClearsOn, Clears, IdentityGrade, boolCode and profileCode are carried unchanged and the header Provenance section says so, with the measured share of lines equal to a source line (116 of 655 code lines; 52 when lines under 12 characters are left out).
  - class_nonvacuity: a radius-2 conjunct (a two-colour member clearing chain length 37) is added; radiusTwo_classification is new.
  - 2 ^ w signature bound: new Lean statement (the source had a Python computation at widths 1 to 3 and an OPEN Lean obligation), for abstract width-w signatures, with exactness.
- Admissions: S0_lean_core_host; M2_indexed_context_family and M3_step_history_dynamics (through reflState and profile1; enter in BaseObstructed, structuralColour, window_on_chain); Chosen carrier: chain indices in Nat, stage carrier {0, ..., n}; colours in Nat; strategy views in Nat (capacity_bound allows any view type); Chosen readout: equality of profile1 (reflState n) as the inherited obstruction; window ball i d with truncated subtraction; Chosen cost measure: alphabet size k at fixed radius d; width w for signatures; Supplied data: the five named strategies, deBruijnColour, and radiusTwoMember with radiusTwoColour and radiusTwoCentre; Decidable equality and order on Nat (core instances) for the bounded search in collision_of_lt.
- Not carried or open:
  - OWE-07 and OWE-13 stay OWED. The node excludes one declared class (radius-d window-local, one finite alphabet for all chain lengths); strategies with a growing or unbounded alphabet and views that are not window-local are outside it and are not excluded.
  - Exactness of the threshold k ^ (2 * d + 1) + 2 * d + 2 is shown only at radius 0 (every k >= 1) and for k = 2 at radius 1 (view form, n = 11) and radius 2 (a member of the strategy class clearing exactly n < 38). No matching construction at other k and d.
  - For radius d >= 3 no member with a view that is not constant is exhibited; the every-radius inhabitant of class_nonvacuity is constant.
  - The bound is for the class, not for a given member: depthTwo (8 colours, radius 1) stops clearing at n = 5.
  - The wave2 statement 'every member Fires ... no self-sustaining repair cycle without RecurringImport' is weaker in content than it reads: Fires does not depend on the strategy and RecurringImport is an unread label. Not carried in that form.
  - The 2 ^ w bound is for abstract signatures; the source reader, selection and lawful-aggregation layer is not modelled.
  - The source Python receipt for the class and the chain-bound-15 replay are not carried.
- Mutations (20, each fails to compile; the unmutated module compiles):
  - M1_collision_non_strict: fails to compile (first error in collision_of_lt, omega failure: hypothesis M < N weakened to M <= N; no contradiction with the injection bound N <= M)
  - M2_collision_iff_threshold: fails to compile (first error in collision_forced_iff, omega failure: iff threshold M <= N; M < N is not derivable for the collision, the identity map has none at M = N)
  - M3_window_count_exponent: fails to compile (first error in colour_window_collision, omega failure: window count exponent 2d; the k ^ (2d + 1) + 1 deep indices do not fit the carrier)
  - M4_capacity_threshold_lowered: fails to compile (first error in capacity_bound, omega failure: threshold lowered by one; the window threshold is not derivable)
  - M5_locality_guard_shrunk: fails to compile (first error in local_view_blind, omega failure: locality asked only for i + d + 1 < n; the last deep index is not covered)
  - M6_radius_zero_threshold_raised: fails to compile (first error in local_view_can_separate, omega failure: radius-0 criterion k + 3; a deep collision exists already at n = k + 2)
  - M7_debruijn_table_entry: fails to compile (first error in radius_one_separates_below_threshold, decide failure: one entry of deBruijnColour moved; the separation table evaluates to false)
  - M8_finite_declaration_grows_with_stage: fails to compile (first error in finite_local_not_clears, omega failure: FiniteDeclaration bound k + n; the colour bound k is not derivable)
  - M9_inherited_obstruction_threshold: fails to compile (first error in inherited_obstruction_iff, omega failure: obstructed pair claimed from n = 2; the point 2 is not a middle point)
  - M10_exclusion_threshold_lowered: fails to compile (first error in g1_class_exclusion, omega failure: exclusion threshold lowered by one; no contradiction with the cost form of the bound)
  - M11_bare_clears_one_more: fails to compile (first error in bare_clearsOn_iff, omega failure: bare claimed to clear n < 4; n < 3 is not derivable)
  - M12_depth_two_clears_one_more: fails to compile (first error in depthTwo_clearsOn_iff, omega failure: depthTwo claimed to clear n <= 5; n = 3 or n = 4 is not derivable)
  - M13_bare_alphabet_shrunk: fails to compile (first error in bare_classification, omega failure: bare declared with 7 colours; only the bound 8 is available)
  - M14_stagewise_alphabet_shrunk: fails to compile (first error in stagewise_classification, omega failure: stagewise colours claimed below n - 2; only n - 1 is available)
  - M15_minimum_alphabet_off_by_one: fails to compile (first error in radius_zero_minimum_alphabet, omega failure: radius-0 minimum alphabet n < k + 3; the middle points do not fit below k + 1)
  - M16_signature_threshold_non_strict: fails to compile (first error in signature_capacity, omega failure: hypothesis 2 ^ w <= n; 2 ^ w < n is not derivable)
  - M17_signature_exact_threshold: fails to compile (first error in signature_capacity_exact, omega failure: exact threshold 2 ^ w <= n; 2 ^ w < n is not derivable)
  - M18_all_index_collapse_radius_one: fails to compile (first error in all_index_locality_collapses, omega failure: collapse claimed at radius 1; 2 <= d is not derivable, the windows at 1 and 2 differ)
  - M19_radius_two_word_entry: fails to compile (first error in radiusTwo_classification, decide failure: one digit of the radius-2 word cleared; two deep windows coincide and the centre table evaluates to false)
  - M20_radius_two_clears_one_more: fails to compile (first error in radiusTwo_classification, omega failure: radius-2 member claimed to clear n < 39; a 33rd deep index has no entry in the centre table)
- Review round 1 (SOUND), findings as reported at that round:
  - [low] docstring (provenance paragraph): encode, encode_lt, encode_inj, colourBall, colourBall_length are carried essentially verbatim from CapacityBound.lean (same proof scripts line for line). Over the whole module 146 of 580 non-comment code lines (25.2%) equal a line of the four legacy files exactly; 92 (15.9%) after dropping lines under 12 characters. The rest (ViewLocal, capacity_bound split,
  - [low] class_nonvacuity: True as stated, but the inhabitant at each radius is the constant colouring with constant view; the only non-degenerate member that clears an obstructed chain length is depthTwo (radius 1). No non-degenerate member at radius >= 2 is in the module. One exists: verifier built r2 : LocalStrategy 2 (colour x = if 5 <= x then 1 else 0, view = base-2 window code o
  - [low] tests/test_local_strategy_capacity_mutations.py: All 18 mutants fail to compile and every mutated statement is in fact false (checked by reasoning, and in Lean for M6 and M13 in probe2.lean). But the test asserts only a nonzero exit code, and M6 fails at `rw [hpow]` (pattern no longer present) rather than at a mathematical contradiction; M13 fails because the proof term is typed for 8. A mutant that broke 
- What was done about the findings: Low findings fixed by the worker: provenance, a non-constant member beyond radius 1, and mutants that fail on the statement. The two proposed edges to OWE-07 and OWE-13 were dropped by the integrator because they close a cycle.
- Not checked by the reviewer: Did not check the Python receipt or replay; did not establish general tightness of k^(2d+1)+2d+2 (a de Bruijn construction would give it, but the module does not claim it). The claim that the new class contains the source class was checked by reading the definitions, not by a Lean embedding of the legacy structure.

### S17: WitnessedDifference.FamilyKnowledge (DER-101)

- File `fm/lean/FamilyKnowledge.lean`, receipt `docs/wdp_family_knowledge_verification.json`, mutation test `tests/test_family_knowledge_mutations.py`.
- Theorems: 60. Axioms seen: 16 none, 10 {propext}, 34 {propext, Quot.sound}.
- Review: FIXABLE, then SOUND. Status: **PLAUSIBLE**. Twelve results verified; the legacy clause that demurred claims are always known (`demurred_known`) is not carried.
- Carried:
  - L57-textbook-02/inst-information-counts: knows_iff_information_eq, information_lt_of_not_knows, information bound -> information_append_of_knows, information_lt_of_not_knows, knows_iff_information_eq, information_le_carrier, knows_iff_factorsOn, knows_iff_classRep [VERIFIED] class count rebuilt locally with dd/valueCount; no reuse of the Regime4 classCount4 lemmas
  - L57-textbook-02/inst-exceeds-iff and L57-research-00/exceeds-iff: exceeds_iff -> exceeds_iff [VERIFIED] general over D, Q, q; Knows defined by determination
  - L57-research-00/exceeds-minimal-counts: exceeds_two_members, exceeds_three_data, no_exceeding_on_two_points, exceeds_nil_iff, exceeds_three_two(_resolution) -> exceeds_member_count, exceeds_pair, exceeds_three_data, no_exceeding_on_two_points, no_exceeding_single_member, exceeds_nil_iff, empty_family_exceeds_constant, exceeds_three_two, exceeds_three_two_resolution, exceeds_minimum [VERIFIED] task/comparison class/cost stated in docstring and exceeds_minimum; at least 2 members is stated as Q.length, which legacy only had as two disagreeing members
  - L57-textbook-02/inst-correspondence-matters and L57-research-00/correspondence-admission: correspondence_matters, knows_rename -> correspondence_matters, knows_rename, knows_rename_needs_inverse [VERIFIED] knows_rename general in sigma, tau with sigma after tau = id; negative fixture added
  - L57-research-00/aggregation-degradation: aggregates_inert, essential_iff, duplicate_inert, information_congr_mem -> aggregates_inert, aggregates_inert_knows, essential_iff, duplicate_inert, information_congr_mem, sigEq_append_of_known, unknown_member_adds [VERIFIED]
  - L57-research-00/digest-hides-structure and L57-textbook-02/inst-aggregate-loss: aggregate_hides_exceeding, consensus_after_loss -> aggregate_hides_exceeding, same_partition_knows, consensus_after_loss [VERIFIED] restated with equal partitions on D
  - L57-research-00/information-without-determination -> information_without_determination [VERIFIED] equality 2 instead of 2 <=
  - L57-textbook-02/inst-residual-demur: residual_answerable -> residual_answerable, constant_member_keeps_residual [PLAUSIBLE] residual relation carried; the demurred-claim half of the unit statement is not carried
  - L57-research-09/if-ballot-compression -> knows_of_known_members, ballot_compression, sincere_known, ballot_loses_exceeding, injective_ballot_keeps [VERIFIED] also ballot_known, mem_ballots, settledAt lemmas as support
- Restatements and why:
  - Knows defined by determination on SigEq (legacy: FactorsOn D (pQ D Q) q); knows_iff_factorsOn links the two with a local FactorsOn and a choice-free lookup.
  - information is a local deduplicated signature count (legacy: sealed classCount).
  - aggregate_hides_exceeding states equal partitions on D via SigEq (legacy: equal pQ).
  - residual_answerable stated for a Prop relation Residual instead of list membership.
  - information_without_determination states = 2 (legacy 2 <=).
  - Legacy remark that the three-point witness is cheapest in value counts is not carried: only member count and distinct-data count minima are stated.
  - Proof scripts rewritten from the statements after the copy check: exceeds_iff, exceeds_three_data (via exceeds_pair), knows_rename, aggregation block (sigEq_append_of_known, no induction), essential_iff, sincere/ballots (Settled as decidable Prop, zipWith ballots). Stepping stones exceeds_two_members, known_extension_inert, mem_ballots dropped (exceeds_pair replaces exceeds_two_members; exceeds_two_members is no longer a theorem name). Header carries a Provenance paragraph; about a quarter of code lines still coincide with a legacy line (statements, short definitions, decided fixtures).
  - knows_iff_classRep added: Knows is exactly factoring through classRep, the first-datum representative map matching the legacy pQ; checked, not only stated.
- Admissions: S0_lean_core_host; DecidableEq on signatures (List Nat); chosen carrier List Nat, presentations Nat -> Nat; chosen cost measure: class count, not bits; chosen tables p1,p2,q3,parity,half,xorPH,swap01, ballot maps; shared datum index across members (supplied); ballot values 0/1/2 as NAY/AYE/ABSTAIN is a reading only.
- Not carried or open:
  - demurred-claim result (Policy.demurred, respond) not carried
  - Chain.lean stationary-chain and truth results not carried; chain corollary of DER-34 pigeonhole not restated
  - no relation to MinimalSeparation classCount4 lemmas; wave2.json noted them as reusable but they are Regime4-specific
  - root-library FactorsOn not identified with the local FactorsOn
  - wave2 'ballot_compression' tally_compression and sincere_compression not carried (not requested)
- Mutations (13, each fails to compile; the unmutated module compiles):
  - M1_witness_single_member: fails to compile (decide: [p1] alone does not exceed)
  - M2_p2_table_changed: fails to compile (decide: witness no longer exceeds)
  - M3_correspondence_not_broken: fails to compile (decide: unswapped family does know q3)
  - M4_information_count_wrong: fails to compile (decide: count is 2, not 3)
  - M5_exceeds_iff_separation_clause: fails to compile (iff proof no longer matches the changed clause)
  - M6_information_decreases: fails to compile (strict-growth direction reversed, proof does not apply)
  - M7_consensus_pair_separated: fails to compile (decide: p1,p2 do separate 0 and 2)
  - M8_unknown_member_count: fails to compile (decide: count is 4, not 3)
  - M9_ballot_map_not_injective: fails to compile (decide: constant second ballot loses xorPH)
  - M10_member_bound_raised: fails to compile (3 members not forced; proof mismatch)
  - M11_duplicate_changes_information: fails to compile (dropping the other copy changes the member set)
  - M12_sincere_ballot_value: fails to compile (decide: sincere ballot of half is 2)
  - M13_class_rep_ignores_signature: fails to compile (representative by identity no longer carries the signature)
- Review round 1 (FIXABLE), findings as reported at that round:
  - [medium] docstring (copy rule): The module is not a copy of any single legacy file: the signature, class-count and factoring layer (sig, FactorsOn, factors_of_determined, dd, del, nodup_length_le, valueCount_le/lt, information_*, knows_iff_information_eq, exceeds_minimum, all new negative fixtures) is new. But whole proof blocks are carried verbatim. Measured after normalising whitespace a
  - [low] knows_iff_factorsOn / docstring 'Restated against the legacy text': The module only links Knows to factoring through sig Q, whose values are List Nat. It does not state the legacy form, which factors through the Nat-valued class representative pQ. The equivalence does hold: in the scratch copy I defined pQ the legacy way (first datum of D with the same signature, getD 0) and showed Knows D Q q <-> exists g : Nat -> Nat, fora
- Review round 2 (SOUND), findings as reported at that round:
  - [low] docstring (Source list, lines 6 and 20): The list still names exceeds_two_members (Institution.lean) and known_extension_inert (two_theorems Institution.lean) as if they were carried. Only the Provenance paragraph (line 41) says they are dropped. Nothing is lost mathematically: exceeds_pair is strictly stronger than legacy exceeds_two_members (it adds q x != q y), and known_extension_inert is aggre
- What was done about the findings: Proofs rewritten from the statements after the first review measured 50 percent of lines equal to the source; `knows_iff_classRep` added. Second review: SOUND, 26 percent.
- Not checked by the reviewer: The copy percentage is a line-match heuristic: generic tactic lines inflate it and multi-line statements deflate it. I did not read the textbook unit markdown files named in the spec sources. The mutation suite has no mutant aimed at the attainment half of exceeds_minimum, at exceeds_three_data or at sincere_known/Settled; those were checked by reading and probes instead. Probes: /home/claude/wave2_work/scratch/verify_S17_r2/probe.lean (compiles; axioms propext/Quot.sound or none).

### S20: WitnessedDifference.PointedInitiality (DER-102)

- File `fm/lean/PointedInitiality.lean`, receipt `docs/wdp_pointed_initiality_verification.json`, mutation test `tests/test_pointed_initiality_mutations.py`.
- Theorems: 24. Axioms seen: 8 none, 1 {propext}, 7 {Quot.sound}, 8 {propext, Quot.sound}.
- Review: SOUND. Status: **VERIFIED**.
- Carried:
  - L57-textbook-04/d2-initial: PrimitiveCats.d2_initial, s2_no_hom_to_d2, larger_not_initial, pointed_rigid -> d2_initial, s2_no_hom_to_d2, s2_not_initial, larger_not_initial, pointed_rigid, wideHomA_ne_wideHomB [VERIFIED] d2_initial is exactly unique-map initiality with no irreflexivity; pointed_rigid is strengthened to equality with the identity.
  - L57-textbook-00/initial-carrier-is-two-point (open in legacy) -> initial_carrier_bool, initial_a_ne_b, initial_edge_iff, initial_unique_endo [VERIFIED] New: explicit inverse maps, matches points a,b with false,true, no choice (exists eliminated only into Prop).
  - L57-textbook-00/wideObj0-initial: wideObj0_initial, ptd_on_every_larger_carrier -> wideObj_zero_initial, wideObj_zero_morphisms_equal, wideObj_initial_iff, wideObj_irrefl, ptd_on_every_larger_carrier, wideObj_succ_two_distinct [VERIFIED] Records the correction to the legacy sentence at n = 0.
- Restatements and why:
  - PtdRel/Hom/Initial redefined standalone; no PrimDiff import; D2 and S2 defined locally.
  - bigObj n replaced by wideObj (n+1) (same carrier Fin (n+3)); larger_not_initial is stated for it.
  - pointed_rigid states h = idH, stronger than the legacy pointwise fixing of the two points.
  - initials_iso is not stated as such; its use is replaced by initial_carrier_bool and initial_unique_endo.
  - ptd_on_every_larger_carrier stated with a local Irrefl predicate.
  - d2_map_injective and d2_map_not_injective_into_loop restate legacy d2_map_injective with the fixture on the local loop object.
  - The legacy audit's initial-carrier gap is closed: it is stated as an existence of two mutually inverse maps rather than a Mathlib Equiv.
  - initial_carrier_bool's point matching is a normalisation (Bool.not composes to the swapped bijection); content is carried by initial_toBool_unique. bigObj n is wideObj (n+1) here. Provenance: about 31 percent of code lines identical to legacy, about 20 percent excluding short tactic lines (stated in the header).
- Admissions: S0_lean_core_host; Named object signature: carrier, relation, two points, one asserted edge; morphisms preserve points and relation; Named carriers: Bool for d2 and s2, Fin (n+2) for wideObj n.
- Not carried or open:
  - Not carried: faithful-presentation category of bigObj3, d2_initial_irrefl, s2_initial_sym, d2Swap_initial, two_initials_not_identical, catsFindings registry.
  - TorsorAndOperations.D2_initial_pointed is not reused or imported; the relationship is documented only.
- Mutations (12, each fails to compile; the unmutated module compiles):
  - M1_d2_initial_claimed_for_s2: fails to compile (s2 is not initial)
  - M2_s2_second_orientation_dropped: fails to compile (swap_preserves_s2 false)
  - M3_s2_hom_direction_reversed: fails to compile (a morphism d2 to s2 exists)
  - M4_third_point_case_includes_zero: fails to compile (wideObj 0 is initial)
  - M5_wide_initial_iff_wrong_index: fails to compile (wideObj 0 is initial)
  - M6_initial_points_equal: fails to compile (d2 has distinct points)
  - M7_initial_edge_reversed: fails to compile (edge runs a to b)
  - M8_wide_zero_equal_at_one: fails to compile (wideObj 1 has two distinct morphisms)
  - M9_swap_preserves_oriented: fails to compile (swap does not preserve D2)
  - M10_swap_fixture_is_identity: fails to compile (identity is a morphism)
  - M11_s2_no_hom_to_loop: fails to compile (a morphism s2 to loop exists)
  - M12_toBool_unique_constant_false: fails to compile (constant false is not a pointed map)
- Review round 1 (SOUND), findings as reported at that round:
  - [low] tests/test_pointed_initiality_mutations.py M6_bijection_points_swapped (and initial_carrier_bool docstring 'moreover toBool sends a to false'): The M6 mutant (toBool P.a = true and toBool P.b = false) is a TRUE statement: compose the given bijection with Bool.not. It fails to compile only because the original proof term is reused. For the same reason the point-matching clause of initial_carrier_bool adds nothing beyond the bijection, because it is existential and the opposite matching also holds.
  - [low] mutation test M1, M2: M1 (d2 points swapped) breaks at the definition of d2 itself (the edge ⟨rfl, rfl⟩ no longer typechecks as D2 true false), so it never tests d2_initial. Under M2, s2_no_hom_to_d2 stays TRUE (the edge true->true has no D2 image) and fails only because its proof is fixed. M2 is killed for a real reason only through swap_preserves_s2. All 10 mutants fail with ty
  - [low] docstring (larger_not_initial): The legacy statement is `¬ Initial (bigObj n)`, where bigObj n is on Fin (n+3). The module states it for wideObj (n+1). That is the same object by definition, but the header lists bigObj only among the source names and does not record that it was renamed.
  - [low] copy check (attack 8): Of 228 non-blank code lines after the header, 70 (30.7%) are identical to a line in legacy PrimitiveCats.lean or cats_probe.lean after stripping whitespace. 24 of those 70 are short tactic lines such as `intro T` and `rfl`, so about 20% of substantive lines are identical. Near-verbatim: the bodies of d2_initial, idH, comp, d2_map_injective, wideObj, wideObj_
  - [low] Initial (all): `PtdRel : Type 1`, so the quantifier covers carriers in Type 0 only. The legacy definition is the same, and the header honestly says 'pointed witnessed relations on Type'.
- What was done about the findings: Low findings fixed (`initial_toBool_unique` added). The proposed edge to OWE-02 was dropped by the integrator because it closes a cycle.
- Not checked by the reviewer: Only the target universe Type 0 was checked, as in the legacy. I did not check what the legacy PrimDiff library contains beyond what PrimitiveCats uses. I did not build the module with lake; it was compiled with plain lean (it has no imports).

### S21: WitnessedDifference.NineReadings (DER-103)

- File `fm/lean/WitnessedDifference/NineReadings.lean`, receipt `docs/wdp_nine_readings_verification.json`, mutation test `tests/test_nine_readings_mutations.py`.
- Theorems: 146. Axioms seen: 35 none, 111 {propext}.
- Review: FIXABLE. Status: **VERIFIED**. The four cells into Bl stay OPEN, as the plan requires.
- Carried:
  - L57-textbook-04/nine-readings-matrix (PrimitiveCore W,A,Bs,Bc,Bl,C,D,E,F; imp_*, nimp_*, matrixCells) -> Setting, W..F, 17 imp_<p>_<q>, 51 nimp_<p>_<q>, Reading, kind, cell_sound, kind_tally [VERIFIED] All 72 cells: 17 implications, 51 countermodels, 4 OPEN. Table entries are checked by cell_sound, not typed booleans. Countermodels on Fin 1/2/3 with decided relations.
  - PrimitiveCore.D_iff_ne -> D_iff_ne [VERIFIED] Reading D iff a <> b.
  - L57-textbook-04/factors-through-point-iff (PrimDiff.factors_through_point_iff) -> factors_through_point_iff [VERIFIED] Rebuilt locally; metatheoretic equality only.
  - L57-textbook-04/open-located-cells (located_of_decidable, open_cell_*) -> bl_iff_a_of_decidable, no_dec_cm_a_bl, no_dec_cm_bs_bl, no_dec_cm_bc_bl, no_dec_cm_f_bl; located_of_decidable reused from ApartnessSchemaPrices [PLAUSIBLE] The four cells A,Bs,Bc,F -> Bl stay OPEN. Carried is only that no decidable setting is a countermodel; the cells are not labelled refuted, independent or closed.
  - PrimitiveCore.cotrans_auto_on_two, PrimDiff.no_witness_on_subsingleton, irrefl_witness_ne, clos_empty_id, irred_empty_iff_ne, merger_erases, e_empty_iff_d, prot_not_from_witness, ret_not_from_witness -> same names [VERIFIED] Support lemmas; cotrans_auto_on_two restated on Fin 2.
  - PrimitiveCore.f_ops_irrelevant, bool_class ->  [NOT_CARRIED] f_ops_irrelevant is Iff.rfl (bare unfolding); bool_class needs the legacy two-element classification.
- Restatements and why:
  - Carriers Fin 1, Fin 2, Fin 3 replace Unit, Bool, Fin 3.
  - String table matrixCells and string constants open_cell_* replaced by Reading/kind/CellSpec/cell_sound/kind_tally; OPEN cells carry the located-of-decidable statement instead of a string.
  - Minimum carrier size remarks carried only at relation level (cotrans_auto_on_two, no_witness_on_subsingleton); task, comparison class and cost measure recorded in the docstring.
  - Wave wave2.json lists omega counterparts in PointedRelation and PrimitiveAdmissionFloor; those are not imported, the notions are rebuilt locally.
  - Imp proof scripts rewritten in tactic style; header now has Omega-counterparts and Provenance paragraphs (PointedRelation, PrimitiveAdmissionFloor, PrimitiveDifference not imported; agreement by inspection).
- Admissions: S0_lean_core_host; Setting signature; chosen finite carriers Fin 1, Fin 2, Fin 3; locatedness is separate data (conjunct of Bl); DecidableEq only via Fin.
- Not carried or open:
  - Four cells A->Bl, Bs->Bl, Bc->Bl, F->Bl are OPEN: no decidable countermodel exists; no countermodel can be exhibited in Lean since each implication holds under excluded middle; status in core logic without excluded middle is not settled by this module.
  - No theorem states a minimum carrier size over all settings.
- Mutations (12, each fails to compile; the unmutated module compiles):
  - M1_edge_loop: fails to compile (d2r made a loop; d2_edge false)
  - M2_tri_made_cotransitive: fails to compile (triR := x <> y; tri_not_cotrans false)
  - M3_a_implies_d_from_w: fails to compile (W does not give D)
  - M4_d_endpoint_collapsed: fails to compile (D_iff_ne false)
  - M5_f_drops_protection: fails to compile (imp_f_c needs prot)
  - M6_merger_not_constant: fails to compile (constZero := id; merger_two fails)
  - M7_open_cell_called_implication: fails to compile (cell_sound and tally fail)
  - M8_countermodel_cell_called_implication: fails to compile (cell_sound fails)
  - M9_tally_off_by_one: fails to compile (kind_tally false by decide)
  - M10_bl_iff_wrong_reading: fails to compile (Bl iff W false)
  - M11_open_cell_decidable_target_changed: fails to compile (Bc is not Bl; no_dec_cm proof fails)
  - M12_factorization_iff_ne: fails to compile (iff with a <> b false)
- Review round 1 (FIXABLE), findings as reported at that round:
  - [medium] docstring (lines 45-47) and hunk gaps[0] ('cases without decidability are not decided'): No such countermodel can exist in Lean at all. With Classical.choice the implication holds for every Setting (classical_a_bl: forall S, A S -> Bl S, axioms [propext, Classical.choice, Quot.sound]). Lean with choice is consistent, so `exists S, A S /\ not Bl S` can never be built. Without choice, each of the four implications over all settings gives excluded 
  - [low] docstring (header, lines 6-16): The header does not mention the Omega counterparts that the spec names: PointedRelation.pointed_relation_independence, PrimitiveAdmissionFloor.no_cut_on_subsingleton, and the depends_on_omega entry lean4/PrimitiveDifference.lean. Only the hunk's restatements line mentions PointedRelation and PrimitiveAdmissionFloor. The local notions do agree with them: Irre
  - [low] hunk report.mutations: Nine labels carry a trailing colon (for example 'M3_a_implies_d_from_w:'). Several results are doubled text, for example 'fails to compile (...): fails (...)'. This is cosmetic only, and the test file itself is clean.
  - [low] copy check (whole module): About 40% of the module's 780 non-blank lines are identical, after whitespace normalisation, to a line of legacy PrimitiveCore.lean or PrimDiff.lean. In the definitions-and-theorems body (lines 81-771) the figure is about 62% (310 of 498). The 13 settings, the 9 predicates, the 68 imp/nimp terms and the PrimDiff lemmas are near-verbatim. New material: Fin ca
- What was done about the findings: The wording of the four OPEN cells was corrected so that nothing reads as settled. The integrator re-read the changed text; no second independent round.
- Not checked by the reviewer: Not checked mechanically: whether choice-free Lean ({propext, Quot.sound}) can derive any of the four Bl implications. Since they yield LEM, this reduces to LEM not being derivable there, which is metatheory not checkable in Lean. The textbook unit 51 prose was not compared line by line. The receipt docs/wdp_nine_readings_verification.json and the lake root entry were not checked; the integrator has not generated them yet.

### S22: RuleCoverageBlindness (DER-104)

- File `fm/lean/Studies/RuleCoverageBlindness.lean`, receipt `docs/rule_coverage_blindness_verification.json`, mutation test `tests/test_rule_coverage_blindness_mutations.py`.
- Theorems: 19. Axioms seen: 10 none, 2 {propext}, 1 {Quot.sound}, 6 {propext, Quot.sound}.
- Review: SOUND. Status: **VERIFIED**.
- Carried:
  - L57-research-11/sealed-blind-where-covered: sealed_is_blind_where_covered, sealed_reads_admission_where_uncovered -> sealed_blind_where_covered_bool, sealed_reads_admission_bool; regime level: covered_context_identifies, full_coverage_no_rule_separation [VERIFIED] Bool facts labelled Bool-level; regime-level blindness added for all regimes.
  - L57-research-11/admission-rival-exists: rival_separates_where_sealed_identifies, rival_agrees_where_uncovered -> rival_exists_bool, rival_agrees_bool; regime countermodel rule_separation_converse_false [VERIFIED] Regime4 countermodel is new content (converse of separableWithRules_implies_separable4 is false).
  - L57-research-11/four-behaviours: separatesAt_eq_readsAt, behaviour_determines_separation, sealed_behaviour, admission_only_behaviour -> separatesAt_eq_readsAt_bool, behaviour_determines_separation_bool, sealed_behaviour_bool, admission_only_behaviour_bool, reading4_complete, tables_complete_bool, sixteen_readings_four_behaviours_bool [VERIFIED] Bool level; 16 readings enumerated as truth tables, completeness stated by reading4_complete.
- Restatements and why:
  - Regime-level statements have no legacy counterpart; legacy is Bool-only.
  - 16 readings are the truth tables reading4 (reading4_complete), enumerated as tables; the count states 4 behaviours each with 4 preimages covering all 16 tables (the earlier vacuous membership conjunct was removed).
  - Bool-level declarations follow the legacy file closely (suffix _bool, decide for rfl); the two factoring theorems are re-derived with a different proof structure; regime-level theorems are new.
- Admissions: S0_lean_core_host; chosen readout (coverage, admission) with sealedDerivable = ||; admission-only reading supplied as Bool reader; chosen carrier coveredRegime.
- Not carried or open:
  - No characterisation of all separable4-but-not-rule-separated triples; only full-coverage sufficiency and one countermodel.
- Mutations (10, each fails to compile; the unmutated module compiles):
  - M1_regime_without_instance: fails to compile (regime has no instance: decided witnesses false)
  - M2_datum_already_admitted: fails to compile (datum 1 derivable: decide fails)
  - M3_context_without_hole: fails to compile (context has no hole slot so wfCtx4 is false: decide fails)
  - M4_fixture_rules_cover_form: fails to compile (fixture rule list covers form 0: separation witness false)
  - M5_sealed_blind_flipped: fails to compile (sealed reading at coverage false separates bits: false)
  - M6_rival_not_separating: fails to compile (rival claimed not to separate: false)
  - M7_sealed_behaviour_swapped: fails to compile (behaviour (false,true) false by decide)
  - M8_sealed_reading_and: fails to compile (sealed with && makes blindness/behaviour false)
  - M9_behaviour_class_size_wrong: fails to compile (class size 3 instead of 4: decide fails)
  - M10_table_enumeration_short: fails to compile (enumeration has 12 tables: length/completeness decide fails)
- Review round 1 (SOUND), findings as reported at that round:
  - [low] sixteen_readings_four_behaviours_bool: The first conjunct (every table's behaviour is one of the four pairs) is quantified over all t00..t11, but it holds for any value of type Bool x Bool, so it carries no information. The real content is the four witness conjuncts: each of the four pairs occurs. Together with reading4_complete this does cover all 16 functions; the combination is not stated as o
  - [low] Bool level (lines 160-246): The Bool level reproduces the 8 legacy declarations sealedDerivable, admissionOnly, separatesAt, readsAt, behaviour and their theorems with the same statements, renamed with a _bool suffix. behaviour_determines_separation_bool is the legacy proof word for word, and separatesAt_eq_readsAt_bool is nearly so. That is about 90 of the legacy file's 318 lines, and
  - [low] mutation M3_rule_misses_form: Changing the statement's rule list to [1] fails at line 119 with a Type mismatch, because the proof still mentions coveredRegime [0]. That is a proof-term mismatch, not a decided refutation. The mutated statement is in fact false, and uncovered_rule_still_separates refutes it, so the mutant is right to fail, but the failure does not show that. The other 8 mu
- What was done about the findings: Low findings fixed; the provenance paragraph names the Bool-level declarations that follow the source.
- Not checked by the reviewer: Not checked: whether a different regime well-formedness notion is intended elsewhere in the project (none exists in MinimalSeparation). The OPEN characterisation is not attempted.

### S23: Regime4Renaming (DER-105)

- File `fm/lean/Studies/Regime4Renaming.lean`, receipt `docs/regime4_renaming_verification.json`, mutation test `tests/test_regime4_renaming_mutations.py`.
- Theorems: 63. Axioms seen: 1 none, 16 {propext}, 46 {propext, Quot.sound}.
- Review: FIXABLE. Status: **PLAUSIBLE**. Only the response half of the legacy step transport is carried.
- Carried:
  - L57-textbook-04/renaming-preserves-collapse: Derivation.collapsed_rename, non_injective_does_not_transport -> collapsed4_mapData, separable4_mapData, non_injective_does_not_transport [VERIFIED] Datum pair arbitrary, Ren4 keeps the range; the non-injective fixture is decided.
  - L57-textbook-04/renaming-preserves-collapse: Derivation.collapsedCount_rename -> collapsedCount4_mapData [VERIFIED] Decider is Omega's collapsed4Bool, not caller-supplied.
  - L57-textbook-04/form-renaming: collapsed_renameForms, collapsed_renameDataForm, relabel_iso, Iso.symm, Iso.trans, collapsed_transport -> collapsed4_renameForms, separable4_renameForms, collapsed4_relabel4, separable4_relabel4, relabel4Iso, iso4Symm, iso4Trans, collapsed4_iso4, separable4_iso4, unordered_reqs_no_self_iso4, relabel4Iso_needs_ordered, collapse_transport_without_ordered_reqs [VERIFIED] relabel4Iso keeps the ordered-requirements hypothesis; two fixtures show it is needed; collapse transport needs no ordering.
  - L57-textbook-04/transition-transport: transStep_rename_fwd, transStep_image_total -> respondStep4_rename_fwd, respondStep4_image_total, respondStep4_rename_fwd_wf, respondStep4_example, respondStep4_rename_example, image_total_iff_fails [PLAUSIBLE] Response half only: the requirement-insertion half of TransStep (imposed pair in the child's requirement store) and the i<j orientation are missing, so respondStep4 is a different, partial relation. Image-total is stated with explicit preimages; image_total_iff_fails is a decided countermodel to an iff over an arbitrary child.
  - L57-textbook-04/transition-transport: least_pair_selection_not_congruent -> least_pair_selection_not_congruent [VERIFIED] Regime4 version of the regression regime, decided.
  - transStep imposition of the pair into the requirement store -> (none) [NOT_CARRIED] Regime4 has no matching step.
  - collapsed_transport bound d,d'<r.data -> collapsed4_iso4_bound_needed [VERIFIED] Decided fixture that the range bound is needed (legacy has the same bound).
- Restatements and why:
  - Iso.symm, Iso.trans, collapsed_transport become iso4Symm, iso4Trans, collapsed4_iso4 (functions, not dot-notation, since Iso4 is in MinimalSeparation's namespace); Regime4 has no rules field.
  - Collapse transport theorems carry no ordered-requirements hypothesis (collapse never reads reqs); relabel4Iso keeps it and two fixtures show it is needed.
  - collapsed4_iso4 requires d, d' < r.data because Iso4 maps are only constrained on the range (the legacy collapsed_transport has the same bound; collapsed4_iso4_bound_needed shows it is needed); collapsed4_mapData does not, since Ren4 is a total bijection of Nat.
  - Separability transport is derived from collapse via separable4_iff_not_collapsed4 (constructive).
  - TransStep restated as respondStep4 (response half; no i<j orientation; renaming is the padded one at both levels); respondStep4_rename_fwd_wf recovers the legacy shape under hinst/hreq-style hypotheses; image-total is stated with explicit preimages, not as an iff.
  - Provenance: Ren4, collapsed4_mapData, iso4Trans, iso4Symm, collapsed4_renameForms, relabel4Iso are close ports of the legacy declarations adapted to Regime4.
- Admissions: S0_lean_core_host; chosen carrier: Regime4 over Nat; chosen renaming type Ren4 n (bijection of Nat keeping [0,n)); chosen selection policy leastCollapsedPair4 for the fixture.
- Not carried or open:
  - Imposition half of TransStep not carried.
  - No countermodel that the range fields of Ren4 are necessary.
  - Image totality is not an iff over an arbitrary child; countermodel carried (image_total_iff_fails).
  - Canonical keys, orbits, non-isomorphism of least-pair children not carried.
- Mutations (12, each fails to compile; the unmutated module compiles):
  - M1_non_injective_original_collapses: fails to compile (decide: the original does collapse 0 and 1 is false)
  - M2_least_pair_wrong_value: fails to compile (decide: least pair is (0,1), not (0,2))
  - M3_unordered_requirement_made_ordered: fails to compile (the no-iso fixtures become false)
  - M4_collapse_transport_datum_dropped: fails to compile (proof no longer matches the false statement)
  - M5_separable_transport_datum_dropped: fails to compile (same)
  - M6_double_transposition_not_bijective: fails to compile (inverse laws of the renaming fail)
  - M7_padding_not_identity_above: fails to compile (padded renaming is not a bijection)
  - M8_step_guard_separable_not_collapsed: fails to compile (transport and the decided example fail)
  - M9_renaming_drops_requirements: fails to compile (relabel4Iso requirement fields and the step transport fail)
  - M10_datum_renaming_theorem_pair_collapsed: fails to compile (proof no longer matches the false statement)
  - M11_countermodel_child_ordered: fails to compile (decided countermodel no longer holds)
  - M12_bound_fixture_in_range: fails to compile (decide: U1_4 does not collapse 0 and 1)
- Review round 1 (FIXABLE), findings as reported at that round:
  - [medium] respondStep4_rename_fwd / respondStep4_image_total (hunk report status): Legacy TransStep r i j δ s = i<j ∧ j<data ∧ collapsed ∧ validResponse r i j δ ∧ respond r i j δ = some s, where respond = stepE (.impose i j) then applyDelta, so the legacy child s has (i,j) inserted into its requirement store. respondStep4 r i j δ s = i<data ∧ j<data ∧ collapsed4 ∧ applyDelta4 r δ = some s ∧ separable4 s i j ∧ ∀ q∈r.reqs, separable4 s q.1 q
  - [low] docstring (lines 90-92) / respondStep4_image_total docstring / hunk gaps: The falsity is asserted in prose only; no countermodel is carried. The claim is correct: I decided a countermodel.
  - [low] docstring 'Restated against the legacy statements' (lines 59-61), hunk restatements[2]: Legacy Iso.collapsed_transport (IsoCollapse.lean:164-166) has the same hypotheses hd : d < r.data, hd' : d' < r.data, so this is not a restriction relative to legacy. The bound is genuinely needed: I built an Iso4 U1_4 U0_4 whose dmap sends 5 to 0, with collapsed4 U1_4 0 5 but not collapsed4 U0_4 (dmap 0) (dmap 5) (decided).
  - [low] attack 8 (copy check): About 27% of non-trivial lines (223 of 822, after stripping the '4' suffix and normalising DRen/renameRegime names) occur verbatim in the five legacy files; a sequence alignment gives about 20%. The overlap is concentrated in near-verbatim ports of single declarations: Ren4 (= DRen), collapsed4_mapData (= collapsed_rename), collapsedCount4_mapData's inductio
- What was done about the findings: Status labels in the slice report corrected; `image_total_iff_fails` and `collapsed4_iso4_bound_needed` added. The integrator re-read the changed statements; no second independent round.
- Not checked by the reviewer: Did not construct a countermodel for the necessity of Ren4's range fields (none carried by the module either; a quick attempt with arity-2 forms found none). Did not re-check the receipt docs/regime4_renaming_verification.json or the DAG edges. Mutants M4/M5/M10/M9 fail via proof scripts; I argued their statements are false but did not decide a countermodel for each.

### S24: WitnessedDifference.RungIso (DER-106)

- File `fm/lean/WitnessedDifference/RungIso.lean`, receipt `docs/wdp_rung_iso_verification.json`, mutation test `tests/test_rung_iso_mutations.py`.
- Theorems: 112. Axioms seen: 3 none, 33 {propext}, 76 {propext, Quot.sound}.
- Review: SOUND. Status: **PLAUSIBLE**. Ten results verified. The exhausted-sources result is carried in part and the exhaustion step-keep theorems are not carried. Whether a stake condition weaker than Uniform suffices stays OPEN.
- Carried:
  - L57-research-18/iso-keeps-data-forms: Count.lean iso_data, iso_forms -> iso_data, iso_forms (via nodup_map_of_inv, length_le_of_nodup_sub, range_nodup, data_le, forms_le) [VERIFIED] No hypothesis on either regime.
  - L57-research-18/components-iso-clean: Count.lean components_iso, size_iso, insts_le, rules_le, reqs_le, length_le_of_nodup_sub -> insts_le, rules_le, reqs_le, components_iso, size_iso [VERIFIED] components_iso concludes WdpBatch11.sameComponentCounts from Clean r, Clean s and an Iso; size_iso applies WdpBatch11.size_iso to it, so it is not the tautological form.
  - L57-research-18/count-hypotheses-needed: Counter.lean insts/rules/reqs_need_nodup, insts/rules/reqs_need_wf -> insts_need_nodup, insts_need_wf, rules_need_nodup, rules_need_wf, reqs_need_nodup, reqs_need_wf, bool_cleanness_lacks_wf [VERIFIED] Named regimes; each states Nonempty Iso, a strict length inequality, which hypothesis fails and which still hold.
  - L57-research-18/clean-preserved: Clean.lean nodup_insertNew, clean_step, clean_replay, genesis_clean, R2L_clean, R2F_clean -> nodup_insertNew, wf_step, dupfree_step, clean_step, wf_replay, clean_replay, base_regimes_clean, no_return_to_class [VERIFIED] On WdpBatch9.stepRung and replayRung; step_cases and replay_invariant are the shared case analysis and induction.
  - L57-research-19/iso-separable-transport: Transport.lean separable_transport; IsoKernel.lean collapsed_transport, derivable_imap, wfCtx_cmap -> plug_cmap, wfCtx_cmap, derivable_fwd, derivable_imap, derivable_cmap, separable_fwd, separable_iso, collapsed_iso, separable_ne [VERIFIED] Both directions, no wf or duplicate-freeness hypothesis; only admitted source data. transport_needs_admitted is the fixture off the admitted range.
  - L57-research-19/iso-demand-transport-uniform: Transport.lean demand_transport, hasDemand_iff_of_uniform -> honour_iso, uniform_preserved, demand_transport, hasDemand_fwd, hasDemand_iso_of_uniform, demandAtPair_iso_of_uniform, hasDemandBool_iso_of_uniform, uniform_needed [VERIFIED] Context reading and WdpBatch10 Boolean reading; uniform_needed is the non-uniform fixture.
  - L57-research-19/iso-matched-first-count: Trajectory.lean first_demand_transport, first_demand_matched_of_uniform -> demandAt_fwd, demandAt_matched, first_demand_matched_of_uniform, matched_first_counts_equal, swap_histories_matched, swap_histories_first_count, first_count_needs_uniform [VERIFIED] First counts are WdpBatch10.IsFirstDemandIndex on DemandAt; inhabited by two distinct matched histories with first count 2. first_count_needs_uniform: without Uniform two class-matched histories have first counts 6 and 5 (same12Stake).
  - L57-research-19/iso-rename-supply: Trajectory.lean replayE_renameSupply, first_demand_renameSupply -> replay_renameSupply, stateAt_renameSupply, first_demand_renameSupply, firstDemandIndexOpt_renameSupply, only_supply_tokens_inert [VERIFIED] Also for the Boolean firstDemandIndexOpt of WdpBatch10.
  - L57-research-20/iso-transport: Carry.lean derivable_mapCtx, separable_iso, collapsed_iso; Classes.lean holdsTwo_iso -> derivable_cmap, separable_iso, collapsed_iso, holdsTwo_iso, holdsTwoBool_iso, unarySeparated_iso [VERIFIED] Same Iso structure serves units 18, 19 and 20.
  - L57-research-20/exhausted-distinguishes: Exhaust.lean exhausted_iff_not_distinguishes, holdsTwo_iff_distinguishes, exhausted_iso -> exhausted_iff_not_distinguishes, holdsTwo_iff_distinguishes, distinguishes_fwd, distinguishes_iso, exhausted_iso, formExhaustedBool_iso [VERIFIED] Context reading over wfCtx; the Boolean WdpBatch11 predicate is transported separately.
  - L57-research-20/exhausted-sources: Exhaust.lean exhausted_of_rule, exhausted_of_no_inst, exhausted_of_le_one, fresh_form_exhausted, no_exhausted_at_genesis, exhaustion_at_one -> exhausted_of_rule, exhausted_of_no_inst, exhausted_of_le_one, exhaustion_instances [PLAUSIBLE] Carried in part only. Present and checked: exhausted_of_rule, exhausted_of_no_inst, exhausted_of_le_one (with exhausted_iso and exhaustion_instances). Missing: fresh_form_exhausted, no_exhausted_at_genesis and exhaustion_at_one, so the result as wave2.json states it is not fully carried.
  - L57-research-20/exhaustion-step: ExhaustStep.lean exhausted_step_keep, distinguishes_step_keep and the four begin/end exhibits -> - [NOT_CARRIED] Lowest priority in the slice order; needs a per-event analysis of Exhausted that was not started.
- Restatements and why:
  - Carrier is Omega's WdpBatch9.RungRegime with stepRung/replayRung; the source restates a sealed kernel in each package.
  - Iso range conditions read d < r.data and f < r.forms.length; the source writes d in List.range r.data.
  - Iso.refl takes ordered requirement pairs as a hypothesis (reqs fields use sortPair); refl_needs_sorted_reqs is the fixture where it fails. iso_equivalence states reflexivity under that hypothesis.
  - The six countermodels name their regimes and state a strict inequality plus which hypotheses hold and which fail; the source states an existential with unequal lengths.
  - collapsed_iso is derived from separable_iso through collapsed_iff_not_separable (derivability decidable); the source carries every context back.
  - Demand has no separate labelled conjunct (demand_label_ne_free recovers it); the stake is WdpBatch10.Stake, without the source's diag field.
  - demand_transport names the image pair sortPair (dmap i, dmap j); the source states an existential.
  - First counts use WdpBatch10.IsFirstDemandIndex on DemandAt (adds the bound k <= n on both sides).
  - matched_refl and related_of_sorted assume only ordered requirement pairs of the base (kept by reqs_sorted_step), not wf.
  - Constructive throughout: case splits through Decidable.em on decidable propositions; range_nodup is derived in the module, as in the source.
  - Provenance (header paragraph): reconstructed, not bulk-copied. 27.8 percent of code lines coincide exactly with a source line (16.0 percent of lines of 25 or more characters; 29.3 and 16.7 percent with the three archival files). Close to the source: Iso, Iso.refl, Iso.symm, Iso.trans; wf, wfCtx, slotOk, sortPair, honour, Dupfree, Clean, Related, Matched, renameSupply; the nine section-4 fixture regimes and idIso; nodup_map_of_inv, length_le_of_nodup_sub, count_le_of_inv, range_nodup, map_inv, insts_le, rules_le, reqs_le, sortPair_map; wfCtx_cmap, derivable_imap; mem_insertNew, nodup_insertNew, getD_append_lt; exhausted_iff_not_distinguishes, holdsTwo_iff_distinguishes, exhausted_of_no_inst; replay_renameSupply.
  - Additions not in the source: separable_ne, reqs_carried_unordered, first_count_needs_uniform, collapsed_iff_collapsedRung, collapsed_differs_off_wf, transport_needs_admitted, bool_cleanness_lacks_wf, the Boolean-reading transports, unarySeparated_separable, unary_reading_differs, step_cases, replay_invariant, reqs_sorted_step, no_return_to_class, matched_refl, matched_refl_needs_sorted_reqs, swap_histories_matched, swap_histories_first_count, firstDemandIndexOpt_renameSupply, only_supply_tokens_inert.
- Admissions: S0_lean_core_host; M2_indexed_context_family (RungCtx contexts; wfCtx selects those a regime reads); M3_step_history_dynamics (stepRung, replayRung; sections 7 and 8 only); chosen carrier WdpBatch9.RungRegime (Nat-indexed data and forms, List components); chosen readout derivableRung at a plugged context; separable/collapsed read only wfCtx contexts; supplied isomorphism datum: four maps Nat -> Nat and the fifteen conditions of Iso; none is constructed from two regimes; DecidableEq on list entries (remove_one, length_le_of_nodup_sub, count_le_of_inv, mem_insertNew, nodup_insertNew); declared stake WdpBatch10.Stake; Uniform := exists l, IsUniformStake S l.
- Not carried or open:
  - NOT_CARRIED: exhausted_step_keep, distinguishes_step_keep and the four begin/end exhibits (ExhaustStep.lean); fresh_form_exhausted, no_exhausted_at_genesis, exhaustion_at_one (Exhaust.lean), which leaves L57-research-20/exhausted-sources carried in part (PLAUSIBLE).
  - NOT_CARRIED: the relabelling action and canonical-key soundness of IsoCanon.lean; counts_not_of_class (already in WdpBatch11.rung6_succession_element_count_and_countermodels).
  - Not stated: that Dupfree and WdpBatch11.isCleanRegimeBool agree; the Boolean firstDemandIndexOpt along class-matched histories (only along supply renaming).
  - OPEN (in the source and here): whether a stake condition weaker than Uniform suffices for hasDemand_iso_of_uniform; LabelPreserved suffices for the forward direction along one Iso.
  - No Iso is constructed from two regimes; existence of an Iso is decided nowhere, only supplied or refuted on fixtures.
  - E6 stays OPEN; no E3/E4 transport-replay statement. no_return_to_class is the weak form; the sharper recurrence_is_stutter / counts_of_class are left to the round-counts slice.
  - The count theorems use wf r in full although each reads one clause of it (documented in the docstrings); a clause-wise statement is not given.
- Mutations (13, each fails to compile; the unmutated module compiles):
  - M1_iso_data_off_by_one: fails to compile (r.data + 1 = s.data: data_le does not give r.data + 1 <= s.data; components_iso also breaks)
  - M2_size_iso_off_by_one: fails to compile (rungElems r + 1 = rungElems s: type mismatch with WdpBatch11.size_iso)
  - M3_inst_fixture_listed_once: fails to compile (instTwice without the repeat: decide rejects not-Nodup and the strict length inequality)
  - M4_iso_reqs_unsorted: fails to compile (reqs_fwd without sortPair: first error is decide on reqs_carried_unordered, the exchange of the two data of baseR2L no longer carries (0,1) into the requirement list)
  - M5_wf_arity_floor_two: fails to compile (arity floor 2: decide rejects wf/Clean of the unary fixtures)
  - M6_uniform_fixture_bool_flipped: fails to compile (hasDemandBool indexReader12Stake swapB = true is false by decide)
  - M7_fixture_with_admitted_datum: fails to compile (admitted datum 1 in place of 5: decide finds foldOutside.dmap 0 = foldOutside.dmap 1 false, the only error)
  - M8_swap_table_not_bijective: fails to compile (swap02 no longer an involution: decide rejects the inverse laws of swapIso)
  - M9_first_count_three: fails to compile (first count 3 instead of 2: the derived index fact has count 2, type mismatch)
  - M10_separable_iso_wrong_image: fails to compile (image pair (dmap d, dmap d): type mismatch in both directions)
  - M11_reqs_need_wf_reversed_inequality: fails to compile (reversed strict inequality is false by decide)
  - M12_unary_reading_flipped: fails to compile (unarySeparatedBool binaryForm 0 1 = true is false by decide)
  - M13_matched_first_counts_equal_without_uniform: fails to compile (firstDemandIndexOpt same12Stake genesisRegime lateHistoryB = some 6 is false by decide: the two matched histories do not share a first count)
- Review round 1 (SOUND), findings as reported at that round:
  - [low] docstring (provenance paragraph): Not a bulk copy, but some parts are close to the source. 396 of 1364 code lines (29.0%) match a line of the cited legacy files exactly, and 162 of 959 lines of 25 or more characters (16.9%) do. The longest exact run is 13 lines (Iso.symm, lines 388-400). The nine section-4 fixture regimes and idIso are verbatim from Counter.lean, and the insts_le/rules_le/re
  - [low] first_demand_matched_of_uniform / matched_first_counts_equal: The statements are correct, but no fixture shows that Uniform is needed for first-count equality. uniform_needed works at one regime pair. Under its stake indexReader12Stake, the histories isoHistoryA and isoHistoryB have the same first count (firstDemandIndexOpt gives some 3 for both). The stake same12 := (1,2) labelled same, else free, does separate them: 
  - [low] hunk report (L57-research-20/exhausted-sources): Carried only in part: exhausted_of_rule, exhausted_of_no_inst, exhausted_of_le_one and exhausted_iso are present. fresh_form_exhausted, no_exhausted_at_genesis and exhaustion_at_one are absent, although the legacy versions of the last two are two-line facts. The step-keep theorems (L57-research-20/exhaustion-step), which the unit-20#4 goal names, are also ab
  - [low] tests/test_rung_iso_mutations.py: All 12 fail to compile and every replacement string occurs exactly once. M4's first error is script-level (rw finds no sortPair in Iso.refl); the mutated Iso still breaks for a mathematical reason further on (reqReversedIso's decide). M7 fails at a `show` defeq check, though the mutated statement ¬ separable twoPoint 0 1 is false. No mutant targets the Clean
- What was done about the findings: Low findings fixed by the worker: truthful provenance paragraph, a fixture for the need of Uniform in the first-count statement, report labelling, and mutants M4 and M7. The edge to DER-06 was changed to extends_to by the integrator.
- Not checked by the reviewer: I did not check ExhaustStep.lean, IsoCanon canonical keys or legacy Countermodel.lean beyond confirming they are named as not carried. The olean of the edited WdpBatch9 is newer than its source (03:24 vs 03:04), so the probes ran against the S25-edited WdpBatch9; WdpBatch12 is not imported. The copy percentage is an exact stripped-line match and does not detect near-verbatim lines that differ only in renamed identifiers.

### S26: WitnessedDifference.DiscreteNoetherLadder (DER-107)

- File `fm/lean/Math/WitnessedDifference/DiscreteNoetherLadder.lean`, receipt `docs/wdp_discrete_noether_ladder_verification.json`, mutation test `tests/test_discrete_noether_ladder_mutations.py`.
- Theorems: 41. Axioms seen: 7 none, 1 {propext}, 33 {propext, Quot.sound}.
- Review: FIXABLE, then SOUND. Status: **VERIFIED**. The smooth tier is left OPEN by the plan and is not carried.
- Carried:
  - L57-research-03/dual-number-derivative (Dual.lean evalD_eq, ddir_zero/add/smul) -> evalD_eq, ddir_add, ddir_smul, ddir_zero, ddir_ite, ddir_square_fixture [VERIFIED] Rewritten, same statements; added a decided fixture.
  - L57-research-03/stationary-iff-variation (Action.lean action_variation, stationary_iff_variation) -> action_variation, stationary_iff_variation (helpers edge_du, sumTo_two, varAction_du) [VERIFIED] Interior hypotheses 1<=k<N both used.
  - L57-research-03/noether-charge (Action.lean invariant_iff_dual, charge_step, charge_const) -> invariant_iff_dual, charge_step, charge_const [VERIFIED] Invariance and stationarity are inhabited by the central instance.
  - L57-research-03/central-weight-instance (Central.lean central_invariant, central_charge, charge_nonconstant, solve_stationary, solve_charge_const) -> central_invariant, central_charge, charge_nonconstant, solve_stationary, solve_charge_const [VERIFIED] Stated as a finite Int identity; no angular-momentum reading.
  - L57-research-03/noether-premises-needed (Central.lean aniso_*, nonstationary_charge_moves, shift_*) -> aniso_not_invariant, aniso_next_stationary, aniso_charge_moves, nonstationary_charge_moves, nonstationary_not_stationary, shift_not_invariant, shift_invariant_free, shift_charge_moves [VERIFIED] One countermodel per premise; added nonstationary_not_stationary and aniso_next_stationary to certify each countermodel really violates only its premise; aniso_charge_moves now states values 2 and 4.
  - L57-research-03/pathwise-conservation (Native.lean conserved_path) -> conserved_path, tick_run_charge, charge_tick, tick_run_fixture [VERIFIED] Local Path inductive replaces legacy native_bridge Path.
  - L57-research-03/smooth-tier-open (CL-14) -> - [NOT_CARRIED] OPEN; needs analysis library.
- Restatements and why:
  - Rework after verifier copy finding: own layout and proofs; charge_step keeps the legacy proof. About a third of distinct code lines still coincide with the legacy files (34 percent of distinct lines, 30 percent leaving out lines under 15 characters); the header says so. No linter suppression in the file.
  - Variation is encoded by tangent-per-edge (edgeDual/varAction) with generic sumTo_two, instead of the legacy dual history vary/actionD.
  - central derivatives via dot/psub closed forms; invariance, charge and stationarity derived structurally; history solve is a two-step recursion; charge_tick is a direct identity.
  - Native Path replaced by local universe-polymorphic inductive Run; passage_conserved_blind not carried.
  - aniso_charge_moves states the values 2 and 4 plus aniso_next_stationary; nonstationary_not_stationary added; shift pair relabelled as a second failure of the symmetry premise with new shift_charge_moves (charge 2 to 0 at c=1).
  - nonstationary_charge_moves and shift_charge_moves now state the endpoint values (0 and 2; 2 and 0) as decided equalities; added charge_const_needs_invariance and charge_const_needs_stationarity (with anisoHist, anisoHist_stationary) refuting charge_const without either hypothesis.
- Admissions: S0_lean_core_host; chosen carrier Int x Int with Expr polynomials in four slots; chosen weights central c / aniso and generators rot / shift.
- Not carried or open:
  - Smooth tier OPEN.
  - Legacy passage_conserved_blind (PState) not carried.
  - No converse (conserved charge implies symmetry).
- Mutations (15, each fails to compile; the unmutated module compiles):
  - M1_dual_product_rule_drops_term: fails to compile (evalD_eq false)
  - M2_stationarity_sign_flipped: fails to compile (variation theorem false)
  - M3_invariance_uses_wrong_slot: fails to compile (central_invariant false)
  - M4_rotation_not_a_rotation: fails to compile (central_invariant false)
  - M5_recurrence_sign: fails to compile (solve_stationary false)
  - M6_central_charge_factor: fails to compile (identity false)
  - M7_charge_const_wrong_edge: fails to compile (conclusion made false by +1)
  - M8_aniso_charge_value: fails to compile (decide refutes value)
  - M9_shift_symmetric_for_c_one: fails to compile (c=1 shift not invariant)
  - M10_variation_wrong_derivative: fails to compile (variation identity false)
  - M11_nonstationary_history_made_flat: fails to compile (decide refutes charge values)
  - M12_aniso_history_wrong_order: fails to compile (history no longer stationary; decide refutes charges)
  - M13_invariance_fixture_wrong_charge: fails to compile (decide refutes value 4 to 2)
  - M14_shift_charge_value: fails to compile (decide refutes value)
  - M15_nonstationary_charge_value: fails to compile (decide refutes value)
- Review round 1 (FIXABLE), findings as reported at that round:
  - [high] docstring (lines 12-14) / whole module: The module is a near-verbatim copy of legacy Dual.lean + Action.lean + Central.lean + the first rung of Native.lean. Every definition and every proof script is token-identical to the legacy up to namespace qualification (Expr.sq vs sq, Dual.add defined with dot-names), line wrapping, removal of one `eq_self_iff_true` simp arg, and lifting the inner `key` of 
  - [low] shift_not_invariant / shift_invariant_free (docstring 'one countermodel per premise'): charge_const has only two premises (hinv : Invariant L ξ, hs : stationarity). The shift pair shows only that invariance depends on the (L, ξ) pair; it is a second instance of the invariance premise failing, not a countermodel to a separate premise, and it shows no charge moving. Same as legacy, so not a regression. A decided strengthening exists: `charge (ce
  - [low] mutation test M11_nonstationary_fixture_equal: M11 (x ≠ x) is false, but the compile fails first because the second `rw [central_charge]` finds no occurrence after the first rewrite, i.e. a tactic-shape failure, not a decide failure. M1-M10 fail for mathematical reasons (omega/decide/rfl/unsolved goals or iff Type mismatch caused by the changed equation). No mutant deletes a premise (hinv or hs) from cha
- Review round 2 (SOUND), findings as reported at that round:
  - [low] mutation test M7_charge_const_wrong_edge: M7 changes charge_const's right side to charge L ξ (q 1) (q 2). That statement is TRUE under the same hypotheses (stationarity at every k >= 1 makes edge 1 equal to edge 0). The mutant fails only because the term proof `const_of_succ ...` has the wrong type, plus a downstream type mismatch in solve_charge_const. So it shows nothing about the content of charg
  - [low] mutation tests M12, M13, M14: M12 (hinv : True) and M13 (hs : ... -> True) fail only on 'Application type mismatch' where the weakened hypothesis is passed to charge_step / where solve_stationary is passed in. They show the proof uses the hypothesis, not that the weakened statement is false. M14 makes both sides of shift_charge_moves syntactically equal, and the failure is `rw [charge, c
  - [low] docstring (Provenance, lines 60-79): No `hist` exists: `solve` itself is the two-step recursion. The charge_step proof is the legacy script (have h1 := hinv ..; have h2 := hs ..; omega, with `unfold charge` instead of `simp only [charge]`). edgeDual is literally the right side of legacy dslots_vary (Action.lean:205-206), and this is not credited. Measured overlap: 113 of 290 distinct normalised
  - [low] set_option linter.unusedSimpArgs false (line 101): With the option removed the module compiles and gives exactly one warning: `Int.add_mul` unused in ddir_smul (line 191). zpoly's macro-expanded simp calls are not reported at all. So the option hides one dead simp argument and nothing that matters (no unused hypothesis, no sorry, no behaviour change). The comment's reason is wrong.
  - [low] shift_charge_moves, nonstationary_charge_moves: Both statements are only `≠`. The values are decidable: the shift charges are 2 and 0, and the nsHist charges are 0 and 2. The fixture carries the claim, but the stated values are not in the Lean statement, unlike aniso_charge_moves.
- What was done about the findings: Rewritten from the statements after the first review measured 86 percent of lines equal to the source and a header that said otherwise. Second review: SOUND, 39 percent; its low findings were fixed.
- Not checked by the reviewer: Did not check whether the integration policy counts 39% shared lines (mostly definitions and statements forced by the spec) as within 'reconstruct, never bulk-copy'; my judgement is that the proofs are reconstructed. The normaliser is heuristic: multi-line zpoly lemma lists are not matched against the legacy three-stage simp lists, although the header discloses that they coincide.

### S28: WitnessedDifference.DiagonalFlip (DER-108)

- File `fm/lean/Math/WitnessedDifference/DiagonalFlip.lean`, receipt `docs/wdp_diagonal_flip_verification.json`, mutation test `tests/test_diagonal_flip_mutations.py`.
- Theorems: 12. Axioms seen: 5 none, 3 {Quot.sound}, 4 {propext, Quot.sound}.
- Review: FIXABLE. Status: **PLAUSIBLE**. The generic lemma and the Fin c instance are verified. The link to the two existing Omega theorems is carried as local restatements of their propositions, not by import.
- Carried:
  - L57-research-04/diagflip-combinator: diagFlip, diagFlip_ne_row -> diagFlip (def), diagFlip_ne_row, no_onto_family [VERIFIED] Generic over index and value types; no_onto_family states the non-surjectivity once.
  - L57-research-04/covering-miss-fin-c: flipFin_ne, seq_uncountable -> flipFin_ne, fin_family_not_onto, not_fixed_point_free, bool_family_not_onto, self_hosting_shape, seq_uncountable (witness form), diagonal_non_exhaustion_instance [VERIFIED] seq_uncountable restated as non-surjectivity of Nat -> Nat -> Fin c families (equivalent to the legacy exists-d form). flipFin_ne proof avoids by_cases/rw.
  - diagBool_is_diagFlip, diagSeq_is_diagFlip, thread_uncountable -> - [NOT_CARRIED] First two hold by rfl (definitional note in diagFlip docstring); Thread needs sealed Limits.
  - L57-research-04/diagonal-identity-open -> - [NOT_CARRIED] Stays OPEN.
- Restatements and why:
  - seq_uncountable stated as a negation of surjectivity rather than an existential d; symmetric content.
  - Bool instance self_hosting_shape duplicates the shape of GaussianIntQuantumReadout.self_hosting_diagonal_obstruction locally, derived from the generic lemma, without importing it.
  - Generic lemmas are universe-polymorphic (Sort u, Sort v); diagonal_non_exhaustion_instance copies the proposition of OmegaCodex.InternalMetatheory.diagonal_non_exhaustion locally (diagNeg unfolded) and derives it from diagFlip_ne_row. Checked: the local restatement; not checked: equality with the existing theorem (no import).
- Admissions: S0_lean_core_host; fixed-point-free flip as hypothesis (supplied by not, flipFin); chosen condition 2 <= c for Fin c.
- Not carried or open:
  - Common lemma covering obstruction_under_irrefl and seq_uncountable stays OPEN.
  - Share-bridge to PrimDiff binders stays OPEN.
  - Thread c analogue not carried (needs sealed Limits).
  - InternalMetatheory.diagonal_non_exhaustion and the GaussianIntQuantumReadout theorem are not rewritten to use this module (no existing file edited).
- Mutations (11, each fails to compile; the unmutated module compiles):
  - M1_diagonal_without_flip: fails to compile (diagFlip_ne_row false: diagonal equals a row)
  - M2_flip_fixes_zero: fails to compile (flipFin_ne false at 0)
  - M3_bool_instance_identity_flip: fails to compile (identity flip has fixed points)
  - M4_not_fixed_point_free_false: fails to compile (decide refutes)
  - M5_fin_bound_weakened: fails to compile (1 <= c does not give flipFin)
  - M6_unit_fixture_not_onto: fails to compile (constant family is onto)
  - M7_fin_one_fixture_two: fails to compile (Fin 2 constant family not onto)
  - M8_self_hosting_dropped_negation: fails to compile (eval code n = eval n n is satisfiable)
  - M9_identity_flip_fixture_ne: fails to compile (not-flip diagonal differs from the row)
  - M10_instance_dropped_negation: fails to compile (eval c0 x = eval x x is satisfiable)
  - M11_seq_witness_row_equal: fails to compile (diagonal differs from every row)
- Review round 1 (FIXABLE), findings as reported at that round:
  - [medium] docstring / diagFlip_ne_row / no_onto_family: diagFlip, diagFlip_ne_row and no_onto_family take {I V : Type} (universe 0 only), while OmegaCodex.InternalMetatheory.diagonal_non_exhaustion is stated for {Code : Type u}. Deriving it from diagFlip_ne_row works only at Code : Type; at Code : Type u it fails with a universe mismatch. So the instance claim is false as written for the universe-polymorphic theo
  - [low] fin_family_not_onto (legacy seq_uncountable): It states ¬ ∀ g, ∃ n, S n = g. Constructively this is weaker: you cannot get the witness from it without Classical. The legacy content is still in the module, since ⟨diagFlip (flipFin c hc) S, diagFlip_ne_row _ (flipFin_ne c hc) S⟩ gives the legacy form in one line with axioms [propext, Quot.sound]. But the header does not record that the form changed.
  - [low] docstring: Its full name is OmegaCodex.InternalMetatheory.diagonal_non_exhaustion (fm/lean/Studies/InternalMetatheory.lean:479). `#check @InternalMetatheory.diagonal_non_exhaustion` gives an unknown identifier error.
- What was done about the findings: Definitions and lemmas generalised to `Sort u`; `diagonal_non_exhaustion_instance` restates the exact proposition of the existing theorem for `Code : Type u`; `seq_uncountable` carried in the legacy witness form. The integrator read the whole module after the fix; no second independent round.
- Not checked by the reviewer: I did not check the DER-17/IMG-10 DAG attachment, or whether the module is registered in the lakefile (lake is not to be run). The probes ran against prebuilt .olean files for InternalMetatheory and GaussianIntQuantumReadout, which may be stale relative to the source, but the declarations I read in the source match what compiled.

### S29: WitnessedDifference.ObserverRedundancy (DER-109)

- File `fm/lean/Math/WitnessedDifference/ObserverRedundancy.lean`, receipt `docs/wdp_observer_redundancy_verification.json`, mutation test `tests/test_observer_redundancy_mutations.py`.
- Theorems: 35. Axioms seen: 13 none, 5 {propext}, 17 {propext, Quot.sound}.
- Review: SOUND. Status: **VERIFIED**.
- Carried:
  - L57-research-09/if-knows-iff-redundancy (Joint.lean knows_iff_redundancy, redundancy) -> redundancy_append, redundancy_symm, redundancy_le_length, redundancy_pos_iff, knows_iff_redundancy, knows_iff_factors, duplicate_counts_twice, duplicate_knows_inert [VERIFIED] wave2.json lists faithful_completion_iff_joint_fiber_constancy as counterpart; it is a different statement, no seat counts in Omega.
  - L57-research-09/if-robust-iff (Robust.lean robust_iff, deletion_robust_iff) -> robust_iff, deletion_robust_iff, robust_parity_half, parity_replaced_breaks, deletion_parity_half [VERIFIED] Task, comparison class and cost measure stated in docstring; fixtures decided.
  - L57-research-09/if-removal-extension (Staleness.lean removal_iff, extension_iff) -> removal_iff, extension_iff, removal_count_not_necessary, extension_breaks [VERIFIED] extension_iff uses its Knows D Q q hypothesis in the reverse direction.
  - L57-research-09/if-relabel-witnesses (Staleness.lean relabel_can_be_harmless) -> relabel_can_be_harmless, relabel_can_break, relabel_not_decided_by_counts [VERIFIED] All decided on [0..3].
- Restatements and why:
  - Knows defined by determination on D (legacy: FactorsOn of joint presentation pQ); knows_iff_factors ties it to factoring with an explicit list-search map.
  - Local SigEq/Knows/Pres replace the Compression and ResearchTwoTheorems imports.
  - robustB Boolean replaced by decide on the proposition; blunt/agreeing constructions kept.
  - Added relabel_not_decided_by_counts and parity_replaced_breaks (explicit break witness) and deletion_parity_half.
  - Follow-up: header states close following of legacy declarations/proofs and what is new; knows_iff_factors factors through sigList (List Nat), not pQ; relabel_not_decided_by_counts now also equates pairSepTotal of the relabelled seats; removal_count_not_necessary states the reading (knowledge holds, count condition for one removal fails).
- Admissions: S0_lean_core_host; chosen carrier List Nat, presentations Nat -> Nat; seats are list positions, duplicates count twice (independent-failure assumption); chosen readout: Knows as determination; chosen cost measure: number of seats replaced or deleted.
- Not carried or open:
  - Legacy knows_family_iff_joint, seat_corruption_iff, target_member_preserves, ballot compression not carried.
  - No cost model beyond seat count; no correlated failures.
  - Overlap with sibling module FamilyKnowledge (Knows, SigEq) is unreconciled: no equivalence statement.
- Mutations (11, each fails to compile; the unmutated module compiles):
  - M1_replacement_threshold_k: fails to compile (robust_iff threshold k+2 is false)
  - M2_deletion_threshold_k: fails to compile (deletion threshold k is false)
  - M3_knows_needs_two_seats: fails to compile (knows_iff_redundancy with 1 < is false)
  - M4_sepcount_weight_two: fails to compile (seat weight 2 breaks redundancy_le_length)
  - M5_removal_not_strict: fails to compile (removal_iff with <= is false)
  - M6_extension_fixture_harmless_point: fails to compile (extension fixture point 4 does not break)
  - M7_swap02_not_involution: fails to compile (swap02 no longer involutive)
  - M8_duplicated_family_threshold: fails to compile (Repl 2 on duplicate family can break)
  - M9_break_witness_not_breaking: fails to compile (parity,half family does know identity)
  - M10_removal_count_fixture: fails to compile (removal fixture with constant seat does not know identity)
  - M11_swap12_replaced_by_swap02: fails to compile (swap02 relabel does know the identity)
- Review round 1 (SOUND), findings as reported at that round:
  - [low] docstring (whole module): The carried declarations are a close transcription of the legacy Joint/Robust/Staleness declarations: 204 of 451 non-blank lines after the header (45%) are byte-identical to legacy lines, and most of the rest differ only by mechanical substitution (Institution -> List Pres, Nat -> Nat -> Pres, `cases Nat.decEq` -> `by_cases`, inlined knows_iff_determined). I
  - [low] knows_iff_factors / 'Restated against the legacy sources': It factors through sigList Q : Nat -> List Nat with f : List Nat -> Nat, not through the legacy pQ D Q : Nat -> Nat (FactorsOn D (pQ D Q) q). Equivalent in content but not the legacy object; no theorem relates the two forms.
  - [low] relabel_not_decided_by_counts: The 'counts' conjunct is only `length = length`, closed by rfl; the involution facts live in the other two theorems (and only on [0,1,2,3]). No count other than length (e.g. number of relabelled seats, redundancy profile) appears in the statement.
  - [low] removal_count_not_necessary: Statement is two decided facts (Knows [0,1] [id] id, and redundancy ([id]++[const]) 0 1 < 2); the 'not necessary' reading needs the reader to combine them with deletion_robust_iff at k=1. Same as legacy.
  - [low] docstring vs spec: Module imports nothing and the header mentions only the sibling FamilyKnowledge overlap; the two Omega modules from the spec are not mentioned.
- What was done about the findings: Low findings fixed; the header says that the carried declarations follow the legacy ones closely.
- Not checked by the reviewer: Did not check agreement with sibling FamilyKnowledge or with ObserverAdapterCompleteness (not claimed). Did not verify the legacy files themselves compile. The 'plan F3 refuted' label in the spec is not referenced in the module and was not checked.

### S30: WitnessedDifference.ObserverVisibility (DER-110)

- File `fm/lean/Math/WitnessedDifference/ObserverVisibility.lean`, receipt `docs/wdp_observer_visibility_verification.json`, mutation test `tests/test_observer_visibility_mutations.py`.
- Theorems: 26. Axioms seen: 11 none, 7 {propext}, 8 {propext, Quot.sound}.
- Review: SOUND. Status: **VERIFIED**.
- Carried:
  - L57-research-14/ov-passivity-j-le-i (j_le_i_unwatched, jobs_zero_of_i_zero, i_zero_forces_every_j_zero) -> jobs_le_mass, i_zero_forces_every_j_zero, jwatch_le_mass [VERIFIED] passivity_term and the pair-list j_le_i are not carried (field projection / duplicate); jobs_zero_of_i_zero is folded into i_zero_forces_every_j_zero
  - L57-research-14/ov-allgreen-iff-joint-kernel -> allGreen_iff_joint_kernel [VERIFIED] Restated over watcher list times element list; it is a quantifier exchange, and the fixture joint_kernel_depends_on_watchers shows the kernel is not trivially everything
  - L57-research-14/ov-three-patch-witness -> three_patch_cob, three_patch_all_green, three_patch_mass [VERIFIED] patch3_full_coverage (length = 6) deliberately not carried
  - L57-research-14/ov-no-recovery-modulus-unbounded -> scaled_cob, scaled_mass, scaled_all_green, scaled_j_zero, unbounded_all_green_gap, no_recovery_modulus [VERIFIED] J of the single first-coordinate watcher is computed and shown 0; no max over observers is computed; the legacy f 0 = 0 side condition is dropped
  - L57-research-14/ov-trivial-kernel-sound -> trivial_kernel_sound, identity_all_green_mass_zero, trivial_kernel_needed, sumNu_zero_iff [VERIFIED] Generalised from Int x Int to any supplied gauge; added negative fixture
  - L57-research-14/ov-gap-split -> gap_split_nat, disjoint_fragment_nat, gap_split_instance, gap_split_needs_observed_le_mass, gap_split_needs_max_le_observed [VERIFIED] Presented as Nat arithmetic; the only structural input is passivity. Legacy obs_le_mass (first-coordinate list sum) is replaced by jwatch_le_mass for any watcher
- Restatements and why:
  - allGreen is over watcher list x element list, not recursive over pairs
  - no_recovery_modulus quantifies over all f with J computed, no f 0 = 0 hypothesis
  - trivial-kernel soundness for any gauge
  - length = 6 coverage claim dropped
  - legacy OV5 sound_iff_imD_cap_K, OV6 cob_along_path/phi_zero, OV8 dual bound, Iof_zero_iff (replaced by sumNu_zero_iff), loop_sound are not carried
  - signature reduced to the fields some theorem uses: AbGroup laws, nu_neg, nu_tri, map_add, map_zero dropped
- Admissions: S0_lean_core_host; contraction bound LinCon.contract supplied field (contraction_bound_supplied); Nat-valued gauge supplied (nat_valued_gauge); chosen carrier Int x Int, l1 gauge, first-coordinate readout, chosen edge list (no DAG catalog keys).
- Not carried or open:
  - soundness iff im(D) cap product of kernels = 0 (legacy OV5) not carried; OPEN
  - dual-coefficient bound (OV8) and path coboundary (OV6) not carried
  - no theorem relates patch3_edges to a cover; coverage is not claimed
  - edge DER-43/DER-51 derives edges reflect shared vocabulary, not a Lean import
- Mutations (14, each fails to compile; the unmutated module compiles):
  - M1_edge_list_perturbed: fails to compile (statement false)
  - M2_three_patch_mass_seven: fails to compile (statement false)
  - M3_scaled_mass_seven_lam: fails to compile (statement false)
  - M4_scaled_leaks_first_coordinate: fails to compile (statement false)
  - M5_unbounded_gap_reversed: fails to compile (statement false)
  - M6_gauge_drops_second_coordinate: fails to compile (statement false)
  - M7_gap_split_wrong_term: fails to compile (statement false)
  - M8_disjoint_fragment_max: fails to compile (statement false)
  - M9_fixture_unwatched_mass: fails to compile (statement false)
  - M10_passivity_reversed: fails to compile (statement false)
  - M11_no_recovery_reversed: fails to compile (statement false)
  - M12_kernel_cover_exists: fails to compile (statement false)
  - M13_trivial_kernel_mass_one: fails to compile (statement false)
  - M14_noncontractive_fixture_reversed: fails to compile (statement false)
- Review round 1 (SOUND), findings as reported at that round:
  - [low] allGreen_iff_joint_kernel: A pure binder swap between two definitions (`allGreen` is forall f, forall x; `inJointKer` gathered as forall x, forall f). The term is `<fun h x hx f hf => h f hf x hx, ...>`. It holds for any list of elements, not only coboundaries. The header says outright that it is a quantifier exchange, and the legacy iff (a recursive predicate against a forall) is jus
  - [low] jobs_le_mass / doubling_not_contractive: Passivity is the supplied field `LinCon.contract` summed over a list, plus one slack step for `none` slots. It uses no other field: `map_add`, `map_zero`, the `AbGroup` laws, `nu_tri` and `nu_neg` appear in no proof in the module. This is disclosed as the admission `contraction_bound_supplied`, so passivity is trivial given the admission, and the module says
  - [low] tests/test_observer_visibility_mutations.py: All 10 mutants fail, and each for a mathematical reason: a failed decide, omega, a defeq or faithfulness failure (M6 breaks `nu_faith`), or a term mismatch on a false bound (M10). M5 fails at a `show` pattern mismatch rather than a false-goal error, though the mutated statement is false (B = 0). No mutant targets `no_recovery_modulus`, `allGreen_iff_joint_ke
  - [low] docstring (copy check): About 36% of the non-comment lines (101/278) occur verbatim in the legacy file. They are mostly the structure declarations (AbGroup, Gauge, LinCon), zGauge, coord/idCon, the patch3 data and the Jobs equations. The proofs and theorem statements are restructured: the general `trivial_kernel_sound`, `sumNu_zero_iff`, the all-f `no_recovery_modulus` and the `Jwa
- What was done about the findings: Low findings fixed: the unused `AbGroup` structure removed, `non_contractive_breaks_passivity` added, copy note added to the header.
- Not checked by the reviewer: I did not check the module against the atlas Mathlib counterparts beyond confirming that the declaration names exist. I could not confirm whether any downstream Omega file depends on the unused AbGroup/additivity fields. I did not build the project with lake (forbidden); the module was compiled standalone with lean 4.33.

### S31: WitnessedDifference.PhaseMultiplicity (DER-111)

- File `fm/lean/Math/WitnessedDifference/PhaseMultiplicity.lean`, receipt `docs/wdp_phase_multiplicity_verification.json`, mutation test `tests/test_phase_multiplicity_mutations.py`.
- Theorems: 28. Axioms seen: 9 none, 19 {propext, Quot.sound}.
- Review: FIXABLE, then SOUND. Status: **VERIFIED**. Standalone node; no claim about IMG-03.
- Carried:
  - L57-research-16/qb-multiplicity-bound (readout_factors, multiplicity_bound, nodup_le) -> readout_factors, distinct_below_card (replaces nodup_le), multiplicity_bound, plus neg_cases, neg_neg, rep_cases, rep_eq_iff, orbit_count [VERIFIED] orbit-count reading carried as theorems
  - L57-research-16/qb-realizable-iff and L57-textbook-02/num-reversal-multiplicity (rep_separates, realizable_iff, signs_iff, three_needs_four, finite_order_suffices) -> rep_separates, realizable_iff, signs_iff, three_needs_four, finite_order_suffices, order_four_boundary [VERIFIED] three_needs_four strengthened to an iff for every N, including 0
  - L57-research-16/qb-sign-and-mu4-witnesses (sign_pair, mu4_triple, mu4_readout_invariant, mu4_readout_values) -> sign_pair, mu4_triple, mu4_readout_invariant, mu4_readout_values, mu4_realizes_three [VERIFIED] built on GaussianIntQuantumReadout
- Restatements and why:
  - three_needs_four: Realizable N 3 <-> 4 <= N for every N (source: instances N=2,3,4; no 0<N hypothesis)
  - realizable_iff and signs_iff drop the source hypothesis 1 <= k (hold at k=0); 0<N kept in realizable_iff (needed at k=1)
  - orbit_count added as a single statement of the N/2+1 orbit count (with neg_neg, rep_eq_iff)
  - proofs rewritten from the statements: pigeonhole by induction on the list with a shift, ascending idx list replaces descending down, multiplicity_bound via List.map_map/pairwise_map; header has a Provenance paragraph naming what still follows the legacy text
  - GaussianInt/gnorm/gadd/gmul of the Omega module replace source GI
  - decidability instances for Invariant and Separates added
- Admissions: S0_lean_core_host; chosen carrier: Nat indices with reversal (N-j)%N; chosen readout class: Nat->Int invariant below N; chosen cost measure: order N / number k; chosen Gaussian witness pairs.
- Not carried or open:
  - Gauss.lean polarization/separates_iff_cross/fiber_necessary not carried (outside S31 spec results)
  - injectivity of Re on orbit representatives for general N not carried
- Mutations (11, each fails to compile; the unmutated module compiles):
  - M1_bound_off_by_one: fails to compile (bound N/2 is false (sharpness))
  - M2_realizable_threshold: fails to compile (2k-3 threshold false)
  - M3_signs_carry_three: fails to compile (order 2 carries 3 false)
  - M4_three_needs_three: fails to compile (3<=N false)
  - M5_orbit_fibre_is_fixed_point_only: fails to compile (orbit fibre without reversal false)
  - M6_finite_order_too_small: fails to compile (order k+1 false)
  - M7_fixture_identity_invariant: fails to compile (decide refutes: identity not invariant)
  - M8_mu4_middle_value: fails to compile (decide refutes: readout 2 not 3)
  - M9_order_four_boundary: fails to compile (decide refutes)
  - M10_orbit_count_overshoots: fails to compile (value N/2+1 not attained)
  - M11_representative_too_small: fails to compile (rep < N/2 false)
- Review round 1 (FIXABLE), findings as reported at that round:
  - [medium] module (attack 8, copy check): About 71% of non-comment code lines (145 of 203) occur verbatim in legacy Multiplicity.lean + Gauss.lean. Definitions neg/rep/Invariant/Separates/Realizable/down, and rep_le, rep_eq_self, rep_neg, rep_invariant, readout_factors, filter_split, nodup_const_le_one, nodup_le, mem_down, length_down, down_cast_nodup, multiplicity_bound, rep_separates, realizable_i
  - [low] realizable_iff, signs_iff: hk : 1 <= k is not needed. At k = 0 both sides hold (empty list; 0 <= N). Copies of both theorems with hk deleted compile (ri_nok, signs_nok). hN is needed: at N = 0, k = 1 the left side is false and the right side is true (probe examples). Inherited from the legacy source.
  - [low] three_needs_four: The iff is true and holds for every N, including N = 0 (both sides false). hN is not needed: tnf_noN compiles without it.
  - [low] docstring (orbit count): No single theorem counts orbits. The count follows from rep_le, rep_onto and rep_eq_iff together: rep maps [0,N) onto [0,N/2] and its fibers are exactly the {j, neg N j} pairs. That is enough, and multiplicity_bound does not depend on it (it uses only readout_factors, rep_le and nodup_le).
  - [low] tests/test_phase_multiplicity_mutations.py M5: M5 (neg = (N-j+1)%N) fails only because rewrite/simp scripts break (9 tactic errors starting at neg_neg). The new neg is still an involution, so neg_neg stays true. The other 9 mutants fail for mathematical reasons (omega counterexample or decide evaluates to false). No mutant targets rep_eq_iff, index_bound_needed, or deleting hr from multiplicity_bound.
- Review round 2 (SOUND), findings as reported at that round:
  - [low] docstring (Provenance paragraph): Mostly truthful. The list is incomplete. (a) The proof of realizable_iff (5 lines: rintro / have := multiplicity_bound hr hs / omega / intro h / exact <_, rep_invariant N, ...>) is the legacy proof with only down k -> idx k 0 and length_down -> length_idx renamed. The forward half of three_needs_four repeats the same lines. (b) The proofs of rep_le and rep_e
  - [low] hunks/S31.json (report, notes): The module and dag_node.statement state three_needs_four for every N, including N = 0. docs/wdp_phase_multiplicity_verification.json exists and is listed under dag_node.artifacts.receipt_json. Both hunk texts are stale. The module is not affected.
- What was done about the findings: Rewritten from the statements after the first review measured 71 percent of lines equal to the source (`orbit_count` and `distinct_below_card` added, unneeded legacy hypotheses dropped). Second review: SOUND, 26 percent; the integrator then completed the provenance paragraph it found incomplete.
- Not checked by the reviewer: The copy fraction is a line-set heuristic on comment-stripped lines, not a token diff. Not checked: textbook/number_lab/07_pair_positions.md beyond the spec summary; whether the dag_node layer code '3_FINITE_OBSTRUCTION_AND_GAUGE' fits the repository taxonomy for a 'formal distinction' module (that call belongs to the integrator); the content of the receipt JSON.

### S34: HornSoundnessTransfer (DER-112)

- File `fm/lean/Math/Logic/HornSoundnessTransfer.lean`, receipt `docs/horn_soundness_transfer_verification.json`, mutation test `tests/test_horn_soundness_transfer_mutations.py`.
- Theorems: 25. Axioms seen: 14 none, 11 {propext}.
- Review: FIXABLE, then FIXABLE. Status: **VERIFIED**. The converse of the above-point identification without DecidableEq stays OPEN.
- Carried:
  - L57-research-18/horn-clause-syntax (Clause) -> Atom, Head, Clause, ClauseSet, Holds, Pure, HasFalsumClause, Transfers, TransfersAbovePoint, EntailsIrrefl (definitions) [VERIFIED] Grammar and identity atom named as admissions; short definitions follow legacy closely.
  - L57-research-18/transfers-iff-has-falsum-clause -> transfers_iff_has_falsum, entails_irrefl_iff_has_falsum, transfers_iff_entails_irrefl, full_models_of_no_falsum, has_falsum_entails_irrefl [VERIFIED] Countermodel is the Unit full relation, via a merged lemma.
  - L57-research-18/atom-head-no-transfer -> atom_head_does_not_transfer, transfer_fixtures [VERIFIED] Mixed-set fixture shows the single-clause hypothesis is needed.
  - L57-research-18/pure-above-point -> pure_one_point_full_implies_two_point_full, pure_above_point_iff_has_falsum, pure_above_point_iff_entails_irrefl, pure_above_point_fixtures [VERIFIED]
  - L57-research-18/f3-countermodel-eq-atom -> forces_singleton_countermodel, forces_singleton_transfers_above_point, forces_singleton_not_entails_irrefl, forces_singleton_not_pure [VERIFIED] Also states the clause is not pure.
  - L57-research-18/above-point-W-identification -> transfers_above_point_iff, forcesSingleton_holds_iff_of_decidableEq, transfers_above_point_of_entails_forces_singleton, transfers_above_point_imp_entails_forces_singleton, bool_converse_fixture [VERIFIED] Converse with explicit DecidableEq.
- Restatements and why:
  - Reworked rather than copied: legacy stepping-stone lemmas (atom head on full, non-falsum on Unit, falsum clause, pure non-falsum on full, reflexive-point lemmas) are merged into diagonal_atoms, head_true_on_full, full_models_of_no_falsum and the generalised xx_clause_holds_iff; proof scripts are new; identity atom constructor renamed ident.
  - Transfers is a separate definition; its equivalence with entailing irreflexivity is carried by irrefl_witness_ne (legacy DUPLICATE kept as a bridge).
  - New: transfer_fixtures, pure_above_point_fixtures, forces_singleton_not_pure, bool_converse_fixture, three Decidable instances.
  - Header Provenance paragraph states which statements are legacy (renamed) and which are new.
  - Round 2: duplicate namespace preamble removed (names confirmed with #check); M14 now has a false statement; header states copy share 28-35 percent, not-pure replaces the legacy mentions-identity conjunct, irreflClause_holds_iff not carried, two new Decidable instances.
- Admissions: S0_lean_core_host; two-variable Horn grammar (chosen); identity atom x = y as optional primitive; carriers in Type 0; DecidableEq alpha for the converse (explicit instance); TransfersAbovePoint definition (two distinct points).
- Not carried or open:
  - Converse of the above-point identification without DecidableEq is neither carried nor refuted (no countermodel constructible in core).
  - Legacy finite sweep table over carriers 1..4 not carried.
- Mutations (15, each fails to compile; the unmutated module compiles):
  - M1_transfers_iff_no_falsum: fails to compile (statement false or dropped hypothesis needed)
  - M2_transfer_fixture_empty_set_transfers: fails to compile (statement false or dropped hypothesis needed)
  - M3_countermodel_transfers_all_types: fails to compile (statement false or dropped hypothesis needed)
  - M4_forces_singleton_head_is_xy: fails to compile (statement false or dropped hypothesis needed)
  - M5_pure_fixture_atom_set_transfers: fails to compile (statement false or dropped hypothesis needed)
  - M6_irrefl_clause_head_is_atom: fails to compile (statement false or dropped hypothesis needed)
  - M7_above_point_needs_no_two_points: fails to compile (statement false or dropped hypothesis needed)
  - M8_mixed_set_fixture_not_transfer: fails to compile (statement false or dropped hypothesis needed)
  - M9_eval_ident_atom_flipped: fails to compile (statement false or dropped hypothesis needed)
  - M10_pure_hypothesis_dropped_in_above_point: fails to compile (statement false or dropped hypothesis needed)
  - M11_pure_def_forbids_xx_instead: fails to compile (statement false or dropped hypothesis needed)
  - M12_decidable_extent_conjunction: fails to compile (statement false or dropped hypothesis needed)
  - M13_converse_conclusion_irrefl_clause: fails to compile (statement false or dropped hypothesis needed)
  - M14_bool_fixture_wrong_target: fails to compile (statement false or dropped hypothesis needed)
  - M15_full_models_pure_only_one_disjunct_swapped: fails to compile (statement false or dropped hypothesis needed)
- Review round 1 (FIXABLE), findings as reported at that round:
  - [high] whole module (attack 8, copy check): Near-verbatim transcription of the legacy file. With comments stripped and the module's renames applied (reflexivePointForcesSingleton->forcesSingleton, *_clause suffixes dropped, dotted phi.Holds r -> Holds r phi), 222 of the 260 legacy code lines appear unchanged in the new file (difflib matching blocks; 74% of the new file's 299 code lines). The remaining
  - [medium] docstring (header, line 25): Every clause-level statement except the four fixture theorems and forces_singleton_not_pure is a legacy statement, restated with renames only. The 'Restated against the legacy source' list records only the renames and the ClauseSet abbreviation. It does not say that the proofs are carried over.
  - [low] declaration count (hunk estimate 49): 47 explicit top-level declarations: 27 theorems, 13 defs, 3 instances, 2 inductives, 1 structure, 1 abbrev. The 3 `deriving DecidableEq` clauses add 3 generated instances, which makes 50. Neither count is 49.
  - [low] tests/test_horn_soundness_transfer_mutations.py: All 9 mutants make some statement false (classified below), so none is a name or syntax artefact. But the test only checks for a nonzero exit code, and the first reported error of each mutant is the existing proof script failing (Type mismatch / Application type mismatch), not a decided refutation. No mutant touches the DecidableEq section, pure_one_point_fu
- Review round 2 (FIXABLE), findings as reported at that round:
  - [medium] whole module (lines 98-108, namespace): The preamble `set_option autoImplicit false / namespace OmegaCodex.HornSoundnessTransfer / open OmegaCodex.PrimitiveDifference` appears twice (lines 98-102 and 104-108) and there is only one `end` (line 450). Every declaration is therefore OmegaCodex.HornSoundnessTransfer.OmegaCodex.HornSoundnessTransfer.<name>, and the outer namespace is left open at end of
  - [low] tests/test_horn_soundness_transfer_mutations.py M14: M14 mutates bool_converse_fixture to `(h : Holds r [forcesSingleton]) : ClauseHolds r irreflClause` on Bool. That statement is TRUE (on a two-point carrier, models of r x x -> x = y are irreflexive); only the fixed proof breaks. All other 14 mutants make some statement false (see attacks_tried, mutation classification).
  - [low] docstring (header Provenance paragraph): xx_clause_holds_iff is instantiated only for forcesSingleton; the legacy irreflClause_holds_iff (irreflClause holds iff Irrefl) is not stated anywhere (recoverable in 2 lines, probe P9). The legacy file already had the HasFalsumClause Decidable instance, so two instances are new, not three. Copy measure: after renames, 78 of 224 new code lines (35%) occur ve
  - [low] forces_singleton_countermodel: First conjunct is ¬ ClausePure forcesSingleton, where legacy has the positive MentionsEq (head = eq ∨ eq ∈ body). Constructively ¬ClausePure is formally weaker in general, but equivalent here because membership is decidable (probe P8 compiles the equivalence for every clause). No loss of content.
  - [low] pure_one_point_full_implies_two_point_full (docstring); header DecidableEq admission: Statement concludes only Holds (full Bool) phi (as legacy). bool_converse_fixture also uses the (derived, non-admitted) Bool instance through the converse.
  - [low] declaration count: 25 theorems (census theorems_checked 25), 13 defs, 3 instances, 2 inductives, 1 structure, 1 abbrev = 45 explicit top-level declarations; 48 counting the 3 derived DecidableEq instances.
- What was done about the findings: Rewritten from the statements after the first review measured 74 percent of lines equal to the source. The second review found a doubled namespace preamble and low items; all fixed. The integrator re-read the final file.
- Not checked by the reviewer: Did not decide the DecidableEq-free converse (TransfersAbovePoint phi -> models satisfy r x x -> x = y on arbitrary carriers); only ¬¬(x = y) follows directly. Did not check downstream consumers of the doubled namespace beyond grep (none import the module).

### S35: WitnessedDifference.FiniteCommutatorTrace (DER-113)

- File `fm/lean/Math/WitnessedDifference/FiniteCommutatorTrace.lean`, receipt `docs/wdp_finite_commutator_trace_verification.json`, mutation test `tests/test_finite_commutator_trace_mutations.py`.
- Theorems: 17. Axioms seen: 1 none, 6 {propext}, 10 {propext, Quot.sound}.
- Review: SOUND. Status: **VERIFIED**.
- Carried:
  - L57-research-15/finite-ccr-trace-obstruction: trace_matMul_comm, trace_commutator_zero, trace_scalar_identity, commutator_trace_obstruction -> trace_mul_comm, trace_commutator, trace_scalar, no_ccr [VERIFIED] All n, Int entries; plus fixtures ccr_dim_zero, ccr_c_zero, commuting_pair_two, commutator_nonzero_two and decided 2x2 sanity checks. Fixture mB is non-symmetric, so a transposed product is refuted by decide; scalarId_two pins off-diagonal entries.
- Restatements and why:
  - Sum is lsum over any list with pointwise-equality hypothesis; scalarId defines c I_n directly instead of scalarMul c identity; obstruction stated entrywise (IsCCR) so no equality of functions is used; n >= 1 and c != 0 are explicit hypotheses with negative fixtures.
- Admissions: S0_lean_core_host; Int entries only (no field); sums via List.finRange / lsum (chosen readout).
- Not carried or open:
  - Python ch05_quantum_carriers.py:commutator_trace_obstruction still hardcodes Tr[A,B] = 0; not edited.
  - Infinite-dimensional and field-valued cases not carried.
- Mutations (9, each fails to compile; the unmutated module compiles):
  - M1_trace_scalar_off_by_one: fails to compile: statement (n+1)*c is false, the proof is left with unsolved goals
  - M2_matrix_entry_changed: fails to compile: decide refutes product_two and trace_product_two
  - M3_no_ccr_drops_dimension_hypothesis: fails to compile: no_ccr without n >= 1 is false at n = 0 (see ccr_dim_zero); omega cannot close the case
  - M4_commutator_trace_one: fails to compile: Tr[A,B] = 1 is false; omega fails and dependent no_ccr breaks
  - M5_product_transposed: fails to compile: decide refutes product_two, trace_product_two and commutator_nonzero_two (the transposed product differs from the usual one on the non-symmetric mB); the mutated trace_mul_comm proof also breaks
  - M6_commuting_fixture_wrong_scalar: fails to compile: IsCCR 1 Q Q is false (omega 0 = 1)
  - M7_scalar_matrix_off_diagonal: fails to compile: decide refutes scalarId_two (off-diagonal entry becomes 1); ccr_c_zero also becomes false off the diagonal for n >= 2; the trace_scalar rewrite break is a side effect, trace_scalar itself stays true
  - M8_commutator_fixture_sign: fails to compile: decide refutes commutator_nonzero_two (entry (1,1) is -1)
  - M9_trace_swap_wrong_product: fails to compile: Tr(AB) = Tr(AA) is false in general; the existing proof no longer matches the statement
- Review round 1 (SOUND), findings as reported at that round:
  - [low] product_two / mutant M5: mB = [[0,1],[1,1]] is symmetric, so product_two, trace_product_two and trace_swap_two all still hold for the transposed product A*B^T. The mutated trace_mul_comm statement is still true (Tr(A B^T) = sum A_ik B_ik = Tr(B A^T)); its error is proof breakage only. The mutant is killed for a mathematical reason only by commutator_nonzero_two (E F^T - F E^T = 0, s
  - [low] trace_scalar / mutant M7: Under M7 the mutated statements trace_scalar and no_ccr remain true (trace reads only the diagonal), so the rewrite failure is proof fragility, not mathematics. The mutant is nevertheless killed mathematically: ccr_c_zero becomes false for n >= 2 (needs 0 = 1 off the diagonal) and omega fails there. So M7 is a valid mutant, but the report misattributes it.
- What was done about the findings: Low findings fixed: the fixture matrix `mB` is no longer symmetric and `scalarId_two` was added.
- Not checked by the reviewer: Did not check the DAG validator's acceptance of a DERIVED -> IMAGINED extends_to edge, nor the receipt docs/wdp_finite_commutator_trace_verification.json (not yet present for review in my inputs).

