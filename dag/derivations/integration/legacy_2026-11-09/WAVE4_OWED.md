# Legacy integration wave 4: open items and their OWED dispositions

Pins: `19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b`, `H3V7N5QF@e38945d146faaa2c60dcae96cb6b6c6c5123bf38`. Both legacy trees are read-only sources. Line numbers in a legacy path are at these pins; Omega paths are at the commit that adds this file.

This file has one row for every open item that the earlier integration waves recorded (the plan, the three wave reports, the unit maps and the module headers of the merged Lean). Each row ends in one of four dispositions:

- **node made**: an OWED node now states what is owed. The node claims no result. Its admission is a named hypothesis until the discharge condition is met.
- **merged**: one discharge settles this item together with another, so the other item's node carries it.
- **already settled**: Omega already carries the item; the evidence is listed and no node is made.
- **dropped**: no node, with the reason (a written scope ruling, or no definite statement at the pin).

No item is settled by this file. Items are grouped only where one discharge settles all of them; where a grouped draft turned out to need several discharges it was split (the four parts of CF-18).

## Counts

| Candidates | Nodes made | Merged | Already settled | Dropped |
| --- | --- | --- | --- | --- |
| 42 | 29 | 5 | 2 | 6 |

New OWED ids: `OWE-18` to `OWE-46` (29 nodes), assigned from the next free id on main at integration time, in the order of the table. Each node has layer `6_OWED_BRIDGES`, status `OPEN_PROOF_OBLIGATION`, one new admission in `admissions_catalog`, incoming `motivates_bridge` edges from the DERIVED nodes it would extend, and no outgoing edge.

## Table 1. One row per candidate

| Candidate | Disposition | Result | Legacy or Omega source |
| --- | --- | --- | --- |
| P01-closure-evaluator-sufficiency | node made | `OWE-18` `PROBE-ACQUISITION-TRANSCRIPT-EVALUATOR-CONVERSE` | 19L57G1@217130a research/actor_institution/CLAIMS.md (AI-18c, AI-18o) |
| P02-at-most-N-count | node made | `OWE-19` `PROBE-ACQUISITION-AT-MOST-N-CLASSES-COUNT` | 19L57G1@217130a research/actor_institution/CLAIMS.md (AI-19c, AI-19o); research/actor_institution/model.py:acquisition_values |
| P03-exchange-linear-forest | node made | `OWE-20` `EXCHANGE-MATRIX-LINEAR-FOREST-REPHASING-CRITERION` | 19L57G1@217130a research/exchange_coefficients/EXCHANGE_SIGN_INDEX.md (linear_forest); units L57-research-06 result ec-linear-forest-conjecture |
| P04-X1-demand-decision | node made | `OWE-21` `RUNG-REGIME-DEMAND-DECISION-PROCEDURE` | 19L57G1@217130a research/second_index/STATUS.md (X-1); research/second_index/lean/SecondIndex/Index.lean |
| P05-Y2 | merged | carried by `OWE-39` (V01a-stake-weaker-than-uniform) | 19L57G1:research/second_iso/STATUS.md:181 |
| P06-Y4 | node made | `OWE-22` `UNARY-BOOLEAN-SEPARATION-CONVERSE-ARITY-ONE` | 19L57G1@217130a research/second_iso/STATUS.md (Y-4); research/second_iso/lean/SecondIso/Check.lean |
| P07-G3 | node made | `OWE-23` `STAKE-RULES-E2-E5-E6-E7-E9-READINGS-ISO-INVARIANCE` | 19L57G1@217130a research/second_engine/STATUS.md (G-3); units L57-research-19 result eng-open-G |
| P08-G5 | node made | `OWE-24` `ENGINE-CLASS-SIMULATION-MORPHISM-INITIAL-MEMBER` | 19L57G1@217130a research/second_engine/STATUS.md (G-5); units L57-research-19 result eng-open-G |
| P09-G6 | node made | `OWE-25` `RULE-LABEL-MAP-CAPABILITY-FINER-COUNT` | 19L57G1@217130a research/second_engine/STATUS.md (G-6); Census.lean same_caps_e3_e4 |
| P10-carrying-criterion-sufficiency | node made | `OWE-26` `FEEDBACK-RECORD-CARRYING-CRITERION-SUFFICIENCY` | H3V7N5QF@e38945d paper/sixteenth/claim_ledger.md (O3); paper/sixteenth/paper.md section 13 |
| P11-class-count-decision-procedure | node made | `OWE-27` `RUNG-REGIME-CLASS-COUNT-REPRESENTATIVE-LIST-LENGTH` | 19L57G1@217130a research/second_profile/CLAIM_LEDGER.md (PRF-9); STATUS.md (T-1) |
| P12-probe-acquisition-owed-cells | merged | carried by `OWE-18` (P01-closure-evaluator-sufficiency), `OWE-19` (P02-at-most-N-count) | 19L57G1:research/actor_institution/CLAIMS.md:41 |
| P13-fresh-total-identity | dropped | no node; reason in section 5 | 19L57G1:research/fresh_characters/CLAIM_LEDGER.md:29 |
| P14-G1-local-class-and-G3-G4 | already settled | no node; evidence in section 4 | 19L57G1:research/g1_local_class/CLAIM_LEDGER.md:82 |
| P14b-G3 | dropped | no node; reason in section 5 | 19L57G1:research/g1_local_class/CLAIM_LEDGER.md:82 |
| P14c-G4 | dropped | no node; reason in section 5 | 19L57G1:research/g1_local_class/CLAIM_LEDGER.md:95 |
| P15-genesis-continuation | merged | carried by `OWE-21` (P04-X1-demand-decision), `OWE-39` (V01a-stake-weaker-than-uniform), `OWE-22` (P06-Y4), `OWE-23` (P07-G3), `OWE-24` (P08-G5), `OWE-25` (P09-G6) | research/integration/legacy_2026-11-09/units/L57-research-19.map.json:proposed_slices[5] |
| P16-Z1-R1X-X | already settled | no node; evidence in section 4 | 19L57G1:research/second_symmetry/STATUS.md:178 |
| P16b-R1X | dropped | no node; reason in section 5 | 19L57G1:research/second_stream/STATUS.md:214 |
| P16c-X | dropped | no node; reason in section 5 | 19L57G1:research/second_stake/STATUS.md:212 |
| W01-hroot-free-holonomy | node made | `OWE-28` `NATURAL-SECTION-HOLONOMY-WITHOUT-ROOT-CHOICE` | 19L57G1@217130a:research/natural_sections/lean/NaturalSections.lean; WAVE3_REPORT.md section 3 and section 8 (NaturalSectionHolonomy) |
| W02-heterogeneous-crossing-carriers | node made | `OWE-29` `FAMILY-EMBEDDING-HETEROGENEOUS-CROSSING-CARRIERS` | 19L57G1@217130a:research/family_embedding/STATUS.md; WAVE3_REPORT.md section 8 (FamilyEmbedding) |
| W03a-CF18-presiso-record-laws | node made | `OWE-30` `FAMILY-CLOSURE-PRESISO-RECORD-EQUALITY-LAWS` | 19L57G1@217130a:research/closed_family/CLAIM_LEDGER.md (CF-18); WAVE3_REPORT.md section 8 (FamilyClosureNaturality) |
| W03b-CF18-relations-among-arrows | node made | `OWE-31` `FAMILY-CLOSURE-WITH-RELATIONS-AMONG-ARROWS` | 19L57G1@217130a:research/closed_family/CLAIM_LEDGER.md (CF-18); WAVE3_REPORT.md section 8 (FamilyClosureNaturality) |
| W03c-CF18-closure-of-hfamily | node made | `OWE-32` `FAMILY-CLOSURE-OF-A-HETEROGENEOUS-FAMILY` | 19L57G1@217130a:research/closed_family/CLAIM_LEDGER.md (CF-18); WAVE3_REPORT.md section 8 (FamilyClosureNaturality) |
| W03d-CF18-obstruction-witness-invariance | node made | `OWE-33` `FAMILY-CLOSURE-FIXED-POINT-OBSTRUCTION-WITNESS-INVARIANCE` | 19L57G1@217130a:research/closed_family/CLAIM_LEDGER.md (CF-18); WAVE3_REPORT.md section 8 (FamilyClosureNaturality) |
| W04-acquires-implies-fixes-converse | merged | carried by `OWE-18` (P01-closure-evaluator-sufficiency) | 19L57G1:textbook/institutions/units/15_fixing_a_partition_and_the_promised_count_refutation.md:25 |
| W05-E6 | merged | carried by `OWE-23` (P07-G3) | 19L57G1:research/second_stake/rules.py:96 |
| W06-NB15-NB17 | node made | `OWE-34` `TRANSLATION-EVENT-LIST-SELECTION-RULE` | 19L57G1@217130a:research/native_bridge/CLAIMS.md; WAVE3_REPORT.md section 8 (SimulationCycleCollapse) |
| W06b-NB17 | dropped | no node; reason in section 5 | 19L57G1:research/native_bridge/CLAIMS.md:26 |
| W07-record-totals-map | node made | `OWE-35` `RECORD-STATE-TO-AGGREGATE-TOTALS-MAP` | H3V7N5QF@e38945d:lean4/Sixteenth/Step.lean and Cost.lean; WAVE3_REPORT.md section 8 (FeedbackRecordCost, FeedbackRecordReach) |
| W08-leftover-classification-total | node made | `OWE-36` `LEFTOVER-CLASSIFICATION-TOTALITY` | H3V7N5QF@e38945d:lean4/Tenth/Step.lean; WAVE3_REPORT.md section 8 (IdentificationUndo) |
| W09-carrier-translation-Phi1 | node made | `OWE-37` `SHIFT-SUM-TO-PHI1-CARRIER-TRANSLATION` | WAVE2_REPORT.md section 8 (GaugeCostDistance); WAVE3_REPORT.md section 8 (FilledMarkCost) |
| W10-split-number-clique-bound | node made | `OWE-38` `SPLIT-NUMBER-CLIQUE-SIZE-LOWER-BOUND` | H3V7N5QF@e38945d:paper/second/paper.md D13; WAVE3_REPORT.md section 8 (CarryingMapObstruction) |
| V01a-stake-weaker-than-uniform | node made | `OWE-39` `STAKE-UNIFORM-NECESSITY-FOR-TWO-WAY-DEMAND-TRANSPORT` | 19L57G1@217130a research/second_iso/lean/SecondIso/Transport.lean:25; WAVE2_REPORT section 8 item 2 |
| V01b-exhaustion-step-keep | node made | `OWE-40` `EXHAUSTION-STEP-KEEP-ON-RUNG-REGIMES` | 19L57G1@217130a research/second_response/lean/SecondResponse/ExhaustStep.lean:158; WAVE2_REPORT section 8 item 2 |
| V02-cost-bound-attainment | node made | `OWE-41` `OBSTRUCTION-READINGS-COST-BOUND-ATTAINMENT-EVERY-TARGET` | H3V7N5QF@e38945d lean4/Seventeenth/Embed.lean:85 and :94; WAVE2_REPORT section 8 item 2 |
| V03-eighth-seed-forms | node made | `OWE-42` `TWO-RELATION-COST-ADDITIVITY-WITH-GIVEN-NAMES` | H3V7N5QF@e38945d lean4/Eighth/Cost.lean:49 and lean4/Eighth/Reach.lean:84; WAVE2_REPORT section 8 item 2 |
| V04-capacity-matching-construction | node made | `OWE-43` `WINDOW-CAPACITY-THRESHOLD-MATCHING-CONSTRUCTION` | 19L57G1@217130a research/two_theorems/CLAIMS.md (TT-07, TT-07c, TT-07o); research/integration/legacy_2026-11-09/PLAN.md section 4 |
| V05-Bl-cells | node made | `OWE-44` `LOCATEDNESS-CELLS-INTO-BL-OF-NINE-READINGS` | 19L57G1@217130a textbook/units/51_nine_readings_of_one_difference.md; fm/lean/WitnessedDifference/NineReadings.lean:37-52; PLAN.md:238 |
| V06-horn-converse | node made | `OWE-45` `HORN-ABOVE-POINT-CONVERSE-WITHOUT-DECIDABLE-EQUALITY` | 19L57G1@217130a research/s9_obligations/lean/S9Obligations/AxiomLattice.lean:489-497; fm/lean/Math/Logic/HornSoundnessTransfer.lean:84-92 |
| V07-noether-smooth-tier | node made | `OWE-46` `SMOOTH-TIER-OF-DISCRETE-NOETHER-LADDER` | 19L57G1@217130a research/conservation_ladder/CLAIMS.md:37; WAVE2_REPORT section 8 item 2 |

## 2. Nodes made (29)

The statement is the node text in `dag/derivation_dag.json`. It names the source, the admission and the discharge condition. "Extends" lists the incoming edges.

### OWE-18 `PROBE-ACQUISITION-TRANSCRIPT-EVALUATOR-CONVERSE`

- Title: Evaluator computed from a partition-fixing probe transcript, sharp for every consistent actor
- Candidate: P01-closure-evaluator-sufficiency; also carries P12-probe-acquisition-owed-cells, W04-acquires-implies-fixes-converse
- Statement: OWED: A rule R : Tr -> Eval on the ProbeAcquisition carrier, computed from the transcript alone (candidate: the verdict same-class of the equivalence closure of the pairs answered same), such that for every n and every transcript T with Fixes n T, the evaluator R T is Sharp on 0..n-1 for every actor Consistent with T. The owed item is the rule as a function of the transcript: an evaluator read off one chosen consistent actor is not computed from T and does not count. Carried in DER-122: the necessity half (acquires_implies_fixes: an evaluator sharp for every consistent actor forces Fixes, with empty_transcript_fixes_nothing as its fixture) and the complete-table case (complete_table_acquires for the evaluator sameT). The source checks the candidate in a finite model only, on transcripts over n <= 5 points that ask each pair at most once. Source: 19L57G1@217130a research/actor_institution/CLAIMS.md rows AI-18c and AI-18o. Admission: sharpness of the closure evaluator on every partition-fixing transcript, with the equivalence closure of a finite list of pairs as a computed Bool relation on Nat; until discharged, Fixes may not be cited as sufficient for acquisition by a transcript-computed evaluator outside the complete-table case. Discharge: a Lean definition of R whose axiom report stays within propext and Quot.sound (so R is not obtained by choosing a consistent actor), with the statement above for all n and T, or a carried n and T with Fixes n T on which the candidate rule is not sharp for some consistent actor.
- Admission id: `transcript_evaluator_converse_admission`
- Extends:
  - `DER-122` (motivates_bridge): The module carries the necessity half and the complete-table case and lists the transcript-computed converse as open.
- Why a node: Legacy row AI-18o is open: an evaluator computed from any partition-fixing transcript that is sharp for every consistent actor. The merged module carries the necessity half only and lists the converse as OPEN/OWED. Keys W04 (converse of acquires_implies_fixes) and P12 (the owed cells of the same unit slice) name the same item, so one node is made here and both merge into it.
- Existing OWED nodes checked: OWE-07 (internal witness acquisition) and OWE-13 (multi-round rule acquisition) concern acquisition of rules by the system on other carriers, not a transcript-to-evaluator statement over equality probes; read in the DAG, not duplicates.
- Evidence:
  - Legacy row AI-18o is OPEN, candidate construction is the closure of the same answers, not in Lean (`19L57G1:research/actor_institution/CLAIMS.md:41`, `AI-18o`): "an evaluator computed from any partition-fixing transcript that is sharp for every consistent actor"
  - Legacy finite check covers transcripts on n <= 5 only (`19L57G1:research/actor_institution/CLAIMS.md:40`, `AI-18c`): "over every transcript on 'n <= 5' points asking each pair at most once"
  - The merged module lists the converse as OPEN/OWED (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean:68`, `acquires_implies_fixes`): "OPEN/OWED: converse of 'acquires_implies_fixes' (an evaluator computed from a partition-fixing transcript)"
  - Necessity half as carried (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean:517`, `acquires_implies_fixes`): "(hyp : ∀ p, Consistent T p → Sharp n E p) : Fixes n T"
  - A transcript-computed evaluator exists in the module (sameT) and is carried sharp on the complete table only (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean:482`, `complete_table_acquires`): "Sharp n (sameT (runP (scripted (allPairs n)) p (allPairs n).length)) p"

### OWE-19 `PROBE-ACQUISITION-AT-MOST-N-CLASSES-COUNT`

- Title: Probe acquisition count under an at-most-N-classes promise: N(N-1)/2 + (n-N)(N-1) for every n and N
- Candidate: P02-at-most-N-count; also carries P12-probe-acquisition-owed-cells
- Statement: OWED: For all 1 <= N <= n, let A(n,N) be the actors p : Nat -> Nat that have at most N classes on 0..n-1 (FamilyKnowledge.information on the range at most N). Task: produce an evaluator sharp on 0..n-1 for every actor in A(n,N); comparison class: adaptive equality-probe protocols with an external rule building the evaluator from the final transcript; cost measure: number of probes asked, worst case over A(n,N). The owed statement is that this worst-case cost equals N(N-1)/2 + (n-N)(N-1), the promisedCount of ProbeAcquisition (an upper bound from a protocol comparing each new point with one representative of each known class, and a lower bound from an adversary), and, in the same row, that the exactly-N class gives the same count for every N < n. Carried in DER-122: the unpromised worst-case cost n(n-1)/2 (acquisition_cost_exact, lower_bound), and the refutation of the exactly-N reading at n = N = 2 (promised_count_refuted); the at-most-N value was checked only in a finite game model for n <= 6. Source: 19L57G1@217130a research/actor_institution/CLAIMS.md rows AI-19c and AI-19o, model.py acquisition_values. Admission: protocol and rule are supplied external functions, the promise is a hypothesis predicate on actors, DecidableEq on Nat; until discharged the count may not be cited for any n or N outside the finite model. Discharge: a core-only Lean theorem for all n and N stating the equality above (both bounds), or a carried countermodel at some (n, N).
- Admission id: `at_most_n_probe_count_admission`
- Extends:
  - `DER-122` (motivates_bridge): The merged module carries the unpromised cost and the exactly-N refutation at n = N = 2, and leaves the promised count for general n and N open.
  - `DER-101` (motivates_bridge): The class count under a promise is read through the information of a family on the range carried in the family-knowledge module.
- Why a node: The legacy count N(N-1)/2+(n-N)(N-1) under an at-most-N-classes promise is checked only for 1 <= N <= n <= 6 in a Python game model and has no Lean statement; Omega carries the unpromised cost and a refutation of the exactly-N reading at n = N = 2 only. The item is a precise open obligation with a stated carrier, so it gets a node (the exactly-N count for N < n is in the same legacy row and is included). Uncertain: whether the promise class needs the sealed evaluator of the legacy tree is not checked; the node uses the verdict-function evaluator of the merged module.
- Existing OWED nodes checked: OWE-07 and OWE-13 concern endogenous witness acquisition and multi-round rule acquisition on carriers Fin 3 and path graphs, not the worst-case probe count under a class-count promise, so neither is a duplicate.
- Evidence:
  - Legacy rows: AI-19 refutes exactly-N; AI-19c finite check of at-most-N on n <= 6; AI-19o general case OPEN, not in Lean (`19L57G1:research/actor_institution/CLAIMS.md:44`, `AI-19o`): "the "at most 'N'" count for every 'n', and the "exactly 'N'" count for every 'N < n'"
  - Legacy finite model computes the game value under at-most-N and exactly-N promises (`19L57G1:research/actor_institution/model.py:240`, `acquisition_values`): "Exact game values for 'n ≤ max_n': with no promise, with "at most N"
  - Omega defines promisedCount and refutes the exactly-N reading at n = N = 2 only (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean:551`, `promised_count_refuted`): "promisedCount 2 2 = 1 ∧"
  - Omega carries the unpromised worst-case cost (all actors on the range) (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean:491`, `acquisition_cost_exact`): "theorem acquisition_cost_exact (n : Nat) :"
  - Module states exact-N refutation beyond n = N = 2 is not carried (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean:56`, `promised_count_refuted`): "only 'n = N = 2' is decided here"
  - No at-most-N promise game in lean4: grep returned only an unrelated atMostOne in AdaptiveQueryBudget (`lean4/`, `atMost`): "none relevant"
  - PLAN.md records that AI-19 refutes only the exactly-N reading and at-most-N stays OPEN (`research/integration/legacy_2026-11-09/PLAN.md:239`, `AI-19`): "AI-19 refutes only the "exactly N" reading; "at most N" stays OPEN."

### OWE-20 `EXCHANGE-MATRIX-LINEAR-FOREST-REPHASING-CRITERION`

- Title: Two-occupant exchange matrix is diagonally sign-rephasable iff every component is a path or isolated vertex
- Candidate: P03-exchange-linear-forest
- Statement: OWED: For every finite simple graph G on sites, let M(G) be the two-occupant exchange matrix on the sorted basis {p < q} (minus the sum over edges of the hopping terms, with the ordered-occupancy sign), and call it diagonally sign-rephasable when some diagonal +-1 change of basis makes every nonzero off-diagonal entry -1. The owed statement is that M(G) is diagonally sign-rephasable if and only if every connected component of G is a path or an isolated vertex. Carried: the Z/2 gauge criterion on edge lists, a gauge exists iff every closed walk is even, under the supplied RootPaths admission (DER-155: gauge_iff_even_closed, gauge_of_even_closed, odd_closed_walk_no_gauge); the exchange matrix itself and its configuration graph are not defined in the Lean modules found, and the criterion was checked only on the 1,098 finite rows of the legacy census (n <= 5), which is not a statement for any larger graph. Source: 19L57G1@217130a research/exchange_coefficients/EXCHANGE_SIGN_INDEX.md (linear_forest). Admission: supplied root walks per configuration component (RootPaths of SignedGraphBalance) if the gauge criterion is used, and the diagonal +-1 rephasing class only; no claim for other transformation classes. Discharge: a core-only Lean theorem of the iff above for all finite graphs, connecting closed configuration walks to exchange parity, or a carried countermodel graph.
- Admission id: `exchange_linear_forest_admission`
- Extends:
  - `DER-155` (motivates_bridge): The signed-graph balance module carries the gauge-iff-even-closed-walk statement that a configuration-graph reading of the exchange matrix would use.
- Why a node: The legacy file states the linear-forest criterion as a conjecture checked on 1,098 finite rows (n <= 5) and says it is not a Lean theorem; grep for linear-forest, linearForest and rephas in lean4, scripts and docs found nothing. Omega has the general Z/2 gauge-iff-even-closed-walk statement, which is the natural tool, but no exchange matrix on two occupants. A node records it; the finite agreement must not be cited as a theorem.
- Existing OWED nodes checked: OWE-14 and OWE-15 are reciprocity and capacity-conservation admissions on two sectors and OWE-09 is a cochain weight ratio; none concerns sign rephasing of an exchange matrix, so none is a duplicate.
- Evidence:
  - Legacy states the criterion and calls it a conjecture, not a Lean theorem (`19L57G1:research/exchange_coefficients/EXCHANGE_SIGN_INDEX.md:86`, `linear_forest`): "rephasing exists exactly when every connected site component is a path or"
  - Legacy names the next step as formalizing the criterion (`19L57G1:research/exchange_coefficients/EXCHANGE_SIGN_INDEX.md:114`, `linear_forest`): "The next useful extension is to formalize the linear-forest criterion"
  - Rephasing class is diagonal +-1 only, basis is sorted two-occupant (`19L57G1:research/exchange_coefficients/EXCHANGE_SIGN_INDEX.md:39`, `M(G)`): "The allowed presentation change is only a diagonal basis rephasing by '+1'"
  - Omega carries the Z/2 gauge iff every closed walk is even, under the supplied RootPaths admission (`fm/lean/Math/WitnessedDifference/SignedGraphBalance.lean:310`, `gauge_iff_even_closed`): "theorem gauge_iff_even_closed (es : List Edge) (rt : Nat → Nat) (path : Nat → List Step)"
  - No linear-forest or rephasing statement found in Omega (`lean4/ scripts/ docs/`, `linear_forest`): "no match"
  - The unit map lists the item as open with admissions two occupants, sorted basis, diagonal +-1 only (`research/integration/legacy_2026-11-09/units/L57-research-06.map.json`, `L57-research-06/ec-linear-forest-conjecture`): "Conjecture: the two-occupant exchange matrix of G is diagonally"

### OWE-21 `RUNG-REGIME-DEMAND-DECISION-PROCEDURE`

- Title: Decision procedure for a stake demand at a rung regime over its finitely many well-formed contexts
- Candidate: P04-X1-demand-decision; also carries P15-genesis-continuation
- Statement: OWED: For every RungRegime r and every declared Stake S, a Boolean function demandDecide S r is owed with demandDecide S r = true if and only if HasDemand S r, built from an explicit enumeration of the well-formed contexts of r (form index below the form count, slot list of the form's arity with at least one hole, every filled slot an admitted datum) and a completeness argument for that list. The enumeration is finite because the form is bounded by the form list, the slot count by the arity and each slot by the data count. Carried: HasDemand, Demand, separable and collapsed as propositions with transport under isomorphism (DER-106: hasDemand_iso_of_uniform, collapsed_iff_not_separable) and demand locality and inertia (DER-136: demand_depends_only_on_label, demand_iff_apart_of_no_insts); the computed first index of WdpBatch10 reads only unary contexts. For the four-field Regime4 the enumeration and its completeness are carried (MinimalSeparation: allWfCtxs4, mem_allWfCtxs4_iff, collapsed4_iff_collapsed4Bool); the owed item is the same enumeration for RungRegime, whose contexts are read through derivableRung with rules. Such a decision also decides collapse on RungRegime (take the stake that is apart at one pair and free elsewhere). Source: 19L57G1@217130a research/second_index/STATUS.md (X-1) and research/second_index/lean/SecondIndex/Index.lean (first_demand_exists_when_a_demand_is_decidable). Admission: decidability of HasDemand S r is admitted as an instance argument or by excluded middle on HasDemand, so a use that needs HasDemand decided carries it as a hypothesis. Discharge: a core-only Lean definition of demandDecide with a theorem of the iff above for every S and r.
- Admission id: `demand_decidability_admission`
- Extends:
  - `DER-136` (motivates_bridge): The demand-inertia module states demands over well-formed contexts as propositions and carries no decision function for them.
  - `DER-106` (motivates_bridge): The regime isomorphism module carries transport of HasDemand under a uniform stake while leaving its decidability unstated.
- Why a node: Whether a regime carries a demand quantifies over well-formed contexts; the legacy source names a bounded enumeration with a completeness argument and leaves it unbuilt, and the merged modules state Demand and HasDemand as propositions with no decision function over full contexts (grep for Decidable (HasDemand found nothing in lean4). Y-4 (P06) is a smaller piece of this item, not a duplicate.
- Existing OWED nodes checked: OWE-07 and OWE-13 concern acquisition and multi-round rules on small carriers; none concerns decidability of a demand over contexts, so no duplicate.
- Evidence:
  - Legacy leftover X-1 describes the enumeration and its completeness, price one moderate rung (`19L57G1:research/second_index/STATUS.md:138`, `X-1`): "... it complete would discharge the hypothesis of ..."
  - Legacy theorem keeps existence conditional on decidability of HasDemand (`19L57G1:research/second_index/lean/SecondIndex/Index.lean:521`, `first_demand_exists_when_a_demand_is_decidable`): "THE HYPOTHESIS IS NOT DISCHARGED HERE."
  - Omega's HasDemand is an existential Prop over pairs (`fm/lean/WitnessedDifference/RungIso.lean:1044`, `HasDemand`): "def HasDemand (S : Stake) (r : RungRegime) : Prop :="
  - Separability is existential over well-formed contexts, wfCtx is decidable (`fm/lean/WitnessedDifference/RungIso.lean:242`, `separable`): "∃ c : RungCtx, wfCtx r c ∧"
  - Omega's computed first index uses the unary Boolean reading, not full contexts (`fm/lean/WitnessedDifference/WdpBatch10.lean:124`, `unarySeparatedBool`): "Whether a single unary context '⟨f, [none]⟩' separates 'i' and 'j' in regime 'r'."
  - No decision instance for HasDemand or Demand in lean4 (`lean4/`, `Decidable (HasDemand`): "no match"
  - Demand-inertia module lists its own limits without any decision procedure (`fm/lean/WitnessedDifference/StakeDemandInertia.lean:93`, `demand_iff_apart_of_no_insts`): "## Not carried, OPEN, OWED"

### OWE-22 `UNARY-BOOLEAN-SEPARATION-CONVERSE-ARITY-ONE`

- Title: Converse of the unary Boolean separation check for rung regimes whose forms all have arity one
- Candidate: P06-Y4; also carries P15-genesis-continuation
- Statement: OWED: For every well-formed RungRegime r in which every admitted form has arity one, and admitted data i < j < r.data, unarySeparatedBool r i j = true if and only if separable r i j, and the Boolean collapse reading (the negation of unarySeparatedBool) agrees with collapsed r i j. Carried: the soundness direction on well-formed regimes (DER-106: unarySeparated_separable), the equivalence collapsed iff not separable (collapsed_iff_not_separable), and a fixture that the converse fails when a form has arity two (unary_reading_differs: a well-formed binary-form regime separable at (0,1) with unarySeparatedBool false), so the arity-one hypothesis cannot be dropped. Source: 19L57G1@217130a research/second_iso/STATUS.md (Y-4) and research/second_iso/lean/SecondIso/Check.lean (collapsed_of_unary, a different statement: collapse from form-by-form agreement). Admission: none beyond the arity-one hypothesis and well-formedness; no statement is made for regimes with a form of arity two or more. Discharge: a core-only Lean theorem of the iff above for arity-one regimes (a context of such a regime has a single slot, which is the hole), after which the Boolean first-index computation agrees with the context reading there.
- Admission id: `unary_check_converse_admission`
- Extends:
  - `DER-106` (motivates_bridge): The regime isomorphism module carries soundness of the unary Boolean check and a fixture where its converse fails at arity two.
- Why a node: Y-4 is the converse of the Boolean unary checks for regimes whose forms all have arity one; Omega carries the soundness direction (unarySeparated_separable) and a fixture that the converse fails when a form has arity two, but not the arity-one converse. It is a smaller piece of the demand decision (P04-X1-demand-decision) and its discharge does not settle that item, so it stays a separate node. Uncertain: by the shape of wfCtx the arity-one converse looks short, but this was not checked in Lean.
- Existing OWED nodes checked: No OWE node concerns the Boolean readings of separation; none is a duplicate.
- Evidence:
  - Legacy Y-4: Boolean checks are sound, no converse carried; arity-one converse is within reach and a first piece of X-1 (`19L57G1:research/second_iso/STATUS.md:190`, `Y-4`): "a check"
  - Legacy carries the arity-one collapse lemma for the soundness side (`19L57G1:research/second_iso/lean/SecondIso/Check.lean:166`, `collapsed_of_unary`): "theorem collapsed_of_unary (r : Regime) (hu : ∀ a ∈ r.forms, a = 1)"
  - Omega carries soundness of the unary Boolean reading on well-formed regimes (`fm/lean/WitnessedDifference/RungIso.lean:1487`, `unarySeparated_separable`): "theorem unarySeparated_separable {r : RungRegime} (hwf : wf r) {i j : Nat}"
  - Omega's fixture: converse of that soundness fails on a well-formed regime with a binary form (`fm/lean/WitnessedDifference/RungIso.lean:1526`, `unary_reading_differs`): "the converse of 'unarySeparated_separable' fails"
  - grep for the legacy arity-one lemmas in lean4 and receipts found nothing (`lean4/ docs/`, `collapsed_of_unary`): "no match"

### OWE-23 `STAKE-RULES-E2-E5-E6-E7-E9-READINGS-ISO-INVARIANCE`

- Title: Readings of the stake rules E2, E5, E6, E7 and E9 and their invariance under regime isomorphism
- Candidate: P07-G3; also carries P15-genesis-continuation, W05-E6
- Statement: OWED: For each of the five rules E2, E5, E6, E7 and E9 of the stake menu (WdpBatch9 observables: profile emptiness for E2 and E7, profile size for E5, pair-orbit membership and profile size for E6 (the only rule with two observables), class count for E9), a reading (a pair of predicates on an admitted pair, as in GenesisIsoTransport) and a theorem that it is carried under every isomorphism Iso r s at admitted data, or a carried countermodel where it is not. Each reading is to be the one the source rule defines (the rule definitions of second_engine and second_stake at the pin), so a reading chosen for convenience does not discharge the item. Carried: the readings E1, E3, E4 and E8 with e1_carried, e3_carried, e4_carried and e8_carried and the cover statement readings_cover_orbit_cells (DER-135), which records that E6 has no reading there; the Python-side rectangle replay of the other rules is outside Lean. Source: 19L57G1@217130a research/second_engine/STATUS.md (G-3). Admission: the rule-to-reading table is a chosen pairing; profile size and class count would enter as supplied Nat-valued readouts, so no invariance of these five rules may be cited as derived before the discharge. Discharge: core-only Lean definitions of the five readings and the five carried-under-Iso theorems, with a finite cardinality in core Lean for profile size, or a carried countermodel for a rule.
- Admission id: `stake_rule_readings_admission`
- Extends:
  - `DER-135` (motivates_bridge): The genesis transport module carries readings for four of the nine rules and records the other five as having none.
- Why a node: The legacy item G-3 asks for the five stake rules E2, E5, E6, E7, E9 (reading profile emptiness, profile size or class count) in Lean with isomorphism invariance; the merged module has readings for E1, E3, E4, E8 only and says the other five have none. Uncertain: E9 reads the class count, which may need the class-count decision procedure (P11-class-count-decision-procedure) first.
- Existing OWED nodes checked: OWE-07 and OWE-13 do not concern stake-rule readings; no OWE node is a duplicate.
- Evidence:
  - Legacy G-3 lists the five rules, says E6's invariance stays OPEN, price moderate (`19L57G1:research/second_engine/STATUS.md:243`, `G-3`): "the other five rules in Lean."
  - Omega: the five rules that read profile emptiness, size or class count have no reading (`fm/lean/WitnessedDifference/GenesisIsoTransport.lean:106`, `readings_cover_orbit_cells`): "the five rules"
  - Omega: E6 stays OPEN, no reading and no result (`fm/lean/WitnessedDifference/GenesisIsoTransport.lean:95`, `readings_cover_orbit_cells`): "'E6' stays OPEN: it has no"
  - Omega's declared observable table for the nine rules (`fm/lean/WitnessedDifference/WdpBatch9.lean:308`, `primaryObservable`): "| .E9 => .classCount"
  - Omega carries E1, E3, E4, E8 readings with invariance (`fm/lean/WitnessedDifference/GenesisIsoTransport.lean:32`, `e3_carried`): "'e1_carried', 'e3_carried', 'e4_carried', 'e8_carried'"

### OWE-24 `ENGINE-CLASS-SIMULATION-MORPHISM-INITIAL-MEMBER`

- Title: Behavioural simulation between engine declarations and whether the 144-member class has an initial member
- Candidate: P08-G5; also carries P15-genesis-continuation
- Statement: OWED: For the class allEngines of 144 engine declarations (108 seed-literal), a definition of a behavioural simulation of one engine by another, required to be defined through the runs of the two engine declarations and not through inclusion of declared capabilities, and a decision whether some member is initial under it, meaning every member admits a simulation from it, uniquely or in the stated sense. Task: compare engines; comparison class: allEngines; the measure is the existence of an initial member under the chosen morphism, not a cost. Carried in DER-74: no declaration is included in its opposite-measure partner (engine_not_subset_opposite_measure, with the census c1_engine_class_144_and_no_initial), which the module reads as no initial member under inclusion in a class that holds both measures; the engine declaration has no run semantics in that module. The run semantics is part of what is owed, and its dependence on the responder of the legacy tree is to be stated with it. Source: 19L57G1@217130a research/second_engine/STATUS.md (G-5, and the morphism policy). Admission: a chosen simulation relation and a supplied run semantics for engines, which are not derived; until then no statement about initial members under simulation may be cited. Discharge: a core-only Lean definition of the simulation order on EngineDecl with run semantics, and a decided theorem that the class has or lacks an initial member under it.
- Admission id: `engine_simulation_morphism_admission`
- Extends:
  - `DER-74` (motivates_bridge): The engine class census carries the inclusion order with no initial member and leaves another reading of morphism open.
- Why a node: The legacy item G-5 asks for a behavioural simulation of one engine by another as a second reading of morphism, under which an initial member might exist; Omega carries only the inclusion-of-declarations order, under which no member is initial. A simulation order needs run semantics for engines, which EngineDecl (four declaration fields) does not carry in the modules read, so the node records both the definition and the existence question.
- Existing OWED nodes checked: OWE-13 (multi-round rule acquisition) and OWE-07 do not concern engine morphisms; no OWE node is a duplicate. The wave-3 item on simulation cycles in a monotone host is a different object.
- Evidence:
  - Legacy G-5 and the stated price (`19L57G1:research/second_engine/STATUS.md:249`, `G-5`): "A behavioural simulation of one"
  - Legacy morphisms are inclusions of declarations only (`19L57G1:research/second_engine/STATUS.md:58`, `G-5`): "*Morphisms.* Inclusions of declarations, and nothing else."
  - Omega: no member is initial under declaration inclusion (`fm/lean/WitnessedDifference/WdpBatch12.lean:123`, `engine_not_subset_opposite_measure`): "engineDeclSubsetBool e { e with measure := !e.measure } = false"
  - Omega's EngineDecl has four declaration fields and no run semantics (`fm/lean/WitnessedDifference/WdpBatch12.lean:40`, `EngineDecl`): "structure EngineDecl where"
  - Class of 144 members with the no-initial conjunct carried (`fm/lean/WitnessedDifference/WdpBatch12.lean:144`, `c1_engine_class_144_and_no_initial`): "allEngines.length = 144"
  - The word simulation occurs in lean4 only in the unrelated monotone-host module (grep file list) (`fm/lean/Math/WitnessedDifference/SimulationCycleCollapse.lean`, `Simulat`): "one file"

### OWE-25 `RULE-LABEL-MAP-CAPABILITY-FINER-COUNT`

- Title: Label-map capability separating stake rules that read one observable (finer capability count)
- Candidate: P09-G6; also carries P15-genesis-continuation
- Statement: OWED: On the stake-menu rules of WdpBatch9 (StakeMenuRule), a capability list per rule that adds one capability for the label map (which of the two verdicts a rule attaches to its observable), so that two rules reading the same observable with opposite label maps, E3 and E4, receive different lists, while the observable-only count gives them equal lists. Already carried: GenesisIsoTransport (DER-135) states that E3 and E4 give different demand verdicts at a collapsed pair of one orbit (e3_e4_differ_on_collapsed_orbit), and e3_quiet_at_genL with e4_demands_at_genL state it at the genesis regime of two data (minima_differ_at_genL states E4 against E1); WdpBatch9 states that E2 and E7 also share one observable; WdpBatch12 (DER-74) counts observables only. Source: 19L57G1@217130a research/second_engine/STATUS.md item G-6 and Census.lean same_caps_e3_e4. Admission: a chosen declaration of the capability list per rule (a definition, not a derivation); any count or minimum over engines built from it must state its task, comparison class and cost measure. Discharge: a core-only Lean definition of the refined list whose label-map entry is computed from the rule's reading and not assigned rule by rule, with a theorem that E3 and E4 receive different lists (and E2 and E7 once readings for them exist), and a Lean statement of the least refined count over allEngines (task: declare an engine; comparison class: the 144 members; cost measure: the refined capability count).
- Admission id: `rule_label_map_capability_admission`
- Extends:
  - `DER-135` (motivates_bridge): The module states that E3 and E4 differ in demand verdicts while giving them one observable, which a finer capability count would have to separate.
  - `DER-74` (motivates_bridge): The engine declaration module counts observables per rule and so gives E3 and E4 equal counts.
- Why a node: G-6 is the source's finer capability count: a label-map capability so that rules reading one observable (E3 and E4) declare different capability lists. The source says its price is small and that it changes the minima, so it is a declaration plus a statement about engine minima.
- Existing OWED nodes checked: OWE-07 and OWE-13 concern acquisition, invocation and repair persistence, not capability declarations; not duplicates.
- Evidence:
  - Source names G-6 as a finer count with a label-map capability (`19L57G1:research/second_engine/STATUS.md:252`): "G-6, a finer count. A capability for the label map of a rule"
  - Source states members reading E-three and E-four declare identical capability lists (`19L57G1:research/second_engine/lean/SecondEngine/Census.lean:149`, `same_caps_e3_e4`): "(Decl.mk .e3 m v g w).caps = (Decl.mk .e4 m v g w).caps"
  - Omega carries that E3 and E4 give different demand verdicts on a collapsed one-orbit pair, so the difference is stated but not as a capability (`fm/lean/WitnessedDifference/GenesisIsoTransport.lean:296`, `e3_e4_differ_on_collapsed_orbit`): "ReadDemand E4 r i j /\ Not ReadDemand E3 r i j"
  - Omega's rule table gives E3 and E4 the same observable (pair-orbit membership) (`fm/lean/WitnessedDifference/GenesisIsoTransport.lean:42`, `ruleReading_observables`): "pair-orbit membership for 'E3' and 'E4'"
  - Omega counts observables per rule, not label maps (`fm/lean/WitnessedDifference/WdpBatch12.lean:54`, `ruleObsCount`): "def ruleObsCount (r : StakeMenuRule) : Nat := (ruleObservables r).length"

### OWE-26 `FEEDBACK-RECORD-CARRYING-CRITERION-SUFFICIENCY`

- Title: Sufficiency of the carrying criterion for reachability between feedback record states
- Candidate: P10-carrying-criterion-sufficiency
- Statement: OWED: For states g and h of FeedbackRecordCost.RSt, both well formed, if g has no terms or some map f from the terms of g to the terms of h sends, onto every pair of h, at most that pair's mass (assertions plus recorded pairs, counted after f), then there is k with Reach16 g h k. Already carried: that the total mass never falls along a run (reach16_mass_le, DER-144), which follows from necessity of the criterion and is not that necessity (reach implies a carrying map, and the diagonal-mass inequality of the source, are not carried), the case of g empty (reach16_by_additions, result16_iff, DER-144) and the one-way and cycle fixtures of DER-145; reach16_admit_all is listed there as not carried. Source: H3V7N5QF@e38945d paper/sixteenth/claim_ledger.md row O3 and paper/sixteenth/paper.md section 13; the criterion agrees with a 7-round bounded search on 27,889 ordered pairs of the 167 results within 3 terms and 5 rounds, which is a finite check and not a statement for all states. Admission: the record is a list of pairs counted by occurrence and admission is typed as an assertion addition with a recorded pair; if the criterion is used before discharge it enters as a hypothesis on the pair (g, h). Discharge: a core-only Lean theorem of the shape above whose proof routes through identifications along f, added terms, removal of every assertion, direct addition of the missing mass and admission of the wanted multiplicities, or a carried countermodel of the criterion.
- Admission id: `carrying_criterion_sufficiency_admission`
- Extends:
  - `DER-145` (motivates_bridge): The reachability module carries one-way fixtures and the empty-source case but not reachability between two arbitrary states.
  - `DER-144` (motivates_bridge): The cost module carries the mass monotonicity that gives necessity only.
- Why a node: Open item O3 of the sixteenth ledger: sufficiency of the carrying criterion is computed (27,889 ordered pairs, 7-round search bound) and only necessity through the mass is in Lean. Omega carries the mass monotonicity, the empty-source case and one-way fixtures, and states reach16_admit_all as not carried. No existing OWE node covers it.
- Existing OWED nodes checked: OWE-07 and OWE-13 (acquisition, radius threshold) and OWE-14 to OWE-17 (admission bridges) do not mention reachability of record states; not duplicates.
- Evidence:
  - Source records O3 as open: sufficiency in Lean, computed on 27 889 pairs, necessity via mass (`H3V7N5QF:paper/sixteenth/claim_ledger.md:101`): "The sufficiency half of the carrying criterion in Lean"
  - Source section 13 states O3 and that necessity is through the mass, not through the map (`H3V7N5QF:paper/sixteenth/paper.md:461`): "O3. The sufficiency half of the carrying criterion in Lean"
  - Omega carries mass monotonicity along runs (`fm/lean/WitnessedDifference/FeedbackRecordCost.lean:745`, `reach16_mass_le`): "s.mass <= t.mass"
  - Omega carries reachability from the empty state for well formed targets (`fm/lean/WitnessedDifference/FeedbackRecordCost.lean:418`, `result16_iff`): "(exists k, Reach16 empty16 g k) <-> g.WF"
  - Omega's reachability module lists reach16_admit_all as not carried (`fm/lean/WitnessedDifference/FeedbackRecordReach.lean:71`, `reach16_admit_all`): "'reach16_admit_all' (admitting every leftover reaches an empty-record state)"

### OWE-27 `RUNG-REGIME-CLASS-COUNT-REPRESENTATIVE-LIST-LENGTH`

- Title: Class count of a rung regime as a number: equal length of any two representative lists
- Candidate: P11-class-count-decision-procedure
- Statement: OWED: For every RungRegime r and any two lists l and l' with Reps r l and Reps r l', l.length = l'.length, so that the class count of r is a number. The decision of collapse on RungRegime is the item of the demand-decision node (RUNG-REGIME-DEMAND-DECISION-PROCEDURE) and is not restated here; this item may be reached through that decision or through a counting argument that does not decide collapse (symmetry and transitivity of collapse with a pigeonhole count; transitivity of collapse is not carried on RungRegime). Already carried: Reps and reps_iso (DER-137), which carries a representative list along Iso with its length, and separable_iso and collapsed_iso (DER-106); TwoNessFloor states that no equal-length statement is made for two representative lists of one regime. Source: 19L57G1@217130a research/second_profile/CLAIM_LEDGER.md row PRF-9 and STATUS.md item T-1, which names both routes; the rectangle count is a finite computation and is not a statement for all regimes. Admission: excluded middle on collapsed (which quantifies over every context) to compare two representative lists, or a supplied decision of collapse as a hypothesis. Discharge: a core-only Lean theorem that Reps r l and Reps r l' give l.length = l'.length for all r, l, l', or a carried regime with two representative lists of different lengths.
- Admission id: `class_count_representative_length_admission`
- Extends:
  - `DER-137` (motivates_bridge): The module carries representative lists along Iso and records that equal length of two lists of one regime is not shown.
  - `DER-106` (motivates_bridge): The module defines collapse over every well formed context and carries it along Iso without a decision procedure.
- Why a node: Located: unit L57-research-20 result class-count-open, source second_profile CLAIM_LEDGER row PRF-9 and STATUS item T-1 (class count as a number in Lean), which waits on a decision for collapse (rung-three X-1) and is priced 'small after X-1'. Omega has Reps and reps_iso but states that no two representative lists are shown to have one length.
- Existing OWED nodes checked: OWE-07 and OWE-13 are about acquisition and repair persistence; OWE-14 to OWE-17 are admission bridges; none concerns counting observational classes; not duplicates.
- Integration note: The first draft also owed a decision of collapse; the review showed that is the same discharge as the demand-decision node, so this node keeps only the equal-length statement.
- Evidence:
  - Source row: class count as a number is not carried as a theorem, no decision procedure for collapse (`19L57G1:research/second_profile/CLAIM_LEDGER.md:88`): "PRF-9 | Whether any two representative lists of one regime have one length"
  - Source item T-1 needs a decision for collapse or a counting argument, price small after X-1 (`19L57G1:research/second_profile/STATUS.md:193`): "T-1, the class count as a number in Lean"
  - Omega states the gap in its module docstring (`fm/lean/WitnessedDifference/TwoNessFloor.lean:105`): "no two representative lists of one regime are shown to have the same length"
  - Omega defines representative lists and carries their image along Iso with equal length (`fm/lean/WitnessedDifference/TwoNessFloor.lean:401`, `reps_iso`): "(l.map sigma.dmap).length = l.length"
  - Omega's collapse quantifies over all well formed contexts of a regime (`fm/lean/WitnessedDifference/RungIso.lean:247`, `collapsed`): "forall c, wfCtx r c -> (derivableRung r (plugCtx c d) <-> ...)"
  - Search: grep for collapsedDec, Decidable (collapsed, decideCollapse in lean4/ found only the Regime4 instances at MinimalSeparation.lean:957, none on RungRegime (`fm/lean/Studies/MinimalSeparation.lean:957`): "instance (r : Regime4) (d d' : Nat) : Decidable (collapsed4 r d d')"

### OWE-28 `NATURAL-SECTION-HOLONOMY-WITHOUT-ROOT-CHOICE`

- Title: Holonomy Criterion for Natural Sections Without the Constant-Roots Hypothesis (Choice-Priced)
- Candidate: W01-hroot-free-holonomy
- Statement: OWED: For every heterogeneous family D and every forest T on D (no hypothesis that roots are constant along arrows), a natural section of D exists exactly when some assignment of admissible pairs at the roots is fixed by every closed walk at its root. DER-132 carries this equivalence only under the extra hypothesis hroot (section_iff_loops_fixed), together with the generator criterion section_iff_generators and the one-object recovery through the trivial forest, and states that hroot is sufficient and not shown necessary. The module docstring of NaturalSectionHolonomy says the statement without hroot holds classically by selecting a base root in each walk-component; no Lean theorem of the repository states this, and no core-only derivation of it is carried. Nothing is claimed here about whether a choice-free derivation exists. Source: 19L57G1@217130a:research/natural_sections/lean/NaturalSections.lean (holonomy form with hroot) and research/natural_sections/STATUS.md; WAVE3_REPORT.md section 3 and the Not carried or open line of NaturalSectionHolonomy. Admission: a choice of one base root per walk-component of the forest (Classical.choice), used if the criterion is applied without hroot before a core-only derivation exists. Discharge: a core-only Lean theorem of the shape (exists sigma, HIsNatural D sigma) iff (exists p, forall a, LoopFixed D (T.root a) (p (T.root a))) for every Forest T with no hroot argument.
- Admission id: `holonomy_root_choice_admission`
- Extends:
  - `DER-132` (motivates_bridge): The holonomy criterion section_iff_loops_fixed carries a constant-roots hypothesis and leaves the statement without it uncarried.
- Why a node: section_iff_loops_fixed is carried only under hroot (roots constant along arrows), which the module keeps so that the derivation uses no choice. The report and the docstring both say the statement without hroot holds classically via a base root per component and is not carried; the item to record is the choice-free (or explicitly choice-priced) form, not the classical statement itself. Checked: the classical statement is not carried, so the record does not claim it.
- Existing OWED nodes checked: OWE-08 (endogenous sheet-flip holonomy forcing and ten-stick carrier selection) is about forcing a flip from the dynamics and selecting a carrier beyond n = 3, not about whether the holonomy criterion needs a root hypothesis, so it is not a duplicate. OWE-01 (host substrate) is the general constructive-host admission and does not name this criterion. OWE-05, OWE-06, OWE-07, OWE-09, OWE-10, OWE-12 to OWE-17 concern other carriers and bridges, none about the criterion of a forest family.
- Evidence:
  - Docstring: hroot is sufficient and kept for choice-freeness; the hroot-free form is not carried, it would use Classical.choice (`fm/lean/Math/WitnessedDifference/NaturalSectionHolonomy.lean:63`, `section_iff_loops_fixed`): "the statement without it holds classically (by choosing a base root per component) and is not carried here"
  - The carried theorem has hroot as a hypothesis and concludes the loop-fixed form (`fm/lean/Math/WitnessedDifference/NaturalSectionHolonomy.lean:254`, `section_iff_loops_fixed`): "(hroot : ∀ {i j : D.Obj}, D.Hom i j → T.root i = T.root j)"
  - OPEN list of the module names the hroot-free criterion (`fm/lean/Math/WitnessedDifference/NaturalSectionHolonomy.lean:84`, `section_iff_loops_fixed`): "the holonomy criterion without 'hroot' (holds classically)"
  - Legacy states hroot as one base per component, needed only for the holonomy form (`19L57G1:research/natural_sections/STATUS.md:92`): "hroot : Hom a b → root a = root b"
  - Legacy theorem with hroot (`19L57G1:research/natural_sections/lean/NaturalSections.lean:346`): "(hroot : ∀ {a b : D.Obj}, D.Hom a b → T.root a = T.root b)"
  -  (`research/integration/legacy_2026-11-09/WAVE3_REPORT.md:492`): "true classically via a base root per component; uses Classical.choice, so not carried"

### OWE-29 `FAMILY-EMBEDDING-HETEROGENEOUS-CROSSING-CARRIERS`

- Title: Natural Sections Across Arrows Between Objects of Different Carrier Types (Heterogeneous Crossing)
- Candidate: W02-heterogeneous-crossing-carriers
- Statement: OWED: Exhibit and decide natural-section existence for an HFamily with two distinct carrier types and an inhabited arrow between them. DER-130 and DER-132 declare HFamily with a carrier per object and state walk transport, the generator criterion and re-presentation invariance over an arbitrary HFamily (section_iff_generators, section_iff_represent), so those statements already range over families with differing carriers; DER-131 carries the embedding of a flat family into a heterogeneous one with natural-section existence preserved both ways (natural_section_iff_embed). No carried instance has an inhabited arrow between objects of different carrier types, and the note of FamilyEmbedding on crossing carriers is not discharged. Source: 19L57G1@217130a research/family_embedding/STATUS.md and research/natural_sections/STATUS.md (which says the crossing-carrier case is covered as far as HFamily reaches). Admission: a supplied PresIso (explicit two-sided bijection of carriers and readouts) for each crossing arrow, as for the one-carrier fixtures. Discharge: a core-only Lean fixture for an HFamily with two carrier types and an inhabited Hom cell whose natural-section existence is decided, or a core-only statement relating the embedding of DER-131 to such families.
- Admission id: `heterogeneous_crossing_carrier_admission`
- Extends:
  - `DER-131` (motivates_bridge): The embedding results use one carrier for every object and state nothing for an instance with two carrier types.
  - `DER-132` (motivates_bridge): The walk transport and generator results range over every HFamily but no instance with two carrier types is exhibited.
- Why a node: The FamilyEmbedding docstring states the embedding with heterogeneous crossing carriers is untouched and both fixtures use one carrier. Checked a lead belief: HFamily and the walk and holonomy theory of NaturalSectionHolonomy already let the carrier vary with the object, so what is open is narrower than the general theory: no carried family has an inhabited arrow between objects of different carrier types, and the flat Family cannot express one.
- Existing OWED nodes checked: OWE-08 concerns holonomy forcing from dynamics and carrier selection, not arrows between different carrier types of a presentation family; not a duplicate. OWE-10 (profile preorder, closure, continuum) and OWE-16 (quadratic-surd action) are about other carriers. No other OWE names heterogeneous crossing carriers.
- Evidence:
  - Docstring marks the embedding with heterogeneous crossing carriers OPEN, both fixtures one carrier (`fm/lean/Math/WitnessedDifference/FamilyEmbedding.lean:48`, `natural_section_iff_embed`): "OPEN: embedding with heterogeneous crossing carriers (the sealed module's heterogeneous section) is untouched; both fixtures use one carrier."
  - HFamily lets carrier and readout type vary with the object; PresIso has car : Bij X X' between possibly different carriers (`fm/lean/FamilyClosureNaturality.lean:200`, `HFamily`): "car : Obj → Type"
  - The flat Family has one carrier X; so the embedding of a flat family is a one-carrier family (`fm/lean/FamilyClosureNaturality.lean:182`, `Family`): "structure Family (X R : Type) where"
  - Walk transport theory is stated over HFamily, so general carriers are in scope of the theorems but not of any fixture (`fm/lean/Math/WitnessedDifference/NaturalSectionHolonomy.lean:104`, `transport_append`): "variable {D : HFamily}"
  - Fixture carriers of the holonomy module are Bool, Fin 3, Fin 4 within one family each (same carrier at every object) (`fm/lean/Math/WitnessedDifference/NaturalSectionHolonomy.lean:566`, `squareFlip_no_natural_section`): "Same six objects, same carrier, same flip rule; only the site adjacency differs"
  - Legacy: heterogeneous crossing-carrier open cell of the sealed module is untouched (`19L57G1:research/family_embedding/STATUS.md:87`): "The heterogeneous crossing-carrier OPEN of PresentationNaturality §14 is untouched: both fixtures use one carrier."
  - Legacy later work says carriers varying by object are covered as far as HFamily reaches (`19L57G1:research/natural_sections/STATUS.md:125`): "arrows crossing objects with different carriers -- are now covered by these theorems as far as 'HFamily' reaches"

### OWE-30 `FAMILY-CLOSURE-PRESISO-RECORD-EQUALITY-LAWS`

- Title: Record-level laws on presentation isomorphisms: equality of PresIso records for refl, symm and trans
- Candidate: W03a-CF18-presiso-record-laws
- Statement: OWED: Equality of PresIso records for the operations refl, symm and trans (associativity of trans, refl as a unit on both sides, symm as an inverse), as equalities of the structures and not only of the transported pair map. DER-130 carries the laws on mapPair (mapPair_refl, mapPair_trans, mapPair_comp, mapPair_inv) and says no theorem there states that two PresIso records are equal. Source: 19L57G1@217130a research/closed_family/CLAIM_LEDGER.md (row CF-18, one of its four parts) and STATUS.md; the OPEN paragraph of the FamilyClosureNaturality module. Admission: the reading that the operation laws hold on the transported pair map only (the declared reading of the legacy ledger item CF-17), used as is until record equality is stated. Discharge: core-only Lean theorems of the record equalities, or a carried pair of PresIso records with equal pair maps that are not equal as records.
- Admission id: `presentation_record_equality_admission`
- Extends:
  - `DER-130` (motivates_bridge): The closure laws are carried on the transported pair map and equality of the isomorphism records is listed as open.
- Why a node: The legacy ledger item CF-18 has four parts and the module lists all four as OPEN. Only laws on the transported pair map (mapPair) are carried, and the module says no theorem states equality of PresIso records. Not settled here.
- Existing OWED nodes checked: OWE-08, OWE-10 and OWE-16 concern holonomy forcing, closure of profile preorders and a surd action respectively, not equality of presentation-isomorphism records or closure of families with relations; none is a duplicate.
- Integration note: One of four nodes split from one grouped draft at review: the review found that the four parts of CF-18 need four discharges.
- Evidence:
  - Docstring: laws are on mapPair only, no theorem says two PresIso records are equal (`fm/lean/FamilyClosureNaturality.lean:42`, `mapPair_comp`): "The laws are on 'mapPair' only, not on equality of 'PresIso' records"
  - OPEN list names the four parts of CF-18 (`fm/lean/FamilyClosureNaturality.lean:56`, `closure`): "OPEN, not carried (CF-18): record-level laws on 'PresIso' (equality of records), families with relations among arrows, closure of a heterogeneous 'HFamily'"
  - Legacy ledger entry CF-18 (`19L57G1:research/closed_family/CLAIM_LEDGER.md:26`): "CF-18 | OPEN | Record-level laws; families with declared relations among their arrows; the heterogeneous case"
  - Legacy CF-17 declares the laws at the transported bundle map, not records (`19L57G1:research/closed_family/CLAIM_LEDGER.md:25`): "They are not equalities of 'PresIso' records."

### OWE-31 `FAMILY-CLOSURE-WITH-RELATIONS-AMONG-ARROWS`

- Title: Closure and naturality for a declared family with relations among its arrows
- Candidate: W03b-CF18-relations-among-arrows
- Statement: OWED: A definition of a declared family with relations among its arrows (two words of arrows declared equal), its closure, and the statement that naturality for the family is equivalent to naturality for its closure. DER-130 carries the closure of a family with free arrows (closureInv, closureComp with mapPair_closureInv and mapPair_closureComp) and the equivalence of naturality for a family and its closure; relations among arrows are not declared there. Source: 19L57G1@217130a research/closed_family/CLAIM_LEDGER.md (row CF-18, one of its four parts) and STATUS.md; the OPEN paragraph of the FamilyClosureNaturality module. Admission: arrows of a declared family are taken as free generators; a relation among arrows enters as a supplied equation where one is used. Discharge: a core-only Lean definition of families with relations and the naturality equivalence for their closure, or a carried family with relations for which the equivalence fails.
- Admission id: `family_arrow_relations_admission`
- Extends:
  - `DER-130` (motivates_bridge): The closure is carried for families with free arrows and relations among arrows are listed as open.
- Why a node: The legacy ledger item CF-18 has four parts and the module lists all four as OPEN. Only laws on the transported pair map (mapPair) are carried, and the module says no theorem states equality of PresIso records. Not settled here.
- Existing OWED nodes checked: OWE-08, OWE-10 and OWE-16 concern holonomy forcing, closure of profile preorders and a surd action respectively, not equality of presentation-isomorphism records or closure of families with relations; none is a duplicate.
- Integration note: One of four nodes split from one grouped draft at review: the review found that the four parts of CF-18 need four discharges.
- Evidence:
  - Docstring: laws are on mapPair only, no theorem says two PresIso records are equal (`fm/lean/FamilyClosureNaturality.lean:42`, `mapPair_comp`): "The laws are on 'mapPair' only, not on equality of 'PresIso' records"
  - OPEN list names the four parts of CF-18 (`fm/lean/FamilyClosureNaturality.lean:56`, `closure`): "OPEN, not carried (CF-18): record-level laws on 'PresIso' (equality of records), families with relations among arrows, closure of a heterogeneous 'HFamily'"
  - Legacy ledger entry CF-18 (`19L57G1:research/closed_family/CLAIM_LEDGER.md:26`): "CF-18 | OPEN | Record-level laws; families with declared relations among their arrows; the heterogeneous case"
  - Legacy CF-17 declares the laws at the transported bundle map, not records (`19L57G1:research/closed_family/CLAIM_LEDGER.md:25`): "They are not equalities of 'PresIso' records."

### OWE-32 `FAMILY-CLOSURE-OF-A-HETEROGENEOUS-FAMILY`

- Title: Closure of a heterogeneous family and its naturality equivalence
- Candidate: W03c-CF18-closure-of-hfamily
- Statement: OWED: A definition of the closure of a heterogeneous HFamily (carrier per object) under inverses and composites of its arrows, and the statement that HIsNatural for the family is equivalent to HIsNatural for its closure. DER-130 declares HFamily, HSec and HIsNatural and states nothing about them; it carries the closure and the naturality equivalence for the flat Family only. DER-131 and DER-132 use the declared HFamily and never close it. Source: 19L57G1@217130a research/closed_family/CLAIM_LEDGER.md (row CF-18, one of its four parts) and STATUS.md; the OPEN paragraph of the FamilyClosureNaturality module. Admission: closure is taken on flat families only; a closed heterogeneous family is a supplied datum where one is used. Discharge: a core-only Lean definition of the closure of an HFamily with the naturality equivalence, or a carried HFamily for which it fails.
- Admission id: `heterogeneous_family_closure_admission`
- Extends:
  - `DER-130` (motivates_bridge): The heterogeneous family is declared there and its closure is listed as open.
- Why a node: The legacy ledger item CF-18 has four parts and the module lists all four as OPEN. Only laws on the transported pair map (mapPair) are carried, and the module says no theorem states equality of PresIso records. Not settled here.
- Existing OWED nodes checked: OWE-08, OWE-10 and OWE-16 concern holonomy forcing, closure of profile preorders and a surd action respectively, not equality of presentation-isomorphism records or closure of families with relations; none is a duplicate.
- Integration note: One of four nodes split from one grouped draft at review: the review found that the four parts of CF-18 need four discharges.
- Evidence:
  - Docstring: laws are on mapPair only, no theorem says two PresIso records are equal (`fm/lean/FamilyClosureNaturality.lean:42`, `mapPair_comp`): "The laws are on 'mapPair' only, not on equality of 'PresIso' records"
  - OPEN list names the four parts of CF-18 (`fm/lean/FamilyClosureNaturality.lean:56`, `closure`): "OPEN, not carried (CF-18): record-level laws on 'PresIso' (equality of records), families with relations among arrows, closure of a heterogeneous 'HFamily'"
  - Legacy ledger entry CF-18 (`19L57G1:research/closed_family/CLAIM_LEDGER.md:26`): "CF-18 | OPEN | Record-level laws; families with declared relations among their arrows; the heterogeneous case"
  - Legacy CF-17 declares the laws at the transported bundle map, not records (`19L57G1:research/closed_family/CLAIM_LEDGER.md:25`): "They are not equalities of 'PresIso' records."

### OWE-33 `FAMILY-CLOSURE-FIXED-POINT-OBSTRUCTION-WITNESS-INVARIANCE`

- Title: Invariance of the fixed-point obstruction witness data under closing a family
- Candidate: W03d-CF18-obstruction-witness-invariance
- Statement: OWED: A statement of whether the witness data of the fixed-point obstruction of a declared family is invariant under closing the family, as the legacy item asks for its pinned obstruction. DER-130 carries that closing does not manufacture a section (negFam_closure_no_natural beside negFam_no_natural) and the equivalence of naturality for a family and its closure; it states nothing about the witness data. Source: 19L57G1@217130a research/closed_family/CLAIM_LEDGER.md (row CF-18, one of its four parts) and STATUS.md; the OPEN paragraph of the FamilyClosureNaturality module. Admission: the obstruction witness is read on the declared family, before closing. Discharge: a core-only Lean theorem relating the obstruction witness of a family to that of its closure, or a carried family whose witness data differs after closing.
- Admission id: `obstruction_witness_under_closure_admission`
- Extends:
  - `DER-130` (motivates_bridge): Closing is carried as not manufacturing a section and the fate of the obstruction witness data is listed as open.
- Why a node: The legacy ledger item CF-18 has four parts and the module lists all four as OPEN. Only laws on the transported pair map (mapPair) are carried, and the module says no theorem states equality of PresIso records. Not settled here.
- Existing OWED nodes checked: OWE-08, OWE-10 and OWE-16 concern holonomy forcing, closure of profile preorders and a surd action respectively, not equality of presentation-isomorphism records or closure of families with relations; none is a duplicate.
- Integration note: One of four nodes split from one grouped draft at review: the review found that the four parts of CF-18 need four discharges.
- Evidence:
  - Docstring: laws are on mapPair only, no theorem says two PresIso records are equal (`fm/lean/FamilyClosureNaturality.lean:42`, `mapPair_comp`): "The laws are on 'mapPair' only, not on equality of 'PresIso' records"
  - OPEN list names the four parts of CF-18 (`fm/lean/FamilyClosureNaturality.lean:56`, `closure`): "OPEN, not carried (CF-18): record-level laws on 'PresIso' (equality of records), families with relations among arrows, closure of a heterogeneous 'HFamily'"
  - Legacy ledger entry CF-18 (`19L57G1:research/closed_family/CLAIM_LEDGER.md:26`): "CF-18 | OPEN | Record-level laws; families with declared relations among their arrows; the heterogeneous case"
  - Legacy CF-17 declares the laws at the transported bundle map, not records (`19L57G1:research/closed_family/CLAIM_LEDGER.md:25`): "They are not equalities of 'PresIso' records."

### OWE-34 `TRANSLATION-EVENT-LIST-SELECTION-RULE`

- Title: Selection Rule or Canonicity for the Target Event Lists of a Commuting Translation Between Step Systems
- Candidate: W06-NB15-NB17
- Statement: OWED: For a source step system and a target step system, a rule that produces from the source the target event list of each source event (the field tr of a commuting translation with encoding enc, so that the square commutes), or a statement that no such rule exists, and a statement of whether the resulting translation is determined up to a stated relation. DER-127 carries the translation as supplied data (Sim: enc, tr, comm) and derives that it lifts runs and reachability (run_trHist, lift_reach), sends a source cycle to equal cores (lift_cycle_core) and gives acyclicity from an injective core (acyclic_of_core_injective); nothing in the carried statements chooses tr. The legacy claims table lists the selection and canonicity question as open with no result. Source: 19L57G1@217130a:research/native_bridge/CLAIMS.md (event selection); WAVE3_REPORT.md section 8 (SimulationCycleCollapse). Admission: the target event lists of the translation are supplied by the author of the translation. Discharge: a core-only Lean construction of tr from a described class of source systems with the commuting square, or a carried countermodel where two translations with the same encoding differ on a target observation that factors through the core, stated with its comparison class.
- Admission id: `translation_event_list_selection_admission`
- Extends:
  - `DER-127` (motivates_bridge): The commuting translation carries runs and cycles but takes its target event lists as supplied data.
- Why a node: Split into two dispositions. NB-15 (no rule selects a translation's target event lists from a source system, none shown canonical) is a node: the Sim structure in SimulationCycleCollapse takes the translation as supplied data and Omega carries no selection rule. NB-17 is handled in the record W06b-NB17 (drop). This record covers NB-15 only. Checked: OWE-12 is cited by the module docstring as the item that the translation lists are supplied, but the DAG text of OWE-12 (bridge between WDP-CH01-D03 prose and legacy Represented/Horizon) does not mention translation lists, so it is not the node for NB-15 and the docstring link looks loose.
- Existing OWED nodes checked: OWE-12 is cited by the module but its DAG statement concerns the represented-world and horizon bridge, not selection of translation event lists; not a duplicate. OWE-04 (post-seal dynamics, step histories) supplies runs as replays but states no selection rule; not a duplicate.
- Evidence:
  - Docstring: NB-15 and NB-17 stay OPEN, OWE-12 mentioned not discharged (`fm/lean/Math/WitnessedDifference/SimulationCycleCollapse.lean:89`, `lift_cycle_core`): "NB-15 (no rule selects a translation's target event lists from a source system, and none is shown canonical)"
  - Legacy claims table: NB-15 OPEN, translation target event lists are supplied data (`19L57G1:research/native_bridge/CLAIMS.md:24`): "... a translation's target event lists are supplied data. No rule is ..."
  - WAVE3_REPORT.md: lift of runs carried with translation lists supplied (NB-15 open) (`research/integration/legacy_2026-11-09/WAVE3_REPORT.md:339`): "translation lists supplied (NB-15 open)"
  - OWE-12 statement (DAG) is about the D03 represented-world bridge; a search of its statement text for 'translat' found nothing (`dag/derivation_dag.json:OWE-12`): "Source-Level Bridge Between Prose WDP-CH01-D03 and Pinned Legacy Represented/Horizon (OQ-08)"

### OWE-35 `RECORD-STATE-TO-AGGREGATE-TOTALS-MAP`

- Title: Map From the Leftover-Record State to Aggregate Totals Compatible With the Change Steps and Potential
- Candidate: W07-record-totals-map
- Statement: OWED: A map totals from the record state RSt (a state with a list of recorded leftover pairs) to the Totals of AdmissionCount (term count, count of r assertions, count of s assertions, record length), with the statement that each change Step16 from s to t is sent to a change of the aggregate Step from totals s to totals t, so that the aggregate potential of totals s equals the record potential of s. DER-144 carries the pair-level minimum (fewest_changes16), the potential bound (reach16_potential_le), the projection to the ninth state (step16_proj) and the mass bound (step16_mass_le, reach16_mass_le), and DER-145 uses the mass bound for one-way reachability on RSt (one_way16, no_run_ara16_to_oneTerm16); DER-70 carries the aggregate minimum potential_is_exact_aggregate_minimum and every_run_mass_monotone on Totals; neither side imports the other. Source: H3V7N5QF@e38945d:lean4/Sixteenth/Step.lean and Cost.lean (the source projects to the ninth step, not to the aggregate step); WAVE3_REPORT.md section 8 (FeedbackRecordCost, FeedbackRecordReach). Admission: the pair-level change class and the aggregate change class are two separately declared change systems and the identification of aggregates with record states is a chosen reading. Discharge: a core-only Lean definition of totals with a theorem that every Step16 maps to an aggregate Step and that the potentials agree, or a decided mismatch (a Step16 with no aggregate counterpart) with its comparison class.
- Admission id: `record_totals_map_admission`
- Extends:
  - `DER-144` (motivates_bridge): The record-state change minimum is carried without any map to the aggregate totals.
  - `DER-145` (motivates_bridge): One-way reachability on the record state uses the mass bound, with the aggregate analogue cited and not imported.
- Why a node: Both FeedbackRecordCost and FeedbackRecordReach list the map from the record state RSt to the aggregate Totals of AdmissionCount as new mathematics not carried, and AdmissionCount is not imported. One map with one simulation statement serves both modules, so one node. Checked the aggregate side: AdmissionCount.Step has the eight totals relations and carries potential_is_exact_aggregate_minimum.
- Existing OWED nodes checked: OWE-03 (symmetry, composition, retention and cost target admissions) names the additive cost target as an admission but not a map between two carried change systems; not a duplicate. No other OWE concerns change counting.
- Evidence:
  - Cost module: the totals map is not carried, new mathematics (`fm/lean/WitnessedDifference/FeedbackRecordCost.lean:125`, `fewest_changes16`): "A map from 'RSt' to the aggregate totals of 'WitnessedDifference.AdmissionCount' ... is not carried"
  - Reach module: aggregate analogue cited, not imported, no map carried (`fm/lean/WitnessedDifference/FeedbackRecordReach.lean:22`, `reach16_potential_le`): "the aggregate analogue over totals is 'WitnessedDifference.AdmissionCount.every_run_mass_monotone' (not imported)"
  - Aggregate target: Totals (n, r, s, l) and eight-way Step (`fm/lean/WitnessedDifference/AdmissionCount.lean:19`, `every_run_mass_monotone`): "structure Totals where"
  - Aggregate minimum already carried on Totals (`fm/lean/WitnessedDifference/AdmissionCount.lean:115`, `potential_is_exact_aggregate_minimum`): "Run empty target (potential target) ∧ ∀ k, Run empty target k → potential target ≤ k"
  - The record state potential and mass (`fm/lean/WitnessedDifference/FeedbackRecordCost.lean:176`, `fewest_changes16`): "def potential (s : RSt) : Nat := s.st.size + 2 * s.L.length"

### OWE-36 `LEFTOVER-CLASSIFICATION-TOTALITY`

- Title: Totality of the Three-Outcome Leftover Classification After an Identification or Removal
- Candidate: W08-leftover-classification-total
- Statement: OWED: For every change from a state G to a state H of the four-change system, at least one of the three outcomes nothing left, clearable, uncleared holds, where clearable and uncleared split on whether some one later change K from H is G up to renaming (Undone G H). DER-146 carries each outcome as the relation Leftover.holds, the three cases for addition, removal and identification (removal_clearable, identify_clearable_iff, identify_uncleared_iff) and pairwise exclusivity (outcomes_exclusive_nl_cl, outcomes_exclusive_cl_un), but not totality, which needs Undone or its negation. The legacy classifier leftoverOf is a noncomputable function defined by case split under open Classical; no Lean theorem of the repository states totality of the relation Leftover.holds. The carried theorems cover addition (addition_nothing_left), removal from a well-formed state and identification; the residue to be settled includes a removal from a state that is not well formed (compare removal_needs_wf). Source: H3V7N5QF@e38945d:lean4/Tenth/Step.lean (leftoverOf); WAVE3_REPORT.md section 8 (IdentificationUndo). Admission: excluded middle on Undone (a decidability of Undone for each pair of states). Discharge: a core-only Lean theorem of totality, for example through a decision procedure for Undone by enumerating the finitely many one-change successors of H and searching renamings.
- Admission id: `undone_excluded_middle_admission`
- Extends:
  - `DER-146` (motivates_bridge): The three outcomes are carried as a relation with exclusivity and the totality of the classification is not stated.
- Why a node: The three outcomes are carried as the relation Leftover.holds with pairwise exclusivity, and each case for the four changes is stated, but totality (one outcome holds for every change) is not stated because it needs excluded middle on Undone. Undone is an existential over the changes after H, so deciding it is a search; whether a core decision procedure exists is not checked here and not claimed.
- Existing OWED nodes checked: OWE-01 (host substrate) is the general constructive-host admission; this item is a specific instance of excluded middle with its own discharge (a decision procedure for Undone or a totality theorem). Not a duplicate. No other OWE concerns classification totality.
- Evidence:
  - Docstring: totality needs excluded middle on Undone, outside allowed axioms, not stated (`fm/lean/WitnessedDifference/IdentificationUndo.lean:70`, `Leftover.holds`): "Totality of the classification (one of the three outcomes holds for every change) needs excluded middle on 'Undone'"
  - Definition of the three outcomes as a relation (`fm/lean/WitnessedDifference/IdentificationUndo.lean:425`, `Leftover.holds`): ".uncleared, G, H => H.size + 1 = G.size ∧ ¬ Undone G H"
  - Definition of Undone as an existential over one later change (`fm/lean/WitnessedDifference/IdentificationUndo.lean:127`, `Undone`): "def Undone (G H : St) : Prop := ∃ K, Step H K ∧ Renaming K G"
  - Exclusivity is carried, totality is not (`fm/lean/WitnessedDifference/IdentificationUndo.lean:460`, `outcomes_exclusive_nl_cl`): "¬ (Leftover.holds .nothingLeft G H ∧ Leftover.holds .clearable G H)"
  - Legacy classifier is a noncomputable function (`H3V7N5QF:lean4/Tenth/Step.lean:32`, `leftoverOf`): "noncomputable def leftoverOf (s t : NDSt) : LeftOver :="
  - WAVE3_REPORT records that totality holds classically (needs Classical.choice) and is not stated (`research/integration/legacy_2026-11-09/WAVE3_REPORT.md:865`): "totality needs excluded middle on Undone, outside the allowed axioms, so it is not stated"

### OWE-37 `SHIFT-SUM-TO-PHI1-CARRIER-TRANSLATION`

- Title: Carrier Translation Between the Least Shift Sum Over Ordered Pairs and Phi_1 on Edge Cochains
- Candidate: W09-carrier-translation-Phi1
- Statement: OWED: A translation of the n^2 ordered pairs of a state (loops included, integer table e not required to be antisymmetric, unit weight, shift g in Int^Nat) into rows of a linear system K = e with (M gamma)(x, y) = gamma y - gamma x, together with a statement of the relation between the least shift sum min over g of shiftSum G g and Phi_1 = min over T of the weighted L1 norm of H - d_0 T on a declared finite complex; the factor two on unordered pairs is to be stated when the table is antisymmetric and loop-free. Task: least L1 distance of the table from the image of the coboundary; comparison class: all integer shifts g; cost measure: the unit-weight sum of absolute values. DER-97 carries n plus the least shift sum as the exact change minimum (cost3_iff_min) and DER-148 builds on it for filled marks; DER-114 carries the unit-weight Phi1 for a k-cycle (cycle_unit_minimum) without the ordered-pair carrier, and TFQ-0003 carries Phi_1 on triangle and unfilled 4-cycle data. Source: WAVE2_REPORT.md section 8 and WAVE3_REPORT.md section 8 (GaugeCostDistance, FilledMarkCost); the caveat in the GaugeCostDistance module. Admission: a chosen presentation of ordered pairs as edges with orientation and weights, since loops and two-way sums are not moved by any shift. Discharge: a core-only Lean theorem equating the least shift sum with Phi_1 for the stated class of tables, or a carried statement of the matching of weights and orientations together with the exact residual that no shift moves (the loop and two-way invariants Same3.loop and Same3.twoWay of DER-97 already carry part of this residual).
- Admission id: `ordered_pair_edge_cochain_translation_admission`
- Extends:
  - `DER-97` (motivates_bridge): The change cost is carried as n plus the least shift sum over ordered pairs with no statement about Phi_1 on edge cochains.
  - `DER-148` (motivates_bridge): The filled-mark cost builds on the shift sum and states no relation to Phi_1.
  - `DER-114` (motivates_bridge): The unit-weight Phi1 minimum is carried for a k-cycle only, not for the ordered-pair carrier of a state.
- Why a node: Both GaugeCostDistance and FilledMarkCost list the translation between the least shift sum over ordered pairs and Phi_1 on edge cochains as OWED, so one node. Checked: CycleL1Minimum states Phi1 only for a k-cycle with its own edge-indexed claims (cycle_unit_minimum: |holonomy| is the least unit-weight cost over Int potentials); a grep for shiftSum, GaugeCost and ordered pairs in that file and in scripts/check_cycle_balance_phi1.py found nothing, and the script is a Python check of Phi1 for integer cochains with its own d0, so neither relates the shift sum to Phi_1. What is missing: a presentation of the n^2 ordered pairs of a St with loops and a non-antisymmetric table as an edge-cochain problem, or a restriction to antisymmetric loop-free tables with factor two.
- Existing OWED nodes checked: OWE-09 (cross-orbit positive cochain weight ratio selection) concerns weights on non-transitive quotients, not the ordered-pair table of a state; OWE-17 (sqrt 2-homogeneity readout) is about scalars. Not duplicates.
- Evidence:
  - GaugeCostDistance caveat: translation OWED, no Phi_1 statement (`fm/lean/WitnessedDifference/GaugeCostDistance.lean:137`, `shiftSum`): "That translation is OWED."
  - The caveat's precise gap: n^2 ordered pairs with loops, table not antisymmetric, versus edge cochains of TFQ-0003 (`fm/lean/WitnessedDifference/GaugeCostDistance.lean:139`, `shiftSum`): "sums '|e(x, y) + g x − g y|' with unit weight over all 'n²' ordered pairs"
  - FilledMarkCost lists the same OWED translation and assumes nothing about it (`fm/lean/WitnessedDifference/FilledMarkCost.lean:148`, `cost3_iff_min`): "the carrier translation between 'GaugeCostDistance''s least shift sum over ordered pairs and 'Phi_1' on edge cochains stays OWED"
  - shiftSum definition: gridSum over the n x n grid of natAbs (excess + g x - g y) (`fm/lean/WitnessedDifference/GaugeCostDistance.lean:1104`, `shiftSum`): "gridSum G.n (fun x y => (excess G x y + (g x - g y)).natAbs)"
  - CycleL1Minimum states the unit-weight Phi1 for a k-cycle only; its cost is a sum over k edges (e, (e+1)%k) (`fm/lean/Math/WitnessedDifference/CycleL1Minimum.lean:320`, `cycle_unit_minimum`): "qabs (hol k c) ≤ cost k (fun _ => 1) c u"
  - The Python check treats Phi1 as least L1 distance from w to the image of d0 on integer cochains (`scripts/check_cycle_balance_phi1.py:40`): "Phi1. TASK: the least L1 distance from w to the image of d0."
  - TFQ-0003 (DAG): Phi_1 = min_T ||H - d_0 T||_1,w on a declared finite complex (`dag/derivation_dag.json:TFQ-0003`): "Phi_1([H]) = min_T ||H - d_0 T||_{1,w}"

### OWE-38 `SPLIT-NUMBER-CLIQUE-SIZE-LOWER-BOUND`

- Title: Clique-Size Lower Bound on the Split Number of a State of the Carrying-Map Change System
- Candidate: W10-split-number-clique-bound
- Statement: OWED: For a state s and a list of m distinct terms such that every two of them are joined by an asserted pair of s (in either order), every k with Split s k satisfies m <= k, hence LeastSplit s k gives m <= k. Task: colour the terms of s so that no asserted pair lies inside one class; comparison class: colourings c from Nat to Fin k; cost measure: the number of classes k. DER-147 carries the monotonicity of the least split number along changes without removal (split_mono, least_split_mono), that no colouring into zero classes exists (split_zero_false), the fixtures where the number rises or falls (fixture_split_rises, fixture_removal_lowers_split) and the least split numbers of the path and of the triangle (least_split_path, least_split_tri); it states no lower bound in terms of cliques and no matching upper bound. Source: the OPEN line of the CarryingMapObstruction module; H3V7N5QF@e38945d paper/second/paper.md D13 states monotonicity only and no clique statement was found there, so this is not a legacy open cell; WAVE3_REPORT.md section 8 (CarryingMapObstruction). Admission: the colouring is of all of Nat and only endpoints of asserted pairs are tested, as in the module. Discharge: a core-only Lean theorem of the stated bound (for example by pigeonhole on a colouring restricted to the clique), with a fixture where the bound is strict; the triangle case, where it is attained, is already least_split_tri.
- Admission id: `split_colouring_domain_admission`
- Extends:
  - `DER-147` (motivates_bridge): The split number is carried through its monotonicity and fixtures and its clique-size lower bound is listed as open.
- Why a node: Checked: the split number (Split, LeastSplit) is defined only in CarryingMapObstruction (grep for LeastSplit in lean4/ finds that file alone), and the OPEN line 'a split lower bound by clique size' is in its docstring; AdditiveReachContainment does not define it. The node attaches to DER-147. The legacy text states the monotonicity of the split number (D13) but a grep for 'clique' and 'split number' in the legacy H3V clone found nothing, so the clique bound is an Omega-side open item only.
- Existing OWED nodes checked: No existing OWE concerns colouring or split numbers; OWE-08 and OWE-10 are on different carriers. Not a duplicate.
- Evidence:
  - OPEN line of CarryingMapObstruction (`fm/lean/WitnessedDifference/CarryingMapObstruction.lean:63`, `least_split_mono`): "OPEN: a split lower bound by clique size."
  - Split and LeastSplit are defined here (`fm/lean/WitnessedDifference/CarryingMapObstruction.lean:271`, `LeastSplit`): "def Split (s : St) (k : Nat) : Prop := ∃ c : Nat → Fin k, ∀ p ∈ s.A, c p.1 ≠ c p.2"
  - Task, comparison class, cost of the split number as stated in the module (`fm/lean/WitnessedDifference/CarryingMapObstruction.lean:34`, `split_mono`): "Task: split the colours of terms into classes so that no asserted pair lies inside one class. Comparison class: colourings 'c : Nat → Fin k'. Cost measure: 'k'."
  - Search: LeastSplit occurs only in CarryingMapObstruction; clique occurs only in its docstring (`fm/lean/WitnessedDifference/CarryingMapObstruction.lean:63`): "OPEN"
  - Legacy D13 states monotonicity of the fewest classes; no clique statement found (`H3V7N5QF:paper/second/paper.md:348`): "The fewest classes of such a split never decreases along a change"
  - Legacy Split definition (`H3V7N5QF:lean4/Second/Carry.lean:136`): "def Split (s : St) (k : ℕ) : Prop := ∃ c : ℕ → Fin k, ∀ p ∈ s.A, c p.1 ≠ c p.2"

### OWE-39 `STAKE-UNIFORM-NECESSITY-FOR-TWO-WAY-DEMAND-TRANSPORT`

- Title: Whether two-way demand transport along every rung isomorphism forces a uniform stake
- Candidate: V01a-stake-weaker-than-uniform; also carries P05-Y2, P15-genesis-continuation
- Statement: OWED: Decide, for stakes S : Stake, whether 'for every pair of regimes r, s of RungRegime and every Iso r s, HasDemand S r iff HasDemand S s' implies Uniform S: either a core-only theorem of that shape (Uniform is necessary for two-way demand transport), or a stake S with not Uniform S for which that transport holds, which would also state a condition strictly weaker than Uniform. Carried today in WitnessedDifference.RungIso (DER-106): hasDemand_iso_of_uniform (two-way under Uniform), uniform_preserved (LabelPreserved S sigma for every Iso under Uniform), hasDemand_fwd (forward only, under LabelPreserved S sigma, a condition that depends on the given Iso) and the fixture uniform_needed (one non-uniform stake with related regimes of differing demand); uniform_needed does not state that Uniform is necessary. Source: 19L57G1@217130a research/second_iso/lean/SecondIso/Transport.lean (question left undecided) and STATUS.md item Y-2; the RungIso docstring, section 'Left out, OPEN, OWED'. Admission: none is used by the carried results; a use of a stake condition weaker than Uniform before this is discharged would be an unpriced hypothesis on S, declared per use. Discharge: a core-only Lean theorem that the two-way transport for all regimes and Iso implies Uniform S, or a carried stake that is not uniform and has the transport.
- Admission id: `stake_weaker_than_uniform_admission`
- Extends:
  - `DER-106` (motivates_bridge): RungIso carries demand transport under Uniform and the forward direction under LabelPreserved, and leaves undecided whether Uniform is necessary.
- Why a node: RungIso states that hasDemand_iso_of_uniform needs Uniform and that LabelPreserved suffices only for the forward direction along one given Iso; whether a condition on the stake alone, strictly weaker than Uniform, gives the two-way statement is listed OPEN, in the legacy source and in Omega. No later merged module (RungRoundCounts, RungSuccessionCount, TwoNessFloor, StakeDemandInertia) mentions it: grep for Uniform in RungRoundCounts.lean and RungSuccessionCount.lean found nothing. It has a different discharge from the step-keep theorems (a statement about stakes, not about events), so it is split from them.
- Existing OWED nodes checked: OWE-05..OWE-10 and OWE-12..OWE-17 concern bridge admissions on other carriers (pre-genesis, holonomy, cochains, scalars); none concerns a stake condition on RungRegime, so none is a duplicate.
- Integration note: Restated as one decision after review: the first draft asked for a condition C(S) of free shape, which the transport statement itself would satisfy.
- Evidence:
  - Omega lists the weaker-stake question as OPEN and says LabelPreserved suffices only for the forward direction along one Iso (`fm/lean/WitnessedDifference/RungIso.lean:164`, `hasDemand_iso_of_uniform`): "OPEN in the source and here: whether a condition on the stake weaker than 'Uniform' suffices"
  - Uniform is the hypothesis of the two-way demand statement; its negative fixture is one non-uniform stake (`fm/lean/WitnessedDifference/RungIso.lean:1125`, `hasDemand_iso_of_uniform`): "Under a uniform stake, two related regimes both carry a demand or both carry none."
  - uniform_needed states one non-uniform stake (indexReader12Stake) and two related regimes with differing demand; it does not say Uniform is necessary (`fm/lean/WitnessedDifference/RungIso.lean:1202`, `uniform_needed`): "Negative fixture for 'Uniform': 'swapA' and 'swapB' are related"
  - LabelPreserved is a condition on the stake AND the given Iso, and gives only the forward direction (`fm/lean/WitnessedDifference/RungIso.lean:1078`, `LabelPreserved`): "def LabelPreserved (S : Stake) {r s : RungRegime} (σ : Iso r s) : Prop :="
  - Legacy source states the same question as undecided (`19L57G1@217130a:research/second_iso/lean/SecondIso/Transport.lean:25`, `Transport`): "Whether anything weaker than uniformity suffices is NOT decided here"
  - RungRoundCounts does not use the exhaustion step-keep theorems, and the count statements need no stake condition (`fm/lean/WitnessedDifference/RungRoundCounts.lean:135`): "Wave 2 left the exhaustion step-keep theorems uncarried; nothing here uses them."

### OWE-40 `EXHAUSTION-STEP-KEEP-ON-RUNG-REGIMES`

- Title: Exhaustion and distinguishing kept by supply, requirement, form and rule events on rung regimes
- Candidate: V01b-exhaustion-step-keep
- Statement: OWED: For RungRegime r, an event e with stepRung r e = some r', and a form f below the form count of r, show that if e is neither admitDatum nor admitInst then Exhausted r f implies Exhausted r' f, and that if e is neither admitInst nor admitRuleAll then Distinguishes r f implies Distinguishes r' f; also that a fresh form of a well-formed regime is exhausted, that genesisRegime has no admitted exhausted form (no f below its form count with Exhausted genesisRegime f), that one form admission of arity one from genesisRegime reaches a regime with an admitted exhausted form, and the four exhibits of the source in which a single event begins or ends exhaustion (exhaustion_begun_by_inst, exhaustion_begun_by_rule, exhaustion_ended_by_datum, exhaustion_ended_by_inst). These are legacy theorems on the legacy carrier; the owed item is their statement on RungRegime, one port. Carried today in WitnessedDifference.RungIso (DER-106): exhausted_iff_not_distinguishes, exhausted_of_rule, exhausted_of_no_inst, exhaustion_instances, exhausted_iso and exhausted_of_le_one (every form of a regime with at most one datum is exhausted); WitnessedDifference.TwoNessFloor (DER-137) carries holdsTwo_step_keep, which is a statement on pairs of data and not on a form. Source: 19L57G1@217130a research/second_response/lean/SecondResponse/ExhaustStep.lean (exhausted_step_keep, distinguishes_step_keep, fresh_form_exhausted) and Exhaust.lean; WAVE2_REPORT section 8 item 2. Admission: none is used by the carried results; a use of these step-keep statements before they are derived would assume an event-by-event analysis of Exhausted on RungRegime, which differs from the legacy carrier in its well-formedness clauses. Discharge: core-only Lean theorems of the stated shapes on RungRegime, each hypothesis stated as the clause it reads, or a carried fixture showing the legacy form fails on RungRegime together with the corrected statement.
- Admission id: `exhaustion_step_keep_admission`
- Extends:
  - `DER-106` (motivates_bridge): RungIso carries exhaustion and its transport along an Iso but leaves out how single events change exhaustion of a form.
- Why a node: The exhaustion step-keep theorems (exhausted_step_keep, distinguishes_step_keep) and fresh_form_exhausted, no_exhausted_at_genesis, exhaustion_at_one are still not carried by any merged module: grep for these names in lean4/ and docs/*.json finds only the RungIso docstring that lists them as not carried. TwoNessFloor carries holdsTwo_step_keep, a different statement (HoldsTwo, not Exhausted or Distinguishes for a form). Uncertain: this is a legacy statement that looks portable, so the discharge may be routine; it is recorded as OWED because it is stated in the legacy source and not carried, and the Omega carrier RungRegime differs from the legacy one, so the statement must be re-checked there.
- Existing OWED nodes checked: OWE-07 and OWE-13 (rule acquisition and repair persistence) do not mention exhaustion of a form on RungRegime, so neither is a duplicate; OWE-05..OWE-10, OWE-12 and OWE-14..OWE-17 are on other carriers.
- Evidence:
  - RungIso lists the step-keep theorems and three exhaustion-source results as not carried (`fm/lean/WitnessedDifference/RungIso.lean:157`, `exhausted_step_keep`): "('exhausted_step_keep', 'distinguishes_step_keep', the four begin/end exhibits)"
  - grep for the names in lean4/ and docs/*.json found only the RungIso docstring lines 158-159 (`fm/lean/WitnessedDifference/RungIso.lean:158`): "'fresh_form_exhausted', 'no_exhausted_at_genesis', 'exhaustion_at_one'"
  - RungRoundCounts states that it does not use them (`fm/lean/WitnessedDifference/RungRoundCounts.lean:135`): "Wave 2 left the exhaustion step-keep theorems uncarried; nothing here uses them."
  - TwoNessFloor carries step keep for HoldsTwo under supply, datum, form and impose events; this is the statement on a pair of data, not on Exhausted r f (`fm/lean/WitnessedDifference/TwoNessFloor.lean:321`, `holdsTwo_step_keep`): "Supply, datum, form and impose events keep two-ness on every regime."
  - Omega Exhausted and Distinguishes are defined per form f over well-formed contexts (`fm/lean/WitnessedDifference/RungIso.lean:1369`, `Exhausted`): "Every well-formed context on form 'f' reads every two admitted data alike."
  - Legacy statement of the step-keep for exhaustion: excludes admitDatum and admitInst events (`19L57G1@217130a:research/second_response/lean/SecondResponse/ExhaustStep.lean:158`, `exhausted_step_keep`): "(hd : e ≠ .admitDatum) (hi : ∀ g args, e ≠ .admitInst g args)"

### OWE-41 `OBSTRUCTION-READINGS-COST-BOUND-ATTAINMENT-EVERY-TARGET`

- Title: Attainment of the unobstructed change-count bound for every loop-free well-formed target
- Candidate: V02-cost-bound-attainment
- Statement: OWED: On the carrier St of WitnessedDifference.ObstructionReadings, for every state g with LoopFree g, WF g, g.a = 0 and g.b = 0 or g.b = 1, show that there is n with Reach17 givenA g n and n + 3 = costA g (and the same for givenB with 4 and costB). Task: reach g from givenA. Comparison class: finite sequences of changes none of which is obstructed (Reach17). Cost measure: the number n of changes; the cost costA is size plus two for each destroyed given. Carried today in WitnessedDifference.ObstructionReadings (DER-95): the lower bound cost_lower_bound_A and cost_lower_bound_B for every reached state, and attainment at the two listed targets cleared and oneTerm (cost_bound_attained); the bound fails over all sequences with obstructed changes (cost_bound_fails_A). Source: H3V7N5QF@e38945d lean4/Seventeenth/Embed.lean (fewest_changes17_A, fewest_changes17_B); WAVE2_REPORT section 8 item 2. Admission: a base step relation with an embedding into Reach17, which Omega does not have on this carrier (the legacy proof uses it); where attainment is used before this is discharged it is an unpriced hypothesis per target. Discharge: a core-only Lean theorem of the stated shape, by a direct construction of the sequence on St lists (not through a base step), or a carried counterexample target.
- Admission id: `cost_bound_attainment_admission`
- Extends:
  - `DER-95` (motivates_bridge): ObstructionReadings carries the lower bound and attainment at two listed targets and leaves attainment at every loop-free well-formed target open.
- Why a node: ObstructionReadings carries only the lower bound cost_lower_bound_A/B and attainment at two listed targets; its docstring marks attainment for every target OWED. grep for fewest_changes17 in lean4/ outside ObstructionReadings found nothing, and no later merged module restates it. Statement owed, with task, class and measure: Task: reach a loop-free well-formed state g (a = 0, b = 1 or b = 0) from givenA; comparison class: finite sequences of unobstructed changes (Reach17); cost measure: number of changes n; claim: some n has Reach17 givenA g n with n + 3 = costA g, together with the carried bound for all n (the same for givenB with 4 and costB).
- Existing OWED nodes checked: OWE-05..OWE-10 and OWE-12..OWE-17 are bridge admissions on other carriers; none concerns attainment of a change-count bound on the Reach17 carrier, so none is a duplicate.
- Evidence:
  - The docstring says attainment for every target is OWED and gives the legacy names (`fm/lean/WitnessedDifference/ObstructionReadings.lean:200`, `fewest_changes17_A`): "Attainment of the cost bound for every target ('fewest_changes17_A',"
  - The carried bound is a lower bound only, stated with task, class and measure (`fm/lean/WitnessedDifference/ObstructionReadings.lean:1044`, `cost_lower_bound_A`): "theorem cost_lower_bound_A {t : St} {n : Nat} (h : Reach17 givenA t n) : costA t ≤ n + 3"
  - Attainment is carried at two targets only (`fm/lean/WitnessedDifference/ObstructionReadings.lean:1081`, `cost_bound_attained`): "Reach17 givenA cleared 1 ∧ costA cleared = 1 + 3 ∧"
  - Legacy statement of attainment for a legal well-formed state with a = 0 and b in {0,1}; its proof goes through the base Reach, which Omega does not have on this carrier (`H3V7N5QF@e38945d:lean4/Seventeenth/Embed.lean:85`, `fewest_changes17_A`): "(∃ n, Reach17 givenA g n ∧ n + 3 = costA g) ∧"
  - grep for fewest_changes17 in lean4/ outside ObstructionReadings found nothing (`None`): "no match"

### OWE-42 `TWO-RELATION-COST-ADDITIVITY-WITH-GIVEN-NAMES`

- Title: Additivity of change cost per relation on states with two given names, and reachability by the r part
- Candidate: V03-eighth-seed-forms
- Statement: OWED: On a two-relation state carrier with terms, two named terms a and b, and assertions of two relations r and s, with the legacy given-pair loss count, show (1) that costA g, defined as size plus two for each destroyed given, equals the cost of the r-part of g plus the number of s atoms of g, and (2) that a well-formed g is reachable from a well-formed s by finite sequences of changes iff the r-part of g is reachable from the r-part of s. Task: reach g from the given state; comparison class: finite sequences of the four changes on the two-relation carrier; cost measure: the number of changes. Carried today in WitnessedDifference.TwoRelationChangeCost (DER-99): additivity of the least change count on the nothing-given carrier (cost_adds_up), and in WitnessedDifference.ObstructionReadings (DER-95) the destroyed-given cost on one relation with two names (costA, costB). Source: H3V7N5QF@e38945d lean4/Eighth/Cost.lean (costA8_eq) and lean4/Eighth/Reach.lean (reach8_iff_r); WAVE2_REPORT section 8 item 2. Admission: none is used by the carried results; the statements with names are an extension of the carrier by two names and a second relation, chosen where used. Discharge: core-only Lean theorems of the stated shapes on a carrier combining the two-relation state of TwoRelationChangeCost with the named terms of ObstructionReadings.
- Admission id: `eighth_seed_named_forms_admission`
- Extends:
  - `DER-99` (motivates_bridge): TwoRelationChangeCost carries additivity only with nothing given and leaves the forms with two given names open.
- Why a node: TwoRelationChangeCost states additivity only on the nothing-given carrier (cost_adds_up); the eighth-seed forms with two given names (costA8_eq: cost = size plus two per destroyed given, additive per relation; reach8_iff_r) are listed OWED in its docstring. The candidate later modules do not carry them: grep for costA8, reach8, givenA4 in lean4/ finds only the TwoRelationChangeCost docstring (and an unrelated word in BalancePreservingEdits). AdditiveReachContainment has two names but on a single assertion predicate and with additions-only steps, so it carries neither a second relation nor a destroyed-given cost; FeedbackRecordCost and IdentificationUndo list nothing about it.
- Existing OWED nodes checked: OWE-05..OWE-10 and OWE-12..OWE-17 are bridge admissions on other carriers; none is about change-count additivity with named terms, so none is a duplicate.
- Evidence:
  - The module lists the eighth-seed statement with names as OWED (`fm/lean/WitnessedDifference/TwoRelationChangeCost.lean:112`, `costA8_eq`): "The eighth's statement with names is OWED."
  - The carried form is the nothing-given additivity: minimum cost of g equals the minimum for the q-part plus the atoms of the other relation (`fm/lean/WitnessedDifference/TwoRelationChangeCost.lean:329`, `cost_adds_up`): "c = a + total q.other g"
  - Legacy eighth-seed additivity with lostA8 (destroyed given) and the s total (`H3V7N5QF@e38945d:lean4/Eighth/Cost.lean:49`, `costA8_eq`): "costA8 s = costA6 (s.proj false) + (s.proj true).total"
  - Legacy reachability: the s parts impose nothing (`H3V7N5QF@e38945d:lean4/Eighth/Reach.lean:84`, `reach8_iff_r`): "(∃ n, Reach8 s g n) ↔ ∃ n, Reach6 (s.proj false) (g.proj false) n"
  - AdditiveReachContainment: third-seed state with two names but one assertion predicate and additions-only steps (`fm/lean/Math/WitnessedDifference/AdditiveReachContainment.lean:327`): "A third-seed state: term predicate, assertion predicate, two names."
  - grep for costA8, reach8, givenA4, givenB4 in lean4/ found only the TwoRelationChangeCost docstring and an unrelated line in BalancePreservingEdits (`None`): "no match"
  - FeedbackRecordCost lists what it leaves out; it names no eighth-seed form (`fm/lean/WitnessedDifference/FeedbackRecordCost.lean:123`): "## Left out, open or owed"

### OWE-43 `WINDOW-CAPACITY-THRESHOLD-MATCHING-CONSTRUCTION`

- Title: Matching construction one below the colour-window capacity threshold at every alphabet size and radius
- Candidate: V04-capacity-matching-construction
- Statement: OWED: For every k >= 1 and d >= 0, a colouring with values below k on the carrier {0, ..., n} at n = k^(2d+1) + 2d + 1, one below the collision threshold, whose radius-d colour windows at the deep indices d < i, i + d < n are pairwise distinct; with it the threshold k^(2d+1) + 2d + 2 would be the exact chain length from which the task fails (task: separate every pair of distinct deep indices; comparison class: views that factor through the radius-d colour window of a colouring with values below k; cost measure: the alphabet size k at fixed radius d). Carried in DER-100: the collision at and above the threshold for every k and d (colour_window_collision, capacity_bound), and a matching construction only at radius 0 for every k >= 1 (radius_zero_minimum_alphabet) and for two colours at radii 1 and 2 (radius_one_separates_below_threshold, radiusTwo_classification). Source: 19L57G1@217130a research/two_theorems/CLAIMS.md rows TT-07, TT-07c and TT-07o; the general cell is marked open there and a finite check covers k <= 4, d <= 2. Admission: for every alphabet size k and window length 2d+1, a linear sequence of length k^(2d+1) + 2d over k symbols in which the k^(2d+1) windows of that length are pairwise distinct (the de Bruijn sequence theorem, an external classical result that is not carried in core Lean); until discharged, exactness of the threshold may be cited at the carried cases only. Discharge: a core-only Lean construction of such a colouring for every k and d with the distinct-window statement.
- Admission id: `de_bruijn_window_sequence_admission`
- Extends:
  - `DER-100` (motivates_bridge): The module carries the collision at the threshold for every alphabet size and radius and a matching construction at three parameter families only.
- Why a node: The legacy cell TT-07o (exactness of the capacity size for all k and d) is marked open at the pin; the plan rules that it follows from de Bruijn sequences and is to be recorded as an external theorem, not as DERIVED. The merged module states that a matching construction at general k and d is not carried. An OWED node whose admission is that external theorem records exactly this: the general exactness is not derived in core Lean, and its price is named. No node text says the exactness holds in Omega.
- Existing OWED nodes checked: OWE-07 and OWE-13 are narrowed by the module (one declared class excluded) and stay owed; neither is about attaining the threshold. No other OWED node mentions colour windows (titles and statements read in the DAG).
- Integration note: Judgment call: research/integration/legacy_2026-11-09/PLAN.md:229 says to record TT-07o as an external theorem, not DERIVED (the next line, on FC-17 and FC-19, says ledger, not OWED). This node records it as an OWED admission of that external theorem and claims no result. If a ledger-only entry is preferred, removing the node is one hunk.
- Evidence:
  - Legacy cell TT-07o is OPEN: exactness for all k >= 1, d >= 0, not in Lean (`19L57G1:research/two_theorems/CLAIMS.md:75`, `TT-07o`): "Exactness of the capacity size for all 'k ≥ 1', 'd ≥ 0'."
  - Legacy finite check of the construction covers k <= 4, d <= 2 (`19L57G1:research/two_theorems/CLAIMS.md:74`, `TT-07c`): "for every 'k ≤ 4', 'd ≤ 2' with 'k^(2d+1) ≤ 1100'"
  - Plan ruling: record as an external theorem, not DERIVED (`research/integration/legacy_2026-11-09/PLAN.md:229`): "TT-07o** is true for all k and d by de Bruijn sequences. Record it as an external theorem, not DERIVED."
  - The merged module says no matching construction is carried at general k and d (`fm/lean/LocalStrategyCapacity.lean:178`): "A matching construction for the threshold at general 'k' and 'd' is not carried"
  - Collision at and above the threshold is carried for every k and d (`fm/lean/LocalStrategyCapacity.lean:390`, `colour_window_collision`): "(hn : k ^ (2 * d + 1) + 2 * d + 2 ≤ n) : ∃ i j, i < j ∧ d < i ∧ j + d < n ∧ colourBall colour i d = colourBall colour j d"
  - One below the threshold is carried at k = 2, d = 1 (n = 11) (`fm/lean/LocalStrategyCapacity.lean:515`, `radius_one_separates_below_threshold`): "11 + 1 = 2 ^ (2 * 1 + 1) + 2 * 1 + 2"

### OWE-44 `LOCATEDNESS-CELLS-INTO-BL-OF-NINE-READINGS`

- Title: The four implications into the located reading Bl of the nine readings, in core logic
- Candidate: V05-Bl-cells
- Statement: OWED: For the Setting of WitnessedDifference.NineReadings, decide in core Lean without excluded middle each of the four implications A S -> Bl S, Bs S -> Bl S, Bc S -> Bl S and F S -> Bl S for every Setting S, where Bl S is A S together with Located S.r (a Boolean function realizes the relation). Carried today in WitnessedDifference.NineReadings (DER-103): bl_iff_a_of_decidable and no_dec_cm_a_bl, no_dec_cm_bs_bl, no_dec_cm_bc_bl, no_dec_cm_f_bl (no setting with a decidable relation is a countermodel), and in WitnessedDifference.ApartnessSchemaPrices (DER-90): located_of_decidable and located_schema_implies_wlem (the schema over all observer apartnesses). The four cells are neither claimed as implications nor as non-implications, and are not labelled refuted, independent or closed. Source: 19L57G1@217130a textbook/units/51_nine_readings_of_one_difference.md (the four cells listed as OPEN_LOCATED); the WitnessedDifference.NineReadings docstring; research/integration/legacy_2026-11-09/PLAN.md section 4, which rules that the cells must not be relabelled. Admission: a locating Boolean function for the relation of the setting, supplied per use (such a function gives excluded middle at each pair; the converse is not stated). Discharge: for each cell, either a core-only Lean derivation of the implication, or a core-only Lean theorem relating the cell to a named logical principle whose status is itself carried, or a carried countermodel; any of these settles the cell.
- Admission id: `located_relation_admission`
- Extends:
  - `DER-103` (motivates_bridge): NineReadings leaves the four implications into Bl open and carries only that no decidable setting is a countermodel.
  - `DER-90` (motivates_bridge): ApartnessSchemaPrices carries located_of_decidable and the schema-to-WLEM direction but not locatedness for the nine-readings cells.
- Why a node: NineReadings keeps the four cells A->Bl, Bs->Bl, Bc->Bl, F->Bl OPEN: it carries bl_iff_a_of_decidable and the four no_dec_cm_* (no setting with a decidable relation is a countermodel), and ApartnessSchemaPrices carries located_of_decidable and located_schema_implies_wlem (about every observer apartness, not about these cells). PLAN.md section 4 forbids relabelling the cells refuted or independent. One discharge settles all four: each cell is an implication into Bl = A and Located, so the open point is a statement about Located S.r for a Setting S satisfying the premise.
- Existing OWED nodes checked: OWE-05 (pre-genesis diamond-to-root) and OWE-10 (completion bridge) are different carriers and admissions; none states a locatedness question on Setting, so none is a duplicate or a narrowing.
- Evidence:
  - The docstring says the four cells are OPEN, not refuted, not independent, not closed (`fm/lean/WitnessedDifference/NineReadings.lean:37`): "OPEN, not refuted, not independent, not closed: the four cells 'A -> Bl',"
  - What is carried: Bl equals A on a decidable relation, and no decidable setting is a countermodel to A -> Bl (`fm/lean/WitnessedDifference/NineReadings.lean:219`, `bl_iff_a_of_decidable`): "theorem bl_iff_a_of_decidable (S : Setting) [∀ x y, Decidable (S.r x y)] :"
  - The cell A -> Bl carried form (`fm/lean/WitnessedDifference/NineReadings.lean:225`, `no_dec_cm_a_bl`): "¬ ∃ S : Setting, ∃ _ : (∀ x y, Decidable (S.r x y)), A S ∧ ¬ Bl S"
  - Bl is A plus locatedness (`fm/lean/WitnessedDifference/NineReadings.lean:152`, `Bl`): "def Bl (S : Setting) : Prop := A S ∧ Located S.r"
  - ApartnessSchemaPrices: every decidable relation is located (`fm/lean/ApartnessSchemaPrices.lean:179`, `located_of_decidable`): "theorem located_of_decidable {X : Type} (r : X → X → Prop)"
  - ApartnessSchemaPrices: the schema 'every observer apartness is located' implies WLEM; the converse is stated there as not settled. This concerns observer apartness, not the four cells (`fm/lean/ApartnessSchemaPrices.lean:160`, `located_schema_implies_wlem`): "(∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) → WLEM"
  -  (`research/integration/legacy_2026-11-09/WAVE2_REPORT.md:53`): "This is an observation for the author, not a result of this change."
  - PLAN ruling (`research/integration/legacy_2026-11-09/PLAN.md`): "The four Bl cells must not be relabelled refuted or independent"

### OWE-45 `HORN-ABOVE-POINT-CONVERSE-WITHOUT-DECIDABLE-EQUALITY`

- Title: Converse of the above-point identification for Horn clause sets without decidable equality
- Candidate: V06-horn-converse
- Statement: OWED: For every ClauseSet phi of HornSoundnessTransfer with TransfersAbovePoint phi, every carrier alpha : Type (no DecidableEq argument), and every relation r on alpha with Holds r phi, show ClauseHolds r forcesSingleton (the clause r x x -> x = y). Carried today in HornSoundnessTransfer (DER-112): transfers_above_point_of_entails_forces_singleton (the forward direction, on every type), transfers_above_point_iff, forcesSingleton_holds_iff_of_decidableEq and transfers_above_point_imp_entails_forces_singleton (the converse, with an explicit DecidableEq alpha), and the Bool instance bool_converse_fixture. Without the instance the module states the converse is neither carried nor refuted. Source: 19L57G1@217130a research/s9_obligations/lean/S9Obligations/AxiomLattice.lean (the converse with DecidableEq; carriers without decidable identity are named there as an unclosed residual); the HornSoundnessTransfer docstring. Admission: decidable equality on the carrier (a case split on x = y without a classical principle), as an explicit instance argument. Discharge: a core-only Lean theorem of the stated shape with no instance, or a carried reduction of the statement to a named principle about equality (for example stability of equality, not not (x = y) implies x = y, on every type) with that principle's status carried.
- Admission id: `decidable_carrier_equality_admission`
- Extends:
  - `DER-112` (motivates_bridge): HornSoundnessTransfer carries the converse only with an explicit DecidableEq instance and leaves the instance-free converse undecided.
- Why a node: HornSoundnessTransfer carries the converse of the above-point identification only with an explicit DecidableEq alpha (transfers_above_point_imp_entails_forces_singleton), and states the converse without the instance is neither carried nor refuted. No later module touches it: grep -rln forcesSingleton lean4/ found only HornSoundnessTransfer.lean. The forward direction (transfers_above_point_of_entails_forces_singleton) holds on every type.
- Existing OWED nodes checked: OWE-05..OWE-10 and OWE-12..OWE-17 are other carriers; OWE-07 and OWE-13 concern rule acquisition, not Horn clause soundness; no duplicate.
- Evidence:
  - The module says the converse without the instance is neither carried nor refuted (`fm/lean/Math/Logic/HornSoundnessTransfer.lean:90`): "Without that instance the converse is neither carried nor refuted here; it stays OPEN in this core-only setting."
  - The carried converse takes [DecidableEq α] (`fm/lean/Math/Logic/HornSoundnessTransfer.lean:440`, `transfers_above_point_imp_entails_forces_singleton`): "(phi : ClauseSet) (h : TransfersAbovePoint phi) (α : Type) [DecidableEq α]"
  - The instance is used to split on x = y (`fm/lean/Math/Logic/HornSoundnessTransfer.lean:420`, `forcesSingleton_holds_iff_of_decidableEq`): "(∃ u v : α, u ≠ v) → Irrefl r"
  - The forward direction is on every type (`fm/lean/Math/Logic/HornSoundnessTransfer.lean:377`, `transfers_above_point_of_entails_forces_singleton`): "theorem transfers_above_point_of_entails_forces_singleton (phi : ClauseSet)"
  - TransfersAbovePoint quantifies over all types and relations (`fm/lean/Math/Logic/HornSoundnessTransfer.lean:188`, `TransfersAbovePoint`): "∀ (α : Type) (r : α → α → Prop) (a b : α),"

### OWE-46 `SMOOTH-TIER-OF-DISCRETE-NOETHER-LADDER`

- Title: Smooth tier of the Noether ladder: invariance and stationarity over real configurations
- Candidate: V07-noether-smooth-tier
- Statement: OWED: Over a carrier of real configurations with a differentiable weight (action) and a one-parameter group of transformations, state and derive the smooth analogue of the carried integer identity: if the weight is invariant under the group and a path is stationary, the associated charge is constant along the path. Carried today in WitnessedDifference.DiscreteNoetherLadder (DER-107): the integer statements stationary_iff_variation, invariant_iff_dual and charge_const over dual numbers on Int, with the premises shown needed by aniso_not_invariant and charge_const_needs_stationarity. The carried module states no reading of the integers as physical quantities, and this item is a mathematical statement over a different carrier, not a physics claim; physics readings stay NONCLAIM. Source: 19L57G1@217130a research/conservation_ladder/CLAIMS.md (CL-14); WitnessedDifference.DiscreteNoetherLadder docstring; WAVE2_REPORT section 8 item 2. Admission: an analysis host (real numbers, derivatives, differentiable weights) that Omega's core-only Lean does not supply, entering as a declared host admission. Discharge: a Lean theorem of the stated shape over a declared real-analysis host with the premises (invariance, stationarity) each shown needed by a countermodel.
- Admission id: `real_analysis_host_admission`
- Extends:
  - `DER-107` (motivates_bridge): DiscreteNoetherLadder carries the integer tier only and leaves the smooth tier open.
- Why a node: DiscreteNoetherLadder carries only integer identities (dual numbers over Int, integer polynomials, finite sums) and fences the physics reading; it lists the smooth tier (real configurations, differentiable weights, one-parameter groups, symplectic structure) as OPEN because it needs an analysis library. PLAN.md section 5 keeps physics readings NONCLAIM; that fence covers the reading of the integers as physical quantities, whereas the smooth tier is a mathematical statement over a different carrier (reals with derivatives), so it is recorded as OWED with the admission an analysis host, not dropped. It is not a narrowing of OWE-10: OWE-10's admission is infinite completion of the simplicial/dyadic towers, a different carrier and a different discharge.
- Existing OWED nodes checked: OWE-10 (continuum completeness bridge, infinite_completion_admission) concerns completion of finite simplicial and dyadic presentations, not differentiable dynamics on real configurations: a different carrier and discharge, so not a merge. OWE-09 (cross-orbit weights) and the other OWE nodes are unrelated to variational invariance.
- Integration note: Borderline against a ruling: PLAN.md section 5 keeps physics readings of Noether NONCLAIM and says only finite Int identities are carried, and the legacy row CL-14 puts the smooth tier outside its tree by the author's choice. The node is the mathematical statement only and its admission is an analysis host that core-only Lean does not supply. If the ruling is read as covering the tier, removing the node is one hunk.
- Evidence:
  - The module fences physics readings and lists the smooth tier as OPEN (`fm/lean/Math/WitnessedDifference/DiscreteNoetherLadder.lean:22`): "a Noether theorem for smooth systems or any reading of the integers as physical quantities."
  - The smooth tier needs an analysis library and is not stated (`fm/lean/Math/WitnessedDifference/DiscreteNoetherLadder.lean:24`): "stays OPEN: it needs an analysis library and is not stated."
  - What is carried: the integer charge is constant under invariance and stationarity (`fm/lean/Math/WitnessedDifference/DiscreteNoetherLadder.lean:371`, `charge_const`): "theorem charge_const (L : Expr) (ξ : P → P) (hinv : Invariant L ξ)"
  - Legacy source: the smooth tier is OPEN by the author's choice of no analysis library (`19L57G1@217130a:research/conservation_ladder/CLAIMS.md:37`, `CL-14`): "that tier needs a separate, explicitly approved package"
  - PLAN keeps physics readings NONCLAIM and carries finite Int identities only (`research/integration/legacy_2026-11-09/PLAN.md:247`): "They stay NONCLAIM per WDP-CH05-N03. Only finite Int identities are carried."
  - OWE-10 admission is infinite_completion_admission, on simplicial cohomology and dyadic towers (`dag/derivation_dag.json`, `OWE-10`): "infinite projective/continuum completion explicit owed admissions"

## 3. Merged (5)

### P05-Y2

- Carried by: `OWE-39` (V01a-stake-weaker-than-uniform)
- Why one discharge settles it: Y-2 asks whether a stake that is not uniform can make carrying a demand invariant under the regime isomorphism; the merged module records the same question from the other side (whether a condition weaker than Uniform suffices for hasDemand_iso_of_uniform). A single characterisation of the stakes for which HasDemand is isomorphism-invariant settles both.
- Evidence:
  - Legacy Y-2 states necessity of uniformity as open and priced after X-1 (`19L57G1:research/second_iso/STATUS.md:181`, `Y-2`): "Whether a stake that is not uniform"
  - Legacy ledger row ISO-NECESSITY is OPEN with a named candidate stake (`19L57G1:research/second_iso/CLAIM_LEDGER.md:70`, `ISO-NECESSITY`): "... is OPEN. The candidate named, and not ..."
  - Omega records the same question as OPEN (`fm/lean/WitnessedDifference/RungIso.lean:164`, `hasDemand_iso_of_uniform`): "whether a condition on the stake weaker than 'Uniform'"
  - Omega carries sufficiency of Uniform and of LabelPreserved for the forward direction (`fm/lean/WitnessedDifference/RungIso.lean:1125`, `hasDemand_iso_of_uniform`): "theorem hasDemand_iso_of_uniform (hu : Uniform S)"
  - Omega carries a fixture that first-count equality fails for a non-uniform stake (`fm/lean/WitnessedDifference/RungIso.lean:1984`, `first_count_needs_uniform`): "theorem first_count_needs_uniform :"
  - Wave report lists the weaker-than-Uniform question as OPEN (`research/integration/legacy_2026-11-09/WAVE2_REPORT.md:56`, `RungIso`): "Whether a stake condition weaker than Uniform suffices stays OPEN."

### P12-probe-acquisition-owed-cells

- Carried by: `OWE-18` (P01-closure-evaluator-sufficiency), `OWE-19` (P02-at-most-N-count)
- Why one discharge settles it: The unit slice names four results. Two are open cells: AI-18o (an evaluator computed from any partition-fixing transcript, the converse of acquires_implies_fixes) and AI-19o (the at-most-N count). One is a theorem, and the fourth (acquisition game values, n <= 6) is a finite check, not an owed item. Each open cell has its own node, so this umbrella candidate has no item of its own.
- Existing OWED nodes checked: OWE-07 is about internal witness acquisition on carriers, not partition-fixing transcripts; not a duplicate.
- Integration note: Two cells, two nodes, two discharges: AI-18o is the P01 node and AI-19o is the P02 node. The view-count bound that ProbeAcquisition.lean:46-49 and :69-71 also lists as open is a legacy theorem row (AI-17) that needs the sealed pQ; it is a port gap, not an owed legacy item, and has no node.
- Evidence:
  - Unit slice lists the four results incl. AI-18o and AI-19o (`research/integration/legacy_2026-11-09/units/L57-research-00.map.json:proposed_slices[3]`): "OWED nodes for AI-18o (closure-evaluator sufficiency) and AI-19o (at-most-N count)"
  - AI-18o is the sufficiency half: an evaluator computed from a partition-fixing transcript (`19L57G1:research/actor_institution/CLAIMS.md:41`): "an evaluator computed from any partition-fixing transcript that is sharp for every consistent actor"
  - AI-19o is the at-most-N count (`19L57G1:research/actor_institution/CLAIMS.md:44`): "the "at most N" count for every n"
  - Omega lists the converse as OPEN/OWED (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean:69`): "OPEN/OWED: converse of 'acquires_implies_fixes'"

### P15-genesis-continuation

- Carried by: `OWE-21` (P04-X1-demand-decision), `OWE-39` (V01a-stake-weaker-than-uniform), `OWE-22` (P06-Y4), `OWE-23` (P07-G3), `OWE-24` (P08-G5), `OWE-25` (P09-G6)
- Why one discharge settles it: The slice L57-research-19#5 is an umbrella: it lists the obligations X-1, Y-2, Y-4, G-3, G-5, G-6 (keys P04 to P09, each decided by its own record) and also corrects stale text of DER-72 and DER-74, which is a ledger edit and not an OWED node. There is no separate item left once P04 to P09 are decided. Not checked: whether any sixth item exists in the source beyond those six (read here: STATUS items X-1, Y-2, Y-4, G-3, G-5, G-6 only).
- Existing OWED nodes checked: None applies: the umbrella has no statement of its own.
- Integration note: P05 resolves through the V01a node. Leftovers of the same unit results that the plan does not list and that are not decided here: second_iso Y-1 and Y-3, second_engine G-1, G-2, G-7, G-8, G-9, second_index X-2 and later (research/integration/legacy_2026-11-09/units/L57-research-19.map.json). They are listed in the wave report under what remains.
- Evidence:
  - Slice goal lists the six obligations and the stale-text correction (`research/integration/legacy_2026-11-09/units/L57-research-19.map.json:proposed_slices[5]`): "add OWED rows for X-1 (demand decision), Y-2, Y-4, G-3, G-5, G-6"
  - Verification keeps the slice and names the six (`research/integration/legacy_2026-11-09/units/L57-research-19.verify.json:slice_notes[5]`): "OWED rows for X-1,Y-2,Y-4,G-3,G-5,G-6 are justified"
  - Plan lists the same six under the OWED-node work (`research/integration/legacy_2026-11-09/PLAN.md:167`): "X-1 demand decision, Y-2, Y-4, G-3, G-5, G-6"

### W04-acquires-implies-fixes-converse

- Carried by: `OWE-18` (P01-closure-evaluator-sufficiency)
- Why one discharge settles it: One discharge (a core Lean theorem that a transcript fixing the partition yields an evaluator sharp for every consistent actor) settles both, so they are one item. Merge, keep the node under P01 and cite DER-122 there.
- Existing OWED nodes checked: OWE-07 (operational internal witness acquisition) and OWE-13 (multi-round rule acquisition) concern acquisition of rules by the system, not this transcript-to-evaluator statement over equality probes; not duplicates.
- Evidence:
  - Omega carries the necessity half only and lists the converse as OPEN/OWED (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean:69`, `acquires_implies_fixes`): "OPEN/OWED: converse of 'acquires_implies_fixes' (an evaluator computed from a partition-fixing transcript)"
  - Carried direction: sharp evaluator for every consistent actor gives Fixes (`fm/lean/Math/WitnessedDifference/ProbeAcquisition.lean:517`, `acquires_implies_fixes`): "theorem acquires_implies_fixes (n : Nat) (T : Tr) (E : Eval) (hyp : ∀ p, Consistent T p → Sharp n E p) : Fixes n T"
  - Legacy status line labels the converse AI-18o (`19L57G1:textbook/institutions/units/15_fixing_a_partition_and_the_promised_count_refutation.md:25`): "open ('AI-18o': constructive converse of 'acquires_implies_fixes' in Lean;"
  - Legacy says the converse is checked in Python for n <= 4 and remains an open Lean target AI-18o (`19L57G1:textbook/institutions/units/15_fixing_a_partition_and_the_promised_count_refutation.md:325`): "remains an open Lean target ('AI-18o')"
  - PLAN.md lists closure-evaluator sufficiency (AI-18o) as a wave 4 item (`research/integration/legacy_2026-11-09/PLAN.md:164`): "closure-evaluator sufficiency (AI-18o)"

### W05-E6

- Carried by: `OWE-23` (P07-G3)
- Why one discharge settles it: The node for P07-G3 owes the readings of the stake rules E2, E5, E6, E7 and E9 and their invariance under regime isomorphism; its discharge includes rule E6, so a discharge of that node settles this item.
- Existing OWED nodes checked: OWE-05, OWE-06 (genesis to window bridges) concern pre-genesis and window selection, not an invariance cell of a stake rule; OWE-09 and OWE-10 are about cochain weights and profile preorders on other carriers. None is a duplicate.
- Evidence:
  - GenesisIsoTransport: E6 has no reading and no result (`fm/lean/WitnessedDifference/GenesisIsoTransport.lean:95`, `readings_cover_orbit_cells`): "'E6' stays OPEN: it has no reading here and this module states no result about it."
  - Decided: of the rules reading pair orbits, those with a reading are E3, E4 and the one without is E6 (`fm/lean/WitnessedDifference/GenesisIsoTransport.lean:341`, `readings_cover_orbit_cells`): "the one without is 'E6'. The rule 'E6' has no reading and no result in this module."
  - WdpBatch9: E3, E4, E6 not checked invariant, remain open at transport replay (`fm/lean/WitnessedDifference/WdpBatch9.lean:348`, `rung2b_stake_menu_no_member_both_invariant_and_two_kinded`): "3 ('E3, E4, E6') read pair orbits and remain open at transport replay"
  - E6 is the only rule that reads two observables (profile size, pair-orbit membership) (`fm/lean/WitnessedDifference/WdpBatch9.lean:365`, `stake_rule_observables_census`): "'E6' is the only rule that reads two observables, every other rule reads one"
  - WAVE2_REPORT.md section 3, entry on the observable tables: E6 stays OPEN (`research/integration/legacy_2026-11-09/WAVE2_REPORT.md:57`): "E6 stays OPEN."
  - Legacy rule: E6 labels SAME when the pair is in one orbit and the profile sizes are equal, else FREE (`19L57G1:research/second_stake/rules.py:96`, `_e6`): "selected = one_orbit(regime, i, j) and profile_size(regime, i) == profile_size(regime, j)"
  - Legacy status: E6 OPEN, 1,345,706 transport cases priced, target labels not exhaustively replayed (`19L57G1:research/second_stake/STATUS.md:87`): "E6 | OPEN | 3,695 source pairs computed; 1,345,706 transport cases priced; target labels not exhaustively replayed"
  - Search: profile does not appear in RungIso beyond a docstring citation, so profile-size invariance under Iso is not checked here (`fm/lean/WitnessedDifference/RungIso.lean:20`): "SecondProfile/Carry.lean"

## 4. Already settled (2)

### P14-G1-local-class-and-G3-G4

- What Omega carries: G1 local-class exclusion is carried in restated form: g1_class_exclusion in LocalStrategyCapacity states, for a radius-d strategy with a finite declaration over k colours, failure to clear from the threshold on, not Clears and not IdentityGrade; the source conjuncts on Fires and on the recurring import are not carried (module differences 6 to 8). No new node; the module docstring already narrows OWE-07 and OWE-13 by it.
- Evidence:
  - G1 class exclusion carried, scoped to members of the class (`fm/lean/LocalStrategyCapacity.lean:660`, `g1_class_exclusion`): "not Clears S and not IdentityGrade S, for FiniteDeclaration k S"
  - The refuted G3 implication is carried as a Lean statement (`fm/lean/LocalStrategyCapacity.lean:1005`, `clears_does_not_imply_not_fires`): "exists S : LocalStrategy 0, Clears S /\ forall n, 3 <= n -> exists i j, BaseObstructed n i j ..."
  - Module says OWE-07 and OWE-13 stay OWED and are narrowed by the excluded class (`fm/lean/LocalStrategyCapacity.lean:173`): "The module narrows both by excluding one declared class"
  - Source G3 ledger row: counterexample to the implication, missing state-transition hypothesis (`19L57G1:research/g1_local_class/CLAIM_LEDGER.md:82`, `G1-LC-G3`): "Missing hypothesis: a state-transition semantics"

### P16-Z1-R1X-X

- What Omega carries: Split. Z-1 (element count across the isomorphism): the source itself says the count is an invariant only of duplicate-free regimes; Omega carries it for clean regimes (size_iso), for regimes reached from one base without cleanness (elems_iso_of_reach), and carries a countermodel for the Boolean reading (bool_cleanness_lacks_wf). Not checked: whether those cover every regime the source's Z-1 asks about; for regimes that are neither clean nor reached from a common base no statement was opened. R1-X and X are split off as P16b-R1X and P16c-X (drop).
- Integration note: Further carried evidence found in review: clean_replay, no_return_to_class and the fixtures insts_need_nodup, rules_need_nodup, reqs_need_nodup in RungIso. Not checked: regimes that are neither clean nor reached from a common base.
- Evidence:
  - Source Z-1 and its obstacle: invariant only of duplicate-free regimes (`19L57G1:research/second_symmetry/STATUS.md:178`): "the count is an invariant only of duplicate-free regimes"
  - Omega: two clean regimes related by Iso have one element count (`fm/lean/WitnessedDifference/RungIso.lean:740`, `size_iso`): "rungElems r = rungElems s, for Clean r, Clean s, Iso r s"
  - Omega: regimes reached from one base, no cleanness, related by Iso have one element count (`fm/lean/WitnessedDifference/RungRoundCounts.lean:1042`, `elems_iso_of_reach`): "rungElems r = rungElems r'"
  - Omega: Boolean cleanness does not suffice; two related regimes with different counts (`fm/lean/WitnessedDifference/RungIso.lean:870`, `bool_cleanness_lacks_wf`): "Nonempty (Iso instOutside instOnce) /\ rungElems instOutside != rungElems instOnce"

## 5. Dropped (6)

### P13-fresh-total-identity

- Reason: FC-17 asks that the fresh-total identities hold at every part count; the unit verification says it is the classical sum-of-primitive-roots (Moebius) identity and that an OWE node conflicts with Omega's NOT_CARRIED ruling for classical number theory. The ruling is written in the plan section 5 and in the programme claim ledger rows R-MOBIUS and R-REDHEFFER. Not checked: whether FC-17 is statement-level equivalent to row R-MOBIUS (that row is about the divisor recurrence); only the unit verification asserts the link. Record it as an external theorem in a ledger, not as a node.
- Integration note: Ruling: research/integration/legacy_2026-11-09/PLAN.md:230 names FC-17 and FC-19 as classical and says to record them in the ledger, not as OWED. The legacy status of FC-17 is CONJECTURE with bounded evidence (19L57G1 research/fresh_characters/CLAIM_LEDGER.md:29); the ledger records it as such and does not assert the identity. Not re-checked here: the identification of FC-17 with the classical primitive-root sum.
- Evidence:
  - Source row: conjecture, support exhaustive to 60, direct to 600, kernel-decided to 20 (`19L57G1:research/fresh_characters/CLAIM_LEDGER.md:29`): "FC-17 | CONJECTURE | The two identities of FC-14 hold at every part count"
  - Unit verification: slice keep=false, classical number theory conflicts with NOT_CARRIED ruling (`research/integration/legacy_2026-11-09/units/L57-research-07.verify.json:slice_notes[2]`): "conflicts with Omega's NOT_CARRIED ruling"
  - Programme ledger row R-MOBIUS is NOT_CARRIED (`atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md:920`, `R-MOBIUS`): "Classical number theory (Moebius recurrence); outside the finite obstruction calculus"
  - Plan section 5 lists classical number theory as reference only (`research/integration/legacy_2026-11-09/PLAN.md:248`): "Classical number theory (Moebius, Mertens, Redheffer). These are external theorems under the R-MOBIUS/R-REDHEFFER NOT_CARRIED rulings."

### P14b-G3

- Reason: G3 as proposed (clearing implies no inherited firing) is refuted for the current predicates by the carried clears_does_not_imply_not_fires (fm/lean/LocalStrategyCapacity.lean:1002-1012). What remains in the source is a conjecture that lacks a state-transition hypothesis (19L57G1 research/g1_local_class/CLAIM_LEDGER.md:82-93) and has no definite statement at the pin, so there is nothing to state as owed. Recorded as dropped, not as settled.
- Integration note: Split from the P14 record at review.
- Evidence:
  - G1 class exclusion carried, scoped to members of the class (`fm/lean/LocalStrategyCapacity.lean:660`, `g1_class_exclusion`): "not Clears S and not IdentityGrade S, for FiniteDeclaration k S"
  - The refuted G3 implication is carried as a Lean statement (`fm/lean/LocalStrategyCapacity.lean:1005`, `clears_does_not_imply_not_fires`): "exists S : LocalStrategy 0, Clears S /\ forall n, 3 <= n -> exists i j, BaseObstructed n i j ..."
  - Module says OWE-07 and OWE-13 stay OWED and are narrowed by the excluded class (`fm/lean/LocalStrategyCapacity.lean:173`): "The module narrows both by excluding one declared class"
  - Source G3 ledger row: counterexample to the implication, missing state-transition hypothesis (`19L57G1:research/g1_local_class/CLAIM_LEDGER.md:82`, `G1-LC-G3`): "Missing hypothesis: a state-transition semantics"

### P14c-G4

- Reason: G4 is a chain-pair-to-engine correspondence for Challenge-3 minima (mu1/mu2 over the engine); the source withdrew its finite 455-pair claim because the loop never passed a chain pair to the engine. It is only statable on the sealed responder, which plan section 5 puts out of scope.
- Evidence:
  - Source: G4 remains a conjecture, no chain correspondence computed (`19L57G1:research/g1_local_class/CLAIM_LEDGER.md:95`, `G1-LC-G4`): "the former 455-pair computation never passed its enumerated chain pair to the engine"
  - Plan section 5: censuses depending on the sealed responder, mu1/mu2 are reference only (`research/integration/legacy_2026-11-09/PLAN.md:246`): "Censuses that depend on the sealed responder, mu1/mu2 and the canonical key"

### P16b-R1X

- Reason: R1-X bets on a four-item bound for accepted minima of the stream rectangle; it is a pending finite computation (not a Lean statement) over the sealed responder's accepted minima. Plan section 5 puts the 1,680 stream minima out of scope.
- Evidence:
  - Source: R1-X pending, bound of four items not computed (`19L57G1:research/second_stream/STATUS.md:214`): "R1-X bets on a bound of **four** items, which this rung does not compute"
  - Plan section 5 puts the stream minima out of scope (`research/integration/legacy_2026-11-09/PLAN.md:246`): "the engine probe and the 1,680 stream minima"

### P16c-X

- Reason: X asks whether the nine four-data survivors keep their dispositions at five data; it needs the five-data rectangle, a separately frozen run of accepted responses and re-labels, i.e. a census on the sealed engine, and it is a pending finite computation, not a theorem statement. Plan section 5 puts such censuses out of scope. Uncertain: dispositions are stated in the source through 'accepted responses', read here as engine-dependent but did not trace to the runner.
- Evidence:
  - Source: X pending, needs the five-data rectangle as one separately frozen run (`19L57G1:research/second_stake/STATUS.md:212`): "X needs the five-data rectangle, priced as one separately frozen run"
  - Source table rows are scored through accepted responses and re-labels (`19L57G1:research/second_stake/STATUS.md:191`): "E4 accepted responses answer apart and same, with 683 re-labels"
  - Plan section 5 puts censuses on the sealed responder out of scope (`research/integration/legacy_2026-11-09/PLAN.md:246`): "Censuses that depend on the sealed responder, mu1/mu2 and the canonical key"

### W06b-NB17

- Reason: NB-17 asks for the read-back of the X310 pipeline carrier and of the G012 codec into native paths. PLAN.md section 5 classes x300/x310 and g012 as toy operational records (REFERENCE only: tautological or postulated, cite overclaims only), and the legacy placement file itself marks the x310 tree as reference and says its partial codecs are not a general bridge. Their carrier is not carried in Omega, so there is nothing to read back into; dropped as not an open mathematical item for Omega. A search of NB-12 style read-back in the sealed passage is outside scope (the passage is not in lean4/).
- Integration note: WAVE3_REPORT.md:109 lists NB-17 beside NB-15 among items that deserve a node; the drop rests on the class ruling at PLAN.md:245 (the records NB-17 reads back are REFERENCE only).
- Evidence:
  - PLAN.md section 5 REFERENCE only: toy operational records include g012 and x300/x310 (`research/integration/legacy_2026-11-09/PLAN.md:245`): "Toy operational records: P200-P204, P209 tables, g001/g012/g013/g015/g018, x300/x310 ... They are tautological or postulated. Cite their overclaims only."
  - PLAN.md: x300/x310 are rfl; g012 is 1459 = 1459 (`research/integration/legacy_2026-11-09/PLAN.md:222`): "x300/x310 are rfl, and x302 axiom_immutability never mentions its subject."
  - Legacy claims table: NB-17 OPEN, read-back of X310 carrier and G012 codec (`19L57G1:research/native_bridge/CLAIMS.md:26`): "Read-back of the X310 pipeline carrier and of the G012 codec into native paths."
  - Legacy placement review lists x310 as reference (`19L57G1:textbook/audit/RESEARCH_PLACEMENT_2026-11-01.md:140`): "partial codecs and metadata are not proof of a general bridge"

## 6. Judgment calls a reader may want to reverse

- `OWE-43` (de Bruijn graph construction for the capacity matching bound) is kept as an OWED admission. `PLAN.md:229` says to record TT-07o as an external theorem and not as DERIVED; an OWED admission of the external theorem is one reading of that line. Removing the node is one hunk.
- `OWE-46` (smooth tier of the conservation ladder) is kept with its mathematical statement only. It sits close to the plan section 5 ruling on physics readings; no ruling names it.
- P13-fresh-total-identity is dropped because `PLAN.md:230` names FC-17 and FC-19 as classical and says to record them in the ledger, not as OWED. The legacy status of FC-17 is CONJECTURE with bounded evidence, and the ledger records it that way.
- W06b-NB17 is dropped under the class ruling at `PLAN.md:245`, although `WAVE3_REPORT.md:109` lists NB-17 beside NB-15 among items that deserve a node.
- Items of the same legacy units that no plan line lists and that this table does not decide: second_iso Y-1 and Y-3; second_engine G-1, G-2, G-7, G-8, G-9; second_index X-2 and later. They are listed in `WAVE4_REPORT.md` under what remains.
