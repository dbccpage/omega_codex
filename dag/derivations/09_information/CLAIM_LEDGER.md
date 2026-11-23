# Claim Ledger · Stage 09 · Information, Fisher Geometry, LGGR Volume I & F2 Calculus

- **Folder Path**: `dag/derivations/09_information/`
- **Place in the Derivation**: Rung 5–7 (Cross-incidence identity, discrete Fisher information, LGGR Volume I E1–E18/F2–F5 derivations, and decoder minimax)
- **Canonical Reading Entry**: [`dag/derivations/09_information/incidence_identity.md`](incidence_identity.md)
- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_100_coloured_window_capacity_local_strategy_class.md` in `09_information` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`. (concrete example: `der_100_coloured_window_capacity_local_strategy_class.md`)
- **Primary DAG Claims Covered**: 181 (`DERIVED`: 57, `OWED`: 124; status details: `DERIVED_CONDITIONALLY`: 5, `DISCHARGED_PROOF_OBLIGATION`: 112, `LEAN4_AND_RUST_VERIFIED`: 48, `LEAN4_VERIFIED`: 2, `OPEN_PROOF_OBLIGATION`: 12, `RUST_VERIFIED`: 2)

## File Inventory Summary

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 103 |
| `executable_check` | 6 |
| `fixture` | 33 |
| `receipt` | 729 |
| `review` | 31 |
| `source_material` | 122 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 998 |
| `historical_intake` | 16 |
| `recovered_source` | 10 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/09_information/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `DER-167` · Bounded census: sharp observers, family knowledge on 3-4 points, window-distinct colourings for k<=4, d<=2

- **Code**: `FINITE-COMPUTATION-SHARP-OBSERVER-KNOWLEDGE-AND-WINDOW-CAPACITY-CENSUS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  FINITE_COMPUTATION. Enumerated: (1) on carriers of 3 and 4 points, every table (27 and 256), every observer of 1 view (3 points) and 2 views (3 and 4 points); resolution census (an actor has a sharp m-view observer exactly when it has at most 2^m fibres: 0 disagreements on 27, 256 and 256 tables, the bit observer of the fibre index sharp in 21, 88 and 256 cases); absolute observers (adequacy over every table against 'all distinct pairs separated': 0 violations, 0 of 8 one-view observers on 3 points and 24 of 256 two-view observers on 4 points absolute); sharp iff sufficient and consistent (0 violations in 216, 1728 and 65536 observer-by-actor cases; sufficient and not sharp 18, 612, 11664; consistent and not sufficient 84, 312, 11664); actors sharply observed by one observer share a partition (2196 and 108928 ordered pairs of actors counted with the diagonal, summed over observers; 153 and 5056 ordered same-partition pairs of tables, diagonal included; 0 violations). (2) Over the 11 families of at most 2 questions from a pool of 4 on 4 points (44 family-question cases, 24 known) and on 3 points (44 cases, 29 known), and over all 27 tables as questions on 3 points (297 cases, 123 known): knowledge against witness-of-ignorance and information stationarity, member knowledge, monotonicity (55, 66 and 243 known-case pairs), closure under composition and inertness of adjoining a known question: 0 violations. (3) Window-distinct colourings: for each of the 12 pairs (k, d) with k<=4, d<=2 (k^(2d+1)<=1100) a list of k^(2d+1)+2d+1 positions (lengths 2, 4, 6, 3, 11, 37, 4, 30, 248, 5, 67, 1029; a length counts list positions and equals the chain length n of the Lean statements, whose carrier {0, ..., n} has one further point that no deep window reads) whose interior radius-d windows are pairwise distinct, checked by independent slicing, 1410 windows in all; one more position and a colouring with one repeated window are refused; at n = k^(2d+1)+2d+2 exhaustive search over 8454 colourings for (1,0),(1,1),(1,2),(2,0),(3,0),(4,0),(2,1) finds none with distinct windows. These constructions are finite evidence at the tested sizes only; the general statement is not claimed. Cost measure: observer-by-actor, family-by-question and colouring cases examined, 208646 in all (a count of cases, not a bound on work). The census tables are finite computation, not conclusions of any Lean theorem, and the ten shared DER-101 theorem links do not carry them; Part 1 has no Lean counterpart. The knowledge counts instantiate theorems of DER-101 (knows_member, knows_mono, knows_comp, not_knows_iff_witness, knows_iff_information_eq, information_append_of_knows, information_lt_of_not_knows, information_mono, information_le_carrier, aggregates_inert_knows) and the capacity counts use, from DER-100 in lean4/LocalStrategyCapacity.lean (outside the listed module of this node), colour_window_collision with the fixture radius_one_separates_below_threshold (capacity_bound adds a window-local view, which the census does not have); no merged Lean module was found by the searches recorded for the view-list sharp and absolute observers. A pass does not show any statement for other carriers, view counts, pools or (k, d), nor the general exactness of k^(2d+1)+2d+2. Source: research/two_theorems/model.py and research/two_theorems/CLAIMS.md at 19L57G1@217130a.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `DER-101` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The finite computation instantiates 10 statements of this module at a stated bound and extends none of them beyond it.*
  - `DER-100` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The finite computation instantiates 2 statements of this module at a stated bound and extends none of them beyond it.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.FamilyKnowledge` (`lean4/WitnessedDifference/FamilyKnowledge.lean`) and Rust implementation `code/rust/src/spine/information/family_knowledge.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: FINITE_COMPUTATION. Enumerated: (1) on carriers of 3 and 4 points, every table (27 and 256), every observer of 1 view (3 points) and 2 views (3 and 4 points); resolution census (an actor has a sharp m-view observer exactly when it has at most 2^m fibres: 0 disagreements on 27, 256 and 256 tables, the bit observer of the fibre index sharp in 21, 88 and 256 cases); absolute observers (adequacy over every table against 'all distinct pairs separated': 0 violations, 0 of 8 one-view observers on 3 points and 24 of 256 two-view observers on 4 points absolute); sharp iff sufficient and consistent (0 violations in 216, 1728 and 65536 observer-by-actor cases; sufficient and not sharp 18, 612, 11664; consistent and not sufficient 84, 312, 11664); actors sharply observed by one observer share a partition (2196 and 108928 ordered pairs of actors counted with the diagonal, summed over observers; 153 and 5056 ordered same-partition pairs of tables, diagonal included; 0 violations). (2) Over the 11 families of at most 2 questions from a pool of 4 on 4 points (44 family-question cases, 24 known) and on 3 points (44 cases, 29 known), and over all 27 tables as questions on 3 points (297 cases, 123 known): knowledge against witness-of-ignorance and information stationarity, member knowledge, monotonicity (55, 66 and 243 known-case pairs), closure under composition and inertness of adjoining a known question: 0 violations. (3) Window-distinct colourings: for each of the 12 pairs (k, d) with k<=4, d<=2 (k^(2d+1)<=1100) a list of k^(2d+1)+2d+1 positions (lengths 2, 4, 6, 3, 11, 37, 4, 30, 248, 5, 67, 1029; a length counts list positions and equals the chain length n of the Lean statements, whose carrier {0, ..., n} has one further point that no deep window reads) whose interior radius-d windows are pairwise distinct, checked by independent slicing, 1410 windows in all; one more position and a colouring with one repeated window are refused; at n = k^(2d+1)+2d+2 exhaustive search over 8454 colourings for (1,0),(1,1),(1,2),(2,0),(3,0),(4,0),(2,1) finds none with distinct windows. These constructions are finite evidence at the tested sizes only; the general statement is not claimed. Cost measure: observer-by-actor, family-by-question and colouring cases examined, 208646 in all (a count of cases, not a bound on work). The census tables are finite computation, not conclusions of any Lean theorem, and the ten shared DER-101 theorem links do not carry them; Part 1 has no Lean counterpart. The knowledge counts instantiate theorems of DER-101 (knows_member, knows_mono, knows_comp, not_knows_iff_witness, knows_iff_information_eq, information_append_of_knows, information_lt_of_not_knows, information_mono, information_le_carrier, aggregates_inert_knows) and the capacity counts use, from DER-100 in lean4/LocalStrategyCapacity.lean (outside the listed module of this node), colour_window_collision with the fixture radius_one_separates_below_threshold (capacity_bound adds a window-local view, which the census does not have); no merged Lean module was found by the searches recorded for the view-list sharp and absolute observers. A pass does not show any statement for other carriers, view counts, pools or (k, d), nor the general exactness of k^(2d+1)+2d+2. Source: research/two_theorems/model.py and research/two_theorems/CLAIMS.md at 19L57G1@217130a.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (10)**: `knows_member`, `knows_mono`, `knows_comp`, `not_knows_iff_witness`, `knows_iff_information_eq`, `information_append_of_knows`, `information_lt_of_not_knows`, `information_mono`, `information_le_carrier`, `aggregates_inert_knows`
  - **Lean verification receipt**: `dag/derivations/09_information/evidence/lean_receipts/wdp_family_knowledge_verification.json`
  - **Executable Rust checks (3)**: `code/rust/src/checks/checks_g05/src/bin/check_sharp_observer_census.rs`, `code/rust/src/checks/checks_g05/tests/test_check_sharp_observer_census.rs`, `code/rust/tests/spine/information.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_REPORT.md`, `dag/derivations/09_information/der_167_sharp_observer_knowledge_window_capacity_census.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/FamilyKnowledge.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-171` · Bounded census (n <= 6): exact equality-probe game values for all, exactly-N and at-most-N class families

- **Code**: `FINITE-COMPUTATION-PROBE-ACQUISITION-CENSUS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  FINITE_COMPUTATION. Exhaustive minimax, partitions of n <= 6 points; task: determine the partition; comparison class: adaptive pair-equality probe strategies; cost: probes, worst case. Script cost: 320200 consistent-family states visited by the bitmask minimax (plus 95571 states of a second transcript recursion, sharing the partition generator, for n <= 5; 35 families, 0 disagreements). Family of all partitions: values 0,1,3,6,10,15 for n = 1..6, equal to n(n-1)/2 at every n <= 6. Family exactly N classes: value 0 at n = N for each N from 2 to 6 (one partition in the family), which differs from the promised count N(N-1)/2; the Lean module decides n = N = 2 only and the other cells are finite observations of this script; for N < n <= 6 it equals N(N-1)/2 + (n-N)(N-1). Family at most N classes: values for all 1 <= N <= n <= 6; the table equals N(N-1)/2 + (n-N)(N-1) in all 21 cells with n <= 6, an observation at this bound, no closed form asserted. Negative cases refused: a complete table one probe short leaves two partitions; every fixed probe order of fewer than 3 probes at n = 3 leaves a pair the merge partition separates; the two-member family needs one probe. Object difference: here acquisition is a partition-fixing criterion (actor = its partition, at most one consistent partition); the module states Sharp evaluators computed by a rule from a transcript and records the converse from fixing to an evaluator as open. These tables are finite computation, not conclusions of the three shared DER-122 theorems; the counts instantiate uncovered_pair, lower_bound and empty_transcript_fixes_nothing of node DER-122; the other seven module theorems, about Sharp evaluators or information, are related, not instantiated. A pass does not show any value for n >= 7, any closed form for the at-most or exactly-N families, or the statement for every n. Source: 19L57G1@217130a (research/actor_institution/model.py, verify.py, CLAIMS.md, RECEIPT.md, input.json, tests/test_model.py), as recorded in the docstring of the historical Python census script check_probe_acquisition_census.py at omega_codex c4247148381623c7006717dd558b4b81ae74f9e1 (its Rust port is code/rust/src/checks/checks_g07/src/bin/check_probe_acquisition_census.rs).
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `DER-122` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The finite computation instantiates 3 statements of this module at a stated bound and extends none of them beyond it.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name S5_additive_cost_target.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ProbeAcquisition` (`lean4/WitnessedDifference/ProbeAcquisition.lean`) and Rust implementation `code/rust/src/spine/information/probe_acquisition.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: FINITE_COMPUTATION. Exhaustive minimax, partitions of n <= 6 points; task: determine the partition; comparison class: adaptive pair-equality probe strategies; cost: probes, worst case. Script cost: 320200 consistent-family states visited by the bitmask minimax (plus 95571 states of a second transcript recursion, sharing the partition generator, for n <= 5; 35 families, 0 disagreements). Family of all partitions: values 0,1,3,6,10,15 for n = 1..6, equal to n(n-1)/2 at every n <= 6. Family exactly N classes: value 0 at n = N for each N from 2 to 6 (one partition in the family), which differs from the promised count N(N-1)/2; the Lean module decides n = N = 2 only and the other cells are finite observations of this script; for N < n <= 6 it equals N(N-1)/2 + (n-N)(N-1). Family at most N classes: values for all 1 <= N <= n <= 6; the table equals N(N-1)/2 + (n-N)(N-1) in all 21 cells with n <= 6, an observation at this bound, no closed form asserted. Negative cases refused: a complete table one probe short leaves two partitions; every fixed probe order of fewer than 3 probes at n = 3 leaves a pair the merge partition separates; the two-member family needs one probe. Object difference: here acquisition is a partition-fixing criterion (actor = its partition, at most one consistent partition); the module states Sharp evaluators computed by a rule from a transcript and records the converse from fixing to an evaluator as open. These tables are finite computation, not conclusions of the three shared DER-122 theorems; the counts instantiate uncovered_pair, lower_bound and empty_transcript_fixes_nothing of node DER-122; the other seven module theorems, about Sharp evaluators or information, are related, not instantiated. A pass does not show any value for n >= 7, any closed form for the at-most or exactly-N families, or the statement for every n. Source: 19L57G1@217130a (research/actor_institution/model.py, verify.py, CLAIMS.md, RECEIPT.md, input.json, tests/test_model.py), as recorded in the docstring of the historical Python census script check_probe_acquisition_census.py at omega_codex c4247148381623c7006717dd558b4b81ae74f9e1 (its Rust port is code/rust/src/checks/checks_g07/src/bin/check_probe_acquisition_census.rs).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `uncovered_pair`, `lower_bound`, `empty_transcript_fixes_nothing`
  - **Lean verification receipt**: `dag/derivations/09_information/evidence/lean_receipts/wdp_probe_acquisition_verification.json`
  - **Executable Rust checks (3)**: `code/rust/src/checks/checks_g07/src/bin/check_probe_acquisition_census.rs`, `code/rust/src/checks/checks_g07/tests/test_check_probe_acquisition_census.rs`, `code/rust/tests/spine/information.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_REPORT.md`, `dag/derivations/09_information/der_171_probe_acquisition_census.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/ProbeAcquisition.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-18` · Evaluator computed from a partition-fixing probe transcript, sharp for every consistent actor

- **Code**: `PROBE-ACQUISITION-TRANSCRIPT-EVALUATOR-CONVERSE` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-14801` · **Holds On (`holds_on`)**: `transcript_evaluator_converse_terms`
- **1. Statement and Terms (`holds_on`)**:
  Discharged constructively by DER-14801 (WitnessedDifference.TranscriptEvaluatorConverse, retiring transcript_evaluator_converse_terms on R4 as DISCHARGED_BY DER-14801): defines the structural-recursion component representative cls : Tr -> Nat -> Nat and closureEval T x y := decide (cls T x = cls T y) directly from the transcript without choosing a consistent actor, establishes closureEval_eq_true_iff_eqvSame, consistent_factors_cls, consistent_cls_of_consistent, fixes_implies_closureEval_acquires, closureEval_acquires_iff_fixes, fixes_iff_exists_sharp_eval, and fixesBool_iff_fixes for all n : Nat and T : Tr, and separates closureEval from raw sameT on chainTranscript3 and (< n)-restricted closure on bridgeTranscript2 across exhaustive n = 3 (27 transcripts) and n = 4 (729 transcripts) censuses. Source: 19L57G1@217130a research/actor_institution/CLAIMS.md rows AI-18c and AI-18o.
  *Terms required*: `transcript_evaluator_converse_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-122` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The module carries the necessity half and the complete-table case and lists the transcript-computed converse as open.*
  - `DER-14801` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Constructively discharges OWE-18 across all n and T via structural-recursion closureEval, retiring transcript_evaluator_converse_terms on R4.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`transcript_evaluator_converse_terms`) by `DER-14801` (`DER-14801` (`WitnessedDifference.TranscriptEvaluatorConverse`: `eqvSame_mono_cons`, `cls_congr_cons`, `cls_merges_head_true`, `cls_merges_mem_true`)). Retrieve `DER-14801` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged constructively by DER-14801 (WitnessedDifference.TranscriptEvaluatorConverse, retiring transcript_evaluator_converse_terms on R4 as DISCHARGED_BY DER-14801): defines the structural-recursion component representative cls : Tr -> Nat -> Nat and closureEval T x y := decide (cls T x = cls T y) directly from the transcript without choosing a consistent actor, establishes closureEval_eq_true_iff_eqvSame, consistent_factors_cls, consistent_cls_of_consistent, fixes_implies_closureEval_acquires, closureEval_acquires_iff_fixes, fixes_iff_exists_sharp_eval, and fixesBool_iff_fixes for all n : Nat and T : Tr, and separates closureEval from raw sameT on chainTranscript3 and (< n)-restricted closure on bridgeTranscript2 across exhaustive n = 3 (27 transcripts) and n = 4 (729 transcripts) censuses. Source: 19L57G1@217130a research/actor_institution/CLAIMS.md rows AI-18c and AI-18o.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-14801`
  - **Lean verification receipt**: `see discharging node(s) `DER-14801``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-14801`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`, `dag/derivations/09_information/owe_18_probe_acquisition_transcript_evaluator_converse.md`, `dag/derivations/witnessed_difference/der_14800_reasoning_gates_stage8.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`transcript_evaluator_converse_terms`) by `DER-14801`. Retrieve `DER-14801` for its exact statement, terms, and evidence.

---

### `OWE-19` · Probe acquisition count under an at-most-N-classes promise: N(N-1)/2 + (n-N)(N-1) for every n and N

- **Code**: `PROBE-ACQUISITION-AT-MOST-N-CLASSES-COUNT` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-14850` · **Holds On (`holds_on`)**: `at_most_n_probe_count_terms`
- **1. Statement and Terms (`holds_on`)**:
  Discharged constructively by DER-14850 (WitnessedDifference.AtMostNProbeCount, retiring at_most_n_probe_count_terms on R4 as DISCHARGED_BY DER-14850): defines cappedProbeProto paired with promise-aware cappedEval := closureEval (promiseCompleteTr N n T), establishing atMostNBound_eq_promisedCount, at_most_n_upper_bound, and exactly_n_upper_bound for all 1 <= N <= n together with the Chartrand-Geller matching adaptive lower bounds at_most_n_lower_bound and exactly_n_lower_bound_lt for 1 <= N < n (at_most_n_cost_exact, exactly_n_cost_exact), separating promise-blind closureEval at N = 2, n = 3 (closureEval_insufficient_at_n3_N2), and checking all 503 canonical partitions across 18 cells N = 1..4, n = N..6 (capped_proto_18_cell_census). Source: 19L57G1@217130a research/actor_institution/CLAIMS.md rows AI-19c and AI-19o.
  *Terms required*: `at_most_n_probe_count_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-122` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The merged module carries the unpromised cost and the exactly-N refutation at n = N = 2, and leaves the promised count for general n and N open.*
  - `DER-101` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The class count under a promise is read through the information of a family on the range carried in the family-knowledge module.*
  - `DER-14850` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Constructively discharges OWE-19 across all 1 <= N <= n (and N < n exact-N classes) via cappedProbeProto + cappedEval and Chartrand-Geller lower bounds, retiring at_most_n_probe_count_terms on R4.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`at_most_n_probe_count_terms`) by `DER-14850` (`DER-14850` (`WitnessedDifference.AtMostNProbeCount`: `atMostNBound_eq_promisedCount`, `atMostClasses_iff_information_le`, `atMostClasses_of_exactlyClasses`, `findIdxNat_lt_of_mem`)). Retrieve `DER-14850` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged constructively by DER-14850 (WitnessedDifference.AtMostNProbeCount, retiring at_most_n_probe_count_terms on R4 as DISCHARGED_BY DER-14850): defines cappedProbeProto paired with promise-aware cappedEval := closureEval (promiseCompleteTr N n T), establishing atMostNBound_eq_promisedCount, at_most_n_upper_bound, and exactly_n_upper_bound for all 1 <= N <= n together with the Chartrand-Geller matching adaptive lower bounds at_most_n_lower_bound and exactly_n_lower_bound_lt for 1 <= N < n (at_most_n_cost_exact, exactly_n_cost_exact), separating promise-blind closureEval at N = 2, n = 3 (closureEval_insufficient_at_n3_N2), and checking all 503 canonical partitions across 18 cells N = 1..4, n = N..6 (capped_proto_18_cell_census). Source: 19L57G1@217130a research/actor_institution/CLAIMS.md rows AI-19c and AI-19o.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-14850`
  - **Lean verification receipt**: `see discharging node(s) `DER-14850``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-14850`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`, `dag/derivations/09_information/owe_19_probe_acquisition_at_most_n_classes_count.md`, `dag/derivations/witnessed_difference/der_14850_learning_swarm_stage9.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`at_most_n_probe_count_terms`) by `DER-14850`. Retrieve `DER-14850` for its exact statement, terms, and evidence.

---

### `DER-364` · LGGR I B2: exact five-trace fixture with reused source proofs and rational rates

- **Code**: `LGGR-I-B2-EXACT-FIVE-TRACE-IMPORT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For exactly the ordered Boolean triples (1,1,1), (1,1,0), (1,1,0), (1,0,0), (0,1,0), retaining both occurrences of (1,1,0), the length is 5, local passes are 3, global passes are 1, the signed defect sum is -2, and the negative-defect count is 2. With local verdict e1 && e2 and defect eg - e1*e2, global count minus local count equals the defect sum. Dividing the four counts by the nonzero length 5 gives the exact Rat values LPR=3/5, GPR=1/5, mean defect=-2/5 and NGD=2/5. The standalone source leaf from LGGR commit 5a132051a6ca5f44eed0d3e72c964d524b04208f is copied byte for byte and its five count proofs are applied through checked definitional adapters to the DER-162 counters. Independent Rust computes the four local/global contingency cells and exact rational values, preserves the duplicate, refuses an empty denominator and checks explicit sign/denominator/NGD counterexamples. Formal distinction on one supplied fixture; no population estimate, performed benchmark, weighted path-composition claim or full Volume I import. Admissions: S0_lean_core_host, supplied Bool/List/Int/Rat data and verdicts; rates are explicit reduced Rat records with the sample length as denominator and certified coprimality. All source and adapter declarations have empty axiom sets. All LGGR sources remain in place.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core and supplied Bool/List/Int/Rat data are the declared host (S0_lean_core_host); all 22 imported and adapter declarations have empty axiom sets.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the existing EvalTriple carrier, local/global verdict functions, recursive counts and sumDelta; fixed-fixture count proofs are imported from the pinned LGGR source leaf.*
  - `DER-365` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *B2 adapters explicitly apply the five existing source count proofs after checked equality of the scalar and list representations.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIFiveTrace` (`lean4/WitnessedDifference/LggrIFiveTrace.lean`) and Rust implementation `code/rust/src/spine/information/lggr_five_trace.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For exactly the ordered Boolean triples (1,1,1), (1,1,0), (1,1,0), (1,0,0), (0,1,0), retaining both occurrences of (1,1,0), the length is 5, local passes are 3, global passes are 1, the signed defect sum is -2, and the negative-defect count is 2. With local verdict e1 && e2 and defect eg - e1*e2, global count minus local count equals the defect sum. Dividing the four counts by the nonzero length 5 gives the exact Rat values LPR=3/5, GPR=1/5, mean defect=-2/5 and NGD=2/5. The standalone source leaf from LGGR commit 5a132051a6ca5f44eed0d3e72c964d524b04208f is copied byte for byte and its five count proofs are applied through checked definitional adapters to the DER-162 counters. Independent Rust computes the four local/global contingency cells and exact rational values, preserves the duplicate, refuses an empty denominator and checks explicit sign/denominator/NGD counterexamples. Formal distinction on one supplied fixture; no population estimate, performed benchmark, weighted path-composition claim or full Volume I import. Admissions: S0_lean_core_host, supplied Bool/List/Int/Rat data and verdicts; rates are explicit reduced Rat records with the sample length as denominator and certified coprimality. All source and adapter declarations have empty axiom sets. All LGGR sources remain in place.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (15)**: `fixture_length`, `local_count_source`, `global_count_source`, `delta_sum_source`, `ngd_count_source`, `B2_phone_identity`, `B2b_phone_local_passes`, `B2c_phone_global_passes`, `B2d_phone_delta_sum`, `B2e_phone_ngd_count`, `B2_local_pass_rate`, `B2_global_pass_rate`, `B2_mean_defect`, `B2_negative_defect_rate`, `B2_exact_rates`
  - **Lean verification receipt**: `dag/derivations/09_information/der_364/evidence/lean_adapter.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_five_trace.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_364_lggr_i_b2_five_trace.md`, `dag/derivations/09_information/der_364/evidence/source_custody.json`, `dag/derivations/09_information/der_364/evidence/b2_comparison.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIFiveTrace.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-365` · LGGR I source leaf: retained Boolean witness and exact five-trace count proofs

- **Code**: `LGGR-I-B2-BYTE-PRESERVED-SOURCE-LEAF` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The byte-preserved standalone LGGR I source leaf at source revision 5a132051a6ca5f44eed0d3e72c964d524b04208f contains seven declarations under PaperAE004: the local-green/global-red Boolean witness, the three-valued Boolean defect range, and five proofs for the supplied five-trace fixture (local sum 3, global sum 1, defect sum -2, global-minus-local identity, negative-defect count 2). Each declaration re-elaborates under Lean 4.33.0 with an empty axiom set. This node owns the existing source leaf and its seven declarations; DER-364 owns the checked adapters to Omega counters, canonical rational rates and independent exact Rust comparison. The shared leaf is retained whole, with its original namespace, comments and proof terms. Scope is this supplied finite data and the stated Boolean range, not population rates or other Volume I claims. Admission: S0_lean_core_host plus the supplied Bool and Int presentation. The custody manifest binds the copied bytes to the source Git revision and preserves the published B2 aliases. No LGGR deletion is certified.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core and supplied Boolean/integer data host the preserved source proofs (S0_lean_core_host).*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIFiveTraceSource` (`lean4/WitnessedDifference/LggrIFiveTraceSource.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The byte-preserved standalone LGGR I source leaf at source revision 5a132051a6ca5f44eed0d3e72c964d524b04208f contains seven declarations under PaperAE004: the local-green/global-red Boolean witness, the three-valued Boolean defect range, and five proofs for the supplied five-trace fixture (local sum 3, global sum 1, defect sum -2, global-minus-local identity, negative-defect count 2). Each declaration re-elaborates under Lean 4.33.0 with an empty axiom set. This node owns the existing source leaf and its seven declarations; DER-364 owns the checked adapters to Omega counters, canonical rational rates and independent exact Rust comparison. The shared leaf is retained whole, with its original namespace, comments and proof terms. Scope is this supplied finite data and the stated Boolean range, not population rates or other Volume I claims. Admission: S0_lean_core_host plus the supplied Bool and Int presentation. The custody manifest binds the copied bytes to the source Git revision and preserves the published B2 aliases. No LGGR deletion is certified.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `local_green_global_red_counterexample`, `deltaEval_range`, `phone_local_sum`, `phone_global_sum`, `phone_delta_sum`, `phone_identity_global_minus_local`, `phone_negative_defect_count`
  - **Lean verification receipt**: `dag/derivations/09_information/der_364/evidence/lean_source.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/test_lggr_five_trace.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_365_lggr_i_source_leaf.md`, `dag/derivations/09_information/der_364/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIFiveTraceSource.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9101` · LGGR I C1: evaluated kernel composition on independent complete finite corpora

- **Code**: `LGGR-I-C1-INDEPENDENT-CORPUS-COMPOSITION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `path_amplitude_carrier`
- **1. Statement and Terms (`holds_on`)**:
  For an admitted AmpCarrier, a supplied boundary-slice split/concatenation equivalence G1, and independently supplied complete duplicate-free lists of full paths, boundaries and each dependent segment type, the global evaluated path sum equals the sum over boundaries of right and left evaluated segment-sum products, assuming G2 weight multiplication and G3 Boolean evaluator conjunction separately. The independent global list is shown to be a permutation of the generated Cartesian path list; equality of sums follows using existing PathSum sum_map, sum_flatMap, sum_mul and mul_sum proofs. G1 definitions and its equivalence proof are reused from LGGR 5a132051a6ca, with namespace relocation and explicit equivalence notation. The theorem is algebraic over the supplied carrier, not only an integer fixture; its concrete non-vacuity instance has two boundaries with different segment types and six independently ordered global paths. Rust checks G1 set equality with multiplicity and IDs before G2/G3, computes direct and factored exact rational sums independently, and refuses invalid weights and arithmetic overflow. All 256 integer/rational evaluator cases are compared with executable Lean. Admissions: S0_lean_core_host, path_amplitude_carrier, declared finite path types and exhaustive corpora, decidable equality on full paths, supplied weights/evaluators and the G1/G2/G3 laws. Real-exponential realization, operational corpus completeness and whole Volume I migration are not asserted. No LGGR deletion is certified.
  *Terms required*: `S0_lean_core_host`, `path_amplitude_carrier`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host.*
  - `OWE-118` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Existing AmpCarrier supplies finite additive and multiplicative laws; no action or physical interpretation is imported.*
  - `DER-344` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuse the generic finite-sum lemmas, not amp_compose or its fixed transition model.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIKernelComposition` (`lean4/WitnessedDifference/LggrIKernelComposition.lean`) and Rust implementation `code/rust/src/spine/information/lggr_kernel_composition.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `path_amplitude_carrier`) and upstream inputs without `Classical.choice` or `sorryAx`: For an admitted AmpCarrier, a supplied boundary-slice split/concatenation equivalence G1, and independently supplied complete duplicate-free lists of full paths, boundaries and each dependent segment type, the global evaluated path sum equals the sum over boundaries of right and left evaluated segment-sum products, assuming G2 weight multiplication and G3 Boolean evaluator conjunction separately. The independent global list is shown to be a permutation of the generated Cartesian path list; equality of sums follows using existing PathSum sum_map, sum_flatMap, sum_mul and mul_sum proofs. G1 definitions and its equivalence proof are reused from LGGR 5a132051a6ca, with namespace relocation and explicit equivalence notation. The theorem is algebraic over the supplied carrier, not only an integer fixture; its concrete non-vacuity instance has two boundaries with different segment types and six independently ordered global paths. Rust checks G1 set equality with multiplicity and IDs before G2/G3, computes direct and factored exact rational sums independently, and refuses invalid weights and arithmetic overflow. All 256 integer/rational evaluator cases are compared with executable Lean. Admissions: S0_lean_core_host, path_amplitude_carrier, declared finite path types and exhaustive corpora, decidable equality on full paths, supplied weights/evaluators and the G1/G2/G3 laws. Real-exponential realization, operational corpus completeness and whole Volume I migration are not asserted. No LGGR deletion is certified.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (13)**: `sigmaItems_nodup`, `sigmaItems_complete`, `nodup_same_members_perm`, `corpus_perm`, `sum_perm`, `independent_corpus_reindexing`, `evaluated_product`, `pair_sum_product`, `C1_evaluated_kernel_composition`, `example_g2`, `example_reindexing`, `example_composition`, `example_total`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9101/evidence/lean.json`
  - **Executable Rust checks (4)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_kernel_composition.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_proposal_recovery.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9101_lggr_i_c1_kernel_composition.md`, `dag/derivations/09_information/der_9101/evidence/source_custody.json`, `dag/derivations/09_information/lggr_proposal_recovery/README.md`, `dag/derivations/09_information/lggr_proposal_recovery/recovery.json`, `lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean`, `lean4/DerivationSources/09_information/lggr_proposal_recovery/Oracle.lean`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-118`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIKernelComposition.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9102` · LGGR I D2: defect-corrected kernel identity on independent finite corpora

- **Code**: `LGGR-I-D2-WEIGHTED-EVALUATOR-RESIDUAL` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `path_amplitude_carrier`
- **1. Statement and Terms (`holds_on`)**:
  Given the G1 boundary-slice equivalence, independent complete duplicate-free corpora and G2 multiplicative weights, the evaluated global path sum equals the boundary sum of local kernel products plus the signed weighted evaluator residual. G3 is not assumed. A carrier-general theorem uses an explicitly supplied additive inverse; an integer theorem identifies each residual with (global Boolean indicator minus the conjunction of local indicators) times the product weight. Published grouped-list definitions and four proof terms are retained unchanged under a nested namespace; C1 reindexing and existing Omega finite-sum lemmas provide the independent-corpus bridge. A concrete typed example applies both new theorems with local total 63, global total 53 and residual -10, and explicitly refutes G3. A weighted cancellation witness retains nonzero pointwise defects despite zero total residual. Rust validates G1/G2 before independently computing global sum, product of local sums and residual; all 16384 integer/rational local/global evaluator cases agree exactly with executable Lean. This is finite conditional bookkeeping over supplied data, not a prediction of global verdicts from local reports, a real-exponential realization, an empirical corpus adequacy result or complete publication migration.
  *Terms required*: `S0_lean_core_host`, `path_amplitude_carrier`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host.*
  - `OWE-118` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied amplitude carrier; the generic theorem takes an additive inverse and cancellation law as explicit arguments.*
  - `DER-9101` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuse independent complete-corpus reindexing and dependent product-of-sums proofs.*
  - `DER-344` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuse the finite sum addition/map lemmas, not the fixed-transition amplitude composition model.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Explicitly identify the signed Boolean defect with the existing evaluator gluing defect.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIEvaluatorResidual` (`lean4/WitnessedDifference/LggrIEvaluatorResidual.lean`) and Rust implementation `code/rust/src/spine/information/lggr_evaluator_residual.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `path_amplitude_carrier`) and upstream inputs without `Classical.choice` or `sorryAx`: Given the G1 boundary-slice equivalence, independent complete duplicate-free corpora and G2 multiplicative weights, the evaluated global path sum equals the boundary sum of local kernel products plus the signed weighted evaluator residual. G3 is not assumed. A carrier-general theorem uses an explicitly supplied additive inverse; an integer theorem identifies each residual with (global Boolean indicator minus the conjunction of local indicators) times the product weight. Published grouped-list definitions and four proof terms are retained unchanged under a nested namespace; C1 reindexing and existing Omega finite-sum lemmas provide the independent-corpus bridge. A concrete typed example applies both new theorems with local total 63, global total 53 and residual -10, and explicitly refutes G3. A weighted cancellation witness retains nonzero pointwise defects despite zero total residual. Rust validates G1/G2 before independently computing global sum, product of local sums and residual; all 16384 integer/rational local/global evaluator cases agree exactly with executable Lean. This is finite conditional bookkeeping over supplied data, not a prediction of global verdicts from local reports, a real-exponential realization, an empirical corpus adequacy result or complete publication migration.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (19)**: `list_sum_map_congr_mem`, `pointwise_eval_defect_identity`, `list_sum_map_add`, `defect_corrected_kernel_identity`, `evaluated_eq_bit_mul`, `local_add_defect`, `pointwise_residual`, `evaluated_int_product`, `sum_int_add`, `weighted_residual_identity`, `residual_int_eq_delta_mul`, `defect_eq_existing`, `D2_defect_corrected_independent_kernel`, `D2_weighted_residual_over_carrier`, `g3_fails`, `example_residual_identity`, `example_generic_residual_identity`, `example_totals`, `weighted_cancellation_retains_two_defects`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9102/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_evaluator_residual.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9102_lggr_i_d2_evaluator_residual.md`, `dag/derivations/09_information/der_9102/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-118`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIEvaluatorResidual.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9103` · LGGR I D3: four-term correction for evaluator and weight gluing failures

- **Code**: `LGGR-I-D3-FULL-WEIGHT-AND-EVALUATOR-RESIDUAL` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `path_amplitude_carrier`
- **1. Statement and Terms (`holds_on`)**:
  With a supplied G1 boundary-slice equivalence and independent complete duplicate-free finite corpora, the evaluated global path sum equals the boundary sum of local kernel products plus evaluator, weight and interaction residual sums. Neither G2 weight factorization nor G3 evaluator conjunction is assumed. The integer theorem defines weight defect from actual global weight minus the local product and reuses the published four-term proof. A carrier-general theorem constructs this discrepancy using an explicitly supplied additive inverse. Both new theorems apply to a typed example with totals 63 = 63 - 10 + 12 - 2, failures of G2 and G3, and a necessary interaction term. Rust validates G1 before separately computing all four terms; 65536 nonnegative integer/rational cases cover independent verdicts and four global-weight patterns, and 1000 signed rational weight/verdict cases exercise an explicit signed checker; both compare exactly with actual Lean. The nonnegative paper-model wrapper separately rejects negative weights. This is conditional finite bookkeeping over supplied weights, verdicts and corpora; it does not establish real-exponential realization, operational corpus adequacy or complete publication migration.
  *Terms required*: `S0_lean_core_host`, `path_amplitude_carrier`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host.*
  - `OWE-118` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied amplitude carrier; additive inverse and cancellation law are explicit additional arguments.*
  - `DER-9101` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Independent complete-corpus reindexing and product-of-sums identity.*
  - `DER-9102` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Signed Boolean residual identities, source helper proofs and explicit carrier cancellation.*
  - `DER-344` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Generic finite sum map/add lemmas; no fixed-transition amplitude model is assumed.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIFullResidual` (`lean4/WitnessedDifference/LggrIFullResidual.lean`) and Rust implementation `code/rust/src/spine/information/lggr_full_residual.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `path_amplitude_carrier`) and upstream inputs without `Classical.choice` or `sorryAx`: With a supplied G1 boundary-slice equivalence and independent complete duplicate-free finite corpora, the evaluated global path sum equals the boundary sum of local kernel products plus evaluator, weight and interaction residual sums. Neither G2 weight factorization nor G3 evaluator conjunction is assumed. The integer theorem defines weight defect from actual global weight minus the local product and reuses the published four-term proof. A carrier-general theorem constructs this discrepancy using an explicitly supplied additive inverse. Both new theorems apply to a typed example with totals 63 = 63 - 10 + 12 - 2, failures of G2 and G3, and a necessary interaction term. Rust validates G1 before separately computing all four terms; 65536 nonnegative integer/rational cases cover independent verdicts and four global-weight patterns, and 1000 signed rational weight/verdict cases exercise an explicit signed checker; both compare exactly with actual Lean. The nonnegative paper-model wrapper separately rejects negative weights. This is conditional finite bookkeeping over supplied weights, verdicts and corpora; it does not establish real-exponential realization, operational corpus adequacy or complete publication migration.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `pointwise_full_defect_expansion`, `fully_corrected_kernel_identity`, `weight_reconstruct`, `pointwise_four_term`, `carrier_weight_reconstruct`, `evaluated_add`, `pointwise_four_term_carrier`, `carrier_weight_int`, `D3_fully_corrected_independent_kernel`, `D3_fully_corrected_over_carrier`, `g2_fails`, `g3_fails`, `example_four_term_identity`, `example_generic_four_term_identity`, `example_four_terms_nonzero`, `cross_term_is_required`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9103/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_full_residual.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9103_lggr_i_d3_full_residual.md`, `dag/derivations/09_information/der_9103/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-118`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIFullResidual.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9104` · LGGR I D4: cancellation retains nonzero pointwise defects

- **Code**: `LGGR-I-D4-CANCELLATION-RETAINS-POINTWISE-DEFECTS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The exact published two-trace fixture has Boolean verdicts (true,true,false) and (false,false,true), giving integer defects -1 and +1. Their signed residual is zero while each defect is nonzero and their nonzero-defect count is two. D4_cancellation_not_pointwise_zero is obtained directly from the existing DER-162 cancellation_countermodel; source_delta_matches_omega and source_fixture_matches_omega establish correspondence to the byte-preserved LGGR arithmetic definitions and exact source fixture. All four adapter theorems have empty axiom sets. Independent Rust retains every pointwise defect separately from both signed count and weighted residual. Actual Lean and Rust agree on all 1600 ordered pairs of Boolean triples and nonnegative rational weights from {0,1/3,1,5/2,7}; unequal weights, zero-weight defects, reordered occurrences, empty and singleton lists, malformed rationals and arithmetic overflow are tested. The counterexample refutes residual-zero implying pointwise-zero, even at strictly positive unit weights. It is not a semantic adequacy criterion or a claim about empirical frequencies. The exact published root source edition is preserved additionally because it differs from the older Omega archive; neither version is overwritten and no LGGR deletion is certified.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host with the supplied Boolean verdict and integer arithmetic presentation.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuse cancellation_countermodel directly, including nonzero pointwise defects and EGD two.*
  - `DER-365` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Byte-preserved source arithmetic definitions; correspondence to the Omega defect function.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrICancellation` (`lean4/WitnessedDifference/LggrICancellation.lean`) and Rust implementation `code/rust/src/spine/information/lggr_cancellation.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The exact published two-trace fixture has Boolean verdicts (true,true,false) and (false,false,true), giving integer defects -1 and +1. Their signed residual is zero while each defect is nonzero and their nonzero-defect count is two. D4_cancellation_not_pointwise_zero is obtained directly from the existing DER-162 cancellation_countermodel; source_delta_matches_omega and source_fixture_matches_omega establish correspondence to the byte-preserved LGGR arithmetic definitions and exact source fixture. All four adapter theorems have empty axiom sets. Independent Rust retains every pointwise defect separately from both signed count and weighted residual. Actual Lean and Rust agree on all 1600 ordered pairs of Boolean triples and nonnegative rational weights from {0,1/3,1,5/2,7}; unequal weights, zero-weight defects, reordered occurrences, empty and singleton lists, malformed rationals and arithmetic overflow are tested. The counterexample refutes residual-zero implying pointwise-zero, even at strictly positive unit weights. It is not a semantic adequacy criterion or a claim about empirical frequencies. The exact published root source edition is preserved additionally because it differs from the older Omega archive; neither version is overwritten and no LGGR deletion is certified.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `source_delta_matches_omega`, `source_fixture_matches_omega`, `D4_cancellation_not_pointwise_zero`, `retained_defect_count`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9104/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_cancellation.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9104_lggr_i_d4_cancellation.md`, `dag/derivations/09_information/der_9104/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrICancellation.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9105` · LGGR I E1: exact sample rates and kernel-error normalization

- **Code**: `LGGR-I-E1-EXACT-METRIC-DEFINITIONS-AND-DENOMINATORS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied nonempty finite list of Boolean evaluator triples, LPR, GPR, mean defect, unconditional NGD, PGD, ZDR and EGD are their named integer counts divided by sample size. Conditional NGD is absent when local-pass count is zero and otherwise divides NGD count by local-pass count. The exact source class-partition statement is transported from DER-162 using unchanged source predicates and counters; the existing EGD decomposition and global-minus-local identity identify the corresponding normalized metrics. RKE is the absolute discrepancy of supplied direct and composed kernel masses; nRKE divides it by direct mass plus epsilon, with an explicit absent result at a zero denominator. The exact decimal default epsilon is 1/1000000000000. A checked paper interface additionally requires matching supplied mode tags and nonnegative masses and epsilon. The deprecated source MetricReport.rke alias is only the absolute pass-rate gap: two unit-weight NGD traces have rate gap one and kernel RKE two. All 27 Lean theorems use the existing constructive rational quotient from TFQ-0617 and have dependencies within propext and Quot.sound. Independent exact Rust output is checked by actual Lean on 4681 samples, 245 signed scalar cases and 2205 mode/domain decisions; seven corrupted comparison challenges and nine false Lean variants are rejected. These are finite definitions and checks on supplied data, not exponential-weight realization, binary64 emulation, validation of mode-label authenticity, empirical adequacy or complete publication migration.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean host, exact finite lists, Boolean verdicts and rational masses.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing class-partition, EGD-count and signed-count identities.*
  - `DER-365` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Byte-preserved source arithmetic for the unchanged source predicates.*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Constructive RawRat and rational quotient arithmetic; no Hermitian-space premise is used.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIMetricDefinitions` (`lean4/WitnessedDifference/LggrIMetricDefinitions.lean`) and Rust implementation `code/rust/src/spine/information/lggr_metric_definitions.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied nonempty finite list of Boolean evaluator triples, LPR, GPR, mean defect, unconditional NGD, PGD, ZDR and EGD are their named integer counts divided by sample size. Conditional NGD is absent when local-pass count is zero and otherwise divides NGD count by local-pass count. The exact source class-partition statement is transported from DER-162 using unchanged source predicates and counters; the existing EGD decomposition and global-minus-local identity identify the corresponding normalized metrics. RKE is the absolute discrepancy of supplied direct and composed kernel masses; nRKE divides it by direct mass plus epsilon, with an explicit absent result at a zero denominator. The exact decimal default epsilon is 1/1000000000000. A checked paper interface additionally requires matching supplied mode tags and nonnegative masses and epsilon. The deprecated source MetricReport.rke alias is only the absolute pass-rate gap: two unit-weight NGD traces have rate gap one and kernel RKE two. All 27 Lean theorems use the existing constructive rational quotient from TFQ-0617 and have dependencies within propext and Quot.sound. Independent exact Rust output is checked by actual Lean on 4681 samples, 245 signed scalar cases and 2205 mode/domain decisions; seven corrupted comparison challenges and nine false Lean variants are rejected. These are finite definitions and checks on supplied data, not exponential-weight realization, binary64 emulation, validation of mode-label authenticity, empirical adequacy or complete publication migration.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (27)**: `qAbs_zero_iff`, `q_cast_sub`, `source_ngd`, `source_pgd`, `source_zdr`, `source_class_count`, `E1_ngd_pgd_zdr_partition`, `empty_sample_refused`, `nonempty_sample_accepted`, `E1_rate_definitions`, `conditional_ngd_none_iff`, `conditional_ngd_formula`, `absolute_defect_rate_from_omega`, `sub_div`, `normalized_count_balance`, `pass_rate_gap_formula`, `rke_zero_iff`, `nrke_zero_denominator`, `nrke_formula`, `nrke_defined_iff`, `default_epsilon_positive`, `mismatched_modes_refused`, `checked_kernel_formula`, `rate_gap_is_not_kernel_error`, `zero_kernels_default_normalization`, ... (27 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/der_9105/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_metric_definitions.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9105_lggr_i_e1_metric_definitions.md`, `dag/derivations/09_information/der_9105/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIMetricDefinitions.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9106` · LGGR I E2: pass-count gap equals the signed defect sum

- **Code**: `LGGR-I-E2-SIGNED-COUNT-GAP-CORRESPONDENCE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For every finite list of supplied Boolean evaluator triples, including the empty list, the global-pass count minus the local-pass count in Int equals the sum of pointwise evaluator defects. Local pass means conjunction of the two local verdicts. The published predicates, counters and map-sum definition are retained exactly and identified with the current remote Omega definitions; the complete source E2 conclusion is obtained from DER-162 global_minus_local_eq_sumDelta through the existing E1 source-count adapter. Eight correspondence/boundary theorems have empty axiom sets; the E2 identity depends only on propext and Quot.sound. Independent Rust computes both pass counts and the pointwise sum separately, retaining negative values, duplicate occurrences and ordered defect vectors. Actual Lean compares source and Omega results with fresh Rust on all 37449 lists of length zero through five; seven corrupted comparison tables and eight false Lean variants are rejected. This is an integer bookkeeping identity on supplied verdicts, without division, weight assumptions, inferred global verdicts, empirical adequacy or complete publication migration.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean host, Boolean verdict triples and finite lists; subtraction takes place in Int.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing arbitrary-list global-minus-local count identity, including empty samples.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses the exact source triple, source-to-Omega map and source-count correspondence; rational metric definitions are not premises.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrICountGap` (`lean4/WitnessedDifference/LggrICountGap.lean`) and Rust implementation `code/rust/src/spine/information/lggr_count_gap.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For every finite list of supplied Boolean evaluator triples, including the empty list, the global-pass count minus the local-pass count in Int equals the sum of pointwise evaluator defects. Local pass means conjunction of the two local verdicts. The published predicates, counters and map-sum definition are retained exactly and identified with the current remote Omega definitions; the complete source E2 conclusion is obtained from DER-162 global_minus_local_eq_sumDelta through the existing E1 source-count adapter. Eight correspondence/boundary theorems have empty axiom sets; the E2 identity depends only on propext and Quot.sound. Independent Rust computes both pass counts and the pointwise sum separately, retaining negative values, duplicate occurrences and ordered defect vectors. Actual Lean compares source and Omega results with fresh Rust on all 37449 lists of length zero through five; seven corrupted comparison tables and eight false Lean variants are rejected. This is an integer bookkeeping identity on supplied verdicts, without division, weight assumptions, inferred global verdicts, empirical adequacy or complete publication migration.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `source_local`, `source_global`, `source_delta`, `source_local_count`, `source_global_count`, `source_delta_sum`, `E2_count_gap_eq_delta_sum`, `empty_sample_counts`, `negative_count_gap_retained`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9106/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_count_gap.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9106_lggr_i_e2_count_gap.md`, `dag/derivations/09_information/der_9106/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrICountGap.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9107` · LGGR I E3: local-pass count does not determine global, NGD or signed counts

- **Code**: `LGGR-I-E3-EXACT-LOCAL-DASHBOARD-COUNTERMODEL` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The exact published singleton samples (true,true,true) and (true,true,false) have equal local-pass counts and equal lengths, but different global-pass counts, NGD counts and signed defect sums. The two fixture definitions, three source proof declarations and complete five-conjunct E3 root declaration are retained unchanged under the already matched source definitions. Existing E1/E2 adapters transport the full result to Omega counters. The current remote Omega example has a common passing prefix and originally states three conjuncts; its exact relation to the source pair is established, and its existing global-count separation proof is reused. Three further theorems rule out a function of local-pass count alone reproducing each output on every sample. Ten of the eleven theorems have empty axiom sets and the remaining correspondence theorem uses only propext. Rust reuses the independently computed E2 counts and pointwise sums, adds a separate NGD count, and retains all five witness conditions. Actual source/Omega Lean and Rust agree on all 5329 ordered pairs of lists of length zero through two; seven corrupted comparison tables and eight false Lean variants are rejected. Partial collisions, unequal lengths, empty samples, ordering and occurrence multiplicity are checked. This is a formal counterexample on supplied Boolean verdicts, not empirical evaluator adequacy, a weighted kernel claim or complete publication migration.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host and Boolean evaluator triples.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Current Omega dashboard countermodel supplies global-count separation after its common passing prefix is identified.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Retained source triple/class counter and source-to-Omega NGD correspondence.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact published local/global counters and deltaSum, their correspondence, and the independent Rust count/sum implementation.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrILocalDashboard` (`lean4/WitnessedDifference/LggrILocalDashboard.lean`) and Rust implementation `code/rust/src/spine/information/lggr_local_dashboard.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The exact published singleton samples (true,true,true) and (true,true,false) have equal local-pass counts and equal lengths, but different global-pass counts, NGD counts and signed defect sums. The two fixture definitions, three source proof declarations and complete five-conjunct E3 root declaration are retained unchanged under the already matched source definitions. Existing E1/E2 adapters transport the full result to Omega counters. The current remote Omega example has a common passing prefix and originally states three conjuncts; its exact relation to the source pair is established, and its existing global-count separation proof is reused. Three further theorems rule out a function of local-pass count alone reproducing each output on every sample. Ten of the eleven theorems have empty axiom sets and the remaining correspondence theorem uses only propext. Rust reuses the independently computed E2 counts and pointwise sums, adds a separate NGD count, and retains all five witness conditions. Actual source/Omega Lean and Rust agree on all 5329 ordered pairs of lists of length zero through two; seven corrupted comparison tables and eight false Lean variants are rejected. Partial collisions, unequal lengths, empty samples, ordering and occurrence multiplicity are checked. This is a formal counterexample on supplied Boolean verdicts, not empirical evaluator adequacy, a weighted kernel claim or complete publication migration.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `singleton_all_green_dashboard_counts`, `singleton_lggr_dashboard_counts`, `same_local_pass_count_different_global_ngd_and_delta`, `E3_local_pass_count_does_not_determine_global`, `source_ngd_count`, `common_passing_prefix_correspondence`, `global_count_separation_from_omega`, `omega_complete_source_fixture`, `no_local_count_global_reader`, `no_local_count_ngd_reader`, `no_local_count_delta_reader`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9107/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_local_dashboard.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9107_lggr_i_e3_local_dashboard.md`, `dag/derivations/09_information/der_9107/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrILocalDashboard.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9108` · LGGR I E4: the local-only quotient cannot carry global verdict or signed defect

- **Code**: `LGGR-I-E4-EXACT-LOCAL-QUOTIENT-OBSTRUCTION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The exact published Boolean local-dashboard kernel identifies the all-green and local-green/global-red triples. Its global verdict and signed evaluator defect are not invariant on that relation and do not factor through its residual quotient. The complete source leaf, its five proof declarations, the required primitive-kernel definitions and six supporting proof declarations, and the complete E4 root declaration are retained unchanged after LF normalization. An explicit bijective carrier adapter induces maps in both directions between the legacy quotient and the current Omega local-verdict setoid quotient; both round trips, relation correspondence and readout descent correspondence are established. Existing Omega unary_no_factor_of_witness is instantiated for both failed readouts. The local verdict itself descends and the quotient has exactly two classes, with explicit inverse class/readout maps. Thirty-one Lean declarations are checked: fifteen axiom-free, the rest within propext and Quot.sound. Rust reuses the existing finite-kernel and unary-factor implementations, keeps source and target enumeration distinct, and checks all eight carriers, 64 relation pairs, 256 Boolean readouts and 6561 ternary readouts against actual Lean quotient maps and readouts. Four Boolean and nine ternary readouts descend; global verdict and signed defect do not. Nine corrupted comparison tables and nine false Lean variants are rejected. This concerns supplied Boolean verdicts and this specified quotient; richer observations, empirical evaluator adequacy and complete publication migration remain separate.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, Boolean verdicts and the explicit local-only quotient.*
  - `DER-05` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses unary_no_factor_of_witness, unary_descends_iff, unaryFactor and the finite Rust kernel/factor implementations.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Current Omega verdict and signed-defect definitions.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source triple carrier and invertible coordinate adapter.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source local/global readouts and signed-defect correspondence.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrILocalQuotient` (`lean4/WitnessedDifference/LggrILocalQuotient.lean`) and Rust implementation `code/rust/src/spine/information/lggr_local_quotient.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The exact published Boolean local-dashboard kernel identifies the all-green and local-green/global-red triples. Its global verdict and signed evaluator defect are not invariant on that relation and do not factor through its residual quotient. The complete source leaf, its five proof declarations, the required primitive-kernel definitions and six supporting proof declarations, and the complete E4 root declaration are retained unchanged after LF normalization. An explicit bijective carrier adapter induces maps in both directions between the legacy quotient and the current Omega local-verdict setoid quotient; both round trips, relation correspondence and readout descent correspondence are established. Existing Omega unary_no_factor_of_witness is instantiated for both failed readouts. The local verdict itself descends and the quotient has exactly two classes, with explicit inverse class/readout maps. Thirty-one Lean declarations are checked: fifteen axiom-free, the rest within propext and Quot.sound. Rust reuses the existing finite-kernel and unary-factor implementations, keeps source and target enumeration distinct, and checks all eight carriers, 64 relation pairs, 256 Boolean readouts and 6561 ternary readouts against actual Lean quotient maps and readouts. Four Boolean and nine ternary readouts descend; global verdict and signed defect do not. Nine corrupted comparison tables and nine false Lean variants are rejected. This concerns supplied Boolean verdicts and this specified quotient; richer observations, empirical evaluator adequacy and complete publication migration remain separate.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (31)**: `zeroRel_refl`, `zeroRel_symm`, `zeroRel_trans`, `zeroRel_equivalence`, `classOf_eq_of_zero`, `invariantFactor_requires_congruence`, `local_dashboard_zero_identifies_all_green_and_lggr`, `global_classifier_not_invariant_on_local_dashboard_zero`, `evaluator_defect_not_invariant_on_local_dashboard_zero`, `global_classifier_no_factor_through_local_dashboard_quotient`, `evaluator_defect_no_factor_through_local_dashboard_quotient`, `E4_local_dashboard_does_not_carry_global_or_delta`, `from_toOmega`, `to_fromOmega`, `zero_relation_correspondence`, `quotient_to_mk`, `quotient_from_mk`, `quotient_left_inverse`, `quotient_right_inverse`, `descent_correspondence`, `global_readout_correspondence`, `delta_readout_correspondence`, `omega_exact_witness`, `omega_global_no_factor`, `omega_delta_no_factor`, ... (31 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/der_9108/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_local_quotient.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9108_lggr_i_e4_local_quotient.md`, `dag/derivations/09_information/der_9108/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrILocalQuotient.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9109` · LGGR I E5: exact arithmetic and Boolean defect normal forms

- **Code**: `LGGR-I-E5-ARITHMETIC-BOOLEAN-NORMAL-FORMS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For supplied Boolean local and global verdicts, the complete source E5 statement identifies NGD with localProduct=1 and global bit=0, PGD with localProduct=0 and global bit=1, and ZDR with equality of the global bit and local product. All three iff statements, all five source leaf proofs and the complete root declaration are retained unchanged after LF normalization. A second derivation transports current Omega Boolean normal forms through the existing E1 predicate adapters and an explicit arithmetic-embedding adapter. Existing Omega exactly_one_defect_class and delta_eq_zero_iff_zdr supply the three signed-class equivalences, transported through E2 signed-defect correspondence. Eleven Lean declarations are checked: seven axiom-free and four using only propext. Rust independently calculates the integer product/defect classes and Boolean semantic forms, and actual source/Omega Lean execution agrees with fresh Rust on every one of the eight Boolean triples. All three classes, both sides of every equivalence, input identity and coverage are retained. Eight corrupted comparison tables and eight false Lean variants are rejected. The checks distinguish NGD from all global failures, allow PGD on mixed local verdicts, and include both all-green and local-red/global-red zero-defect cases. This is the finite Boolean classification; it does not establish empirical evaluator adequacy, nonbinary evaluator behavior, weighted kernels or complete publication migration.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host and Boolean evaluator domain.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Current Boolean semantic predicates, complete signed partition and zero-defect iff.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source defect predicates and all three source-to-Omega Boolean adapters.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source-to-Omega signed-defect correspondence.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrINormalForms` (`lean4/WitnessedDifference/LggrINormalForms.lean`) and Rust implementation `code/rust/src/spine/information/lggr_normal_forms.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For supplied Boolean local and global verdicts, the complete source E5 statement identifies NGD with localProduct=1 and global bit=0, PGD with localProduct=0 and global bit=1, and ZDR with equality of the global bit and local product. All three iff statements, all five source leaf proofs and the complete root declaration are retained unchanged after LF normalization. A second derivation transports current Omega Boolean normal forms through the existing E1 predicate adapters and an explicit arithmetic-embedding adapter. Existing Omega exactly_one_defect_class and delta_eq_zero_iff_zdr supply the three signed-class equivalences, transported through E2 signed-defect correspondence. Eleven Lean declarations are checked: seven axiom-free and four using only propext. Rust independently calculates the integer product/defect classes and Boolean semantic forms, and actual source/Omega Lean execution agrees with fresh Rust on every one of the eight Boolean triples. All three classes, both sides of every equivalence, input identity and coverage are retained. Eight corrupted comparison tables and eight false Lean variants are rejected. The checks distinguish NGD from all global failures, allow PGD on mixed local verdicts, and include both all-green and local-red/global-red zero-defect cases. This is the finite Boolean classification; it does not establish empirical evaluator adequacy, nonbinary evaluator behavior, weighted kernels or complete publication migration.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `ngd_iff_local_green_global_red`, `pgd_iff_local_red_global_green`, `zdr_iff_global_equals_local_product`, `local_green_global_red_iff_ngd`, `defect_class_semantic_normal_forms`, `E5_defect_class_semantic_normal_forms`, `omega_boolean_normal_forms`, `source_rhs_normal_forms`, `source_normal_forms_from_omega`, `omega_signed_class_iffs`, `source_signed_class_iffs`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9109/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_normal_forms.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9109_lggr_i_e5_normal_forms.md`, `dag/derivations/09_information/der_9109/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrINormalForms.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9110` · LGGR I E6: exact arbitrary-list EGD zero gate

- **Code**: `LGGR-I-E6-ARBITRARY-LIST-ZERO-GATE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For every finite list of supplied Boolean evaluation triples, the exact source EGD count is zero iff every member is ZDR, including empty lists and repeated occurrences. Source definitions, four matching leaf proofs and the complete root statement/delegation are retained unchanged after LF normalization. The original source induction elaborates with Classical.choice; its original archived bytes and proof text remain preserved, while the active proof of the unchanged statement explicitly reuses current Omega egd_zero_iff_all_zdr through count and quantified-membership adapters. Thirteen Lean declarations are checked: seven axiom-free and six using only propext and Quot.sound. An executable all check is related to the quantified source condition. The cancelling source list has signed sum zero, positive EGD count and fails all-ZDR. Rust independently computes nonzero occurrence counts from exact signed defects and the quantified Boolean condition; actual Lean source/Omega calculations agree on all 37449 ordered lists of lengths zero through five. Eleven corrupted tables and twelve false Lean variants are rejected. The finite numerical census is distinct from the arbitrary-list theorem. No empirical evaluator adequacy, nonbinary input, weighted-kernel or complete publication-migration claim is made.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, Boolean evaluator domain and finite lists.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing arbitrary-list egd_zero_iff_all_zdr constructive proof.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source predicates, source class-count transport and ZDR predicate correspondence.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source signed-sum definition and checked Rust signed-defect implementation.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIZeroGate` (`lean4/WitnessedDifference/LggrIZeroGate.lean`) and Rust implementation `code/rust/src/spine/information/lggr_zero_gate.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For every finite list of supplied Boolean evaluation triples, the exact source EGD count is zero iff every member is ZDR, including empty lists and repeated occurrences. Source definitions, four matching leaf proofs and the complete root statement/delegation are retained unchanged after LF normalization. The original source induction elaborates with Classical.choice; its original archived bytes and proof text remain preserved, while the active proof of the unchanged statement explicitly reuses current Omega egd_zero_iff_all_zdr through count and quantified-membership adapters. Thirteen Lean declarations are checked: seven axiom-free and six using only propext and Quot.sound. An executable all check is related to the quantified source condition. The cancelling source list has signed sum zero, positive EGD count and fails all-ZDR. Rust independently computes nonzero occurrence counts from exact signed defects and the quantified Boolean condition; actual Lean source/Omega calculations agree on all 37449 ordered lists of lengths zero through five. Eleven corrupted tables and twelve false Lean variants are rejected. The finite numerical census is distinct from the arbitrary-list theorem. No empirical evaluator adequacy, nonbinary input, weighted-kernel or complete publication-migration claim is made.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (13)**: `source_nonzero`, `source_egd_count`, `source_all_zdr`, `source_zero_gate_from_omega`, `egd_false_iff_zdr_true`, `egd_true_iff_zdr_false`, `egd_count_zero_iff_all_zdr`, `cancellation_sample_zero_delta_but_positive_egd`, `zero_mean_delta_does_not_force_zero_egd`, `E6_egd_zero_iff_all_zdr`, `all_zdr_bool_iff`, `empty_list_gate`, `cancellation_is_not_all_zdr`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9110/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_zero_gate.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9110_lggr_i_e6_zero_gate.md`, `dag/derivations/09_information/der_9110/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIZeroGate.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9111` · LGGR I E7: exact arbitrary-list EGD decomposition

- **Code**: `LGGR-I-E7-ADDITIVE-DECOMPOSITION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For every finite list of supplied Boolean evaluation triples, the exact source counts satisfy EGD = NGD + PGD and EGD + ZDR = length, including empty lists and repeated occurrences. The source pointwise and subtraction proof terms and complete root delegation are retained after LF normalization. Two original count inductions elaborate with Classical.choice; all four original leaf proofs remain archived and replayed separately, while the two active proof terms derive the unchanged statements from existing Omega split and partition identities through exact E1/E6 adapters. Existing Omega subtraction is also reused. Eleven active Lean declarations are checked: three axiom-free and eight using only propext and Quot.sound. The additive equations give count bounds and the guarded complement; natural subtraction alone admits inconsistent supplied counts. Rust independently computes signed occurrence counts and checks arithmetic overflow and both identities. Actual Lean source/Omega calculations agree on the reused E6 table of all 37449 ordered lists of lengths zero through five; twelve corrupted tables and twelve false Lean variants are rejected. Balanced but false count records are rejected by trace comparison. The finite census is distinct from the arbitrary-list theorem. No empirical evaluator adequacy, nonbinary input or complete publication-migration claim is made.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, Boolean evaluator domain and finite occurrence lists.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing arbitrary-list split, three-class partition and subtraction identities.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source class-count and predicate correspondence for NGD, PGD and ZDR.*
  - `DER-9110` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source EGD count transport and independent Rust signed occurrence counts; reuses its comparison fixture.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIDecomposition` (`lean4/WitnessedDifference/LggrIDecomposition.lean`) and Rust implementation `code/rust/src/spine/information/lggr_decomposition.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For every finite list of supplied Boolean evaluation triples, the exact source counts satisfy EGD = NGD + PGD and EGD + ZDR = length, including empty lists and repeated occurrences. The source pointwise and subtraction proof terms and complete root delegation are retained after LF normalization. Two original count inductions elaborate with Classical.choice; all four original leaf proofs remain archived and replayed separately, while the two active proof terms derive the unchanged statements from existing Omega split and partition identities through exact E1/E6 adapters. Existing Omega subtraction is also reused. Eleven active Lean declarations are checked: three axiom-free and eight using only propext and Quot.sound. The additive equations give count bounds and the guarded complement; natural subtraction alone admits inconsistent supplied counts. Rust independently computes signed occurrence counts and checks arithmetic overflow and both identities. Actual Lean source/Omega calculations agree on the reused E6 table of all 37449 ordered lists of lengths zero through five; twelve corrupted tables and twelve false Lean variants are rejected. Balanced but false count records are rejected by trace comparison. The finite census is distinct from the arbitrary-list theorem. No empirical evaluator adequacy, nonbinary input or complete publication-migration claim is made.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `omega_egd_zdr_partition`, `source_decomposition_from_omega`, `source_subtraction_from_omega`, `source_count_bounds`, `empty_decomposition`, `truncated_subtraction_is_insufficient`, `pointwise_egd_iff_ngd_or_pgd`, `egd_count_eq_ngd_plus_pgd`, `egd_zdr_count_partition`, `egd_count_eq_length_minus_zdr_count`, `E7_egd_decomposition`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9111/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_decomposition.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9111_lggr_i_e7_decomposition.md`, `dag/derivations/09_information/der_9111/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIDecomposition.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9112` · LGGR I E8: exact arbitrary-list signed defect balance

- **Code**: `LGGR-I-E8-SIGNED-DEFECT-BALANCE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For every finite list of supplied Boolean evaluation triples, the exact source signed defect sum equals PGD count minus NGD count as an integer, including empty lists, repeated occurrences and cancellation. The complete source leaf has ten proofs: eight proof terms and the complete root delegation are retained after LF normalization. Two original inductions use Classical.choice; the full archived leaf and historical replay remain preserved while the two active proof terms reuse current Omega signed balance and the checked E2 pass-gap theorem without changing their statements. Existing Omega zero-balance iff is also transported. Thirteen active Lean declarations are checked: five axiom-free and eight using only propext and Quot.sound. The pass-count gap equals the signed sum; zero signed sum and equal pass counts are each equivalent to equal NGD and PGD counts, without requiring either count to be zero. Rust counts classes from Boolean verdict patterns independently of the summed pointwise integer defects. Fresh E2/E6 fixture generation is checked against this independent E8 kernel and actual Lean source/Omega replay for all 37449 ordered lists of lengths zero through five. Fourteen corrupted paired tables and thirteen false Lean variants are rejected. Signed subtraction retains negative defects; balanced count equations alone do not identify the actual traces. The bounded census is distinct from the arbitrary-list theorem. No empirical evaluator adequacy, nonbinary input or complete publication-migration claim is made.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, Boolean evaluator domain and finite occurrence lists.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing arbitrary-list signed class-balance and zero-balance iff proofs.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source class-count transport and NGD/PGD predicate correspondence.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source signed-sum transport and already checked source pass-gap identity; independent Rust pointwise sum.*
  - `DER-9111` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Retains the source leaf import context; this context carries the E6 fixture and its source counts. The signed-balance calculation separately uses the E1/E2 adapters.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrISignedBalance` (`lean4/WitnessedDifference/LggrISignedBalance.lean`) and Rust implementation `code/rust/src/spine/information/lggr_signed_balance.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For every finite list of supplied Boolean evaluation triples, the exact source signed defect sum equals PGD count minus NGD count as an integer, including empty lists, repeated occurrences and cancellation. The complete source leaf has ten proofs: eight proof terms and the complete root delegation are retained after LF normalization. Two original inductions use Classical.choice; the full archived leaf and historical replay remain preserved while the two active proof terms reuse current Omega signed balance and the checked E2 pass-gap theorem without changing their statements. Existing Omega zero-balance iff is also transported. Thirteen active Lean declarations are checked: five axiom-free and eight using only propext and Quot.sound. The pass-count gap equals the signed sum; zero signed sum and equal pass counts are each equivalent to equal NGD and PGD counts, without requiring either count to be zero. Rust counts classes from Boolean verdict patterns independently of the summed pointwise integer defects. Fresh E2/E6 fixture generation is checked against this independent E8 kernel and actual Lean source/Omega replay for all 37449 ordered lists of lengths zero through five. Fourteen corrupted paired tables and thirteen false Lean variants are rejected. Signed subtraction retains negative defects; balanced count equations alone do not identify the actual traces. The bounded census is distinct from the arbitrary-list theorem. No empirical evaluator adequacy, nonbinary input or complete publication-migration claim is made.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (13)**: `source_signed_balance_from_omega`, `source_zero_balance_from_omega`, `deltaSum_cons`, `localPassCount_cons`, `globalPassCount_cons`, `pointwise_delta_eq_pgd_minus_ngd_indicator`, `pointwise_global_minus_local_indicator_eq_delta`, `delta_sum_eq_pgd_count_minus_ngd_count`, `global_minus_local_count_eq_delta_sum`, `global_minus_local_count_eq_pgd_minus_ngd`, `zero_signed_delta_iff_ngd_pgd_counts_balance`, `global_count_eq_local_count_iff_ngd_pgd_counts_balance`, `E8_signed_defect_balance`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9112/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_signed_balance.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9112_lggr_i_e8_signed_balance.md`, `dag/derivations/09_information/der_9112/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrISignedBalance.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9113` · LGGR I E9: exact two-rate dashboard counterexample

- **Code**: `LGGR-I-E9-TWO-RATE-DASHBOARD` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The exact published ordered clean and cancelling lists each have length two, local pass count one, global pass count one and signed defect sum zero, while their EGD, NGD, PGD and ZDR counts all differ: the packets are (0,0,0,2) and (2,1,1,0). Thus the equal normalized pass rates at their common positive length do not determine the defect packet. Both source fixture definitions, all five source leaf proofs and the complete eight-conjunct root statement/delegation are retained after LF normalization. Exact maps identify current Omega sampleD and sampleC, and a second derivation reuses all eight conclusions of dashboard_rates_countermodel in the reversed witness orientation through E1/E2/E6 adapters. All nine active Lean declarations are axiom-free. Rust combines independent Boolean class counts and signed nonzero-occurrence counts, comparing all eight actual profile values for 73 ordered lists of lengths zero through two, then all eight conclusion bits for their 5329 ordered pairs. Actual Lean source/Omega execution agrees, finding 72 complete witnesses and 729 equal dashboards in that bounded census. Sixteen corrupted tables and eighteen false Lean variants are rejected, including each root conjunct and both fixture definitions. Empty-list checks concern counts only. No empirical evaluator adequacy, minimality, nonbinary input or complete publication-migration claim is made.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, Boolean evaluator domain and finite occurrence lists.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing complete eight-conjunct two-rate counterexample over the identical named lists in reversed orientation.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source class-count and NGD/PGD/ZDR predicate correspondence.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source local/global count and signed-sum correspondence.*
  - `DER-9110` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact EGD-count correspondence and independent nonzero occurrence counter.*
  - `DER-9112` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Retains source leaf import context and supplies independent Boolean class-count Rust implementation.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrITwoRateDashboard` (`lean4/WitnessedDifference/LggrITwoRateDashboard.lean`) and Rust implementation `code/rust/src/spine/information/lggr_two_rate_dashboard.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The exact published ordered clean and cancelling lists each have length two, local pass count one, global pass count one and signed defect sum zero, while their EGD, NGD, PGD and ZDR counts all differ: the packets are (0,0,0,2) and (2,1,1,0). Thus the equal normalized pass rates at their common positive length do not determine the defect packet. Both source fixture definitions, all five source leaf proofs and the complete eight-conjunct root statement/delegation are retained after LF normalization. Exact maps identify current Omega sampleD and sampleC, and a second derivation reuses all eight conclusions of dashboard_rates_countermodel in the reversed witness orientation through E1/E2/E6 adapters. All nine active Lean declarations are axiom-free. Rust combines independent Boolean class counts and signed nonzero-occurrence counts, comparing all eight actual profile values for 73 ordered lists of lengths zero through two, then all eight conclusion bits for their 5329 ordered pairs. Actual Lean source/Omega execution agrees, finding 72 complete witnesses and 729 equal dashboards in that bounded census. Sixteen corrupted tables and eighteen false Lean variants are rejected, including each root conjunct and both fixture definitions. Empty-list checks concern counts only. No empirical evaluator adequacy, minimality, nonbinary input or complete publication-migration claim is made.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `rate_matched_clean_sample_counts`, `rate_matched_cancelling_sample_counts`, `same_lpr_gpr_and_delta_sum_different_egd`, `pass_rates_do_not_determine_egd`, `pass_rates_do_not_determine_defect_partition`, `E9_pass_rates_do_not_determine_egd`, `clean_to_omega`, `cancelling_to_omega`, `complete_source_counterexample_from_omega`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9113/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_two_rate_dashboard.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9113_lggr_i_e9_two_rate_dashboard.md`, `dag/derivations/09_information/der_9113/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrITwoRateDashboard.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9114` · LGGR I E10: exact defect moment reconstruction

- **Code**: `LGGR-I-E10-DEFECT-MOMENTS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Complete E10 moment reconstruction for arbitrary finite occurrence lists: EGD plus signed sum equals twice PGD, and EGD minus signed sum equals twice NGD. The four original leaf proof terms and complete root delegation are reused unchanged after LF normalization with constructive E7/E8 dependencies; original proofs with their historical dependencies are preserved and replayed separately. A second bridge reuses both current Omega moment identities through exact E1/E2/E6 adapters. Half recovery, source bounds/parity and guarded partition reconstruction are explicit. All nine active declarations use only propext and Quot.sound. Rust rejects length, signed-range and parity violations, handles signed and machine-boundary values, and independently checks 822 integer packets against partition enumeration. Actual Lean source/Omega replay reuses the exact E6 occurrence table on all 37449 lists through length five, preserving multiplicity and both uniqueness conclusions. The bounded census and machine implementation remain separate from the arbitrary-list theorem. No empirical evaluator adequacy, nonbinary input or complete publication-migration claim.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, Boolean verdicts and finite occurrence lists.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing plus/minus signed-moment identities reused through source adapters.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source class-count and predicate correspondence.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact signed-sum correspondence and signed Rust kernel.*
  - `DER-9110` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact EGD correspondence, occurrence counts and preserved shared comparison table.*
  - `DER-9111` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Constructive EGD decomposition and ZDR complement for the unchanged source proofs.*
  - `DER-9112` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Constructive signed-balance proof and independent Boolean class counts.*
  - `DER-9113` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Preserves the original source import context and counterexample motivating reconstruction.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIDefectMoments` (`lean4/WitnessedDifference/LggrIDefectMoments.lean`) and Rust implementation `code/rust/src/spine/information/lggr_defect_moments.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Complete E10 moment reconstruction for arbitrary finite occurrence lists: EGD plus signed sum equals twice PGD, and EGD minus signed sum equals twice NGD. The four original leaf proof terms and complete root delegation are reused unchanged after LF normalization with constructive E7/E8 dependencies; original proofs with their historical dependencies are preserved and replayed separately. A second bridge reuses both current Omega moment identities through exact E1/E2/E6 adapters. Half recovery, source bounds/parity and guarded partition reconstruction are explicit. All nine active declarations use only propext and Quot.sound. Rust rejects length, signed-range and parity violations, handles signed and machine-boundary values, and independently checks 822 integer packets against partition enumeration. Actual Lean source/Omega replay reuses the exact E6 occurrence table on all 37449 lists through length five, preserving multiplicity and both uniqueness conclusions. The bounded census and machine implementation remain separate from the arbitrary-list theorem. No empirical evaluator adequacy, nonbinary input or complete publication-migration claim.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `egd_plus_delta_eq_twice_pgd_count`, `egd_minus_delta_eq_twice_ngd_count`, `same_egd_and_delta_sum_imply_same_ngd_pgd_counts`, `same_length_egd_and_delta_sum_imply_same_defect_partition`, `E10_defect_moment_reconstruction`, `source_moments_from_omega`, `source_half_recovery`, `source_moment_admissibility`, `guarded_moment_reconstruction`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9114/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_defect_moments.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9114_lggr_i_e10_defect_moments.md`, `dag/derivations/09_information/der_9114/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIDefectMoments.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9115` · LGGR I E11: NGD exposure decomposition and local-pass bound

- **Code**: `LGGR-I-E11-NGD-EXPOSURE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Complete E11 local exposure decomposition and NGD bound for arbitrary finite occurrence lists. The source definitions, four matching leaf proof terms and full root delegation are retained unchanged after LF normalization. The one original count induction and entire leaf remain preserved and replayed historically; its unchanged active statement has an explicit constructive induction. The bound is also transported from the current Omega theorem through exact E1/E2 adapters, and exact LGG predicate/count maps are retained. Nine active declarations are checked: three axiom-free and six using only propext and Quot.sound. Rust directly counts local, locally-and-globally-green and NGD occurrences, checks the additive split and overflow, and retains an undefined conditional NGD rate when local-pass count is zero. Positive denominators use exact rational values, cross-checked with E1. Actual Lean source/Omega execution reuses the paired E6/E2 occurrence tables on all 37449 ordered lists through length five, including empty inputs, repeated occurrences and positive/zero exposure implications. Arithmetic admission alone does not identify actual traces. No empirical evaluator adequacy, nonbinary input or complete publication-migration claim.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, Boolean verdicts and finite occurrence lists.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing arbitrary-list NGD bound transported to the exact source statement.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact class-count and NGD predicate maps; existing exact-rational metric implementation.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact local-pass correspondence and preserved E2 occurrence comparison table.*
  - `DER-9110` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Preserved E6 defect-class and occurrence comparison table.*
  - `DER-9114` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Retains the original source import context through defect moment reconstruction.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrINgdExposure` (`lean4/WitnessedDifference/LggrINgdExposure.lean`) and Rust implementation `code/rust/src/spine/information/lggr_ngd_exposure.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Complete E11 local exposure decomposition and NGD bound for arbitrary finite occurrence lists. The source definitions, four matching leaf proof terms and full root delegation are retained unchanged after LF normalization. The one original count induction and entire leaf remain preserved and replayed historically; its unchanged active statement has an explicit constructive induction. The bound is also transported from the current Omega theorem through exact E1/E2 adapters, and exact LGG predicate/count maps are retained. Nine active declarations are checked: three axiom-free and six using only propext and Quot.sound. Rust directly counts local, locally-and-globally-green and NGD occurrences, checks the additive split and overflow, and retains an undefined conditional NGD rate when local-pass count is zero. Positive denominators use exact rational values, cross-checked with E1. Actual Lean source/Omega execution reuses the paired E6/E2 occurrence tables on all 37449 ordered lists through length five, including empty inputs, repeated occurrences and positive/zero exposure implications. Arithmetic admission alone does not identify actual traces. No empirical evaluator adequacy, nonbinary input or complete publication-migration claim.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `pointwise_local_green_iff_lgg_or_ngd`, `local_pass_count_eq_lgg_count_plus_ngd_count`, `ngd_count_le_local_pass_count`, `local_pass_count_zero_implies_ngd_count_zero`, `ngd_count_positive_implies_local_pass_count_positive`, `E11_ngd_bounded_by_local_pass_count`, `source_bound_from_omega`, `source_lgg`, `source_lgg_count`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9115/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_ngd_exposure.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9115_lggr_i_e11_ngd_exposure.md`, `dag/derivations/09_information/der_9115/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrINgdExposure.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9116` · LGGR I E12: full defect packet through the diagnostic quotient

- **Code**: `LGGR-I-E12-DIAGNOSTIC-QUOTIENT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Complete E12 diagnostic quotient sufficiency for the full five-field packet: signed delta, NGD, PGD, ZDR and EGD. All source definitions, the original existential proof and root delegation are retained unchanged after LF normalization. Four finite source proof terms are replaced constructively without changing their statements; the complete original leaf and its quotient prerequisites remain preserved and replayed historically. The active generic criterion reuses current Omega unary_descends_iff on the exact E4 source setoid. Explicit source/Omega packet and relation maps, inverse quotient maps, factor computations and uniqueness connect the full claim to current Omega delta_determined_by_diag_class and unaryFactor machinery. Twenty-one active declarations are checked: seven axiom-free and fourteen using only propext and Quot.sound. Independent Rust uses all five packet fields and the existing finite factor constructor, with deliberately reversed target enumeration. Actual Lean replay checks eight packets, all 64 ordered pairs and 256 Boolean readouts; exactly 16 descend through the diagnostic quotient. The four diagnostic classes can carry a three-valued packet; packet equality need not recover the dashboard. Factorability alone does not establish truth on the traces. No empirical evaluator adequacy, arbitrary evaluator input or complete publication-migration claim.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, Boolean verdict triples and exact equality.*
  - `DER-05` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing unary descent, factor construction and uniqueness for a supplied setoid.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing diagnostic class and defect-value congruence.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source verdict carrier, packet classifier definitions and carrier adapter.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact local/global verdict correspondence.*
  - `DER-9108` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source primitive difference kernel, local-only quotient and inverse carrier maps.*
  - `DER-9115` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Preserves the original source import context through local exposure decomposition.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIDiagnosticQuotient` (`lean4/WitnessedDifference/LggrIDiagnosticQuotient.lean`) and Rust implementation `code/rust/src/spine/information/lggr_diagnostic_quotient.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Complete E12 diagnostic quotient sufficiency for the full five-field packet: signed delta, NGD, PGD, ZDR and EGD. All source definitions, the original existential proof and root delegation are retained unchanged after LF normalization. Four finite source proof terms are replaced constructively without changing their statements; the complete original leaf and its quotient prerequisites remain preserved and replayed historically. The active generic criterion reuses current Omega unary_descends_iff on the exact E4 source setoid. Explicit source/Omega packet and relation maps, inverse quotient maps, factor computations and uniqueness connect the full claim to current Omega delta_determined_by_diag_class and unaryFactor machinery. Twenty-one active declarations are checked: seven axiom-free and fourteen using only propext and Quot.sound. Independent Rust uses all five packet fields and the existing finite factor constructor, with deliberately reversed target enumeration. Actual Lean replay checks eight packets, all 64 ordered pairs and 256 Boolean readouts; exactly 16 descend through the diagnostic quotient. The four diagnostic classes can carry a three-valued packet; packet equality need not recover the dashboard. Factorability alone does not establish truth on the traces. No empirical evaluator adequacy, arbitrary evaluator input or complete publication-migration claim.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (21)**: `invariantFactor_exists_iff_invariantCongruent`, `diagnostic_dashboard_zero_iff_same_local_and_global`, `diagnostic_dashboard_refines_local_dashboard`, `diagnostic_dashboard_separates_all_green_and_lggr`, `defect_packet_invariant_on_diagnostic_dashboard`, `defect_packet_factors_through_diagnostic_dashboard_quotient`, `E12_diagnostic_dashboard_factors`, `source_packet`, `source_relation`, `omega_packet_congruent`, `quotient_to_mk`, `quotient_from_mk`, `quotient_left_inverse`, `quotient_right_inverse`, `source_factor_mk`, `omega_factor_mk`, `factor_correspondence`, `source_factor_unique`, `omega_factor_unique`, `omega_packet_descends`, `source_factor_via_omega`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9116/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_diagnostic_quotient.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9116_lggr_i_e12_diagnostic_quotient.md`, `dag/derivations/09_information/der_9116/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIDiagnosticQuotient.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9117` · LGGR I E13: full defect packet does not determine either verdict

- **Code**: `LGGR-I-E13-PACKET-INSUFFICIENCY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  E13 full defect-packet non-sufficiency: the exact source triples 111 and 000 have equal signed delta, NGD, PGD, ZDR and EGD fields, while both local and global verdicts differ. All five source leaf statements and the published root are retained; four leaf proof terms and the root are reused verbatim after LF normalization. One finite proof is adapted constructively; the complete original leaf and its E12 quotient prerequisites are preserved and replayed historically. Full-packet/delta/kind bridges reuse current Omega delta_not_determine_local, delta_not_determine_global and kind_eq_iff_delta_eq; named-witness transport keeps both inequalities. Source and Omega no-factor theorems exclude any packet-to-Bool readout recovering either verdict on all eight traces. Sixteen active declarations are checked: fifteen axiom-free and one using only propext. Rust checks all 64 ordered pairs, the six diagnostic collisions, all eight Boolean readouts on the three legal packet values, and rejects malformed packets. The source theorem named local_pass_count is an individual Boolean-verdict claim, not a general list-count or empirical sufficiency theorem. Published papers remain unchanged; no LGGR deletion or complete publication migration is certified.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host and Boolean verdict triples.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Current Omega delta non-sufficiency and kind/delta equivalence, connected to the complete packet.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source carrier, defect classifier and source/Omega adapter.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Source local/global verdict definitions.*
  - `DER-9116` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact five-field packet, diagnostic quotient and packet transport.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIPacketInsufficiency` (`lean4/WitnessedDifference/LggrIPacketInsufficiency.lean`) and Rust implementation `code/rust/src/spine/information/lggr_packet_insufficiency.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: E13 full defect-packet non-sufficiency: the exact source triples 111 and 000 have equal signed delta, NGD, PGD, ZDR and EGD fields, while both local and global verdicts differ. All five source leaf statements and the published root are retained; four leaf proof terms and the root are reused verbatim after LF normalization. One finite proof is adapted constructively; the complete original leaf and its E12 quotient prerequisites are preserved and replayed historically. Full-packet/delta/kind bridges reuse current Omega delta_not_determine_local, delta_not_determine_global and kind_eq_iff_delta_eq; named-witness transport keeps both inequalities. Source and Omega no-factor theorems exclude any packet-to-Bool readout recovering either verdict on all eight traces. Sixteen active declarations are checked: fifteen axiom-free and one using only propext. Rust checks all 64 ordered pairs, the six diagnostic collisions, all eight Boolean readouts on the three legal packet values, and rejects malformed packets. The source theorem named local_pass_count is an individual Boolean-verdict claim, not a general list-count or empirical sufficiency theorem. Published papers remain unchanged; no LGGR deletion or complete publication migration is certified.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `diagnostic_dashboard_zero_implies_defect_packet_eq`, `defect_packet_eq_does_not_imply_diagnostic_dashboard_zero`, `same_defect_packet_can_have_different_local_and_global_verdicts`, `defect_packet_does_not_determine_local_pass_count`, `defect_packet_does_not_determine_global_verdict`, `E13_defect_packet_non_sufficiency`, `omega_packet_eq_iff_delta_eq`, `source_packet_eq_iff_omega_kind`, `omega_packet_not_determine_local`, `omega_packet_not_determine_global`, `source_verdicts`, `omega_exact_witness`, `source_local_no_factor`, `source_global_no_factor`, `omega_local_no_factor`, `omega_global_no_factor`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9117/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_packet_insufficiency.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9117_lggr_i_e13_packet_insufficiency.md`, `dag/derivations/09_information/der_9117/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIPacketInsufficiency.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9118` · LGGR I E14: full packet plus either verdict reconstructs the dashboard

- **Code**: `LGGR-I-E14-ONE-BIT-RECONSTRUCTION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  E14 one-bit reconstruction for the complete five-field defect packet. Both packet-plus-local and packet-plus-global equality are equivalent to diagnostic equality; either supplied absolute verdict determines the other, and both packet/bit pairs factor through the diagnostic quotient. All six source leaf statements, both pair definitions and the published root are retained. Four leaf proof terms and the root are reused unchanged after LF normalization; two finite equivalence statements have constructive replacements, with original terms and prerequisite proofs preserved and replayed separately. Full-packet bridges invoke current Omega delta reconstruction and kind/bit equivalences; actual source/Omega quotient factors, computation, correspondence, source uniqueness and transported factor existence connect the entire source result. Twenty-three active declarations are checked: eight axiom-free and fifteen using only propext and/or Quot.sound. Rust reuses the finite factor engine and independently reconstructs both verdicts, rejecting malformed packets and incompatible packet/bit combinations. The executable comparison covers all eight traces, all 64 ordered pairs and all 8192 signed-i8 packet/bit inputs in both directions. Four admissible inputs per direction correspond to the four absolute dashboards. This is a supplied finite Boolean-verdict theorem, not evaluator adequacy, physical reconstruction or complete publication migration. Published papers are unchanged and LGGR deletion remains disabled.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host and Boolean verdict carrier.*
  - `DER-05` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing unary factor construction and uniqueness.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Current Omega delta-plus-bit reconstruction and kind-plus-bit diagnostic equivalences.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source carrier, metric classifiers and source/Omega adapter.*
  - `DER-9116` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Complete defect packet, diagnostic quotient, actual quotient maps and packet congruence.*
  - `DER-9117` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Full packet/delta/kind correspondence, verdict transport and necessity of adding an absolute bit.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIOneBitReconstruction` (`lean4/WitnessedDifference/LggrIOneBitReconstruction.lean`) and Rust implementation `code/rust/src/spine/information/lggr_one_bit_reconstruction.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: E14 one-bit reconstruction for the complete five-field defect packet. Both packet-plus-local and packet-plus-global equality are equivalent to diagnostic equality; either supplied absolute verdict determines the other, and both packet/bit pairs factor through the diagnostic quotient. All six source leaf statements, both pair definitions and the published root are retained. Four leaf proof terms and the root are reused unchanged after LF normalization; two finite equivalence statements have constructive replacements, with original terms and prerequisite proofs preserved and replayed separately. Full-packet bridges invoke current Omega delta reconstruction and kind/bit equivalences; actual source/Omega quotient factors, computation, correspondence, source uniqueness and transported factor existence connect the entire source result. Twenty-three active declarations are checked: eight axiom-free and fifteen using only propext and/or Quot.sound. Rust reuses the finite factor engine and independently reconstructs both verdicts, rejecting malformed packets and incompatible packet/bit combinations. The executable comparison covers all eight traces, all 64 ordered pairs and all 8192 signed-i8 packet/bit inputs in both directions. Four admissible inputs per direction correspond to the four absolute dashboards. This is a supplied finite Boolean-verdict theorem, not evaluator adequacy, physical reconstruction or complete publication migration. Published papers are unchanged and LGGR deletion remains disabled.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (23)**: `defect_packet_with_local_eq_iff_diagnostic_dashboard_zero`, `defect_packet_with_global_eq_iff_diagnostic_dashboard_zero`, `defect_packet_plus_local_determines_global`, `defect_packet_plus_global_determines_local`, `defect_packet_with_local_factors_through_diagnostic_dashboard`, `defect_packet_with_global_factors_through_diagnostic_dashboard`, `E14_defect_packet_plus_local_determines_global`, `source_local_pair`, `source_global_pair`, `omega_packet_plus_local_determines_global`, `omega_packet_plus_global_determines_local`, `omega_local_pair_iff_diagnostic`, `omega_global_pair_iff_diagnostic`, `source_local_factor_mk`, `source_global_factor_mk`, `omega_local_factor_mk`, `omega_global_factor_mk`, `local_factor_correspondence`, `global_factor_correspondence`, `source_local_factor_unique`, `source_global_factor_unique`, `source_local_factor_via_omega`, `source_global_factor_via_omega`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9118/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_one_bit_reconstruction.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9118_lggr_i_e14_one_bit_reconstruction.md`, `dag/derivations/09_information/der_9118/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIOneBitReconstruction.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9119` · LGGR I E15: exact defect-kind normal form and verdict reconstruction

- **Code**: `LGGR-I-E15-DEFECT-KIND-NORMAL-FORM` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  E15 defect-kind normal form: equality of the complete five-field defect packet is equivalent to equality of the source NGD/PGD/ZDR kind. Kind plus either absolute verdict characterizes the diagnostic quotient and determines the other verdict; both kind/verdict pairs factor through that quotient. All seven source leaf statements, the kind and pair definitions and the published root are retained. Four leaf proof terms and the root are reused unchanged after LF normalization; three finite equivalences have constructive replacements, with original terms and prerequisites preserved and replayed separately. Explicit mutually inverse enum maps connect source kinds to current Omega negative/positive/zero kinds; full-packet and verdict bridges invoke existing Omega classification and reconstruction theorems. Actual source/Omega quotient functions, computation, correspondence, uniqueness and transported factor existence complete the import. Twenty-nine active declarations are checked: eighteen axiom-free, three using propext and eight using Quot.sound. Rust checks all eight traces, 64 ordered pairs, three exact normal forms, both verdict reconstruction directions and all 4096 signed-i8/four-Boolean packet inputs. Only three packets are admitted. This is a finite supplied-verdict classification, not evaluator adequacy, physical reconstruction or complete publication migration. Published papers remain unchanged and LGGR deletion remains disabled.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host and Boolean verdict carrier.*
  - `DER-05` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing unary factor construction and uniqueness.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Current Omega kind classification, diagnostic equivalences and delta/verdict reconstruction.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source carrier, metric classifiers and source/Omega adapter.*
  - `DER-9116` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Complete defect packet and actual diagnostic quotient maps.*
  - `DER-9117` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Complete source packet equality iff Omega kind equality and both verdict transports.*
  - `DER-9118` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Preserved source prerequisite and guarded Rust reconstruction from complete normal-form packets.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIDefectKindNormalForm` (`lean4/WitnessedDifference/LggrIDefectKindNormalForm.lean`) and Rust implementation `code/rust/src/spine/information/lggr_defect_kind.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: E15 defect-kind normal form: equality of the complete five-field defect packet is equivalent to equality of the source NGD/PGD/ZDR kind. Kind plus either absolute verdict characterizes the diagnostic quotient and determines the other verdict; both kind/verdict pairs factor through that quotient. All seven source leaf statements, the kind and pair definitions and the published root are retained. Four leaf proof terms and the root are reused unchanged after LF normalization; three finite equivalences have constructive replacements, with original terms and prerequisites preserved and replayed separately. Explicit mutually inverse enum maps connect source kinds to current Omega negative/positive/zero kinds; full-packet and verdict bridges invoke existing Omega classification and reconstruction theorems. Actual source/Omega quotient functions, computation, correspondence, uniqueness and transported factor existence complete the import. Twenty-nine active declarations are checked: eighteen axiom-free, three using propext and eight using Quot.sound. Rust checks all eight traces, 64 ordered pairs, three exact normal forms, both verdict reconstruction directions and all 4096 signed-i8/four-Boolean packet inputs. Only three packets are admitted. This is a finite supplied-verdict classification, not evaluator adequacy, physical reconstruction or complete publication migration. Published papers remain unchanged and LGGR deletion remains disabled.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (29)**: `defect_packet_eq_iff_defect_kind_eq`, `defect_kind_with_local_eq_iff_diagnostic_dashboard_zero`, `defect_kind_with_global_eq_iff_diagnostic_dashboard_zero`, `defect_kind_plus_local_determines_global`, `defect_kind_plus_global_determines_local`, `defect_kind_with_local_factors_through_diagnostic_dashboard`, `defect_kind_with_global_factors_through_diagnostic_dashboard`, `E15_defect_packet_eq_iff_defect_kind_eq`, `kind_left_inverse`, `kind_right_inverse`, `kind_correspondence`, `packet_equivalence_via_omega`, `pair_left_inverse`, `source_local_pair`, `source_global_pair`, `source_local_reconstruction_via_omega`, `source_global_reconstruction_via_omega`, `omega_local_pair_iff_diagnostic`, `omega_global_pair_iff_diagnostic`, `source_local_factor_mk`, `source_global_factor_mk`, `omega_local_factor_mk`, `omega_global_factor_mk`, `local_factor_correspondence`, `global_factor_correspondence`, ... (29 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/der_9119/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_defect_kind.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9119_lggr_i_e15_defect_kind.md`, `dag/derivations/09_information/der_9119/evidence/source_custody.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIDefectKindNormalForm.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9120` · LGGR I E16: no Boolean key and the exact four-class diagnostic quotient

- **Code**: `LGGR-I-E16-BOOL-KEY-MINIMALITY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  E16: no Boolean key exactly represents diagnostic equivalence on the eight supplied-verdict traces. All three source leaf statements and the published root are retained; one leaf proof term and the root are reused unchanged after LF normalization, and two leaf proofs are constructively adapted with originals replayed separately. Existing Omega no-Bool, no-Fin-3 and exact-Fin-4 results transfer across the source/target equivalence. Actual diagnostic quotient functions have checked inverse laws with Fin 4, unique on representatives and compatible with the Omega quotient. The published ledger says three-class diagnostic quotient; only the claim that three distinct classes suffice to rule out Bool is valid. The actual quotient has four classes, with fibers 3,3,1,1; this discrepancy is recorded without changing the publication. Nineteen active theorems: eight axiom-free, six using propext and five using propext plus Quot.sound. Rust enumerates all 72,353 two-, three- and four-valued trace keys. Actual Lean checks all 256 Boolean trace keys and 353 quotient readouts, with 33 corrupted tables rejected. The cost is the number of key values for exact diagnostic equality; no physical bit, evaluator adequacy or complete publication migration claim. LGGR deletion remains disabled.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host and Boolean verdict carrier.*
  - `DER-05` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing unary factor construction and uniqueness.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing no-Bool, no-Fin-3 and exact-Fin-4 diagnostic key proofs.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact source carrier and source/Omega adapter.*
  - `DER-9108` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Inverse trace transport for exact key impossibility and reversed Rust enumeration.*
  - `DER-9116` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Actual diagnostic quotient maps and relation correspondence.*
  - `DER-9117` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact named source witness triples.*
  - `DER-9119` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Preserved source prerequisite context; separates three defect-kind classes from four diagnostic classes.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIBoolKeyMinimality` (`lean4/WitnessedDifference/LggrIBoolKeyMinimality.lean`) and Rust implementation `code/rust/src/spine/information/lggr_bool_key.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: E16: no Boolean key exactly represents diagnostic equivalence on the eight supplied-verdict traces. All three source leaf statements and the published root are retained; one leaf proof term and the root are reused unchanged after LF normalization, and two leaf proofs are constructively adapted with originals replayed separately. Existing Omega no-Bool, no-Fin-3 and exact-Fin-4 results transfer across the source/target equivalence. Actual diagnostic quotient functions have checked inverse laws with Fin 4, unique on representatives and compatible with the Omega quotient. The published ledger says three-class diagnostic quotient; only the claim that three distinct classes suffice to rule out Bool is valid. The actual quotient has four classes, with fibers 3,3,1,1; this discrepancy is recorded without changing the publication. Nineteen active theorems: eight axiom-free, six using propext and five using propext plus Quot.sound. Rust enumerates all 72,353 two-, three- and four-valued trace keys. Actual Lean checks all 256 Boolean trace keys and 353 quotient readouts, with 33 corrupted tables rejected. The cost is the number of key values for exact diagnostic equality; no physical bit, evaluator adequacy or complete publication migration claim. LGGR deletion remains disabled.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (19)**: `three_pairwise_distinct_diagnostic_classes`, `bool_dashboard_cannot_be_exact_diagnostic_dashboard`, `exact_diagnostic_dashboard_needs_non_bool_key`, `E16_bool_dashboard_cannot_be_exact`, `named_witness_correspondence`, `three_classes_via_omega`, `source_no_bool_key_via_omega`, `source_no_three_key_via_omega`, `source_key4_exact`, `key_representative_roundtrip`, `key_factor_mk`, `key_factor_right_inverse`, `key_factor_left_inverse`, `representatives_distinct`, `source_key_factor_unique`, `omega_key_factor_mk`, `key_factor_correspondence`, `quotient_no_bool_key`, `quotient_no_three_key`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9120/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_bool_key.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9120_lggr_i_e16_bool_key.md`, `dag/derivations/09_information/der_9120/evidence/source_custody.json`, `dag/derivations/09_information/der_9120/evidence/claim_correction.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIBoolKeyMinimality.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9121` · LGGR I E17: exact carrier-kernel quotient and induced readout transport

- **Code**: `LGGR-I-E17-CARRIER-KERNEL-QUOTIENT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  E17: equality of two supplied carrier values is exactly the carrier-kernel zero relation and exactly equality of their quotient classes. The source carrierKernelPD, induced evaluator, two source proof texts and both published root/compatibility declarations are preserved unchanged. Existing Omega classOf_eq_iff_zeroRel, unary factor/uniqueness and quotient-subsingleton results support actual mutually inverse source/Omega quotient maps, faithful realized carrier keys and induced Boolean readout factors. Empty carriers have no quotient elements; a constant carrier has a subsingleton quotient, without assuming its codomain is realized or the projection is surjective. Twenty-six active declarations: thirteen axiom-free, eight with Quot.sound only and five with propext plus Quot.sound. Rust and actual Lean compare all 499 projections for domain/codomain sizes 0..4, 6,694 ordered pairs and 6,559 Boolean evaluators. Rust additionally checks three eight-point boundary maps and 768 evaluators. The exact legacy Python fixture is retained in Rust; noncolliding pairs, malformed maps, invalid classes and non-Boolean tables are refused. The alias E17_carrier_cannot_separate_witness denotes only the collision relation; verdict impossibility belongs to I1. No semantic witness classifier, evaluator adequacy or complete publication migration is inferred. Published papers remain unchanged and LGGR deletion remains disabled.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, types, carrier projection and Boolean readout.*
  - `DER-05` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing quotient class equality, unary factors, uniqueness and subsingleton criterion.*
  - `DER-9108` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact preserved source PrimitiveDifference construction and quotient declarations.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrICarrierKernel` (`lean4/WitnessedDifference/LggrICarrierKernel.lean`) and Rust implementation `code/rust/src/spine/information/lggr_carrier_kernel.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: E17: equality of two supplied carrier values is exactly the carrier-kernel zero relation and exactly equality of their quotient classes. The source carrierKernelPD, induced evaluator, two source proof texts and both published root/compatibility declarations are preserved unchanged. Existing Omega classOf_eq_iff_zeroRel, unary factor/uniqueness and quotient-subsingleton results support actual mutually inverse source/Omega quotient maps, faithful realized carrier keys and induced Boolean readout factors. Empty carriers have no quotient elements; a constant carrier has a subsingleton quotient, without assuming its codomain is realized or the projection is surjective. Twenty-six active declarations: thirteen axiom-free, eight with Quot.sound only and five with propext plus Quot.sound. Rust and actual Lean compare all 499 projections for domain/codomain sizes 0..4, 6,694 ordered pairs and 6,559 Boolean evaluators. Rust additionally checks three eight-point boundary maps and 768 evaluators. The exact legacy Python fixture is retained in Rust; noncolliding pairs, malformed maps, invalid classes and non-Boolean tables are refused. The alias E17_carrier_cannot_separate_witness denotes only the collision relation; verdict impossibility belongs to I1. No semantic witness classifier, evaluator adequacy or complete publication migration is inferred. Published papers remain unchanged and LGGR deletion remains disabled.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (26)**: `carrierKernelPD_zeroRel`, `kernel_constancy`, `E17_carrier_collision_induces_zero_relation`, `E17_carrier_cannot_separate_witness`, `omega_relation`, `relation_correspondence`, `to_omega_mk`, `from_omega_mk`, `quotient_left_inverse`, `quotient_right_inverse`, `source_class_eq_iff_carrier`, `collision_classes`, `separation_classes`, `source_key_mk`, `omega_key_mk`, `key_correspondence`, `source_key_injective`, `source_key_realized`, `source_readout_mk`, `omega_readout_mk`, `readout_correspondence`, `source_readout_unique`, `source_readout_from_key`, `empty_source_quotient`, `empty_omega_quotient`, ... (26 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/der_9121/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_carrier_kernel.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9121_lggr_i_e17_carrier_kernel.md`, `dag/derivations/09_information/der_9121/evidence/source_custody.json`, `dag/derivations/09_information/der_9121/evidence/legacy_checker_reference.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrICarrierKernel.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9122` · LGGR I E18: global-failure partition and exact source count transport

- **Code**: `LGGR-I-E18-GLOBAL-FAILURE-PARTITION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  E18: every list of supplied Boolean verdict triples has global-failure count equal to NGD count plus LRGR count. The three supporting source proof texts and published root are retained unchanged; the exact predicates and counters are identified with current Omega, and failures_eq_ngd_add_lrgr is reused through the existing E1/E2 count adapters. Pointwise classes are disjoint and cover exactly global failures. The strict inequality NGD < failures is equivalent to an LRGR occurrence; the legacy helper deliberately requires both NGD and LRGR occurrences. Fourteen active declarations: eight axiom-free and six using propext plus Quot.sound. Rust and actual Lean check all 37,449 Boolean lists of lengths 0..5 using the retained E6/E2 occurrence tables. Rust separately preserves the exact historical four-trace fixture and empty-input/both-witness refusals, checks duplicate occurrences and rejects inconsistent or overflowing supplied counts. The count theorem includes empty lists; the legacy report API does not. No evaluator adequacy, external truth classifier, physical result or complete publication migration is inferred. LGGR deletion remains disabled.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, Boolean verdict triples, finite lists and occurrence counts.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing arbitrary-list failure partition, positive-count witness criterion and strict-gap characterization.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Retained E1/E2 source definitions, triple map, predicate and count correspondence.*
  - `DER-9110` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Retained E6 occurrence table and source counter definitions reused by the independent executable comparison.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LggrIGlobalFailure` (`lean4/WitnessedDifference/LggrIGlobalFailure.lean`) and Rust implementation `code/rust/src/spine/information/lggr_global_failure.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: E18: every list of supplied Boolean verdict triples has global-failure count equal to NGD count plus LRGR count. The three supporting source proof texts and published root are retained unchanged; the exact predicates and counters are identified with current Omega, and failures_eq_ngd_add_lrgr is reused through the existing E1/E2 count adapters. Pointwise classes are disjoint and cover exactly global failures. The strict inequality NGD < failures is equivalent to an LRGR occurrence; the legacy helper deliberately requires both NGD and LRGR occurrences. Fourteen active declarations: eight axiom-free and six using propext plus Quot.sound. Rust and actual Lean check all 37,449 Boolean lists of lengths 0..5 using the retained E6/E2 occurrence tables. Rust separately preserves the exact historical four-trace fixture and empty-input/both-witness refusals, checks duplicate occurrences and rejects inconsistent or overflowing supplied counts. The count theorem includes empty lists; the legacy report API does not. No evaluator adequacy, external truth classifier, physical result or complete publication migration is inferred. LGGR deletion remains disabled.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (14)**: `sample_count_eq_global_pass_add_global_failure`, `global_failure_indicator_eq_ngd_add_lrgr`, `global_failure_count_eq_ngd_add_lrgr`, `E18_global_failure_decomposition`, `source_lrgr`, `source_failure`, `source_lrgr_count`, `source_failure_count`, `source_partition_from_omega`, `failure_iff_ngd_or_lrgr`, `failure_classes_disjoint`, `source_strict_gap`, `source_guarded_strict_gap`, `empty_counts`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9122/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/tests/spine/information.rs`, `code/rust/src/checks/checks_g09/tests/test_lggr_global_failure.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9122_lggr_i_e18_global_failure.md`, `dag/derivations/09_information/der_9122/evidence/source_custody.json`, `dag/derivations/09_information/der_9122/evidence/legacy_checker_reference.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LggrIGlobalFailure.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9123` · Constructive ordered-field support: explicit comparison and exact product differences

- **Code**: `CONSTRUCTIVE-ORDERED-FIELD-SUPPORT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Under a supplied Lean core linearly ordered field with explicit decidable comparison, 22 theorems establish constructive order conversions, signs of products and inverses, multiplication monotonicity, subtraction identities and exact product-difference quotient decompositions. Six named instances derive equality and strict-order decisions plus associative and commutative operations from those same assumptions. All 28 declarations exclude Classical.choice and sorryAx; actual logical axioms are at most propext and Quot.sound. Independent exact Rust checks cover 49 pairs, 343 triples, 2401 quadruples and 16807 quotient cases over seven rational inputs, including zero and negative boundary controls. Twenty-two altered theorem statements are checked for Lean rejection with a compiling original. This is generic host support motivated by LGGR Volume I F2, not yet a derivative, an interior-optimum theorem, an inhabited rational field adapter, or a construction of the real numbers. The field and its order laws are quantified supplied data, not derived from the initial mark. Quotient identities include zero denominators under the field inverse-zero convention and do not cancel division by zero. F2 remains incomplete; no LGGR deletion is enabled.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied core host and quantified Field/OrderedRing/lawful linear order with explicit DecidableLE; this conditional support does not construct the host or derive it from the initial mark.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ConstructiveOrderedField` (`lean4/WitnessedDifference/ConstructiveOrderedField.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Under a supplied Lean core linearly ordered field with explicit decidable comparison, 22 theorems establish constructive order conversions, signs of products and inverses, multiplication monotonicity, subtraction identities and exact product-difference quotient decompositions. Six named instances derive equality and strict-order decisions plus associative and commutative operations from those same assumptions. All 28 declarations exclude Classical.choice and sorryAx; actual logical axioms are at most propext and Quot.sound. Independent exact Rust checks cover 49 pairs, 343 triples, 2401 quadruples and 16807 quotient cases over seven rational inputs, including zero and negative boundary controls. Twenty-two altered theorem statements are checked for Lean rejection with a compiling original. This is generic host support motivated by LGGR Volume I F2, not yet a derivative, an interior-optimum theorem, an inhabited rational field adapter, or a construction of the real numbers. The field and its order laws are quantified supplied data, not derived from the initial mark. Quotient identities include zero denominators under the field inverse-zero convention and do not cancel division by zero. F2 remains incomplete; no LGGR deletion is enabled.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (22)**: `le_of_not_le`, `lt_of_not_le`, `le_of_not_lt`, `lt_of_le_of_ne`, `not_lt_of_le`, `mul_nonneg`, `sub_mul`, `mul_sub`, `mul_le_right`, `mul_le_left`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_nonpos_of_nonpos_of_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `inv_pos`, `sub_add_sub_cancel`, `add_sub_add`, `product_sub`, `product_error`, `quotient_add`, `quotient_product_sub`, `sub_nonpos`, `neg_lt_neg`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9123/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/test_constructive_ordered_field.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9123_constructive_ordered_field.md`, `dag/derivations/09_information/der_9123/evidence/source_custody.json`, `dag/derivations/09_information/der_9123/evidence/validation.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/ConstructiveOrderedField.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9124` · Constructive rational host: existing quotient with checked field and order instances

- **Code**: `CONSTRUCTIVE-RATIONAL-ORDERED-FIELD-HOST` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The existing constructive rational quotient Q of positive-denominator integer pairs carries Lean core Field, lawful linear order, ordered addition and OrderedRing instances, with an explicit decidable non-strict order. Eleven new theorems and six named instances reuse the unchanged arithmetic, inverse, quotient and order proofs from FiniteHermitianization. All 17 declarations use only propext and Quot.sound, with no Classical.choice or sorryAx. Rust and executable Lean agree on 805 ordered rows: 21 raw rational inputs, 42 scaled representatives, 441 pairs, 343 triples, 105 natural powers and 147 integer powers. Nineteen corrupted tables are rejected; seventeen altered proofs or instance operations fail Lean elaboration with a compiling original. Exact arithmetic checks include zero inverse, negative powers, noncanonical representatives, casts and signed scalar action. This constructs an inhabited rational ordered-field host for the later F2 analysis, not the real numbers, real completeness, a derivative or an extremum theorem. Standard field totalization sets the inverse of zero to zero; no nonzero cancellation is asserted there. Published LGGR sources remain intact and complete F2 import and deletion eligibility remain false.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core with Int, Nat, inductive types, quotient, propext and Quot.sound; no real-number or analytic completion is supplied by this node.*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses the unchanged constructive Q quotient, arithmetic and inverse laws, order and decidable comparisons. Adds standard core field/order interfaces without reimplementing or modifying Q.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ConstructiveRationalHost` (`lean4/WitnessedDifference/ConstructiveRationalHost.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The existing constructive rational quotient Q of positive-denominator integer pairs carries Lean core Field, lawful linear order, ordered addition and OrderedRing instances, with an explicit decidable non-strict order. Eleven new theorems and six named instances reuse the unchanged arithmetic, inverse, quotient and order proofs from FiniteHermitianization. All 17 declarations use only propext and Quot.sound, with no Classical.choice or sorryAx. Rust and executable Lean agree on 805 ordered rows: 21 raw rational inputs, 42 scaled representatives, 441 pairs, 343 triples, 105 natural powers and 147 integer powers. Nineteen corrupted tables are rejected; seventeen altered proofs or instance operations fail Lean elaboration with a compiling original. Exact arithmetic checks include zero inverse, negative powers, noncanonical representatives, casts and signed scalar action. This constructs an inhabited rational ordered-field host for the later F2 analysis, not the real numbers, real completeness, a derivative or an extremum theorem. Standard field totalization sets the inverse of zero to zero; no nonzero cancellation is asserted there. Published LGGR sources remain intact and complete F2 import and deletion eligibility remain false.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `ofInt_add`, `ofInt_neg`, `zero_ne_one`, `inv_ne_zero`, `inv_inv`, `zpow_neg`, `le_refl`, `le_antisymm`, `le_total`, `le_trans`, `lt_iff_sub_pos`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9124/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/test_constructive_rational_host.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9124_constructive_rational_host.md`, `dag/derivations/09_information/der_9124/evidence/source_custody.json`, `dag/derivations/09_information/der_9124/evidence/validation.json`, `lean4/DerivationSources/09_information/der_9124/evidence/RationalHostOracle.lean`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/ConstructiveRationalHost.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9125` · Local epsilon-delta calculus over an ordered field

- **Code**: `LOCAL-ORDERED-FIELD-CALCULUS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Over a supplied decidably linearly ordered field, punctured epsilon-delta limits obey constant, identity, sum, negation, product and uniqueness laws. Actual difference-quotient derivatives obey the product rule and are unique. A differentiable local maximum has derivative zero; this applies to a maximum relative to [0,1] only when 0<a<1. No completeness, Archimedean law, constructed real host or arbitrary extremum existence is asserted.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean host and decidably ordered field; no real completeness.*
  - `DER-9123` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports the checked algebra or local-calculus laws; limit and derivative laws follow from their definitions.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LocalCalculus` (`lean4/WitnessedDifference/LocalCalculus.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Over a supplied decidably linearly ordered field, punctured epsilon-delta limits obey constant, identity, sum, negation, product and uniqueness laws. Actual difference-quotient derivatives obey the product rule and are unique. A differentiable local maximum has derivative zero; this applies to a maximum relative to [0,1] only when 0<a<1. No completeness, Archimedean law, constructed real host or arbitrary extremum existence is asserted.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (44)**: `meet_pos`, `meet_le_left`, `meet_le_right`, `mag_nonneg`, `le_mag`, `neg_le_mag`, `mag_le`, `mag_zero`, `mag_of_nonneg`, `mag_neg`, `mag_add`, `mag_sub_swap`, `mag_sub_bound`, `mag_mul`, `mag_lt_iff`, `mag_pos`, `two_pos`, `half_pos`, `half_add`, `half_lt`, `positive_div`, `bounded_mul`, `limit_congr`, `limit_const`, `limit_id`, ... (44 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/der_9125/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/test_f2_calculus.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/f2_local_calculus.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/LocalCalculus.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9126` · LGGR F2: derivative and necessary interior condition

- **Code**: `LGGR-F2-ACTIVATION-SCORE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For supplied field-valued C and D differentiable at a with derivatives c and d, S(x)=C(x)*(1-D(x)) has derivative c*(1-D(a))-C(a)*d. At an interior local maximum relative to [0,1], c*(1-D(a))=C(a)*d. Rational examples exhibit a quadratic peak and give counterexamples to omitting interiority, differentiability or treating stationarity as sufficient. The archived integer expression and conditional rearrangement are retained as algebraic baselines. This is the local-calculus F2 reconstruction; the literal real-valued source specialization remains open, complete_f2_import and LGGR deletion eligibility stay false.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean host and decidably ordered field; no real completeness.*
  - `DER-9125` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports the checked algebra or local-calculus laws; limit and derivative laws follow from their definitions.*
  - `DER-9124` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Constructive rational field for inhabited examples and counterexamples.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ActivationScore` (`lean4/WitnessedDifference/ActivationScore.lean`) and Rust implementation `code/rust/src/checks/checks_g09/src/activation_foc.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For supplied field-valued C and D differentiable at a with derivatives c and d, S(x)=C(x)*(1-D(x)) has derivative c*(1-D(a))-C(a)*d. At an interior local maximum relative to [0,1], c*(1-D(a))=C(a)*d. Rational examples exhibit a quadratic peak and give counterexamples to omitting interiority, differentiability or treating stationarity as sufficient. The archived integer expression and conditional rearrangement are retained as algebraic baselines. This is the local-calculus F2 reconstruction; the literal real-valued source specialization remains open, complete_f2_import and LGGR deletion eligibility stay false.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (15)**: `activation_derivative`, `activation_interior_condition`, `activation_derivative_formula`, `activation_first_order_condition`, `mid_interior`, `peak_derivative`, `peak_gap`, `peak_maximum`, `peak_stationary`, `peak_balance`, `boundary_control`, `bowl_stationary`, `bowl_not_maximum`, `cusp_maximum`, `cusp_no_derivative`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9126/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/src/checks/checks_g09/tests/test_f2_calculus.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g09/tests/test_activation_foc.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/f2_local_calculus.md`, `dag/derivations/09_information/f2_activation_helper.md`, `dag/derivations/09_information/der_9126/helper_port/source_custody.json`, `dag/derivations/09_information/der_9126/helper_port/validation.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/ActivationScore.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9127` · LGGR F2: interval curves and extension-independent interior derivatives

- **Code**: `LGGR-F2-INTERVAL-DOMAIN` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Over a supplied decidably linearly ordered field, curves on the subtype [0,1] have a punctured domain derivative. At 0 < a < 1 this derivative is equivalent to the two-sided derivative of every agreeing total extension. For domain-differentiable C and D, S=C*(1-D) has derivative c*(1-D(a))-C(a)*d at interior a; a relative local maximum implies c*(1-D(a))=C(a)*d. The 24 named theorems include explicit extension and relative-maximum transport, rational peak, stationary minimum, cusp and endpoint controls. At zero, x and absolute value agree on the interval but disagree in two-sided differentiability. This registers the reviewed scoped proof without changing it. A constructed real carrier and native derivative/topology compatibility remain open; complete_f2_import and LGGR deletion eligibility remain false.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean host and decidably linearly ordered field; no real completeness.*
  - `DER-9126` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports activation-score and local-calculus laws; transports them to interval subtype curves.*
  - `DER-9124` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Constructive rational host for the explicit examples and boundary counterexamples.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.F2.IntervalDomain` (`lean4/WitnessedDifference/F2/IntervalDomain.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Over a supplied decidably linearly ordered field, curves on the subtype [0,1] have a punctured domain derivative. At 0 < a < 1 this derivative is equivalent to the two-sided derivative of every agreeing total extension. For domain-differentiable C and D, S=C*(1-D) has derivative c*(1-D(a))-C(a)*d at interior a; a relative local maximum implies c*(1-D(a))=C(a)*d. The 24 named theorems include explicit extension and relative-maximum transport, rational peak, stationary minimum, cusp and endpoint controls. At zero, x and absolute value agree on the interval but disagree in two-sided differentiability. This registers the reviewed scoped proof without changing it. A constructed real carrier and native derivative/topology compatibility remain open; complete_f2_import and LGGR deletion eligibility remain false.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (24)**: `F2IntervalDomain.extend_agrees`, `F2IntervalDomain.small_increment_in_unit`, `F2IntervalDomain.restrict_derivative`, `F2IntervalDomain.derivative_of_extension`, `F2IntervalDomain.derivative_iff_extension`, `F2IntervalDomain.extension_independent`, `F2IntervalDomain.max_iff_extension`, `F2IntervalDomain.score_extension`, `F2IntervalDomain.activation_derivative`, `F2IntervalDomain.activation_interior_condition`, `F2IntervalDomain.id_extends`, `F2IntervalDomain.mag_extends`, `F2IntervalDomain.id_unit_derivative`, `F2IntervalDomain.peak_unit_maximum`, `F2IntervalDomain.peak_unit_balance`, `F2IntervalDomain.peak_unit_derivative`, `F2IntervalDomain.bowl_unit_stationary`, `F2IntervalDomain.bowl_unit_not_maximum`, `F2IntervalDomain.cusp_unit_maximum`, `F2IntervalDomain.cusp_unit_no_derivative`, `F2IntervalDomain.boundary_maximum_nonstationary`, `F2IntervalDomain.mag_no_derivative_zero`, `F2IntervalDomain.boundary_extension_counterexample`, `F2IntervalDomain.extensions_differ_outside`
  - **Lean verification receipt**: `dag/derivations/09_information/f2_interval_registration/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/test_f2_interval_domain.rs`, `code/rust/src/checks/checks_g09/tests/test_f2_registration.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/f2_interval_registration/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/F2/IntervalDomain.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9128` · LGGR F4: common support, hard veto and conditional Gibbs normalization

- **Code**: `LGGR-F4-PRODUCT-OF-EXPERTS` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `f4_real_gibbs_weight_terms`
- **1. Statement and Terms (`holds_on`)**:
  For arbitrary finite lists of nonnegative scores over a supplied decidably ordered field, a positive sum of expert products is equivalent to at least one candidate having every expert score positive. Empty joint support has zero denominator and is refused. Under a positive denominator, normalized masses are nonnegative, bounded by one and sum to one; any zero expert factor vetoes its candidate. For a supplied positive Gibbs weight with weight(0)=1 and weight(a+b)=weight(a)*weight(b), candidate-independent positive expert constants factor out and cancel, leaving the weight of the summed energy over its finite normalizer. A nonconstant dyadic natural-energy instance and exact source rational fixtures are checked. Thirty-two Lean declarations reuse the existing constructive ordered-field and rational host. The Rust source port retains log-domain scaling, full validation after zero factors, the original two distributions and the 1100-expert underflow fixture. Actual Lean and independent integer-product Rust agree on 21297 matrices. The literal real exponential and its law are not constructed; no floating-point all-input accuracy or empirical reliability claim is made. Full F4 import and LGGR deletion eligibility remain false.
  *Terms required*: `S0_lean_core_host`, `f4_real_gibbs_weight_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host and decidably ordered field.*
  - `OWE-205` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Real Gibbs interpretation requires the explicitly supplied positive multiplicative weight law.*
  - `DER-9124` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing rational quotient and standard field/order instances instantiate exact fixtures.*
  - `DER-9123` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses ConstructiveOrderedField nonnegativity, reciprocal positivity and quotient additivity.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ProductOfExperts` (`lean4/WitnessedDifference/ProductOfExperts.lean`) and Rust implementation `code/rust/src/checks/checks_g09/src/product_of_experts.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `f4_real_gibbs_weight_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: For arbitrary finite lists of nonnegative scores over a supplied decidably ordered field, a positive sum of expert products is equivalent to at least one candidate having every expert score positive. Empty joint support has zero denominator and is refused. Under a positive denominator, normalized masses are nonnegative, bounded by one and sum to one; any zero expert factor vetoes its candidate. For a supplied positive Gibbs weight with weight(0)=1 and weight(a+b)=weight(a)*weight(b), candidate-independent positive expert constants factor out and cancel, leaving the weight of the summed energy over its finite normalizer. A nonconstant dyadic natural-energy instance and exact source rational fixtures are checked. Thirty-two Lean declarations reuse the existing constructive ordered-field and rational host. The Rust source port retains log-domain scaling, full validation after zero factors, the original two distributions and the 1100-expert underflow fixture. Actual Lean and independent integer-product Rust agree on 21297 matrices. The literal real exponential and its law are not constructed; no floating-point all-input accuracy or empirical reliability claim is made. Full F4 import and LGGR deletion eligibility remain false.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (32)**: `product_nonnegative`, `product_zero_iff`, `product_positive_iff`, `total_nonnegative`, `member_le_total`, `total_positive_iff`, `masses_nonnegative`, `denominator_positive_iff`, `denominator_zero_iff`, `total_div`, `normalized_total`, `normalized_nonnegative`, `normalized_le_one`, `normalized_hard_veto`, `normalize_none_iff`, `gibbs_product`, `gibbs_positive`, `total_scaled`, `cancel_right_nonzero`, `scaled_ratio`, `normalize_success`, `gibbs_common_scale`, `gibbs_normalized_energy`, `source_fixture_normalized`, `source_veto_normalized`, ... (32 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/der_9128/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/test_product_of_experts.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9128_lggr_i_f4_product_of_experts.md`, `dag/derivations/09_information/der_9128/evidence/source_custody.json`, `dag/derivations/09_information/der_9128/evidence/validation.json`, `lean4/DerivationSources/09_information/der_9128/evidence/PoeOracle.lean`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `CONDITIONALLY_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-205`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/ProductOfExperts.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-205` · LGGR F4: real exponential realization of the Gibbs weight

- **Code**: `LGGR-F4-REAL-GIBBS-WEIGHT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `real_analysis_host_terms`
- **1. Statement and Terms (`holds_on`)**:
  Construct the source-compatible real carrier and exponential used by the paper, establish exp(0)=1, positivity and exp(a+b)=exp(a)*exp(b), and instantiate the F4 GibbsWeight with exp(-J). DER-9128 supplies the finite normalization theorem and the algebra conditional on that weight law, plus a nonconstant dyadic natural-energy instance; it does not identify that instance with the real exponential. Source floating-point checks are finite execution evidence rather than the missing analytic realization. Full F4 migration remains open.
  *Terms required*: `real_analysis_host_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-46` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The real-analysis carrier remains a separate host obligation.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`real_analysis_host_terms`) required to resolve it: Construct the source-compatible real carrier and exponential used by the paper, establish exp(0)=1, positivity and exp(a+b)=exp(a)*exp(b), and instantiate the F4 GibbsWeight with exp(-J). DER-9128 supplies the finite normalization theorem and the algebra conditional on that weight law, plus a nonconstant dyadic natural-energy instance; it does not identify that instance with the real exponential. Source floating-point checks are finite execution evidence rather than the missing analytic realization. Full F4 migration remains open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9128_lggr_i_f4_product_of_experts.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`real_analysis_host_terms`) plus a source-bound verification receipt.

---

### `DER-9129` · LGGR F5 companion: hard conjunction and weighted-vote error tradeoff

- **Code**: `LGGR-F5-EXPERT-AGGREGATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The published F5 statement remains engineering positioning. For the actual binary decision helpers, arbitrary finite reports with nonnegative weights and positive total over a supplied decidably ordered field have score in [0,1]; all-hard-accept implies weighted-vote accept for threshold at most one. Consequently hard conjunction has no more false accepts and no fewer false rejects than the vote on any finite labeled sample with those premises. Positive common weight scaling preserves exact score. The same asymmetric source reports with opposite truth labels give strict opposite total-error preferences, excluding uniform accuracy dominance. Twenty-four Lean declarations reuse finite sum/scaling lemmas and Lean core countP monotonicity. Rust preserves exact verdict types, validation order, empty/zero-total distinctions and inclusive threshold; its bounded census agrees with actual Lean on 7770 cases. This is neither an empirical superiority claim nor a comparison theorem for normalized PoE distribution ranking. No LGGR deletion is authorized.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host and decidably ordered field.*
  - `DER-9128` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses only checked finite total_nonnegative, total_scaled and scaled_ratio; no GibbsWeight or real exponential admission is used.*
  - `DER-9124` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing exact rational host instantiates source fixtures and opposite-truth countermodels.*
  - `DER-9123` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Nonnegative multiplication, reciprocal positivity and order bounds.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ExpertAggregation` (`lean4/WitnessedDifference/ExpertAggregation.lean`) and Rust implementation `code/rust/src/checks/checks_g09/src/expert_aggregation.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The published F5 statement remains engineering positioning. For the actual binary decision helpers, arbitrary finite reports with nonnegative weights and positive total over a supplied decidably ordered field have score in [0,1]; all-hard-accept implies weighted-vote accept for threshold at most one. Consequently hard conjunction has no more false accepts and no fewer false rejects than the vote on any finite labeled sample with those premises. Positive common weight scaling preserves exact score. The same asymmetric source reports with opposite truth labels give strict opposite total-error preferences, excluding uniform accuracy dominance. Twenty-four Lean declarations reuse finite sum/scaling lemmas and Lean core countP monotonicity. Rust preserves exact verdict types, validation order, empty/zero-total distinctions and inclusive threshold; its bounded census agrees with actual Lean on 7770 cases. This is neither an empirical superiority claim nor a comparison theorem for normalized PoE distribution ranking. No LGGR deletion is authorized.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (24)**: `hard_empty`, `hard_iff_all`, `hard_refusal`, `accepted_mass_nonnegative`, `accepted_mass_le_total`, `score_nonnegative`, `score_le_one`, `all_accept_mass`, `all_accept_score`, `hard_accept_implies_vote`, `zero_threshold_accepts_supported`, `total_weight_scaled`, `accepted_mass_scaled`, `score_scaled`, `false_accept_monotone`, `false_reject_antitone`, `expert_false_accept_bound`, `expert_false_reject_bound`, `source_asymmetric_disagreement`, `negative_truth_prefers_hard`, `positive_truth_prefers_vote`, `zero_weights_break_acceptance_inclusion`, `threshold_above_one_breaks_acceptance_inclusion`, `zero_weight_refusal_is_ignored_by_vote`
  - **Lean verification receipt**: `dag/derivations/09_information/der_9129/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/test_expert_aggregation.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9129_lggr_i_f5_expert_aggregation.md`, `dag/derivations/09_information/der_9129/evidence/source_custody.json`, `dag/derivations/09_information/der_9129/evidence/validation.json`, `lean4/DerivationSources/09_information/der_9129/evidence/ExpertOracle.lean`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/ExpertAggregation.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9130` · LGGR I P2: synthetic figure and notebook reproduction with preserved originals

- **Code**: `LGGR-I-P2-SYNTHETIC-FIGURES` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  FINITE_COMPUTATION on the exact LGGR I publication generator and eight shipped notebooks at LGGR commit 5a132051a6ca5f44eed0d3e72c964d524b04208f. The original capture executes all 37 code cells and renders nine figures. Independent Rust reproduces 185 named data/output views, including every figure model, both displayed data frames, the five-trace metrics, the two equal-dashboard counterexamples, boundary/action-weight calculations, guard matrix, cancellation and headless Boolean demonstrations. On the recorded Windows toolchain all 35948 compared numeric values have zero bit differences; the portable finite comparison budget is 32 epsilon times max(1, abs(reference)), with exact integer counts and text. Fifteen existing Lean proofs from ten modules are reused unchanged, their statements and axioms are printed, and fourteen exact count rows agree with Rust. No new Lean theorem is asserted for floating pow/exp or rendering. Eight Rust tests include one altered-output control per named view, sixteen altered/missing/duplicate Lean rows, capture-custody failures and data-sensitive rendering checks for all nine figures. Deterministic Rust SVG and numerical exports are source-hash-bound; original Matplotlib renders, publication PNG/PDF, notebooks and paper remain preserved. The published PNG replay is byte-identical; the replay PDF differs and remains a separate artifact. Publication panel D voting is the imposed synthetic curve 1-0.96^(0.6K), not a consequence of the F5 vote theorem. Grid maxima are not continuous optima, sample flags do not certify evaluator adequacy, and these are not deployment measurements. Full Volume I import and LGGR deletion eligibility remain false.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core, Rust toolchain, source-pinned synthetic inputs, IEEE binary64 and platform exp/pow; no empirical or real-analysis promotion.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing arbitrary-list Boolean count, defect partition, moments and dashboard countermodel proofs support the finite diagnostics.*
  - `DER-364` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact ordered five-trace fixture and original B2 count proofs are reused.*
  - `DER-9101` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Finite compatible-pair composition under its explicit gluing premises; numerical exponential realization remains separate.*
  - `DER-9102` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The supplied-carrier evaluator residual identity explains the synthetic broken-G3 and cancellation views.*
  - `DER-9103` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Four-term evaluator/weight correction supports the reviewer notebook arithmetic.*
  - `DER-9104` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Cancellation does not remove pointwise defects.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact sample metrics, partition, and kernel-error normalization supply the finite identities.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The global-minus-local count gap equals the signed defect sum, including repeated occurrences.*
  - `DER-9107` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Local dashboard non-identification supplies the clean-versus-LGGR contrast.*
  - `DER-9132` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses the separately validated activation numerical helper with the two exact P2 parameter sets; does not invoke a continuous optimizer.*
  - `DER-9128` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses finite normalization/hard-veto proofs and the Rust log-domain helper; real exponential construction remains OWE-205.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation `code/rust/src/checks/checks_g09/src/lggr_synthetic_figures.rs`, `code/rust/src/checks/checks_g09/src/lggr_synthetic_render.rs`, `code/rust/src/checks/checks_g09/src/bin/reproduce_lggr_synthetic_figures.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: FINITE_COMPUTATION on the exact LGGR I publication generator and eight shipped notebooks at LGGR commit 5a132051a6ca5f44eed0d3e72c964d524b04208f. The original capture executes all 37 code cells and renders nine figures. Independent Rust reproduces 185 named data/output views, including every figure model, both displayed data frames, the five-trace metrics, the two equal-dashboard counterexamples, boundary/action-weight calculations, guard matrix, cancellation and headless Boolean demonstrations. On the recorded Windows toolchain all 35948 compared numeric values have zero bit differences; the portable finite comparison budget is 32 epsilon times max(1, abs(reference)), with exact integer counts and text. Fifteen existing Lean proofs from ten modules are reused unchanged, their statements and axioms are printed, and fourteen exact count rows agree with Rust. No new Lean theorem is asserted for floating pow/exp or rendering. Eight Rust tests include one altered-output control per named view, sixteen altered/missing/duplicate Lean rows, capture-custody failures and data-sensitive rendering checks for all nine figures. Deterministic Rust SVG and numerical exports are source-hash-bound; original Matplotlib renders, publication PNG/PDF, notebooks and paper remain preserved. The published PNG replay is byte-identical; the replay PDF differs and remains a separate artifact. Publication panel D voting is the imposed synthetic curve 1-0.96^(0.6K), not a consequence of the F5 vote theorem. Grid maxima are not continuous optima, sample flags do not certify evaluator adequacy, and these are not deployment measurements. Full Volume I import and LGGR deletion eligibility remain false.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_lggr_synthetic_figures.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9130_lggr_i_p2_synthetic_figures.md`, `dag/derivations/09_information/lggr_i_p2_synthetic_figures/producer_inventory.json`, `dag/derivations/09_information/lggr_i_p2_synthetic_figures/cell_correspondence.json`, `dag/derivations/09_information/lggr_i_p2_synthetic_figures/source_custody.json`, `dag/derivations/09_information/lggr_i_p2_synthetic_figures/proof_reuse.json`, `lean4/DerivationSources/09_information/lggr_i_p2_synthetic_figures/P2Oracle.lean`, `dag/derivations/09_information/lggr_i_p2_synthetic_figures/remote_correspondence.json`, `dag/derivations/09_information/lggr_i_p2_synthetic_figures/rust_reproduction/receipt.json`, ... (9 total)
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9131` · LGGR I P3: source-bound reference engine API with explicit Rust adaptations

- **Code**: `LGGR-I-P3-REFERENCE-ENGINE` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  IMPLEMENTATION_FACT for the LGGR I reference engine at source commit 5a132051a6ca5f44eed0d3e72c964d524b04208f. The typed Rust port maps all 139 declared API items, fields, constants and aliases, and classifies all 130 source test functions without changing the published source. Twelve scoped tests cover states, composition, metadata identity and hashes, forward/reverse G1 validation, strict verdict dispatch, exact counts and report integrity, three weight modes, residuals, expert facades and observed warnings. Original-source differential evidence comprises 4680 ordered Boolean samples, 1377 boundary cases, 657 detector cases, 480 kernel/residual pairs and 754 report-feasibility cases. Twenty-one unchanged Lean declarations from thirteen modules are reused; their full types and axioms are recorded, and actual Lean agrees with Rust on 4680 ordered count rows. Independent two-boundary composition checks cover 48 cases. The capture and 45-file source closure have rejected tamper controls. No new general Lean theorem about the complete Rust program, floating exp/pow, arbitrary Python objects or ndarray interfaces is asserted. Host bounds, explicit Rust defaults and error/warning representations are recorded; source limitations including unvalidated tolerance and sample-only adequacy warnings remain explicit. Existing F3/F4/F5 code is reused unchanged, with pending stack dependencies distinguished from current remote main. This does not close empirical P1, analytic obligations, full Volume I import, main integration or LGGR deletion eligibility.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core, Rust toolchain, source-pinned synthetic inputs, IEEE binary64 and platform exp/pow; no empirical or real-analysis promotion.*
  - `DER-162` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Existing arbitrary-list Boolean count, defect partition, moments and dashboard countermodel proofs support the finite diagnostics.*
  - `DER-364` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact ordered five-trace fixture and original B2 count proofs are reused.*
  - `DER-9101` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Finite compatible-pair composition under its explicit gluing premises; numerical exponential realization remains separate.*
  - `DER-9102` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The supplied-carrier evaluator residual identity explains the synthetic broken-G3 and cancellation views.*
  - `DER-9103` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Four-term evaluator/weight correction supports the reviewer notebook arithmetic.*
  - `DER-9104` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Cancellation does not remove pointwise defects.*
  - `DER-9105` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Exact sample metrics, partition, and kernel-error normalization supply the finite identities.*
  - `DER-9106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The global-minus-local count gap equals the signed defect sum, including repeated occurrences.*
  - `DER-9107` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Local dashboard non-identification supplies the clean-versus-LGGR contrast.*
  - `DER-9132` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses the exact existing activation helper and its documented one-dimensional binary64 contract; analytic crossing remains conditional.*
  - `DER-9128` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses finite normalization/hard-veto proofs and the Rust log-domain helper; real exponential construction remains OWE-205.*
  - `DER-9115` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *NGD is bounded by local-green exposure; used in full report validation.*
  - `DER-9122` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Global-failure partition and guarded strict gap support the source metric helpers.*
  - `DER-9129` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses binary expert aggregation proof and runtime, preserving input contracts and hard/vote distinctions.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation `code/rust/src/checks/checks_g09/src/lggr_epk/mod.rs`, `code/rust/src/checks/checks_g09/src/lggr_epk/data.rs`, `code/rust/src/checks/checks_g09/src/lggr_epk/kernel.rs`, `code/rust/src/checks/checks_g09/src/lggr_epk/metrics.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: IMPLEMENTATION_FACT for the LGGR I reference engine at source commit 5a132051a6ca5f44eed0d3e72c964d524b04208f. The typed Rust port maps all 139 declared API items, fields, constants and aliases, and classifies all 130 source test functions without changing the published source. Twelve scoped tests cover states, composition, metadata identity and hashes, forward/reverse G1 validation, strict verdict dispatch, exact counts and report integrity, three weight modes, residuals, expert facades and observed warnings. Original-source differential evidence comprises 4680 ordered Boolean samples, 1377 boundary cases, 657 detector cases, 480 kernel/residual pairs and 754 report-feasibility cases. Twenty-one unchanged Lean declarations from thirteen modules are reused; their full types and axioms are recorded, and actual Lean agrees with Rust on 4680 ordered count rows. Independent two-boundary composition checks cover 48 cases. The capture and 45-file source closure have rejected tamper controls. No new general Lean theorem about the complete Rust program, floating exp/pow, arbitrary Python objects or ndarray interfaces is asserted. Host bounds, explicit Rust defaults and error/warning representations are recorded; source limitations including unvalidated tolerance and sample-only adequacy warnings remain explicit. Existing F3/F4/F5 code is reused unchanged, with pending stack dependencies distinguished from current remote main. This does not close empirical P1, analytic obligations, full Volume I import, main integration or LGGR deletion eligibility.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_lggr_epk.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9131_lggr_i_p3_reference_engine.md`, `dag/derivations/09_information/lggr_i_p3_reference_engine/api_inventory.json`, `dag/derivations/09_information/lggr_i_p3_reference_engine/host_adaptations.md`, `dag/derivations/09_information/lggr_i_p3_reference_engine/source_custody.json`, `dag/derivations/09_information/lggr_i_p3_reference_engine/proof_reuse.json`, `lean4/DerivationSources/09_information/lggr_i_p3_reference_engine/P3Oracle.lean`, `dag/derivations/09_information/lggr_i_p3_reference_engine/original_reference.json`, `dag/derivations/09_information/lggr_i_p3_reference_engine/remote_correspondence.json`, ... (10 total)
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9133` · LGGR F2: local minima and Horner derivatives

- **Code**: `LGGR-F2-MINIMUM-POLYNOMIAL` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied decidably linearly ordered field, a differentiable function has derivative zero at a local minimum. On the closed unit interval this holds for the subtype derivative at a strict interior minimum; the rational identity at zero has derivative one and is a relative minimum. Every finite coefficient list has the stated recursive Horner derivative. The four Lean statements use propext and Quot.sound. The independent Rust power sum and Lean Horner oracle agree on 2169 ordered exact rational observations, with thirteen corrupted tables rejected. Two altered theorem statements fail to compile. This recovers the unique content of PR #167 without a second scalar calculus. The real host and native-derivative bridge remain open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied decidably ordered field and Lean core host.*
  - `DER-9125` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Transport maximum stationarity through negation and use the existing sum and product derivative rules.*
  - `DER-9127` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuse the subtype derivative and its transport to a total extension at strict interior points.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.F2.MinimumPolynomial` (`lean4/WitnessedDifference/F2/MinimumPolynomial.lean`) and Rust implementation `code/rust/src/spine/information/ordered_field_calculus.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied decidably linearly ordered field, a differentiable function has derivative zero at a local minimum. On the closed unit interval this holds for the subtype derivative at a strict interior minimum; the rational identity at zero has derivative one and is a relative minimum. Every finite coefficient list has the stated recursive Horner derivative. The four Lean statements use propext and Quot.sound. The independent Rust power sum and Lean Horner oracle agree on 2169 ordered exact rational observations, with thirteen corrupted tables rejected. Two altered theorem statements fail to compile. This recovers the unique content of PR #167 without a second scalar calculus. The real host and native-derivative bridge remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `F2MinimumPolynomial.local_min_deriv_zero`, `F2MinimumPolynomial.interior_min_deriv_zero`, `F2MinimumPolynomial.polynomial_derivative`, `F2MinimumPolynomial.boundary_minimum_nonstationary`
  - **Lean verification receipt**: `dag/derivations/09_information/f2_minimum_polynomial/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g07/tests/test_f2_minimum_polynomial.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/f2_minimum_polynomial/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/F2/MinimumPolynomial.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9135` · Common-action Bellman certificate and Rust replay

- **Code**: `ACTION-SET-BELLMAN-CERTIFICATE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  In a declared residual-family model, a plan may stop at a common admissible action. A priced read either has the same state as its only child or has at least two children of smaller natural rank. Under exact local Bellman row conditions, a row fits a budget exactly when a finite deterministic plan fits it. A finite value is the least feasible worst-case additive observation cost and a missing value denotes impossibility in the model. Lean checks these statements and the seven nonempty DER-117 three-way rows, with minimum cost 1 for choosing a common action. Rust runs the existing Codex solver and the unchanged source-pinned Anomalon module on identical action and observation tables. The solvers agree on value, selected observation and terminal action for 147,484 nonempty rows across 16,388 requests, and on the full-mask budget verdicts. The reference verifier rejects eight certificate corruptions. The seven three-way Lean row values and choices agree with both Rust solvers. The action tables, outcomes and prices are supplied. Dispatch authority, arbitrary-input Rust-to-Lean translation and empirical outcomes are outside the result.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `DER-117` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the common-action terminal condition and the three-way fixture. Generalizes the finite optimality argument for that fixture to checked Bellman rows.*
  - `DER-340` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Uses the same worst-case additive read objective with common admissible actions as the terminal condition.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *S0_lean_core_host supplies the Lean core used to check the declarations.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *S5_additive_cost_target supplies additive read cost for the stated comparison.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.CommonActionBellman` (`lean4/WitnessedDifference/CommonActionBellman.lean`) and Rust implementation `code/rust/src/checks/checks_g06/src/acquisition_minimax.rs`, `code/rust/src/tools/der117_bridge/main.rs`, `code/rust/src/tools/der117_bridge/build.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: In a declared residual-family model, a plan may stop at a common admissible action. A priced read either has the same state as its only child or has at least two children of smaller natural rank. Under exact local Bellman row conditions, a row fits a budget exactly when a finite deterministic plan fits it. A finite value is the least feasible worst-case additive observation cost and a missing value denotes impossibility in the model. Lean checks these statements and the seven nonempty DER-117 three-way rows, with minimum cost 1 for choosing a common action. Rust runs the existing Codex solver and the unchanged source-pinned Anomalon module on identical action and observation tables. The solvers agree on value, selected observation and terminal action for 147,484 nonempty rows across 16,388 requests, and on the full-mask budget verdicts. The reference verifier rejects eight certificate corruptions. The seven three-way Lean row values and choices agree with both Rust solvers. The action tables, outcomes and prices are supplied. Dispatch authority, arbitrary-input Rust-to-Lean translation and empirical outcomes are outside the result.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `worst_fits`, `read_value_fits`, `exact_rows_checked`, `any_plan_bounds_row`, `checked_row_constructs_plan`, `checked_row_iff_budget`, `checked_row_exact_minimum`, `checked_row_none_iff`, `bellman_certificate`, `ThreeWay.table_exact`, `ThreeWay.minimum_one`
  - **Lean verification receipt**: `dag/derivations/09_information/evidence/lean_receipts/common_action_bellman_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g06/src/bin/check_acquisition_minimax.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `atlas/atlas_claim_ledger.md`, `dag/derivations/09_information/der_9135_common_action_bellman.md`, `dag/derivations/09_information/der_9135/evidence/rust_replay.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/CommonActionBellman.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9140` · Local distinction and cross-incidence identity

- **Code**: `INCIDENCE-IDENTITY-COMPLETION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For supplied incidences with two poles and declared links, agreement on local equality leaves cross-incidence recurrence underdetermined. A locally distinct filling respecting the links exists exactly when the generated equivalence keeps each local pair distinct. Every respecting filling factors uniquely through the quotient, which records the forced equalities. Adding a proposed equality tests its possibility. The Rust finite cases exercise the shared and fresh fillings, link completion, and the three-link obstruction.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the supplied constructive host.*
  - `DER-800` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The local exchangeable pair motivates the question; the incidence family and cross-links are additional data.*
  - `DER-04` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The two-model observational obstruction motivates the shared versus fresh fillings.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `IncidenceIdentity` (`lean4/IncidenceIdentity.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For supplied incidences with two poles and declared links, agreement on local equality leaves cross-incidence recurrence underdetermined. A locally distinct filling respecting the links exists exactly when the generated equivalence keeps each local pair distinct. Every respecting filling factors uniquely through the quotient, which records the forced equalities. Adding a proposed equality tests its possibility. The Rust finite cases exercise the shared and fresh fillings, link completion, and the three-link obstruction.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (17)**: `local_identity_iff`, `filling_gives_partial_matching`, `partial_matching_iff_realizable`, `same_local_identity_different_recurrence`, `respects_generated_identity`, `quotient_fill_eq_iff`, `quotient_fill_respects`, `quotient_fill_locally_distinct`, `completion_iff_no_local_collapse`, `quotient_factorization`, `forced_identity_iff`, `possible_identity_iff`, `three_links_force_collapse`, `three_links_have_no_completion`, `fill_after_omitting_locally_distinct`, `fill_after_omitting_respects_kept_edges`, `each_two_links_have_completion`
  - **Lean verification receipt**: `dag/derivations/integration/evidence/lean_receipts/incidence_identity_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/spine/distinction.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9140_incidence_identity.md`, `dag/derivations/09_information/incidence_identity.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/IncidenceIdentity.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9141` · Energy compression and momentum-slope recovery

- **Code**: `ENERGY-SLOPE-PRESENTATION-COMPARISON` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  With a supplied rational Hamiltonian and a five-state fixture, momenta minus one and one have equal energies and opposite polynomial slopes. Identity updates preserve that collision. One admitted clamped shift separates the pair and is a shortest separating word. For the supplied Compression data, the behavioral relation pulls back along the compression. Rust compares the declared small grids with Moore refinement, covering 14,040 pairs. The formula, grid, and updates are supplied modelling inputs.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the supplied constructive host.*
  - `DER-600` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The compression comparison uses the canonical presentation and behavioral relation.*
  - `DER-9133` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The slope uses the polynomial derivative on the constructed rational field.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EnergySlopeExperiment` (`lean4/WitnessedDifference/EnergySlopeExperiment.lean`) and Rust implementation `code/rust/src/tools/energy_slope_harness/main.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: With a supplied rational Hamiltonian and a five-state fixture, momenta minus one and one have equal energies and opposite polynomial slopes. Identity updates preserve that collision. One admitted clamped shift separates the pair and is a shortest separating word. For the supplied Compression data, the behavioral relation pulls back along the compression. Rust compares the declared small grids with Moore refinement, covering 14,040 pairs. The formula, grid, and updates are supplied modelling inputs.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `fixture_polynomial_slope`, `fixture_values_at_q0_m1_k1`, `fixture_two_slot_energy_collapse`, `fixture_slope_not_recoverable_from_energy_quotient`, `fixture_pair_obstruction_H_vs_HS`, `fixture_identity_never_separates`, `fixture_one_shift_separates_shortest`, `compression_pullback_behavioralEq_iff`
  - **Lean verification receipt**: `dag/derivations/09_information/evidence/lean_receipts/energy_slope_recovery_verification.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9141_energy_slope_recovery.md`, `dag/derivations/09_information/der_9141/evidence/linux_scaling_receipt.json`, `dag/derivations/09_information/der_9141/evidence/lean_axioms.txt`, `dag/derivations/09_information/der_9141/evidence/finite_replay.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/EnergySlopeExperiment.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9142` · Rational list normalization with a nonzero total

- **Code**: `RATIONAL-LIST-MULTIPLICITY-NORMALIZATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied finite list in the constructed rational field Q, summation commutes with division by a common denominator. Dividing each entry by the nonzero sum of the list gives total one. The two-unit fixture gives two halves; the integer-quotient counterexample gives total zero. Rust checks exact reduced fractions on finite nonnegative count lists and refuses zero or overflowing totals and invalid indices. The Lean result establishes the rational sum identity under its stated premise.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the supplied constructive host.*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the constructed rational field and its checked arithmetic.*
  - `TFQ-0552` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The legacy integer-quotient limit motivates the exact rational sum instead.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.MultiplicityNormalization` (`lean4/WitnessedDifference/MultiplicityNormalization.lean`) and Rust implementation `code/rust/src/spine/information/local_observation.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied finite list in the constructed rational field Q, summation commutes with division by a common denominator. Dividing each entry by the nonzero sum of the list gives total one. The two-unit fixture gives two halves; the integer-quotient counterexample gives total zero. Rust checks exact reduced fractions on finite nonnegative count lists and refuses zero or overflowing totals and invalid indices. The Lean result establishes the rational sum identity under its stated premise.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `divided_total`, `normalize_total`, `two_unit_weights`, `integer_quotients_fail`
  - **Lean verification receipt**: `dag/derivations/09_information/evidence/lean_receipts/rational_multiplicity_normalization_verification.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9142_rational_multiplicity_normalization.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/MultiplicityNormalization.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9702` · LGGR F2: a conditional fundamental theorem of calculus from local linear models and controlled remainders

- **Code**: `LGGR-F2-FUNDAMENTAL-CALCULUS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/F2/FundamentalCalculus.lean (imports the interval domain of DER-9127; over the supplied decidably linearly ordered field interface). Finite identities without completeness: sums over partitions telescope and are additive under concatenation and refinement (telescope, weighted_telescope, sum_append, sum_increment, sum_sub, sum_width, finite_ftc, refinement_prepend, common_refinement, fine_mono, fine_mesh, fine_append, fine_two, partition_le), and a linear control bounds the gap between a Riemann-type sum and the increment by the mesh (linear_sum_bound, refinement_error, partition_comparison, finite_error_bound, curvature_bound, finite_mesh_error, sum_bound, mag_triangle). With completion and a fine schedule supplied as explicit data, sequence limits are unique and additive (seq_unique, seq_add, seq_closed_bound, sums_cauchy, sum_limit_sequence, sequence_sum_limit), accumulation is independent of the schedule, additive and bounded by its reference (accumulation_sequence, accumulation_limit, accumulation_independent, accumulation_additive, accumulation_reference_bound), and both FTC directions hold: the accumulated derivative is the increment (primitive_sum_limit, integrate_derivative) and the derivative of an accumulation is the integrand at interior points (differentiate_accumulation, interior_extension_derivative, controlled_derivative, quotient_error_bound, primitive_forward, primitive_difference, primitive_control, variation_interval, controlled_variation, ftc_local_linear). Controls and refusals: affine, square, peak and bowl curves have explicit remainders and controls (affine_remainder, affine_control, square_remainder, remainder_sub, peak_remainder, bowl_remainder, square_control, peak_control, bowl_control, peak_and_bowl_at_midpoint); a positive constant is not small (positive_constant_not_small, modulus_small_positive, comparison_small, width_le_one); a jump agrees on coarse cells but has opposite one-sided slopes, no derivative and no vanishing control (jump_aligned_and_coarse, jump_opposite_slopes, jump_no_derivative, jump_no_vanishing_control). Helpers: shared_right_sub, shared_left_sub, sub_mono, exchange_subs, increment_flat, linear_defect, remainder_cancels_defect. No real host is constructed and the real-valued F2 import is not completed (OWE-204).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-9127` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The interval domain, curves on [0,1] and the punctured domain derivative are imported.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.F2.FundamentalCalculus` (`lean4/WitnessedDifference/F2/FundamentalCalculus.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/F2/FundamentalCalculus.lean (imports the interval domain of DER-9127; over the supplied decidably linearly ordered field interface). Finite identities without completeness: sums over partitions telescope and are additive under concatenation and refinement (telescope, weighted_telescope, sum_append, sum_increment, sum_sub, sum_width, finite_ftc, refinement_prepend, common_refinement, fine_mono, fine_mesh, fine_append, fine_two, partition_le), and a linear control bounds the gap between a Riemann-type sum and the increment by the mesh (linear_sum_bound, refinement_error, partition_comparison, finite_error_bound, curvature_bound, finite_mesh_error, sum_bound, mag_triangle). With completion and a fine schedule supplied as explicit data, sequence limits are unique and additive (seq_unique, seq_add, seq_closed_bound, sums_cauchy, sum_limit_sequence, sequence_sum_limit), accumulation is independent of the schedule, additive and bounded by its reference (accumulation_sequence, accumulation_limit, accumulation_independent, accumulation_additive, accumulation_reference_bound), and both FTC directions hold: the accumulated derivative is the increment (primitive_sum_limit, integrate_derivative) and the derivative of an accumulation is the integrand at interior points (differentiate_accumulation, interior_extension_derivative, controlled_derivative, quotient_error_bound, primitive_forward, primitive_difference, primitive_control, variation_interval, controlled_variation, ftc_local_linear). Controls and refusals: affine, square, peak and bowl curves have explicit remainders and controls (affine_remainder, affine_control, square_remainder, remainder_sub, peak_remainder, bowl_remainder, square_control, peak_control, bowl_control, peak_and_bowl_at_midpoint); a positive constant is not small (positive_constant_not_small, modulus_small_positive, comparison_small, width_le_one); a jump agrees on coarse cells but has opposite one-sided slopes, no derivative and no vanishing control (jump_aligned_and_coarse, jump_opposite_slopes, jump_no_derivative, jump_no_vanishing_control). Helpers: shared_right_sub, shared_left_sub, sub_mono, exchange_subs, increment_flat, linear_defect, remainder_cancels_defect. No real host is constructed and the real-valued F2 import is not completed (OWE-204).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (70)**: `telescope`, `shared_right_sub`, `shared_left_sub`, `sub_mono`, `weighted_telescope`, `exchange_subs`, `increment_flat`, `linear_defect`, `remainder_cancels_defect`, `fine_mono`, `fine_mesh`, `partition_le`, `sum_append`, `fine_append`, `sum_increment`, `sum_sub`, `sum_width`, `finite_ftc`, `refinement_prepend`, `common_refinement`, `sum_bound`, `fine_two`, `linear_sum_bound`, `refinement_error`, `mag_triangle`, ... (70 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/f2_fundamental_calculus/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_f2_fundamental_calculus.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/f2_fundamental_calculus/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/F2/FundamentalCalculus.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9703` · LGGR F2: cofinal dyadic partition schedules and quantitative rational convergence

- **Code**: `LGGR-F2-DYADIC-SCHEDULES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/F2/DyadicSchedules.lean (imports FundamentalCalculus (DER-9702) and DyadicPresentation (DER-67) for the order 2^n). Dyadic grid values on [0,1] start at the left end, end at the right end, step by the cell width, are monotone and strictly monotone, stay in the unit interval and alternate even and odd cut points (dyadicGrid_zero, dyadicGrid_end, dyadicGrid_step, dyadicGrid_mono, dyadicGrid_strictMono, dyadicGrid_inUnit, dyadicGrid_even, dyadicGrid_odd). Iterated midpoint bisection doubles the cell count, refines, halves the mesh and lists exactly the grid cuts (bisect_size, bisect_refines, max_half, bisect_mesh, iterateBisect_nil, basePartition_eq_nil, basePartition_of_lt, basePartition_mesh, dyadicPartition_self, dyadicPartition_size_eq, dyadicPartition_size_lt, dyadic_refines, dyadic_mesh, dyadic_fine, cuts_head_tail, bisect_cuts, gridCuts_append_last, gridCuts_eq_range, bisectCuts_dyadicGrid, dyadicPartition_cuts_self, dyadicPartition_cuts_lt, dyadicPartition_endpoints); oriented sums handle reversed endpoints (orientedDyadicSum_self, orientedDyadicSum_forward, orientedDyadicSum_reverse). Under an explicit Archimedean hypothesis the dyadic schedule is cofinal while a fixed partition is not (selector_archimedean, dyadic_step_lt, dyadic_cofinal, fixed_partition_not_cofinal); dyadic sums meet explicit error bounds, are exact for affine curves and converge to the increment for square, bowl and peak curves (dyadic_error_bound, oriented_dyadic_error_bound, dyadic_affine_exact, oriented_dyadic_affine_exact, two_half_sq, bisect_sum_sq, dyadic_sum_sq, sum_congr_cells, sum_neg_cells, dyadic_square_remainder, dyadic_bowl_remainder, dyadic_peak_remainder, dyadic_square_error_bound, dyadic_bowl_error_bound, dyadic_peak_error_bound, dyadic_converges_to_increment, seq_neg, oriented_dyadic_converges, dyadic_accumulation_eq). On the repository rational carrier the Archimedean hypothesis is discharged and the rational schedules are cofinal and convergent without constructing a Cauchy completion (raw_ediv_invariant, rawUpperNat_resp, int_le_ofNat_toNat, ratUpperNat_spec, rat_archimedean, rat_dyadic_converges, rat_oriented_dyadic_converges, rat_peak_dyadic_converges, dyadicMeshFamily_cofinal, ratDyadicSchedule_cofinal, ratMeshFamily_cofinal). Cast and halving helpers: natCast_zero, natCast_one, natCast_succ, natCast_add, natCast_mul_two, natCast_nonneg, natCast_mono, natCast_strictMono, lt_order, order_cast_zero, order_cast_succ, order_cast_pos, order_cast_ne_zero, natCast_lt_order, div_two_mul, half_zero, half_nonneg, half_mono, sub_half, two_mul_half, midVal_left_sub, midVal_right_sub, midVal_gt_left, midVal_lt_right, mul_div_right_assoc.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-9702` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Partition, Refines, Schedule, MeshFamily, LinearControl, SeqLimit and Completion are imported.*
  - `DER-67` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *order (2^n) and order_positive of DyadicPresentation are imported.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.F2.DyadicSchedules` (`lean4/WitnessedDifference/F2/DyadicSchedules.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/F2/DyadicSchedules.lean (imports FundamentalCalculus (DER-9702) and DyadicPresentation (DER-67) for the order 2^n). Dyadic grid values on [0,1] start at the left end, end at the right end, step by the cell width, are monotone and strictly monotone, stay in the unit interval and alternate even and odd cut points (dyadicGrid_zero, dyadicGrid_end, dyadicGrid_step, dyadicGrid_mono, dyadicGrid_strictMono, dyadicGrid_inUnit, dyadicGrid_even, dyadicGrid_odd). Iterated midpoint bisection doubles the cell count, refines, halves the mesh and lists exactly the grid cuts (bisect_size, bisect_refines, max_half, bisect_mesh, iterateBisect_nil, basePartition_eq_nil, basePartition_of_lt, basePartition_mesh, dyadicPartition_self, dyadicPartition_size_eq, dyadicPartition_size_lt, dyadic_refines, dyadic_mesh, dyadic_fine, cuts_head_tail, bisect_cuts, gridCuts_append_last, gridCuts_eq_range, bisectCuts_dyadicGrid, dyadicPartition_cuts_self, dyadicPartition_cuts_lt, dyadicPartition_endpoints); oriented sums handle reversed endpoints (orientedDyadicSum_self, orientedDyadicSum_forward, orientedDyadicSum_reverse). Under an explicit Archimedean hypothesis the dyadic schedule is cofinal while a fixed partition is not (selector_archimedean, dyadic_step_lt, dyadic_cofinal, fixed_partition_not_cofinal); dyadic sums meet explicit error bounds, are exact for affine curves and converge to the increment for square, bowl and peak curves (dyadic_error_bound, oriented_dyadic_error_bound, dyadic_affine_exact, oriented_dyadic_affine_exact, two_half_sq, bisect_sum_sq, dyadic_sum_sq, sum_congr_cells, sum_neg_cells, dyadic_square_remainder, dyadic_bowl_remainder, dyadic_peak_remainder, dyadic_square_error_bound, dyadic_bowl_error_bound, dyadic_peak_error_bound, dyadic_converges_to_increment, seq_neg, oriented_dyadic_converges, dyadic_accumulation_eq). On the repository rational carrier the Archimedean hypothesis is discharged and the rational schedules are cofinal and convergent without constructing a Cauchy completion (raw_ediv_invariant, rawUpperNat_resp, int_le_ofNat_toNat, ratUpperNat_spec, rat_archimedean, rat_dyadic_converges, rat_oriented_dyadic_converges, rat_peak_dyadic_converges, dyadicMeshFamily_cofinal, ratDyadicSchedule_cofinal, ratMeshFamily_cofinal). Cast and halving helpers: natCast_zero, natCast_one, natCast_succ, natCast_add, natCast_mul_two, natCast_nonneg, natCast_mono, natCast_strictMono, lt_order, order_cast_zero, order_cast_succ, order_cast_pos, order_cast_ne_zero, natCast_lt_order, div_two_mul, half_zero, half_nonneg, half_mono, sub_half, two_mul_half, midVal_left_sub, midVal_right_sub, midVal_gt_left, midVal_lt_right, mul_div_right_assoc.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (92)**: `natCast_zero`, `natCast_one`, `natCast_succ`, `natCast_add`, `natCast_mul_two`, `natCast_nonneg`, `natCast_mono`, `natCast_strictMono`, `lt_order`, `order_cast_zero`, `order_cast_succ`, `order_cast_pos`, `order_cast_ne_zero`, `natCast_lt_order`, `div_two_mul`, `half_zero`, `half_nonneg`, `half_mono`, `sub_half`, `two_mul_half`, `midVal_left_sub`, `midVal_right_sub`, `midVal_gt_left`, `midVal_lt_right`, `dyadicGrid_zero`, ... (92 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/f2_dyadic_schedules/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_f2_dyadic_schedules.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/f2_dyadic_schedules/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/F2/DyadicSchedules.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9704` · LGGR F2: a host adapter probe for the activation score interface

- **Code**: `LGGR-F2-COMPATIBILITY-PROBE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/F2/CompatibilityProbe.lean (scoped audit fixture of the F2 real-host audit; imports ActivationScore (DER-9126); no constructed real host). For a host given by native point and maximum predicates, the native derivative at a point is equivalent to the increment form of the F2 interface (point_iff_increment) and the native local maximum is equivalent to the increment form of the relative maximum (max_iff_increment); the product rule and the interior balance C'(a)(1 - D(a)) = C(a)D'(a) then hold in the native vocabulary (native_product_rule, native_interior_condition), and the coordinate adapter packages these equivalences (coordinateAdapter). The audit found no compatible constructed real host in the audited sources; OWE-204 stays owed.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-9126` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The activation score derivative and interior condition are imported and transported through the adapter.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.F2.CompatibilityProbe` (`lean4/WitnessedDifference/F2/CompatibilityProbe.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/F2/CompatibilityProbe.lean (scoped audit fixture of the F2 real-host audit; imports ActivationScore (DER-9126); no constructed real host). For a host given by native point and maximum predicates, the native derivative at a point is equivalent to the increment form of the F2 interface (point_iff_increment) and the native local maximum is equivalent to the increment form of the relative maximum (max_iff_increment); the product rule and the interior balance C'(a)(1 - D(a)) = C(a)D'(a) then hold in the native vocabulary (native_product_rule, native_interior_condition), and the coordinate adapter packages these equivalences (coordinateAdapter). The audit found no compatible constructed real host in the audited sources; OWE-204 stays owed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `point_iff_increment`, `max_iff_increment`, `native_product_rule`, `native_interior_condition`, `coordinateAdapter`
  - **Lean verification receipt**: `dag/derivations/09_information/f2_real_host_audit/evidence/lean.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/f2_real_host_audit/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/F2/CompatibilityProbe.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9705` · LGGR F2: quantitative linear controls for the activation score and Horner polynomial bounds

- **Code**: `LGGR-F2-SCORE-BOUNDS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/F2/ScoreBounds.lean (imports DyadicSchedules (DER-9703) and MinimumPolynomial (DER-9133)). Bounds on the unit interval are closed under constants, the coordinate, negation, addition, subtraction, scaling, multiplication and one minus (boundedBy_nonneg, boundedBy_mono, boundedBy_const, boundedBy_zero, boundedBy_one, unitPoint_mag_le_one, boundedBy_val, boundedBy_neg, boundedBy_add, boundedBy_sub, boundedBy_scale, boundedBy_mul, boundedBy_one_sub, boundedBy_one_sub_unit, unit_step_mag_le_one). LinearControl is closed under the same operations, with explicit moduli, multiplication taking visible bounds (const_remainder, const_control, val_remainder, val_control, control_congr, control_mono_modulus, remainder_add, remainder_neg, remainder_scale, one_sub_increment, one_sub_remainder, control_add, control_neg, control_sub, control_scale, one_sub_control, lipConst_nonneg, increment_bound_of_control, linear_three_sub, remainder_mul, productModulus_value, control_mul, addModulus_value, scaleModulus_value, lipschitzModulus_value). For the score S = C(1 - D) the slope is C'(1 - D) - C D', the score is controlled with explicit moduli, an interior maximum forces the balance, and dyadic sums of the slope meet error bounds and converge to the score increment (scoreSlope_eq_mul, score_remainder, scoreModulus_value, score_control, scoreUnitDefectModulus_value, score_control_unit_defect, score_controlled_unit_deriv, unit_interior_max_deriv_zero, score_controlled_interior_balance, score_dyadic_error_bound, score_oriented_dyadic_error_bound, score_dyadic_converges, score_ftc_accumulation). Horner polynomials extend the DER-9133 derivative, have computed coefficient bounds for value, slope and remainder and inherit the score controls (horner_extends, horner_unit_deriv_from_der9133, polyUnitBound_nonneg, hornerCurve_bounded, polyDerivUnitBound_nonneg, hornerSlope_bounded, polyRemLip_nonneg, polyRemLip_const, polyRemLip_affine, polyRemLip_quadratic, polyRemLip_cubic, horner_cons_remainder, hornerModulus_value, horner_linear_control, polyScoreLip_nonneg, hornerScoreModulus_eq, horner_score_control, horner_score_dyadic_error_bound, polyScoreUnitDefectLip_nonneg, hornerScoreUnitDefectModulus_eq, horner_score_unit_defect_control, horner_score_unit_defect_dyadic_error_bound, horner_score_unit_defect_oriented_dyadic_error_bound, hornerCurve_nonneg_of_coeffs). Rational quadratic, balanced and cubic pairs with both slope terms active have explicit constants, error bounds and convergence; the balanced score has its unit maximum at the midpoint (sq_nonneg_field, poly3_eval, quadDef_nonneg, quadDef_le_one, quadScore_both_terms_active, quadScore_lip_constants, quadScore_dyadic_error_bound, quadScore_dyadic_converges, balancedDef_nonneg, balancedDef_le_one, diff_of_squares, balancedCap_ring_id, balancedDef_ring_id, balancedCap_factored_val, one_sub_balancedDef_factored_val, balanced_quad_step_val, balancedScore_factored, balancedScore_le_midpoint, balancedScore_unit_maximum, balancedScore_both_terms_active, balancedScore_interior_balance, balancedScore_dyadic_error_bound, balancedScore_dyadic_converges, cubicDef_nonneg, cubicDef_le_one, cubicScore_both_terms_active, cubicScore_lip_constants, cubicScore_dyadic_error_bound, cubicScore_dyadic_converges). No compactness or continuous-maximum theorem is assumed and OWE-204 stays owed.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-9703` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Dyadic schedules and their rational convergence are imported for the score sums.*
  - `DER-9133` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *polynomial and polynomialDerivative of MinimumPolynomial are imported for the Horner bounds.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.F2.ScoreBounds` (`lean4/WitnessedDifference/F2/ScoreBounds.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/F2/ScoreBounds.lean (imports DyadicSchedules (DER-9703) and MinimumPolynomial (DER-9133)). Bounds on the unit interval are closed under constants, the coordinate, negation, addition, subtraction, scaling, multiplication and one minus (boundedBy_nonneg, boundedBy_mono, boundedBy_const, boundedBy_zero, boundedBy_one, unitPoint_mag_le_one, boundedBy_val, boundedBy_neg, boundedBy_add, boundedBy_sub, boundedBy_scale, boundedBy_mul, boundedBy_one_sub, boundedBy_one_sub_unit, unit_step_mag_le_one). LinearControl is closed under the same operations, with explicit moduli, multiplication taking visible bounds (const_remainder, const_control, val_remainder, val_control, control_congr, control_mono_modulus, remainder_add, remainder_neg, remainder_scale, one_sub_increment, one_sub_remainder, control_add, control_neg, control_sub, control_scale, one_sub_control, lipConst_nonneg, increment_bound_of_control, linear_three_sub, remainder_mul, productModulus_value, control_mul, addModulus_value, scaleModulus_value, lipschitzModulus_value). For the score S = C(1 - D) the slope is C'(1 - D) - C D', the score is controlled with explicit moduli, an interior maximum forces the balance, and dyadic sums of the slope meet error bounds and converge to the score increment (scoreSlope_eq_mul, score_remainder, scoreModulus_value, score_control, scoreUnitDefectModulus_value, score_control_unit_defect, score_controlled_unit_deriv, unit_interior_max_deriv_zero, score_controlled_interior_balance, score_dyadic_error_bound, score_oriented_dyadic_error_bound, score_dyadic_converges, score_ftc_accumulation). Horner polynomials extend the DER-9133 derivative, have computed coefficient bounds for value, slope and remainder and inherit the score controls (horner_extends, horner_unit_deriv_from_der9133, polyUnitBound_nonneg, hornerCurve_bounded, polyDerivUnitBound_nonneg, hornerSlope_bounded, polyRemLip_nonneg, polyRemLip_const, polyRemLip_affine, polyRemLip_quadratic, polyRemLip_cubic, horner_cons_remainder, hornerModulus_value, horner_linear_control, polyScoreLip_nonneg, hornerScoreModulus_eq, horner_score_control, horner_score_dyadic_error_bound, polyScoreUnitDefectLip_nonneg, hornerScoreUnitDefectModulus_eq, horner_score_unit_defect_control, horner_score_unit_defect_dyadic_error_bound, horner_score_unit_defect_oriented_dyadic_error_bound, hornerCurve_nonneg_of_coeffs). Rational quadratic, balanced and cubic pairs with both slope terms active have explicit constants, error bounds and convergence; the balanced score has its unit maximum at the midpoint (sq_nonneg_field, poly3_eval, quadDef_nonneg, quadDef_le_one, quadScore_both_terms_active, quadScore_lip_constants, quadScore_dyadic_error_bound, quadScore_dyadic_converges, balancedDef_nonneg, balancedDef_le_one, diff_of_squares, balancedCap_ring_id, balancedDef_ring_id, balancedCap_factored_val, one_sub_balancedDef_factored_val, balanced_quad_step_val, balancedScore_factored, balancedScore_le_midpoint, balancedScore_unit_maximum, balancedScore_both_terms_active, balancedScore_interior_balance, balancedScore_dyadic_error_bound, balancedScore_dyadic_converges, cubicDef_nonneg, cubicDef_le_one, cubicScore_both_terms_active, cubicScore_lip_constants, cubicScore_dyadic_error_bound, cubicScore_dyadic_converges). No compactness or continuous-maximum theorem is assumed and OWE-204 stays owed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (106)**: `addModulus_value`, `scaleModulus_value`, `lipschitzModulus_value`, `boundedBy_nonneg`, `boundedBy_mono`, `boundedBy_const`, `boundedBy_zero`, `boundedBy_one`, `unitPoint_mag_le_one`, `boundedBy_val`, `boundedBy_neg`, `boundedBy_add`, `boundedBy_sub`, `boundedBy_scale`, `boundedBy_mul`, `boundedBy_one_sub`, `boundedBy_one_sub_unit`, `unit_step_mag_le_one`, `const_remainder`, `const_control`, `val_remainder`, `val_control`, `control_congr`, `control_mono_modulus`, `remainder_add`, ... (106 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/f2_score_bounds/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g07/tests/test_f2_score_bounds.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/f2_score_bounds/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/F2/ScoreBounds.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9706` · LGGR F2: omniscience reductions for a complete Archimedean host and an apartness calculus prototype

- **Code**: `LGGR-F2-REAL-HOST-REDUCTIONS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/F2/RealHostReductions.lean (imports ScoreBounds (DER-9705) and CompatibilityProbe (DER-9704)). (1) A carrier with the literal F2 ordered-field binder, an Archimedean hypothesis and Cauchy completion decides unbounded Boolean search and entails LPO (haltingDecider_implies_lpo, lpo_implies_llpo, least_hit_unique, searchUpTo_hit_of_true, dyadicUnit_pos, dyadicUnit_nonneg, order_mono, dyadicUnit_antitone, hitSeq_nonneg, hitSeq_const_of_least_hit, hitSeq_le_of_prefix_false, hitSeq_diff_bound, hitSeq_cauchy, seqLimit_const_tail, decidableLE_complete_archimedean_implies_lpo). (2) Without decidable order and linear order, the total field inverse with a cotransitive tight order, Archimedean hypothesis and completion still entails LPO (pOrder_not_lt_of_le, pOrder_ne_of_gt, pOrder_natCast_nonneg, pOrder_natCast_mono, pOrder_natCast_strictMono, pOrder_two_pos, twoInv_add_twoInv, twoInv_pos, twoInvPow_pos, order_mul_twoInvPow, twoInvPow_antitone, constructive_inv_pos, twoInvPow_small, orderHitSeq_nonneg, orderHitSeq_const_of_least_hit, orderHitSeq_le_of_prefix_false, orderHitSeq_cauchy, orderSeqLimit_unique, orderSeqLimit_const_tail, total_inv_complete_archimedean_implies_lpo). (3) A linear order with dyadic halving, a Eudoxus Archimedean hypothesis and completion entails LLPO (ring_lt_of_not_le, ring_not_lt_of_le, halfOp_pos, halfPow_pos, halfPow_antitone, ring_natCast_add, order_mul_halfPow, ring_natCast_pos_of_pos, ring_natCast_mul_le_left, halfPow_small, altHitSeq_const_of_least_hit, altHitSeq_bounds_of_prefix_false, altHitSeq_cauchy, linear_order_complete_archimedean_implies_llpo). (4) Over an ordered commutative ring with apartness-guarded division and none of decidable order, linear order, total inverse, Archimedean hypothesis or completion, limits and constructive derivatives obey the product rule, the activation-score derivative, Fermat stationarity and the F2 interior balance (cNot_lt_of_le, cTwo_pos, pinv_eq_of_mul_eq_one, pinv_neg_of_neg, cHalf_pos, cHalf_two_mul, cHalf_add, cHalf_lt, pdiv_mul_cancel, absClose_zero, absClose_neg, absClose_mono, absClose_add, absClose_mul, sqBound_pos, absClose_sqBound, cLimit_congr, cLimit_const, cLimit_id, cLimit_add, cLimit_neg, cLimit_sub, cLimit_mul, cDeriv_const, cDeriv_id, cDeriv_add, cDeriv_neg, cDeriv_sub, cDeriv_continuous, cDeriv_mul, cActivation_derivative, cLocal_max_deriv_zero, cInterior_local_max, cActivation_interior_condition), and on an ordered field these agree with the F2 interface (apart_zero_iff_ne, constructiveDeriv_iff_hasDerivAt, constructiveUnitLocalMax_iff_unitLocalMax, constructiveHostAdapter). The reductions state what a literal complete real host would cost under the core-only, choice-free policy; OWE-204 stays owed.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-9705` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The score bounds and dyadic convergence are imported for the hit sequences and the prototype.*
  - `DER-9704` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The coordinate adapter is imported and extended to the constructive host adapter.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.F2.RealHostReductions` (`lean4/WitnessedDifference/F2/RealHostReductions.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/F2/RealHostReductions.lean (imports ScoreBounds (DER-9705) and CompatibilityProbe (DER-9704)). (1) A carrier with the literal F2 ordered-field binder, an Archimedean hypothesis and Cauchy completion decides unbounded Boolean search and entails LPO (haltingDecider_implies_lpo, lpo_implies_llpo, least_hit_unique, searchUpTo_hit_of_true, dyadicUnit_pos, dyadicUnit_nonneg, order_mono, dyadicUnit_antitone, hitSeq_nonneg, hitSeq_const_of_least_hit, hitSeq_le_of_prefix_false, hitSeq_diff_bound, hitSeq_cauchy, seqLimit_const_tail, decidableLE_complete_archimedean_implies_lpo). (2) Without decidable order and linear order, the total field inverse with a cotransitive tight order, Archimedean hypothesis and completion still entails LPO (pOrder_not_lt_of_le, pOrder_ne_of_gt, pOrder_natCast_nonneg, pOrder_natCast_mono, pOrder_natCast_strictMono, pOrder_two_pos, twoInv_add_twoInv, twoInv_pos, twoInvPow_pos, order_mul_twoInvPow, twoInvPow_antitone, constructive_inv_pos, twoInvPow_small, orderHitSeq_nonneg, orderHitSeq_const_of_least_hit, orderHitSeq_le_of_prefix_false, orderHitSeq_cauchy, orderSeqLimit_unique, orderSeqLimit_const_tail, total_inv_complete_archimedean_implies_lpo). (3) A linear order with dyadic halving, a Eudoxus Archimedean hypothesis and completion entails LLPO (ring_lt_of_not_le, ring_not_lt_of_le, halfOp_pos, halfPow_pos, halfPow_antitone, ring_natCast_add, order_mul_halfPow, ring_natCast_pos_of_pos, ring_natCast_mul_le_left, halfPow_small, altHitSeq_const_of_least_hit, altHitSeq_bounds_of_prefix_false, altHitSeq_cauchy, linear_order_complete_archimedean_implies_llpo). (4) Over an ordered commutative ring with apartness-guarded division and none of decidable order, linear order, total inverse, Archimedean hypothesis or completion, limits and constructive derivatives obey the product rule, the activation-score derivative, Fermat stationarity and the F2 interior balance (cNot_lt_of_le, cTwo_pos, pinv_eq_of_mul_eq_one, pinv_neg_of_neg, cHalf_pos, cHalf_two_mul, cHalf_add, cHalf_lt, pdiv_mul_cancel, absClose_zero, absClose_neg, absClose_mono, absClose_add, absClose_mul, sqBound_pos, absClose_sqBound, cLimit_congr, cLimit_const, cLimit_id, cLimit_add, cLimit_neg, cLimit_sub, cLimit_mul, cDeriv_const, cDeriv_id, cDeriv_add, cDeriv_neg, cDeriv_sub, cDeriv_continuous, cDeriv_mul, cActivation_derivative, cLocal_max_deriv_zero, cInterior_local_max, cActivation_interior_condition), and on an ordered field these agree with the F2 interface (apart_zero_iff_ne, constructiveDeriv_iff_hasDerivAt, constructiveUnitLocalMax_iff_unitLocalMax, constructiveHostAdapter). The reductions state what a literal complete real host would cost under the core-only, choice-free policy; OWE-204 stays owed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (87)**: `haltingDecider_implies_lpo`, `lpo_implies_llpo`, `least_hit_unique`, `searchUpTo_hit_of_true`, `dyadicUnit_pos`, `dyadicUnit_nonneg`, `order_mono`, `dyadicUnit_antitone`, `hitSeq_nonneg`, `hitSeq_const_of_least_hit`, `hitSeq_le_of_prefix_false`, `hitSeq_diff_bound`, `hitSeq_cauchy`, `seqLimit_const_tail`, `decidableLE_complete_archimedean_implies_lpo`, `pOrder_not_lt_of_le`, `pOrder_ne_of_gt`, `pOrder_natCast_nonneg`, `pOrder_natCast_mono`, `pOrder_natCast_strictMono`, `pOrder_two_pos`, `twoInv_add_twoInv`, `twoInv_pos`, `twoInvPow_pos`, `order_mul_twoInvPow`, ... (87 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/f2_real_host_decision/evidence/lean.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/f2_real_host_decision/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/F2/RealHostReductions.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9708` · Rational Lorentz boosts in one spatial dimension preserve the squared interval

- **Code**: `RATIONAL-LORENTZ-BOOST-INTERVAL` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/RationalLorentzBoost.lean (imports FiniteHermitianization (TFQ-0617) for the constructive rational quotient; c = 1). For rational a and b with a^2 - b^2 = 1 supplied as a hypothesis, the map (t, x) to (a t - b x, a x - b t) preserves t^2 - x^2 for every rational displacement (boost_preserves_interval); with a = 5/4 and b = 3/4 the map ((5t - 3x)/4, (5x - 3t)/4) preserves it (three_fifths_boost_preserves_interval). A Rust check covers 169 exact rational displacements and compares the elapsed time of a direct and a two-leg history in both frames under the declared ideal clock law. The calibrated Lorentzian interval and the clock law are physical inputs, not derived here.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The constructive rational quotient Q of FiniteHermitianization is imported.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.RationalLorentzBoost` (`lean4/WitnessedDifference/RationalLorentzBoost.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/RationalLorentzBoost.lean (imports FiniteHermitianization (TFQ-0617) for the constructive rational quotient; c = 1). For rational a and b with a^2 - b^2 = 1 supplied as a hypothesis, the map (t, x) to (a t - b x, a x - b t) preserves t^2 - x^2 for every rational displacement (boost_preserves_interval); with a = 5/4 and b = 3/4 the map ((5t - 3x)/4, (5x - 3t)/4) preserves it (three_fifths_boost_preserves_interval). A Rust check covers 169 exact rational displacements and compares the elapsed time of a direct and a two-leg history in both frames under the declared ideal clock law. The calibrated Lorentzian interval and the clock law are physical inputs, not derived here.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `boost_preserves_interval`, `three_fifths_boost_preserves_interval`
  - **Lean verification receipt**: `dag/derivations/11_registered_modules/rational_lorentz_boost/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/tests/rational_lorentz_boost.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/11_registered_modules/rational_lorentz_boost/README.md`, `dag/derivations/09_information/rational_lorentz_boost.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/RationalLorentzBoost.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-3265` · P5: proposal-weighted composition under G1-G4: flatKernel of proposal-weighted contribution = matrixKernel …

- **Code**: `INTAKE-3265` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16389` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16389. Recovered claim (medium value): P5: proposal-weighted composition under G1-G4: flatKernel of proposal-weighted contribution = matrixKernel of eval*proposal*action weights, given separate evaluator/proposal/action factorizations. Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section G. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9101` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9101.*
  - `DER-16389` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its recorded terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16389` (`DER-16389` (`Reasoning.WeightedKernels`: `recover_P5_source`)). Retrieve `DER-16389` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16389. Recovered claim (medium value): P5: proposal-weighted composition under G1-G4: flatKernel of proposal-weighted contribution = matrixKernel of eval*proposal*action weights, given separate evaluator/proposal/action factorizations. Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section G. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16389`
  - **Lean verification receipt**: `see discharging node(s) `DER-16389``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16389`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean`, `dag/derivations/integration/next_50_easy/results.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16389`. Retrieve `DER-16389` for its exact statement, terms, and evidence.

---

### `OWE-3266` · H2: a DetectorStructuralGuard on samples implies NGD count < global failure count.

- **Code**: `INTAKE-3266` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16422` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16422. Recovered claim (medium value): H2: a DetectorStructuralGuard on samples implies NGD count < global failure count. Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section H. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9122` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9122.*
  - `DER-16422` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its recorded terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16422` (`DER-16422` (`Reasoning.GuardedReadouts`: `count_positive_of_witness`, `guarded_ngd_lt_failures`)). Retrieve `DER-16422` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16422. Recovered claim (medium value): H2: a DetectorStructuralGuard on samples implies NGD count < global failure count. Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section H. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16422`
  - **Lean verification receipt**: `see discharging node(s) `DER-16422``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16422`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean`, `dag/derivations/integration/next_50_easy/results.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16422`. Retrieve `DER-16422` for its exact statement, terms, and evidence.

---

### `OWE-3267` · I3: local product of composed carriers is invariant (InvariantCongruent) on joint carrier fibres …

- **Code**: `INTAKE-3267` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16423` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16423. Recovered claim (medium value): I3: local product of composed carriers is invariant (InvariantCongruent) on joint carrier fibres jointCarrierPD. Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section I. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9121` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9121.*
  - `DER-16423` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its recorded terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16423` (`DER-16423` (`Reasoning.PacketQuotients`: `local_product_invariant`)). Retrieve `DER-16423` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16423. Recovered claim (medium value): I3: local product of composed carriers is invariant (InvariantCongruent) on joint carrier fibres jointCarrierPD. Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section I. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16423`
  - **Lean verification receipt**: `see discharging node(s) `DER-16423``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16423`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean`, `dag/derivations/integration/next_50_easy/results.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16423`. Retrieve `DER-16423` for its exact statement, terms, and evidence.

---

### `OWE-3268` · I7a: if Eg is invariant on joint carrier classes, the diagnostic pair (localProduct, Eg) factors through …

- **Code**: `INTAKE-3268` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16424` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16424. Recovered claim (medium value): I7a: if Eg is invariant on joint carrier classes, the diagnostic pair (localProduct, Eg) factors through the packet quotient. Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section I. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9116` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9116.*
  - `DER-16424` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its recorded terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16424` (`DER-16424` (`Reasoning.PacketQuotients`: `diagnostic_pair_factors_when_Eg_invariant`)). Retrieve `DER-16424` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16424. Recovered claim (medium value): I7a: if Eg is invariant on joint carrier classes, the diagnostic pair (localProduct, Eg) factors through the packet quotient. Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section I. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16424`
  - **Lean verification receipt**: `see discharging node(s) `DER-16424``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16424`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean`, `dag/derivations/integration/next_50_easy/results.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16424`. Retrieve `DER-16424` for its exact statement, terms, and evidence.

---

### `OWE-3269` · I7b: if Eg is mixed on a joint carrier class, Eg does not factor through the packet quotient.

- **Code**: `INTAKE-3269` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16425` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16425. Recovered claim (medium value): I7b: if Eg is mixed on a joint carrier class, Eg does not factor through the packet quotient. Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section I. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9116` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9116.*
  - `DER-16425` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its recorded terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16425` (`DER-16425` (`Reasoning.PacketQuotients`: `Eg_no_factor_through_packet_quotient_of_mixed`)). Retrieve `DER-16425` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16425. Recovered claim (medium value): I7b: if Eg is mixed on a joint carrier class, Eg does not factor through the packet quotient. Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section I. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16425`
  - **Lean verification receipt**: `see discharging node(s) `DER-16425``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16425`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean`, `dag/derivations/integration/next_50_easy/results.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16425`. Retrieve `DER-16425` for its exact statement, terms, and evidence.

---

### `OWE-3270` · Negative finding: no compatible constructed real host in the audited sources (bounded search)

- **Code**: `INTAKE-3270` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Negative finding: no compatible constructed real host in the audited sources (bounded search) Read in dag/derivations/09_information/f2_real_host_audit/README.md (sha256 8c0e06d462be), Result and scope. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `OWE-204` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to OWE-204.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Negative finding: no compatible constructed real host in the audited sources (bounded search) Read in dag/derivations/09_information/f2_real_host_audit/README.md (sha256 8c0e06d462be), Result and scope. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/f2_real_host_audit/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3271` · derived_limit_projective_tower_lifting_obstruction: Formalizes the LGGR IV 3-Stage Projective Tower …

- **Code**: `INTAKE-3271` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16383` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16383. Recovered claim (medium value): derived_limit_projective_tower_lifting_obstruction: Formalizes the LGGR IV 3-Stage Projective Tower Derived-Limit Lifting Obstruction for `3 * x_n + 1 ≡ 0 (mod 2^n)`: 1. (Finite-Stage Modular Solvability & Inverse-Limit Compatibility): The residue thread `(x₁, x₂, x₃) = (1, 1, 5)` satisfies `(3 * x₁ Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1412. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.derived_limit_projective_tower_lifting_obstruction) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16383` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16383` (`DER-16383` (`Reasoning.ForestObstructions`: `derived_limit_projective_tower_lifting_obstruction`)). Retrieve `DER-16383` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16383. Recovered claim (medium value): derived_limit_projective_tower_lifting_obstruction: Formalizes the LGGR IV 3-Stage Projective Tower Derived-Limit Lifting Obstruction for `3 * x_n + 1 ≡ 0 (mod 2^n)`: 1. (Finite-Stage Modular Solvability & Inverse-Limit Compatibility): The residue thread `(x₁, x₂, x₃) = (1, 1, 5)` satisfies `(3 * x₁ Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1412. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.derived_limit_projective_tower_lifting_obstruction) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16383`
  - **Lean verification receipt**: `see discharging node(s) `DER-16383``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16383`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16383`. Retrieve `DER-16383` for its exact statement, terms, and evidence.

---

### `OWE-3272` · incremental_cycle_closure_obstruction: Claim C-10: nonzero integer forward circulation forces residual at …

- **Code**: `INTAKE-3272` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16384` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16384. Recovered claim (medium value): incremental_cycle_closure_obstruction: Claim C-10: nonzero integer forward circulation forces residual at least one. The dual witness (1,1,1) annihilates every coboundary. Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L264. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.incremental_cycle_closure_obstruction) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-30` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-30.*
  - `DER-16384` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16384` (`DER-16384` (`Reasoning.ForestObstructions`: `incremental_cycle_closure_obstruction`)). Retrieve `DER-16384` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16384. Recovered claim (medium value): incremental_cycle_closure_obstruction: Claim C-10: nonzero integer forward circulation forces residual at least one. The dual witness (1,1,1) annihilates every coboundary. Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L264. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.incremental_cycle_closure_obstruction) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16384`
  - **Lean verification receipt**: `see discharging node(s) `DER-16384``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16384`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16384`. Retrieve `DER-16384` for its exact statement, terms, and evidence.

---

### `OWE-3273` · streaming_closed_nonexact_cohomology: On a 4-vertex complex with 5 directed edges `(e01, e12, e02, e23, …

- **Code**: `INTAKE-3273` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16385` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16385. Recovered claim (medium value): streaming_closed_nonexact_cohomology: On a 4-vertex complex with 5 directed edges `(e01, e12, e02, e23, e03)` where Triangle `(0, 1, 2)` is filled by a 2-cell (`cycleD1 h01 h12 h02`) while Loop `(0, 2, 3)` surrounds an unfilled topological hole: 1. Every coboundary `D0 x` vanishes on the filled 2-ce Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L312. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.streaming_closed_nonexact_cohomology) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-55` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-55.*
  - `DER-16385` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16385` (`DER-16385` (`Reasoning.ForestObstructions`: `streaming_closed_nonexact_cohomology`)). Retrieve `DER-16385` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16385. Recovered claim (medium value): streaming_closed_nonexact_cohomology: On a 4-vertex complex with 5 directed edges `(e01, e12, e02, e23, e03)` where Triangle `(0, 1, 2)` is filled by a 2-cell (`cycleD1 h01 h12 h02`) while Loop `(0, 2, 3)` surrounds an unfilled topological hole: 1. Every coboundary `D0 x` vanishes on the filled 2-ce Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L312. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.streaming_closed_nonexact_cohomology) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16385`
  - **Lean verification receipt**: `see discharging node(s) `DER-16385``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16385`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16385`. Retrieve `DER-16385` for its exact statement, terms, and evidence.

---

### `OWE-3274` · completion_relative_obstruction_on_carrier_extension: Formalizes the LGGR IV Completion-Relative …

- **Code**: `INTAKE-3274` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16386` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16386. Recovered claim (medium value): completion_relative_obstruction_on_carrier_extension: Formalizes the LGGR IV Completion-Relative Obstruction (Finite-Stage Green + Projective Thread Compatibility + Original-Carrier Integer Obstruction): 1. (Finite-Stage Solvability): For stages `n = 1, 2, 3, 4` with moduli `2, 4, 8, 16`, the witnes Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L598. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.completion_relative_obstruction_on_carrier_extension) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16386` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16386` (`DER-16386` (`Reasoning.ForestObstructions`: `completion_relative_obstruction_on_carrier_extension`)). Retrieve `DER-16386` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16386. Recovered claim (medium value): completion_relative_obstruction_on_carrier_extension: Formalizes the LGGR IV Completion-Relative Obstruction (Finite-Stage Green + Projective Thread Compatibility + Original-Carrier Integer Obstruction): 1. (Finite-Stage Solvability): For stages `n = 1, 2, 3, 4` with moduli `2, 4, 8, 16`, the witnes Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L598. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.completion_relative_obstruction_on_carrier_extension) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16386`
  - **Lean verification receipt**: `see discharging node(s) `DER-16386``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16386`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16386`. Retrieve `DER-16386` for its exact statement, terms, and evidence.

---

### `OWE-3275` · centered_gram_kernel_nullspace_obstruction: Formalizes the LGGR VI Gram Kernel Identity, Hidden Nullspace …

- **Code**: `INTAKE-3275` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16387` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16387. Recovered claim (medium value): centered_gram_kernel_nullspace_obstruction: Formalizes the LGGR VI Gram Kernel Identity, Hidden Nullspace Blindspot, and Sign-Cube Adjoint Probe Recovery: 1. (Gram Kernel Identity & Nullspace Blindspot): For `Q0(x1, x2) = x1` and `H0(x1, x2) = Q0^T Q0 (x1, x2) = (x1, 0)`, `H0(x1, x2) = (0, 0) ↔ Q0(x Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L690. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.centered_gram_kernel_nullspace_obstruction) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16387` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16387` (`DER-16387` (`Reasoning.ForestObstructions`: `centered_gram_kernel_nullspace_obstruction`)). Retrieve `DER-16387` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16387. Recovered claim (medium value): centered_gram_kernel_nullspace_obstruction: Formalizes the LGGR VI Gram Kernel Identity, Hidden Nullspace Blindspot, and Sign-Cube Adjoint Probe Recovery: 1. (Gram Kernel Identity & Nullspace Blindspot): For `Q0(x1, x2) = x1` and `H0(x1, x2) = Q0^T Q0 (x1, x2) = (x1, 0)`, `H0(x1, x2) = (0, 0) ↔ Q0(x Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L690. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.centered_gram_kernel_nullspace_obstruction) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16387`
  - **Lean verification receipt**: `see discharging node(s) `DER-16387``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16387`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16387`. Retrieve `DER-16387` for its exact statement, terms, and evidence.

---

### `OWE-3276` · recover_H2c: on all-locally-green samples, LRGR=0, PGD=0, NGD=EGD and EGD = length - global passes …

- **Code**: `INTAKE-3276` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16388` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16388. Recovered claim (medium value): recover_H2c: on all-locally-green samples, LRGR=0, PGD=0, NGD=EGD and EGD = length - global passes (propext, Quot.sound) Read in dag/derivations/09_information/lggr_detector_recovery/execution/first-replay.txt (sha256 885065ba0468), axiom audit list. A check exists (lean4/DerivationSources/09_information/lggr_detector_recovery/DetectorRecovery.lean:LggrDetectorRecovery.recover_H2c) but no node states this result. Also stated in: dag/derivations/09_information/lggr_detector_recovery/execution/proof.txt; dag/derivations/09_information/lggr_detector_recovery/execution/recovery-third.log.txt. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-162` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-162.*
  - `DER-16388` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16388` (`DER-16388` (`Reasoning.WeightedKernels`: `recover_H2c`)). Retrieve `DER-16388` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16388. Recovered claim (medium value): recover_H2c: on all-locally-green samples, LRGR=0, PGD=0, NGD=EGD and EGD = length - global passes (propext, Quot.sound) Read in dag/derivations/09_information/lggr_detector_recovery/execution/first-replay.txt (sha256 885065ba0468), axiom audit list. A check exists (lean4/DerivationSources/09_information/lggr_detector_recovery/DetectorRecovery.lean:LggrDetectorRecovery.recover_H2c) but no node states this result. Also stated in: dag/derivations/09_information/lggr_detector_recovery/execution/proof.txt; dag/derivations/09_information/lggr_detector_recovery/execution/recovery-third.log.txt. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16388`
  - **Lean verification receipt**: `see discharging node(s) `DER-16388``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16388`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/lggr_detector_recovery/execution/first-replay.txt`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16388`. Retrieve `DER-16388` for its exact statement, terms, and evidence.

---

### `OWE-3277` · recover_P5_source: for integer evaluators, proposal and action weights factorizing on members, flatKernel …

- **Code**: `INTAKE-3277` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16389` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16389. Recovered claim (medium value): recover_P5_source: for integer evaluators, proposal and action weights factorizing on members, flatKernel of proposal-weighted contributions over row pairs = matrixKernel of products of left/right (eval*proposal*action) sums. Read in lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean (sha256 f94e6d27a437), recover_P5_source. A check exists (lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean:LggrProposalRecovery.recover_P5_source) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-344` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-344.*
  - `DER-16389` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16389` (`DER-16389` (`Reasoning.WeightedKernels`: `recover_P5_source`)). Retrieve `DER-16389` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16389. Recovered claim (medium value): recover_P5_source: for integer evaluators, proposal and action weights factorizing on members, flatKernel of proposal-weighted contributions over row pairs = matrixKernel of products of left/right (eval*proposal*action) sums. Read in lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean (sha256 f94e6d27a437), recover_P5_source. A check exists (lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean:LggrProposalRecovery.recover_P5_source) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16389`
  - **Lean verification receipt**: `see discharging node(s) `DER-16389``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16389`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16389`. Retrieve `DER-16389` for its exact statement, terms, and evidence.

---

### `OWE-3278` · recover_P5_source: for boundary rows with global eval/proposal/action each pointwise the right*left …

- **Code**: `INTAKE-3278` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16389` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16389. Recovered claim (medium value): recover_P5_source: for boundary rows with global eval/proposal/action each pointwise the right*left product on listed pairs, the flat proposal-weighted kernel equals the matrix kernel with factors eval*proposal*action per side (propext) Read in dag/derivations/09_information/lggr_proposal_recovery/execution/first-replay.txt (sha256 45e7313326a3), proof term. A check exists (lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean:LggrProposalRecovery.recover_P5_source) but no node states this result. Also stated in: dag/derivations/09_information/lggr_proposal_recovery/execution/proof.txt. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9101` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9101.*
  - `DER-16389` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16389` (`DER-16389` (`Reasoning.WeightedKernels`: `recover_P5_source`)). Retrieve `DER-16389` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16389. Recovered claim (medium value): recover_P5_source: for boundary rows with global eval/proposal/action each pointwise the right*left product on listed pairs, the flat proposal-weighted kernel equals the matrix kernel with factors eval*proposal*action per side (propext) Read in dag/derivations/09_information/lggr_proposal_recovery/execution/first-replay.txt (sha256 45e7313326a3), proof term. A check exists (lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean:LggrProposalRecovery.recover_P5_source) but no node states this result. Also stated in: dag/derivations/09_information/lggr_proposal_recovery/execution/proof.txt. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16389`
  - **Lean verification receipt**: `see discharging node(s) `DER-16389``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16389`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/lggr_proposal_recovery/execution/first-replay.txt`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16389`. Retrieve `DER-16389` for its exact statement, terms, and evidence.

---

### `OWE-3279` · recover_P5_independent_corpus: given G1 boundary-slice decomposition and multiplicative proposal q and …

- **Code**: `INTAKE-3279` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16390` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16390. Recovered claim (medium value): recover_P5_independent_corpus: given G1 boundary-slice decomposition and multiplicative proposal q and action a weights with conjunctive evaluator, the global evaluated sum of q*a equals sum over boundaries of right-sum times left-sum (via C1_evaluated_kernel_composition; propext, Quot.sound) Read in dag/derivations/09_information/lggr_proposal_recovery/execution/first-replay.txt (sha256 45e7313326a3), proof term. A check exists (lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean:LggrProposalRecovery.recover_P5_independent_corpus) but no node states this result. Also stated in: dag/derivations/09_information/lggr_proposal_recovery/execution/proof.txt. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9101` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9101.*
  - `DER-16390` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16390` (`DER-16390` (`Reasoning.WeightedKernels`: `recover_P5_independent_corpus`)). Retrieve `DER-16390` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16390. Recovered claim (medium value): recover_P5_independent_corpus: given G1 boundary-slice decomposition and multiplicative proposal q and action a weights with conjunctive evaluator, the global evaluated sum of q*a equals sum over boundaries of right-sum times left-sum (via C1_evaluated_kernel_composition; propext, Quot.sound) Read in dag/derivations/09_information/lggr_proposal_recovery/execution/first-replay.txt (sha256 45e7313326a3), proof term. A check exists (lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean:LggrProposalRecovery.recover_P5_independent_corpus) but no node states this result. Also stated in: dag/derivations/09_information/lggr_proposal_recovery/execution/proof.txt. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16390`
  - **Lean verification receipt**: `see discharging node(s) `DER-16390``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16390`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/lggr_proposal_recovery/execution/first-replay.txt`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16390`. Retrieve `DER-16390` for its exact statement, terms, and evidence.

---

### `OWE-4082` · For a source of two or more letters every Shannon length shLen n m is at least 1 (read off the minimality …

- **Code**: `INTAKE-4082` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16611` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16611. Recovered claim (low value): For a source of two or more letters every Shannon length shLen n m is at least 1 (read off the minimality clause of shLen_spec; no separate Lean statement). Read in dag/derivations/09_information/der_502_integer_source_coding_bound.md (sha256 d81d4875ad3a), §1 statement 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-502` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-502.*
  - `DER-16611` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16611` (`DER-16611` (`Reasoning.RegisterCorollaries`: `shannon_length_positive`)). Retrieve `DER-16611` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16611. Recovered claim (low value): For a source of two or more letters every Shannon length shLen n m is at least 1 (read off the minimality clause of shLen_spec; no separate Lean statement). Read in dag/derivations/09_information/der_502_integer_source_coding_bound.md (sha256 d81d4875ad3a), §1 statement 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16611`
  - **Lean verification receipt**: `see discharging node(s) `DER-16611``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16611`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_502_integer_source_coding_bound.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16611`. Retrieve `DER-16611` for its exact statement, terms, and evidence.

---

### `OWE-4083` · H2b: samples.length - globalPassCount = NGD count + LRGR count (finite complement identity, Nat subtraction).

- **Code**: `INTAKE-4083` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31662` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31662 (count_gap). Recovered claim (low value): H2b: samples.length - globalPassCount = NGD count + LRGR count (finite complement identity, Nat subtraction). Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section H. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9122` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9122.*
  - `DER-31662` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31662 (count_gap).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31662` (`DER-31662` (`Reasoning.FiniteAuditControls`: `fair_bit_information`, `supplied_name_collision`, `missing_adapter`, `failure_partition`)). Retrieve `DER-31662` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31662 (count_gap). Recovered claim (low value): H2b: samples.length - globalPassCount = NGD count + LRGR count (finite complement identity, Nat subtraction). Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section H. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31662`
  - **Lean verification receipt**: `see discharging node(s) `DER-31662``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31662`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31662`. Retrieve `DER-31662` for its exact statement, terms, and evidence.

---

### `OWE-4084` · I6: post-composition cannot separate a carrier collision (chain (pi g) = chain (pi g') from pi g = pi g').

- **Code**: `INTAKE-4084` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16791` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16791. Recovered claim (low value): I6: post-composition cannot separate a carrier collision (chain (pi g) = chain (pi g') from pi g = pi g'). Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section I. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9121` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9121.*
  - `DER-16791` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-16791 (no_downstream_refinement). Discharges the target on the terms of the corresponding Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16791` (`DER-16791` (`Reasoning.BinaryReceiptControls`: `no_downstream_refinement`)). Retrieve `DER-16791` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16791. Recovered claim (low value): I6: post-composition cannot separate a carrier collision (chain (pi g) = chain (pi g') from pi g = pi g'). Read in lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean (sha256 dfd2fe96d17f), Section I. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16791`
  - **Lean verification receipt**: `see discharging node(s) `DER-16791``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16791`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/der_9104/evidence/source/lggr_i_evaluated_path_kernels.lean`, `dag/derivations/integration/grade_one_receipts/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16791`. Retrieve `DER-16791` for its exact statement, terms, and evidence.

---

### `OWE-4085` · All-ZDR list counts by length 0..5 are 1, 4, 16, 64, 256, 1024 (finite census; = 4^n).

- **Code**: `INTAKE-4085` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31746` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31746 (fibres_and_words). Recovered claim (low value): All-ZDR list counts by length 0..5 are 1, 4, 16, 64, 256, 1024 (finite census; = 4^n). Read in dag/derivations/09_information/der_9110_lggr_i_e6_zero_gate.md (sha256 2799d1f67c51), §3. A check exists (code/rust/src/checks/checks_g09/tests/test_lggr_zero_gate.rs (comparison table)) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9110` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9110.*
  - `DER-31746` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31746 (fibres_and_words).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746` (`DER-31746` (`Reasoning.FiniteTableWitnesses`: `arc_cover`, `pr_obstruction`, `mixed_weights`, `no_common_scalar`)). Retrieve `DER-31746` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31746 (fibres_and_words). Recovered claim (low value): All-ZDR list counts by length 0..5 are 1, 4, 16, 64, 256, 1024 (finite census; = 4^n). Read in dag/derivations/09_information/der_9110_lggr_i_e6_zero_gate.md (sha256 2799d1f67c51), §3. A check exists (code/rust/src/checks/checks_g09/tests/test_lggr_zero_gate.rs (comparison table)) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31746`
  - **Lean verification receipt**: `see discharging node(s) `DER-31746``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31746`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9110_lggr_i_e6_zero_gate.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746`. Retrieve `DER-31746` for its exact statement, terms, and evidence.

---

### `OWE-4086` · Over all lists of length <=5 there are exactly 21 distinct (EGD, signed sum) classes and 56 distinct …

- **Code**: `INTAKE-4086` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Over all lists of length <=5 there are exactly 21 distinct (EGD, signed sum) classes and 56 distinct (length, EGD, signed sum) classes, each with unique NGD/PGD (and ZDR) counts. Read in lean4/DerivationSources/09_information/der_9114/evidence/E10Oracle.lean (sha256 ec0541c28c2c), main, final require. A check exists (lean4/DerivationSources/09_information/der_9114/evidence/E10Oracle.lean:main) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9114` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9114.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Over all lists of length <=5 there are exactly 21 distinct (EGD, signed sum) classes and 56 distinct (length, EGD, signed sum) classes, each with unique NGD/PGD (and ZDR) counts. Read in lean4/DerivationSources/09_information/der_9114/evidence/E10Oracle.lean (sha256 ec0541c28c2c), main, final require. A check exists (lean4/DerivationSources/09_information/der_9114/evidence/E10Oracle.lean:main) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/der_9114/evidence/E10Oracle.lean`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4087` · Packet admission over 256 signed i8 deltas times 16 flag combinations accepts exactly the three legal …

- **Code**: `INTAKE-4087` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31746` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31746 (signed_packets). Recovered claim (low value): Packet admission over 256 signed i8 deltas times 16 flag combinations accepts exactly the three legal packet patterns. Read in dag/derivations/09_information/der_9117_lggr_i_e13_packet_insufficiency.md (sha256 d0c401ae992b), Executable correspondence. A check exists (code/rust/src/spine/information/lggr_packet_insufficiency.rs (packet admission test)) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9117` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9117.*
  - `DER-31746` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31746 (signed_packets).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746` (`DER-31746` (`Reasoning.FiniteTableWitnesses`: `arc_cover`, `pr_obstruction`, `mixed_weights`, `no_common_scalar`)). Retrieve `DER-31746` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31746 (signed_packets). Recovered claim (low value): Packet admission over 256 signed i8 deltas times 16 flag combinations accepts exactly the three legal packet patterns. Read in dag/derivations/09_information/der_9117_lggr_i_e13_packet_insufficiency.md (sha256 d0c401ae992b), Executable correspondence. A check exists (code/rust/src/spine/information/lggr_packet_insufficiency.rs (packet admission test)) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31746`
  - **Lean verification receipt**: `see discharging node(s) `DER-31746``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31746`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9117_lggr_i_e13_packet_insufficiency.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746`. Retrieve `DER-31746` for its exact statement, terms, and evidence.

---

### `OWE-4088` · Kind normal-form table: NGD (delta -1) has trace fibre size 1, PGD (+1) size 3, ZDR (0) size 4

- **Code**: `INTAKE-4088` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31746` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31746 (fibres_and_words). Recovered claim (low value): Kind normal-form table: NGD (delta -1) has trace fibre size 1, PGD (+1) size 3, ZDR (0) size 4. UNSURE: implied by checked carrier rows, but no node statement or explicit check states the 1/3/4 counts. Read in dag/derivations/09_information/der_9119_lggr_i_e15_defect_kind.md (sha256 b8875e81b4c0), Current Omega derivation table. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9119` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9119.*
  - `DER-31746` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31746 (fibres_and_words).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746` (`DER-31746` (`Reasoning.FiniteTableWitnesses`: `arc_cover`, `pr_obstruction`, `mixed_weights`, `no_common_scalar`)). Retrieve `DER-31746` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31746 (fibres_and_words). Recovered claim (low value): Kind normal-form table: NGD (delta -1) has trace fibre size 1, PGD (+1) size 3, ZDR (0) size 4. UNSURE: implied by checked carrier rows, but no node statement or explicit check states the 1/3/4 counts. Read in dag/derivations/09_information/der_9119_lggr_i_e15_defect_kind.md (sha256 b8875e81b4c0), Current Omega derivation table. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31746`
  - **Lean verification receipt**: `see discharging node(s) `DER-31746``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31746`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9119_lggr_i_e15_defect_kind.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746`. Retrieve `DER-31746` for its exact statement, terms, and evidence.

---

### `OWE-4089` · LGGR F2 archived Lean leaf shows only an integer expression identity and a rearrangement, insufficient for …

- **Code**: `INTAKE-4089` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-32089` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-32089 (activation_derivative_formula, activation_first_order_condition, arbitrary_derivative_label). Recovered claim (low value): LGGR F2 archived Lean leaf shows only an integer expression identity and a rearrangement, insufficient for differentiability or Fermat Read in dag/derivations/09_information/der_9123_constructive_ordered_field.md (sha256 ad475a301d12), Source and placement. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9126` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9126.*
  - `DER-32089` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-32089 (activation_derivative_formula, activation_first_order_condition, arbitrary_derivative_label).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32089` (`DER-32089` (`Reasoning.CarrierAndStationarity`: `recover_I3`, `activation_derivative_formula`, `activation_first_order_condition`, `arbitrary_derivative_label`)). Retrieve `DER-32089` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-32089 (activation_derivative_formula, activation_first_order_condition, arbitrary_derivative_label). Recovered claim (low value): LGGR F2 archived Lean leaf shows only an integer expression identity and a rearrangement, insufficient for differentiability or Fermat Read in dag/derivations/09_information/der_9123_constructive_ordered_field.md (sha256 ad475a301d12), Source and placement. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-32089`
  - **Lean verification receipt**: `see discharging node(s) `DER-32089``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-32089`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_9123_constructive_ordered_field.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32089`. Retrieve `DER-32089` for its exact statement, terms, and evidence.

---

### `OWE-4090` · Finite replay: 741 table rows of dyadic partitions/sums/bounds over Q agree with DyadicSchedules …

- **Code**: `INTAKE-4090` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Finite replay: 741 table rows of dyadic partitions/sums/bounds over Q agree with DyadicSchedules definitions (finite check of the module's theorems) Read in lean4/DerivationSources/09_information/f2_dyadic_schedules/OracleSuffix.lean (sha256 cfb4272e2a1f), checkTable. A check exists (lean4/DerivationSources/09_information/f2_dyadic_schedules/OracleSuffix.lean:main) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9127` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9127.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Finite replay: 741 table rows of dyadic partitions/sums/bounds over Q agree with DyadicSchedules definitions (finite check of the module's theorems) Read in lean4/DerivationSources/09_information/f2_dyadic_schedules/OracleSuffix.lean (sha256 cfb4272e2a1f), checkTable. A check exists (lean4/DerivationSources/09_information/f2_dyadic_schedules/OracleSuffix.lean:main) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/f2_dyadic_schedules/OracleSuffix.lean`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4091` · Finite replay: 787 rows of finite FTC identities and error bounds over Q agree with FundamentalCalculus …

- **Code**: `INTAKE-4091` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Finite replay: 787 rows of finite FTC identities and error bounds over Q agree with FundamentalCalculus definitions Read in lean4/DerivationSources/09_information/f2_fundamental_calculus/OracleSuffix.lean (sha256 a950bc0e9156), checkTable. A check exists (lean4/DerivationSources/09_information/f2_fundamental_calculus/OracleSuffix.lean:main) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9127` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9127.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Finite replay: 787 rows of finite FTC identities and error bounds over Q agree with FundamentalCalculus definitions Read in lean4/DerivationSources/09_information/f2_fundamental_calculus/OracleSuffix.lean (sha256 a950bc0e9156), checkTable. A check exists (lean4/DerivationSources/09_information/f2_fundamental_calculus/OracleSuffix.lean:main) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/f2_fundamental_calculus/OracleSuffix.lean`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4092` · No Field Float, no Field Int instance, Real unknown in core import closure (guard_msgs)

- **Code**: `INTAKE-4092` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): No Field Float, no Field Int instance, Real unknown in core import closure (guard_msgs) Read in lean4/DerivationSources/09_information/f2_real_host_audit/RejectedHosts.lean (sha256 704d8e2a83cd), whole file. A check exists (lean4/DerivationSources/09_information/f2_real_host_audit/RejectedHosts.lean:#guard_msgs) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `OWE-204` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to OWE-204.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): No Field Float, no Field Int instance, Real unknown in core import closure (guard_msgs) Read in lean4/DerivationSources/09_information/f2_real_host_audit/RejectedHosts.lean (sha256 704d8e2a83cd), whole file. A check exists (lean4/DerivationSources/09_information/f2_real_host_audit/RejectedHosts.lean:#guard_msgs) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/f2_real_host_audit/RejectedHosts.lean`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4093` · 643-row finite replay: Horner remainder <= bound, score remainder = decomposition and <= bound, dyadic …

- **Code**: `INTAKE-4093` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): 643-row finite replay: Horner remainder <= bound, score remainder = decomposition and <= bound, dyadic score sum identities/bounds, oriented sum antisymmetry, on Q Read in lean4/DerivationSources/09_information/f2_score_bounds/OracleSuffix.lean (sha256 b9b93a34881b), checkTable. A check exists (lean4/DerivationSources/09_information/f2_score_bounds/OracleSuffix.lean:checkTable) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9126` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9126.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): 643-row finite replay: Horner remainder <= bound, score remainder = decomposition and <= bound, dyadic score sum identities/bounds, oriented sum antisymmetry, on Q Read in lean4/DerivationSources/09_information/f2_score_bounds/OracleSuffix.lean (sha256 b9b93a34881b), checkTable. A check exists (lean4/DerivationSources/09_information/f2_score_bounds/OracleSuffix.lean:checkTable) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/f2_score_bounds/OracleSuffix.lean`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4094` · Census: of 15 partitions of four poles 7 satisfy both local exclusions; of 203 partitions of six poles 87 …

- **Code**: `INTAKE-4094` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31746` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31746 (local_exclusions). Recovered claim (low value): Census: of 15 partitions of four poles 7 satisfy both local exclusions; of 203 partitions of six poles 87 satisfy all three. Read in dag/derivations/09_information/incidence_identity.md (sha256 c29de4eb44a3), Reproduction. A check exists (code/rust/tests/spine/distinction.rs (assert admissible.len()==87)) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9140` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9140.*
  - `DER-31746` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31746 (local_exclusions).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746` (`DER-31746` (`Reasoning.FiniteTableWitnesses`: `arc_cover`, `pr_obstruction`, `mixed_weights`, `no_common_scalar`)). Retrieve `DER-31746` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31746 (local_exclusions). Recovered claim (low value): Census: of 15 partitions of four poles 7 satisfy both local exclusions; of 203 partitions of six poles 87 satisfy all three. Read in dag/derivations/09_information/incidence_identity.md (sha256 c29de4eb44a3), Reproduction. A check exists (code/rust/tests/spine/distinction.rs (assert admissible.len()==87)) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31746`
  - **Lean verification receipt**: `see discharging node(s) `DER-31746``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31746`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/incidence_identity.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746`. Retrieve `DER-31746` for its exact statement, terms, and evidence.

---

### `OWE-4095` · Of all 4,096 subsets of the 12 cross-incidence links for three incidences, exactly 243 admit a completion …

- **Code**: `INTAKE-4095` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Of all 4,096 subsets of the 12 cross-incidence links for three incidences, exactly 243 admit a completion and 3,853 force local collapse; closure agrees with partition enumeration; 2,916 forced and 49,152 possible-identity queries checked. Read in dag/derivations/09_information/incidence_identity.md (sha256 c29de4eb44a3), Reproduction. A check exists (code/rust/tests/spine/distinction.rs (counts printed, agreement asserted)) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9140` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9140.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Of all 4,096 subsets of the 12 cross-incidence links for three incidences, exactly 243 admit a completion and 3,853 force local collapse; closure agrees with partition enumeration; 2,916 forced and 49,152 possible-identity queries checked. Read in dag/derivations/09_information/incidence_identity.md (sha256 c29de4eb44a3), Reproduction. A check exists (code/rust/tests/spine/distinction.rs (counts printed, agreement asserted)) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/incidence_identity.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4096` · recover_I3: localProductComposed is InvariantCongruent for jointCarrierPD (no axioms)

- **Code**: `INTAKE-4096` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-32089` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-32089 (recover_I3). Recovered claim (low value): recover_I3: localProductComposed is InvariantCongruent for jointCarrierPD (no axioms) Read in dag/derivations/09_information/lggr_carrier_recovery/execution/pinned-proof.txt (sha256 2a9c66f2a063), lines 72-75. A check exists (lean4/DerivationSources/09_information/lggr_carrier_recovery/CarrierRecovery.lean:LggrCarrierRecovery.recover_I3) but no node states this result. Also stated in: dag/derivations/09_information/lggr_carrier_recovery/execution/recovery.txt. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-162` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-162.*
  - `DER-32089` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-32089 (recover_I3).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32089` (`DER-32089` (`Reasoning.CarrierAndStationarity`: `recover_I3`, `activation_derivative_formula`, `activation_first_order_condition`, `arbitrary_derivative_label`)). Retrieve `DER-32089` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-32089 (recover_I3). Recovered claim (low value): recover_I3: localProductComposed is InvariantCongruent for jointCarrierPD (no axioms) Read in dag/derivations/09_information/lggr_carrier_recovery/execution/pinned-proof.txt (sha256 2a9c66f2a063), lines 72-75. A check exists (lean4/DerivationSources/09_information/lggr_carrier_recovery/CarrierRecovery.lean:LggrCarrierRecovery.recover_I3) but no node states this result. Also stated in: dag/derivations/09_information/lggr_carrier_recovery/execution/recovery.txt. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-32089`
  - **Lean verification receipt**: `see discharging node(s) `DER-32089``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-32089`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/lggr_carrier_recovery/execution/pinned-proof.txt`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32089`. Retrieve `DER-32089` for its exact statement, terms, and evidence.

---

### `OWE-4097` · filled_triangle_closure_vs_budget_exactness: D1 o D0=0; D1(1,1,1)=1; budget drift (1,1,2)=D0(0,1,2) with …

- **Code**: `INTAKE-4097` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-32062` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-32062 (filled_triangle_closure_vs_budget_exactness). Recovered claim (low value): filled_triangle_closure_vs_budget_exactness: D1 o D0=0; D1(1,1,1)=1; budget drift (1,1,2)=D0(0,1,2) with zero residual. Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVII.lean (sha256 bfa2af7f8da6), Thm 3.2. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVII.lean:LggrVII.filled_triangle_closure_vs_budget_exactness) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-30` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-30.*
  - `DER-32062` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-32062 (filled_triangle_closure_vs_budget_exactness).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32062` (`DER-32062` (`Reasoning.ClosedTriangleEvidence`: `iabs_neg`, `iabs_add`, `iabs_three`, `l1_ge_face`)). Retrieve `DER-32062` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-32062 (filled_triangle_closure_vs_budget_exactness). Recovered claim (low value): filled_triangle_closure_vs_budget_exactness: D1 o D0=0; D1(1,1,1)=1; budget drift (1,1,2)=D0(0,1,2) with zero residual. Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVII.lean (sha256 bfa2af7f8da6), Thm 3.2. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVII.lean:LggrVII.filled_triangle_closure_vs_budget_exactness) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-32062`
  - **Lean verification receipt**: `see discharging node(s) `DER-32062``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-32062`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVII.lean`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32062`. Retrieve `DER-32062` for its exact statement, terms, and evidence.

---

### `OWE-4098` · product_of_experts_disjoint_support_collapse_vs_mixture: [DER-9128 …

- **Code**: `INTAKE-4098` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-9714` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-9714. Recovered claim (low value): product_of_experts_disjoint_support_collapse_vs_mixture: [DER-9128 disjoint_support_refused/normalized_hard_veto similar] Formalizes the Product-of-Experts Disjoint-Support Collapse vs. Mixture-of-Experts Positivity (LGGR I §7.2 & LGGR II §2.2): 1. (All-Assignment Positivity of Mixture vs. Vanishing Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1563. The reader could not decide whether a node carries it (DER-9128). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9128` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9128.*
  - `DER-9714` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-9714` (`DER-9714` (`WitnessedDifference.LggrRecovery.Batch01.FiniteStructures`: `l1_dual_witness_subgradient_weight_sensitivity`, `cycle_bottleneck_weight_pivot_threshold`, `single_colliding_pair_error_lower_bound`, `disjoint_colliding_pairs_additive_error_lower_bound`)). Retrieve `DER-9714` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-9714. Recovered claim (low value): product_of_experts_disjoint_support_collapse_vs_mixture: [DER-9128 disjoint_support_refused/normalized_hard_veto similar] Formalizes the Product-of-Experts Disjoint-Support Collapse vs. Mixture-of-Experts Positivity (LGGR I §7.2 & LGGR II §2.2): 1. (All-Assignment Positivity of Mixture vs. Vanishing Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1563. The reader could not decide whether a node carries it (DER-9128). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-9714`
  - **Lean verification receipt**: `see discharging node(s) `DER-9714``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-9714`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-9714`. Retrieve `DER-9714` for its exact statement, terms, and evidence.

---

### `OWE-4099` · governed_policy_relaxation_handoff_restores_pareto_vs_self_relaxation: Formalizes Governed …

- **Code**: `INTAKE-4099` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16700` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16700. Recovered claim (low value): governed_policy_relaxation_handoff_restores_pareto_vs_self_relaxation: Formalizes Governed Policy-Relaxation Handoffs vs. Unauthorized Worker Self-Relaxation: 1. (Empty Intersection Under Initial Policy P_0 vs. Unique Pareto Restoration Under Relaxed Policy P_1): Under initial policy P_0 with ℓ¹ rep Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1714. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.governed_policy_relaxation_handoff_restores_pareto_vs_self_relaxation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16700` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16700` (`DER-16700` (`Reasoning.StreamingRecovery`: `governed_policy_relaxation_handoff_restores_pareto_vs_self_relaxation`)). Retrieve `DER-16700` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16700. Recovered claim (low value): governed_policy_relaxation_handoff_restores_pareto_vs_self_relaxation: Formalizes Governed Policy-Relaxation Handoffs vs. Unauthorized Worker Self-Relaxation: 1. (Empty Intersection Under Initial Policy P_0 vs. Unique Pareto Restoration Under Relaxed Policy P_1): Under initial policy P_0 with ℓ¹ rep Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1714. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.governed_policy_relaxation_handoff_restores_pareto_vs_self_relaxation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16700`
  - **Lean verification receipt**: `see discharging node(s) `DER-16700``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16700`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16700`. Retrieve `DER-16700` for its exact statement, terms, and evidence.

---

### `OWE-4100` · minimum_slack_pareto_policy_relaxation_vs_over_permissive_grant: Formalizes Minimum-Cost (ℓ¹ …

- **Code**: `INTAKE-4100` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16701` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16701. Recovered claim (low value): minimum_slack_pareto_policy_relaxation_vs_over_permissive_grant: Formalizes Minimum-Cost (ℓ¹ Minimum-Slack) Pareto Policy Relaxation vs. Over-Permissive Budget Grants: 1. (ℓ¹ Policy-Slack Lower Bound Across All Pareto-Restoring Relaxations Over ℤ): Starting from initial budget b_0 = 2 with query dem Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1754. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.minimum_slack_pareto_policy_relaxation_vs_over_permissive_grant) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16701` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16701` (`DER-16701` (`Reasoning.StreamingRecovery`: `minimum_slack_pareto_policy_relaxation_vs_over_permissive_grant`)). Retrieve `DER-16701` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16701. Recovered claim (low value): minimum_slack_pareto_policy_relaxation_vs_over_permissive_grant: Formalizes Minimum-Cost (ℓ¹ Minimum-Slack) Pareto Policy Relaxation vs. Over-Permissive Budget Grants: 1. (ℓ¹ Policy-Slack Lower Bound Across All Pareto-Restoring Relaxations Over ℤ): Starting from initial budget b_0 = 2 with query dem Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1754. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.minimum_slack_pareto_policy_relaxation_vs_over_permissive_grant) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16701`
  - **Lean verification receipt**: `see discharging node(s) `DER-16701``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16701`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16701`. Retrieve `DER-16701` for its exact statement, terms, and evidence.

---

### `OWE-4101` · asymmetric_weighted_policy_relaxation_tie_breaking_vs_unweighted_slack: Formalizes Asymmetric …

- **Code**: `INTAKE-4101` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16702` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16702. Recovered claim (low value): asymmetric_weighted_policy_relaxation_tie_breaking_vs_unweighted_slack: Formalizes Asymmetric Risk-Weighted (ℓ¹_w) Policy-Relaxation Trade-Offs on Equal-Unweighted-Slack Ties: 1. (Equal Unweighted ℓ¹ Slack vs. Strict Weighted ℓ¹_w Separation Over ℤ): For any positive integer relaxation step d > 0 an Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1797. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.asymmetric_weighted_policy_relaxation_tie_breaking_vs_unweighted_slack) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16702` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16702` (`DER-16702` (`Reasoning.StreamingRecovery`: `asymmetric_weighted_policy_relaxation_tie_breaking_vs_unweighted_slack`)). Retrieve `DER-16702` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16702. Recovered claim (low value): asymmetric_weighted_policy_relaxation_tie_breaking_vs_unweighted_slack: Formalizes Asymmetric Risk-Weighted (ℓ¹_w) Policy-Relaxation Trade-Offs on Equal-Unweighted-Slack Ties: 1. (Equal Unweighted ℓ¹ Slack vs. Strict Weighted ℓ¹_w Separation Over ℤ): For any positive integer relaxation step d > 0 an Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1797. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.asymmetric_weighted_policy_relaxation_tie_breaking_vs_unweighted_slack) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16702`
  - **Lean verification receipt**: `see discharging node(s) `DER-16702``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16702`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16702`. Retrieve `DER-16702` for its exact statement, terms, and evidence.

---

### `OWE-4102` · cumulative_policy_ratchet_drift_vs_lease_revocation: Multi-step cumulative policy-relaxation drift …

- **Code**: `INTAKE-4102` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16703` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16703. Recovered claim (low value): cumulative_policy_ratchet_drift_vs_lease_revocation: Multi-step cumulative policy-relaxation drift (ratchet effect) vs. scoped lease revocation: 1. For any baseline coordinate p0 : Int and three sequential unrevoked relaxations d1, d2, d3 : Int, the 3-step cumulative policy state ((p0 + d1) + d2 + d Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1846. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.cumulative_policy_ratchet_drift_vs_lease_revocation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16703` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16703` (`DER-16703` (`Reasoning.StreamingRecovery`: `cumulative_policy_ratchet_drift_vs_lease_revocation`)). Retrieve `DER-16703` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16703. Recovered claim (low value): cumulative_policy_ratchet_drift_vs_lease_revocation: Multi-step cumulative policy-relaxation drift (ratchet effect) vs. scoped lease revocation: 1. For any baseline coordinate p0 : Int and three sequential unrevoked relaxations d1, d2, d3 : Int, the 3-step cumulative policy state ((p0 + d1) + d2 + d Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1846. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.cumulative_policy_ratchet_drift_vs_lease_revocation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16703`
  - **Lean verification receipt**: `see discharging node(s) `DER-16703``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16703`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16703`. Retrieve `DER-16703` for its exact statement, terms, and evidence.

---

### `OWE-4103` · concurrent_lease_overlap_horizon_breach_vs_overlap_accounting: Concurrent overlapping incident leases vs

- **Code**: `INTAKE-4103` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16704` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16704. Recovered claim (low value): concurrent_lease_overlap_horizon_breach_vs_overlap_accounting: Concurrent overlapping incident leases vs. lease-overlap accounting: 1. For any two lease intervals [s1, e1) and [s2, e2) with s1 ≤ s2 < e1 and s2 < e2, the arrival tick t = s2 lies in both active intervals (s1 ≤ s2 ∧ s2 < e1 ∧ s2 ≤ s2 ∧ Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1899. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.concurrent_lease_overlap_horizon_breach_vs_overlap_accounting) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16704` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16704` (`DER-16704` (`Reasoning.StreamingRecovery`: `concurrent_lease_overlap_horizon_breach_vs_overlap_accounting`)). Retrieve `DER-16704` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16704. Recovered claim (low value): concurrent_lease_overlap_horizon_breach_vs_overlap_accounting: Concurrent overlapping incident leases vs. lease-overlap accounting: 1. For any two lease intervals [s1, e1) and [s2, e2) with s1 ≤ s2 < e1 and s2 < e2, the arrival tick t = s2 lies in both active intervals (s1 ≤ s2 ∧ s2 < e1 ∧ s2 ≤ s2 ∧ Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1899. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.concurrent_lease_overlap_horizon_breach_vs_overlap_accounting) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16704`
  - **Lean verification receipt**: `see discharging node(s) `DER-16704``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16704`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16704`. Retrieve `DER-16704` for its exact statement, terms, and evidence.

---

### `OWE-4104` · non_preemptible_simultaneous_budget_split_vs_priority_queueing: Non-preemptible simultaneous incidents …

- **Code**: `INTAKE-4104` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16705` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16705. Recovered claim (low value): non_preemptible_simultaneous_budget_split_vs_priority_queueing: Non-preemptible simultaneous incidents under fractional budget-splitting vs. priority queueing: 1. For any simultaneous weighted allocations c1, c2, c3 : Int and minimum Pareto floors f1, f2, f3 : Int under horizon ceiling tau_hor : Int Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1957. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.non_preemptible_simultaneous_budget_split_vs_priority_queueing) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16705` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16705` (`DER-16705` (`Reasoning.StreamingRecovery`: `non_preemptible_simultaneous_budget_split_vs_priority_queueing`)). Retrieve `DER-16705` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16705. Recovered claim (low value): non_preemptible_simultaneous_budget_split_vs_priority_queueing: Non-preemptible simultaneous incidents under fractional budget-splitting vs. priority queueing: 1. For any simultaneous weighted allocations c1, c2, c3 : Int and minimum Pareto floors f1, f2, f3 : Int under horizon ceiling tau_hor : Int Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L1957. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.non_preemptible_simultaneous_budget_split_vs_priority_queueing) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16705`
  - **Lean verification receipt**: `see discharging node(s) `DER-16705``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16705`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16705`. Retrieve `DER-16705` for its exact statement, terms, and evidence.

---

### `OWE-4105` · deadline_constrained_priority_queue_static_inversion_vs_edf: Deadline-constrained priority queueing under …

- **Code**: `INTAKE-4105` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16706` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16706. Recovered claim (low value): deadline_constrained_priority_queue_static_inversion_vs_edf: Deadline-constrained priority queueing under simultaneous bursts (static priority vs. EDF): 1. Jackson EDF exchange / inversion law: for any simultaneous arrival tick s0 : Int and two unit-duration tasks with urgent deadline d_urg and lax Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2012. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.deadline_constrained_priority_queue_static_inversion_vs_edf) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-130` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-130.*
  - `DER-16706` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16706` (`DER-16706` (`Reasoning.StreamingRecovery`: `deadline_constrained_priority_queue_static_inversion_vs_edf`)). Retrieve `DER-16706` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16706. Recovered claim (low value): deadline_constrained_priority_queue_static_inversion_vs_edf: Deadline-constrained priority queueing under simultaneous bursts (static priority vs. EDF): 1. Jackson EDF exchange / inversion law: for any simultaneous arrival tick s0 : Int and two unit-duration tasks with urgent deadline d_urg and lax Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2012. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.deadline_constrained_priority_queue_static_inversion_vs_edf) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16706`
  - **Lean verification receipt**: `see discharging node(s) `DER-16706``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16706`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16706`. Retrieve `DER-16706` for its exact statement, terms, and evidence.

---

### `OWE-4106` · overloaded_deadline_burst_serial_edf_vs_bin_packing_and_escalation: Overloaded SLA deadline bursts: serial …

- **Code**: `INTAKE-4106` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16707` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16707. Recovered claim (low value): overloaded_deadline_burst_serial_edf_vs_bin_packing_and_escalation: Overloaded SLA deadline bursts: serial EDF overload vs. halt-and-escalate vs. selective multi-incident bin-packing: 1. general overloaded deadline law: when two unit-duration non-preemptible incidents arrive simultaneously at tick Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2065. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.overloaded_deadline_burst_serial_edf_vs_bin_packing_and_escalation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16707` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16707` (`DER-16707` (`Reasoning.StreamingRecovery`: `overloaded_deadline_burst_serial_edf_vs_bin_packing_and_escalation`)). Retrieve `DER-16707` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16707. Recovered claim (low value): overloaded_deadline_burst_serial_edf_vs_bin_packing_and_escalation: Overloaded SLA deadline bursts: serial EDF overload vs. halt-and-escalate vs. selective multi-incident bin-packing: 1. general overloaded deadline law: when two unit-duration non-preemptible incidents arrive simultaneously at tick Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2065. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.overloaded_deadline_burst_serial_edf_vs_bin_packing_and_escalation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16707`
  - **Lean verification receipt**: `see discharging node(s) `DER-16707``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16707`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16707`. Retrieve `DER-16707` for its exact statement, terms, and evidence.

---

### `OWE-4107` · variable_duration_burst_and_graceful_degradation_shedding: Multi-tick variable-duration incidents and …

- **Code**: `INTAKE-4107` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16708` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16708. Recovered claim (low value): variable_duration_burst_and_graceful_degradation_shedding: Multi-tick variable-duration incidents and graceful-degradation shedding under denied horizon expansion: 1. general multi-tick variable-duration overlap law: when Incident 1 has duration p1 = 2 and tight SLA deadline D1 = s0 + 2 (so non-pr Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2126. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.variable_duration_burst_and_graceful_degradation_shedding) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16708` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16708` (`DER-16708` (`Reasoning.StreamingRecovery`: `variable_duration_burst_and_graceful_degradation_shedding`)). Retrieve `DER-16708` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16708. Recovered claim (low value): variable_duration_burst_and_graceful_degradation_shedding: Multi-tick variable-duration incidents and graceful-degradation shedding under denied horizon expansion: 1. general multi-tick variable-duration overlap law: when Incident 1 has duration p1 = 2 and tight SLA deadline D1 = s0 + 2 (so non-pr Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2126. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.variable_duration_burst_and_graceful_degradation_shedding) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16708`
  - **Lean verification receipt**: `see discharging node(s) `DER-16708``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16708`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16708`. Retrieve `DER-16708` for its exact statement, terms, and evidence.

---

### `OWE-4108` · watcher_dropout_gram_rank_deficiency_and_critical_blindspot: Watcher-dropout and Gram rank-deficiency …

- **Code**: `INTAKE-4108` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16709` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16709. Recovered claim (low value): watcher_dropout_gram_rank_deficiency_and_critical_blindspot: Watcher-dropout and Gram rank-deficiency audit along task-critical directions: 1. general 4-watcher Gram quadratic form law: for state x = (x1, x2, x3) ∈ ℤ³ and 4-watcher evaluator matrix Q with rows q1 = (1, 1, 0), q2 = (2, 2, 0) = 2·q1 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2234. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.watcher_dropout_gram_rank_deficiency_and_critical_blindspot) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16709` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16709` (`DER-16709` (`Reasoning.StreamingRecovery`: `watcher_dropout_gram_rank_deficiency_and_critical_blindspot`)). Retrieve `DER-16709` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16709. Recovered claim (low value): watcher_dropout_gram_rank_deficiency_and_critical_blindspot: Watcher-dropout and Gram rank-deficiency audit along task-critical directions: 1. general 4-watcher Gram quadratic form law: for state x = (x1, x2, x3) ∈ ℤ³ and 4-watcher evaluator matrix Q with rows q1 = (1, 1, 0), q2 = (2, 2, 0) = 2·q1 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2234. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.watcher_dropout_gram_rank_deficiency_and_critical_blindspot) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16709`
  - **Lean verification receipt**: `see discharging node(s) `DER-16709``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16709`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16709`. Retrieve `DER-16709` for its exact statement, terms, and evidence.

---

### `OWE-4109` · multi_evaluator_policy_ranking_cf_vs_neg_mass_order_reversal: [DER-164 ranking_reversal on p*/Q58; general …

- **Code**: `INTAKE-4109` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16710` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16710. Recovered claim (low value): multi_evaluator_policy_ranking_cf_vs_neg_mass_order_reversal: [DER-164 ranking_reversal on p*/Q58; general law form not stated] Multi-evaluator policy ranking under CF(p) vs. N_min(p) metric order reversal: 1. general metric order-reversal misselection law: whenever two m-context behaviors A and Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2287. The reader could not decide whether a node carries it (DER-164). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-164` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-164.*
  - `DER-16710` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16710` (`DER-16710` (`Reasoning.StreamingRecovery`: `multi_evaluator_policy_ranking_cf_vs_neg_mass_order_reversal`)). Retrieve `DER-16710` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16710. Recovered claim (low value): multi_evaluator_policy_ranking_cf_vs_neg_mass_order_reversal: [DER-164 ranking_reversal on p*/Q58; general law form not stated] Multi-evaluator policy ranking under CF(p) vs. N_min(p) metric order reversal: 1. general metric order-reversal misselection law: whenever two m-context behaviors A and Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2287. The reader could not decide whether a node carries it (DER-164). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16710`
  - **Lean verification receipt**: `see discharging node(s) `DER-16710``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16710`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16710`. Retrieve `DER-16710` for its exact statement, terms, and evidence.

---

### `OWE-4110` · rsi_unassisted_self_reflection_vs_tool_assisted_fiber_splitting: RSI unassisted self-reflection invariance vs

- **Code**: `INTAKE-4110` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16711` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16711. Recovered claim (low value): rsi_unassisted_self_reflection_vs_tool_assisted_fiber_splitting: RSI unassisted self-reflection invariance vs. multi-turn tool-assisted fiber splitting: 1. general 4-state fiber-splitting law: for a 4-state carrier X = {x00, x01, x10, x11} with targets f = (0, 4, 8, 12): - Under coarse 1-fiber rep Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2334. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.rsi_unassisted_self_reflection_vs_tool_assisted_fiber_splitting) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16711` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16711` (`DER-16711` (`Reasoning.StreamingRecovery`: `rsi_unassisted_self_reflection_vs_tool_assisted_fiber_splitting`)). Retrieve `DER-16711` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16711. Recovered claim (low value): rsi_unassisted_self_reflection_vs_tool_assisted_fiber_splitting: RSI unassisted self-reflection invariance vs. multi-turn tool-assisted fiber splitting: 1. general 4-state fiber-splitting law: for a 4-state carrier X = {x00, x01, x10, x11} with targets f = (0, 4, 8, 12): - Under coarse 1-fiber rep Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2334. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.rsi_unassisted_self_reflection_vs_tool_assisted_fiber_splitting) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16711`
  - **Lean verification receipt**: `see discharging node(s) `DER-16711``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16711`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16711`. Retrieve `DER-16711` for its exact statement, terms, and evidence.

---

### `OWE-4111` · multi_turn_pairwise_transcript_contextuality_and_reconciliation: Multi-turn pairwise constraint …

- **Code**: `INTAKE-4111` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16712` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16712. Recovered claim (low value): multi_turn_pairwise_transcript_contextuality_and_reconciliation: Multi-turn pairwise constraint contextuality audit before code generation: 1. general pre-generation sheaf interval law (scaled by denominator M = 2): for any 3-turn pairwise specification transcript over binary flags A, B, C ∈ {0, 1 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2387. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.multi_turn_pairwise_transcript_contextuality_and_reconciliation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16712` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16712` (`DER-16712` (`Reasoning.StreamingRecovery`: `multi_turn_pairwise_transcript_contextuality_and_reconciliation`)). Retrieve `DER-16712` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16712. Recovered claim (low value): multi_turn_pairwise_transcript_contextuality_and_reconciliation: Multi-turn pairwise constraint contextuality audit before code generation: 1. general pre-generation sheaf interval law (scaled by denominator M = 2): for any 3-turn pairwise specification transcript over binary flags A, B, C ∈ {0, 1 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2387. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.multi_turn_pairwise_transcript_contextuality_and_reconciliation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16712`
  - **Lean verification receipt**: `see discharging node(s) `DER-16712``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16712`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16712`. Retrieve `DER-16712` for its exact statement, terms, and evidence.

---

### `OWE-4112` · disagreement_preserving_side_channel_council_vs_collapsing_consensus: Multi-agent code-review council: …

- **Code**: `INTAKE-4112` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16713` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16713. Recovered claim (low value): disagreement_preserving_side_channel_council_vs_collapsing_consensus: Multi-agent code-review council: collapsing consensus (S = 1) vs. binary tag (S = 2) vs. disagreement-preserving side-channel schema (S ≥ K = 4): 1. general root-cause pigeonhole law for K > 2: for any K ≥ 3 distinct latent root Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2438. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.disagreement_preserving_side_channel_council_vs_collapsing_consensus) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16713` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16713` (`DER-16713` (`Reasoning.StreamingRecovery`: `disagreement_preserving_side_channel_council_vs_collapsing_consensus`)). Retrieve `DER-16713` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16713. Recovered claim (low value): disagreement_preserving_side_channel_council_vs_collapsing_consensus: Multi-agent code-review council: collapsing consensus (S = 1) vs. binary tag (S = 2) vs. disagreement-preserving side-channel schema (S ≥ K = 4): 1. general root-cause pigeonhole law for K > 2: for any K ≥ 3 distinct latent root Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2438. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.disagreement_preserving_side_channel_council_vs_collapsing_consensus) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16713`
  - **Lean verification receipt**: `see discharging node(s) `DER-16713``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16713`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16713`. Retrieve `DER-16713` for its exact statement, terms, and evidence.

---

### `OWE-4113` · bounded_depth_k_induction_tower_and_carrier_completion: Bounded-depth symbolic execution & k-induction …

- **Code**: `INTAKE-4113` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16714` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16714. Recovered claim (low value): bounded_depth_k_induction_tower_and_carrier_completion: Bounded-depth symbolic execution & k-induction projective tower vs. reachable finite-state carrier: 1. general carrier-completion separation: for any non-negative reachable carrier X_reach = [0, M_reach] with M_reach ≥ 0: - No integer x ∈ ℤ s Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2482. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.bounded_depth_k_induction_tower_and_carrier_completion) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16714` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16714` (`DER-16714` (`Reasoning.StreamingRecovery`: `bounded_depth_k_induction_tower_and_carrier_completion`)). Retrieve `DER-16714` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16714. Recovered claim (low value): bounded_depth_k_induction_tower_and_carrier_completion: Bounded-depth symbolic execution & k-induction projective tower vs. reachable finite-state carrier: 1. general carrier-completion separation: for any non-negative reachable carrier X_reach = [0, M_reach] with M_reach ≥ 0: - No integer x ∈ ℤ s Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2482. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.bounded_depth_k_induction_tower_and_carrier_completion) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16714`
  - **Lean verification receipt**: `see discharging node(s) `DER-16714``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16714`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16714`. Retrieve `DER-16714` for its exact statement, terms, and evidence.

---

### `OWE-4114` · boundary_mixing_and_quorum_masking_interface_schema_audit: Multi-agent interface schema audit: pass-flag …

- **Code**: `INTAKE-4114` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16715` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16715. Recovered claim (low value): boundary_mixing_and_quorum_masking_interface_schema_audit: Multi-agent interface schema audit: pass-flag carrier mixing and k-of-n quorum masking vs. full boundary payload and strict product governance: 1. general carrier-mixing & quorum-inflation laws: - If two composite traces c_good, c_bad map Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2533. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.boundary_mixing_and_quorum_masking_interface_schema_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16715` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16715` (`DER-16715` (`Reasoning.StreamingRecovery`: `boundary_mixing_and_quorum_masking_interface_schema_audit`)). Retrieve `DER-16715` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16715. Recovered claim (low value): boundary_mixing_and_quorum_masking_interface_schema_audit: Multi-agent interface schema audit: pass-flag carrier mixing and k-of-n quorum masking vs. full boundary payload and strict product governance: 1. general carrier-mixing & quorum-inflation laws: - If two composite traces c_good, c_bad map Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2533. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.boundary_mixing_and_quorum_masking_interface_schema_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16715`
  - **Lean verification receipt**: `see discharging node(s) `DER-16715``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16715`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16715`. Retrieve `DER-16715` for its exact statement, terms, and evidence.

---

### `OWE-4115` · cross_role_schema_validation_and_double_count_audit: Cross-role six-role schema validation and …

- **Code**: `INTAKE-4115` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16716` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16716. Recovered claim (low value): cross_role_schema_validation_and_double_count_audit: Cross-role six-role schema validation and shared-observation double-count audit: 1. general cross-role verdict invariance & multiplicity inflation law: - If two role adapters r_a, r_b log the same underlying trace_id with verdict triples (e1_a, Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2591. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.cross_role_schema_validation_and_double_count_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16716` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16716` (`DER-16716` (`Reasoning.StreamingRecovery`: `cross_role_schema_validation_and_double_count_audit`)). Retrieve `DER-16716` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16716. Recovered claim (low value): cross_role_schema_validation_and_double_count_audit: Cross-role six-role schema validation and shared-observation double-count audit: 1. general cross-role verdict invariance & multiplicity inflation law: - If two role adapters r_a, r_b log the same underlying trace_id with verdict triples (e1_a, Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2591. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.cross_role_schema_validation_and_double_count_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16716`
  - **Lean verification receipt**: `see discharging node(s) `DER-16716``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16716`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16716`. Retrieve `DER-16716` for its exact statement, terms, and evidence.

---

### `OWE-4116` · stage_unit_vs_e2e_integration_kernel_and_dashboard_audit: Stage-level unit tests vs

- **Code**: `INTAKE-4116` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16717` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16717. Recovered claim (low value): stage_unit_vs_e2e_integration_kernel_and_dashboard_audit: Stage-level unit tests vs. end-to-end integration oracles under path-kernel composition and 4-tuple dashboard adequacy: 1. general contingency reconstruction & kernel discrepancy laws: - For any 4-cell contingency table (n11, n10, n01, n00) Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2653. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.stage_unit_vs_e2e_integration_kernel_and_dashboard_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16717` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16717` (`DER-16717` (`Reasoning.StreamingRecovery`: `stage_unit_vs_e2e_integration_kernel_and_dashboard_audit`)). Retrieve `DER-16717` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16717. Recovered claim (low value): stage_unit_vs_e2e_integration_kernel_and_dashboard_audit: Stage-level unit tests vs. end-to-end integration oracles under path-kernel composition and 4-tuple dashboard adequacy: 1. general contingency reconstruction & kernel discrepancy laws: - For any 4-cell contingency table (n11, n10, n01, n00) Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2653. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.stage_unit_vs_e2e_integration_kernel_and_dashboard_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16717`
  - **Lean verification receipt**: `see discharging node(s) `DER-16717``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16717`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16717`. Retrieve `DER-16717` for its exact statement, terms, and evidence.

---

### `OWE-4117` · three_party_no_signalling_c3_interval_family_audit: Parameterized three-party no-signalling slice audit …

- **Code**: `INTAKE-4117` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16718` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16718. Recovered claim (low value): three_party_no_signalling_c3_interval_family_audit: Parameterized three-party no-signalling slice audit for c_3 ∈ [228/75, 7]: 1. general 8-context constructive bound & monotone slice laws: - For any scaled 8-context signed extension (S, N, CF) with U = S + N, R = 8 * N, and local packing mass G ≥ Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2712. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.three_party_no_signalling_c3_interval_family_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16718` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16718` (`DER-16718` (`Reasoning.StreamingRecovery`: `three_party_no_signalling_c3_interval_family_audit`)). Retrieve `DER-16718` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16718. Recovered claim (low value): three_party_no_signalling_c3_interval_family_audit: Parameterized three-party no-signalling slice audit for c_3 ∈ [228/75, 7]: 1. general 8-context constructive bound & monotone slice laws: - For any scaled 8-context signed extension (S, N, CF) with U = S + N, R = 8 * N, and local packing mass G ≥ Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2712. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.three_party_no_signalling_c3_interval_family_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16718`
  - **Lean verification receipt**: `see discharging node(s) `DER-16718``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16718`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16718`. Retrieve `DER-16718` for its exact statement, terms, and evidence.

---

### `OWE-4118` · dynamic_boundary_schema_synthesis_under_online_collisions: Automated boundary schema synthesis dynamically …

- **Code**: `INTAKE-4118` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16719` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16719. Recovered claim (low value): dynamic_boundary_schema_synthesis_under_online_collisions: Automated boundary schema synthesis dynamically expanding report feature sets in response to observed online fiber collisions: 1. general XNOR parity 2-feature lower bound & moving-witness collision laws: - On the 4-state carrier X = {s00, Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2761. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.dynamic_boundary_schema_synthesis_under_online_collisions) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16719` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16719` (`DER-16719` (`Reasoning.StreamingRecovery`: `dynamic_boundary_schema_synthesis_under_online_collisions`)). Retrieve `DER-16719` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16719. Recovered claim (low value): dynamic_boundary_schema_synthesis_under_online_collisions: Automated boundary schema synthesis dynamically expanding report feature sets in response to observed online fiber collisions: 1. general XNOR parity 2-feature lower bound & moving-witness collision laws: - On the 4-state carrier X = {s00, Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2761. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.dynamic_boundary_schema_synthesis_under_online_collisions) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16719`
  - **Lean verification receipt**: `see discharging node(s) `DER-16719``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16719`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16719`. Retrieve `DER-16719` for its exact statement, terms, and evidence.

---

### `OWE-4119` · adversarial_prompt_injection_schema_and_side_channel_audit: Autonomous swarm dynamic boundary schema …

- **Code**: `INTAKE-4119` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16720` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16720. Recovered claim (low value): adversarial_prompt_injection_schema_and_side_channel_audit: Autonomous swarm dynamic boundary schema synthesis and side-channel bit allocation under adversarial prompt injection: 1. general spoofed-metadata collision & side-channel bit-underallocation lower bounds: - If an adversarial prompt injec Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2812. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.adversarial_prompt_injection_schema_and_side_channel_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16720` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16720` (`DER-16720` (`Reasoning.StreamingRecovery`: `adversarial_prompt_injection_schema_and_side_channel_audit`)). Retrieve `DER-16720` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16720. Recovered claim (low value): adversarial_prompt_injection_schema_and_side_channel_audit: Autonomous swarm dynamic boundary schema synthesis and side-channel bit allocation under adversarial prompt injection: 1. general spoofed-metadata collision & side-channel bit-underallocation lower bounds: - If an adversarial prompt injec Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2812. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.adversarial_prompt_injection_schema_and_side_channel_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16720`
  - **Lean verification receipt**: `see discharging node(s) `DER-16720``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16720`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16720`. Retrieve `DER-16720` for its exact statement, terms, and evidence.

---

### `OWE-4120` · equal_info_baseline_vs_lggr_migration_and_obligation_audit: Controlled equal-information comparative …

- **Code**: `INTAKE-4120` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16721` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16721. Recovered claim (low value): equal_info_baseline_vs_lggr_migration_and_obligation_audit: Controlled equal-information comparative evaluation against a conventional contract/baseline regression checker across multi-step histories that include representation migrations and deferred obligations: 1. general equal-information base Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2868. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.equal_info_baseline_vs_lggr_migration_and_obligation_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16721` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16721` (`DER-16721` (`Reasoning.StreamingRecovery`: `equal_info_baseline_vs_lggr_migration_and_obligation_audit`)). Retrieve `DER-16721` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16721. Recovered claim (low value): equal_info_baseline_vs_lggr_migration_and_obligation_audit: Controlled equal-information comparative evaluation against a conventional contract/baseline regression checker across multi-step histories that include representation migrations and deferred obligations: 1. general equal-information base Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2868. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.equal_info_baseline_vs_lggr_migration_and_obligation_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16721`
  - **Lean verification receipt**: `see discharging node(s) `DER-16721``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16721`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16721`. Retrieve `DER-16721` for its exact statement, terms, and evidence.

---

### `OWE-4121` · multi_cycle_catalyst_wear_vs_periodic_rejuvenation_schedule: Multi-cycle constructor catalyst wear and …

- **Code**: `INTAKE-4121` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16722` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16722. Recovered claim (low value): multi_cycle_catalyst_wear_vs_periodic_rejuvenation_schedule: Multi-cycle constructor catalyst wear and periodic rejuvenation schedule audit: 1. general uniform-wear ceiling breach vs. bounded rejuvenation laws: - For any integer-scaled wear delta ≥ 1 and global tolerance tau_cat ≥ 0, whenever n * Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2922. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.multi_cycle_catalyst_wear_vs_periodic_rejuvenation_schedule) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16722` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16722` (`DER-16722` (`Reasoning.StreamingRecovery`: `multi_cycle_catalyst_wear_vs_periodic_rejuvenation_schedule`)). Retrieve `DER-16722` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16722. Recovered claim (low value): multi_cycle_catalyst_wear_vs_periodic_rejuvenation_schedule: Multi-cycle constructor catalyst wear and periodic rejuvenation schedule audit: 1. general uniform-wear ceiling breach vs. bounded rejuvenation laws: - For any integer-scaled wear delta ≥ 1 and global tolerance tau_cat ≥ 0, whenever n * Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2922. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.multi_cycle_catalyst_wear_vs_periodic_rejuvenation_schedule) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16722`
  - **Lean verification receipt**: `see discharging node(s) `DER-16722``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16722`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16722`. Retrieve `DER-16722` for its exact statement, terms, and evidence.

---

### `OWE-4122` · dfa_non_resetting_concatenation_vs_explicit_reset_gluing: Non-resetting tool-call DFA concatenation vs

- **Code**: `INTAKE-4122` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16723` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16723. Recovered claim (low value): dfa_non_resetting_concatenation_vs_explicit_reset_gluing: Non-resetting tool-call DFA concatenation vs. explicit reset-token gluing audit: 1. general DFA transition monoid non-resetting concatenation vs. reset-idempotence laws: - If segment map f1 sends initial state q0 = 0 to a non-reset acceptin Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2972. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.dfa_non_resetting_concatenation_vs_explicit_reset_gluing) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16723` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16723` (`DER-16723` (`Reasoning.StreamingRecovery`: `dfa_non_resetting_concatenation_vs_explicit_reset_gluing`)). Retrieve `DER-16723` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16723. Recovered claim (low value): dfa_non_resetting_concatenation_vs_explicit_reset_gluing: Non-resetting tool-call DFA concatenation vs. explicit reset-token gluing audit: 1. general DFA transition monoid non-resetting concatenation vs. reset-idempotence laws: - If segment map f1 sends initial state q0 = 0 to a non-reset acceptin Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L2972. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.dfa_non_resetting_concatenation_vs_explicit_reset_gluing) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16723`
  - **Lean verification receipt**: `see discharging node(s) `DER-16723``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16723`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16723`. Retrieve `DER-16723` for its exact statement, terms, and evidence.

---

### `OWE-4123` · cptp_state_blindspot_vs_operator_residual_and_completion: State-dependent CPTP trace preservation vs

- **Code**: `INTAKE-4123` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16724` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16724. Recovered claim (low value): cptp_state_blindspot_vs_operator_residual_and_completion: State-dependent CPTP trace preservation vs. operator-level residual and Kraus completion audit: 1. general diagonal state-blindspot vs. Kraus completion laws on d = 2: - For incomplete Kraus family E_inc = {K_0} with K_0 = diag(1, 0) and re Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3017. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.cptp_state_blindspot_vs_operator_residual_and_completion) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16724` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16724` (`DER-16724` (`Reasoning.StreamingRecovery`: `cptp_state_blindspot_vs_operator_residual_and_completion`)). Retrieve `DER-16724` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16724. Recovered claim (low value): cptp_state_blindspot_vs_operator_residual_and_completion: State-dependent CPTP trace preservation vs. operator-level residual and Kraus completion audit: 1. general diagonal state-blindspot vs. Kraus completion laws on d = 2: - For incomplete Kraus family E_inc = {K_0} with K_0 = diag(1, 0) and re Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3017. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.cptp_state_blindspot_vs_operator_residual_and_completion) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16724`
  - **Lean verification receipt**: `see discharging node(s) `DER-16724``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16724`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16724`. Retrieve `DER-16724` for its exact statement, terms, and evidence.

---

### `OWE-4124` · mayer_vietoris_disconnected_overlap_and_coboundary_reconciliation: Mayer-Vietoris disconnected interface …

- **Code**: `INTAKE-4124` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16725` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16725. Recovered claim (low value): mayer_vietoris_disconnected_overlap_and_coboundary_reconciliation: Mayer-Vietoris disconnected interface gluing and connecting-coboundary reconciliation audit: 1. general Mayer-Vietoris connecting coboundary gauge-invariance & reconciliation laws: - For any intersection difference values d0, d1 on Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3064. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.mayer_vietoris_disconnected_overlap_and_coboundary_reconciliation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16725` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16725` (`DER-16725` (`Reasoning.StreamingRecovery`: `mayer_vietoris_disconnected_overlap_and_coboundary_reconciliation`)). Retrieve `DER-16725` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16725. Recovered claim (low value): mayer_vietoris_disconnected_overlap_and_coboundary_reconciliation: Mayer-Vietoris disconnected interface gluing and connecting-coboundary reconciliation audit: 1. general Mayer-Vietoris connecting coboundary gauge-invariance & reconciliation laws: - For any intersection difference values d0, d1 on Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3064. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.mayer_vietoris_disconnected_overlap_and_coboundary_reconciliation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16725`
  - **Lean verification receipt**: `see discharging node(s) `DER-16725``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16725`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16725`. Retrieve `DER-16725` for its exact statement, terms, and evidence.

---

### `OWE-4125` · asynchronous_replay_order_prefix_peak_envelope_and_robustness: Asynchronous arrival-order permutation …

- **Code**: `INTAKE-4125` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16726` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16726. Recovered claim (low value): asynchronous_replay_order_prefix_peak_envelope_and_robustness: Asynchronous arrival-order permutation prefix-peak envelope and robustness audit: 1. general commutative endpoint invariance vs. positive-mass prefix envelope laws: - For any 3-step multiset (d1, d2, d3), the endpoint sum d1 + d2 + d3 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3110. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.asynchronous_replay_order_prefix_peak_envelope_and_robustness) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16726` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16726` (`DER-16726` (`Reasoning.StreamingRecovery`: `asynchronous_replay_order_prefix_peak_envelope_and_robustness`)). Retrieve `DER-16726` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16726. Recovered claim (low value): asynchronous_replay_order_prefix_peak_envelope_and_robustness: Asynchronous arrival-order permutation prefix-peak envelope and robustness audit: 1. general commutative endpoint invariance vs. positive-mass prefix envelope laws: - For any 3-step multiset (d1, d2, d3), the endpoint sum d1 + d2 + d3 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3110. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.asynchronous_replay_order_prefix_peak_envelope_and_robustness) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16726`
  - **Lean verification receipt**: `see discharging node(s) `DER-16726``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16726`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16726`. Retrieve `DER-16726` for its exact statement, terms, and evidence.

---

### `OWE-4126` · sliding_window_truncation_vs_horizon_rebalancing_audit: Sliding-window local green vs

- **Code**: `INTAKE-4126` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16727` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16727. Recovered claim (low value): sliding_window_truncation_vs_horizon_rebalancing_audit: Sliding-window local green vs. full-horizon cumulative drift and rebalancing audit: 1. general 3-block disjoint window partition and ceiling law: - For any 6-step drift sequence (d1, d2, d3, d4, d5, d6) and window budget b_w, if d1 + d2 ≤ b_w Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3152. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.sliding_window_truncation_vs_horizon_rebalancing_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16727` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16727` (`DER-16727` (`Reasoning.StreamingRecovery`: `sliding_window_truncation_vs_horizon_rebalancing_audit`)). Retrieve `DER-16727` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16727. Recovered claim (low value): sliding_window_truncation_vs_horizon_rebalancing_audit: Sliding-window local green vs. full-horizon cumulative drift and rebalancing audit: 1. general 3-block disjoint window partition and ceiling law: - For any 6-step drift sequence (d1, d2, d3, d4, d5, d6) and window budget b_w, if d1 + d2 ≤ b_w Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3152. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.sliding_window_truncation_vs_horizon_rebalancing_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16727`
  - **Lean verification receipt**: `see discharging node(s) `DER-16727``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16727`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16727`. Retrieve `DER-16727` for its exact statement, terms, and evidence.

---

### `OWE-4127` · optional_stopping_early_gain_skew_vs_tail_drawdown_cap: Optional-stopping early-gain halting vs

- **Code**: `INTAKE-4127` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16728` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16728. Recovered claim (low value): optional_stopping_early_gain_skew_vs_tail_drawdown_cap: Optional-stopping early-gain halting vs. tail-drawdown conservation audit: 1. general fair-martingale optional-stopping conservation and asymmetric tail-loss law: - For any root x0 and branch states satisfying xu + xd = 2 * x0 and xdu + xdd = Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3200. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.optional_stopping_early_gain_skew_vs_tail_drawdown_cap) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16728` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16728` (`DER-16728` (`Reasoning.StreamingRecovery`: `optional_stopping_early_gain_skew_vs_tail_drawdown_cap`)). Retrieve `DER-16728` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16728. Recovered claim (low value): optional_stopping_early_gain_skew_vs_tail_drawdown_cap: Optional-stopping early-gain halting vs. tail-drawdown conservation audit: 1. general fair-martingale optional-stopping conservation and asymmetric tail-loss law: - For any root x0 and branch states satisfying xu + xd = 2 * x0 and xdu + xdd = Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3200. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.optional_stopping_early_gain_skew_vs_tail_drawdown_cap) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16728`
  - **Lean verification receipt**: `see discharging node(s) `DER-16728``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16728`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16728`. Retrieve `DER-16728` for its exact statement, terms, and evidence.

---

### `OWE-4128` · regge_hinge_deficit_curvature_and_boundary_gauss_bonnet_holonomy: 2D Regge hinge deficit curvature and …

- **Code**: `INTAKE-4128` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16729` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16729. Recovered claim (low value): regge_hinge_deficit_curvature_and_boundary_gauss_bonnet_holonomy: 2D Regge hinge deficit curvature and boundary Gauss-Bonnet holonomy audit: 1. general boundary holonomy reconstruction of interior hinge deficit on a 4-triangle star: - In units scaled by 6 (1 full turn = 6, 1 Euclidean triangle sum Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3247. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.regge_hinge_deficit_curvature_and_boundary_gauss_bonnet_holonomy) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-53` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-53.*
  - `DER-16729` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16729` (`DER-16729` (`Reasoning.StreamingRecovery`: `regge_hinge_deficit_curvature_and_boundary_gauss_bonnet_holonomy`)). Retrieve `DER-16729` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16729. Recovered claim (low value): regge_hinge_deficit_curvature_and_boundary_gauss_bonnet_holonomy: 2D Regge hinge deficit curvature and boundary Gauss-Bonnet holonomy audit: 1. general boundary holonomy reconstruction of interior hinge deficit on a 4-triangle star: - In units scaled by 6 (1 full turn = 6, 1 Euclidean triangle sum Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3247. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.regge_hinge_deficit_curvature_and_boundary_gauss_bonnet_holonomy) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16729`
  - **Lean verification receipt**: `see discharging node(s) `DER-16729``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16729`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16729`. Retrieve `DER-16729` for its exact statement, terms, and evidence.

---

### `OWE-4129` · coalitional_shapley_attribution_under_synergistic_fault_masking: Coalitional Shapley attribution under …

- **Code**: `INTAKE-4129` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16730` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16730. Recovered claim (low value): coalitional_shapley_attribution_under_synergistic_fault_masking: Coalitional Shapley attribution under synergistic and leave-one-out fault masking audit: 1. general interaction-synergy decomposition and zero-singleton-marginal law: - For any 2-player coalition values (v0, v1, v2, v12) with interac Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3297. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.coalitional_shapley_attribution_under_synergistic_fault_masking) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16730` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16730` (`DER-16730` (`Reasoning.StreamingRecovery`: `coalitional_shapley_attribution_under_synergistic_fault_masking`)). Retrieve `DER-16730` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16730. Recovered claim (low value): coalitional_shapley_attribution_under_synergistic_fault_masking: Coalitional Shapley attribution under synergistic and leave-one-out fault masking audit: 1. general interaction-synergy decomposition and zero-singleton-marginal law: - For any 2-player coalition values (v0, v1, v2, v12) with interac Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3297. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.coalitional_shapley_attribution_under_synergistic_fault_masking) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16730`
  - **Lean verification receipt**: `see discharging node(s) `DER-16730``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16730`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16730`. Retrieve `DER-16730` for its exact statement, terms, and evidence.

---

### `OWE-4130` · pullback_square_mediator_uniqueness_and_interface_factorization_audit: Pullback square mediator uniqueness …

- **Code**: `INTAKE-4130` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16731` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16731. Recovered claim (low value): pullback_square_mediator_uniqueness_and_interface_factorization_audit: Pullback square mediator uniqueness and ambiguous interface factorization audit: 1. general pullback cone mediator uniqueness vs. non-injective interface fiber multiplicity: - For any cone pA : W → A, pB : W → B and candidate m Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3348. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.pullback_square_mediator_uniqueness_and_interface_factorization_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16731` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16731` (`DER-16731` (`Reasoning.StreamingRecovery`: `pullback_square_mediator_uniqueness_and_interface_factorization_audit`)). Retrieve `DER-16731` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16731. Recovered claim (low value): pullback_square_mediator_uniqueness_and_interface_factorization_audit: Pullback square mediator uniqueness and ambiguous interface factorization audit: 1. general pullback cone mediator uniqueness vs. non-injective interface fiber multiplicity: - For any cone pA : W → A, pB : W → B and candidate m Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3348. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.pullback_square_mediator_uniqueness_and_interface_factorization_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16731`
  - **Lean verification receipt**: `see discharging node(s) `DER-16731``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16731`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16731`. Retrieve `DER-16731` for its exact statement, terms, and evidence.

---

### `OWE-4131` · multi_loop_two_complex_cup_product_and_hodge_harmonic_kernel_audit: Multi-loop 2-complex 2-cochain …

- **Code**: `INTAKE-4131` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16732` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16732. Recovered claim (low value): multi_loop_two_complex_cup_product_and_hodge_harmonic_kernel_audit: Multi-loop 2-complex 2-cochain cup-product and discrete Hodge-Laplacian harmonic kernel audit: 1. Multi-loop Hodge orthogonality and zero right-factor cup annihilation: - On K = T_filled ⊔ T_unfilled, any exact gradient g = (g0, g1, Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3401. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.multi_loop_two_complex_cup_product_and_hodge_harmonic_kernel_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16732` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16732` (`DER-16732` (`Reasoning.StreamingRecovery`: `multi_loop_two_complex_cup_product_and_hodge_harmonic_kernel_audit`)). Retrieve `DER-16732` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16732. Recovered claim (low value): multi_loop_two_complex_cup_product_and_hodge_harmonic_kernel_audit: Multi-loop 2-complex 2-cochain cup-product and discrete Hodge-Laplacian harmonic kernel audit: 1. Multi-loop Hodge orthogonality and zero right-factor cup annihilation: - On K = T_filled ⊔ T_unfilled, any exact gradient g = (g0, g1, Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3401. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.multi_loop_two_complex_cup_product_and_hodge_harmonic_kernel_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16732`
  - **Lean verification receipt**: `see discharging node(s) `DER-16732``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16732`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16732`. Retrieve `DER-16732` for its exact statement, terms, and evidence.

---

### `OWE-4132` · figure_eight_wedge_junction_gauge_shift_and_mayer_vietoris_hodge_audit: Figure-eight wedge complex …

- **Code**: `INTAKE-4132` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16733` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16733. Recovered claim (low value): figure_eight_wedge_junction_gauge_shift_and_mayer_vietoris_hodge_audit: Figure-eight wedge complex junction gauge propagation and Mayer-Vietoris Hodge audit: 1. Simultaneous junction gauge shift propagation and degree-4 vertex divergence identity: - On K = T_filled ∨_{v0} T_unfilled with shared junc Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3456. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.figure_eight_wedge_junction_gauge_shift_and_mayer_vietoris_hodge_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16733` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16733` (`DER-16733` (`Reasoning.StreamingRecovery`: `figure_eight_wedge_junction_gauge_shift_and_mayer_vietoris_hodge_audit`)). Retrieve `DER-16733` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16733. Recovered claim (low value): figure_eight_wedge_junction_gauge_shift_and_mayer_vietoris_hodge_audit: Figure-eight wedge complex junction gauge propagation and Mayer-Vietoris Hodge audit: 1. Simultaneous junction gauge shift propagation and degree-4 vertex divergence identity: - On K = T_filled ∨_{v0} T_unfilled with shared junc Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3456. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.figure_eight_wedge_junction_gauge_shift_and_mayer_vietoris_hodge_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16733`
  - **Lean verification receipt**: `see discharging node(s) `DER-16733``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16733`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16733`. Retrieve `DER-16733` for its exact statement, terms, and evidence.

---

### `OWE-4133` · shared_chord_bicyclic_diamond_hodge_and_mayer_vietoris_audit: Shared-chord bicyclic diamond Hodge …

- **Code**: `INTAKE-4133` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16734` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16734. Recovered claim (low value): shared_chord_bicyclic_diamond_hodge_and_mayer_vietoris_audit: Shared-chord bicyclic diamond Hodge decomposition and Mayer-Vietoris coupling audit: 1. Shared-chord perturbation coupling and outer-diamond boundary invariance: - On K = T_filled ∪_{e01} T_unfilled with shared chord e0 = (v0, v1), pertur Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3511. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.shared_chord_bicyclic_diamond_hodge_and_mayer_vietoris_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16734` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16734` (`DER-16734` (`Reasoning.StreamingRecovery`: `shared_chord_bicyclic_diamond_hodge_and_mayer_vietoris_audit`)). Retrieve `DER-16734` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16734. Recovered claim (low value): shared_chord_bicyclic_diamond_hodge_and_mayer_vietoris_audit: Shared-chord bicyclic diamond Hodge decomposition and Mayer-Vietoris coupling audit: 1. Shared-chord perturbation coupling and outer-diamond boundary invariance: - On K = T_filled ∪_{e01} T_unfilled with shared chord e0 = (v0, v1), pertur Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3511. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.shared_chord_bicyclic_diamond_hodge_and_mayer_vietoris_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16734`
  - **Lean verification receipt**: `see discharging node(s) `DER-16734``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16734`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16734`. Retrieve `DER-16734` for its exact statement, terms, and evidence.

---

### `OWE-4134` · concurrent_code_swarm_symmetry_broken_directive_vs_bilateral_oscillation: Concurrent code-engineering …

- **Code**: `INTAKE-4134` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16735` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16735. Recovered claim (low value): concurrent_code_swarm_symmetry_broken_directive_vs_bilateral_oscillation: Concurrent code-engineering swarm bilateral wave oscillation vs. symmetry-broken role directive: 1. Bilateral simultaneous schema swap oscillation vs. priority-anchored role projection: - If upstream module U has schema state Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3563. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.concurrent_code_swarm_symmetry_broken_directive_vs_bilateral_oscillation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16735` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16735` (`DER-16735` (`Reasoning.StreamingRecovery`: `concurrent_code_swarm_symmetry_broken_directive_vs_bilateral_oscillation`)). Retrieve `DER-16735` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16735. Recovered claim (low value): concurrent_code_swarm_symmetry_broken_directive_vs_bilateral_oscillation: Concurrent code-engineering swarm bilateral wave oscillation vs. symmetry-broken role directive: 1. Bilateral simultaneous schema swap oscillation vs. priority-anchored role projection: - If upstream module U has schema state Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3563. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.concurrent_code_swarm_symmetry_broken_directive_vs_bilateral_oscillation) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16735`
  - **Lean verification receipt**: `see discharging node(s) `DER-16735``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16735`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16735`. Retrieve `DER-16735` for its exact statement, terms, and evidence.

---

### `OWE-4135` · diamond_codebase_pullback_mediator_contract_synthesis_audit: Diamond-dependency codebase (A -> B, A -> C, …

- **Code**: `INTAKE-4135` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16736` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16736. Recovered claim (low value): diamond_codebase_pullback_mediator_contract_synthesis_audit: Diamond-dependency codebase (A -> B, A -> C, B, C -> D) pullback-mediator contract synthesis audit: 1. Symbolic diamond pullback-mediator commutativity and conservation identity: - If middle-tier worktree branches B (tax) and C (fee) proje Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3615. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.diamond_codebase_pullback_mediator_contract_synthesis_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16736` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16736` (`DER-16736` (`Reasoning.StreamingRecovery`: `diamond_codebase_pullback_mediator_contract_synthesis_audit`)). Retrieve `DER-16736` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16736. Recovered claim (low value): diamond_codebase_pullback_mediator_contract_synthesis_audit: Diamond-dependency codebase (A -> B, A -> C, B, C -> D) pullback-mediator contract synthesis audit: 1. Symbolic diamond pullback-mediator commutativity and conservation identity: - If middle-tier worktree branches B (tax) and C (fee) proje Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3615. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.diamond_codebase_pullback_mediator_contract_synthesis_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16736`
  - **Lean verification receipt**: `see discharging node(s) `DER-16736``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16736`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16736`. Retrieve `DER-16736` for its exact statement, terms, and evidence.

---

### `OWE-4136` · iterative_codebase_feature_evolution_catalyst_debt_and_rejuvenation_audit: Multi-round iterative codebase …

- **Code**: `INTAKE-4136` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16737` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16737. Recovered claim (low value): iterative_codebase_feature_evolution_catalyst_debt_and_rejuvenation_audit: Multi-round iterative codebase feature-evolution catalyst technical-debt drift and scheduled rejuvenation audit: 1. Symbolic constructor-catalyst technical-debt telescoping and rejuvenation ceiling identity: - For any initial Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3675. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.iterative_codebase_feature_evolution_catalyst_debt_and_rejuvenation_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16737` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16737` (`DER-16737` (`Reasoning.StreamingRecovery`: `iterative_codebase_feature_evolution_catalyst_debt_and_rejuvenation_audit`)). Retrieve `DER-16737` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16737. Recovered claim (low value): iterative_codebase_feature_evolution_catalyst_debt_and_rejuvenation_audit: Multi-round iterative codebase feature-evolution catalyst technical-debt drift and scheduled rejuvenation audit: 1. Symbolic constructor-catalyst technical-debt telescoping and rejuvenation ceiling identity: - For any initial Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3675. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.iterative_codebase_feature_evolution_catalyst_debt_and_rejuvenation_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16737`
  - **Lean verification receipt**: `see discharging node(s) `DER-16737``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16737`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16737`. Retrieve `DER-16737` for its exact statement, terms, and evidence.

---

### `OWE-4137` · stateful_codebase_transaction_dfa_reset_gluing_audit: Stateful transaction/session codebase DFA …

- **Code**: `INTAKE-4137` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16738` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16738. Recovered claim (low value): stateful_codebase_transaction_dfa_reset_gluing_audit: Stateful transaction/session codebase DFA non-resetting concatenation vs. explicit reset-token gluing audit: 1. Symbolic 4-state transaction/lock DFA (`0 = q0_idle`, `1 = q1_lock`, `2 = q2_done`, `3 = q3_err`) transition and reset-idempotence ide Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3737. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.stateful_codebase_transaction_dfa_reset_gluing_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16738` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16738` (`DER-16738` (`Reasoning.StreamingRecovery`: `stateful_codebase_transaction_dfa_reset_gluing_audit`)). Retrieve `DER-16738` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16738. Recovered claim (low value): stateful_codebase_transaction_dfa_reset_gluing_audit: Stateful transaction/session codebase DFA non-resetting concatenation vs. explicit reset-token gluing audit: 1. Symbolic 4-state transaction/lock DFA (`0 = q0_idle`, `1 = q1_lock`, `2 = q2_done`, `3 = q3_err`) transition and reset-idempotence ide Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3737. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.stateful_codebase_transaction_dfa_reset_gluing_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16738`
  - **Lean verification receipt**: `see discharging node(s) `DER-16738``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16738`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16738`. Retrieve `DER-16738` for its exact statement, terms, and evidence.

---

### `OWE-4138` · async_codebase_replay_order_prefix_envelope_and_barrier_gluing_audit: Asynchronous event-driven codebase …

- **Code**: `INTAKE-4138` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16739` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16739. Recovered claim (low value): async_codebase_replay_order_prefix_envelope_and_barrier_gluing_audit: Asynchronous event-driven codebase replay-order prefix-envelope drawdown vs. deterministic causal-ordering barrier and pre-netted escrow gluing audit: 1. Symbolic commutative endpoint invariance vs. positive-first prefix excursion Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3794. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.async_codebase_replay_order_prefix_envelope_and_barrier_gluing_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16739` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16739` (`DER-16739` (`Reasoning.StreamingRecovery`: `async_codebase_replay_order_prefix_envelope_and_barrier_gluing_audit`)). Retrieve `DER-16739` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16739. Recovered claim (low value): async_codebase_replay_order_prefix_envelope_and_barrier_gluing_audit: Asynchronous event-driven codebase replay-order prefix-envelope drawdown vs. deterministic causal-ordering barrier and pre-netted escrow gluing audit: 1. Symbolic commutative endpoint invariance vs. positive-first prefix excursion Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3794. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.async_codebase_replay_order_prefix_envelope_and_barrier_gluing_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16739`
  - **Lean verification receipt**: `see discharging node(s) `DER-16739``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16739`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16739`. Retrieve `DER-16739` for its exact statement, terms, and evidence.

---

### `OWE-4139` · coalitional_codebase_synergistic_fault_masking_and_shapley_audit: Synergistic fault masking and …

- **Code**: `INTAKE-4139` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16740` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16740. Recovered claim (low value): coalitional_codebase_synergistic_fault_masking_and_shapley_audit: Synergistic fault masking and coalitional Shapley attribution in a 3-module codebase (`pricing_coalition`, `tax_coalition`, `settlement_coalition`): 1. Symbolic leave-one-out masking vs. 2-times-scaled Shapley efficiency and dummy-pla Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3867. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.coalitional_codebase_synergistic_fault_masking_and_shapley_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16740` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16740` (`DER-16740` (`Reasoning.StreamingRecovery`: `coalitional_codebase_synergistic_fault_masking_and_shapley_audit`)). Retrieve `DER-16740` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16740. Recovered claim (low value): coalitional_codebase_synergistic_fault_masking_and_shapley_audit: Synergistic fault masking and coalitional Shapley attribution in a 3-module codebase (`pricing_coalition`, `tax_coalition`, `settlement_coalition`): 1. Symbolic leave-one-out masking vs. 2-times-scaled Shapley efficiency and dummy-pla Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3867. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.coalitional_codebase_synergistic_fault_masking_and_shapley_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16740`
  - **Lean verification receipt**: `see discharging node(s) `DER-16740``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16740`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16740`. Retrieve `DER-16740` for its exact statement, terms, and evidence.

---

### `OWE-4140` · mayer_vietoris_codebase_disconnected_overlap_and_coboundary_audit: Mayer-Vietoris disconnected overlap …

- **Code**: `INTAKE-4140` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16741` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16741. Recovered claim (low value): mayer_vietoris_codebase_disconnected_overlap_and_coboundary_audit: Mayer-Vietoris disconnected overlap coboundary reconciliation in a 3-module codebase (`pricing_mv`, `tax_mv`, `settlement_mv`): 1. Symbolic disconnected overlap coboundary spread and bilateral reconciliation identity: - On a two-subs Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3934. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.mayer_vietoris_codebase_disconnected_overlap_and_coboundary_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16741` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16741` (`DER-16741` (`Reasoning.StreamingRecovery`: `mayer_vietoris_codebase_disconnected_overlap_and_coboundary_audit`)). Retrieve `DER-16741` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16741. Recovered claim (low value): mayer_vietoris_codebase_disconnected_overlap_and_coboundary_audit: Mayer-Vietoris disconnected overlap coboundary reconciliation in a 3-module codebase (`pricing_mv`, `tax_mv`, `settlement_mv`): 1. Symbolic disconnected overlap coboundary spread and bilateral reconciliation identity: - On a two-subs Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3934. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.mayer_vietoris_codebase_disconnected_overlap_and_coboundary_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16741`
  - **Lean verification receipt**: `see discharging node(s) `DER-16741``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16741`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16741`. Retrieve `DER-16741` for its exact statement, terms, and evidence.

---

### `OWE-4141` · windowed_drift_codebase_horizon_truncation_and_rebalancing_audit: Sliding-window horizon truncation vs

- **Code**: `INTAKE-4141` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16742` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16742. Recovered claim (low value): windowed_drift_codebase_horizon_truncation_and_rebalancing_audit: Sliding-window horizon truncation vs. periodic ledger rebalancing in a 3-module codebase (`pricing_win`, `tax_win`, `settlement_win`): 1. Symbolic block-partition cumulative drift vs. intra-window zero-sum rebalancing law: - Across 3 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3992. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.windowed_drift_codebase_horizon_truncation_and_rebalancing_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16742` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16742` (`DER-16742` (`Reasoning.StreamingRecovery`: `windowed_drift_codebase_horizon_truncation_and_rebalancing_audit`)). Retrieve `DER-16742` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16742. Recovered claim (low value): windowed_drift_codebase_horizon_truncation_and_rebalancing_audit: Sliding-window horizon truncation vs. periodic ledger rebalancing in a 3-module codebase (`pricing_win`, `tax_win`, `settlement_win`): 1. Symbolic block-partition cumulative drift vs. intra-window zero-sum rebalancing law: - Across 3 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L3992. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.windowed_drift_codebase_horizon_truncation_and_rebalancing_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16742`
  - **Lean verification receipt**: `see discharging node(s) `DER-16742``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16742`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16742`. Retrieve `DER-16742` for its exact statement, terms, and evidence.

---

### `OWE-4142` · optional_stopping_codebase_early_gain_skew_and_drawdown_cap_audit: Martingale optional-stopping early-gain …

- **Code**: `INTAKE-4142` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16743` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16743. Recovered claim (low value): optional_stopping_codebase_early_gain_skew_and_drawdown_cap_audit: Martingale optional-stopping early-gain halting vs. tail-drawdown cap in a 3-module codebase (`pricing_stop`, `tax_stop`, `settlement_stop`): 1. Symbolic 2-step stopped martingale expectation vs. adverse-branch tail-drawdown law: - F Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4049. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.optional_stopping_codebase_early_gain_skew_and_drawdown_cap_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16743` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16743` (`DER-16743` (`Reasoning.StreamingRecovery`: `optional_stopping_codebase_early_gain_skew_and_drawdown_cap_audit`)). Retrieve `DER-16743` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16743. Recovered claim (low value): optional_stopping_codebase_early_gain_skew_and_drawdown_cap_audit: Martingale optional-stopping early-gain halting vs. tail-drawdown cap in a 3-module codebase (`pricing_stop`, `tax_stop`, `settlement_stop`): 1. Symbolic 2-step stopped martingale expectation vs. adverse-branch tail-drawdown law: - F Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4049. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.optional_stopping_codebase_early_gain_skew_and_drawdown_cap_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16743`
  - **Lean verification receipt**: `see discharging node(s) `DER-16743``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16743`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16743`. Retrieve `DER-16743` for its exact statement, terms, and evidence.

---

### `OWE-4143` · cptp_codebase_state_blindspot_and_operator_completion_audit: State-dependent CPTP trace blindspot vs

- **Code**: `INTAKE-4143` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16744` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16744. Recovered claim (low value): cptp_codebase_state_blindspot_and_operator_completion_audit: State-dependent CPTP trace blindspot vs. operator-level completeness in a 3-module codebase (`pricing_channel`, `tax_channel`, `settlement_channel`): 1. Symbolic 3-state diagonal Kraus channel trace-blindspot vs. operator-residual law: - F Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4108. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.cptp_codebase_state_blindspot_and_operator_completion_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16744` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16744` (`DER-16744` (`Reasoning.StreamingRecovery`: `cptp_codebase_state_blindspot_and_operator_completion_audit`)). Retrieve `DER-16744` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16744. Recovered claim (low value): cptp_codebase_state_blindspot_and_operator_completion_audit: State-dependent CPTP trace blindspot vs. operator-level completeness in a 3-module codebase (`pricing_channel`, `tax_channel`, `settlement_channel`): 1. Symbolic 3-state diagonal Kraus channel trace-blindspot vs. operator-residual law: - F Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4108. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.cptp_codebase_state_blindspot_and_operator_completion_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16744`
  - **Lean verification receipt**: `see discharging node(s) `DER-16744``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16744`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16744`. Retrieve `DER-16744` for its exact statement, terms, and evidence.

---

### `OWE-4144` · regge_codebase_hinge_deficit_and_gauss_bonnet_holonomy_audit: Simplicial mesh Regge hinge-deficit …

- **Code**: `INTAKE-4144` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16745` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16745. Recovered claim (low value): regge_codebase_hinge_deficit_and_gauss_bonnet_holonomy_audit: Simplicial mesh Regge hinge-deficit curvature & boundary Gauss-Bonnet holonomy in a 3-module codebase (`pricing_mesh`, `tax_mesh`, `settlement_mesh`): 1. Symbolic 3-triangle star Gauss-Bonnet holonomy vs. interior hinge-deficit law (in `1 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4172. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.regge_codebase_hinge_deficit_and_gauss_bonnet_holonomy_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16745` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16745` (`DER-16745` (`Reasoning.StreamingRecovery`: `regge_codebase_hinge_deficit_and_gauss_bonnet_holonomy_audit`)). Retrieve `DER-16745` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16745. Recovered claim (low value): regge_codebase_hinge_deficit_and_gauss_bonnet_holonomy_audit: Simplicial mesh Regge hinge-deficit curvature & boundary Gauss-Bonnet holonomy in a 3-module codebase (`pricing_mesh`, `tax_mesh`, `settlement_mesh`): 1. Symbolic 3-triangle star Gauss-Bonnet holonomy vs. interior hinge-deficit law (in `1 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4172. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.regge_codebase_hinge_deficit_and_gauss_bonnet_holonomy_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16745`
  - **Lean verification receipt**: `see discharging node(s) `DER-16745``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16745`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16745`. Retrieve `DER-16745` for its exact statement, terms, and evidence.

---

### `OWE-4145` · kinduction_codebase_bounded_unrolling_and_invariant_strengthening_audit: Bounded-depth k-induction …

- **Code**: `INTAKE-4145` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16746` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16746. Recovered claim (low value): kinduction_codebase_bounded_unrolling_and_invariant_strengthening_audit: Bounded-depth k-induction unrolling vs. inductive invariant strengthening in a 3-module codebase (`pricing_ind`, `tax_ind`, `settlement_ind`): 1. Symbolic carrier-completion & bounded-depth k <= 3 escape law: - For any integer Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4233. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.kinduction_codebase_bounded_unrolling_and_invariant_strengthening_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16746` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16746` (`DER-16746` (`Reasoning.StreamingRecovery`: `kinduction_codebase_bounded_unrolling_and_invariant_strengthening_audit`)). Retrieve `DER-16746` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16746. Recovered claim (low value): kinduction_codebase_bounded_unrolling_and_invariant_strengthening_audit: Bounded-depth k-induction unrolling vs. inductive invariant strengthening in a 3-module codebase (`pricing_ind`, `tax_ind`, `settlement_ind`): 1. Symbolic carrier-completion & bounded-depth k <= 3 escape law: - For any integer Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4233. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.kinduction_codebase_bounded_unrolling_and_invariant_strengthening_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16746`
  - **Lean verification receipt**: `see discharging node(s) `DER-16746``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16746`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16746`. Retrieve `DER-16746` for its exact statement, terms, and evidence.

---

### `OWE-4146` · jacobian_codebase_stealth_blindspot_and_observability_audit: Linearized pipeline Jacobian stealth …

- **Code**: `INTAKE-4146` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16747` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16747. Recovered claim (low value): jacobian_codebase_stealth_blindspot_and_observability_audit: Linearized pipeline Jacobian stealth blindspot (im(D) ∩ ker(Q)) vs. full-rank observability in a 3-module codebase (`pricing_jac`, `tax_jac`, `settlement_jac`): 1. general 3-stage linearized handoff Jacobian & observer rank law: For stag Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4298. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.jacobian_codebase_stealth_blindspot_and_observability_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16747` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16747` (`DER-16747` (`Reasoning.StreamingRecovery`: `jacobian_codebase_stealth_blindspot_and_observability_audit`)). Retrieve `DER-16747` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16747. Recovered claim (low value): jacobian_codebase_stealth_blindspot_and_observability_audit: Linearized pipeline Jacobian stealth blindspot (im(D) ∩ ker(Q)) vs. full-rank observability in a 3-module codebase (`pricing_jac`, `tax_jac`, `settlement_jac`): 1. general 3-stage linearized handoff Jacobian & observer rank law: For stag Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4298. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.jacobian_codebase_stealth_blindspot_and_observability_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16747`
  - **Lean verification receipt**: `see discharging node(s) `DER-16747``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16747`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16747`. Retrieve `DER-16747` for its exact statement, terms, and evidence.

---

### `OWE-4147` · boundary_quorum_codebase_mixing_and_quorum_masking_audit: Boundary-mixing and majority quorum-masking vs

- **Code**: `INTAKE-4147` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16748` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16748. Recovered claim (low value): boundary_quorum_codebase_mixing_and_quorum_masking_audit: Boundary-mixing and majority quorum-masking vs. exact fiber payload verification in a 3-module codebase (`pricing_quorum`, `tax_quorum`, `settlement_quorum`): 1. general pass-flag boundary-mixing & 2-of-3 quorum-masking laws: - If two codeb Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4367. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.boundary_quorum_codebase_mixing_and_quorum_masking_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16748` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16748` (`DER-16748` (`Reasoning.StreamingRecovery`: `boundary_quorum_codebase_mixing_and_quorum_masking_audit`)). Retrieve `DER-16748` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16748. Recovered claim (low value): boundary_quorum_codebase_mixing_and_quorum_masking_audit: Boundary-mixing and majority quorum-masking vs. exact fiber payload verification in a 3-module codebase (`pricing_quorum`, `tax_quorum`, `settlement_quorum`): 1. general pass-flag boundary-mixing & 2-of-3 quorum-masking laws: - If two codeb Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4367. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.boundary_quorum_codebase_mixing_and_quorum_masking_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16748`
  - **Lean verification receipt**: `see discharging node(s) `DER-16748``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16748`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16748`. Retrieve `DER-16748` for its exact statement, terms, and evidence.

---

### `OWE-4148` · lease_overlap_codebase_split_brain_and_fencing_token_audit: Concurrent resource lease overlap and …

- **Code**: `INTAKE-4148` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16749` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16749. Recovered claim (low value): lease_overlap_codebase_split_brain_and_fencing_token_audit: Concurrent resource lease overlap and split-brain fencing-token synthesis in a 3-module codebase (`pricing_lease`, `tax_lease`, `settlement_lease`): 1. general lease-window overlap & monotonic fencing-token serialization law: - For any tw Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4430. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.lease_overlap_codebase_split_brain_and_fencing_token_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16749` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16749` (`DER-16749` (`Reasoning.StreamingRecovery`: `lease_overlap_codebase_split_brain_and_fencing_token_audit`)). Retrieve `DER-16749` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16749. Recovered claim (low value): lease_overlap_codebase_split_brain_and_fencing_token_audit: Concurrent resource lease overlap and split-brain fencing-token synthesis in a 3-module codebase (`pricing_lease`, `tax_lease`, `settlement_lease`): 1. general lease-window overlap & monotonic fencing-token serialization law: - For any tw Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4430. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.lease_overlap_codebase_split_brain_and_fencing_token_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16749`
  - **Lean verification receipt**: `see discharging node(s) `DER-16749``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16749`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16749`. Retrieve `DER-16749` for its exact statement, terms, and evidence.

---

### `OWE-4149` · contextual_sheaf_codebase_hollow_triangle_and_reconciliation_audit: Multi-turn pairwise constraint sheaf …

- **Code**: `INTAKE-4149` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16750` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16750. Recovered claim (low value): contextual_sheaf_codebase_hollow_triangle_and_reconciliation_audit: Multi-turn pairwise constraint sheaf contextuality vs. global section reconciliation in a 3-module settlement codebase (`pricing_sheaf`, `tax_sheaf`, `settlement_sheaf`): 1. general hollow-triangle sheaf section squeeze law (scale Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4490. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.contextual_sheaf_codebase_hollow_triangle_and_reconciliation_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16750` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16750` (`DER-16750` (`Reasoning.StreamingRecovery`: `contextual_sheaf_codebase_hollow_triangle_and_reconciliation_audit`)). Retrieve `DER-16750` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16750. Recovered claim (low value): contextual_sheaf_codebase_hollow_triangle_and_reconciliation_audit: Multi-turn pairwise constraint sheaf contextuality vs. global section reconciliation in a 3-module settlement codebase (`pricing_sheaf`, `tax_sheaf`, `settlement_sheaf`): 1. general hollow-triangle sheaf section squeeze law (scale Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4490. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.contextual_sheaf_codebase_hollow_triangle_and_reconciliation_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16750`
  - **Lean verification receipt**: `see discharging node(s) `DER-16750``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16750`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16750`. Retrieve `DER-16750` for its exact statement, terms, and evidence.

---

### `OWE-4150` · watcher_dropout_codebase_gram_rank_deficiency_and_restoration_audit: Watcher-dropout and Gram …

- **Code**: `INTAKE-4150` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16751` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16751. Recovered claim (low value): watcher_dropout_codebase_gram_rank_deficiency_and_restoration_audit: Watcher-dropout and Gram rank-deficiency vs. full-rank critical watcher restoration in concurrent code-engineering swarms: 1. General 3-module watcher-row Gram nullspace vs. full-rank restoration law over ℤ³: - When `pricing_gram` Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4558. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.watcher_dropout_codebase_gram_rank_deficiency_and_restoration_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16751` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16751` (`DER-16751` (`Reasoning.StreamingRecovery`: `watcher_dropout_codebase_gram_rank_deficiency_and_restoration_audit`)). Retrieve `DER-16751` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16751. Recovered claim (low value): watcher_dropout_codebase_gram_rank_deficiency_and_restoration_audit: Watcher-dropout and Gram rank-deficiency vs. full-rank critical watcher restoration in concurrent code-engineering swarms: 1. General 3-module watcher-row Gram nullspace vs. full-rank restoration law over ℤ³: - When `pricing_gram` Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4558. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.watcher_dropout_codebase_gram_rank_deficiency_and_restoration_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16751`
  - **Lean verification receipt**: `see discharging node(s) `DER-16751``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16751`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16751`. Retrieve `DER-16751` for its exact statement, terms, and evidence.

---

### `OWE-4151` · policy_reversal_codebase_cf_vs_neg_mass_ranking_audit: Multi-evaluator policy ranking under CF(p) vs

- **Code**: `INTAKE-4151` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16752` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16752. Recovered claim (low value): policy_reversal_codebase_cf_vs_neg_mass_ranking_audit: Multi-evaluator policy ranking under CF(p) vs. N_min(p) metric order reversal in concurrent code-engineering swarms: 1. General 3-module policy-ranking order-reversal and settlement surcharge law: - Whenever `pricing_policy` emits Policy A with Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4624. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.policy_reversal_codebase_cf_vs_neg_mass_ranking_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16752` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16752` (`DER-16752` (`Reasoning.StreamingRecovery`: `policy_reversal_codebase_cf_vs_neg_mass_ranking_audit`)). Retrieve `DER-16752` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16752. Recovered claim (low value): policy_reversal_codebase_cf_vs_neg_mass_ranking_audit: Multi-evaluator policy ranking under CF(p) vs. N_min(p) metric order reversal in concurrent code-engineering swarms: 1. General 3-module policy-ranking order-reversal and settlement surcharge law: - Whenever `pricing_policy` emits Policy A with Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4624. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.policy_reversal_codebase_cf_vs_neg_mass_ranking_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16752`
  - **Lean verification receipt**: `see discharging node(s) `DER-16752``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16752`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16752`. Retrieve `DER-16752` for its exact statement, terms, and evidence.

---

### `OWE-4152` · minimal_metadata_refinement_eliminates_collision: [DER-153 …

- **Code**: `INTAKE-4152` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16753` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16753. Recovered claim (low value): minimal_metadata_refinement_eliminates_collision: [DER-153 refinement_decoder_transfer/refinement_strictly_helps may cover; product-report form not stated] Given a base report map `p : α → β`, an auxiliary metadata feature map `m : α → γ`, and a protected query `q : α → δ`: 1. If `x` and `y` collide Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L466. The reader could not decide whether a node carries it (DER-153). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16753` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16753` (`DER-16753` (`Reasoning.StreamingRecovery`: `minimal_metadata_refinement_eliminates_collision`)). Retrieve `DER-16753` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16753. Recovered claim (low value): minimal_metadata_refinement_eliminates_collision: [DER-153 refinement_decoder_transfer/refinement_strictly_helps may cover; product-report form not stated] Given a base report map `p : α → β`, an auxiliary metadata feature map `m : α → γ`, and a protected query `q : α → δ`: 1. If `x` and `y` collide Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L466. The reader could not decide whether a node carries it (DER-153). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16753`
  - **Lean verification receipt**: `see discharging node(s) `DER-16753``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16753`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16753`. Retrieve `DER-16753` for its exact statement, terms, and evidence.

---

### `OWE-4153` · fiber_splitting_codebase_unassisted_reflection_and_tool_probe_audit: Tool-assisted fiber splitting vs

- **Code**: `INTAKE-4153` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16754` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16754. Recovered claim (low value): fiber_splitting_codebase_unassisted_reflection_and_tool_probe_audit: Tool-assisted fiber splitting vs. unassisted self-reflection in concurrent code-engineering swarms: 1. General 3-module 4-state diagnostic fiber-splitting and ambiguity surcharge law: - When `pricing_split` emits 4-state carrier `X Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4679. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.fiber_splitting_codebase_unassisted_reflection_and_tool_probe_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16754` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16754` (`DER-16754` (`Reasoning.StreamingRecovery`: `fiber_splitting_codebase_unassisted_reflection_and_tool_probe_audit`)). Retrieve `DER-16754` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16754. Recovered claim (low value): fiber_splitting_codebase_unassisted_reflection_and_tool_probe_audit: Tool-assisted fiber splitting vs. unassisted self-reflection in concurrent code-engineering swarms: 1. General 3-module 4-state diagnostic fiber-splitting and ambiguity surcharge law: - When `pricing_split` emits 4-state carrier `X Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4679. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.fiber_splitting_codebase_unassisted_reflection_and_tool_probe_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16754`
  - **Lean verification receipt**: `see discharging node(s) `DER-16754``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16754`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16754`. Retrieve `DER-16754` for its exact statement, terms, and evidence.

---

### `OWE-4154` · disagreement_council_codebase_collapsing_consensus_and_side_channel_audit: All-assignment pigeonhole …

- **Code**: `INTAKE-4154` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16755` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16755. Recovered claim (low value): disagreement_council_codebase_collapsing_consensus_and_side_channel_audit: All-assignment pigeonhole side-channel capacity lower bound for `K = 3` distinct latent root causes: - under a single scalar consensus tag `s0 s1 s2 : Fin 1`, at least `K - 1 = 2` distinct root causes collide (`s0 = s1 ∧ s1 = Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4739. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.disagreement_council_codebase_collapsing_consensus_and_side_channel_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16755` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16755` (`DER-16755` (`Reasoning.StreamingRecovery`: `disagreement_council_codebase_collapsing_consensus_and_side_channel_audit`)). Retrieve `DER-16755` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16755. Recovered claim (low value): disagreement_council_codebase_collapsing_consensus_and_side_channel_audit: All-assignment pigeonhole side-channel capacity lower bound for `K = 3` distinct latent root causes: - under a single scalar consensus tag `s0 s1 s2 : Fin 1`, at least `K - 1 = 2` distinct root causes collide (`s0 = s1 ∧ s1 = Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4739. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.disagreement_council_codebase_collapsing_consensus_and_side_channel_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16755`
  - **Lean verification receipt**: `see discharging node(s) `DER-16755``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16755`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16755`. Retrieve `DER-16755` for its exact statement, terms, and evidence.

---

### `OWE-4155` · six_role_codebase_schema_validation_and_double_count_deduplication_audit: All-assignment cross-role …

- **Code**: `INTAKE-4155` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16756` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16756. Recovered claim (low value): six_role_codebase_schema_validation_and_double_count_deduplication_audit: All-assignment cross-role verdict-triple preservation and multiplicity-inflation laws: - If two role adapters logging the same `trace_id` preserve the verdict triple `(e1a, e2a, ega) = (e1b, e2b, egb)`, then their pointwise de Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4798. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.six_role_codebase_schema_validation_and_double_count_deduplication_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16756` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16756` (`DER-16756` (`Reasoning.StreamingRecovery`: `six_role_codebase_schema_validation_and_double_count_deduplication_audit`)). Retrieve `DER-16756` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16756. Recovered claim (low value): six_role_codebase_schema_validation_and_double_count_deduplication_audit: All-assignment cross-role verdict-triple preservation and multiplicity-inflation laws: - If two role adapters logging the same `trace_id` preserve the verdict triple `(e1a, e2a, ega) = (e1b, e2b, egb)`, then their pointwise de Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4798. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.six_role_codebase_schema_validation_and_double_count_deduplication_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16756`
  - **Lean verification receipt**: `see discharging node(s) `DER-16756``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16756`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16756`. Retrieve `DER-16756` for its exact statement, terms, and evidence.

---

### `OWE-4156` · path_kernel_codebase_stage_vs_e2e_and_dashboard_adequacy_audit: All-assignment 4-cell contingency …

- **Code**: `INTAKE-4156` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16757` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16757. Recovered claim (low value): path_kernel_codebase_stage_vs_e2e_and_dashboard_adequacy_audit: All-assignment 4-cell contingency reconstruction & kernel discrepancy laws: - For any 4-cell contingency table `(n11, n10, n01, n00)` with `n_tot = n11 + n10 + n01 + n00`, local pass sum `l_sum = n11 + n10`, and global pass sum `g_sum = Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4865. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.path_kernel_codebase_stage_vs_e2e_and_dashboard_adequacy_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16757` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16757` (`DER-16757` (`Reasoning.StreamingRecovery`: `path_kernel_codebase_stage_vs_e2e_and_dashboard_adequacy_audit`)). Retrieve `DER-16757` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16757. Recovered claim (low value): path_kernel_codebase_stage_vs_e2e_and_dashboard_adequacy_audit: All-assignment 4-cell contingency reconstruction & kernel discrepancy laws: - For any 4-cell contingency table `(n11, n10, n01, n00)` with `n_tot = n11 + n10 + n01 + n00`, local pass sum `l_sum = n11 + n10`, and global pass sum `g_sum = Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4865. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.path_kernel_codebase_stage_vs_e2e_and_dashboard_adequacy_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16757`
  - **Lean verification receipt**: `see discharging node(s) `DER-16757``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16757`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16757`. Retrieve `DER-16757` for its exact statement, terms, and evidence.

---

### `OWE-4157` · dynamic_schema_codebase_online_collision_and_refinement_audit: All-assignment XNOR parity 0-feature and …

- **Code**: `INTAKE-4157` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16758` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16758. Recovered claim (low value): dynamic_schema_codebase_online_collision_and_refinement_audit: All-assignment XNOR parity 0-feature and 1-feature collision error lower bounds on the 4-state settlement stream `X = {s00, s01, s10, s11}` with binary regime features `(k1, k2) ∈ {0, 1}^2`, constant distractor `k_noise = 1`, and XNOR ta Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4934. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.dynamic_schema_codebase_online_collision_and_refinement_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16758` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16758` (`DER-16758` (`Reasoning.StreamingRecovery`: `dynamic_schema_codebase_online_collision_and_refinement_audit`)). Retrieve `DER-16758` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16758. Recovered claim (low value): dynamic_schema_codebase_online_collision_and_refinement_audit: All-assignment XNOR parity 0-feature and 1-feature collision error lower bounds on the 4-state settlement stream `X = {s00, s01, s10, s11}` with binary regime features `(k1, k2) ∈ {0, 1}^2`, constant distractor `k_noise = 1`, and XNOR ta Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4934. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.dynamic_schema_codebase_online_collision_and_refinement_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16758`
  - **Lean verification receipt**: `see discharging node(s) `DER-16758``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16758`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16758`. Retrieve `DER-16758` for its exact statement, terms, and evidence.

---

### `OWE-4158` · adversarial_schema_codebase_spoofed_metadata_and_side_channel_audit: All-assignment spoofed-metadata …

- **Code**: `INTAKE-4158` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16759` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16759. Recovered claim (low value): adversarial_schema_codebase_spoofed_metadata_and_side_channel_audit: All-assignment spoofed-metadata collision and side-channel underallocation lower bounds on the 4-state stream `X = {s00, s01, s10, s11}` with `K = 4` injection classes `(benign_exec, prompt_override, tool_hijack, exfil_payload)`, s Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4998. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.adversarial_schema_codebase_spoofed_metadata_and_side_channel_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16759` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16759` (`DER-16759` (`Reasoning.StreamingRecovery`: `adversarial_schema_codebase_spoofed_metadata_and_side_channel_audit`)). Retrieve `DER-16759` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16759. Recovered claim (low value): adversarial_schema_codebase_spoofed_metadata_and_side_channel_audit: All-assignment spoofed-metadata collision and side-channel underallocation lower bounds on the 4-state stream `X = {s00, s01, s10, s11}` with `K = 4` injection classes `(benign_exec, prompt_override, tool_hijack, exfil_payload)`, s Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L4998. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.adversarial_schema_codebase_spoofed_metadata_and_side_channel_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16759`
  - **Lean verification receipt**: `see discharging node(s) `DER-16759``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16759`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16759`. Retrieve `DER-16759` for its exact statement, terms, and evidence.

---

### `OWE-4159` · graceful_shedding_codebase_variable_duration_burst_audit: Multi-tick variable-duration overlap and …

- **Code**: `INTAKE-4159` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16760` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16760. Recovered claim (low value): graceful_shedding_codebase_variable_duration_burst_audit: Multi-tick variable-duration overlap and minimum-criticality shedding law under fixed horizon ceiling `tau_h`: - When Incident 1 has duration `p1 = 2` and deadline `D1 = 2` (occupying ticks `0` and `1` with load `f1`), Incident 2 has duration Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5068. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.graceful_shedding_codebase_variable_duration_burst_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16760` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16760` (`DER-16760` (`Reasoning.StreamingRecovery`: `graceful_shedding_codebase_variable_duration_burst_audit`)). Retrieve `DER-16760` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16760. Recovered claim (low value): graceful_shedding_codebase_variable_duration_burst_audit: Multi-tick variable-duration overlap and minimum-criticality shedding law under fixed horizon ceiling `tau_h`: - When Incident 1 has duration `p1 = 2` and deadline `D1 = 2` (occupying ticks `0` and `1` with load `f1`), Incident 2 has duration Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5068. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.graceful_shedding_codebase_variable_duration_burst_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16760`
  - **Lean verification receipt**: `see discharging node(s) `DER-16760``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16760`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16760`. Retrieve `DER-16760` for its exact statement, terms, and evidence.

---

### `OWE-4160` · obligation_migration_codebase_equal_info_audit: Equal-information false-acceptance and intermediate …

- **Code**: `INTAKE-4160` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16761` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16761. Recovered claim (low value): obligation_migration_codebase_equal_info_audit: Equal-information false-acceptance and intermediate prefix-excursion separation law: - For any 3-step trajectory `0 -> s1 -> s2 -> s3` with local step ceiling `m_step` and prefix/total ceiling `m_total`, even when local step bounds hold (`0 ≤ s1 ≤ m_st Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5145. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.obligation_migration_codebase_equal_info_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16761` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16761` (`DER-16761` (`Reasoning.StreamingRecovery`: `obligation_migration_codebase_equal_info_audit`)). Retrieve `DER-16761` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16761. Recovered claim (low value): obligation_migration_codebase_equal_info_audit: Equal-information false-acceptance and intermediate prefix-excursion separation law: - For any 3-step trajectory `0 -> s1 -> s2 -> s3` with local step ceiling `m_step` and prefix/total ceiling `m_total`, even when local step bounds hold (`0 ≤ s1 ≤ m_st Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5145. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.obligation_migration_codebase_equal_info_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16761`
  - **Lean verification receipt**: `see discharging node(s) `DER-16761``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16761`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16761`. Retrieve `DER-16761` for its exact statement, terms, and evidence.

---

### `OWE-4161` · three_party_c3_codebase_constant_bound_audit: Cross-multiplied three-party `c_3` slice bracket and …

- **Code**: `INTAKE-4161` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16762` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16762. Recovered claim (low value): three_party_c3_codebase_constant_bound_audit: Cross-multiplied three-party `c_3` slice bracket and violation surcharge law: - For every slice step `k` with `0 ≤ k ≤ 4` on the 8-context three-party slice `CF_num(k) = 768 + 36 * k` and `N_num(k) = 384 - 21 * k` (common denominator `3072`), the exact c Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5212. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.three_party_c3_codebase_constant_bound_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16762` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16762` (`DER-16762` (`Reasoning.StreamingRecovery`: `three_party_c3_codebase_constant_bound_audit`)). Retrieve `DER-16762` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16762. Recovered claim (low value): three_party_c3_codebase_constant_bound_audit: Cross-multiplied three-party `c_3` slice bracket and violation surcharge law: - For every slice step `k` with `0 ≤ k ≤ 4` on the 8-context three-party slice `CF_num(k) = 768 + 36 * k` and `N_num(k) = 384 - 21 * k` (common denominator `3072`), the exact c Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5212. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.three_party_c3_codebase_constant_bound_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16762`
  - **Lean verification receipt**: `see discharging node(s) `DER-16762``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16762`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16762`. Retrieve `DER-16762` for its exact statement, terms, and evidence.

---

### `OWE-4162` · multi_loop_hodge_codebase_cup_and_harmonic_kernel_audit: Orthogonal Hodge energy decomposition & …

- **Code**: `INTAKE-4162` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16763` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16763. Recovered claim (low value): multi_loop_hodge_codebase_cup_and_harmonic_kernel_audit: Orthogonal Hodge energy decomposition & cup-product surcharge floor law: - For any non-negative exact, coexact, harmonic, and cup-product defect energies `e_ex ≥ 0`, `e_co ≥ 0`, `e_harm ≥ 0`, `cup_abs ≥ 0` on the 2-loop 2-complex `K = T_filled Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5282. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.multi_loop_hodge_codebase_cup_and_harmonic_kernel_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16763` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16763` (`DER-16763` (`Reasoning.StreamingRecovery`: `multi_loop_hodge_codebase_cup_and_harmonic_kernel_audit`)). Retrieve `DER-16763` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16763. Recovered claim (low value): multi_loop_hodge_codebase_cup_and_harmonic_kernel_audit: Orthogonal Hodge energy decomposition & cup-product surcharge floor law: - For any non-negative exact, coexact, harmonic, and cup-product defect energies `e_ex ≥ 0`, `e_co ≥ 0`, `e_harm ≥ 0`, `cup_abs ≥ 0` on the 2-loop 2-complex `K = T_filled Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5282. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.multi_loop_hodge_codebase_cup_and_harmonic_kernel_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16763`
  - **Lean verification receipt**: `see discharging node(s) `DER-16763``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16763`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16763`. Retrieve `DER-16763` for its exact statement, terms, and evidence.

---

### `OWE-4163` · figure_eight_wedge_codebase_junction_gauge_and_hodge_audit: Junction gauge-shift loop-circulation …

- **Code**: `INTAKE-4163` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16764` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16764. Recovered claim (low value): figure_eight_wedge_codebase_junction_gauge_and_hodge_audit: Junction gauge-shift loop-circulation invariance & surcharge floor law: - On the figure-eight wedge complex `K = T_filled ∨_{v0} T_unfilled` sharing degree-4 junction vertex `v0`, shifting `p0 ↦ p0 + s` shifts incident coboundary edges `(-s Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5346. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.figure_eight_wedge_codebase_junction_gauge_and_hodge_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16764` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16764` (`DER-16764` (`Reasoning.StreamingRecovery`: `figure_eight_wedge_codebase_junction_gauge_and_hodge_audit`)). Retrieve `DER-16764` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16764. Recovered claim (low value): figure_eight_wedge_codebase_junction_gauge_and_hodge_audit: Junction gauge-shift loop-circulation invariance & surcharge floor law: - On the figure-eight wedge complex `K = T_filled ∨_{v0} T_unfilled` sharing degree-4 junction vertex `v0`, shifting `p0 ↦ p0 + s` shifts incident coboundary edges `(-s Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5346. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.figure_eight_wedge_codebase_junction_gauge_and_hodge_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16764`
  - **Lean verification receipt**: `see discharging node(s) `DER-16764``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16764`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16764`. Retrieve `DER-16764` for its exact statement, terms, and evidence.

---

### `OWE-4164` · shared_chord_diamond_codebase_hodge_and_mayer_vietoris_audit: Shared-chord perturbation coupling, …

- **Code**: `INTAKE-4164` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16765` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16765. Recovered claim (low value): shared_chord_diamond_codebase_hodge_and_mayer_vietoris_audit: Shared-chord perturbation coupling, outer-diamond boundary invariance & surcharge floor law: - On the shared-chord bicyclic diamond complex `K = T_filled ∪_{e01} T_unfilled` with shared chord `e0 = (v0, v1)`, perturbing `h0 ↦ h0 + d0` sim Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5412. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.shared_chord_diamond_codebase_hodge_and_mayer_vietoris_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16765` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16765` (`DER-16765` (`Reasoning.StreamingRecovery`: `shared_chord_diamond_codebase_hodge_and_mayer_vietoris_audit`)). Retrieve `DER-16765` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16765. Recovered claim (low value): shared_chord_diamond_codebase_hodge_and_mayer_vietoris_audit: Shared-chord perturbation coupling, outer-diamond boundary invariance & surcharge floor law: - On the shared-chord bicyclic diamond complex `K = T_filled ∪_{e01} T_unfilled` with shared chord `e0 = (v0, v1)`, perturbing `h0 ↦ h0 + d0` sim Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5412. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.shared_chord_diamond_codebase_hodge_and_mayer_vietoris_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16765`
  - **Lean verification receipt**: `see discharging node(s) `DER-16765``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16765`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16765`. Retrieve `DER-16765` for its exact statement, terms, and evidence.

---

### `OWE-4165` · governed_relaxation_codebase_authority_gate_and_minimum_slack_audit: Unauthorized self-relaxation penalty, …

- **Code**: `INTAKE-4165` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16766` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16766. Recovered claim (low value): governed_relaxation_codebase_authority_gate_and_minimum_slack_audit: Unauthorized self-relaxation penalty, excess L1 policy-slack surcharge & payout floor law: - For any initial policy vector `P0 = (p0_1, p0_2)` and Pareto-restoring candidate `P = (p_1, p_2)` with L1 policy slack `slack = |p_1 - p0_ Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5475. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.governed_relaxation_codebase_authority_gate_and_minimum_slack_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16766` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16766` (`DER-16766` (`Reasoning.StreamingRecovery`: `governed_relaxation_codebase_authority_gate_and_minimum_slack_audit`)). Retrieve `DER-16766` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16766. Recovered claim (low value): governed_relaxation_codebase_authority_gate_and_minimum_slack_audit: Unauthorized self-relaxation penalty, excess L1 policy-slack surcharge & payout floor law: - For any initial policy vector `P0 = (p0_1, p0_2)` and Pareto-restoring candidate `P = (p_1, p_2)` with L1 policy slack `slack = |p_1 - p0_ Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5475. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.governed_relaxation_codebase_authority_gate_and_minimum_slack_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16766`
  - **Lean verification receipt**: `see discharging node(s) `DER-16766``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16766`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16766`. Retrieve `DER-16766` for its exact statement, terms, and evidence.

---

### `OWE-4166` · non_abelian_braid_codebase_word_ordering_and_yang_baxter_audit: Non-abelian SL(2, Z) braid representation, …

- **Code**: `INTAKE-4166` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16767` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16767. Recovered claim (low value): non_abelian_braid_codebase_word_ordering_and_yang_baxter_audit: Non-abelian SL(2, Z) braid representation, Yang-Baxter invariance & surcharge floor law: - Under the 3-strand braid generators `σ1 = [[1, 1], [0, 1]]` and `σ2 = [[1, 0], [-1, 1]]`, the Yang-Baxter words `σ1 σ2 σ1` and `σ2 σ1 σ2` both ev Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5538. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.non_abelian_braid_codebase_word_ordering_and_yang_baxter_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16767` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16767` (`DER-16767` (`Reasoning.StreamingRecovery`: `non_abelian_braid_codebase_word_ordering_and_yang_baxter_audit`)). Retrieve `DER-16767` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16767. Recovered claim (low value): non_abelian_braid_codebase_word_ordering_and_yang_baxter_audit: Non-abelian SL(2, Z) braid representation, Yang-Baxter invariance & surcharge floor law: - Under the 3-strand braid generators `σ1 = [[1, 1], [0, 1]]` and `σ2 = [[1, 0], [-1, 1]]`, the Yang-Baxter words `σ1 σ2 σ1` and `σ2 σ1 σ2` both ev Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5538. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.non_abelian_braid_codebase_word_ordering_and_yang_baxter_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16767`
  - **Lean verification receipt**: `see discharging node(s) `DER-16767``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16767`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16767`. Retrieve `DER-16767` for its exact statement, terms, and evidence.

---

### `OWE-4167` · subgradient_pivot_codebase_weight_sensitivity_and_bottleneck_audit: Post-perturbation bottleneck L1 …

- **Code**: `INTAKE-4167` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16768` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16768. Recovered claim (low value): subgradient_pivot_codebase_weight_sensitivity_and_bottleneck_audit: Post-perturbation bottleneck L1 duality, subgradient excess cost & surcharge floor law: - On a 3-edge settlement cycle with cycle holonomy discrepancy `d = 4` and post-perturbation edge weights `w = (5, 4, 2)` (after edge `e_0` shif Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5600. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.subgradient_pivot_codebase_weight_sensitivity_and_bottleneck_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16768` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16768` (`DER-16768` (`Reasoning.StreamingRecovery`: `subgradient_pivot_codebase_weight_sensitivity_and_bottleneck_audit`)). Retrieve `DER-16768` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16768. Recovered claim (low value): subgradient_pivot_codebase_weight_sensitivity_and_bottleneck_audit: Post-perturbation bottleneck L1 duality, subgradient excess cost & surcharge floor law: - On a 3-edge settlement cycle with cycle holonomy discrepancy `d = 4` and post-perturbation edge weights `w = (5, 4, 2)` (after edge `e_0` shif Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5600. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.subgradient_pivot_codebase_weight_sensitivity_and_bottleneck_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16768`
  - **Lean verification receipt**: `see discharging node(s) `DER-16768``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16768`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16768`. Retrieve `DER-16768` for its exact statement, terms, and evidence.

---

### `OWE-4168` · policy_ratchet_codebase_cumulative_drift_and_sunset_revocation_audit: Cumulative policy-ratchet horizon …

- **Code**: `INTAKE-4168` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16769` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16769. Recovered claim (low value): policy_ratchet_codebase_cumulative_drift_and_sunset_revocation_audit: Cumulative policy-ratchet horizon drift vs. sunset lease revocation surcharge floor law: - On a 3-incident settlement policy trajectory starting from baseline policy `P_0 = (2, 3, 0)` with risk weights `w = (2, 3, 4)`, per-inciden Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5667. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.policy_ratchet_codebase_cumulative_drift_and_sunset_revocation_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16769` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16769` (`DER-16769` (`Reasoning.StreamingRecovery`: `policy_ratchet_codebase_cumulative_drift_and_sunset_revocation_audit`)). Retrieve `DER-16769` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16769. Recovered claim (low value): policy_ratchet_codebase_cumulative_drift_and_sunset_revocation_audit: Cumulative policy-ratchet horizon drift vs. sunset lease revocation surcharge floor law: - On a 3-incident settlement policy trajectory starting from baseline policy `P_0 = (2, 3, 0)` with risk weights `w = (2, 3, 4)`, per-inciden Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5667. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.policy_ratchet_codebase_cumulative_drift_and_sunset_revocation_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16769`
  - **Lean verification receipt**: `see discharging node(s) `DER-16769``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16769`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16769`. Retrieve `DER-16769` for its exact statement, terms, and evidence.

---

### `OWE-4169` · skew_repair_codebase_norm_attainment_divergence_audit: Skew coboundary norm-minimizer divergence & `ℓ^1` …

- **Code**: `INTAKE-4169` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16770` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16770. Recovered claim (low value): skew_repair_codebase_norm_attainment_divergence_audit: Skew coboundary norm-minimizer divergence & `ℓ^1` excess surcharge floor law: - On the skew non-diagonal exact subspace `S = {(-α, -2α)}` for cochain `ω = (10, -10)` with skew discrepancy `Δ_skew = 2a - b = 30`, the three norm minimizers `α_∞ = Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5725. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.skew_repair_codebase_norm_attainment_divergence_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16770` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16770` (`DER-16770` (`Reasoning.StreamingRecovery`: `skew_repair_codebase_norm_attainment_divergence_audit`)). Retrieve `DER-16770` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16770. Recovered claim (low value): skew_repair_codebase_norm_attainment_divergence_audit: Skew coboundary norm-minimizer divergence & `ℓ^1` excess surcharge floor law: - On the skew non-diagonal exact subspace `S = {(-α, -2α)}` for cochain `ω = (10, -10)` with skew discrepancy `Δ_skew = 2a - b = 30`, the three norm minimizers `α_∞ = Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5725. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.skew_repair_codebase_norm_attainment_divergence_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16770`
  - **Lean verification receipt**: `see discharging node(s) `DER-16770``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16770`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16770`. Retrieve `DER-16770` for its exact statement, terms, and evidence.

---

### `OWE-4170` · poe_veto_codebase_zero_collapse_and_compromise_mass_audit: Multiplicative zero-veto collapse & PoE …

- **Code**: `INTAKE-4170` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16771` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16771. Recovered claim (low value): poe_veto_codebase_zero_collapse_and_compromise_mass_audit: Multiplicative zero-veto collapse & PoE surcharge floor law: - For any two-expert compromise allocation `(c_1, c_2)` on the shared action `w_1` with `poe_sixteenths = c_1 * c_2` and `veto_cnt ≥ 1` (`poe_sixteenths = 0`), the audit surcharge Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5783. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.poe_veto_codebase_zero_collapse_and_compromise_mass_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16771` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16771` (`DER-16771` (`Reasoning.StreamingRecovery`: `poe_veto_codebase_zero_collapse_and_compromise_mass_audit`)). Retrieve `DER-16771` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16771. Recovered claim (low value): poe_veto_codebase_zero_collapse_and_compromise_mass_audit: Multiplicative zero-veto collapse & PoE surcharge floor law: - For any two-expert compromise allocation `(c_1, c_2)` on the shared action `w_1` with `poe_sixteenths = c_1 * c_2` and `veto_cnt ≥ 1` (`poe_sixteenths = 0`), the audit surcharge Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5783. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.poe_veto_codebase_zero_collapse_and_compromise_mass_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16771`
  - **Lean verification receipt**: `see discharging node(s) `DER-16771``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16771`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16771`. Retrieve `DER-16771` for its exact statement, terms, and evidence.

---

### `OWE-4171` · simultaneous_split_codebase_budget_starvation_and_joint_guard_audit: Simultaneous Pareto-starvation & …

- **Code**: `INTAKE-4171` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16772` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16772. Recovered claim (low value): simultaneous_split_codebase_budget_starvation_and_joint_guard_audit: Simultaneous Pareto-starvation & surcharge floor law: - For any positive total Pareto deficit `d_def ≥ 4` and starved incident count `n_starv ≥ 1`, the simultaneous split surcharge `s = d_def + 2 * n_starv` satisfies `s ≥ 6` and `8 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5848. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.simultaneous_split_codebase_budget_starvation_and_joint_guard_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16772` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16772` (`DER-16772` (`Reasoning.StreamingRecovery`: `simultaneous_split_codebase_budget_starvation_and_joint_guard_audit`)). Retrieve `DER-16772` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16772. Recovered claim (low value): simultaneous_split_codebase_budget_starvation_and_joint_guard_audit: Simultaneous Pareto-starvation & surcharge floor law: - For any positive total Pareto deficit `d_def ≥ 4` and starved incident count `n_starv ≥ 1`, the simultaneous split surcharge `s = d_def + 2 * n_starv` satisfies `s ≥ 6` and `8 Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5848. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.simultaneous_split_codebase_budget_starvation_and_joint_guard_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16772`
  - **Lean verification receipt**: `see discharging node(s) `DER-16772``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16772`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16772`. Retrieve `DER-16772` for its exact statement, terms, and evidence.

---

### `OWE-4172` · mermin_peres_codebase_parity_obstruction_and_noncontextual_audit: Whenever `n_viol ≥ 1` and `p_obs ≥ 1`, …

- **Code**: `INTAKE-4172` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16773` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16773. Recovered claim (low value): mermin_peres_codebase_parity_obstruction_and_noncontextual_audit: Whenever `n_viol ≥ 1` and `p_obs ≥ 1`, the Mermin-Peres parity surcharge `surcharge = 2 * n_viol + 4 * p_obs` satisfies `surcharge ≥ 6` and ` Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5913. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.mermin_peres_codebase_parity_obstruction_and_noncontextual_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16773` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16773` (`DER-16773` (`Reasoning.StreamingRecovery`: `mermin_peres_codebase_parity_obstruction_and_noncontextual_audit`)). Retrieve `DER-16773` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16773. Recovered claim (low value): mermin_peres_codebase_parity_obstruction_and_noncontextual_audit: Whenever `n_viol ≥ 1` and `p_obs ≥ 1`, the Mermin-Peres parity surcharge `surcharge = 2 * n_viol + 4 * p_obs` satisfies `surcharge ≥ 6` and ` Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5913. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.mermin_peres_codebase_parity_obstruction_and_noncontextual_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16773`
  - **Lean verification receipt**: `see discharging node(s) `DER-16773``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16773`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16773`. Retrieve `DER-16773` for its exact statement, terms, and evidence.

---

### `OWE-4173` · side_info_capacity_codebase_ambiguity_and_bit_budget_audit: Whenever `err_sub ≥ 2` a

- **Code**: `INTAKE-4173` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16774` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16774. Recovered claim (low value): side_info_capacity_codebase_ambiguity_and_bit_budget_audit: Whenever `err_sub ≥ 2` a Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5979. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.side_info_capacity_codebase_ambiguity_and_bit_budget_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16774` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16774` (`DER-16774` (`Reasoning.StreamingRecovery`: `side_info_capacity_codebase_ambiguity_and_bit_budget_audit`)). Retrieve `DER-16774` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16774. Recovered claim (low value): side_info_capacity_codebase_ambiguity_and_bit_budget_audit: Whenever `err_sub ≥ 2` a Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L5979. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.side_info_capacity_codebase_ambiguity_and_bit_budget_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16774`
  - **Lean verification receipt**: `see discharging node(s) `DER-16774``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16774`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16774`. Retrieve `DER-16774` for its exact statement, terms, and evidence.

---

### `OWE-4174` · deadline_bin_packing_codebase_edf_and_overload_admission_audit: Whenever the deadline/overload surcharge …

- **Code**: `INTAKE-4174` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16775` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16775. Recovered claim (low value): deadline_bin_packing_codebase_edf_and_overload_admission_audit: Whenever the deadline/overload surcharge `surcharge = 4 * misses + 2 * lateness + 2 * deficit + 4 * halt` satisfies `surcharge ≥ 6`, the net settlement payout Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6047. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.deadline_bin_packing_codebase_edf_and_overload_admission_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16775` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16775` (`DER-16775` (`Reasoning.StreamingRecovery`: `deadline_bin_packing_codebase_edf_and_overload_admission_audit`)). Retrieve `DER-16775` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16775. Recovered claim (low value): deadline_bin_packing_codebase_edf_and_overload_admission_audit: Whenever the deadline/overload surcharge `surcharge = 4 * misses + 2 * lateness + 2 * deficit + 4 * halt` satisfies `surcharge ≥ 6`, the net settlement payout Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6047. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.deadline_bin_packing_codebase_edf_and_overload_admission_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16775`
  - **Lean verification receipt**: `see discharging node(s) `DER-16775``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16775`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16775`. Retrieve `DER-16775` for its exact statement, terms, and evidence.

---

### `OWE-4175` · projective_tower_codebase_r1_limit_and_integral_lift_audit: Whenever `2 * stage_mismatches + 4 * …

- **Code**: `INTAKE-4175` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16776` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16776. Recovered claim (low value): projective_tower_codebase_r1_limit_and_integral_lift_audit: Whenever `2 * stage_mismatches + 4 * r1_obstruction ≥ 4`, the net settlement payout `873 - (2 * stage_mismatches + 4 * r1_obstruction)` is at most `869 < 873`. 2. Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6110. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.projective_tower_codebase_r1_limit_and_integral_lift_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16776` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16776` (`DER-16776` (`Reasoning.StreamingRecovery`: `projective_tower_codebase_r1_limit_and_integral_lift_audit`)). Retrieve `DER-16776` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16776. Recovered claim (low value): projective_tower_codebase_r1_limit_and_integral_lift_audit: Whenever `2 * stage_mismatches + 4 * r1_obstruction ≥ 4`, the net settlement payout `873 - (2 * stage_mismatches + 4 * r1_obstruction)` is at most `869 < 873`. 2. Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6110. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.projective_tower_codebase_r1_limit_and_integral_lift_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16776`
  - **Lean verification receipt**: `see discharging node(s) `DER-16776``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16776`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16776`. Retrieve `DER-16776` for its exact statement, terms, and evidence.

---

### `OWE-4176` · bell_polytope_codebase_chsh_violation_and_lhv_audit: **Theorem 135 (Bell Polytope CHSH Non-Signalling …

- **Code**: `INTAKE-4176` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16777` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16777. Recovered claim (low value): bell_polytope_codebase_chsh_violation_and_lhv_audit: **Theorem 135 (Bell Polytope CHSH Non-Signalling PR-Box Violation vs. Classical LHV Factorization Codebase Audit).** In a 3-module Bell polytope settlement codebase (`pricing_bell.py`, `tax_bell.py`, `settlement_bell.py`) auditing 4-context CHSH c Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6166. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.bell_polytope_codebase_chsh_violation_and_lhv_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16777` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16777` (`DER-16777` (`Reasoning.StreamingRecovery`: `bell_polytope_codebase_chsh_violation_and_lhv_audit`)). Retrieve `DER-16777` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16777. Recovered claim (low value): bell_polytope_codebase_chsh_violation_and_lhv_audit: **Theorem 135 (Bell Polytope CHSH Non-Signalling PR-Box Violation vs. Classical LHV Factorization Codebase Audit).** In a 3-module Bell polytope settlement codebase (`pricing_bell.py`, `tax_bell.py`, `settlement_bell.py`) auditing 4-context CHSH c Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6166. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.bell_polytope_codebase_chsh_violation_and_lhv_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16777`
  - **Lean verification receipt**: `see discharging node(s) `DER-16777``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16777`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16777`. Retrieve `DER-16777` for its exact statement, terms, and evidence.

---

### `OWE-4177` · weighted_relaxation_codebase_pareto_tie_and_minimum_weighted_slack_audit:

- **Code**: `INTAKE-4177` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16778` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16778. Recovered claim (low value): weighted_relaxation_codebase_pareto_tie_and_minimum_weighted_slack_audit: Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6231. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.weighted_relaxation_codebase_pareto_tie_and_minimum_weighted_slack_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16778` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16778` (`DER-16778` (`Reasoning.StreamingRecovery`: `weighted_relaxation_codebase_pareto_tie_and_minimum_weighted_slack_audit`)). Retrieve `DER-16778` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16778. Recovered claim (low value): weighted_relaxation_codebase_pareto_tie_and_minimum_weighted_slack_audit: Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6231. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.weighted_relaxation_codebase_pareto_tie_and_minimum_weighted_slack_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16778`
  - **Lean verification receipt**: `see discharging node(s) `DER-16778``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16778`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16778`. Retrieve `DER-16778` for its exact statement, terms, and evidence.

---

### `OWE-4178` · threshold_governance_codebase_prefix_excursion_and_endpoint_audit: **Theorem 137 (Threshold Governance …

- **Code**: `INTAKE-4178` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16779` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16779. Recovered claim (low value): threshold_governance_codebase_prefix_excursion_and_endpoint_audit: **Theorem 137 (Threshold Governance Prefix Excursion vs. Endpoint Cancellation Codebase Audit).** In a 3-module prefix-threshold settlement codebase (`pricing_thresh.py`, `tax_thresh.py`, `settlement_thresh.py`) auditing 4-step signe Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6297. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.threshold_governance_codebase_prefix_excursion_and_endpoint_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16779` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16779` (`DER-16779` (`Reasoning.StreamingRecovery`: `threshold_governance_codebase_prefix_excursion_and_endpoint_audit`)). Retrieve `DER-16779` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16779. Recovered claim (low value): threshold_governance_codebase_prefix_excursion_and_endpoint_audit: **Theorem 137 (Threshold Governance Prefix Excursion vs. Endpoint Cancellation Codebase Audit).** In a 3-module prefix-threshold settlement codebase (`pricing_thresh.py`, `tax_thresh.py`, `settlement_thresh.py`) auditing 4-step signe Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6297. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.threshold_governance_codebase_prefix_excursion_and_endpoint_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16779`
  - **Lean verification receipt**: `see discharging node(s) `DER-16779``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16779`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16779`. Retrieve `DER-16779` for its exact statement, terms, and evidence.

---

### `OWE-4179` · closed_loop_repair_codebase_open_loop_residual_and_witness_convergence_audit: **Theorem 138 (Closed-Loop …

- **Code**: `INTAKE-4179` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16780` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16780. Recovered claim (low value): closed_loop_repair_codebase_open_loop_residual_and_witness_convergence_audit: **Theorem 138 (Closed-Loop Repair Convergence vs. Open-Loop Single-Shot Drift Codebase Audit).** In a 3-module iterative boundary-repair settlement codebase (`pricing_loop.py`, `tax_loop.py`, `settlement_loop.py`) starting Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6359. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.closed_loop_repair_codebase_open_loop_residual_and_witness_convergence_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16780` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16780` (`DER-16780` (`Reasoning.StreamingRecovery`: `closed_loop_repair_codebase_open_loop_residual_and_witness_convergence_audit`)). Retrieve `DER-16780` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16780. Recovered claim (low value): closed_loop_repair_codebase_open_loop_residual_and_witness_convergence_audit: **Theorem 138 (Closed-Loop Repair Convergence vs. Open-Loop Single-Shot Drift Codebase Audit).** In a 3-module iterative boundary-repair settlement codebase (`pricing_loop.py`, `tax_loop.py`, `settlement_loop.py`) starting Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6359. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.closed_loop_repair_codebase_open_loop_residual_and_witness_convergence_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16780`
  - **Lean verification receipt**: `see discharging node(s) `DER-16780``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16780`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16780`. Retrieve `DER-16780` for its exact statement, terms, and evidence.

---

### `OWE-4180` · product_retraction_codebase_non_injective_projection_and_section_lift_audit: Whenever `prod_res + 2 * …

- **Code**: `INTAKE-4180` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16781` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16781. Recovered claim (low value): product_retraction_codebase_non_injective_projection_and_section_lift_audit: Whenever `prod_res + 2 * collapsed_deficit ≥ 4`, the net settlement payout `873 - (prod_res + 2 * collap Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6421. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.product_retraction_codebase_non_injective_projection_and_section_lift_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16781` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16781` (`DER-16781` (`Reasoning.StreamingRecovery`: `product_retraction_codebase_non_injective_projection_and_section_lift_audit`)). Retrieve `DER-16781` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16781. Recovered claim (low value): product_retraction_codebase_non_injective_projection_and_section_lift_audit: Whenever `prod_res + 2 * collapsed_deficit ≥ 4`, the net settlement payout `873 - (prod_res + 2 * collap Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L6421. A check exists (lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean:LggrVIII.product_retraction_codebase_non_injective_projection_and_section_lift_audit) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16781`
  - **Lean verification receipt**: `see discharging node(s) `DER-16781``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16781`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16781`. Retrieve `DER-16781` for its exact statement, terms, and evidence.

---

### `OWE-4181` · chsh_local_polytope_bound_and_negative_mass: [DER-200 ChshRepairFloor covers deterministic CHSH<=2 and PR …

- **Code**: `INTAKE-4181` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16782` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16782. Recovered claim (low value): chsh_local_polytope_bound_and_negative_mass: [DER-200 ChshRepairFloor covers deterministic CHSH<=2 and PR box; scaled fixture form differs] Formalizes the LGGR VII 4-Context CHSH Local Polytope Bound and Signed-Extension Negative Mass / Contextual Fraction Law: 1. (Exhaustive 16-Vertex Deterministic Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L836. The reader could not decide whether a node carries it (DER-200). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-200` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-200.*
  - `DER-16782` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16782` (`DER-16782` (`Reasoning.StreamingRecovery`: `chsh_local_polytope_bound_and_negative_mass`)). Retrieve `DER-16782` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16782. Recovered claim (low value): chsh_local_polytope_bound_and_negative_mass: [DER-200 ChshRepairFloor covers deterministic CHSH<=2 and PR box; scaled fixture form differs] Formalizes the LGGR VII 4-Context CHSH Local Polytope Bound and Signed-Extension Negative Mass / Contextual Fraction Law: 1. (Exhaustive 16-Vertex Deterministic Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L836. The reader could not decide whether a node carries it (DER-200). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16782`
  - **Lean verification receipt**: `see discharging node(s) `DER-16782``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16782`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16782`. Retrieve `DER-16782` for its exact statement, terms, and evidence.

---

### `OWE-4182` · evidence_preserving_rsi_invariance_bound: [DER-153 recursion_verdict_ceiling/recursion_pair_floor may …

- **Code**: `INTAKE-4182` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16783` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16783. Recovered claim (low value): evidence_preserving_rsi_invariance_bound: [DER-153 recursion_verdict_ceiling/recursion_pair_floor may cover] Formalizes the LGGR VII Evidence-Preserving Recursive Self-Improvement (RSI) Invariance and Half-Spread Ceiling Law: 1. (Recursive Update Factorization Invariance): For any coarse report map Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L913. The reader could not decide whether a node carries it (DER-153). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-153.*
  - `DER-16783` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16783` (`DER-16783` (`Reasoning.StreamingRecovery`: `evidence_preserving_rsi_invariance_bound`)). Retrieve `DER-16783` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16783. Recovered claim (low value): evidence_preserving_rsi_invariance_bound: [DER-153 recursion_verdict_ceiling/recursion_pair_floor may cover] Formalizes the LGGR VII Evidence-Preserving Recursive Self-Improvement (RSI) Invariance and Half-Spread Ceiling Law: 1. (Recursive Update Factorization Invariance): For any coarse report map Read in lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean (sha256 3c9749e8eda8), L913. The reader could not decide whether a node carries it (DER-153). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16783`
  - **Lean verification receipt**: `see discharging node(s) `DER-16783``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16783`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16783`. Retrieve `DER-16783` for its exact statement, terms, and evidence.

---

### `OWE-4183` · Single fundamental cycle: weighted-l1 repair distance = |defect| * (min weight on cycle), certified by …

- **Code**: `INTAKE-4183` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Single fundamental cycle: weighted-l1 repair distance = |defect| * (min weight on cycle), certified by cycle-flow dual z = sign(defect)*minw*orientation (dual_value checks |z|<=w, D^T z=0). Read in dag/derivations/09_information/lggr_collision_recovery/source/rust/streaming.rs (sha256 46e3d97c5608), CochainMonitor docs. The reader could not decide whether a node carries it (DER-115). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-115` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-115.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Single fundamental cycle: weighted-l1 repair distance = |defect| * (min weight on cycle), certified by cycle-flow dual z = sign(defect)*minw*orientation (dual_value checks |z|<=w, D^T z=0). Read in dag/derivations/09_information/lggr_collision_recovery/source/rust/streaming.rs (sha256 46e3d97c5608), CochainMonitor docs. The reader could not decide whether a node carries it (DER-115). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/lggr_collision_recovery/source/rust/streaming.rs`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4184` · interval_midpoint_bound / rational_pair_bound: |t-(a+b)/2| <= (b-a)/2 on [a,b]; two errors <= e give gap …

- **Code**: `INTAKE-4184` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31829` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31829 (midpoint, pair_bound). Recovered claim (low value): interval_midpoint_bound / rational_pair_bound: |t-(a+b)/2| <= (b-a)/2 on [a,b]; two errors <= e give gap <= 2e. Read in lean4/DerivationSources/09_information/lggr_minimax_recovery/MinimaxRecovery.lean (sha256 a297b1be51a0), L128-150. A check exists (lean4/DerivationSources/09_information/lggr_minimax_recovery/MinimaxRecovery.lean:LggrMinimaxRecovery.interval_midpoint_bound) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-219` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-219.*
  - `DER-31829` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31829 (midpoint, pair_bound).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31829` (`DER-31829` (`Reasoning.ArchivedGradeOne`: `circle_generator`, `midpoint`, `pair_bound`, `audited_acyclic_integer_exact`)). Retrieve `DER-31829` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31829 (midpoint, pair_bound). Recovered claim (low value): interval_midpoint_bound / rational_pair_bound: |t-(a+b)/2| <= (b-a)/2 on [a,b]; two errors <= e give gap <= 2e. Read in lean4/DerivationSources/09_information/lggr_minimax_recovery/MinimaxRecovery.lean (sha256 a297b1be51a0), L128-150. A check exists (lean4/DerivationSources/09_information/lggr_minimax_recovery/MinimaxRecovery.lean:LggrMinimaxRecovery.interval_midpoint_bound) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31829`
  - **Lean verification receipt**: `see discharging node(s) `DER-31829``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31829`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `lean4/DerivationSources/09_information/lggr_minimax_recovery/MinimaxRecovery.lean`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31829`. Retrieve `DER-31829` for its exact statement, terms, and evidence.

---

### `OWE-4185` · Finite evidence: ring form of the step holds in 29,970/29,970 cases over 1,080 rings (3-6 points, entries …

- **Code**: `INTAKE-4185` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Finite evidence: ring form of the step holds in 29,970/29,970 cases over 1,080 rings (3-6 points, entries 1..3); mid form slope = -4*second difference/a_j at 5,994/5,994 sites, others 666/5,994; forward remainder +925/-143/0:12. Read in dag/derivations/09_information/owe_116_discrete_fisher_open_items.md (sha256 115dd578a3a6), §2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `OWE-116` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to OWE-116.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Finite evidence: ring form of the step holds in 29,970/29,970 cases over 1,080 rings (3-6 points, entries 1..3); mid form slope = -4*second difference/a_j at 5,994/5,994 sites, others 666/5,994; forward remainder +925/-143/0:12. Read in dag/derivations/09_information/owe_116_discrete_fisher_open_items.md (sha256 115dd578a3a6), §2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/owe_116_discrete_fisher_open_items.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4186` · Finite census (DER-171 script): at-most-N value equals N(N-1)/2+(n-N)(N-1) in all 21 cells 1<=N<=n<=6; …

- **Code**: `INTAKE-4186` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Finite census (DER-171 script): at-most-N value equals N(N-1)/2+(n-N)(N-1) in all 21 cells 1<=N<=n<=6; exactly-N equals it for N<n<=6 and is 0 on the diagonal. Read in dag/derivations/09_information/owe_19_probe_acquisition_at_most_n_classes_count.md (sha256 c59029085f04), §2. The reader could not decide whether a node carries it (DER-171). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `OWE-19` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to OWE-19.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Finite census (DER-171 script): at-most-N value equals N(N-1)/2+(n-N)(N-1) in all 21 cells 1<=N<=n<=6; exactly-N equals it for N<n<=6 and is 0 on the diagonal. Read in dag/derivations/09_information/owe_19_probe_acquisition_at_most_n_classes_count.md (sha256 c59029085f04), §2. The reader could not decide whether a node carries it (DER-171). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/owe_19_probe_acquisition_at_most_n_classes_count.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4187` · Finite evidence (DER-167 script): for 12 pairs k<=4, d<=2 window-distinct lists of length k^(2d+1)+2d+1 …

- **Code**: `INTAKE-4187` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Finite evidence (DER-167 script): for 12 pairs k<=4, d<=2 window-distinct lists of length k^(2d+1)+2d+1 exist (1,410 windows checked); exhaustive search finds none at the threshold for 7 pairs. Read in dag/derivations/09_information/owe_43_window_capacity_threshold_matching_construction.md (sha256 38a52a61d13f), §2. The reader could not decide whether a node carries it (DER-167). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `OWE-43` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to OWE-43.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Finite evidence (DER-167 script): for 12 pairs k<=4, d<=2 window-distinct lists of length k^(2d+1)+2d+1 exist (1,410 windows checked); exhaustive search finds none at the threshold for 7 pairs. Read in dag/derivations/09_information/owe_43_window_capacity_threshold_matching_construction.md (sha256 38a52a61d13f), §2. The reader could not decide whether a node carries it (DER-167). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/owe_43_window_capacity_threshold_matching_construction.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `DER-11010` · Sequential retention: a summary read with a later report is adequate exactly when it properly colours the conflict graph

- **Code**: `SEQUENTIAL-RETENTION-CONFLICT-GRAPH` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/SequentialRetention.lean (new core-only derivation; axioms within propext and Quot.sound; no imports; the statement comes from the Omega Engine synthesis of 2026-11-16 and nothing is copied from a legacy repository; layer formal distinction with an operational specification of the lookup decoder, no reading of any ledger, institution or model). On a supplied list carrier X with a record O1 held now, a report O2 that arrives later, a query q and a summary tau of the record: Adequate says that listed states with equal summary and equal later report have equal query values; Conflict b b' says that two listed states with records b and b' have equal later reports and different query values; Proper says that tau separates the two ends of every conflict. A summary is adequate exactly when it is proper (adequate_iff_proper), with no hypothesis on O1, O2 or q. Joint determination of q by the record and the later report holds exactly when no record value conflicts with itself (jointlyDetermined_iff_no_loop); it is what keeping the whole record achieves (identity_adequate_iff), and an adequate summary exists only then (adequate_jointlyDetermined). A finer summary of an adequate one is adequate (adequate_of_factor). Adequacy is the existence of a decoder from the summary and the later report, given by a search of the carrier (lookup_decodes, adequate_of_decoder, adequate_iff_decoder). With a constant later report adequacy is factoring through the summary (one_shot), the setting of DER-209. Fixtures, by decide: parity of two bits needs the first bit kept and is not determined by it alone (parity_keep_bit, parity_constant_fails, parity_needs_two_values, parity_not_one_shot); when the later report repeats the record the constant summary is adequate (repeat_constant_adequate); on the pentagon, x in Fin 5 with later report x or x + 1, a three-valued summary is adequate and no two-valued one is, while the query alone takes five values (penta_three_adequate, penta_two_fails, tau2_eta, penta_needs_three, penta_one_shot_needs_identity). Minimum: task, answer q on every listed state from the summary and the later report; comparison class, every summary of the record with an unrestricted decoder; cost measure, the number of summary values; the fixture values are 2, 1 and 3. The identification of the least count with the chromatic number of the conflict graph is the definition of that number and is not a Lean statement; the count against every later report at once is OWE-9010. Known area: zero-error coding with side information at the decoder; no novelty is claimed and no search of the literature has been made.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-209` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *code_count_minimum is the case of a summary that answers the query alone; this node carries a summary read with a later report, where the count can be lower or the query undetermined by the record alone; cited, not imported.*
  - `DER-101` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Knows states determination by a joint signature; here one member of the pair is replaced by a summary of it and the adequate summaries are characterised; cited, not imported.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.SequentialRetention` (`lean4/WitnessedDifference/SequentialRetention.lean`) and Rust implementation `code/rust/src/spine/information/sequential_retention.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/SequentialRetention.lean (new core-only derivation; axioms within propext and Quot.sound; no imports; the statement comes from the Omega Engine synthesis of 2026-11-16 and nothing is copied from a legacy repository; layer formal distinction with an operational specification of the lookup decoder, no reading of any ledger, institution or model). On a supplied list carrier X with a record O1 held now, a report O2 that arrives later, a query q and a summary tau of the record: Adequate says that listed states with equal summary and equal later report have equal query values; Conflict b b' says that two listed states with records b and b' have equal later reports and different query values; Proper says that tau separates the two ends of every conflict. A summary is adequate exactly when it is proper (adequate_iff_proper), with no hypothesis on O1, O2 or q. Joint determination of q by the record and the later report holds exactly when no record value conflicts with itself (jointlyDetermined_iff_no_loop); it is what keeping the whole record achieves (identity_adequate_iff), and an adequate summary exists only then (adequate_jointlyDetermined). A finer summary of an adequate one is adequate (adequate_of_factor). Adequacy is the existence of a decoder from the summary and the later report, given by a search of the carrier (lookup_decodes, adequate_of_decoder, adequate_iff_decoder). With a constant later report adequacy is factoring through the summary (one_shot), the setting of DER-209. Fixtures, by decide: parity of two bits needs the first bit kept and is not determined by it alone (parity_keep_bit, parity_constant_fails, parity_needs_two_values, parity_not_one_shot); when the later report repeats the record the constant summary is adequate (repeat_constant_adequate); on the pentagon, x in Fin 5 with later report x or x + 1, a three-valued summary is adequate and no two-valued one is, while the query alone takes five values (penta_three_adequate, penta_two_fails, tau2_eta, penta_needs_three, penta_one_shot_needs_identity). Minimum: task, answer q on every listed state from the summary and the later report; comparison class, every summary of the record with an unrestricted decoder; cost measure, the number of summary values; the fixture values are 2, 1 and 3. The identification of the least count with the chromatic number of the conflict graph is the definition of that number and is not a Lean statement; the count against every later report at once is OWE-9010. Known area: zero-error coding with side information at the decoder; no novelty is claimed and no search of the literature has been made.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (19)**: `adequate_iff_proper`, `jointlyDetermined_iff_no_loop`, `identity_adequate_iff`, `adequate_jointlyDetermined`, `adequate_of_factor`, `lookup_decodes`, `adequate_of_decoder`, `adequate_iff_decoder`, `one_shot`, `parity_keep_bit`, `parity_constant_fails`, `parity_needs_two_values`, `parity_not_one_shot`, `repeat_constant_adequate`, `penta_three_adequate`, `penta_two_fails`, `tau2_eta`, `penta_needs_three`, `penta_one_shot_needs_identity`
  - **Lean verification receipt**: `dag/derivations/09_information/evidence/lean_receipts/wdp_sequential_retention_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g07/tests/test_sequential_retention.rs`, `code/rust/src/checks/checks_g09/tests/test_sequential_retention_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_11010_sequential_retention.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/SequentialRetention.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-11020` · Balanced residual against the least L1 residual: equal on the 3-cycle, 6|c| against 4|c| on two triangles sharing an edge

- **Code**: `HARMONIC-RESIDUAL-AGAINST-L1-MINIMUM` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/HarmonicResidualL1.lean (new core-only derivation; axioms within propext and Quot.sound; no imports; the claim is the row phi1_d_sel.rs of dag/derivations/integration/rust_source_review_2026-11-12/pass2/slice_03_tfqm_wdp_g3.md, registered as OWE-3464, and no legacy code is copied; layer structural obstruction on two declared graphs, a finite-sum inequality only, no reading of any physical system). An integer claim on the edges of a directed graph is repaired by a vertex potential; the residual on an edge a to b is the claim minus (u b - u a); a residual is balanced when at every vertex the residual in equals the residual out; the cost is the sum of absolute residuals with unit weights. For every integer c: on the 3-cycle with claim (3c, 0, 0) the potential (0, 2c, c) leaves the balanced residual (c, c, c) (tri_harmonic_residual, tri_harmonic_balanced), every balanced residual of that claim equals it (tri_balanced_unique), every potential costs at least 3|c| (tri_lower_bound) and the balanced residual costs exactly 3|c| (tri_harmonic_cost, tri_harmonic_is_l1_minimal). On two triangles that share the edge 0 to 1, with claim 4c on that edge, the potential (0, 2c, c, c) leaves the balanced residual (2c, c, c, c, c) (two_harmonic_residual, two_harmonic_balanced), every balanced residual of that claim equals it (two_balanced_unique) and it costs 6|c| (two_harmonic_cost), while every potential costs at least 4|c| (two_lower_bound) and the zero potential costs exactly 4|c| (two_attained); so for c nonzero the balanced residual costs strictly more than the least cost (two_harmonic_not_l1_minimal) and no balanced residual reaches the least cost (two_no_balanced_minimiser). The legacy numbers are 3 on the 3-cycle and 6 against 4 on the two triangles (legacy_fixture_values). Minimum: task, repair the claim by a vertex potential; comparison class, every Int potential; cost measure, the sum of absolute residuals with unit weights; the values are 3|c| and 4|c| on these two fixtures and nothing is stated for other graphs, claims or weights. That the balanced residual is the least-squares one is the energy identity of DER-199 and is not restated. The legacy network-simplex solver and the legacy load formulas are not carried.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-114` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *cycle_unit_minimum gives the least cost on one cycle; this node compares it with the balanced residual and adds a graph with two cycles through one edge; cited, not imported.*
  - `DER-199` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *The split of DER-199 names the balanced part and its energy identity; here its L1 cost is compared with the least L1 cost; cited, not imported.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.HarmonicResidualL1` (`lean4/WitnessedDifference/HarmonicResidualL1.lean`) and Rust implementation `code/rust/src/spine/information/harmonic_residual_l1.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/HarmonicResidualL1.lean (new core-only derivation; axioms within propext and Quot.sound; no imports; the claim is the row phi1_d_sel.rs of dag/derivations/integration/rust_source_review_2026-11-12/pass2/slice_03_tfqm_wdp_g3.md, registered as OWE-3464, and no legacy code is copied; layer structural obstruction on two declared graphs, a finite-sum inequality only, no reading of any physical system). An integer claim on the edges of a directed graph is repaired by a vertex potential; the residual on an edge a to b is the claim minus (u b - u a); a residual is balanced when at every vertex the residual in equals the residual out; the cost is the sum of absolute residuals with unit weights. For every integer c: on the 3-cycle with claim (3c, 0, 0) the potential (0, 2c, c) leaves the balanced residual (c, c, c) (tri_harmonic_residual, tri_harmonic_balanced), every balanced residual of that claim equals it (tri_balanced_unique), every potential costs at least 3|c| (tri_lower_bound) and the balanced residual costs exactly 3|c| (tri_harmonic_cost, tri_harmonic_is_l1_minimal). On two triangles that share the edge 0 to 1, with claim 4c on that edge, the potential (0, 2c, c, c) leaves the balanced residual (2c, c, c, c, c) (two_harmonic_residual, two_harmonic_balanced), every balanced residual of that claim equals it (two_balanced_unique) and it costs 6|c| (two_harmonic_cost), while every potential costs at least 4|c| (two_lower_bound) and the zero potential costs exactly 4|c| (two_attained); so for c nonzero the balanced residual costs strictly more than the least cost (two_harmonic_not_l1_minimal) and no balanced residual reaches the least cost (two_no_balanced_minimiser). The legacy numbers are 3 on the 3-cycle and 6 against 4 on the two triangles (legacy_fixture_values). Minimum: task, repair the claim by a vertex potential; comparison class, every Int potential; cost measure, the sum of absolute residuals with unit weights; the values are 3|c| and 4|c| on these two fixtures and nothing is stated for other graphs, claims or weights. That the balanced residual is the least-squares one is the energy identity of DER-199 and is not restated. The legacy network-simplex solver and the legacy load formulas are not carried.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (15)**: `tri_harmonic_residual`, `tri_harmonic_balanced`, `tri_balanced_unique`, `tri_harmonic_cost`, `tri_lower_bound`, `tri_harmonic_is_l1_minimal`, `two_harmonic_residual`, `two_harmonic_balanced`, `two_balanced_unique`, `two_harmonic_cost`, `two_lower_bound`, `two_attained`, `two_harmonic_not_l1_minimal`, `two_no_balanced_minimiser`, `legacy_fixture_values`
  - **Lean verification receipt**: `dag/derivations/09_information/evidence/lean_receipts/wdp_harmonic_residual_l1_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g07/tests/test_harmonic_residual_l1.rs`, `code/rust/src/checks/checks_g09/tests/test_harmonic_residual_l1_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_11020_harmonic_residual_l1.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/HarmonicResidualL1.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-11021` · Observer census on carriers of size 2 to 4 and six supplied observers on three-node graphs, recomputed against the recorded outputs

- **Code**: `OBSERVER-CENSUS-SMALL-CARRIERS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/ObserverCensus.lean (new core-only finite census; axioms within propext and Quot.sound; no imports; every theorem is closed by decide; layer formal distinction on listed finite tables, no reading of any other system) and in code/rust/src/checks/checks_g07/tests/test_observer_census.rs. The statement for every carrier is DER-158 (nonconstant_common_iff_join_not_total); this node is a census on carriers of size 2, 3 and 4 and a comparison with two recorded legacy outputs, obs_factor_output.json and architectures_output.json under dag/derivations/cw_migration/source/atlas/archive/007_mathematics_without_a_human_container/receipts/ (legacy scripts obs_factor.py and architectures.py of CW at eb1089653539, Python, not carried). Lean, over the set partitions of the carrier listed as restricted growth strings: the fifteen listed partitions of four points have fifteen different kernels (parts4_distinct_kernels); for sizes 2, 3, 4 the numbers (partitions; ordered pairs with both members non-constant; of those with a total join; with neither member determining the other; of the last with the pair read together injective) are (2, 1, 0, 0, 0), (5, 16, 6, 6, 6) and (15, 196, 90, 120, 84) (census2, census3, census4); on every listed pair a non-constant common invariant is listed exactly when the join is not total (iff2, iff3, iff4); the recorded example on three points, classes {0,1}|{2} and {0,2}|{1}, has a total join, no non-constant common invariant, and is injective when read together (example_no_common, example_joint_injective). Rust recomputes every field of both recorded outputs with the kernel-join functions of code/rust/src/presentation/observers/kernels.rs and every field agrees; beyond the Lean numbers this covers kernel inclusion against the existence of a map between images, and the least number of extra two-valued readouts that, read with the first member, determine the second: on size 3, zero for 7 pairs and one for 9; on size 4, zero for 45, one for 135 and two for 16 (task, determine the second observer; comparison class, every family of two-valued readouts on the carrier; cost measure, the number of readouts; values found by search in Rust only, no lower bound beyond these sizes). Rust only, supplied observers on the 8 graphs on three labelled nodes: edge count (4 blocks) and the unlabelled graph (4 blocks) have the same kernel and each determines the coarse class (2 blocks) and the edge parity (2 blocks); the labelled-edge readout (2 blocks) is determined by none of the other four, determines none of them and shares only constant invariants with each; the coarse class and the parity share only constant invariants; all 20 ordered pairs match the recorded kernel order and join class counts. The supplied change observer, the number of edges on which two different graphs differ, takes 3 values on the 56 changes, determines the parity of the change in edge count and does not determine its sign. The observers are supplied tables; the legacy word for them is not carried as a claim.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-158` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *The census runs the Rust mirror of DER-158 over every pair of partitions of carriers of size 2 to 4 and over the supplied observers on three-node graphs.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ObserverCensus` (`lean4/WitnessedDifference/ObserverCensus.lean`) and Rust implementation `code/rust/src/presentation/observers/kernels.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/ObserverCensus.lean (new core-only finite census; axioms within propext and Quot.sound; no imports; every theorem is closed by decide; layer formal distinction on listed finite tables, no reading of any other system) and in code/rust/src/checks/checks_g07/tests/test_observer_census.rs. The statement for every carrier is DER-158 (nonconstant_common_iff_join_not_total); this node is a census on carriers of size 2, 3 and 4 and a comparison with two recorded legacy outputs, obs_factor_output.json and architectures_output.json under dag/derivations/cw_migration/source/atlas/archive/007_mathematics_without_a_human_container/receipts/ (legacy scripts obs_factor.py and architectures.py of CW at eb1089653539, Python, not carried). Lean, over the set partitions of the carrier listed as restricted growth strings: the fifteen listed partitions of four points have fifteen different kernels (parts4_distinct_kernels); for sizes 2, 3, 4 the numbers (partitions; ordered pairs with both members non-constant; of those with a total join; with neither member determining the other; of the last with the pair read together injective) are (2, 1, 0, 0, 0), (5, 16, 6, 6, 6) and (15, 196, 90, 120, 84) (census2, census3, census4); on every listed pair a non-constant common invariant is listed exactly when the join is not total (iff2, iff3, iff4); the recorded example on three points, classes {0,1}|{2} and {0,2}|{1}, has a total join, no non-constant common invariant, and is injective when read together (example_no_common, example_joint_injective). Rust recomputes every field of both recorded outputs with the kernel-join functions of code/rust/src/presentation/observers/kernels.rs and every field agrees; beyond the Lean numbers this covers kernel inclusion against the existence of a map between images, and the least number of extra two-valued readouts that, read with the first member, determine the second: on size 3, zero for 7 pairs and one for 9; on size 4, zero for 45, one for 135 and two for 16 (task, determine the second observer; comparison class, every family of two-valued readouts on the carrier; cost measure, the number of readouts; values found by search in Rust only, no lower bound beyond these sizes). Rust only, supplied observers on the 8 graphs on three labelled nodes: edge count (4 blocks) and the unlabelled graph (4 blocks) have the same kernel and each determines the coarse class (2 blocks) and the edge parity (2 blocks); the labelled-edge readout (2 blocks) is determined by none of the other four, determines none of them and shares only constant invariants with each; the coarse class and the parity share only constant invariants; all 20 ordered pairs match the recorded kernel order and join class counts. The supplied change observer, the number of edges on which two different graphs differ, takes 3 values on the 56 changes, determines the parity of the change in edge count and does not determine its sign. The observers are supplied tables; the legacy word for them is not carried as a claim.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `parts4_distinct_kernels`, `census2`, `census3`, `census4`, `iff2`, `iff3`, `iff4`, `example_no_common`, `example_joint_injective`
  - **Lean verification receipt**: `dag/derivations/09_information/evidence/lean_receipts/wdp_observer_census_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g07/tests/test_observer_census.rs`, `code/rust/src/checks/checks_g09/tests/test_observer_census_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_11021_observer_census.md`, `dag/derivations/cw_migration/source/atlas/archive/007_mathematics_without_a_human_container/receipts/obs_factor_output.json`, `dag/derivations/cw_migration/source/atlas/archive/007_mathematics_without_a_human_container/receipts/architectures_output.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/ObserverCensus.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-11030` · Linear pieces of the least L1 repair cost: 2^k sign pieces for a sum of k absolute values, each needed, and piece counts on five graphs

- **Code**: `REPAIR-COST-LINEAR-PIECES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/RepairPieces.lean (new core-only derivation; axioms within propext and Quot.sound; no imports; the statement comes from the Omega Engine synthesis of 2026-11-16, document 02, section 4.2, and nothing is copied from a legacy repository; layer formal distinction on integer lists and on five declared graphs, a finite-sum statement only, no reading of any physical system). Part 1, for every length k: there are 2^k sign lists (signs_length), and they are exactly the lists of that length with entries 1 or -1 (mem_signs, signs_sound); for every integer list h each sign piece s.h is at most the sum of absolute values of h (dot_le_sumAbs) and the piece that follows the signs of h reaches it (dot_signOf), so the sum of absolute values is the maximum of the listed sign pieces (sumAbs_is_max_of_sign_pieces); on the load s the piece s takes the value k and every other sign piece of that length is strictly below (dot_self, dot_le_length, piece_strict), so no listed piece can be left out (sign_piece_needed). Part 2, by decide: the number of edge labellings with entries in {-1, 0, 1} that are conserved at every vertex and whose zero edges contain none of the listed cycles is 2 on the 3-cycle, namely (1,1,1) and (-1,-1,-1) (tri_pieces), 6 on three parallel edges (theta_pieces), 6 on two triangles sharing an edge (diamond_pieces), 4 on two triangles sharing a vertex (eight_pieces) and 14 on the complete graph on four vertices (k4_pieces); 6 and 4 occur at the same number of independent cycles (count_not_a_function_of_cycle_rank). Minimum: task, write the sum of absolute values of h as a maximum of linear forms; comparison class, families of sign lists of length k; cost measure, the number of forms; value 2^k, and only that each sign list is needed within that family is carried. Read with DER-114 (least cost |h| on one cycle) Part 1 is the piece count 2^k for k cycles that meet only at vertices; the additivity of the least cost over such cycles is checked in Rust on one graph and is not a Lean statement. That the labellings of Part 2 are exactly the linear pieces of the least cost on every graph is OWE-9030.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-114` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *cycle_unit_minimum gives least cost |h| on one cycle; this node counts the linear pieces of a sum of such costs and of the least cost on four further graphs; cited, not imported.*
  - `DER-11020` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *The two graphs of DER-11020 are the 3-cycle and the two triangles on a shared edge; here their piece counts are 2 and 6; cited, not imported.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.RepairPieces` (`lean4/WitnessedDifference/RepairPieces.lean`) and Rust implementation `code/rust/src/spine/information/repair_pieces.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/RepairPieces.lean (new core-only derivation; axioms within propext and Quot.sound; no imports; the statement comes from the Omega Engine synthesis of 2026-11-16, document 02, section 4.2, and nothing is copied from a legacy repository; layer formal distinction on integer lists and on five declared graphs, a finite-sum statement only, no reading of any physical system). Part 1, for every length k: there are 2^k sign lists (signs_length), and they are exactly the lists of that length with entries 1 or -1 (mem_signs, signs_sound); for every integer list h each sign piece s.h is at most the sum of absolute values of h (dot_le_sumAbs) and the piece that follows the signs of h reaches it (dot_signOf), so the sum of absolute values is the maximum of the listed sign pieces (sumAbs_is_max_of_sign_pieces); on the load s the piece s takes the value k and every other sign piece of that length is strictly below (dot_self, dot_le_length, piece_strict), so no listed piece can be left out (sign_piece_needed). Part 2, by decide: the number of edge labellings with entries in {-1, 0, 1} that are conserved at every vertex and whose zero edges contain none of the listed cycles is 2 on the 3-cycle, namely (1,1,1) and (-1,-1,-1) (tri_pieces), 6 on three parallel edges (theta_pieces), 6 on two triangles sharing an edge (diamond_pieces), 4 on two triangles sharing a vertex (eight_pieces) and 14 on the complete graph on four vertices (k4_pieces); 6 and 4 occur at the same number of independent cycles (count_not_a_function_of_cycle_rank). Minimum: task, write the sum of absolute values of h as a maximum of linear forms; comparison class, families of sign lists of length k; cost measure, the number of forms; value 2^k, and only that each sign list is needed within that family is carried. Read with DER-114 (least cost |h| on one cycle) Part 1 is the piece count 2^k for k cycles that meet only at vertices; the additivity of the least cost over such cycles is checked in Rust on one graph and is not a Lean statement. That the labellings of Part 2 are exactly the linear pieces of the least cost on every graph is OWE-9030.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (18)**: `signs_length`, `mem_signs`, `signs_sound`, `dot_le_sumAbs`, `signOf_length`, `signOf_isSign`, `dot_signOf`, `dot_self`, `dot_le_length`, `piece_strict`, `sumAbs_is_max_of_sign_pieces`, `sign_piece_needed`, `tri_pieces`, `theta_pieces`, `diamond_pieces`, `eight_pieces`, `k4_pieces`, `count_not_a_function_of_cycle_rank`
  - **Lean verification receipt**: `dag/derivations/09_information/evidence/lean_receipts/wdp_repair_pieces_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g07/tests/test_repair_pieces.rs`, `code/rust/src/checks/checks_g09/tests/test_repair_pieces_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_11030_repair_pieces.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/RepairPieces.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-11040` · A gauge additive on disjoint supports and homogeneous on each axis is a weighted L1; the unweighted L1 needs equal unit gauges of value 1

- **Code**: `DISJOINT-ADDITIVE-GAUGE-IS-WEIGHTED-L1` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/DisjointAdditiveGauge.lean (new core-only derivation; axioms within propext and Quot.sound; no imports; the statement comes from the Omega Engine synthesis of 2026-11-16, document 02, section 3, written against TFQ-0357, and nothing is copied from a legacy repository; layer formal distinction on integer sequences of finite support, no reading of any physical system). A gauge f sends such a sequence to an integer. DisjointAdditive: f (x + y) = f x + f y whenever at every index one of x, y is zero. AxisHomogeneous: f (c e_k) = |c| f (e_k) for every axis k and integer c. A disjoint-additive gauge is zero at zero (add_zero_zero, gauge_zero); the cut of x at index k + 1 is the cut at k plus the single entry x k on axis k, with disjoint supports (trunc_zero, trunc_succ, trunc_disjoint_single); so a gauge with both properties is a weighted L1 whose weight on axis i is f (e_i) (disjoint_additive_is_weighted_l1). If every unit vector below n has the same gauge w, then f x = w times the unweighted L1 of x (symmetric_is_multiple_of_l1, with sumTo_scale and sumTo_congr), and f is the unweighted L1 when w = 1 (normalised_symmetric_is_l1). The gauge |x 0| + 2 |x 1| has both properties (single_at_ne, single_at_self, weighted_disjoint_additive, weighted_axis_homogeneous, weighted_has_both_properties) and gives 2 on the unit vector of axis 1 where the unweighted L1 gives 1 (weighted_is_not_l1), so the two properties do not single out the unweighted L1 (two_properties_do_not_force_l1). Positivity and the triangle inequality are not used. No minimum is claimed. TFQ-0357 states that the two properties isolate L1 as the one such norm; its Lean file holds no uniqueness statement, and this node gives the form that holds: the weighted L1 gauges, and the unweighted one only with equal unit gauges of value 1. TFQ-0357 is not edited.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `TFQ-0357` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *TFQ-0357 checks that L1 has disjoint additivity and degree-1 homogeneity and that two other gauges lack one each; this node states what the two properties give, the weighted L1 gauges; cited, not imported, and TFQ-0357 is not edited.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.DisjointAdditiveGauge` (`lean4/WitnessedDifference/DisjointAdditiveGauge.lean`) and Rust implementation `code/rust/src/spine/information/disjoint_additive_gauge.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/DisjointAdditiveGauge.lean (new core-only derivation; axioms within propext and Quot.sound; no imports; the statement comes from the Omega Engine synthesis of 2026-11-16, document 02, section 3, written against TFQ-0357, and nothing is copied from a legacy repository; layer formal distinction on integer sequences of finite support, no reading of any physical system). A gauge f sends such a sequence to an integer. DisjointAdditive: f (x + y) = f x + f y whenever at every index one of x, y is zero. AxisHomogeneous: f (c e_k) = |c| f (e_k) for every axis k and integer c. A disjoint-additive gauge is zero at zero (add_zero_zero, gauge_zero); the cut of x at index k + 1 is the cut at k plus the single entry x k on axis k, with disjoint supports (trunc_zero, trunc_succ, trunc_disjoint_single); so a gauge with both properties is a weighted L1 whose weight on axis i is f (e_i) (disjoint_additive_is_weighted_l1). If every unit vector below n has the same gauge w, then f x = w times the unweighted L1 of x (symmetric_is_multiple_of_l1, with sumTo_scale and sumTo_congr), and f is the unweighted L1 when w = 1 (normalised_symmetric_is_l1). The gauge |x 0| + 2 |x 1| has both properties (single_at_ne, single_at_self, weighted_disjoint_additive, weighted_axis_homogeneous, weighted_has_both_properties) and gives 2 on the unit vector of axis 1 where the unweighted L1 gives 1 (weighted_is_not_l1), so the two properties do not single out the unweighted L1 (two_properties_do_not_force_l1). Positivity and the triangle inequality are not used. No minimum is claimed. TFQ-0357 states that the two properties isolate L1 as the one such norm; its Lean file holds no uniqueness statement, and this node gives the form that holds: the weighted L1 gauges, and the unweighted one only with equal unit gauges of value 1. TFQ-0357 is not edited.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (17)**: `add_zero_zero`, `gauge_zero`, `trunc_zero`, `trunc_succ`, `trunc_disjoint_single`, `disjoint_additive_is_weighted_l1`, `sumTo_scale`, `sumTo_congr`, `symmetric_is_multiple_of_l1`, `normalised_symmetric_is_l1`, `weighted_disjoint_additive`, `single_at_ne`, `single_at_self`, `weighted_axis_homogeneous`, `weighted_has_both_properties`, `weighted_is_not_l1`, `two_properties_do_not_force_l1`
  - **Lean verification receipt**: `dag/derivations/09_information/evidence/lean_receipts/wdp_disjoint_additive_gauge_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g07/tests/test_disjoint_additive_gauge.rs`, `code/rust/src/checks/checks_g09/tests/test_disjoint_additive_gauge_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_11040_disjoint_additive_gauge.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/DisjointAdditiveGauge.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12600` · Rational boosts form a commutative group, labelled faithfully by the Doppler factor k = a + b

- **Code**: `RATIONAL-BOOST-GROUP-DOPPLER` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `lorentzian_interval_terms`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/RationalBoostGroup.lean (imports RationalLorentzBoost, DER-9708; constructive rationals of FiniteHermitianization; c = 1; Milestone 6 sub-derivation 1). With the boost form (t, x) -> (a t - b x, a x - b t) and the normalization a^2 - b^2 = 1 supplied as terms (OWE-10600): (1) applying (c, d) then (a, b) is the boost with coefficients (ac + bd, ad + bc) (boost_comp); the normalization factor multiplies, so normalized pairs are closed (compose_norm, normalized_compose); composition is commutative and associative, (1, 0) is the identity, and (a, -b) is normalized and undoes (a, b) on every displacement (compose_comm, compose_assoc, boost_identity, compose_inverse, boost_inverse). (2) The Doppler factor k = a + b multiplies under composition (doppler_compose); for a normalized pair k(a - b) = 1, so k is nonzero and a - b = 1/k (doppler_times_conjugate, doppler_ne_zero, conjugate_eq_inv). (3) Every nonzero rational k gives the normalized pair ((k + 1/k)/2, (k - 1/k)/2) with Doppler factor k, and every normalized pair is that pair for its own k (fromDoppler_normalized, fromDoppler_doppler, eq_fromDoppler, doppler_injective): the normalized rational boosts are the multiplicative group of nonzero rationals, with composition read as multiplication of k. (4) Positive k gives positive a (time direction kept) and positive factors are closed under composition (fromDoppler_time_positive, doppler_compose_pos). (5) The 3/5 boost of DER-9708 has k = 2, and composed with itself gives (17/8, 15/8), speed 15/17 (three_fifths_doppler, three_fifths_twice). A Rust mirror finds every normalized pair in lowest terms with denominator at most 24 and numerators at most 80 by integer search, independently of the k formula, and checks on it the faithful k label, the group laws, the composite map against applying both maps on a rational grid, exact velocity addition v12 (1 + v1 v2) = v1 + v2, and negative controls. Not derived here: the interval, the clock law, the value of c, or why boosts are linear; the converse (positive a forces positive k) is checked in Rust only; eight statement mutations fail to compile.
  *Terms required*: `S0_lean_core_host`, `lorentzian_interval_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `OWE-10600` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The interval, boost form and normalization are supplied terms (lorentzian_interval_terms).*
  - `DER-9708` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *RationalLorentzBoost (boost, squaredInterval) is imported; DER-12600 studies the boosts themselves.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.RationalBoostGroup` (`lean4/WitnessedDifference/RationalBoostGroup.lean`) and Rust implementation `code/rust/src/checks/checks_g02/src/rational_boost_group.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `lorentzian_interval_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/RationalBoostGroup.lean (imports RationalLorentzBoost, DER-9708; constructive rationals of FiniteHermitianization; c = 1; Milestone 6 sub-derivation 1). With the boost form (t, x) -> (a t - b x, a x - b t) and the normalization a^2 - b^2 = 1 supplied as terms (OWE-10600): (1) applying (c, d) then (a, b) is the boost with coefficients (ac + bd, ad + bc) (boost_comp); the normalization factor multiplies, so normalized pairs are closed (compose_norm, normalized_compose); composition is commutative and associative, (1, 0) is the identity, and (a, -b) is normalized and undoes (a, b) on every displacement (compose_comm, compose_assoc, boost_identity, compose_inverse, boost_inverse). (2) The Doppler factor k = a + b multiplies under composition (doppler_compose); for a normalized pair k(a - b) = 1, so k is nonzero and a - b = 1/k (doppler_times_conjugate, doppler_ne_zero, conjugate_eq_inv). (3) Every nonzero rational k gives the normalized pair ((k + 1/k)/2, (k - 1/k)/2) with Doppler factor k, and every normalized pair is that pair for its own k (fromDoppler_normalized, fromDoppler_doppler, eq_fromDoppler, doppler_injective): the normalized rational boosts are the multiplicative group of nonzero rationals, with composition read as multiplication of k. (4) Positive k gives positive a (time direction kept) and positive factors are closed under composition (fromDoppler_time_positive, doppler_compose_pos). (5) The 3/5 boost of DER-9708 has k = 2, and composed with itself gives (17/8, 15/8), speed 15/17 (three_fifths_doppler, three_fifths_twice). A Rust mirror finds every normalized pair in lowest terms with denominator at most 24 and numerators at most 80 by integer search, independently of the k formula, and checks on it the faithful k label, the group laws, the composite map against applying both maps on a rational grid, exact velocity addition v12 (1 + v1 v2) = v1 + v2, and negative controls. Not derived here: the interval, the clock law, the value of c, or why boosts are linear; the converse (positive a forces positive k) is checked in Rust only; eight statement mutations fail to compile.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (28)**: `boost_comp`, `compose_norm`, `normalized_compose`, `compose_comm`, `compose_assoc`, `boost_identity`, `compose_inverse`, `boost_inverse`, `doppler_compose`, `conjugate_eq_inv`, `fromDoppler_normalized`, `eq_fromDoppler`, `doppler_injective`, `fromDoppler_time_positive`, `doppler_compose_pos`, `three_fifths_twice`, `add_pos`, `compose_identity`, `doppler_mul_conjugate`, `doppler_ne_zero`, `doppler_times_conjugate`, `fromDoppler_diff`, `fromDoppler_doppler`, `fromDoppler_sum`, `identity_normalized`, ... (28 total declarations)
  - **Lean verification receipt**: `dag/derivations/09_information/rational_boost_group/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/tests/test_rational_boost_group.rs`, `code/rust/src/checks/checks_g09/tests/test_rational_boost_group_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/rational_boost_group/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `CONDITIONALLY_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-10600`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/RationalBoostGroup.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12601` · Scale is not kept: positive dilation keeps the future cone exactly and multiplies the interval by L^2

- **Code**: `CONE-DILATION-SCALE-NOT-KEPT` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `lorentzian_interval_terms`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/ConeDilation.lean (imports RationalBoostGroup, DER-12600; rationals; c = 1; one spatial dimension; Milestone 6 sub-derivation 6). On the terms of OWE-10600, with dilate L (t, x) = (L t, L x) and the future cone 0 <= t and x^2 <= t^2: (1) dilation multiplies the interval by L^2 (interval_dilate); (2) for L > 0 it keeps and reflects the future cone, so an event is in the cone iff its image is (dilate_keeps_cone, dilate_reflects_cone, dilate_cone_iff); (3) it keeps the interval of every displacement exactly when L^2 = 1 (dilate_keeps_interval_iff); (4) for L^2 != 1 it is no normalized boost, differing at (1, 0), and it commutes with every boost (dilate_not_boost, dilate_comm_boost); (5) (1, 0) and (2, 0) are both in the future cone with intervals 1 and 4, so the interval is not a function of cone membership (cone_does_not_determine_interval, interval_not_function_of_cone); (6) the fixture L = 2: 1 -> 4, -3 -> -12, and (1, 1) stays on the cone (dilation_fixture). Maps reading: the cone readout descends along dilations and boosts; the interval descends along boosts and not along dilations with L^2 != 1. A Rust mirror checks in one and two spatial dimensions, with exact rationals, the OWE-6393 fixture t = 1, x = (1, 1), L = 2 (l1 radius 2, Euclidean radius^2 2, interval -1 -> -4), cone keeping for the Euclidean and Manhattan cones and L^2 scaling on grids of 49 and 343 events and six scales, that L = -1 keeps the interval but swaps future and past, and that the two dilation-invariant cones differ at (1, (3/5, 3/5)), so dilation invariance fixes neither scale nor isotropy. Not claimed: two-dimensional statements in Lean; which scale a walk picks (6.4). Seven statement mutations fail to compile.
  *Terms required*: `S0_lean_core_host`, `lorentzian_interval_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `OWE-10600` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The interval and its cone are supplied terms (lorentzian_interval_terms).*
  - `DER-12600` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *RationalBoostGroup (Normalized, boost) is imported for dilate_not_boost and dilate_comm_boost.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ConeDilation` (`lean4/WitnessedDifference/ConeDilation.lean`) and Rust implementation `code/rust/src/checks/checks_g02/src/cone_dilation.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `lorentzian_interval_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/ConeDilation.lean (imports RationalBoostGroup, DER-12600; rationals; c = 1; one spatial dimension; Milestone 6 sub-derivation 6). On the terms of OWE-10600, with dilate L (t, x) = (L t, L x) and the future cone 0 <= t and x^2 <= t^2: (1) dilation multiplies the interval by L^2 (interval_dilate); (2) for L > 0 it keeps and reflects the future cone, so an event is in the cone iff its image is (dilate_keeps_cone, dilate_reflects_cone, dilate_cone_iff); (3) it keeps the interval of every displacement exactly when L^2 = 1 (dilate_keeps_interval_iff); (4) for L^2 != 1 it is no normalized boost, differing at (1, 0), and it commutes with every boost (dilate_not_boost, dilate_comm_boost); (5) (1, 0) and (2, 0) are both in the future cone with intervals 1 and 4, so the interval is not a function of cone membership (cone_does_not_determine_interval, interval_not_function_of_cone); (6) the fixture L = 2: 1 -> 4, -3 -> -12, and (1, 1) stays on the cone (dilation_fixture). Maps reading: the cone readout descends along dilations and boosts; the interval descends along boosts and not along dilations with L^2 != 1. A Rust mirror checks in one and two spatial dimensions, with exact rationals, the OWE-6393 fixture t = 1, x = (1, 1), L = 2 (l1 radius 2, Euclidean radius^2 2, interval -1 -> -4), cone keeping for the Euclidean and Manhattan cones and L^2 scaling on grids of 49 and 343 events and six scales, that L = -1 keeps the interval but swaps future and past, and that the two dilation-invariant cones differ at (1, (3/5, 3/5)), so dilation invariance fixes neither scale nor isotropy. Not claimed: two-dimensional statements in Lean; which scale a walk picks (6.4). Seven statement mutations fail to compile.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `interval_dilate`, `nonneg_of_pos`, `mul_le_mul_left_of_nonneg`, `dilate_keeps_cone`, `dilate_reflects_cone`, `dilate_cone_iff`, `dilate_keeps_interval_iff`, `dilate_not_boost`, `dilate_comm_boost`, `cone_does_not_determine_interval`, `interval_not_function_of_cone`, `dilation_fixture`
  - **Lean verification receipt**: `dag/derivations/09_information/cone_dilation/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/tests/test_cone_dilation.rs`, `code/rust/src/checks/checks_g09/tests/test_cone_dilation_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/cone_dilation/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `CONDITIONALLY_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-10600`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/ConeDilation.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12602` · A one-component nearest-neighbour walk on Z/p, p >= 5, cannot mix: finite propagation for any taps, and unitarity leaves a phase times shift, stay or shift back

- **Code**: `SCALAR-WALK-NO-MIXING` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `declared_scalar_walk_terms`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/ScalarWalkNoMixing.lean (imports FiniteHermitianization, TFQ-0617; Gaussian rationals; Milestone 6 sub-derivation 4). On the declared architecture of OWE-10601, one amplitude per site of Z read through p-periodic data, (U f)(x) = a f(x-1) + b f(x) + c f(x+1), adjoint (U* g)(y) = conj(a) g(y+1) + conj(b) g(y) + conj(c) g(y-1): (1) for any taps, U^n f at x reads f only at x + j with |j| <= n (light_cone), and U keeps p-periodic data periodic, so the cone wraps round Z/p (walk_periodic, iter_periodic); (2) if U*U fixes the point mass at residue 0 and p >= 5, then conj(c) a = 0 and conj(b) a + conj(c) b = 0 (unitary_coefficients); (3) hence at most one of a, b, c is nonzero (at_most_one_term, no_mixing) and the survivor has squared norm 1 (surviving_norm): U is a phase times the shift, the stay map or the shift back; (4) for the shift U^n f (x) = a^n f(x - n) (pure_shift_iter), so every amplitude moves at one speed. A Rust mirror checks exactly: over 17 Gaussian-rational tap values (4913 triples) exactly 24 walks are unitary on Z/5 and on Z/7 and all are single-term; on Z/3 the real circulant (2/3, -1/3, 2/3) is orthogonal with three taps; on Z/4 the taps a = (1+i)/2, c = (1-i)/2 are unitary (and not on Z/5); single-term walks move a point mass at speed 1, 0 or -1; a two-component coined walk with coin [[3/5, 4/5], [-4/5, 3/5]] on Z/11 keeps mass and spreads inside radius n (positive control); a non-unitary walk on Z/31 stays inside radius n. So nontrivial mixing needs extra components or another declared architecture. Not claimed: any link from the cone |j| <= n to the Lorentzian interval (OWE-10600) or a scale; the two-component walk in Lean. Seven statement mutations fail to compile.
  *Terms required*: `S0_lean_core_host`, `declared_scalar_walk_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `OWE-10601` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The carrier, update, norm and distance are declared terms (declared_scalar_walk_terms).*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *FiniteHermitianization (GaussianRat, gnorm, gnorm_mul, gnorm_eq_zero_iff) is imported for the amplitudes.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ScalarWalkNoMixing` (`lean4/WitnessedDifference/ScalarWalkNoMixing.lean`) and Rust implementation `code/rust/src/checks/checks_g02/src/scalar_walk_no_mixing.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `declared_scalar_walk_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/ScalarWalkNoMixing.lean (imports FiniteHermitianization, TFQ-0617; Gaussian rationals; Milestone 6 sub-derivation 4). On the declared architecture of OWE-10601, one amplitude per site of Z read through p-periodic data, (U f)(x) = a f(x-1) + b f(x) + c f(x+1), adjoint (U* g)(y) = conj(a) g(y+1) + conj(b) g(y) + conj(c) g(y-1): (1) for any taps, U^n f at x reads f only at x + j with |j| <= n (light_cone), and U keeps p-periodic data periodic, so the cone wraps round Z/p (walk_periodic, iter_periodic); (2) if U*U fixes the point mass at residue 0 and p >= 5, then conj(c) a = 0 and conj(b) a + conj(c) b = 0 (unitary_coefficients); (3) hence at most one of a, b, c is nonzero (at_most_one_term, no_mixing) and the survivor has squared norm 1 (surviving_norm): U is a phase times the shift, the stay map or the shift back; (4) for the shift U^n f (x) = a^n f(x - n) (pure_shift_iter), so every amplitude moves at one speed. A Rust mirror checks exactly: over 17 Gaussian-rational tap values (4913 triples) exactly 24 walks are unitary on Z/5 and on Z/7 and all are single-term; on Z/3 the real circulant (2/3, -1/3, 2/3) is orthogonal with three taps; on Z/4 the taps a = (1+i)/2, c = (1-i)/2 are unitary (and not on Z/5); single-term walks move a point mass at speed 1, 0 or -1; a two-component coined walk with coin [[3/5, 4/5], [-4/5, 3/5]] on Z/11 keeps mass and spreads inside radius n (positive control); a non-unitary walk on Z/31 stays inside radius n. So nontrivial mixing needs extra components or another declared architecture. Not claimed: any link from the cone |j| <= n to the Lorentzian interval (OWE-10600) or a scale; the two-component walk in Lean. Seven statement mutations fail to compile.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (22)**: `light_cone`, `walk_periodic`, `iter_periodic`, `delta_periodic`, `emod_ne_zero_of_pos`, `emod_ne_zero_of_neg`, `delta_zero`, `delta_pos`, `delta_neg`, `gmul_gzero`, `gmul_gone`, `gadd_gzero`, `gzero_gadd`, `walk_delta`, `unitary_coefficients`, `gnorm_conj`, `gmul_eq_zero`, `gconj_eq_zero`, `at_most_one_term`, `no_mixing`, `surviving_norm`, `pure_shift_iter`
  - **Lean verification receipt**: `dag/derivations/09_information/scalar_walk_no_mixing/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/tests/test_scalar_walk_no_mixing.rs`, `code/rust/src/checks/checks_g09/tests/test_scalar_walk_no_mixing_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/scalar_walk_no_mixing/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `CONDITIONALLY_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-10601`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/ScalarWalkNoMixing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12610` · Milestone 6.2: Finite Acyclic Walk Posets, Orthochronous Rational Boost Invariance of the Forward Cone, and Spacelike Non-Transitivity

- **Code**: `SR-CAUSAL-ORDER-CONE-INVARIANCE-AND-SPACELIKE-NONTRANSITIVITY` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `lorentzian_interval_terms`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/CausalOrder.lean, establishes bounded walk transitivity and rank-increasing acyclicity vs three-step cyclic self-loops on finite step graphs, and on the supplied (1+1) rational Lorentzian terms OWE-10600 checks lightcone interval factorization, strict partial order laws and orthochronous rational boost invariance of timelikeLt, spacelike non-transitivity ((0,0) to (1,2) to (2,0)), and coordinate-time order reversal on spacelike pairs under the (5/4, 3/4) boost.
  *Terms required*: `S0_lean_core_host`, `lorentzian_interval_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `OWE-10600` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lorentzian interval and boost terms (lorentzian_interval_terms).*
  - `DER-12600` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *CausalOrder imports RationalBoostGroup.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.CausalOrder` (`lean4/WitnessedDifference/CausalOrder.lean`) and Rust implementation `code/rust/src/spine/information/causal_order.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `lorentzian_interval_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/CausalOrder.lean, establishes bounded walk transitivity and rank-increasing acyclicity vs three-step cyclic self-loops on finite step graphs, and on the supplied (1+1) rational Lorentzian terms OWE-10600 checks lightcone interval factorization, strict partial order laws and orthochronous rational boost invariance of timelikeLt, spacelike non-transitivity ((0,0) to (1,2) to (2,0)), and coordinate-time order reversal on spacelike pairs under the (5/4, 3/4) boost.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (20)**: `strictPoset_asymmetric`, `band_iff`, `reachIn_trans`, `reachIn_increases_rank`, `acyclic_rank_irrefl`, `cyclic_three_step_self_loop`, `q_add_pos`, `q_lt_irrefl`, `q_sub_pos_iff`, `q_lt_trans`, `interval_lightcone_factor`, `timelikeLt_irrefl`, `timelikeLt_trans`, `timelikeLt_implies_time_lt_and_pos_interval`, `boost_lightcone_scale`, `boost_preserves_timelikeLt`, `spacelike_symm`, `boost_preserves_spacelike`, `spacelike_not_transitive`, `spacelike_time_order_reverses`
  - **Lean verification receipt**: `dag/derivations/09_information/causal_order/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_relativity_m6_m7.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_12610_special_relativity_slices.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `CONDITIONALLY_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-10600`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/CausalOrder.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12611` · Milestone 6.3: Exact Bipartite Marginal No-Signalling, Local Product CHSH Bound, PR-Box Separation, and Signalling Control

- **Code**: `SR-BIPARTITE-NO-SIGNALLING-CORE-AND-PR-BOX-SEPARATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/NoSignallingCore.lean, formalizes unnormalized integer bipartite correlation boxes with uniform setting total D > 0, checks that local product strategies satisfy Alice and Bob marginal no-signalling and obey CHSH <= 2 D across all 16 deterministic tables, checks that the Popescu-Rohrlich box satisfies no-signalling while attaining CHSH = 4 D, and exhibits an explicit signalling box violating Alice marginal independence.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.NoSignallingCore` (`lean4/WitnessedDifference/NoSignallingCore.lean`) and Rust implementation `code/rust/src/spine/information/no_signalling_core.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/NoSignallingCore.lean, formalizes unnormalized integer bipartite correlation boxes with uniform setting total D > 0, checks that local product strategies satisfy Alice and Bob marginal no-signalling and obey CHSH <= 2 D across all 16 deterministic tables, checks that the Popescu-Rohrlich box satisfies no-signalling while attaining CHSH = 4 D, and exhibits an explicit signalling box violating Alice marginal independence.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (14)**: `sumRange_add`, `sumRange_mul_left`, `sumRange_mul_right`, `sumRange_swap`, `sumRange_congr`, `checkNoSignalling_sound`, `product_is_noSignalling`, `add_noSignalling`, `scale_noSignalling`, `local_bob_kernel_marginal`, `local_bob_kernel_preserves_alice_ns`, `coinTable_noSignalling_not_product`, `prTable_exceeds_all_deterministic`, `sigTable_refused`
  - **Lean verification receipt**: `dag/derivations/09_information/no_signalling_core/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_relativity_m6_m7.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_12610_special_relativity_slices.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/NoSignallingCore.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12612` · Milestone 6.5: Exact 2D Causal-Diamond Myrheim-Meyer Ordering Fraction, Tie-Reporting Dimension Classifier, Hasse Cover, and Mobius Inversion

- **Code**: `SR-MYRHEIM-MEYER-DIAMOND-ORDERING-FRACTION-AND-HASSE-COVER` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In lean4/WitnessedDifference/MyrheimMeyer.lean, establishes for every n >= 2 that the n x n two-dimensional causal diamond (N = n^2 vertices) has exact ordering fraction (n + 3) / (2 (n + 1)) (diamond_ordering_fraction), bounded in (1/2, 3/4) for all n >= 4 (diamond_bounds_of_ge4), so the tie-reporting rational classifier against [1, 1/2, 8/35, 1/10] yields [1] at n = 2, the exact tie [1, 2] at n = 3, and [2] for n >= 4; also checks unique Hasse cover generation and minimality and 2 x 2 diamond Mobius inversion.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *MyrheimMeyer imports FiniteHermitianization Q.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.MyrheimMeyer` (`lean4/WitnessedDifference/MyrheimMeyer.lean`) and Rust implementation `code/rust/src/spine/information/myrheim_meyer.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean4/WitnessedDifference/MyrheimMeyer.lean, establishes for every n >= 2 that the n x n two-dimensional causal diamond (N = n^2 vertices) has exact ordering fraction (n + 3) / (2 (n + 1)) (diamond_ordering_fraction), bounded in (1/2, 3/4) for all n >= 4 (diamond_bounds_of_ge4), so the tie-reporting rational classifier against [1, 1/2, 8/35, 1/10] yields [1] at n = 2, the exact tie [1, 2] at n = 3, and [2] for n >= 4; also checks unique Hasse cover generation and minimality and 2 x 2 diamond Mobius inversion.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (17)**: `chainWeakCount_two_mul`, `four_mul_diamondStrictCount`, `natToQ_mul`, `natToQ_ne_zero`, `two_mul_diamondTotalPairs`, `diamond_ordering_fraction`, `diamond_classifier_regimes`, `q_lt_of_sub_pos`, `diamond_bounds_of_ge4`, `band_iff`, `bor_iff`, `hasse_sub_rel`, `walkGen_sound`, `walkGen_append`, `hasse_generates_poset`, `hasse_minimal_subrelation`, `diamond2_mobius_values`
  - **Lean verification receipt**: `dag/derivations/09_information/myrheim_meyer/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_relativity_m6_m7.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/09_information/der_12610_special_relativity_slices.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `lean4/WitnessedDifference/MyrheimMeyer.lean`; no unconstructed continuum or external physical closure is claimed.
