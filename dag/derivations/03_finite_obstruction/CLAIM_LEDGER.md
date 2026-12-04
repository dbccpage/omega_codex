# Claim Ledger · Stage 03 · Finite Obstruction Calculus, Projections & Dual Witnesses

- **Folder Path**: `dag/derivations/03_finite_obstruction/`
- **Place in the Derivation**: Rung 3 (Finite Obstruction Calculus, L1 projection factors, curved derivations, dual witness certificates, and sheaf contextuality)
- **Canonical Reading Entry**: [`dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md`](der_338_hidden_chord_square.md)
- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_338_hidden_chord_square.md` in `03_finite_obstruction` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`. (concrete example: `der_338_hidden_chord_square.md`)
- **Primary DAG Claims Covered**: 91 (`DERIVED`: 21, `OWED`: 70; status details: `DERIVED_CONDITIONALLY`: 5, `DISCHARGED_PROOF_OBLIGATION`: 27, `LEAN4_AND_RUST_VERIFIED`: 14, `LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS`: 1, `OPEN_PROOF_OBLIGATION`: 43, `RUST_VERIFIED`: 1)

## File Inventory Summary

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 60 |
| `fixture` | 1 |
| `historical_archive` | 31 |
| `receipt` | 131 |
| `review` | 5 |
| `source_material` | 30 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 217 |
| `historical_intake` | 7 |
| `tfqm_pinned` | 34 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/03_finite_obstruction/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `DER-338` · Equal Repair Cost and Observation Sufficiency on the Hidden Chord-Square

- **Code**: `WDP-BINARY-HIDDEN-CHORD-REPAIR-OBSERVATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  Fix four visible outer labels and an editable-edge mask on the binary chord-square of DER-342. The two chord completions have the same finite minimum exactly when their visible side parities differ and each face has an editable outer edge, in which case both minima are one. Cost counts flips among subsets of the permitted edges. No fixed edit repairs both completions. If both completions are feasible, a deterministic minimum-edit policy using a supplied report with decidable equality exists exactly when the report distinguishes the completions. The chord and either full face parity each supply one sufficient bit, while the outer parity is constant across the pair. The report is supplied before the edit, with no feedback or acquisition cost specified. Direct Rust vertex-label search verifies all 512 visible-label and mask pairs and both completions of each pair. The live Lean comparison agrees on every complete minimum-edit set. Both completions are feasible on 392 pairs, exactly one on 104 and neither on 16. There are 144 equal finite minima, all of cost one.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `DER-342` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuse the binary face criterion, editable-edge repair semantics and attainment at the exact cost. The two completions differ only in the hidden chord label.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core supplies the host logic.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The declared additive cost counts flipped edges as in DER-342.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.HiddenChordSquare` (`fm/lean/Math/WitnessedDifference/HiddenChordSquare.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: Fix four visible outer labels and an editable-edge mask on the binary chord-square of DER-342. The two chord completions have the same finite minimum exactly when their visible side parities differ and each face has an editable outer edge, in which case both minima are one. Cost counts flips among subsets of the permitted edges. No fixed edit repairs both completions. If both completions are feasible, a deterministic minimum-edit policy using a supplied report with decidable equality exists exactly when the report distinguishes the completions. The chord and either full face parity each supply one sufficient bit, while the outer parity is constant across the pair. The report is supplied before the edit, with no feedback or acquisition cost specified. Direct Rust vertex-label search verifies all 512 visible-label and mask pairs and both completions of each pair. The live Lean comparison agrees on every complete minimum-edit set. Both completions are feasible on 392 pairs, exactly one on 104 and neither on 16. There are 144 equal finite minima, all of cost one.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `completion_defect`, `outer_parity_same`, `equal_finite_cost_iff`, `no_common_edit`, `observation_resolves_iff`, `one_bit_observations`, `isMinimumEdit_spec`, `cost_table`, `exists_minimum_edit`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/evidence/lean_receipts/HiddenChordSquare.verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g08/tests/test_editable_chord_square.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/HiddenChordSquare.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-339` · Least Worst-Case Observation Cost for Hidden-Chord Repair

- **Code**: `WDP-BINARY-PRICED-HIDDEN-CHORD-REPAIR` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  For a fixed visible record and mask in DER-338, assume both hidden chord completions have a finite minimum edit. A deterministic finite adaptive tree may read the chord or either full face parity at independently supplied natural-number prices. The reads leave the state fixed and leaf edits must be minimum for every completion that reaches them. The least worst-case summed read price is the minimum of the three prices, attained by one cheapest read followed by a minimum edit. Each path of any correct tree pays at least that price, including trees with repeated reads. PricedObservation.adaptiveOpt yields the same value by a correctness equivalence. If both minimum edit costs are one and a flip costs one in the read-price unit, the minimum worst-case total increases by one. Rust direct vertex-label search supplies the minimum edit sets, and independent adaptive policy search agrees with the price formula and tied cheapest first reads on 10584 cases: 392 feasible pairs times 27 positive price triples. The other 120 pairs fail the two-feasible policy boundary. A live Lean check also compares the generic optimum with Rust for 27 triples on the equal-cost fixture.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `DER-338` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Use disjoint successful edit sets, feasibility, and the sufficiency of each of the three separating observations.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core supplies the host logic.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Each instrument has a supplied price, summed over reads along each execution path.*
  - `DER-340` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The generic tree, correctness, and adaptive optimum specialize via repairCorrect_iff_correct and adaptiveOpt_eq_cheapest.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.PricedHiddenChordSquare` (`fm/lean/Math/WitnessedDifference/PricedHiddenChordSquare.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: For a fixed visible record and mask in DER-338, assume both hidden chord completions have a finite minimum edit. A deterministic finite adaptive tree may read the chord or either full face parity at independently supplied natural-number prices. The reads leave the state fixed and leaf edits must be minimum for every completion that reaches them. The least worst-case summed read price is the minimum of the three prices, attained by one cheapest read followed by a minimum edit. Each path of any correct tree pays at least that price, including trees with repeated reads. PricedObservation.adaptiveOpt yields the same value by a correctness equivalence. If both minimum edit costs are one and a flip costs one in the read-price unit, the minimum worst-case total increases by one. Rust direct vertex-label search supplies the minimum edit sets, and independent adaptive policy search agrees with the price formula and tied cheapest first reads on 10584 cases: 392 feasible pairs times 27 positive price triples. The other 120 pairs fail the two-feasible policy boundary. A live Lean check also compares the generic optimum with Rust for 27 triples on the equal-cost fixture.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (21)**: `read_separates`, `repairCorrect_iff_correct`, `readOnce_has_decoder`, `readOnce_correct`, `readOnce_cost`, `every_repair_policy_pays`, `cheapest_adaptive_policy`, `adaptiveOpt_eq_cheapest`, `equal_unit_total_optimum`, `both_mem`, `cheapest_attained`, `cheapest_le`, `common_edit_forces_equal`, `fiber_eq_both`, `instrument_cases`, `minimum_choices`, `price_le_path`, `read_injective`, `state_cases`, `states_eq_both`, `strategy_cost_eq_wc`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/evidence/lean_receipts/PricedHiddenChordSquare.verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g08/tests/test_editable_chord_square.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/der_339_priced_hidden_chord_square.md`, `dag/derivations/03_finite_obstruction/der_340_priced_observation.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/PricedHiddenChordSquare.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-340` · Finite Priced Observation

- **Code**: `WDP-FINITE-PRICED-OBSERVATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  For a finite state set and finite shelf of deterministic state-preserving measurements with natural-number prices, a fixed suite suffices exactly when it hits the separating set of every equal-report, different-answer pair. The minimum fixed cost is the least sum of member prices over sufficient suites. On each free-report fiber the Bellman value is the minimum worst-case summed read price over correct finite deterministic trees and is attained when finite. The report-first adaptive optimum is the maximum of the fiber optima and is at most the fixed optimum. Both optima are finite exactly when no equal-report, different-answer pair is indistinguishable by the entire shelf. Positive common price scaling preserves the rational costs and optimal choices. Lean establishes these claims. Rust checks the source receipt, statement digests and proof mutations. OBL-04 is closed for the declared finite scope. The Anomalon comparison archived in PR #97 reports zero disagreements on 376,306 instances across F, H and three named witnesses, with Fano evaluated for fixed suites only. The pinned mutation report records detection of the tie-break, max-to-min and off-by-one changes inside F and a clean run after reverting them.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core supplies the formal host.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied nonnegative instrument prices are added along each path.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `PricedObservation` (`fm/lean/Math/InformationTheory/PricedObservation.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: For a finite state set and finite shelf of deterministic state-preserving measurements with natural-number prices, a fixed suite suffices exactly when it hits the separating set of every equal-report, different-answer pair. The minimum fixed cost is the least sum of member prices over sufficient suites. On each free-report fiber the Bellman value is the minimum worst-case summed read price over correct finite deterministic trees and is attained when finite. The report-first adaptive optimum is the maximum of the fiber optima and is at most the fixed optimum. Both optima are finite exactly when no equal-report, different-answer pair is indistinguishable by the entire shelf. Positive common price scaling preserves the rational costs and optimal choices. Lean establishes these claims. Rust checks the source receipt, statement digests and proof mutations. OBL-04 is closed for the declared finite scope. The Anomalon comparison archived in PR #97 reports zero disagreements on 376,306 instances across F, H and three named witnesses, with Fano evaluated for fixed suites only. The pinned mutation report records detection of the tie-break, max-to-min and off-by-one changes inside F and a clean run after reverting them.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (99)**: `fin_le_fin`, `le_inf`, `le_refl`, `le_trans`, `inf_le`, `natMax_le_iff`, `le_natMax`, `natMax_mem`, `maxList_le_iff`, `le_maxList`, `maxList_ne_inf`, `maxList_attained`, `minList_le`, `minList_attained`, `minList_eq_inf`, `exists_of_all_false`, `mem_states`, `mem_shelf`, `qconst_iff`, `not_qconst_ne_nil`, `mem_branch`, `splits_iff`, `branch_shorter`, `branch_eq_self`, `sufficient_iff_hits`, ... (99 total declarations)
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/lean_receipts/priced_observation_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/priced_observation_digests.rs`, `code/rust/src/checks/checks_g09/tests/test_priced_observation_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/der_340_priced_observation.md`, `dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation.md`, `dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation_statement_digests.json`, `dag/derivations/03_finite_obstruction/der_340/evidence/anomalon/observation_cost_pilot.obl04_record.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/InformationTheory/PricedObservation.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-342` · Exact Repair with Editable Edges on the Binary Chord-Square

- **Code**: `WDP-BINARY-EDITABLE-CHORD-SQUARE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  Specializes DER-133 to binary edge labels and a supplied editable-edge mask. The task is to reach an assignment with a natural section, the comparison class is all subsets of editable edges, and cost is the number of edges flipped. Both face defects vanish exactly when a section exists. A nonzero defect costs one if its type is available, two if its type is unavailable but the other two types are available, and is infeasible otherwise. Every finite minimum is attained. Both faces admit separate repairs without a common repair exactly when only the chord is editable and the defects differ. A two-flip example requires breaking an initially flat face on the first flip. The live Lean and Rust classifiers agree with exhaustive vertex-label search and locked-edge propagation on all 1024 assignment-mask pairs. The counts are 256, 512, 120, and 136 at costs zero, one, two, and infeasible respectively. Sixteen infeasible pairs pass both separate face checks.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `DER-133` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Specialize the declared graph, face criterion and vertex-potential construction to binary labels and a supplied mask of editable edges.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core supplies the host logic.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The declared additive cost is the number of edges flipped.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EditableChordSquare` (`fm/lean/Math/WitnessedDifference/EditableChordSquare.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: Specializes DER-133 to binary edge labels and a supplied editable-edge mask. The task is to reach an assignment with a natural section, the comparison class is all subsets of editable edges, and cost is the number of edges flipped. Both face defects vanish exactly when a section exists. A nonzero defect costs one if its type is available, two if its type is unavailable but the other two types are available, and is infeasible otherwise. Every finite minimum is attained. Both faces admit separate repairs without a common repair exactly when only the chord is editable and the defects differ. A two-flip example requires breaking an initially flat face on the first flip. The live Lean and Rust classifiers agree with exhaustive vertex-label search and locked-edge propagation on all 1024 assignment-mask pairs. The counts are 256, 512, 120, and 136 at costs zero, one, two, and infeasible respectively. Sixteen infeasible pairs pass both separate face checks.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (23)**: `faceDefect_eq_flux`, `assembles_iff`, `assembles_iff_vertex_labels`, `faceDefect_applyEdit`, `repair_iff`, `minimumCost_spec`, `locallyRepairable_iff_separate_edits`, `local_false_green_iff`, `repair_requires_breaking_flat_face`, `bit_xor_le`, `can_flatten_face`, `edited_defect_zero_iff`, `face_edit`, `local_false_green_table`, `pair_permission`, `profile_cost_le`, `profile_permitted`, `realize_cost`, `realize_permitted`, `realize_profile`, `reduced_attains`, `reduced_lower_bound`, `xor_zero_iff`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/evidence/lean_receipts/EditableChordSquare.verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g08/tests/test_editable_chord_square.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/der_342_editable_chord_square.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/EditableChordSquare.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9159` · Signed reconstruction and positive joint feasibility

- **Code**: `SIGNED-MARGINAL-RECONSTRUCTION-POSITIVITY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied binary two-setting report, a signed section reproduces all reported moments after the declared scaling. On the supplied isotropic CHSH family with visibility p/d between zero and one and d positive, the minimum negative mass of normalized signed extensions is max(0,p/d-1/2), attained by the signed section, and a nonnegative joint exists exactly when 2p is at most d. For an all-correlations-one report the canonical signed section has negative mass 3/8 but the same report has a nonnegative joint. The scope is finite signed weights at a common integer scale.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and supplied finite report carrier and scale.*
  - `DER-164` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Extends the integer-scale negative-mass comparison to a symbolic one-parameter CHSH family and reuses the existing exact LP comparison.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.SignedBellReconstruction` (`fm/lean/Math/WitnessedDifference/SignedBellReconstruction.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied binary two-setting report, a signed section reproduces all reported moments after the declared scaling. On the supplied isotropic CHSH family with visibility p/d between zero and one and d positive, the minimum negative mass of normalized signed extensions is max(0,p/d-1/2), attained by the signed section, and a nonnegative joint exists exactly when 2p is at most d. For an all-correlations-one report the canonical signed section has negative mass 3/8 but the same report has a nonnegative joint. The scope is finite signed weights at a common integer scale.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (14)**: `deterministic_chsh`, `binary_cell_from_moments`, `report_section`, `chsh_from_report`, `isotropic_minimum`, `isotropic_positive_iff`, `section_negativity_need_not_be_minimal`, `bound`, `cost_nonneg`, `cost_zero_iff`, `isotropic_section_exact`, `optimal_negative_mass`, `section_cost`, `section_reports`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/signed_bell_reconstruction/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/test_signed_bell_reconstruction.rs`, `code/rust/src/checks/checks_g03/tests/test_cf_negative_mass.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/signed_bell_reconstruction/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/SignedBellReconstruction.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9160` · Positive joint feasibility for noisy triangle marginals

- **Code**: `NOISY-TRIANGLE-POSITIVE-JOINT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For three supplied binary edge tables with uniform single marginals and disagreement probabilities p/d, q/d and r/d, with d positive, one nonnegative joint exists exactly when the three triangle inequalities hold and p+q+r is at most 2d. The common scale is 4d. The full-support report p=q=r=3 and d=4 is infeasible. Rust compares the criterion with direct complementary-assignment enumeration on 783 bounded triples.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and the supplied three-variable report carrier and scale.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.NoisyTriangleMarginals` (`fm/lean/Math/WitnessedDifference/NoisyTriangleMarginals.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For three supplied binary edge tables with uniform single marginals and disagreement probabilities p/d, q/d and r/d, with d positive, one nonnegative joint exists exactly when the three triangle inequalities hold and p+q+r is at most 2d. The common scale is 4d. The full-support report p=q=r=3 and d=4 is infeasible. Rust compares the criterion with direct complementary-assignment enumeration on 783 bounded triples.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `triangle_glues_iff`, `even_vertex_parity`, `positive_joint_iff`, `full_support_does_not_imply_positive_lift`, `canonical_reports`, `distribution_facets`, `expanded_positive`, `expanded_reports`, `reports_determine_atoms`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/noisy_triangle_marginals/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_noisy_triangle_marginals.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/noisy_triangle_marginals/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/NoisyTriangleMarginals.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9161` · Shared-boundary feasibility for isotropic Bell fragments

- **Code**: `BELL-FRAGMENT-BOUNDARY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For supplied isotropic binary Bell reports of visibility p/d, with d positive and 0 <= p <= d, the two uniform-single triple reconstructions have shared-correlation intervals [2p-d,d] and [-d,d-2p] at numerator t. A common boundary exists exactly when 2p <= d, equivalently some nonnegative four-bit joint realizes the original reports. At p/d=3/5 each fragment is separately feasible with full-support pair tables, but the intervals are disjoint. Rust checks 502 fragment comparisons and 27 exact primal/dual LP baselines.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host, supplied binary variables, uniform singles and reconstruction interface.*
  - `DER-9160` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Specializes the positive triangle criterion to the two Alice fragments.*
  - `DER-9159` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Identifies the common-boundary threshold with positive four-bit report feasibility.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.BellFragmentBoundary` (`fm/lean/Math/WitnessedDifference/BellFragmentBoundary.lean`) and Rust implementation `code/rust/src/checks/checks_g03/src/cf_negative_mass.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For supplied isotropic binary Bell reports of visibility p/d, with d positive and 0 <= p <= d, the two uniform-single triple reconstructions have shared-correlation intervals [2p-d,d] and [-d,d-2p] at numerator t. A common boundary exists exactly when 2p <= d, equivalently some nonnegative four-bit joint realizes the original reports. At p/d=3/5 each fragment is separately feasible with full-support pair tables, but the intervals are disjoint. Rust checks 502 fragment comparisons and 27 exact primal/dual LP baselines.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `first_fragment_interval`, `second_fragment_interval`, `common_boundary_iff`, `common_boundary_iff_positive_joint`, `separate_feasibility_loses_compatibility`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/bell_fragment_boundary/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/test_bell_fragment_boundary.rs`, `code/rust/src/checks/checks_g03/tests/test_bell_fragment_boundary_lp.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/bell_fragment_boundary/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/BellFragmentBoundary.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9162` · Generator freedom and calibrated transport identifiability

- **Code**: `TRANSPORT-IDENTIFIABILITY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied rational plane and proper orthogonal integer transport, every unit rational pair defines a representation and its generator determines all integer values. Relative transport at totals 2 and 3 equals the free generator. A calibrated first component 3/5 leaves exactly the rotations (3/5,4/5) and (3/5,-4/5); their first-component histories agree at every integer. A signed second component in a fixed calibrated reference resolves the branch and determines the representation. Passive reflection carries the references too. The carrier, composition, record-to-operation binding and calibration are supplied; OWE-05 and IMG-03 remain open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the checked constructive rational quotient and Gaussian-rational multiplication, conjugation and norm in FiniteHermitianization.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Requires the supplied Lean core host; the rational carrier, proper orthogonality, composition and calibrated readouts are explicit premises, not consequences of receipt.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.TransportIdentifiability` (`fm/lean/Math/WitnessedDifference/TransportIdentifiability.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied rational plane and proper orthogonal integer transport, every unit rational pair defines a representation and its generator determines all integer values. Relative transport at totals 2 and 3 equals the free generator. A calibrated first component 3/5 leaves exactly the rotations (3/5,4/5) and (3/5,-4/5); their first-component histories agree at every integer. A signed second component in a fixed calibrated reference resolves the branch and determines the representation. Passive reflection carries the references too. The carrier, composition, record-to-operation binding and calibration are supplied; OWE-05 and IMG-03 remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (38)**: `rotation_ext`, `multiply_assoc`, `multiply_comm`, `identity_multiply`, `multiply_identity`, `inverse_inverse`, `inverse_multiply`, `inverse_identity`, `multiply_inverse`, `inverse_left`, `multiply_right_cancel`, `power_zero`, `power_one`, `power_step`, `recurrence_unique`, `power_add`, `generator_freedom`, `generator_determines_transport`, `same_generator_same_transport`, `transport_reverse`, `relative_transport`, `relative_two_three`, `calibrated_branches`, `signed_component_resolves`, `both_components_determine_transport`, ... (38 total declarations)
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/transport_identifiability/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_transport_identifiability.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/transport_identifiability/README.md`, `dag/derivations/03_finite_obstruction/der_9162_transport_identifiability.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/TransportIdentifiability.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9163` · Finite reconstruction certificate soundness

- **Code**: `RECONSTRUCTION-CERTIFICATE-SOUNDNESS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  An accepted finite rational certificate supplies a symmetric nondegenerate bilinear form and a linear isometric spanning orbit reproducing every supplied receipt. Shift invariance follows inside the supplied window. Symmetry is independently checked; the nonsymmetric counterexample is rejected for every witness. Positive and indefinite examples are accepted. Certificate discovery, rank-stabilization completeness, uniqueness, positivity and physical continuation are not established. Rational carriers and comparison semantics remain supplied; OWE-05 and IMG-03 remain open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the constructive rational quotient and its exact field operations; reconstructs finite sum and matrix certificate soundness.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplied Lean core host, rational carriers and comparison semantics; no derivation of the boundary mark or physical continuation.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ReconstructionCertificate` (`fm/lean/Math/WitnessedDifference/ReconstructionCertificate.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: An accepted finite rational certificate supplies a symmetric nondegenerate bilinear form and a linear isometric spanning orbit reproducing every supplied receipt. Shift invariance follows inside the supplied window. Symmetry is independently checked; the nonsymmetric counterexample is rejected for every witness. Positive and indefinite examples are accepted. Certificate discovery, rank-stabilization completeness, uniqueness, positivity and physical continuation are not established. Rational carriers and comparison semantics remain supplied; OWE-05 and IMG-03 remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (29)**: `sum_congr`, `sum_zero`, `sum_add`, `sum_mul`, `mul_sum`, `sum_swap`, `sum_delta`, `dot_congr`, `dot_basis`, `mv_ident`, `mv_add`, `mv_smul`, `mv_mm`, `dot_transpose`, `form_symm`, `form_isometry`, `form_nondegenerate`, `check_iff`, `certificate_sound`, `accepted_shift_invariant`, `form_add_left`, `form_smul_left`, `form_add_right`, `form_smul_right`, `nonsymmetric_rejected`, ... (29 total declarations)
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/reconstruction_certificate/evidence/lean.json`
  - **Executable Rust checks (3)**: `code/rust/src/reconstruction_certificate.rs`, `code/rust/tests/port/reconstruction_certificate.rs`, `code/rust/tests/reconstruction_certificate.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/reconstruction_certificate/README.md`, `dag/derivations/03_finite_obstruction/der_9163_reconstruction_certificate.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/ReconstructionCertificate.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9164` · Rational form transport and the coordinate square criterion

- **Code**: `RATIONAL-FORM-TRANSPORT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied rational c, the transport T=[[0,-1],[1,2c]] preserves the form H=[[1,c],[c,1]], which is positive definite when c^2 < 1. A rational S with S^T S=H exists exactly when 1-c^2 is a rational square, and then S carries T to the rational rotation (c,s). At c=1/2 no such S exists, though T is an integer matrix of order six. The form, transport and coordinate notion are supplied. Rust checks the identities on 979 rationals, the 25 square cases and an independent bounded search.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host; the form, the transport and the coordinate notion are supplied premises.*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the checked constructive rational quotient, its order lemmas and the rat_ring normalizer of FiniteHermitianization.*
  - `TFQ-0661` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the checked mod-three descent to exclude a rational square root of 3/4.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.RationalFormTransport` (`fm/lean/Math/WitnessedDifference/RationalFormTransport.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied rational c, the transport T=[[0,-1],[1,2c]] preserves the form H=[[1,c],[c,1]], which is positive definite when c^2 < 1. A rational S with S^T S=H exists exactly when 1-c^2 is a rational square, and then S carries T to the rational rotation (c,s). At c=1/2 no such S exists, though T is an integer matrix of order six. The form, transport and coordinate notion are supplied. Rust checks the identities on 979 rationals, the 25 square cases and an independent bounded search.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (21)**: `mat_ext`, `sq_nonneg`, `sq_pos`, `pos_add_nonneg`, `le_of_lt`, `gap_pos`, `quad_split`, `form_positive_definite`, `transport_preserves_form`, `transport_square`, `transport_det`, `det_sq_gram`, `triangular_realizes`, `realization_iff_square`, `triangular_intertwines`, `orthogonal_shape_forces_square`, `no_rational_root_three_quarters`, `half_has_no_realization`, `half_transport_cube`, `transport_recurrence`, `three_fifths_square_case`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/rational_form_transport/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_rational_form_transport.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/rational_form_transport/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/RationalFormTransport.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9165` · Boundary-preserving gluing of the Bell fragments

- **Code**: `BELL-FRAGMENT-GLUING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For the supplied DER-9161 fragments and any shared B0/B1 numerator t, the conditional-independence gluing P0*P1/M, with zero where M vanishes, is the four-bit joint d+p*chsh+t*b0*b1 at scale 16d. It has the isotropic report and shared moment 16t, and is nonnegative exactly when 2p-d <= t <= d-2p. Two pointwise facets give the converse, so both fragments accept t exactly when a nonnegative joint keeps t. Rust checks 524 parameter triples and arbitrary fragment witnesses.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host, the supplied binary variables, uniform singles and the reconstruction interface of DER-9161.*
  - `DER-9161` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Closes the stated arbitrary-boundary gap: for each shared value t the two fragments glue to a nonnegative joint exactly on the common interval.*
  - `DER-9159` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The glued joint is the signed section plus the shared character and is compared through the same report.*
  - `DER-9160` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The explicit fragments satisfy the triangle FullReports predicate used by DER-9161.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.BellFragmentGluing` (`fm/lean/Math/WitnessedDifference/BellFragmentGluing.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For the supplied DER-9161 fragments and any shared B0/B1 numerator t, the conditional-independence gluing P0*P1/M, with zero where M vanishes, is the four-bit joint d+p*chsh+t*b0*b1 at scale 16d. It has the isotropic report and shared moment 16t, and is nonnegative exactly when 2p-d <= t <= d-2p. Two pointwise facets give the converse, so both fragments accept t exactly when a nonnegative joint keeps t. Rust checks 524 parameter triples and arbitrary fragment witnesses.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `glued_report`, `glued_boundary`, `glued_nonneg_iff`, `boundary_bounds`, `boundary_preserving_joint`, `fragments_iff_boundary_preserving_joint`, `frag_first_reports`, `frag_second_reports`, `glued_marginals`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/bell_fragment_gluing/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_bell_fragment_gluing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/bell_fragment_gluing/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/BellFragmentGluing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9166` · Exact negative mass of a triangle

- **Code**: `TRIANGLE-NEGATIVE-MASS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For three supplied binary edge tables with uniform singles and disagreement numerators p, q, r over d, the minimum negative mass of a normalized signed joint is max(0, p+q+r-2d, p-q-r, q-p-r, r-p-q)/(2d). The lower bound uses only the total and the three disagreement counts; splitting each antipodal class mass equally attains it. The report p=q=r=3, d=4 costs 1/8. Rust independently minimizes over the whole one-parameter solution line on 4,355 instances.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and the supplied three-variable report carrier and scale.*
  - `DER-9160` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Extends the positive-joint criterion to the exact minimum negative mass; zero exactly on that criterion.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.TriangleNegativeMass` (`fm/lean/Math/WitnessedDifference/TriangleNegativeMass.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For three supplied binary edge tables with uniform singles and disagreement numerators p, q, r over d, the minimum negative mass of a normalized signed joint is max(0, p+q+r-2d, p-q-r, q-p-r, r-p-q)/(2d). The lower bound uses only the total and the three disagreement counts; splitting each antipodal class mass equally attains it. The report p=q=r=3, d=4 costs 1/8. Rust independently minimizes over the whole one-parameter solution line on 4,355 instances.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `class_counts`, `class_lower_bound`, `canonical_full_reports`, `canonical_cost`, `lower_bound`, `triangle_negative_mass_minimum`, `bound_closed_form`, `bound_zero_iff`, `three_quarters_triangle`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/triangle_negative_mass/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_triangle_negative_mass.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/triangle_negative_mass/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/TriangleNegativeMass.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-11100` · Tally ladder: exact gluing of two- and three-run tallies of the isotropic Bell report, and the cap 2p^2 < d^2 at every number of runs N >= 1

- **Code**: `TALLY-LADDER` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For the isotropic report c,c,c,-c with c=p/d (0<=p, 0<d), a reader who keeps only the tallies of N independent runs asks for one nonnegative joint of the four tallies whose pair tables are exactly the N-fold convolutions of the single-run table. At N=2 the tallies glue iff p^2+4pd<=3d^2 (c<=sqrt7-2): necessity is the integer certificate 2*#{contexts with (a,b) != (0,0)} - S >= 0 on all 81 assignments, sufficiency two explicit symmetric joint families. At N=3 the tallies glue iff p^3+3pd^2<=2d^3 (c^3+3c<=2): necessity is CHSH on majority votes, sufficiency two explicit symmetric joints at eight times the table scale, nonnegative for 2p<=d and for d<=2p under the cap. At every N>=1 (tables built from all 4^N run lists, any integer p) gluing forces 2p^2<d^2: pairing (dA0-p(B0+B1))^2+(dA1-p(B0-B1))^2 with the tables gives 2R(d^2-2p^2) with R>0 the second moment of a tally, and d^2=2p^2 has no integer solution with d != 0, so every gluing rational c is below 1/sqrt2; N>=1 is needed, since at zero runs every report glues. The N-run tables vanish on wrong-parity cells, so a nonnegative joint on {-N..N}^4 lives on the right-parity grid, and with the hypothesis of that cap read at (4d,4p) for N=2 and at (2d,2p) for N=3 the tallies glue iff p^2+4pd<=3d^2, respectively iff p^3+3pd^2<=2d^3. So 3/5 glues at two runs and is refused at three, and 13/20 is refused at two although 2*13^2<20^2. Receipts: independent repetition inside each context, one positive joint, integer scaling; no Gaussian, limit, reals or inner product. Not claimed: that the supremum of gluing c at a given N>=4 is strictly below 1/sqrt2, the exact ladder value for N>=4, attainment of the maximum over real c, or the limit of the ladder as N grows (open).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host, the supplied isotropic report, independent repetition inside each context and integer scaling.*
  - `DER-9165` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Climbs the single-run gluing rung 2p <= d to two and three runs: the same question asked of tallies.*
  - `DER-9161` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Same isotropic report, contexts and sign convention; the two-run cap is strictly above the single-run boundary and strictly below 2p^2 <= d^2.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.TallyLadder` (`fm/lean/Math/WitnessedDifference/TallyLadder.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For the isotropic report c,c,c,-c with c=p/d (0<=p, 0<d), a reader who keeps only the tallies of N independent runs asks for one nonnegative joint of the four tallies whose pair tables are exactly the N-fold convolutions of the single-run table. At N=2 the tallies glue iff p^2+4pd<=3d^2 (c<=sqrt7-2): necessity is the integer certificate 2*#{contexts with (a,b) != (0,0)} - S >= 0 on all 81 assignments, sufficiency two explicit symmetric joint families. At N=3 the tallies glue iff p^3+3pd^2<=2d^3 (c^3+3c<=2): necessity is CHSH on majority votes, sufficiency two explicit symmetric joints at eight times the table scale, nonnegative for 2p<=d and for d<=2p under the cap. At every N>=1 (tables built from all 4^N run lists, any integer p) gluing forces 2p^2<d^2: pairing (dA0-p(B0+B1))^2+(dA1-p(B0-B1))^2 with the tables gives 2R(d^2-2p^2) with R>0 the second moment of a tally, and d^2=2p^2 has no integer solution with d != 0, so every gluing rational c is below 1/sqrt2; N>=1 is needed, since at zero runs every report glues. The N-run tables vanish on wrong-parity cells, so a nonnegative joint on {-N..N}^4 lives on the right-parity grid, and with the hypothesis of that cap read at (4d,4p) for N=2 and at (2d,2p) for N=3 the tallies glue iff p^2+4pd<=3d^2, respectively iff p^3+3pd^2<=2d^3. So 3/5 glues at two runs and is refused at three, and 13/20 is refused at two although 2*13^2<20^2. Receipts: independent repetition inside each context, one positive joint, integer scaling; no Gaussian, limit, reals or inner product. Not claimed: that the supremum of gluing c at a given N>=4 is strictly below 1/sqrt2, the exact ladder value for N>=4, attainment of the maximum over real c, or the limit of the ladder as N grows (open).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (97)**: `sum_map_add`, `sum_map_mul_left`, `sum_map_zero`, `sum_nonneg`, `pairing_eq`, `pairing_nonneg`, `pairing_tables`, `grid2_length`, `mul_lin2`, `tab2_conv`, `two_run_form`, `two_run_pointwise`, `two_run_cap`, `cell_lin`, `famA_tables`, `famB_tables`, `famA_values`, `famB_values`, `two_run_joint`, `sq_self_nonneg`, `sq_expand`, `lowfac_expand`, `two_run_iff`, `fixture_half`, `fixture_three_fifths`, ... (97 total declarations)
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/tally_ladder/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g09/tests/test_tally_ladder.rs`, `code/rust/src/checks/checks_g09/tests/test_tally_ladder_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/tally_ladder/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/TallyLadder.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-3012` · Classical-branch Schrodinger residual under HJ and continuity equals (hbar^2/2m) e^{iW/hbar} Delta a …

- **Code**: `INTAKE-3012` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-11514` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-11514. Recovered claim (high value): Classical-branch Schrodinger residual under HJ and continuity equals (hbar^2/2m) e^{iW/hbar} Delta a (rederived). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 2, App. A. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-11514` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-3012 in QiDiffAlg.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514` (`DER-11514` (`PhaseKernels.ClassicalBranchResidual`: `ofInt_add`, `ofInt_mul`, `nat_cast_mul_Q`, `gadd_assoc`)). Retrieve `DER-11514` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-11514. Recovered claim (high value): Classical-branch Schrodinger residual under HJ and continuity equals (hbar^2/2m) e^{iW/hbar} Delta a (rederived). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 2, App. A. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-11514`
  - **Lean verification receipt**: `see discharging node(s) `DER-11514``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-11514`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514`. Retrieve `DER-11514` for its exact statement, terms, and evidence.

---

### `OWE-3013` · Exact identity a S[aE] = E(i hbar C/2 - a^2 H + (hbar^2/2m) a Delta a) with H the HJ residual and C the …

- **Code**: `INTAKE-3013` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-11514` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-11514. Recovered claim (high value): Exact identity a S[aE] = E(i hbar C/2 - a^2 H + (hbar^2/2m) a Delta a) with H the HJ residual and C the continuity residual, no term dropped. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-11514` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-3013 exact coupled Madelung identity.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514` (`DER-11514` (`PhaseKernels.ClassicalBranchResidual`: `ofInt_add`, `ofInt_mul`, `nat_cast_mul_Q`, `gadd_assoc`)). Retrieve `DER-11514` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-11514. Recovered claim (high value): Exact identity a S[aE] = E(i hbar C/2 - a^2 H + (hbar^2/2m) a Delta a) with H the HJ residual and C the continuity residual, no term dropped. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-11514`
  - **Lean verification receipt**: `see discharging node(s) `DER-11514``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-11514`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514`. Retrieve `DER-11514` for its exact statement, terms, and evidence.

---

### `OWE-3014` · Theorem A: under H=C=0 a classical branch sqrt(rho) e^{i phi/hbar} solves Schrodinger exactly iff Delta …

- **Code**: `INTAKE-3014` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-11514` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-11514. Recovered claim (high value): Theorem A: under H=C=0 a classical branch sqrt(rho) e^{i phi/hbar} solves Schrodinger exactly iff Delta sqrt(rho) = 0. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-11514` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-3014 single-branch classicality criterion.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514` (`DER-11514` (`PhaseKernels.ClassicalBranchResidual`: `ofInt_add`, `ofInt_mul`, `nat_cast_mul_Q`, `gadd_assoc`)). Retrieve `DER-11514` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-11514. Recovered claim (high value): Theorem A: under H=C=0 a classical branch sqrt(rho) e^{i phi/hbar} solves Schrodinger exactly iff Delta sqrt(rho) = 0. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-11514`
  - **Lean verification receipt**: `see discharging node(s) `DER-11514``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-11514`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514`. Retrieve `DER-11514` for its exact statement, terms, and evidence.

---

### `OWE-3015` · Normalized Gaussian at rest satisfies H=C=0 but S[psi] = (hbar^2/8m sigma^4)(x^2-2 sigma^2) psi != 0; the …

- **Code**: `INTAKE-3015` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-11514` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-11514. Recovered claim (high value): Normalized Gaussian at rest satisfies H=C=0 but S[psi] = (hbar^2/8m sigma^4)(x^2-2 sigma^2) psi != 0; the exact solution spreads. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-11514` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-3015 formal Gaussian-at-rest residual.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514` (`DER-11514` (`PhaseKernels.ClassicalBranchResidual`: `ofInt_add`, `ofInt_mul`, `nat_cast_mul_Q`, `gadd_assoc`)). Retrieve `DER-11514` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-11514. Recovered claim (high value): Normalized Gaussian at rest satisfies H=C=0 but S[psi] = (hbar^2/8m sigma^4)(x^2-2 sigma^2) psi != 0; the exact solution spreads. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-11514`
  - **Lean verification receipt**: `see discharging node(s) `DER-11514``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-11514`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514`. Retrieve `DER-11514` for its exact statement, terms, and evidence.

---

### `OWE-3016` · Theorem B: with C=0, H+Q=0 gives an exact solution and H=0 leaves residual -Q psi, Q = -(hbar^2/2m) Delta …

- **Code**: `INTAKE-3016` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-11514` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-11514. Recovered claim (high value): Theorem B: with C=0, H+Q=0 gives an exact solution and H=0 leaves residual -Q psi, Q = -(hbar^2/2m) Delta a / a. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-11514` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-3016 Q-modified HJ balance.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514` (`DER-11514` (`PhaseKernels.ClassicalBranchResidual`: `ofInt_add`, `ofInt_mul`, `nat_cast_mul_Q`, `gadd_assoc`)). Retrieve `DER-11514` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-11514. Recovered claim (high value): Theorem B: with C=0, H+Q=0 gives an exact solution and H=0 leaves residual -Q psi, Q = -(hbar^2/2m) Delta a / a. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-11514`
  - **Lean verification receipt**: `see discharging node(s) `DER-11514``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-11514`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514`. Retrieve `DER-11514` for its exact statement, terms, and evidence.

---

### `OWE-3017` · Under HJ and continuity, the Schrodinger residual of sqrt(rho) e^{i phi/hbar} is (hbar^2/2m) e^{i …

- **Code**: `INTAKE-3017` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-11514` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-11514. Recovered claim (high value): Under HJ and continuity, the Schrodinger residual of sqrt(rho) e^{i phi/hbar} is (hbar^2/2m) e^{i phi/hbar} Delta sqrt(rho). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_readme.md (sha256 4c3229799209), What the printed lemma owes. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-11514` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-3017 residual formula under HJ and continuity.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514` (`DER-11514` (`PhaseKernels.ClassicalBranchResidual`: `ofInt_add`, `ofInt_mul`, `nat_cast_mul_Q`, `gadd_assoc`)). Retrieve `DER-11514` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-11514. Recovered claim (high value): Under HJ and continuity, the Schrodinger residual of sqrt(rho) e^{i phi/hbar} is (hbar^2/2m) e^{i phi/hbar} Delta sqrt(rho). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_readme.md (sha256 4c3229799209), What the printed lemma owes. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-11514`
  - **Lean verification receipt**: `see discharging node(s) `DER-11514``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-11514`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_readme.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514`. Retrieve `DER-11514` for its exact statement, terms, and evidence.

---

### `OWE-3018` · Normalized Gaussian at rest: residual/psi at x=0 is -hbar^2/(4 m sigma^2), refuting the published …

- **Code**: `INTAKE-3018` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-11514` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-11514. Recovered claim (high value): Normalized Gaussian at rest: residual/psi at x=0 is -hbar^2/(4 m sigma^2), refuting the published single-branch Lemma 3.1 / eq. (3.1) under the ensemble reading. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_readme.md (sha256 4c3229799209), What the printed lemma owes. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-11514` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-3018 origin residual ratio -hbar^2/(4 m sigma^2) != 0.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514` (`DER-11514` (`PhaseKernels.ClassicalBranchResidual`: `ofInt_add`, `ofInt_mul`, `nat_cast_mul_Q`, `gadd_assoc`)). Retrieve `DER-11514` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-11514. Recovered claim (high value): Normalized Gaussian at rest: residual/psi at x=0 is -hbar^2/(4 m sigma^2), refuting the published single-branch Lemma 3.1 / eq. (3.1) under the ensemble reading. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_readme.md (sha256 4c3229799209), What the printed lemma owes. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-11514`
  - **Lean verification receipt**: `see discharging node(s) `DER-11514``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-11514`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_readme.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-11514`. Retrieve `DER-11514` for its exact statement, terms, and evidence.

---

### `OWE-3225` · Diagonal population report on all complex density matrices closes under rho -> U rho U* iff U is monomial …

- **Code**: `INTAKE-3225` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Diagonal population report on all complex density matrices closes under rho -> U rho U* iff U is monomial (permutation times phases). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 1, Thm 1B. The reader could not decide whether a node carries it (DER-263). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-263` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-263.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Diagonal population report on all complex density matrices closes under rho -> U rho U* iff U is monomial (permutation times phases). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 1, Thm 1B. The reader could not decide whether a node carries it (DER-263). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3226` · For PSD A with kernel projection P and constant scalar phase, E = -c e^{iW/hbar} A(a-Pa); E=0 iff a in ker …

- **Code**: `INTAKE-3226` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): For PSD A with kernel projection P and constant scalar phase, E = -c e^{iW/hbar} A(a-Pa); E=0 iff a in ker A; ||E|| >= c lambda_+ ||a-Pa||. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 2, Thm 2A. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): For PSD A with kernel projection P and constant scalar phase, E = -c e^{iW/hbar} A(a-Pa); E=0 iff a in ker A; ||E|| >= c lambda_+ ||a-Pa||. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 2, Thm 2A. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3227` · Uniform deterministic Z2 parity edge tables admit a nonnegative joint iff b is in im d.

- **Code**: `INTAKE-3227` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Uniform deterministic Z2 parity edge tables admit a nonnegative joint iff b is in im d. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 3, Thm 3B. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9160` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9160.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Uniform deterministic Z2 parity edge tables admit a nonnegative joint iff b is in im d. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 3, Thm 3B. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3228` · Conditional-product section J=mu nu/sigma preserves both marginals, R idempotent, residual has zero …

- **Code**: `INTAKE-3228` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Conditional-product section J=mu nu/sigma preserves both marginals, R idempotent, residual has zero marginals, fixed points are exactly conditionally independent joints. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 4, Thm 4A. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Conditional-product section J=mu nu/sigma preserves both marginals, R idempotent, residual has zero marginals, fixed points are exactly conditionally independent joints. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 4, Thm 4A. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3229` · Junction-tree gluing: tree of bags with running intersection and agreeing overlaps has a global joint.

- **Code**: `INTAKE-3229` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Junction-tree gluing: tree of bags with running intersection and agreeing overlaps has a global joint. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 4, Thm 4B. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Junction-tree gluing: tree of bags with running intersection and agreeing overlaps has a global joint. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 4, Thm 4B. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3230` · Linear refinement: with ps=I and Q=I-sp, report closure iff pAQ=0; invariance of s(W) iff QAs=0; both iff …

- **Code**: `INTAKE-3230` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Linear refinement: with ps=I and Q=I-sp, report closure iff pAQ=0; invariance of s(W) iff QAs=0; both iff AR=RA. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 1. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0660` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0660.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Linear refinement: with ps=I and Q=I-sp, report closure iff pAQ=0; invariance of s(W) iff QAs=0; both iff AR=RA. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 1. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3231` · Finite abelian group A: uniform translate edge tables mu(a,b)=1/|A| on b-a=c admit a nonnegative joint iff …

- **Code**: `INTAKE-3231` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Finite abelian group A: uniform translate edge tables mu(a,b)=1/|A| on b-a=c admit a nonnegative joint iff c is exact. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9160` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9160.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Finite abelian group A: uniform translate edge tables mu(a,b)=1/|A| on b-a=c admit a nonnegative joint iff c is exact. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3232` · Compact boundaryless manifold with Poincare gap: ||D(psi)||_2 >= (hbar^2/2m) lambda_1 ||a-abar||_2 for the …

- **Code**: `INTAKE-3232` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Compact boundaryless manifold with Poincare gap: ||D(psi)||_2 >= (hbar^2/2m) lambda_1 ||a-abar||_2 for the classical-branch residual. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 3, App. A. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Compact boundaryless manifold with Poincare gap: ||D(psi)||_2 >= (hbar^2/2m) lambda_1 ||a-abar||_2 for the classical-branch residual. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 3, App. A. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3233` · Coercive operator estimate: K>=0 symmetric with gap lambda on ker K complement gives Ka=KQa and …

- **Code**: `INTAKE-3233` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Coercive operator estimate: K>=0 symmetric with gap lambda on ker K complement gives Ka=KQa and lambda||Qa|| <= ||Ka||. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 3, Thm 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Coercive operator estimate: K>=0 symmetric with gap lambda on ker K complement gives Ka=KQa and lambda||Qa|| <= ||Ka||. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 3, Thm 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3234` · No affine map on W has zero set exactly B when B is proper with affine hull W; so no affine idempotent has …

- **Code**: `INTAKE-3234` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16820` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16820. Recovered claim (medium value): No affine map on W has zero set exactly B when B is proper with affine hull W; so no affine idempotent has fixed set B. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 4, Thm 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-16820` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *On the supplied evaluations of finite affine combinations, an affine map zero on a spanning family is zero throughout when constant-zero combinations evaluate to zero. An affine map fixing the family fixes every point. Properness rules out equality in either case.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16820` (`DER-16820` (`Reasoning.GradeOneFinite`: `spanning_zero_set`, `spanning_fixed_set`)). Retrieve `DER-16820` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16820. Recovered claim (medium value): No affine map on W has zero set exactly B when B is proper with affine hull W; so no affine idempotent has fixed set B. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 4, Thm 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16820`
  - **Lean verification receipt**: `see discharging node(s) `DER-16820``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16820`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`, `dag/derivations/integration/grade_one_agent_1/paired/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16820`. Retrieve `DER-16820` for its exact statement, terms, and evidence.

---

### `OWE-3235` · Compact boundaryless manifold, globally real smooth phase: an exact normalized classical branch has …

- **Code**: `INTAKE-3235` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Compact boundaryless manifold, globally real smooth phase: an exact normalized classical branch has constant amplitude, spatially constant phase and spatially constant potential. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md (sha256 481501b8585b), B3 section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9160` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9160.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Compact boundaryless manifold, globally real smooth phase: an exact normalized classical branch has constant amplitude, spatially constant phase and spatially constant potential. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md (sha256 481501b8585b), B3 section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3236` · No affine section of the Bell moment map is positive on the whole local set (16 point masses of affine …

- **Code**: `INTAKE-3236` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): No affine section of the Bell moment map is positive on the whole local set (16 point masses of affine dimension 15 vs an 8-dim report space). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md (sha256 481501b8585b), B4 section 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): No affine section of the Bell moment map is positive on the whole local set (16 point masses of affine dimension 15 vs an 8-dim report space). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md (sha256 481501b8585b), B4 section 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3237` · Monomial-unitary classification needs imaginary coherences: U=(1 i; i 1)/sqrt2 closes populations on real …

- **Code**: `INTAKE-3237` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Monomial-unitary classification needs imaginary coherences: U=(1 i; i 1)/sqrt2 closes populations on real states but rho_+- = (1 +-i; -+i 1)/2 separate its outputs. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A1. The reader could not decide whether a node carries it (DER-263). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-263` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-263.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Monomial-unitary classification needs imaginary coherences: U=(1 i; i 1)/sqrt2 closes populations on real states but rho_+- = (1 +-i; -+i 1)/2 separate its outputs. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A1. The reader could not decide whether a node carries it (DER-263). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md`, `dag/derivations/integration/ready_intake_100/README.md`, `dag/derivations/integration/ready_intake_100/results.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3238` · Chord defects give a group isomorphism G^E / im d -> G^(E minus T), [b] -> D_T b restricted to chords.

- **Code**: `INTAKE-3238` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Chord defects give a group isomorphism G^E / im d -> G^(E minus T), [b] -> D_T b restricted to chords. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-a.answer.md (sha256 5f999dc735fb), A3 final proposition. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Chord defects give a group isomorphism G^E / im d -> G^(E minus T), [b] -> D_T b restricted to chords. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-a.answer.md (sha256 5f999dc735fb), A3 final proposition. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-a.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3239` · Continuous unitary group U(t) closing populations for all t has every U(t) diagonal; for U=e^{-itK/hbar} …

- **Code**: `INTAKE-3239` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Continuous unitary group U(t) closing populations for all t has every U(t) diagonal; for U=e^{-itK/hbar} this holds iff K is diagonal in the report basis. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), A1 monomial. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-263` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-263.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Continuous unitary group U(t) closing populations for all t has every U(t) diagonal; for U=e^{-itK/hbar} this holds iff K is diagonal in the report basis. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), A1 monomial. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3240` · Noisy anticorrelated triangle: minimum negative mass over normalized real signed extensions reproducing …

- **Code**: `INTAKE-3240` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Noisy anticorrelated triangle: minimum negative mass over normalized real signed extensions reproducing the six moments is max(0,(3v-1)/4), attained by q_v=(1-vC)/8. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), B2 response. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9160` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9160.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Noisy anticorrelated triangle: minimum negative mass over normalized real signed extensions reproducing the six moments is max(0,(3v-1)/4), attained by q_v=(1-vC)/8. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), B2 response. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3241` · Whole-fiber negative mass N*(y)=min over lifts of sum max(0,-q) is attained, convex in y, and zero iff y …

- **Code**: `INTAKE-3241` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Whole-fiber negative mass N*(y)=min over lifts of sum max(0,-q) is attained, convex in y, and zero iff y is in p(C); the section only bounds it above. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), B4 sound repair. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Whole-fiber negative mass N*(y)=min over lifts of sum max(0,-q) is attained, convex in y, and zero iff y is in p(C); the section only bounds it above. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), B4 sound repair. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3242` · No normalised smooth single branch on the whole line is exact by classical action alone (a''=0 forces …

- **Code**: `INTAKE-3242` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): No normalised smooth single branch on the whole line is exact by classical action alone (a''=0 forces linear a). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): No normalised smooth single branch on the whole line is exact by classical action alone (a''=0 forces linear a). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3243` · Exact branches: 1D/2D free point sources, oscillator kernel, 3D outgoing 1/r wave, plane wave; 2D radial …

- **Code**: `INTAKE-3243` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Exact branches: 1D/2D free point sources, oscillator kernel, 3D outgoing 1/r wave, plane wave; 2D radial r^{-1/2} wave fails with Delta a = r^{-5/2}/4. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 3 table. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Exact branches: 1D/2D free point sources, oscillator kernel, 3D outgoing 1/r wave, plane wave; 2D radial r^{-1/2} wave fails with Delta a = r^{-5/2}/4. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 3 table. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3244` · Complex action: S[e^{iW/hbar}] = -K[W] e^{iW/hbar} with bilinear square; K[phi - i hbar ln a] = (H+Q) - i …

- **Code**: `INTAKE-3244` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Complex action: S[e^{iW/hbar}] = -K[W] e^{iW/hbar} with bilinear square; K[phi - i hbar ln a] = (H+Q) - i hbar C/(2a^2); conjugated square fails on the oscillator ground state. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Complex action: S[e^{iW/hbar}] = -K[W] e^{iW/hbar} with bilinear square; K[phi - i hbar ln a] = (H+Q) - i hbar C/(2a^2); conjugated square fails on the oscillator ground state. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3245` · Theorem C: Euler-Lagrange expression of k|grad rho|^2/rho is -4k Delta a/a; k = hbar^2/(8m) gives Q.

- **Code**: `INTAKE-3245` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Theorem C: Euler-Lagrange expression of k|grad rho|^2/rho is -4k Delta a/a; k = hbar^2/(8m) gives Q. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Theorem C: Euler-Lagrange expression of k|grad rho|^2/rho is -4k Delta a/a; k = hbar^2/(8m) gives Q. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3246` · Pendulum (Oct follow-up Ex

- **Code**: `INTAKE-3246` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Pendulum (Oct follow-up Ex. 3): eq. (23) and displayed multiplier mismatch; matched constructions recover Mathieu energies within 1.2e-12; printed waves L2 error 0.251-0.390; matched agree within 4.1e-12. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 6.1. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Pendulum (Oct follow-up Ex. 3): eq. (23) and displayed multiplier mismatch; matched constructions recover Mathieu energies within 1.2e-12; printed waves L2 error 0.251-0.390; matched agree within 4.1e-12. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 6.1. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3247` · Periodic shooting recovered seven Mathieu energies; printed pendulum waves had L2 errors 0.251-0.390; …

- **Code**: `INTAKE-3247` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Periodic shooting recovered seven Mathieu energies; printed pendulum waves had L2 errors 0.251-0.390; corrected constructions agree within 4.1e-12. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_readme.md (sha256 4c3229799209), Pendulum check. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Periodic shooting recovered seven Mathieu energies; printed pendulum waves had L2 errors 0.251-0.390; corrected constructions agree within 4.1e-12. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_readme.md (sha256 4c3229799209), Pendulum check. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_readme.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3248` · Pythagorean cut-edge rate law nu_global^2 = sum_e nu_e^2 for TDVP projection.

- **Code**: `INTAKE-3248` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Pythagorean cut-edge rate law nu_global^2 = sum_e nu_e^2 for TDVP projection. Read in dag/derivations/03_finite_obstruction/tfq_0610_po000_tdvp_duhamel_lieb_robinson_bound.md (sha256 41853bac55ce), 1.2. The reader could not decide whether a node carries it (TFQ-0610). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0610` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0610.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Pythagorean cut-edge rate law nu_global^2 = sum_e nu_e^2 for TDVP projection. Read in dag/derivations/03_finite_obstruction/tfq_0610_po000_tdvp_duhamel_lieb_robinson_bound.md (sha256 41853bac55ce), 1.2. The reader could not decide whether a node carries it (TFQ-0610). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/tfq_0610_po000_tdvp_duhamel_lieb_robinson_bound.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3992` · Three states are minimal for a closure failure with idempotent R; bijective F on {0,1,2} with p=(0,0,1) fails.

- **Code**: `INTAKE-3992` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Three states are minimal for a closure failure with idempotent R; bijective F on {0,1,2} with p=(0,0,1) fails. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 1, section 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0660` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0660.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Three states are minimal for a closure failure with idempotent R; bijective F on {0,1,2} with p=(0,0,1) fails. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 1, section 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3993` · Weighted graph Laplacian: <a,Aa> = 1/2 sum w_ij (a_i-a_j)^2; on a connected nonnegative-weight graph Aa=0 …

- **Code**: `INTAKE-3993` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Weighted graph Laplacian: <a,Aa> = 1/2 sum w_ij (a_i-a_j)^2; on a connected nonnegative-weight graph Aa=0 iff a constant. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 2, Thm 2B. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Weighted graph Laplacian: <a,Aa> = 1/2 sum w_ij (a_i-a_j)^2; on a connected nonnegative-weight graph Aa=0 iff a constant. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 2, Thm 2B. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3994` · Twin worldlines T=5 s, v=3c/5 give proper times 5 and 4; product reconstruction of (H,E),(E,C) puts mass …

- **Code**: `INTAKE-3994` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Twin worldlines T=5 s, v=3c/5 give proper times 5 and 4; product reconstruction of (H,E),(E,C) puts mass on physically wrong (H,C) pairs. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 4, App. B. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Twin worldlines T=5 s, v=3c/5 give proper times 5 and 4; product reconstruction of (H,E),(E,C) puts mass on physically wrong (H,C) pairs. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md (sha256 cc33a4c9451d), Proposal 4, App. B. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3995` · Normalized nonconstant harmonic amplitude sqrt(3/7)(1+x) on (0,1) satisfies both interior classical …

- **Code**: `INTAKE-3995` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31877` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31877 (harmonic_normalization). Recovered claim (low value): Normalized nonconstant harmonic amplitude sqrt(3/7)(1+x) on (0,1) satisfies both interior classical equations exactly. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 3, failed attempts. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-31877` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31877 (harmonic_normalization).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31877` (`DER-31877` (`Reasoning.PhaseAndAmplitude`: `schroedinger_difference`, `prime_characters`, `harmonic_normalization`, `qubit_witness`)). Retrieve `DER-31877` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31877 (harmonic_normalization). Recovered claim (low value): Normalized nonconstant harmonic amplitude sqrt(3/7)(1+x) on (0,1) satisfies both interior classical equations exactly. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 3, failed attempts. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31877`
  - **Lean verification receipt**: `see discharging node(s) `DER-31877``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31877`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31877`. Retrieve `DER-31877` for its exact statement, terms, and evidence.

---

### `OWE-3996` · A Bell joint obstruction needs at least two settings and two outcomes per party; one setting for Alice …

- **Code**: `INTAKE-3996` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): A Bell joint obstruction needs at least two settings and two outcomes per party; one setting for Alice always glues. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 4, App. A. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): A Bell joint obstruction needs at least two settings and two outcomes per party; one setting for Alice always glues. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 4, App. A. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3997` · Qubit reports (tr rho X, tr rho Z) have a common PSD state iff x^2+z^2 <= 1; s(1,1) has u=(1,-2) with u^T …

- **Code**: `INTAKE-3997` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31997` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31997 (qubit_determinant, disk_coordinates). Recovered claim (low value): Qubit reports (tr rho X, tr rho Z) have a common PSD state iff x^2+z^2 <= 1; s(1,1) has u=(1,-2) with u^T s u = -1. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 4, App. B. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-31997` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31997 (qubit_determinant, disk_coordinates).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997` (`DER-31997` (`Reasoning.OrderedPolynomialControls`: `atom_val`, `add_val`, `sub_val`, `mul_val`)). Retrieve `DER-31997` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31997 (qubit_determinant, disk_coordinates). Recovered claim (low value): Qubit reports (tr rho X, tr rho Z) have a common PSD state iff x^2+z^2 <= 1; s(1,1) has u=(1,-2) with u^T s u = -1. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md (sha256 1f9a0c2621eb), Proposal 4, App. B. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31997`
  - **Lean verification receipt**: `see discharging node(s) `DER-31997``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31997`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997`. Retrieve `DER-31997` for its exact statement, terms, and evidence.

---

### `OWE-3998` · A bijective fine update (T' permutation) can still fail coarse report closure.

- **Code**: `INTAKE-3998` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16601` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16601. Recovered claim (low value): A bijective fine update (T' permutation) can still fail coarse report closure. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md (sha256 481501b8585b), B1 section 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0660` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0660.*
  - `DER-16601` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16601` (`DER-16601` (`Reasoning.QuotientCensus`: `triples_complete`, `tables_represent_all_maps`, `points_complete`, `bits_complete`)). Retrieve `DER-16601` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16601. Recovered claim (low value): A bijective fine update (T' permutation) can still fail coarse report closure. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md (sha256 481501b8585b), B1 section 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16601`
  - **Lean verification receipt**: `see discharging node(s) `DER-16601``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16601`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16601`. Retrieve `DER-16601` for its exact statement, terms, and evidence.

---

### `OWE-3999` · Coercivity cannot be dropped: K e_n = e_n/n on l^2 is bounded symmetric nonnegative with zero kernel but …

- **Code**: `INTAKE-3999` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31999` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31999 (diagonal_symmetric, diagonal_nonnegative, bounded_on_square_summable, zero_kernel, no_lower_bound, reciprocal_weights). Recovered claim (low value): Coercivity cannot be dropped: K e_n = e_n/n on l^2 is bounded symmetric nonnegative with zero kernel but no uniform residual bound. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md (sha256 481501b8585b), B3 section 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9160` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9160.*
  - `DER-31999` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31999 (diagonal_symmetric, diagonal_nonnegative, bounded_on_square_summable, zero_kernel, no_lower_bound, reciprocal_weights).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31999` (`DER-31999` (`Reasoning.DiagonalResidualCounterexample`: `square_nonneg`, `diagonal_symmetric`, `diagonal_nonnegative`, `partial_contraction`)). Retrieve `DER-31999` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31999 (diagonal_symmetric, diagonal_nonnegative, bounded_on_square_summable, zero_kernel, no_lower_bound, reciprocal_weights). Recovered claim (low value): Coercivity cannot be dropped: K e_n = e_n/n on l^2 is bounded symmetric nonnegative with zero kernel but no uniform residual bound. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md (sha256 481501b8585b), B3 section 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31999`
  - **Lean verification receipt**: `see discharging node(s) `DER-31999``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31999`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31999`. Retrieve `DER-31999` for its exact statement, terms, and evidence.

---

### `OWE-4000` · Complex Hermitian freedom cannot repair the qubit (1,1) report: det = -1/4 - t^2 < 0.

- **Code**: `INTAKE-4000` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31997` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31997 (negative_free_coordinate). Recovered claim (low value): Complex Hermitian freedom cannot repair the qubit (1,1) report: det = -1/4 - t^2 < 0. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md (sha256 481501b8585b), B4 section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9160` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9160.*
  - `DER-31997` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31997 (negative_free_coordinate).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997` (`DER-31997` (`Reasoning.OrderedPolynomialControls`: `atom_val`, `add_val`, `sub_val`, `mul_val`)). Retrieve `DER-31997` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31997 (negative_free_coordinate). Recovered claim (low value): Complex Hermitian freedom cannot repair the qubit (1,1) report: det = -1/4 - t^2 < 0. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md (sha256 481501b8585b), B4 section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31997`
  - **Lean verification receipt**: `see discharging node(s) `DER-31997``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31997`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997`. Retrieve `DER-31997` for its exact statement, terms, and evidence.

---

### `OWE-4001` · Exhaustive 3->2 census: 324 (surjection, section, update) cases, 180 closed and 144 not; all criteria …

- **Code**: `INTAKE-4001` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16601` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16601. Recovered claim (low value): Exhaustive 3->2 census: 324 (surjection, section, update) cases, 180 closed and 144 not; all criteria agree; 12x15=180 count argument. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A1. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0660` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0660.*
  - `DER-16601` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16601` (`DER-16601` (`Reasoning.QuotientCensus`: `triples_complete`, `tables_represent_all_maps`, `points_complete`, `bits_complete`)). Retrieve `DER-16601` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16601. Recovered claim (low value): Exhaustive 3->2 census: 324 (surjection, section, update) cases, 180 closed and 144 not; all criteria agree; 12x15=180 count argument. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A1. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16601`
  - **Lean verification receipt**: `see discharging node(s) `DER-16601``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16601`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16601`. Retrieve `DER-16601` for its exact statement, terms, and evidence.

---

### `OWE-4002` · Diffusion decay ||u(t)-Pu(0)|| <= e^{-D lambda t}||u(0)-Pu(0)|| fails for t<0 (3-path counterexample at …

- **Code**: `INTAKE-4002` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Diffusion decay ||u(t)-Pu(0)|| <= e^{-D lambda t}||u(0)-Pu(0)|| fails for t<0 (3-path counterexample at t=-log 2). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Diffusion decay ||u(t)-Pu(0)|| <= e^{-D lambda t}||u(0)-Pu(0)|| fails for t<0 (3-path counterexample at t=-log 2). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4003` · PSD Laplacian with a negative weight (w02=-1/2) and positive-edge connectivity can have nonconstant kernel …

- **Code**: `INTAKE-4003` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31806` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31806 (signed_laplacian). Recovered claim (low value): PSD Laplacian with a negative weight (w02=-1/2) and positive-edge connectivity can have nonconstant kernel (3,2,1). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-31806` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31806 (signed_laplacian).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31806` (`DER-31806` (`Reasoning.ExactMatrixControls`: `majorana`, `product_tomography`, `population_shadow`, `signed_laplacian`)). Retrieve `DER-31806` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31806 (signed_laplacian). Recovered claim (low value): PSD Laplacian with a negative weight (w02=-1/2) and positive-edge connectivity can have nonconstant kernel (3,2,1). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31806`
  - **Lean verification receipt**: `see discharging node(s) `DER-31806``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31806`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31806`. Retrieve `DER-31806` for its exact statement, terms, and evidence.

---

### `OWE-4004` · Tree repair defect D_T depends on the spanning tree (triangle: (0,0,1) vs (0,1,0)); only its vanishing is …

- **Code**: `INTAKE-4004` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16607` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16607. Recovered claim (low value): Tree repair defect D_T depends on the spanning tree (triangle: (0,0,1) vs (0,1,0)); only its vanishing is invariant. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-16607` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16607` (`DER-16607` (`Reasoning.SmallObstructions`: `triangle_tree_repairs`)). Retrieve `DER-16607` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16607. Recovered claim (low value): Tree repair defect D_T depends on the spanning tree (triangle: (0,0,1) vs (0,1,0)); only its vanishing is invariant. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16607`
  - **Lean verification receipt**: `see discharging node(s) `DER-16607``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16607`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16607`. Retrieve `DER-16607` for its exact statement, terms, and evidence.

---

### `OWE-4005` · Conditional-product reconstruction is neither affine nor an orthogonal projection (Euclidean pairing of …

- **Code**: `INTAKE-4005` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Conditional-product reconstruction is neither affine nor an orthogonal projection (Euclidean pairing of residual and tangent is 3/16). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Conditional-product reconstruction is neither affine nor an orthogonal projection (Euclidean pairing of residual and tangent is 3/16). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4006` · Conditional-product section respects a support relation C_s iff supp mu(.,s) x supp nu(s,.) is inside C_s …

- **Code**: `INTAKE-4006` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Conditional-product section respects a support relation C_s iff supp mu(.,s) x supp nu(s,.) is inside C_s for every sigma(s)>0. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Conditional-product section respects a support relation C_s iff supp mu(.,s) x supp nu(s,.) is inside C_s for every sigma(s)>0. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4007` · Path of bags {01},{12},{02} with equality/inequality tables: neighbouring overlaps agree but no joint; …

- **Code**: `INTAKE-4007` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16608` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16608. Recovered claim (low value): Path of bags {01},{12},{02} with equality/inequality tables: neighbouring overlaps agree but no joint; running intersection is necessary. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-16608` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16608` (`DER-16608` (`Reasoning.SmallObstructions`: `pair_tables_agree_on_overlaps`, `locally_compatible_triangle_has_no_joint_support`, `no_nonempty_joint_support`, `triangle_path_loses_running_intersection`)). Retrieve `DER-16608` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16608. Recovered claim (low value): Path of bags {01},{12},{02} with equality/inequality tables: neighbouring overlaps agree but no joint; running intersection is necessary. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16608`
  - **Lean verification receipt**: `see discharging node(s) `DER-16608``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16608`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16608`. Retrieve `DER-16608` for its exact statement, terms, and evidence.

---

### `OWE-4008` · Enumeration: 35 denominator-4 2x2 tables pass marginal/idempotence; 34 overlap-compatible denominator-2 …

- **Code**: `INTAKE-4008` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Enumeration: 35 denominator-4 2x2 tables pass marginal/idempotence; 34 overlap-compatible denominator-2 pairs (18 with zero overlap) glue; omitting sigma division fails on 16. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Enumeration: 35 denominator-4 2x2 tables pass marginal/idempotence; 34 overlap-compatible denominator-2 pairs (18 with zero overlap) glue; omitting sigma division fails on 16. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md (sha256 1115f0d818ad), A4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4009` · The section equation cannot be replaced by idempotence of sp: X=Y={0,1}, p=F=id, s=0 descends but fails …

- **Code**: `INTAKE-4009` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16601` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16601. Recovered claim (low value): The section equation cannot be replaced by idempotence of sp: X=Y={0,1}, p=F=id, s=0 descends but fails the section criterion. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-a.answer.md (sha256 5f999dc735fb), A1 Lean target. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-16601` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16601` (`DER-16601` (`Reasoning.QuotientCensus`: `triples_complete`, `tables_represent_all_maps`, `points_complete`, `bits_complete`)). Retrieve `DER-16601` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16601. Recovered claim (low value): The section equation cannot be replaced by idempotence of sp: X=Y={0,1}, p=F=id, s=0 descends but fails the section criterion. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-a.answer.md (sha256 5f999dc735fb), A1 Lean target. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16601`
  - **Lean verification receipt**: `see discharging node(s) `DER-16601``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16601`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-a.answer.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16601`. Retrieve `DER-16601` for its exact statement, terms, and evidence.

---

### `OWE-4010` · All-anticorrelation triangle has a signed joint q=(1-C)/8 (weights -1/4 on constants, 1/4 elsewhere) …

- **Code**: `INTAKE-4010` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31662` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31662 (odd_triangle). Recovered claim (low value): All-anticorrelation triangle has a signed joint q=(1-C)/8 (weights -1/4 on constants, 1/4 elsewhere) though no positive joint. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-a.answer.md (sha256 5f999dc735fb), A3 nonnegativity. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9160` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9160.*
  - `DER-31662` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31662 (odd_triangle).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31662` (`DER-31662` (`Reasoning.FiniteAuditControls`: `fair_bit_information`, `supplied_name_collision`, `missing_adapter`, `failure_partition`)). Retrieve `DER-31662` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31662 (odd_triangle). Recovered claim (low value): All-anticorrelation triangle has a signed joint q=(1-C)/8 (weights -1/4 on constants, 1/4 elsewhere) though no positive joint. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-a.answer.md (sha256 5f999dc735fb), A3 nonnegativity. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31662`
  - **Lean verification receipt**: `see discharging node(s) `DER-31662``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31662`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-a.answer.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31662`. Retrieve `DER-31662` for its exact statement, terms, and evidence.

---

### `OWE-4011` · Closure does not imply RF=FR: of 324 cases, 72 commute with reconstruction and 108 are closed but …

- **Code**: `INTAKE-4011` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16601` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16601. Recovered claim (low value): Closure does not imply RF=FR: of 324 cases, 72 commute with reconstruction and 108 are closed but noncommuting. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), A1 closure. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0660` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0660.*
  - `DER-16601` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16601` (`DER-16601` (`Reasoning.QuotientCensus`: `triples_complete`, `tables_represent_all_maps`, `points_complete`, `bits_complete`)). Retrieve `DER-16601` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16601. Recovered claim (low value): Closure does not imply RF=FR: of 324 cases, 72 commute with reconstruction and 108 are closed but noncommuting. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), A1 closure. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16601`
  - **Lean verification receipt**: `see discharging node(s) `DER-16601``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16601`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16601`. Retrieve `DER-16601` for its exact statement, terms, and evidence.

---

### `OWE-4012` · Tree reconstruction is not least-change repair: 4-vertex star tree, b=(1,0,0,0,0), tree repair costs 2 …

- **Code**: `INTAKE-4012` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Tree reconstruction is not least-change repair: 4-vertex star tree, b=(1,0,0,0,0), tree repair costs 2 while optimum Hamming repair is 1. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), A3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9160` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9160.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Tree reconstruction is not least-change repair: 4-vertex star tree, b=(1,0,0,0,0), tree repair costs 2 while optimum Hamming repair is 1. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), A3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4013` · Coefficient homomorphisms need not reflect obstruction: Z4 triangle (0,0,2) has no lift but reduces to an …

- **Code**: `INTAKE-4013` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Coefficient homomorphisms need not reflect obstruction: Z4 triangle (0,0,2) has no lift but reduces to an exact Z2 table; real-action-to-phase quotient also loses exactness. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), A3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9160` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9160.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Coefficient homomorphisms need not reflect obstruction: Z4 triangle (0,0,2) has no lift but reduces to an exact Z2 table; real-action-to-phase quotient also loses exactness. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), A3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4014` · Signed Bell reconstruction is affinely isomorphic to diagonal trace-one matrices, preserving reports and …

- **Code**: `INTAKE-4014` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Signed Bell reconstruction is affinely isomorphic to diagonal trace-one matrices, preserving reports and the admissible cone. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), B4 PSD. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Signed Bell reconstruction is affinely isomorphic to diagonal trace-one matrices, preserving reports and the admissible cone. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), B4 PSD. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4015` · Two binary singleton-mean reports: affinity would force delta++ + delta-- = delta+- + delta-+, so no …

- **Code**: `INTAKE-4015` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31662` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31662 (incompatible_diagonals, no_affine_section). Recovered claim (low value): Two binary singleton-mean reports: affinity would force delta++ + delta-- = delta+- + delta-+, so no admissibility-preserving affine section. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), B4 response. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
  - `DER-31662` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31662 (incompatible_diagonals, no_affine_section).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31662` (`DER-31662` (`Reasoning.FiniteAuditControls`: `fair_bit_information`, `supplied_name_collision`, `missing_adapter`, `failure_partition`)). Retrieve `DER-31662` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31662 (incompatible_diagonals, no_affine_section). Recovered claim (low value): Two binary singleton-mean reports: affinity would force delta++ + delta-- = delta+- + delta-+, so no admissibility-preserving affine section. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md (sha256 a733daeecc8f), B4 response. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31662`
  - **Lean verification receipt**: `see discharging node(s) `DER-31662``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31662`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/debate-r3-b.answer.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31662`. Retrieve `DER-31662` for its exact statement, terms, and evidence.

---

### `OWE-4016` · Exact census: 144 Leibnizian graphs on seven vertices up to isomorphism.

- **Code**: `INTAKE-4016` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Exact census: 144 Leibnizian graphs on seven vertices up to isomorphism. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 10. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-332` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-332.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Exact census: 144 Leibnizian graphs on seven vertices up to isomorphism. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 10. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4017` · Residual is linear; 2+cos x and 2-cos x each fail but sum to an exact constant.

- **Code**: `INTAKE-4017` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Residual is linear; 2+cos x and 2-cos x each fail but sum to an exact constant. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Residual is linear; 2+cos x and 2-cos x each fail but sum to an exact constant. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4018` · psi = x+iy solves the free equation off the axis but has no single-valued W (winding 2 pi i).

- **Code**: `INTAKE-4018` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): psi = x+iy solves the free equation off the axis but has no single-valued W (winding 2 pi i). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): psi = x+iy solves the free equation off the axis but has no single-valued W (winding 2 pi i). Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4019` · Oscillator ground state has H+Q=0 with neither H nor Delta a zero.

- **Code**: `INTAKE-4019` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Oscillator ground state has H+Q=0 with neither H nor Delta a zero. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 6. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Oscillator ground state has H+Q=0 with neither H nor Delta a zero. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 6. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4020` · Printed step-matching conditions admit only the zero solution; sign per wall reflection gives the sine …

- **Code**: `INTAKE-4020` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Printed step-matching conditions admit only the zero solution; sign per wall reflection gives the sine product. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 9 table. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9159` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9159.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Printed step-matching conditions admit only the zero solution; sign per wall reflection gives the sine product. Read in dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md (sha256 462e418db9cc), Section 9 table. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/evidence/action_projection_research/sources/tfqm_review_expanded.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `DER-11300` · Least shift sum and Phi_1: twice Phi_1 on the complete graph for antisymmetric tables, with the loop and two-way residue no shift moves

- **Code**: `SHIFT-SUM-PHI1-TRANSLATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/ShiftSumPhiOne.lean (new core-only derivation on WitnessedDifference.GaugeCostDistance of DER-97; axioms within propext and Quot.sound; operational specification). The shift sum of DER-97 sums |e(x,y) + g x - g y| with unit weight over all n^2 ordered pairs of present terms, loops included. (1) For every table, the shift sum at g equals the loop sum plus the unit-weight objective phi1 on the complete graph K_n with links x -> y (x < y) counted twice, once with the 1-cochain e(x,y) and once with -e(y,x), both against the potential g (shiftSum_doubled): each ordered pair is one row of the linear system with (M gamma)(x,y) = gamma y - gamma x. The identity holds at each g and does not pass to least values: for the table e(0,1) = e(1,0) = 1 on two terms the least shift sum is 2, while the loop sum is 0 and the least phi1 with e(x,y) and with -e(y,x) are both 0 (swapState_least_gap). (2) For a table antisymmetric on the present terms, the loops vanish (loopSum_antisymmetric) and the shift sum at g is exactly 2 * phi1 n e g (shiftSum_antisymmetric); the change cost of a well-formed such state is n + 2 * min_T phi1 n e T (cost3_antisymmetric_iff; a cost exists by cost3_exists of DER-97), and the two objectives have the same minimisers (minimisers_agree). (3) For every table and every shift, the shift sum is at least the loop sum plus the two-way sum over x < y of |e(x,y) + e(y,x)| (shiftSum_ge_twoWay): the loop sum is an exact constant no shift moves, the two-way sum a lower bound attained pair by pair (pair_floor_attained) but in general not by one potential for all pairs; neither has a 1-cochain counterpart. (4) The translation is to K_n and differs from Phi_1 on the path 0 - 1 - 2 already on three terms: the antisymmetric table with e(0,1) = 1 is repaired at zero on the path, while phi1 on K_3 is at least 1 for every potential and equals 1 at T = 0 (phi1_K3_least, path_vs_complete); the state with one r(0,1) and one s(1,0) has this table and change cost 3 + 2 * 1 (tri_cost). Task, class and cost of the minima are those of Cost3 in DER-97 (change sequences, counted) and, for phi1, all potentials T : Nat -> Int with the unit-weight sum over the declared oriented pairs. Receipts: S0_lean_core_host and the receipts of DER-97 (additive cost target, carrier multiplicity, step histories). The presentation of ordered pairs as oriented links of K_n, with the reverse pair read with the cochain negated, is a definition here (phi1, shiftSum_doubled): it is the presentation OWE-37 asked to have stated. Not claimed: an identity with Phi_1 on a declared complex sparser than K_n beyond the three-term fixture, a closed form of the least shift sum for tables that are not antisymmetric, or a weighted Phi_1 whose weights are not those of K_n. Eight statement mutations fail to compile. This node discharges OWE-37 for antisymmetric tables; for other tables it carries the identity (1) at each potential and the lower bound (3), and the relation between least values stays open as OWE-9301.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-11300 requires explicit admission(s) provided by OWE-01.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The cost statement goes through Cost3 of DER-97, booked against the additive cost target.*
  - `OWE-04` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The cost statement goes through Cost3 of DER-97, booked against carrier multiplicity and step histories.*
  - `DER-97` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-11300 rewrites shiftSum and cost3_iff_min of DER-97 as Phi_1 on the complete graph.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ShiftSumPhiOne` (`fm/lean/Math/WitnessedDifference/ShiftSumPhiOne.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/ShiftSumPhiOne.lean (new core-only derivation on WitnessedDifference.GaugeCostDistance of DER-97; axioms within propext and Quot.sound; operational specification). The shift sum of DER-97 sums |e(x,y) + g x - g y| with unit weight over all n^2 ordered pairs of present terms, loops included. (1) For every table, the shift sum at g equals the loop sum plus the unit-weight objective phi1 on the complete graph K_n with links x -> y (x < y) counted twice, once with the 1-cochain e(x,y) and once with -e(y,x), both against the potential g (shiftSum_doubled): each ordered pair is one row of the linear system with (M gamma)(x,y) = gamma y - gamma x. The identity holds at each g and does not pass to least values: for the table e(0,1) = e(1,0) = 1 on two terms the least shift sum is 2, while the loop sum is 0 and the least phi1 with e(x,y) and with -e(y,x) are both 0 (swapState_least_gap). (2) For a table antisymmetric on the present terms, the loops vanish (loopSum_antisymmetric) and the shift sum at g is exactly 2 * phi1 n e g (shiftSum_antisymmetric); the change cost of a well-formed such state is n + 2 * min_T phi1 n e T (cost3_antisymmetric_iff; a cost exists by cost3_exists of DER-97), and the two objectives have the same minimisers (minimisers_agree). (3) For every table and every shift, the shift sum is at least the loop sum plus the two-way sum over x < y of |e(x,y) + e(y,x)| (shiftSum_ge_twoWay): the loop sum is an exact constant no shift moves, the two-way sum a lower bound attained pair by pair (pair_floor_attained) but in general not by one potential for all pairs; neither has a 1-cochain counterpart. (4) The translation is to K_n and differs from Phi_1 on the path 0 - 1 - 2 already on three terms: the antisymmetric table with e(0,1) = 1 is repaired at zero on the path, while phi1 on K_3 is at least 1 for every potential and equals 1 at T = 0 (phi1_K3_least, path_vs_complete); the state with one r(0,1) and one s(1,0) has this table and change cost 3 + 2 * 1 (tri_cost). Task, class and cost of the minima are those of Cost3 in DER-97 (change sequences, counted) and, for phi1, all potentials T : Nat -> Int with the unit-weight sum over the declared oriented pairs. Receipts: S0_lean_core_host and the receipts of DER-97 (additive cost target, carrier multiplicity, step histories). The presentation of ordered pairs as oriented links of K_n, with the reverse pair read with the cochain negated, is a definition here (phi1, shiftSum_doubled): it is the presentation OWE-37 asked to have stated. Not claimed: an identity with Phi_1 on a declared complex sparser than K_n beyond the three-term fixture, a closed form of the least shift sum for tables that are not antisymmetric, or a weighted Phi_1 whose weights are not those of K_n. Eight statement mutations fail to compile. This node discharges OWE-37 for antisymmetric tables; for other tables it carries the identity (1) at each potential and the lower bound (3), and the relation between least values stays open as OWE-9301.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (21)**: `rowSum_mono`, `upper_congr`, `upper_mono`, `upper_add`, `gridSum_succ`, `gridSum_split`, `shiftSum_doubled`, `loopSum_antisymmetric`, `shiftSum_antisymmetric`, `cost3_antisymmetric_iff`, `minimisers_agree`, `shiftSum_ge_twoWay`, `pair_floor_attained`, `phi1_K3_unfold`, `phi1_K3_least`, `path_vs_complete`, `triState_table_fin`, `triState_table`, `triState_antisymmetric_fin`, `tri_cost`, `swapState_least_gap`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/floor_and_joints/evidence/shift_sum_phi_one_lean.json`
  - **Executable Rust checks (4)**: `code/rust/src/checks/checks_g02/src/shift_sum_phi_one.rs`, `code/rust/src/checks/checks_g02/tests/test_shift_sum_phi_one.rs`, `code/rust/src/checks/checks_g09/tests/test_shift_sum_phi_one_mutations.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/floor_and_joints/der_11300_shift_sum_phi_one.md`, `dag/derivations/03_finite_obstruction/floor_and_joints/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`, `OWE-04`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/ShiftSumPhiOne.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-11301` · Curvature as a frame that comes back turned: cube-corner holonomy, trivial fold holonomy, and non-commuting hinges

- **Code**: `CORNER-FRAME-HOLONOMY` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `fold_transport_receipt`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/CornerHolonomy.lean (new core-only derivation; no imports; every theorem uses no axioms; structural obstruction on a declared finite frame transport, no physical reading). Frames are integer 3 x 3 matrices; inside a face of a cube nothing turns the frame, and crossing the fold from the face with outward normal n to the adjacent face with outward normal m turns it by the quarter turn about the fold line n x m (foldTurn); for any two adjacent faces this is a frame map taking n to m, crossing back gives its transpose, and it is one of the six quarter turns about the coordinate lines (fold_rule, fold_transports). A loop around a corner is taken counterclockwise seen from outside the cube unless it is called clockwise (orient a b c = 1 for the loop a -> b -> c, -1 for clockwise). (1) Around the corner where x = 1, y = 1, z = 1 meet, the holonomy H fixes the normal e_x of the starting face and turns its tangent plane by a quarter turn; it is not 1, its square is not 1, its fourth power is 1 (corner_holonomy_turns). H is qx, one quarter turn about e_x in the positive sense (e_y to e_z), and the corner's deficit 4 - 3 is one quarter turn (deficit_as_turn). Reading, no theorem: the deficit, sign included, is read as the turn H, loops taken counterclockwise seen from outside. (2) Crossing a fold out and back composes to 1 (fold_holonomy_trivial). Reading, no theorem: a loop around a point of a fold away from the corners does this, so bending without a corner leaves no trace. (3) Counterclockwise, the loops around all four corners (1,1,1), (1,-1,-1), (1,-1,1), (1,1,-1) of the face x = 1, started on that face, give the same turn qx (ccw_corner_loops_on_face); at every corner of the cube and from each of its three faces, the counterclockwise loop gives the positive quarter turn about the starting normal and the clockwise loop its transpose (every_corner_loop). The corner (1,-1,1) traversed the other way (clockwise, faces x = 1 -> y = -1 -> z = 1) gives H' = qx cubed, the transpose of H: H H' = 1 and H' is not H (clockwise_loop_inverse, corner_words). (4) The 24 frame maps that permute the coordinate axes with signs are pairwise distinct, contain 1 and are closed under the six quarter turns about the coordinate lines (cubeTurns_closed), so every product of those turns is among them (word_mem_cubeTurns); among the 24 the maps fixing e_x are the four powers of qx (face_stabiliser), and these commute (xTurns_commute). So a product of the six turns that fixes e_x is a power of qx (fixing_ex_is_x_turn), and two such products commute (face_holonomies_commute). Every fold crossing of the cube is one of the six turns (fold_rule). Reading, no theorem: a loop based on the face x = 1 is a sequence of fold crossings that brings e_x back, so the holonomies based on that face commute. (5) Two quarter-turn hinges along different lines (z and x) do not commute, and the product of the two hinge turns sends no coordinate axis to itself or to its negative (hinges_do_not_commute); it is a turn of order three about the diagonal (1,-1,1) (two_hinge_product_axis): these turns compose, where the cochain curvature d1 omega of DER-53 adds. (6) Supplied counts: with (V,E,F) = (8,12,6) for the cube and (26,48,24) for its 2 x 2 subdivision, the quarter-turn deficits 4 - k_v sum to 4 chi (cube_turn_count, arithmetic on those counts). Reading, no theorem: the added vertices are fold points and face centres, with holonomy 1. Reading, no theorem: no transport reads a length, so the holonomy is of degree zero in scale, against the linear scaling of d1 omega. Receipts: S0_lean_core_host and the fold transport rule (OWE-9300). Not claimed: a model of loops on the cube's surface beyond the three-face corner loops (other loops enter only as products of the six turns), a Regge action, dynamical lengths (IMG-08, OWE-46), a non-abelian gauge sector (IMG-07), or that hinges along different lines occur in a declared three-dimensional complex here; (5) is stated for the two hinge turns only. Fifteen statement mutations fail to compile.
  *Terms required*: `S0_lean_core_host`, `fold_transport_receipt`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-11301 requires explicit admission(s) provided by OWE-01.*
  - `OWE-9300` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-11301 is booked against the fold transport rule.*
  - `DER-53` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *DER-11301 answers the cochain-versus-deficit split of DER-53 with a deficit read as the turn of a frame map; it imports nothing from DER-53.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.CornerHolonomy` (`fm/lean/Math/WitnessedDifference/CornerHolonomy.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `fold_transport_receipt`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/CornerHolonomy.lean (new core-only derivation; no imports; every theorem uses no axioms; structural obstruction on a declared finite frame transport, no physical reading). Frames are integer 3 x 3 matrices; inside a face of a cube nothing turns the frame, and crossing the fold from the face with outward normal n to the adjacent face with outward normal m turns it by the quarter turn about the fold line n x m (foldTurn); for any two adjacent faces this is a frame map taking n to m, crossing back gives its transpose, and it is one of the six quarter turns about the coordinate lines (fold_rule, fold_transports). A loop around a corner is taken counterclockwise seen from outside the cube unless it is called clockwise (orient a b c = 1 for the loop a -> b -> c, -1 for clockwise). (1) Around the corner where x = 1, y = 1, z = 1 meet, the holonomy H fixes the normal e_x of the starting face and turns its tangent plane by a quarter turn; it is not 1, its square is not 1, its fourth power is 1 (corner_holonomy_turns). H is qx, one quarter turn about e_x in the positive sense (e_y to e_z), and the corner's deficit 4 - 3 is one quarter turn (deficit_as_turn). Reading, no theorem: the deficit, sign included, is read as the turn H, loops taken counterclockwise seen from outside. (2) Crossing a fold out and back composes to 1 (fold_holonomy_trivial). Reading, no theorem: a loop around a point of a fold away from the corners does this, so bending without a corner leaves no trace. (3) Counterclockwise, the loops around all four corners (1,1,1), (1,-1,-1), (1,-1,1), (1,1,-1) of the face x = 1, started on that face, give the same turn qx (ccw_corner_loops_on_face); at every corner of the cube and from each of its three faces, the counterclockwise loop gives the positive quarter turn about the starting normal and the clockwise loop its transpose (every_corner_loop). The corner (1,-1,1) traversed the other way (clockwise, faces x = 1 -> y = -1 -> z = 1) gives H' = qx cubed, the transpose of H: H H' = 1 and H' is not H (clockwise_loop_inverse, corner_words). (4) The 24 frame maps that permute the coordinate axes with signs are pairwise distinct, contain 1 and are closed under the six quarter turns about the coordinate lines (cubeTurns_closed), so every product of those turns is among them (word_mem_cubeTurns); among the 24 the maps fixing e_x are the four powers of qx (face_stabiliser), and these commute (xTurns_commute). So a product of the six turns that fixes e_x is a power of qx (fixing_ex_is_x_turn), and two such products commute (face_holonomies_commute). Every fold crossing of the cube is one of the six turns (fold_rule). Reading, no theorem: a loop based on the face x = 1 is a sequence of fold crossings that brings e_x back, so the holonomies based on that face commute. (5) Two quarter-turn hinges along different lines (z and x) do not commute, and the product of the two hinge turns sends no coordinate axis to itself or to its negative (hinges_do_not_commute); it is a turn of order three about the diagonal (1,-1,1) (two_hinge_product_axis): these turns compose, where the cochain curvature d1 omega of DER-53 adds. (6) Supplied counts: with (V,E,F) = (8,12,6) for the cube and (26,48,24) for its 2 x 2 subdivision, the quarter-turn deficits 4 - k_v sum to 4 chi (cube_turn_count, arithmetic on those counts). Reading, no theorem: the added vertices are fold points and face centres, with holonomy 1. Reading, no theorem: no transport reads a length, so the holonomy is of degree zero in scale, against the linear scaling of d1 omega. Receipts: S0_lean_core_host and the fold transport rule (OWE-9300). Not claimed: a model of loops on the cube's surface beyond the three-face corner loops (other loops enter only as products of the six turns), a Regge action, dynamical lengths (IMG-08, OWE-46), a non-abelian gauge sector (IMG-07), or that hinges along different lines occur in a declared three-dimensional complex here; (5) is stated for the two hinge turns only. Fifteen statement mutations fail to compile.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (19)**: `fold_transports`, `corner_holonomy_turns`, `fold_holonomy_trivial`, `among_mem`, `fold_rule`, `ccw_corner_loops_on_face`, `every_corner_loop`, `clockwise_loop_inverse`, `cubeTurns_closed`, `face_stabiliser`, `xTurns_commute`, `word_mem_cubeTurns`, `fixing_ex_is_x_turn`, `face_holonomies_commute`, `corner_words`, `hinges_do_not_commute`, `two_hinge_product_axis`, `cube_turn_count`, `deficit_as_turn`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/floor_and_joints/evidence/corner_holonomy_lean.json`
  - **Executable Rust checks (4)**: `code/rust/src/checks/checks_g02/src/corner_holonomy.rs`, `code/rust/src/checks/checks_g02/tests/test_corner_holonomy.rs`, `code/rust/src/checks/checks_g09/tests/test_corner_holonomy_mutations.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/floor_and_joints/der_11301_corner_holonomy.md`, `dag/derivations/03_finite_obstruction/floor_and_joints/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `CONDITIONALLY_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-9300`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/CornerHolonomy.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-9300` · Fold transport rule: crossing a fold turns a frame by the quarter turn about the fold line

- **Code**: `FOLD-TRANSPORT-RULE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  OWED: DER-11301 takes as its receipt that a frame carried across the fold between two faces of a cube is turned by the quarter turn about the shared line that takes one face normal to the next, crossing back by its transpose, and is not turned inside a face; DER-11301 also reads every fold crossing of the cube as one of the six quarter turns about the coordinate lines. It is the transport of the flattened strip of two squares read back in space. Owed: derive the rule from a declared developing map of two adjacent squares (each face a copy of the unit square, glued along one side), or from shift isometries of DER-9163, so that the turn is computed rather than supplied.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-9300 requires explicit admission(s) provided by OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: OWED: DER-11301 takes as its receipt that a frame carried across the fold between two faces of a cube is turned by the quarter turn about the shared line that takes one face normal to the next, crossing back by its transpose, and is not turned inside a face; DER-11301 also reads every fold crossing of the cube as one of the six quarter turns about the coordinate lines. It is the transport of the flattened strip of two squares read back in space. Owed: derive the rule from a declared developing map of two adjacent squares (each face a copy of the unit square, glued along one side), or from shift isometries of DER-9163, so that the turn is computed rather than supplied.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/floor_and_joints/der_11301_corner_holonomy.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-9301` · Least shift sum against Phi_1 for tables that are not antisymmetric

- **Code**: `SHIFT-SUM-PHI1-NON-ANTISYMMETRIC` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16206` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  OWED: the relation between the least shift sum (min over g of the shift sum of DER-97) and Phi_1 for integer tables that are not antisymmetric. Known from DER-11300: at each shift g the shift sum is the loop sum plus the unit-weight objective on the complete graph K_n at g for e(x,y) plus the same objective at g for -e(y,x) (shiftSum_doubled); at every g it is at least the loop sum plus the two-way sum over x < y of |e(x,y) + e(y,x)| (shiftSum_ge_twoWay); and the least shift sum is not the loop sum plus the two least objectives: for the table e(0,1) = e(1,0) = 1 on two terms the least shift sum is 2 while the loop sum and both least objectives are 0 (swapState_least_gap). Owed: a closed form, or a checked two-sided bound, for the least shift sum on that class, stated against Phi_1 on a declared complex. Reconstruction: DER-16206 checks the following result. The least integer shift sum lies between the loop cost plus the pair disagreement and that same lower bound plus twice the oriented complete-graph objective at any comparison potential.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `DER-11300` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The least-value relation with Phi_1 for tables that are not antisymmetric stays owed beside the identity at each shift at DER-11300.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-9301 is booked against the constructive host receipt of OWE-01.*
  - `DER-16206` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Two-sided bounds for the least integer shift on the stated carrier.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16206` (`DER-16206` (`WitnessedDifference.ShiftMinimumBounds`: `reverse_cost_le`, `minimum_bounds`)). Retrieve `DER-16206` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: OWED: the relation between the least shift sum (min over g of the shift sum of DER-97) and Phi_1 for integer tables that are not antisymmetric. Known from DER-11300: at each shift g the shift sum is the loop sum plus the unit-weight objective on the complete graph K_n at g for e(x,y) plus the same objective at g for -e(y,x) (shiftSum_doubled); at every g it is at least the loop sum plus the two-way sum over x < y of |e(x,y) + e(y,x)| (shiftSum_ge_twoWay); and the least shift sum is not the loop sum plus the two least objectives: for the table e(0,1) = e(1,0) = 1 on two terms the least shift sum is 2 while the loop sum and both least objectives are 0 (swapState_least_gap). Owed: a closed form, or a checked two-sided bound, for the least shift sum on that class, stated against Phi_1 on a declared complex. Reconstruction: DER-16206 checks the following result. The least integer shift sum lies between the loop cost plus the pair disagreement and that same lower bound plus twice the oriented complete-graph objective at any comparison potential.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16206`
  - **Lean verification receipt**: `see discharging node(s) `DER-16206``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16206`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/floor_and_joints/der_11300_shift_sum_phi_one.md`, `dag/derivations/08_spine/obligation_derivations/repair.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16206`. Retrieve `DER-16206` for its exact statement, terms, and evidence.

---

### `DER-12700` · A Regge action on box cells and its exact finite Euler-Lagrange step: one equation per zone, flat complexes fix no length, the four-cube boundary has no stationary geometry

- **Code**: `BOX-REGGE-EXACT-STEP` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `box_angle_terms`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/BoxReggeAction.lean (new core-only derivation; no imports; axioms within propext and Quot.sound; integers only; a structural statement on a declared finite variational problem, no physical reading). Terms declared before anything is varied: the complex is a finite list of hinges (edges of a three-dimensional complex of box cells), each with the number of cells around it and the zone whose length it carries; every cell is a rectangular box, so the four parallel edges of a cell carry one length and lengths live on zones; a geometry is a map from zones to integer lengths, nondegenerate when every length is positive; the hinge deficit in quarter turns is 4 minus the number of cells (that each box contributes one quarter turn at each edge whatever its sides is the box-angle term, OWE-10700; the integer part is checked: the two face normals at each edge direction of a box are coordinate axes independent of the sides with dot product zero, box_normals_orthogonal); the hinge measure is the edge length; the action is the sum over hinges of deficit times length; a variation adds integers to the lengths and zones marked fixed are boundary data. (1) The step is exact: action(L + delta) = action(L) + action(delta), with no second-order remainder and no Schlafli term, because no deficit reads a length (action_add). Moving one zone by e changes the action by exactly e times the zone total, the sum of the deficits in that zone (first_variation), and the action regroups by zone (action_regroup). (2) The finite Euler-Lagrange equation: the action is stationary under every variation that keeps the boundary zones fixed exactly when every free zone has zone total zero (stationary_iff); one equation per free zone, not one per hinge. (3) When every hinge has four cells the action is zero for every geometry and stationary for every boundary choice: the equation fixes no length (flat_action_zero, flat_stationary). (4) On a declared hinge table with deficits +1 and -1 in one zone (a table only; realisation by a closed box complex is not claimed) the action is stationary while no hinge is flat (per_zone_weaker): under box variations stationarity is weaker than flatness at every hinge. (5) Fixture, the boundary of the four-cube, generated from its 8 cubical facets: 32 hinges, each in 3 facets, zones taken by axis (the box condition holds by construction; Rust computes the zones from the cells and finds the same four), zone totals 8 each; the action is 8 (L0 + L1 + L2 + L3), positive on every nondegenerate geometry; shrinking a zone by 1 lowers it by 8; no geometry is stationary while any zone is free (tess_cells, tess_zone_totals, tess_action, tess_action_positive, tess_shrinks, tess_no_stationary_geometry). Rust builds complexes from their cells and computes the zones by union of parallel edges in each cell: on the four-cube boundary it reproduces 32 hinges, 4 zones, totals 8; on the cubical three-torus of n^3 cubes (n = 3, 4, 5) every hinge has 4 cells, there are 3n slab zones, the action is 0 and every geometry is stationary; on an open n x n x n block (n = 1..5) every slab zone meets the surface with total 8n + 4, so without a boundary term the equation is not met; the exact step and the first variation hold on 200 sampled integer geometries and moves. Eleven statement mutations fail to compile. Not claimed: the Einstein equations; a simplicial Regge step with angles that depend on lengths, which needs the Schlafli identity and a host for angles (OWE-10701); a boundary term (OWE-10701); a continuum limit, units, coupling to matter, or dynamical lengths in any physical sense (IMG-08, OWE-46).
  *Terms required*: `S0_lean_core_host`, `box_angle_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-12700 is booked against the constructive host receipt of OWE-01.*
  - `OWE-10700` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-12700 is booked against the box-angle term.*
  - `DER-53` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *DER-53 separates cochain curvature from the Regge deficit; DER-12700 varies a sum of deficits times hinge sizes on box cells. It imports nothing from DER-53.*
  - `DER-11301` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *DER-11301 reads a two-dimensional deficit as a frame turn; DER-12700 counts three-dimensional hinge deficits in the same quarter turns. It imports nothing from DER-11301.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.BoxReggeAction` (`fm/lean/BoxReggeAction.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `box_angle_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/BoxReggeAction.lean (new core-only derivation; no imports; axioms within propext and Quot.sound; integers only; a structural statement on a declared finite variational problem, no physical reading). Terms declared before anything is varied: the complex is a finite list of hinges (edges of a three-dimensional complex of box cells), each with the number of cells around it and the zone whose length it carries; every cell is a rectangular box, so the four parallel edges of a cell carry one length and lengths live on zones; a geometry is a map from zones to integer lengths, nondegenerate when every length is positive; the hinge deficit in quarter turns is 4 minus the number of cells (that each box contributes one quarter turn at each edge whatever its sides is the box-angle term, OWE-10700; the integer part is checked: the two face normals at each edge direction of a box are coordinate axes independent of the sides with dot product zero, box_normals_orthogonal); the hinge measure is the edge length; the action is the sum over hinges of deficit times length; a variation adds integers to the lengths and zones marked fixed are boundary data. (1) The step is exact: action(L + delta) = action(L) + action(delta), with no second-order remainder and no Schlafli term, because no deficit reads a length (action_add). Moving one zone by e changes the action by exactly e times the zone total, the sum of the deficits in that zone (first_variation), and the action regroups by zone (action_regroup). (2) The finite Euler-Lagrange equation: the action is stationary under every variation that keeps the boundary zones fixed exactly when every free zone has zone total zero (stationary_iff); one equation per free zone, not one per hinge. (3) When every hinge has four cells the action is zero for every geometry and stationary for every boundary choice: the equation fixes no length (flat_action_zero, flat_stationary). (4) On a declared hinge table with deficits +1 and -1 in one zone (a table only; realisation by a closed box complex is not claimed) the action is stationary while no hinge is flat (per_zone_weaker): under box variations stationarity is weaker than flatness at every hinge. (5) Fixture, the boundary of the four-cube, generated from its 8 cubical facets: 32 hinges, each in 3 facets, zones taken by axis (the box condition holds by construction; Rust computes the zones from the cells and finds the same four), zone totals 8 each; the action is 8 (L0 + L1 + L2 + L3), positive on every nondegenerate geometry; shrinking a zone by 1 lowers it by 8; no geometry is stationary while any zone is free (tess_cells, tess_zone_totals, tess_action, tess_action_positive, tess_shrinks, tess_no_stationary_geometry). Rust builds complexes from their cells and computes the zones by union of parallel edges in each cell: on the four-cube boundary it reproduces 32 hinges, 4 zones, totals 8; on the cubical three-torus of n^3 cubes (n = 3, 4, 5) every hinge has 4 cells, there are 3n slab zones, the action is 0 and every geometry is stationary; on an open n x n x n block (n = 1..5) every slab zone meets the surface with total 8n + 4, so without a boundary term the equation is not met; the exact step and the first variation hold on 200 sampled integer geometries and moves. Eleven statement mutations fail to compile. Not claimed: the Einstein equations; a simplicial Regge step with angles that depend on lengths, which needs the Schlafli identity and a host for angles (OWE-10701); a boundary term (OWE-10701); a continuum limit, units, coupling to matter, or dynamical lengths in any physical sense (IMG-08, OWE-46).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (23)**: `box_normals_orthogonal`, `action_add`, `action_smul`, `action_unit`, `first_variation`, `sumBelow_add`, `sumBelow_single`, `sumBelow_zero`, `action_regroup`, `stationary_iff`, `flat_action_zero`, `flat_stationary`, `per_zone_weaker`, `tess_edges_and_facets`, `tess_zones_respect_boxes`, `tess_cells`, `tess_zones`, `tess_zone_totals`, `tess_action`, `tess_not_stationary`, `tess_shrinks`, `tess_no_stationary_geometry`, `tess_action_positive`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/gravity/evidence/box_regge_action_lean.json`
  - **Executable Rust checks (4)**: `code/rust/src/checks/checks_g02/src/box_regge_action.rs`, `code/rust/src/checks/checks_g02/tests/test_box_regge_action.rs`, `code/rust/src/checks/checks_g09/tests/test_box_regge_action_mutations.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12700_box_regge_action.md`, `dag/derivations/08_spine/milestones/top_ten_milestones.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `CONDITIONALLY_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-10700`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/BoxReggeAction.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-10700` · Box-angle term: each box cell contributes one quarter turn at each of its edges, whatever its side lengths

- **Code**: `BOX-ANGLE-TERMS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  OWED: DER-12700 takes as a term that the angle around an edge of a complex of box cells is counted in quarter turns, one per cell, so that the deficit is 4 minus the number of cells and does not depend on the lengths. Checked in DER-12700: the two face normals at each edge direction of a box are coordinate axes that do not read the side lengths and have integer dot product zero (box_normals_orthogonal). Owed: compute the quarter turn rather than read it from orthogonality, for example by carrying a frame around the edge through the cells with the fold rule of DER-11301 (itself booked against OWE-9300) one dimension up, and show that four cells bring it back unturned.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-10700 is booked against the constructive host receipt of OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: OWED: DER-12700 takes as a term that the angle around an edge of a complex of box cells is counted in quarter turns, one per cell, so that the deficit is 4 minus the number of cells and does not depend on the lengths. Checked in DER-12700: the two face normals at each edge direction of a box are coordinate axes that do not read the side lengths and have integer dot product zero (box_normals_orthogonal). Owed: compute the quarter turn rather than read it from orthogonality, for example by carrying a frame around the edge through the cells with the fold rule of DER-11301 (itself booked against OWE-9300) one dimension up, and show that four cells bring it back unturned.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12700_box_regge_action.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-10701` · Simplicial Regge step with length-dependent angles, and a boundary term

- **Code**: `SIMPLICIAL-REGGE-STEP-AND-BOUNDARY-TERM` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-12700`, `DER-12710` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  OWED: DER-12700 varies a Regge action whose deficits do not read the lengths (box cells), so its step is exact and has no Schlafli term. Owed, as two separate items: (a) on a declared triangulation with lengths that satisfy the triangle and simplex inequalities, the first variation of the sum of hinge deficits times hinge sizes equals the sum of deficits times the variations of the hinge sizes (the Schlafli identity), over a declared host for angles, which the integer core does not supply; (b) a boundary term for complexes with boundary such that fixing the boundary lengths makes the open block of DER-12700, whose slab zones meet the surface with total 8n + 4, a stationary point. Neither is a claim about the Einstein equations; physical readings stay with IMG-08. Reconstruction: See the derivation for the general argument, its host, and the scope of the checked declarations. Reconstruction: The ordinary real host supplies unit normals and differentiable dihedral angles on nondegenerate Euclidean tetrahedra. The face-boundary calculation gives the geometric Schlaefli variation. The separate open-block counterterm and stationarity are checked in FiniteGravityObstructions. The real-angle calculation is a written proof.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-10701 is booked against the constructive host receipt of OWE-01.*
  - `DER-12700` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Length-independent box variation extends to the declared real tetrahedral host by the face-boundary proof.*
  - `DER-12710` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolves OWE-10701 part b via the open-block GHY boundary counterterm; part a Schlafli stays open.*
  - `DER-15011` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Certifies the radical-free rational algebraic core of d = 3 and d = 4 Schlafli and narrows OWE-10701 part (a) to an analytic differentiable-angle realization while keeping OWE-10701 open.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12700`, `DER-12710` (`DER-12700` (`WitnessedDifference.BoxReggeAction`: `box_normals_orthogonal`, `action_add`, `action_smul`, `action_unit`), `DER-12710` (`WitnessedDifference.FiniteGravityObstructions`: `dot4_comm`, `dot4_add_r`, `dot4_sub_r`, `dot4_scale_r`)). Retrieve `DER-12700`, `DER-12710` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: OWED: DER-12700 varies a Regge action whose deficits do not read the lengths (box cells), so its step is exact and has no Schlafli term. Owed, as two separate items: (a) on a declared triangulation with lengths that satisfy the triangle and simplex inequalities, the first variation of the sum of hinge deficits times hinge sizes equals the sum of deficits times the variations of the hinge sizes (the Schlafli identity), over a declared host for angles, which the integer core does not supply; (b) a boundary term for complexes with boundary such that fixing the boundary lengths makes the open block of DER-12700, whose slab zones meet the surface with total 8n + 4, a stationary point. Neither is a claim about the Einstein equations; physical readings stay with IMG-08. Reconstruction: See the derivation for the general argument, its host, and the scope of the checked declarations. Reconstruction: The ordinary real host supplies unit normals and differentiable dihedral angles on nondegenerate Euclidean tetrahedra. The face-boundary calculation gives the geometric Schlaefli variation. The separate open-block counterterm and stationarity are checked in FiniteGravityObstructions. The real-angle calculation is a written proof.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-12700`, `DER-12710`
  - **Lean verification receipt**: `see discharging node(s) `DER-12700`, `DER-12710``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-12700`, `DER-12710`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12700_box_regge_action.md`, `dag/derivations/08_spine/obligation_derivations/geometry.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12700`, `DER-12710`. Retrieve `DER-12700`, `DER-12710` for its exact statement, terms, and evidence.

---

### `DER-12701` · Area spectrum as a finite fixture: one Casimir n(n+2) on every weight of a spin ladder, smallest nonzero level 3 at spin one half, never a perfect square

- **Code**: `AREA-SPECTRUM-LADDER` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `su2_ladder_terms`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/AreaSpectrumLadder.lean (new core-only derivation; no imports; axioms within propext and Quot.sound; integers only, spins doubled, n = 2j and k = 2m; a formal identity on integer tables kept as a finite fixture of the loop-quantum-gravity area spectrum, not a theory of gravity). Terms: the spin-j ladder with weights m = -j..j and squared raising coefficient (j - m)(j + m + 1), four times which is ladder n k = (n - k)(n + k + 2) (su2_ladder_terms, OWE-10702); the reading of the Casimir as an area and the factor 8 pi gamma l_P^2 are imported and not claimed. (1) On every weight the Casimir is the same: ladder n k + k^2 + 2k = n(n + 2), four times j(j + 1), for all integers n and k (casimir_on_ladder). (2) Consecutive coefficients differ by the weight: ladder n (k - 2) - ladder n k = 4k, the doubled form of [J+, J-] = 2 J_z (ladder_commutator). (3) The coefficient vanishes at the top weight and below the bottom one and is positive strictly inside, so the ladder has n + 1 weights (ladder_ends, ladder_positive_inside). (4) The squared levels n(n + 2) are 0, 3, 8, 15; the smallest nonzero is 3 at spin one half; they strictly increase with gap 2n + 3 (area2_values, area2_smallest, area2_gap, area2_strict_mono). (5) For n at least 1, n(n + 2) is never a perfect square, since n^2 < n(n + 2) < (n + 1)^2 (area2_not_square): no nonzero level is a rational multiple of the unit. Rust (code/rust/src/checks/checks_g02/src/six_j.rs) checks the ladder identities on every weight for n up to 40 and the non-square property and gap for n up to 10,000. Seven statement mutations fail to compile. Not claimed: that the Casimir is an area, the value of gamma or l_P (OWE-10704), the area of several punctures (a sum of square roots, not compared here), or any theory of gravity.
  *Terms required*: `S0_lean_core_host`, `su2_ladder_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-12701 is booked against the constructive host receipt of OWE-01.*
  - `OWE-10702` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-12701 is booked against the spin ladder terms.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.AreaSpectrumLadder` (`fm/lean/Math/WitnessedDifference/AreaSpectrumLadder.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `su2_ladder_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/AreaSpectrumLadder.lean (new core-only derivation; no imports; axioms within propext and Quot.sound; integers only, spins doubled, n = 2j and k = 2m; a formal identity on integer tables kept as a finite fixture of the loop-quantum-gravity area spectrum, not a theory of gravity). Terms: the spin-j ladder with weights m = -j..j and squared raising coefficient (j - m)(j + m + 1), four times which is ladder n k = (n - k)(n + k + 2) (su2_ladder_terms, OWE-10702); the reading of the Casimir as an area and the factor 8 pi gamma l_P^2 are imported and not claimed. (1) On every weight the Casimir is the same: ladder n k + k^2 + 2k = n(n + 2), four times j(j + 1), for all integers n and k (casimir_on_ladder). (2) Consecutive coefficients differ by the weight: ladder n (k - 2) - ladder n k = 4k, the doubled form of [J+, J-] = 2 J_z (ladder_commutator). (3) The coefficient vanishes at the top weight and below the bottom one and is positive strictly inside, so the ladder has n + 1 weights (ladder_ends, ladder_positive_inside). (4) The squared levels n(n + 2) are 0, 3, 8, 15; the smallest nonzero is 3 at spin one half; they strictly increase with gap 2n + 3 (area2_values, area2_smallest, area2_gap, area2_strict_mono). (5) For n at least 1, n(n + 2) is never a perfect square, since n^2 < n(n + 2) < (n + 1)^2 (area2_not_square): no nonzero level is a rational multiple of the unit. Rust (code/rust/src/checks/checks_g02/src/six_j.rs) checks the ladder identities on every weight for n up to 40 and the non-square property and gap for n up to 10,000. Seven statement mutations fail to compile. Not claimed: that the Casimir is an area, the value of gamma or l_P (OWE-10704), the area of several punctures (a sum of square roots, not compared here), or any theory of gravity.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `casimir_on_ladder`, `ladder_commutator`, `ladder_ends`, `ladder_positive_inside`, `area2_values`, `area2_smallest`, `area2_gap`, `area2_strict_mono`, `area2_not_square`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/gravity/evidence/area_spectrum_ladder_lean.json`
  - **Executable Rust checks (4)**: `code/rust/src/checks/checks_g02/src/six_j.rs`, `code/rust/src/checks/checks_g02/tests/test_area_spectrum_six_j.rs`, `code/rust/src/checks/checks_g09/tests/test_area_spectrum_ladder_mutations.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12701_area_spectrum_ladder.md`, `dag/derivations/03_finite_obstruction/gravity/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `CONDITIONALLY_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-10702`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/AreaSpectrumLadder.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12702` · Exact SU(2) 6j symbols as finite fixtures: closed form at a zero entry, all 24 tetrahedral symmetries and orthogonality, checked exactly as a rational times a square root

- **Code**: `SIX-J-EXACT-FIXTURES` · **Bucket**: `DERIVED` · **Status Detail**: `RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `su2_racah_terms`
- **1. Statement and Terms (`holds_on`)**:
  FINITE_COMPUTATION, Rust only, no Lean. In code/rust/src/checks/checks_g02/src/six_j.rs (new), SU(2) 6j symbols are computed exactly, with spins doubled, by the Racah formula (su2_racah_terms, OWE-10703: the formula is supplied, not derived here from the recoupling of ladder representations): each symbol is kept as a rational Racah sum S times the square root of a rational D, the product of four squared triangle coefficients, so its square and sign are exact; no floats. code/rust/src/checks/checks_g02/tests/test_area_spectrum_six_j.rs checks: the closed form {a b c; 0 c b} = (-1)^(a+b+c)/sqrt((2b+1)(2c+1)) for all admissible a, b, c up to spin 3; the values {1 1 1; 1 1 1} = 1/6 and {1/2 1/2 1; 1/2 1/2 0} = 1/2; all 24 tetrahedral symmetries, exactly, on every admissible symbol with spins up to 3; orthogonality, sum over x of (2x+1)(2p+1){a b x; c d p}{a b x; c d q} = delta_pq, exactly, for all a, b, c, d up to spin 2 (for p different from q the rational factor multiplying the common root is shown to be zero); and that inadmissible triads are refused. Kept as fixtures for TFQM's loop-quantum-gravity targets. Not claimed: a spin-foam amplitude, the Ponzano-Regge asymptotics (which relate 6j symbols to the Regge action of a tetrahedron and need a real host), or any theory of gravity.
  *Terms required*: `S0_lean_core_host`, `su2_racah_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-12702 is booked against the constructive host receipt of OWE-01.*
  - `OWE-10703` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-12702 is booked against the supplied Racah formula.*
  - `DER-12701` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The ladder of DER-12701 is the representation the 6j symbols of DER-12702 recouple; DER-12702 does not use DER-12701.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `none` (`none`) and Rust implementation `code/rust/src/checks/checks_g02/src/six_j.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `su2_racah_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: FINITE_COMPUTATION, Rust only, no Lean. In code/rust/src/checks/checks_g02/src/six_j.rs (new), SU(2) 6j symbols are computed exactly, with spins doubled, by the Racah formula (su2_racah_terms, OWE-10703: the formula is supplied, not derived here from the recoupling of ladder representations): each symbol is kept as a rational Racah sum S times the square root of a rational D, the product of four squared triangle coefficients, so its square and sign are exact; no floats. code/rust/src/checks/checks_g02/tests/test_area_spectrum_six_j.rs checks: the closed form {a b c; 0 c b} = (-1)^(a+b+c)/sqrt((2b+1)(2c+1)) for all admissible a, b, c up to spin 3; the values {1 1 1; 1 1 1} = 1/6 and {1/2 1/2 1; 1/2 1/2 0} = 1/2; all 24 tetrahedral symmetries, exactly, on every admissible symbol with spins up to 3; orthogonality, sum over x of (2x+1)(2p+1){a b x; c d p}{a b x; c d q} = delta_pq, exactly, for all a, b, c, d up to spin 2 (for p different from q the rational factor multiplying the common root is shown to be zero); and that inadmissible triads are refused. Kept as fixtures for TFQM's loop-quantum-gravity targets. Not claimed: a spin-foam amplitude, the Ponzano-Regge asymptotics (which relate 6j symbols to the Regge action of a tetrahedron and need a real host), or any theory of gravity.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g02/tests/test_area_spectrum_six_j.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12702_six_j_fixtures.md`, `dag/derivations/03_finite_obstruction/gravity/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: RUST_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-10703`. All formal statements are scoped to the finite/constructive models checked in `none`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-10703` · Racah formula for 6j symbols: supplied, not derived from recoupling

- **Code**: `SU2-RACAH-TERMS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  OWED: DER-12702 computes 6j symbols by the Racah formula, which it supplies. Owed: derive the 6j symbols as recoupling coefficients of three ladder representations on a declared finite carrier (from the ladder of OWE-10702), and check the Biedenharn-Elliott identity exactly; then, separately, the relation of 6j symbols to the Regge action of a tetrahedron (Ponzano-Regge), which needs a real host and stays with OWE-10701 and IMG-08.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-10703 is booked against the constructive host receipt of OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: OWED: DER-12702 computes 6j symbols by the Racah formula, which it supplies. Owed: derive the 6j symbols as recoupling coefficients of three ladder representations on a declared finite carrier (from the ladder of OWE-10702), and check the Biedenharn-Elliott identity exactly; then, separately, the relation of 6j symbols to the Regge action of a tetrahedron (Ponzano-Regge), which needs a real host and stays with OWE-10701 and IMG-08.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12702_six_j_fixtures.md`, `dag/derivations/03_finite_obstruction/gravity/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-10704` · Units: Newton's constant, the Planck length and the Barbero-Immirzi parameter are not in the Codex

- **Code**: `GRAVITY-UNITS` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-12710` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-12710. OWED: no node supplies a unit of length, Newton's constant, the Planck length or the Barbero-Immirzi parameter gamma. DER-12700 counts lengths in an unnamed integer unit and DER-12701 counts area levels in the unit of the square root of the Casimir. Owed: a declared unit with its terms, or a decisive negative that the finite chain fixes none (compare the hbar negative of PR #293, which forced a denominator and no physical size).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-10704 is booked against the constructive host receipt of OWE-01.*
  - `DER-12701` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Area levels are counted in the unit of the root of the Casimir; physical units are owed.*
  - `DER-12710` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-10704 by showing positive integer length rescaling fixes no gravitational unit.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12710` (`DER-12710` (`WitnessedDifference.FiniteGravityObstructions`: `dot4_comm`, `dot4_add_r`, `dot4_sub_r`, `dot4_scale_r`)). Retrieve `DER-12710` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-12710. OWED: no node supplies a unit of length, Newton's constant, the Planck length or the Barbero-Immirzi parameter gamma. DER-12700 counts lengths in an unnamed integer unit and DER-12701 counts area levels in the unit of the square root of the Casimir. Owed: a declared unit with its terms, or a decisive negative that the finite chain fixes none (compare the hbar negative of PR #293, which forced a denominator and no physical size).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-12710`
  - **Lean verification receipt**: `see discharging node(s) `DER-12710``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-12710`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12710`. Retrieve `DER-12710` for its exact statement, terms, and evidence.

---

### `OWE-10705` · Coupling to matter: no stress-energy source enters any finite gravity node

- **Code**: `GRAVITY-MATTER-COUPLING` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-12710` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-12710. OWED: DER-12700 varies a vacuum action; no node adds a matter term to it, so nothing yet plays the role of a source on the right side of a field equation. Owed: a declared finite matter term (for example a cost on cells or zones) added to the box Regge action, with the resulting one-equation-per-zone law stated and checked, and its terms listed.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-10705 is booked against the constructive host receipt of OWE-01.*
  - `DER-12700` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The box Regge action is a vacuum action; a matter term is owed.*
  - `DER-12710` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-10705 via the sourced zone law and metric-stiffness dichotomy.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12710` (`DER-12710` (`WitnessedDifference.FiniteGravityObstructions`: `dot4_comm`, `dot4_add_r`, `dot4_sub_r`, `dot4_scale_r`)). Retrieve `DER-12710` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-12710. OWED: DER-12700 varies a vacuum action; no node adds a matter term to it, so nothing yet plays the role of a source on the right side of a field equation. Owed: a declared finite matter term (for example a cost on cells or zones) added to the box Regge action, with the resulting one-equation-per-zone law stated and checked, and its terms listed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-12710`
  - **Lean verification receipt**: `see discharging node(s) `DER-12710``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-12710`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12710`. Retrieve `DER-12710` for its exact statement, terms, and evidence.

---

### `OWE-10706` · Any limit: refinement of box or simplicial complexes toward a smooth geometry

- **Code**: `GRAVITY-CONTINUUM-LIMIT` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16207` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  OWED: every gravity node is finite and fixed in size. No refinement sequence, convergence statement or limit toward a smooth metric is stated. Owed: a declared refinement of a box complex with a stated quantity whose change under refinement is checked; the smooth tier itself needs the real-analysis host of OWE-46. Reconstruction: DER-16207 checks the following result. Each level-(n+1) cell has a unique parent and octant, and the summed geometric volume of the eight children equals the parent volume.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-10706 is booked against the constructive host receipt of OWE-01.*
  - `DER-12700` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The box Regge action is on a fixed finite complex; any refinement or limit is owed.*
  - `DER-16207` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Dyadic refinement of a finite three-dimensional box on the stated carrier.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16207` (`DER-16207` (`WitnessedDifference.BoxSubdivision`: `locate_child`, `child_locate`, `volume_conservation`)). Retrieve `DER-16207` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: OWED: every gravity node is finite and fixed in size. No refinement sequence, convergence statement or limit toward a smooth metric is stated. Owed: a declared refinement of a box complex with a stated quantity whose change under refinement is checked; the smooth tier itself needs the real-analysis host of OWE-46. Reconstruction: DER-16207 checks the following result. Each level-(n+1) cell has a unique parent and octant, and the summed geometric volume of the eight children equals the parent volume.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16207`
  - **Lean verification receipt**: `see discharging node(s) `DER-16207``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16207`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/README.md`, `dag/derivations/08_spine/obligation_derivations/geometry.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16207`. Retrieve `DER-16207` for its exact statement, terms, and evidence.

---

### `DER-12703` · A ruler that varies, or only a coordinate change: the transport class of a step cost, read from its plaquettes, separates the two; every p = 5 self-composer is only a coordinate change

- **Code**: `RULER-TRANSPORT-CLASS` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `ruler_presentation_terms`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/RulerTransport.lean (new core-only derivation; no imports; axioms within propext and Quot.sound; integer tables, read mod p for a kernel z^{c(x,u)}; a formal identity, not a theory of gravity). Terms (ruler_presentation_terms, OWE-10707): the permitted presentation changes of a step cost c(x, u) are one relabelling sigma of the sites applied to both ends of the step, onsite terms f(x) and h(u), and a constant; that these and only these leave the dynamics the same is the term. Loop readout: plaq c x y u v = c(x,u) - c(x,v) - c(y,u) + c(y,v), the mixed second difference over two sources and two targets. (1) The readout does not see onsite terms or a constant (plaq_onsite), and under a relabelling sigma on both ends it is carried along, plaq of the relabelled cost at (x,y,u,v) being the old readout at (sigma x, sigma y, sigma u, sigma v) (plaq_relabel). (2) For c = k phi(x) psi(u) the readout is k (phi x - phi y)(psi u - psi v) (plaq_bilinear): source and target coordinates phi and psi may differ, and T = psi o phi^-1 is the transport data. The translation-invariant quadratic a(u - x)^2 + b(u - x) + e has readout -2a (x - y)(u - v), bilinear with phi = psi and T = 1 (plaq_quadratic). (3) Every permutation of Z/3 is affine (z3_all_affine); the PR #293 site permutation (0, 2, 1, 3, 4) on Z/5 is not (z5_witness_not_affine). Rust (code/rust/src/checks/checks_g02/src/ruler_transport.rs) shows that the class of T in the double cosets Aff(p) \ Sym(p) / Aff(p) is recovered from the readout alone and is unchanged by every permitted change (random checks at p = 5 and 7), counts the classes exactly (p = 3: one class of 6; p = 5: 20 and 100; p = 7: 42, 294, 588, 588, 882, 882, 1764), puts every relabelled quadratic in the trivial class and the PR #293 witness x sigma(y) in the other p = 5 class, and shows that relabelling source and target separately would erase the class (so the invariant exists only because one sigma acts on both ends). At p = 5 all 144 dephased mass-keeping tables of PR #293 are bilinear, so their transport is defined: 24 lie in the trivial class and 120 in the other. The 480 self-composing representatives of PR #293's census (k u(x)u(y) + c u(y)^2 + d u(y)) all lie in the trivial class, and their dephased parts are exactly those 24: on that census, self-composition at p = 5 admits only transported relabellings and onsite terms, and the place-dependent costs it allows are coordinate changes, not a varying ruler. Seven statement mutations fail to compile. Not claimed: that a nontrivial class is a gravitational field, a curvature or a metric; any readout over several steps (OWE-10708); a classification for primes above 7; that PR #293's census of self-composers is re-derived here (it is used as stated).
  *Terms required*: `S0_lean_core_host`, `ruler_presentation_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node DER-12703 is booked against the constructive host receipt of OWE-01.*
  - `OWE-10707` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-12703 is booked against the ruler presentation terms.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.RulerTransport` (`fm/lean/RulerTransport.lean`) and Rust implementation `code/rust/src/checks/checks_g02/src/ruler_transport.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `ruler_presentation_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/RulerTransport.lean (new core-only derivation; no imports; axioms within propext and Quot.sound; integer tables, read mod p for a kernel z^{c(x,u)}; a formal identity, not a theory of gravity). Terms (ruler_presentation_terms, OWE-10707): the permitted presentation changes of a step cost c(x, u) are one relabelling sigma of the sites applied to both ends of the step, onsite terms f(x) and h(u), and a constant; that these and only these leave the dynamics the same is the term. Loop readout: plaq c x y u v = c(x,u) - c(x,v) - c(y,u) + c(y,v), the mixed second difference over two sources and two targets. (1) The readout does not see onsite terms or a constant (plaq_onsite), and under a relabelling sigma on both ends it is carried along, plaq of the relabelled cost at (x,y,u,v) being the old readout at (sigma x, sigma y, sigma u, sigma v) (plaq_relabel). (2) For c = k phi(x) psi(u) the readout is k (phi x - phi y)(psi u - psi v) (plaq_bilinear): source and target coordinates phi and psi may differ, and T = psi o phi^-1 is the transport data. The translation-invariant quadratic a(u - x)^2 + b(u - x) + e has readout -2a (x - y)(u - v), bilinear with phi = psi and T = 1 (plaq_quadratic). (3) Every permutation of Z/3 is affine (z3_all_affine); the PR #293 site permutation (0, 2, 1, 3, 4) on Z/5 is not (z5_witness_not_affine). Rust (code/rust/src/checks/checks_g02/src/ruler_transport.rs) shows that the class of T in the double cosets Aff(p) \ Sym(p) / Aff(p) is recovered from the readout alone and is unchanged by every permitted change (random checks at p = 5 and 7), counts the classes exactly (p = 3: one class of 6; p = 5: 20 and 100; p = 7: 42, 294, 588, 588, 882, 882, 1764), puts every relabelled quadratic in the trivial class and the PR #293 witness x sigma(y) in the other p = 5 class, and shows that relabelling source and target separately would erase the class (so the invariant exists only because one sigma acts on both ends). At p = 5 all 144 dephased mass-keeping tables of PR #293 are bilinear, so their transport is defined: 24 lie in the trivial class and 120 in the other. The 480 self-composing representatives of PR #293's census (k u(x)u(y) + c u(y)^2 + d u(y)) all lie in the trivial class, and their dephased parts are exactly those 24: on that census, self-composition at p = 5 admits only transported relabellings and onsite terms, and the place-dependent costs it allows are coordinate changes, not a varying ruler. Seven statement mutations fail to compile. Not claimed: that a nontrivial class is a gravitational field, a curvature or a metric; any readout over several steps (OWE-10708); a classification for primes above 7; that PR #293's census of self-composers is re-derived here (it is used as stated).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `plaq_onsite`, `plaq_relabel`, `plaq_bilinear`, `plaq_quadratic`, `z3_all_affine`, `z5_witness_not_affine`
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/gravity/evidence/ruler_transport_lean.json`
  - **Executable Rust checks (3)**: `code/rust/src/checks/checks_g02/tests/test_ruler_transport.rs`, `code/rust/src/checks/checks_g09/tests/test_ruler_transport_mutations.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12703_ruler_transport.md`, `dag/derivations/03_finite_obstruction/gravity/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `CONDITIONALLY_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-10707`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/RulerTransport.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-10707` · Ruler presentation terms: one site relabelling on both ends of a step, onsite terms and a constant are the only changes that keep the dynamics the same

- **Code**: `RULER-PRESENTATION-TERMS` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  OWED: Priced as NEEDED by DER-14701 (WitnessedDifference.NonabelianCurvatureShadow): relaxing shared site relabelling c(sigma x, sigma u) to independent source/target relabellings (id, z5PermInt) trivializes k * x * z5PermInt u and its plaq readout back to k * x * u (independent_end_relabel_trivializes_z5Witness), whereas 0/120 shared permutations on Fin 5 trivialize plaq of z5Witness modulo 5 across nonzero k, q (shared_end_relabel_cannot_trivialize_z5Witness), retiring ruler_presentation_terms as NEEDED DER-14701. DER-12703 takes as terms that the permitted presentation changes of a step cost are one relabelling of the sites acting on both ends, onsite terms on each end, and a constant. Owed: say from what the step is (a map from a space to itself, not between two spaces) why one relabelling must act on both ends, and whether diagonal gauge and onsite factors that change the dynamics (PR #293 separates these) are rightly merged here at the level of the readout.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-10707 is booked against the constructive host receipt of OWE-01.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: OWED: Priced as NEEDED by DER-14701 (WitnessedDifference.NonabelianCurvatureShadow): relaxing shared site relabelling c(sigma x, sigma u) to independent source/target relabellings (id, z5PermInt) trivializes k * x * z5PermInt u and its plaq readout back to k * x * u (independent_end_relabel_trivializes_z5Witness), whereas 0/120 shared permutations on Fin 5 trivialize plaq of z5Witness modulo 5 across nonzero k, q (shared_end_relabel_cannot_trivialize_z5Witness), retiring ruler_presentation_terms as NEEDED DER-14701. DER-12703 takes as terms that the permitted presentation changes of a step cost are one relabelling of the sites acting on both ends, onsite terms on each end, and a constant. Owed: say from what the step is (a map from a space to itself, not between two spaces) why one relabelling must act on both ends, and whether diagonal gauge and onsite factors that change the dynamics (PR #293 separates these) are rightly merged here at the level of the readout.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12703_ruler_transport.md`, `dag/derivations/03_finite_obstruction/gravity/README.md`, `dag/derivations/08_spine/der_14700_relativity_stage7.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `OWE-10708` · Loop readout over several steps: transport composed round a closed path of steps

- **Code**: `RULER-LOOP-READOUT` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-12710` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-12710. OWED: the readout of DER-12703 is a single plaquette of one step cost. Owed: a loop readout over several steps, composing transports round a closed path, with its behaviour under the permitted changes of OWE-10707 checked; only then may a nontrivial class be compared with a holonomy such as the corner turn of DER-11301, and the comparison with curvature stays with IMG-08.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Node OWE-10708 is booked against the constructive host receipt of OWE-01.*
  - `DER-12703` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The readout is one plaquette of one step; a loop over several steps is owed.*
  - `DER-11301` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The corner turn of DER-11301 is the holonomy a loop readout over several steps could be compared with.*
  - `DER-12710` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-10708 via multi-step closed-loop transport conjugacy and onsite-potential invariance.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12710` (`DER-12710` (`WitnessedDifference.FiniteGravityObstructions`: `dot4_comm`, `dot4_add_r`, `dot4_sub_r`, `dot4_scale_r`)). Retrieve `DER-12710` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-12710. OWED: the readout of DER-12703 is a single plaquette of one step cost. Owed: a loop readout over several steps, composing transports round a closed path, with its behaviour under the permitted changes of OWE-10707 checked; only then may a nontrivial class be compared with a holonomy such as the corner turn of DER-11301, and the comparison with curvature stays with IMG-08.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-12710`
  - **Lean verification receipt**: `see discharging node(s) `DER-12710``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-12710`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12703_ruler_transport.md`, `dag/derivations/03_finite_obstruction/gravity/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12710`. Retrieve `DER-12710` for its exact statement, terms, and evidence.

---

### `DER-11101` · Four-Run Tally Ladder Contraction Cap c = 2/3, Gluing Joint Factorization, Rational Non-Attainment of 1/sqrt(2), and Retention Attenuation

- **Code**: `TALLY-LADDER-FOUR-RUN-CAP-AND-SQRT2-INCOMMENSURABILITY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/TallyLadderFourRun.lean, extends DER-11100 from N <= 3 (2, 1, 4/5) to N = 4, establishing exact rational cap c_4 = 2/3 and isolating the interior gluing joint (b + c)(d1 + d3); shows no rational ladder cap c = p/q satisfies c^2 = 1/2 (2 q^2 != p^2 for nonzero integers, answering the finite-ladder 1/sqrt(2) question in the negative over Q without Z[sqrt(2)] terms); and checks L1-keeping geometric attenuation under the two-channel retention step.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-11100` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *TallyLadderFourRun imports TallyLadder and extends contraction caps to N = 4 (c = 2/3) and 1/sqrt(2) non-attainment.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.TallyLadderFourRun` (`fm/lean/Math/WitnessedDifference/TallyLadderFourRun.lean`) and Rust implementation `code/rust/src/spine/information/tally_ladder_four_run.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/TallyLadderFourRun.lean, extends DER-11100 from N <= 3 (2, 1, 4/5) to N = 4, establishing exact rational cap c_4 = 2/3 and isolating the interior gluing joint (b + c)(d1 + d3); shows no rational ladder cap c = p/q satisfies c^2 = 1/2 (2 q^2 != p^2 for nonzero integers, answering the finite-ladder 1/sqrt(2) question in the negative over Q without Z[sqrt(2)] terms); and checks L1-keeping geometric attenuation under the two-channel retention step.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (39)**: `grid4_length`, `ev5_addC5`, `ev5_sumC5`, `mul_lin4`, `wt_seqs4_eq`, `tab4C_conv`, `tabN_four`, `four_run_form`, `four_run_pointwise`, `ev5_scaleC5`, `K4_pairing_coeffs`, `pairing_K4_tab4`, `four_run_cap_atoms`, `four_run_cap`, `four_run_cap_tabN`, `w4TwoThirds_nonneg`, `w4TwoThirds_tables`, `four_run_two_thirds_joint`, `four_run_two_thirds_glues_tabN`, `two_thirds_passes_four_run_cap`, `two_thirds_refused_at_two`, `two_thirds_refused_at_three`, `sixty_seven_hundredths_below_tsirelson_cap`, `sixty_seven_hundredths_refused_at_four`, `stepPlus_stepMinus_comm`, ... (39 total declarations)
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/tally_ladder/evidence/four_run_lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_gaussian_born_and_ladder.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/tally_ladder/der_11101_four_run_gluing.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/TallyLadderFourRun.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12710` · Milestone 7.5: 4D Box Fold Transport, Open-Block GHY Boundary Counterterm, Scale-Invariance Unit Negative, Sourced Metric-Stiffness Dichotomy, and Multi-Step Loop Readout

- **Code**: `GR-FINITE-BOX-REGGE-METRIC-STIFFNESS-SEPARATION-AND-LOOP-HOLONOMY` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `box_angle_terms`, `ruler_presentation_terms`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/FiniteGravityObstructions.lean, booked on OWE-10700 and OWE-10707: (1) checks 4D integer box-frame fold transport foldTurn4 around four-cell flat hinges vs three-cell quarter-turn hinges; (2) constructs the Gibbons-Hawking-York boundary counterterm -(8n + 4) making every slab zone of the open n x n x n block stationary (addressing OWE-10701 part b while keeping part a Schlafli open); (3) discharges OWE-10704 by showing positive integer length rescaling leaves stationarity invariant and selects no gravitational unit; (4) discharges OWE-10705 by deriving the sourced zone law zoneTotal hs z = J z and the metric-stiffness dichotomy separating fixed-angle box Regge from discrete Einstein equations; (5) discharges OWE-10708 by checking multi-step closed-loop transport conjugacy and onsite-potential invariance.
  *Terms required*: `S0_lean_core_host`, `box_angle_terms`, `ruler_presentation_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `OWE-10700` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Booked on box_angle_terms (OWE-10700).*
  - `OWE-10707` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Booked on ruler_presentation_terms (OWE-10707).*
  - `DER-12700` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *FiniteGravityObstructions imports BoxReggeAction.*
  - `DER-12703` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *FiniteGravityObstructions imports RulerTransport.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.FiniteGravityObstructions` (`fm/lean/Math/WitnessedDifference/FiniteGravityObstructions.lean`) and Rust implementation `code/rust/src/spine/information/finite_gravity_obstructions.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `box_angle_terms`, `ruler_presentation_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/FiniteGravityObstructions.lean, booked on OWE-10700 and OWE-10707: (1) checks 4D integer box-frame fold transport foldTurn4 around four-cell flat hinges vs three-cell quarter-turn hinges; (2) constructs the Gibbons-Hawking-York boundary counterterm -(8n + 4) making every slab zone of the open n x n x n block stationary (addressing OWE-10701 part b while keeping part a Schlafli open); (3) discharges OWE-10704 by showing positive integer length rescaling leaves stationarity invariant and selects no gravitational unit; (4) discharges OWE-10705 by deriving the sourced zone law zoneTotal hs z = J z and the metric-stiffness dichotomy separating fixed-angle box Regge from discrete Einstein equations; (5) discharges OWE-10708 by checking multi-step closed-loop transport conjugacy and onsite-potential invariance.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (26)**: `dot4_comm`, `dot4_add_r`, `dot4_sub_r`, `dot4_scale_r`, `foldTurn4_spec`, `foldTurn4_reverse_cancel_orthonormal`, `foldTurn4_reverse_cancel`, `four_cells_around_hinge_identity`, `three_cells_leave_quarter_turn`, `zoneTotal_append`, `zoneTotal_replicate`, `openSlab_bulk_zoneTotal`, `ghyBoundaryTerm_add`, `ghyBoundaryTerm_unit`, `ghyZoneTotal_append`, `ghyZoneTotal_replicate`, `openSlab_ghy_counterterm`, `openBlock_ghy_stationary`, `action_unit_rescaling`, `coupling_prefactor_invariant`, `matterWork_add`, `matterWork_unit`, `sourced_stationary_iff`, `sourced_geometry_dichotomy`, `multi_step_onsite_invariant`, ... (26 total declarations)
  - **Lean verification receipt**: `dag/derivations/03_finite_obstruction/gravity/evidence/finite_gravity_obstructions_lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_relativity_m6_m7.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/03_finite_obstruction/gravity/der_12710_finite_gravity_obstructions.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `CONDITIONALLY_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-10700`, `OWE-10707`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/FiniteGravityObstructions.lean`; no unconstructed continuum or external physical closure is claimed.
