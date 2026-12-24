# Stage 12 · Reasoning Gates, Boolean Diagonal & Transcript Evaluators

- **Folder Path**: `dag/derivations/12_reasoning/`
- **Place in the Derivation**: Rung 8–9 (Boolean diagonal, flat projection, finite readout laws, and reasoning residue refinement)
- **Canonical Reading Entry**: [`dag/derivations/12_reasoning/der_13000_claim_terms.md`](der_13000_claim_terms.md)
- **Primary DAG Claims**: 15 (`DERIVED`: 10, `OWED`: 5)
- **Total Referencing DAG Claims**: 16

## 1. Naming Rule and Folder Structure

- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_13000_claim_terms.md` in `12_reasoning` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`.
- **Concrete Example in This Folder**: `der_13000_claim_terms.md`
- **Preservation Policy**: Existing filenames, historical evidence packages, and relocated receipt targets registered in `dag/derivation_layout.tsv` and `dag/derivations/lean_receipt_relocations.json` are preserved in place so all historical commit bindings and relative fixture paths remain intact.

## 2. File Inventory by Role, Edition, and Status

Across `13` tracked files in `dag/derivations/12_reasoning/` (prior to adding index/ledger files):

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 5 |
| `receipt` | 8 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 13 |

### File DAG Status Breakdown

| File DAG Status | File Count |
|---|---|
| `DERIVED` | 13 |

## 3. Canonical Claim Records (Five Questions)

This folder is the primary home for **15** DAG claims (`DERIVED`: 10, `OWED`: 5; status breakdown: `DISCHARGED_PROOF_OBLIGATION`: 3, `LEAN4_AND_RUST_VERIFIED`: 10, `OPEN_PROOF_OBLIGATION`: 2). Each claim below answers the five canonical questions on its declared `holds_on` terms:

### `DER-13000` · A claim is a node with terms and a receipt: engine claims are checked by the DAG validator, and the terms check is local

- **Code**: `ENGINE-CLAIM-TERMS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Derivations/Reasoning/ClaimTerms.lean (new core-only derivation, Milestone 10.1; axioms within propext and Quot.sound; no imports; an operational specification of a check, not a performed witnessing). A claim is a node with a bucket, the list holdsOn of terms it holds on and an optional receipt digest; a catalog maps each term to its provider and supplies_terms links run from a provider to the node holding on its term. nodeOk is the terms part of the DAG validator for one node: non-empty holdsOn, a receipt on a derived node, every term resolved, every provider a node and, unless the node is imagined, owed, and the links ending at the node coming from exactly its owed providers other than itself. If the base passes and no new link ends at a base node, the spliced book passes exactly when every new claim passes (splice_ok_iff, splice_base_preserved, from bucketOf_splice, bucketOk_splice, filter_dst_nil, incoming_splice, nodeOk_splice); without that condition a passing base and a passing claim splice into a failing book (edge_into_base_breaks). Fixtures by decide: an accepted claim (base_ok, claim_accepted, withImagined_ok) and refusals for an unknown term, a missing link, an extra link, a derived claim with no receipt, a claim with no terms, an owed claim on an imagined provider and an absent provider (unknown_term_refused, missing_link_refused, extra_link_refused, derived_without_receipt_refused, no_terms_refused, owed_on_imagined_refused, absent_provider_refused); an imagined claim on an imagined provider passes with no link and fails with one (imagined_on_imagined_accepted). The Rust module code/rust/checks/checks_g03/claim_terms.rs gives the types Terms, Receipt and Claim, emits claims as DAG nodes with their required supplies_terms links, re-reads each receipt digest against the check's bytes, and runs the full validator on the canonical DAG with the claims spliced in; its tests admit derived, owed and imagined claims and refuse unknown terms, missing or extra links, missing, changed or transplanted receipts, Claim Hygiene words, dangling node ids and a claim counted twice, and the one-claim check agrees with the validator on eleven mutations. That differential test found that a first model asking a link from every provider differed from the validator, which asks links only from owed providers; the Lean and Rust rules were corrected. Seven statement mutations fail to compile. Not claimed: that a claim's statement is true, that nodeOk covers the validator's other rules, or that the Omega Engine emits claims this way (OWE-11000).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Reasoning.ClaimTerms` (`fm/lean/Derivations/Reasoning/ClaimTerms.lean`) and Rust implementation `code/rust/checks/checks_g03/claim_terms.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Derivations/Reasoning/ClaimTerms.lean (new core-only derivation, Milestone 10.1; axioms within propext and Quot.sound; no imports; an operational specification of a check, not a performed witnessing). A claim is a node with a bucket, the list holdsOn of terms it holds on and an optional receipt digest; a catalog maps each term to its provider and supplies_terms links run from a provider to the node holding on its term. nodeOk is the terms part of the DAG validator for one node: non-empty holdsOn, a receipt on a derived node, every term resolved, every provider a node and, unless the node is imagined, owed, and the links ending at the node coming from exactly its owed providers other than itself. If the base passes and no new link ends at a base node, the spliced book passes exactly when every new claim passes (splice_ok_iff, splice_base_preserved, from bucketOf_splice, bucketOk_splice, filter_dst_nil, incoming_splice, nodeOk_splice); without that condition a passing base and a passing claim splice into a failing book (edge_into_base_breaks). Fixtures by decide: an accepted claim (base_ok, claim_accepted, withImagined_ok) and refusals for an unknown term, a missing link, an extra link, a derived claim with no receipt, a claim with no terms, an owed claim on an imagined provider and an absent provider (unknown_term_refused, missing_link_refused, extra_link_refused, derived_without_receipt_refused, no_terms_refused, owed_on_imagined_refused, absent_provider_refused); an imagined claim on an imagined provider passes with no link and fails with one (imagined_on_imagined_accepted). The Rust module code/rust/checks/checks_g03/claim_terms.rs gives the types Terms, Receipt and Claim, emits claims as DAG nodes with their required supplies_terms links, re-reads each receipt digest against the check's bytes, and runs the full validator on the canonical DAG with the claims spliced in; its tests admit derived, owed and imagined claims and refuse unknown terms, missing or extra links, missing, changed or transplanted receipts, Claim Hygiene words, dangling node ids and a claim counted twice, and the one-claim check agrees with the validator on eleven mutations. That differential test found that a first model asking a link from every provider differed from the validator, which asks links only from owed providers; the Lean and Rust rules were corrected. Seven statement mutations fail to compile. Not claimed: that a claim's statement is true, that nodeOk covers the validator's other rules, or that the Omega Engine emits claims this way (OWE-11000).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (19)**: `bucketOf_splice`, `bucketOk_splice`, `filter_dst_nil`, `incoming_splice`, `nodeOk_splice`, `splice_base_preserved`, `splice_ok_iff`, `base_ok`, `claim_accepted`, `unknown_term_refused`, `missing_link_refused`, `extra_link_refused`, `derived_without_receipt_refused`, `no_terms_refused`, `withImagined_ok`, `owed_on_imagined_refused`, `imagined_on_imagined_accepted`, `absent_provider_refused`, `edge_into_base_breaks`
  - **Lean verification receipt**: `dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_claim_terms_verification.json`
  - **Executable Rust checks (2)**: `code/rust/checks/checks_g03/tests/test_claim_terms.rs`, `code/rust/checks/checks_g09/tests/test_claim_terms_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13000_claim_terms.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Derivations/Reasoning/ClaimTerms.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-11000` · The Omega Engine emits its results as claims with terms and receipts and runs the DAG terms check before it reports

- **Code**: `ENGINE-CLAIM-TERMS-PORT` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  DER-13000 states the claim contract and checks it in omega_codex only. Owed: a port of Terms, Receipt, Claim and the one-claim terms check into the Omega Engine (anomalon omega_engine), a run on actual Woland output in which each reported result carries its terms and a receipt that is re-read before the report, and a local benchmark of refusals on missing, changed or transplanted receipts and on claims whose terms do not resolve. The port must keep the rule that an imagined provider owes no link. Nothing about the truth of engine claims is owed here; that needs the original-task checks of the later Milestone 10 slices.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for the engine port.*
  - `DER-13000` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The claim contract checked in the Codex is owed in the engine, run on its own output.*
  - `DER-13013` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Ports zero-float Claim/Terms/Receipt and Milestone 10 gates into omega_solvers with local refusal benchmark; live Woland bout runs stay open.*
  - `DER-14852` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Formalizes Stage 9 receipt-gated claim elevation and held-out accounting alongside anomalon Draft PR #1714; live Woland bout runs remain open.*
  - `DER-15050` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Binds the constructive obstruction gate adapter to anomalon PR #1715 (bf2add1107) and narrows OWE-11000 to merge and deployment onto anomalon main while keeping OWE-11000 open.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: DER-13000 states the claim contract and checks it in omega_codex only. Owed: a port of Terms, Receipt, Claim and the one-claim terms check into the Omega Engine (anomalon omega_engine), a run on actual Woland output in which each reported result carries its terms and a receipt that is re-read before the report, and a local benchmark of refusals on missing, changed or transplanted receipts and on claims whose terms do not resolve. The port must keep the rule that an imagined provider owes no link. Nothing about the truth of engine claims is owed here; that needs the original-task checks of the later Milestone 10 slices.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13000_claim_terms.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-13001` · Count the same observation once: reports bound to subject, predicate, evidence span and lineage, counted by distinct origin

- **Code**: `OBSERVATION-IDENTITY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/ObservationIdentity.lean (new core-only derivation, Milestone 10.2; axioms within propext and Quot.sound; no imports; formal distinction with an operational specification of a count). A report carries a tag (a name, digest or model session), a subject, a predicate, an evidence span and a lineage of relays with the origin last; it is bound when its span has start below end and its lineage is not empty. witnessCount s p counts the distinct origins of the bound reports about s and p. The independence counted is evidential (distinct origins for one statement), not logical and not statistical. Renaming tags does not change the count (tag_invariant); a report already present adds nothing (duplicate_invariant, with mem_dd, dd_cons_mem); relaying a report with a non-empty lineage keeps its origin and the count (origin_relay, contributes_relay, relay_invariant); the count is at most the number of bound reports (count_le_bound, dd_length_le, contributes_retag). A report with an empty lineage counts 0 and, relayed once, would count 1 with the relay as origin (relay_unbound_counterexample), so lineage binding is checked before relaying. Fixtures by decide: six tags from one origin count once and six times as bound reports (six_names_one_witness, six_names_six_bound); two origins count twice (two_origins_two_witnesses); another predicate, a missing span, an empty span and an empty lineage are not counted (other_predicate_not_counted, unbound_not_counted); two disjoint spans of one origin count once (distinct_spans_one_origin); relayed reports keep the count (relayed_report_same_count). The Rust kernel code/rust/math/information_theory/information/observation_identity.rs gives typed reasons for unbound reports; its tests run every list of up to three reports from 48 shapes (112,945 lists) against an oracle written in the test and check the four laws on each, and 2,176 lists meet a two-witness contract, as inclusion-exclusion gives. Seven statement mutations fail to compile. Choices: one record is one observer, so disjoint spans of one origin count once; the lineage is taken as reported. Statistical independence of distinct origins is OWE-11001. The who-heard-whom origin count of the witness-independence slice in draft PR #296 is a related count on a graph, not a dependency.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Reasoning.ObservationIdentity` (`fm/lean/ObservationIdentity.lean`) and Rust implementation `code/rust/math/information_theory/information/observation_identity.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/ObservationIdentity.lean (new core-only derivation, Milestone 10.2; axioms within propext and Quot.sound; no imports; formal distinction with an operational specification of a count). A report carries a tag (a name, digest or model session), a subject, a predicate, an evidence span and a lineage of relays with the origin last; it is bound when its span has start below end and its lineage is not empty. witnessCount s p counts the distinct origins of the bound reports about s and p. The independence counted is evidential (distinct origins for one statement), not logical and not statistical. Renaming tags does not change the count (tag_invariant); a report already present adds nothing (duplicate_invariant, with mem_dd, dd_cons_mem); relaying a report with a non-empty lineage keeps its origin and the count (origin_relay, contributes_relay, relay_invariant); the count is at most the number of bound reports (count_le_bound, dd_length_le, contributes_retag). A report with an empty lineage counts 0 and, relayed once, would count 1 with the relay as origin (relay_unbound_counterexample), so lineage binding is checked before relaying. Fixtures by decide: six tags from one origin count once and six times as bound reports (six_names_one_witness, six_names_six_bound); two origins count twice (two_origins_two_witnesses); another predicate, a missing span, an empty span and an empty lineage are not counted (other_predicate_not_counted, unbound_not_counted); two disjoint spans of one origin count once (distinct_spans_one_origin); relayed reports keep the count (relayed_report_same_count). The Rust kernel code/rust/math/information_theory/information/observation_identity.rs gives typed reasons for unbound reports; its tests run every list of up to three reports from 48 shapes (112,945 lists) against an oracle written in the test and check the four laws on each, and 2,176 lists meet a two-witness contract, as inclusion-exclusion gives. Seven statement mutations fail to compile. Choices: one record is one observer, so disjoint spans of one origin count once; the lineage is taken as reported. Statistical independence of distinct origins is OWE-11001. The who-heard-whom origin count of the witness-independence slice in draft PR #296 is a related count on a graph, not a dependency.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (18)**: `mem_dd`, `dd_length_le`, `contributes_retag`, `tag_invariant`, `dd_cons_mem`, `duplicate_invariant`, `origin_relay`, `contributes_relay`, `relay_invariant`, `count_le_bound`, `six_names_one_witness`, `six_names_six_bound`, `two_origins_two_witnesses`, `other_predicate_not_counted`, `unbound_not_counted`, `distinct_spans_one_origin`, `relayed_report_same_count`, `relay_unbound_counterexample`
  - **Lean verification receipt**: `dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_observation_identity_verification.json`
  - **Executable Rust checks (2)**: `code/rust/checks/checks_g03/tests/test_observation_identity.rs`, `code/rust/checks/checks_g09/tests/test_observation_identity_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13001_observation_identity.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/ObservationIdentity.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-11001` · When distinct origins are statistically independent: a declared joint error model and its test

- **Code**: `OBSERVATION-IDENTITY-STATISTICAL` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-13012` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-13012. DER-13001 counts distinct origins for one subject and predicate. Owed: a declared joint error model for reports from distinct origins (for example a finite table of joint error rates as exact rationals), the condition under which two origins count as statistically independent in it, and a test with a negative control in which two distinct origins share an upstream error source and must not count as two. Also owed: a check that a reported lineage matches the lineage as it happened, since a relay that drops its source makes itself an origin in DER-13001.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for the statistical remainder.*
  - `DER-13001` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Distinct origins are counted; their statistical independence stays owed.*
  - `DER-13012` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges OWE-11001 via rational 2 x 2 error independence, shared-upstream covariance control, and custody lineage check.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-13012` (`DER-13012` (`Reasoning.JointErrorLineage`: `checkStatIndependent_iff`, `q_sub_pos_of_lt`, `statIndependent_iff_det_zero`, `productDist_independent`)). Retrieve `DER-13012` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-13012. DER-13001 counts distinct origins for one subject and predicate. Owed: a declared joint error model for reports from distinct origins (for example a finite table of joint error rates as exact rationals), the condition under which two origins count as statistically independent in it, and a test with a negative control in which two distinct origins share an upstream error source and must not count as two. Also owed: a check that a reported lineage matches the lineage as it happened, since a relay that drops its source makes itself an origin in DER-13001.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-13012`
  - **Lean verification receipt**: `see discharging node(s) `DER-13012``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-13012`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13001_observation_identity.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-13012`. Retrieve `DER-13012` for its exact statement, terms, and evidence.

---

### `DER-13002` · Report descent: a readout follows from a report exactly when no two records with that report differ in it, and what memory that costs

- **Code**: `REPORT-DESCENT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/ReportDescent.lean (new core-only derivation, Milestone 10.3; axioms within propext and Quot.sound; no imports). Records are Fin n, a report is q : Fin n -> K with decidable equality, a readout is a : Fin n -> Int. descends_iff_fibre_constant: a = abar o q for some abar exactly when q x = q y forces a x = a y (the factor is built by search, findVal_spec). This is the check an engine owes before 'same report, so same readout', for example 'we are back where we were'. two_records_one_report is the smallest failure; on the reunion report (P1 and P3 alike, P2 apart) the separations descend and the comparison of the people does not (reunion_separation_descends, reunion_people_do_not_descend). An actor keeping a memory m : Fin n -> Fin k beside the report answers the readout exactly when it descends through the joint report (q, m) (answers_iff_joint_descent); inside one fibre different readouts need different memory states (memory_separates), and j pairwise different readouts in one fibre need j <= k (fibre_memory_bound, from pigeonhole on Fin: pigeon, fin_injective_le). One state cannot answer the reunion and two can (reunion_needs_two_states, reunion_two_states_suffice). Readouts within [-B, B] need at most 2B+1 states per report, so N(2B+1) joint states for N reports (bounded_memory_suffices); no k-state memory answers k+1 repeats of a loop with nonzero drift at one report (unbounded_repeat). The Rust kernel code/rust/math/information_theory/information/report_descent.rs gives the factored readout or the first failing pair (descent_check), refuses tables that do not share one record domain, and gives joint states |image(q, a)| and per-fibre memory; its test replays the Lean fixtures and all 7,381 report and readout tables on up to 4 records. Source: an external GPT-6 Astra Pro write-up (finite reunion, 2026-11-18) whose Lean was statements only; re-derived here. DER-12200 (OmegaCodex.ReadoutDescent) has descent with a section supplied as a term; here the carrier is finite and no section is needed. Porting the check into the engine as a gate is OWE-11002.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-12200` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *On a finite carrier the factor is built by search, so no section is supplied as a term; adds the memory an actor must keep beside the report.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Reasoning.ReportDescent` (`fm/lean/ReportDescent.lean`) and Rust implementation `code/rust/math/information_theory/information/report_descent.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/ReportDescent.lean (new core-only derivation, Milestone 10.3; axioms within propext and Quot.sound; no imports). Records are Fin n, a report is q : Fin n -> K with decidable equality, a readout is a : Fin n -> Int. descends_iff_fibre_constant: a = abar o q for some abar exactly when q x = q y forces a x = a y (the factor is built by search, findVal_spec). This is the check an engine owes before 'same report, so same readout', for example 'we are back where we were'. two_records_one_report is the smallest failure; on the reunion report (P1 and P3 alike, P2 apart) the separations descend and the comparison of the people does not (reunion_separation_descends, reunion_people_do_not_descend). An actor keeping a memory m : Fin n -> Fin k beside the report answers the readout exactly when it descends through the joint report (q, m) (answers_iff_joint_descent); inside one fibre different readouts need different memory states (memory_separates), and j pairwise different readouts in one fibre need j <= k (fibre_memory_bound, from pigeonhole on Fin: pigeon, fin_injective_le). One state cannot answer the reunion and two can (reunion_needs_two_states, reunion_two_states_suffice). Readouts within [-B, B] need at most 2B+1 states per report, so N(2B+1) joint states for N reports (bounded_memory_suffices); no k-state memory answers k+1 repeats of a loop with nonzero drift at one report (unbounded_repeat). The Rust kernel code/rust/math/information_theory/information/report_descent.rs gives the factored readout or the first failing pair (descent_check), refuses tables that do not share one record domain, and gives joint states |image(q, a)| and per-fibre memory; its test replays the Lean fixtures and all 7,381 report and readout tables on up to 4 records. Source: an external GPT-6 Astra Pro write-up (finite reunion, 2026-11-18) whose Lean was statements only; re-derived here. DER-12200 (OmegaCodex.ReadoutDescent) has descent with a section supplied as a term; here the carrier is finite and no section is needed. Porting the check into the engine as a gate is OWE-11002.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `pigeon`, `fin_injective_le`, `findVal_spec`, `descends_of_fibre_constant`, `fibre_constant_of_descends`, `descends_iff_fibre_constant`, `two_records_one_report`, `reunion_separation_descends`, `reunion_people_do_not_descend`, `answers_iff_joint_descent`, `memory_separates`, `fibre_memory_bound`, `reunion_needs_two_states`, `reunion_two_states_suffice`, `bounded_memory_suffices`, `unbounded_repeat`
  - **Lean verification receipt**: `dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_report_descent_verification.json`
  - **Executable Rust checks (1)**: `code/rust/checks/checks_g03/tests/test_report_descent.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13002_report_descent.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/ReportDescent.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-11002` · Report descent as an engine gate: refuse or withhold 'same report, so same readout' unless the readout descends

- **Code**: `REPORT-DESCENT-ENGINE-GATE` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  DER-13002 and DER-13003 give the check and its cost. Owed: port descent_check and the scream witness into the anomalon engine (Woland, and Hella's reading of the incoming prompt), run it on every inference that carries a readout across equal reports, with a negative control in which the engine's own output claims a return that the kept distinctions cannot support, and a sizing rule for what an actor or institution must record taken from joint_states_needed.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for the engine gate.*
  - `DER-13002` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The descent check is derived; running it as a gate in the engine is owed.*
  - `DER-13003` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The scream witness is derived; reporting it from the engine is owed.*
  - `DER-13010` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Checks fibre constancy and lossy-summary refusal for report-descent gating.*
  - `DER-13013` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Enforces report-descent fibre sufficiency refusal inside omega_solvers::cert_claim_terms_gate.*
  - `DER-14852` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Connects EngineReasoningGates and SwarmClaimLedgerContract toward engine-side descent gating; joint_states_needed engine sizing remains open.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`S0_lean_core_host`) required to resolve it: DER-13002 and DER-13003 give the check and its cost. Owed: port descent_check and the scream witness into the anomalon engine (Woland, and Hella's reading of the incoming prompt), run it on every inference that carries a readout across equal reports, with a negative control in which the engine's own output claims a return that the kept distinctions cannot support, and a sizing rule for what an actor or institution must record taken from joint_states_needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13002_report_descent.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`S0_lean_core_host`) plus a source-bound verification receipt.

---

### `DER-13003` · Additive transport on a finite graph: a common tally is exact exactly when every closed walk tallies zero; the reunion scream witness 38

- **Code**: `WALK-HOLONOMY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/Probability/WalkHolonomy.lean (new core-only derivation, Milestone 10.3; axioms within propext and Quot.sound; no imports). A finite graph has n places and m links, each with an integer tally in one common unit; formal walks follow links forward (adding) or backward (subtracting; a formal reverse subtracts a record and is not a return journey). The tally is additive and a reverse negates it (tally_append, tally_reverse). An exact tally w = d phi makes every walk tally phi v - phi u (exact_tally), so every closed walk tallies zero (exact_closed_zero); zero closed tallies is the same as equal tallies for walks with common ends (closed_zero_iff_path_indep); with a root reaching every place zero closed tallies give a potential (closed_zero_exact, exact_iff_closed_zero). Additive transport z + W(walk) composes along walks, a reverse undoes it, and exactness makes it walk independent (transport_append, transport_reverse, exact_transport_indep). A walk of length L over links with |w| <= M tallies at most L M (tally_length_bound), the bound behind N(2LM+1) memory in DER-13002. Fixtures by decide: P1 -> P2 -> P3 with tallies 1, 1 and a direct aggregated passage P1 -> P3 with tally 40 tally 2 and 40, scream witness 38, not exact (reunion_tallies, reunion_scream, reunion_not_exact); the chain alone is exact though its potential differs at P1 and P3, reported alike, so exactness on occurrences does not forbid the scream (chain_exact_not_descending); two participants each exact on one link (40 and 1) compare to 39, so one common tally is needed (separate_exact_unequal). The Rust kernel code/rust/math/information_theory/information/report_descent.rs finds a potential or a closed walk with nonzero tally (exactness), in checked i128 arithmetic so that no tally near the i64 bounds can wrap into a false certificate, and refuses links outside the declared places; its test reproduces the source census (three-link weights in -2..2: 19 of 125 exact; parallel pair: 5 of 25) and checks every witness walk. It is the integer additive case of the holonomy criterion of DER-361. Calling the tally years, the sign of a twin comparison, and any gravitational rate law are terms owed as OWE-11003.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-361` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *The integer additive case of the holonomy criterion, with explicit walks, transport and the reunion fixtures.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Reasoning.WalkHolonomy` (`fm/lean/Math/Probability/WalkHolonomy.lean`) and Rust implementation `code/rust/math/information_theory/information/report_descent.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/Probability/WalkHolonomy.lean (new core-only derivation, Milestone 10.3; axioms within propext and Quot.sound; no imports). A finite graph has n places and m links, each with an integer tally in one common unit; formal walks follow links forward (adding) or backward (subtracting; a formal reverse subtracts a record and is not a return journey). The tally is additive and a reverse negates it (tally_append, tally_reverse). An exact tally w = d phi makes every walk tally phi v - phi u (exact_tally), so every closed walk tallies zero (exact_closed_zero); zero closed tallies is the same as equal tallies for walks with common ends (closed_zero_iff_path_indep); with a root reaching every place zero closed tallies give a potential (closed_zero_exact, exact_iff_closed_zero). Additive transport z + W(walk) composes along walks, a reverse undoes it, and exactness makes it walk independent (transport_append, transport_reverse, exact_transport_indep). A walk of length L over links with |w| <= M tallies at most L M (tally_length_bound), the bound behind N(2LM+1) memory in DER-13002. Fixtures by decide: P1 -> P2 -> P3 with tallies 1, 1 and a direct aggregated passage P1 -> P3 with tally 40 tally 2 and 40, scream witness 38, not exact (reunion_tallies, reunion_scream, reunion_not_exact); the chain alone is exact though its potential differs at P1 and P3, reported alike, so exactness on occurrences does not forbid the scream (chain_exact_not_descending); two participants each exact on one link (40 and 1) compare to 39, so one common tally is needed (separate_exact_unequal). The Rust kernel code/rust/math/information_theory/information/report_descent.rs finds a potential or a closed walk with nonzero tally (exactness), in checked i128 arithmetic so that no tally near the i64 bounds can wrap into a false certificate, and refuses links outside the declared places; its test reproduces the source census (three-link weights in -2..2: 19 of 125 exact; parallel pair: 5 of 25) and checks every witness walk. It is the integer additive case of the holonomy criterion of DER-361. Calling the tally years, the sign of a twin comparison, and any gravitational rate law are terms owed as OWE-11003.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `tally_append`, `tally_reverse`, `exact_tally`, `exact_closed_zero`, `closed_zero_iff_path_indep`, `closed_zero_exact`, `exact_iff_closed_zero`, `transport_append`, `transport_reverse`, `exact_transport_indep`, `tally_length_bound`, `reunion_tallies`, `reunion_scream`, `reunion_not_exact`, `chain_exact_not_descending`, `separate_exact_unequal`
  - **Lean verification receipt**: `dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_walk_holonomy_verification.json`
  - **Executable Rust checks (1)**: `code/rust/checks/checks_g03/tests/test_report_descent.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13002_report_descent.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/Probability/WalkHolonomy.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-11003` · Reading a passage tally as elapsed time: the calibration, the twin sign and the rate law as stated terms

- **Code**: `WALK-HOLONOMY-CALIBRATION` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16570` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16570. DER-13003 compares integer tallies on passages. Owed: the terms under which a passage tally counts as elapsed time for a participant (a shared clock comparison), a finite twin instance showing that signal counts alone do not fix the sign of the comparison (min, mean and max rules disagree; a product rule is a chosen term), and a finite rate model with its gravitational law stated as an additional term, not derived.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for the calibration remainder.*
  - `DER-13003` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Tallies are compared; reading them as elapsed time is owed.*
  - `DER-16570` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its recorded terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16570` (`DER-16570` (`Reasoning.EncounterClocks`: `calibrated_iff_forward_elapsed`, `twin_same_signals`, `twin_three_orderings`, `balanced_leg_agreement`)). Retrieve `DER-16570` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16570. DER-13003 compares integer tallies on passages. Owed: the terms under which a passage tally counts as elapsed time for a participant (a shared clock comparison), a finite twin instance showing that signal counts alone do not fix the sign of the comparison (min, mean and max rules disagree; a product rule is a chosen term), and a finite rate model with its gravitational law stated as an additional term, not derived.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16570`
  - **Lean verification receipt**: `see discharging node(s) `DER-16570``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16570`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13002_report_descent.md`, `dag/derivations/integration/encounter_and_replay/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16570`. Retrieve `DER-16570` for its exact statement, terms, and evidence.

---

### `DER-13004` · Holonomy does not force a point of view: a readout is recoverable from shared reports exactly when no pair identified by all of them differs

- **Code**: `REPORT-CLOSURE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Recorded negative, with its finite theorems, in fm/lean/Math/Reasoning/ReportClosure.lean (core only, axioms within propext and Quot.sound; imports Reasoning.WalkHolonomy). Claim refused: a nonzero relative tally at a returning report (DER-13002, DER-13003) forces a point of view, an intrinsically private tally, or a report of an inner side ('to know it, be him'). That is not a theorem: the inference fails at the step from 'this report omits a distinction' to 'every report must omit it'. Replacements: for a finite family of jointly used reports, a readout is recoverable from the joint report exactly when no two records identified by every report differ in it (closure_iff, with the factor built by search, findJoint_spec); failure of closure is exactly such a residue pair (residue_iff), a residue relative to the declared family and not one that survives every enlargement of it. With indicator reports only, dropping any one leaves a residue (indicator_sharp). The Rust check shows that all n - 1 of them can be needed; two reports each insufficient can be jointly sufficient (combined_reports). A readout descends through a faithful copy of itself (faithful_report). At a reunion the arrangement returns and the relative count changes by 1 (tallies 2 and 1), and each self-tally is a function of itself (copy_protocol). The Rust replay also checks that each tally is recoverable from the arrangement together with the copy sent to the other. Tallies known only through differences along links are fixed up to one constant on everything a root reaches (relative_offset); a full state carrying its counter has every closed walk tally zero, so a returning coarse report is not a returning full state (counter_lift). Passages tagged by participant (the sigma type, a neutral catalogue) give an indexed decoder where the report alone fails (tagged_catalogue). The flag 'this report is ambiguous for this readout' is itself a function of the report (ambiguity_flag_descends). Terms that do not mention a fresh predicate are met by its empty and its full expansion (fresh_predicate_free). The Rust kernel code/rust/math/information_theory/information/report_closure.rs returns the joint decoder or the residue pair, refuses tables that do not share one record domain, and refines a start report q by adding reports that split a residue; its test checks on every start report, pair of available reports and readout on up to 3 records (160,434 cases) that refinement succeeds exactly when closure holds and adds at most n - |q(X)| reports, and that on indicators all n - 1 are needed for n up to 7. Verdict of the source (an external write-up, 'finite mind', 2026-11-18): passage bookkeeping removes the need for an extra container where the unmatched count happened; it leaves phenomenal experience untouched and does not derive the dynamics producing the count. Any phenomenal reading of a tally or predicate is owed as OWE-11004.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-13002` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *From one report to a family of jointly used reports: closure, its residue and the refinement bound.*
  - `DER-13003` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *relative_offset and counter_lift use exact_tally and exact_closed_zero.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Reasoning.ReportClosure` (`fm/lean/Math/Reasoning/ReportClosure.lean`) and Rust implementation `code/rust/math/information_theory/information/report_closure.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Recorded negative, with its finite theorems, in fm/lean/Math/Reasoning/ReportClosure.lean (core only, axioms within propext and Quot.sound; imports Reasoning.WalkHolonomy). Claim refused: a nonzero relative tally at a returning report (DER-13002, DER-13003) forces a point of view, an intrinsically private tally, or a report of an inner side ('to know it, be him'). That is not a theorem: the inference fails at the step from 'this report omits a distinction' to 'every report must omit it'. Replacements: for a finite family of jointly used reports, a readout is recoverable from the joint report exactly when no two records identified by every report differ in it (closure_iff, with the factor built by search, findJoint_spec); failure of closure is exactly such a residue pair (residue_iff), a residue relative to the declared family and not one that survives every enlargement of it. With indicator reports only, dropping any one leaves a residue (indicator_sharp). The Rust check shows that all n - 1 of them can be needed; two reports each insufficient can be jointly sufficient (combined_reports). A readout descends through a faithful copy of itself (faithful_report). At a reunion the arrangement returns and the relative count changes by 1 (tallies 2 and 1), and each self-tally is a function of itself (copy_protocol). The Rust replay also checks that each tally is recoverable from the arrangement together with the copy sent to the other. Tallies known only through differences along links are fixed up to one constant on everything a root reaches (relative_offset); a full state carrying its counter has every closed walk tally zero, so a returning coarse report is not a returning full state (counter_lift). Passages tagged by participant (the sigma type, a neutral catalogue) give an indexed decoder where the report alone fails (tagged_catalogue). The flag 'this report is ambiguous for this readout' is itself a function of the report (ambiguity_flag_descends). Terms that do not mention a fresh predicate are met by its empty and its full expansion (fresh_predicate_free). The Rust kernel code/rust/math/information_theory/information/report_closure.rs returns the joint decoder or the residue pair, refuses tables that do not share one record domain, and refines a start report q by adding reports that split a residue; its test checks on every start report, pair of available reports and readout on up to 3 records (160,434 cases) that refinement succeeds exactly when closure holds and adds at most n - |q(X)| reports, and that on indicators all n - 1 are needed for n up to 7. Verdict of the source (an external write-up, 'finite mind', 2026-11-18): passage bookkeeping removes the need for an extra container where the unmatched count happened; it leaves phenomenal experience untouched and does not derive the dynamics producing the count. Any phenomenal reading of a tally or predicate is owed as OWE-11004.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `findJoint_spec`, `closure_iff`, `residue_iff`, `indicator_sharp`, `combined_reports`, `faithful_report`, `copy_protocol`, `relative_offset`, `counter_lift`, `tagged_catalogue`, `ambiguity_flag_descends`, `fresh_predicate_free`
  - **Lean verification receipt**: `dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_report_closure_verification.json`
  - **Executable Rust checks (1)**: `code/rust/checks/checks_g03/tests/test_report_closure.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13004_report_closure.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/Reasoning/ReportClosure.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-11004` · Any phenomenal reading of a tally or predicate: what would have to hold between the parties for it to count

- **Code**: `REPORT-CLOSURE-PHENOMENAL` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16571` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16571. DER-13004 shows that a nonzero relative tally forces no private side: the tally is recoverable once suitable reports are shared, and a residue is relative to a declared family of reports. Owed: any reading of a tally, an ambiguity flag or a fresh predicate as experience, stated as terms both parties can check, with a test that distinguishes it from a residue that a further report removes. 'To know it, be him' is not a theorem and is not assumed.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host terms for the phenomenal remainder.*
  - `DER-13004` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *No private side is forced; any phenomenal reading stays owed.*
  - `DER-15022` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Isolates finite operational continuation recovery and minimal supplementary channel cardinality while keeping all interpretive readings inside OWE-11004 strictly open.*
  - `DER-16571` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its recorded terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16571` (`DER-16571` (`Reasoning.EncounterTestimony`: `account_controls`, `adding_pulse_identifies_delivery`, `flag_changes_on_same_trial`, `proxy_disagrees`)). Retrieve `DER-16571` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16571. DER-13004 shows that a nonzero relative tally forces no private side: the tally is recoverable once suitable reports are shared, and a residue is relative to a declared family of reports. Owed: any reading of a tally, an ambiguity flag or a fresh predicate as experience, stated as terms both parties can check, with a test that distinguishes it from a residue that a further report removes. 'To know it, be him' is not a theorem and is not assumed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16571`
  - **Lean verification receipt**: `see discharging node(s) `DER-16571``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16571`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13004_report_closure.md`, `dag/derivations/integration/encounter_and_replay/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16571`. Retrieve `DER-16571` for its exact statement, terms, and evidence.

---

### `DER-12910` · Milestone 9: Linear-Size Zero-Gap L1 Coboundary Certificate Verification vs Potential Search, Graphic K_4 Unimodularity, and Folded Half-Integral Gap

- **Code**: `COMP-PHI-ONE-DICHOTOMY-FIXTURES-AND-CERTIFICATE-GAP` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In ../../../fm/lean/Math/Computation/PhiOneDichotomyFixtures.lean, checks linear-size primal-dual zero-gap certificate optimality on L1 coboundary residuals over Q, verifies integer-potential attainment on K_4 graphic coboundary fixtures, and exhibits a folded det = 2 basis [2, 0] whose Q-optimal multiplier 1/2 strictly beats every integer multiplier (residual 1 vs >= 2). Provides finite evidence toward OWE-58 while keeping OWE-58 and OWE-51 (P vs NP) open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Computation.PhiOneDichotomyFixtures` (`../../../fm/lean/Math/Computation/PhiOneDichotomyFixtures.lean`) and Rust implementation `code/rust/math/information_theory/information/phi_one_dichotomy_fixtures.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In ../../../fm/lean/Math/Computation/PhiOneDichotomyFixtures.lean, checks linear-size primal-dual zero-gap certificate optimality on L1 coboundary residuals over Q, verifies integer-potential attainment on K_4 graphic coboundary fixtures, and exhibits a folded det = 2 basis [2, 0] whose Q-optimal multiplier 1/2 strictly beats every integer multiplier (residual 1 vs >= 2). Provides finite evidence toward OWE-58 while keeping OWE-58 and OWE-51 (P vs NP) open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (15)**: `qSum_add`, `qSum_sub`, `qSum_mul_left`, `qSum_mul_right`, `qSum_zero`, `qSum_swap`, `qSum_le`, `q_le_trans`, `mul_le_abs_mul`, `phi1_weak_duality`, `zero_gap_certifies_global_min`, `rp2_torsion_q_vs_z_gap`, `allZpAssign_length`, `zp3_five_face_obstruction`, `peel_f2_4_contraction_pruning`
  - **Lean verification receipt**: `dag/derivations/29_computation/evidence/lean_receipts/computation_phi_one_dichotomy_fixtures_verification.json`
  - **Executable Rust checks (2)**: `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`, `code/rust/checks/checks_g07/tests/test_black_holes_and_phi1_m8_m9.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `../../../fm/lean/Math/Computation/PhiOneDichotomyFixtures.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-13010` · Milestone 10.3: Summary Sufficiency Criterion, Quotient Query Evaluation, and Lossy-Summary Refusal

- **Code**: `REASONING-SUMMARY-SUFFICIENCY-AND-LOSSY-REFUSAL` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On the supplied finite carrier the readout v after step descends through the summary s exactly when equal summaries imply equal readouts. The Lean construction uses the first matching carrier entry and a supplied fallback for unused summary values. A fibre collision with unequal readouts excludes a decoder on the carrier. The Lean checker characterizes this condition and the Hadamard fixture witnesses failure for the magnitude summary.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-13002` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Summary sufficiency and lossy-summary refusal pair with DER-13002 report descent.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Reasoning.SummarySufficiency` (`fm/lean/SummarySufficiency.lean`) and Rust implementation `code/rust/math/information_theory/information/summary_sufficiency.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On the supplied finite carrier the readout v after step descends through the summary s exactly when equal summaries imply equal readouts. The Lean construction uses the first matching carrier entry and a supplied fallback for unused summary values. A fibre collision with unequal readouts excludes a decoder on the carrier. The Lean checker characterizes this condition and the Hadamard fixture witnesses failure for the magnitude summary.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `find_some_mem_and_pred`, `find_some_of_mem`, `summary_descent_iff_fibre_constant`, `checkSummarySufficient_iff`, `summaryClosed_iter`, `summaryClosed_readout_iter`, `hadamard_magnitude_summary_insufficient`, `signed_summary_sufficient`
  - **Lean verification receipt**: `dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_summary_sufficiency_verification.json`
  - **Executable Rust checks (2)**: `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`, `code/rust/checks/checks_g07/tests/test_reasoning_m10_gates.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/SummarySufficiency.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-13011` · Milestone 10.4: Local and Pairwise Consistency vs Global Inconsistency in Multi-Context Claim Books

- **Code**: `REASONING-CONTEXTUAL-INCONSISTENCY-AND-OBSTRUCTION-REFUSAL` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/Reasoning/ContextualInconsistency.lean, formalizes finite multi-context claim books, shows global consistency implies pairwise and local consistency, and constructs the three-variable odd-XOR cycle book that is locally and pairwise satisfiable yet globally inconsistent across all eight assignments, requiring explicit obstruction refusal rather than silent overwrite.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-13003` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Multi-context odd-XOR cycle obstruction pairs with DER-13003 closed-walk holonomy.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Reasoning.ContextualInconsistency` (`fm/lean/Math/Reasoning/ContextualInconsistency.lean`) and Rust implementation `code/rust/math/information_theory/information/contextual_inconsistency.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/Reasoning/ContextualInconsistency.lean, formalizes finite multi-context claim books, shows global consistency implies pairwise and local consistency, and constructs the three-variable odd-XOR cycle book that is locally and pairwise satisfiable yet globally inconsistent across all eight assignments, requiring explicit obstruction refusal rather than silent overwrite.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `allAssign_length`, `mem_allAssign`, `global_implies_pairwise`, `wolandGlobalOk_iff_exists`, `frustrated_triangle_obstruction`, `frustrated_square_obstruction`, `two_stage_interface_glues`
  - **Lean verification receipt**: `dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_contextual_inconsistency_verification.json`
  - **Executable Rust checks (2)**: `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`, `code/rust/checks/checks_g07/tests/test_reasoning_m10_gates.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/Reasoning/ContextualInconsistency.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-13012` · Statistical Error Independence over Q, Shared-Upstream Positive Covariance Control, and Append-Only Custody Lineage Check

- **Code**: `REASONING-JOINT-ERROR-COVARIANCE-AND-CUSTODY-LINEAGE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Derivations/Reasoning/JointErrorLineage.lean, discharges OWE-11001: characterizes statistical error independence on rational 2 x 2 joint error tables by p00 p11 = p01 p10, computes exact positive error covariance s(1 - s)(1 - a)(1 - b) > 0 under a shared upstream failure rate s (collapsing effective pair witness count from 2 to 1), and checks reported lineages against an append-only custody event log to reject source-dropping relays.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-13001` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *JointErrorLineage imports ObservationIdentity.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Reasoning.JointErrorLineage` (`fm/lean/Derivations/Reasoning/JointErrorLineage.lean`) and Rust implementation `code/rust/math/information_theory/information/joint_error_lineage.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Derivations/Reasoning/JointErrorLineage.lean, discharges OWE-11001: characterizes statistical error independence on rational 2 x 2 joint error tables by p00 p11 = p01 p10, computes exact positive error covariance s(1 - s)(1 - a)(1 - b) > 0 under a shared upstream failure rate s (collapsing effective pair witness count from 2 to 1), and checks reported lineages against an append-only custody event log to reject source-dropping relays.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (10)**: `checkStatIndependent_iff`, `q_sub_pos_of_lt`, `statIndependent_iff_det_zero`, `productDist_independent`, `sharedUpstream_valid`, `sharedUpstream_covariance`, `sharedUpstream_not_independent`, `negative_control_shared_upstream_collapses`, `honest_relay_matches_custody`, `source_dropping_relay_caught`
  - **Lean verification receipt**: `dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_joint_error_lineage_verification.json`
  - **Executable Rust checks (2)**: `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`, `code/rust/checks/checks_g07/tests/test_reasoning_m10_gates.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Derivations/Reasoning/JointErrorLineage.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-13013` · Zero-Float Claim/Terms/Receipt, Sufficiency, Context, and Custody Gate Ported to Omega Solvers and Benchmarked Locally

- **Code**: `REASONING-OMEGA-SOLVERS-NONLYING-TERMS-GATE-BENCHMARK` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Ports DER-13000 through DER-13012 into anomalon omega_engine/crates_rs/omega_solvers/src/cert_claim_terms_gate.rs (mirrored in spine::information::omega_solvers_terms_gate_bench) with custody-lineage theorems honest_relay_matches_custody and source_dropping_relay_caught, benchmarking honest claims against seven dishonest/lossy failure modes with zero false accepts and zero floating point. Live end-to-end Woland bout transcripts remain scoped in OWE-11000.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-13010` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Solver gate incorporates DER-13010 summary sufficiency.*
  - `DER-13011` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Solver gate incorporates DER-13011 contextual consistency.*
  - `DER-13012` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Solver gate incorporates DER-13012 joint error independence and custody lineage.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `Reasoning.JointErrorLineage` (`fm/lean/Derivations/Reasoning/JointErrorLineage.lean`) and Rust implementation `code/rust/math/information_theory/information/omega_solvers_terms_gate_bench.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Ports DER-13000 through DER-13012 into anomalon omega_engine/crates_rs/omega_solvers/src/cert_claim_terms_gate.rs (mirrored in spine::information::omega_solvers_terms_gate_bench) with custody-lineage theorems honest_relay_matches_custody and source_dropping_relay_caught, benchmarking honest claims against seven dishonest/lossy failure modes with zero false accepts and zero floating point. Live end-to-end Woland bout transcripts remain scoped in OWE-11000.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `honest_relay_matches_custody`, `source_dropping_relay_caught`
  - **Lean verification receipt**: `dag/derivations/12_reasoning/evidence/lean_receipts/reasoning_joint_error_lineage_verification.json`
  - **Executable Rust checks (2)**: `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`, `code/rust/checks/checks_g07/tests/test_reasoning_m10_gates.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Derivations/Reasoning/JointErrorLineage.lean`; no unconstructed continuum or external physical closure is claimed.

