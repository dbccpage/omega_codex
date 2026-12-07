# P3 — Prompt Civilization (PCiv) & Epistemic Immune System (EIS) Lifecycle (`PROMPT_3_PCIV_AND_EIS_LIFECYCLE`)

**`policy_id`:** `SPK-001`  
**`AuthorityEffect`:** `None`  
**`prompt_id`:** `PROMPT_3_PCIV_AND_EIS_LIFECYCLE`  
**`generation_id`:** `0`  
**`depends_on_c0_spine`:** `PROMPT_0_SHARED_SPINE_LOCK` ([`P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) Section 3.3)  
**Document Role:** Phase 1 Pillar 3 Specification — PCiv Evolutionary Lifecycle & Unified EIS Real-Time/Longitudinal Immunity  
**Target Path:** `experiments/woland/design/P3_PCIV_AND_EIS_LIFECYCLE.md`

**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on` (all directly inspected on disk):**
  - `C:\Users\a343o\source\repos\anomalon` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` (branch `fix/reconcile-local-wip-security-ea049b0a`, inspected read-only):
    - `omega_engine/crates_rs/omega_prompt_civilization/src/{lib.rs,record.rs,forge.rs,genealogy.rs,lamarckian.rs,immunity.rs,fitness.rs,rank.rs,society.rs,pharmacy.rs,immune/}`
    - `omega_engine/crates_rs/omega_prompt_workbench/src/{topology.rs,quantum.rs,check.rs,apply.rs}`
    - `omega_engine_prompt_civilization/{domain/,use_cases/}` (`models.py`, `elenchus.py`, `immunity.py`, `lamarckian_loop.py`)
    - `omega_engine/crates_rs/omega_epistemic_immune_system/src/{thymus.rs,normalization.rs,danger_gate.rs,independence.rs,activation.rs,allostery.rs,regulation.rs,formulary.rs,anti_skill.rs,admission.rs,clonal_selection.rs,pfp_turn_loop.rs,authorization_envelope.rs,host_checks.rs}`
    - `omega_engine/crates_rs/pfp_immune/src/{lib.rs,main.rs}`
    - `omega_engine/crates_rs/omega_symbol_game/src/invoke/{pfp_immune.rs,ports.rs}`
    - `omega_engine/crates_rs/pfp_operads/src/families/immune.rs`
    - `omega_engine_epistemic_immune_system/{domain/external_admission.py,domain/value_objects.py,domain/danger_gate.py,domain/clonal_selection.py,domain/thymus.py,domain/treg.py,use_cases/two_signal_regulation.py,documentation/oeeis_residual_obligations.md,tests/architecture/test_clean_architecture_ast_boundaries.py,antibodies/,antiskills/}`
    - `omega_engine_pfp/{domain/bounded_contexts/governance/immune/danger_gate.py,infrastructure/adapters/rust_immune_turn_loop.py}`
  - [`P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) (frozen $C^0$ spine, Section 3.3)
  - [`03_PCIV_AND_EIS_LIFECYCLE.md`](./03_PCIV_AND_EIS_LIFECYCLE.md) and [`05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`](./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md) (Section 4.4)
  - [`../../pfp/workflows/wf53_industry_replacement_benchmark/README.md`](../../pfp/workflows/wf53_industry_replacement_benchmark/README.md) (`WF53`) and `experiments/pfp/eis/`
- **`supplies_terms`:** Frozen Pillar 3 lifecycle, selection, two-signal gating, exact-rational consensus, FDP regulation, and 4-to-1 immune consolidation specification consumed at `PROMPT_5_CROSS_PILLAR_SEAM_GLUING` without altering the $C^0$ spine in [`P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md).
- **`non_authority_rule`:** All designs, transitions, quorums, suspicions, and consolidations in this document carry `AuthorityEffect: None`. Automated paths never emit `PROMOTED` or `ACCEPT`; external acceptance requires an operator-bound decision (`HumanAdmissionApplierV1` / `Stage10Response.authorized_by: Literal[None]`).
- **`Receipt` & Legacy Identifier Rule:** Prose uses `Terms` rather than legacy `admission` terminology and avoids all banned substitute words. Existing Rust, Python, and file identifiers containing `admission` or `axiom` (`external_admission.py`, `admission.rs`, `AdmissionReceiptV1`, `ExternalAdmissionRequestV1`, `ExternalAdmissionRequest`, `HumanAdmissionApplierV1`, `HumanAntiSkillAdmissionDecisionV1`, `SELF_ADMISSION`, `ADMISSION_REQUEST_SCHEMA_V1`, `EmptyAdmission`, `anti_smuggled_custom_axiom_injection.yaml`) remain backticked verbatim as legacy code symbols.

**Scope Fence Tags:**
- **`[EXISTING_OBSERVED]`**: Code, schemas, constants, refusal codes, line numbers, and empirical benchmark results directly observed on disk in `anomalon@1ccfd859cc` and `woland_retinue_review`.
- **`[PROPOSED_DESIGN]`**: Target 4-to-1 immune consolidation, clonal cleanup, and migration steps not yet executed on disk.
- **`[OPEN_RESIDUAL]`**: Unresolved discrepancies, operator/empirical obligations, or runtime gaps retained explicitly.
- **`[MISSING_SOURCE_SYMBOL]`**: Cited files or symbols found absent or relocated on disk during direct inspection.

---

## 0. Verbatim $C^0$ Spine Binding (`P0_SHARED_SPINE_LOCK.md` Section 3.3)

This Pillar 3 specification binds verbatim to the frozen $C^0$ contract entries in [`P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) Section 3.3:

- **`PromptGenomeV1` (8 fields) & `CustodyTier` (6 variants):** `omega_prompt_civilization/src/record.rs:70-80` — `CustodyTier = {Wild, Candidate, Reviewed, Admitted, Suspended, Revoked}`; `PromptGenomeV1 = {prompt_id, source_packet_refs, domain_model, parents, generation, birth_custody, protected_spans, authority_effect}` (`prompt_id` = `"genome_<sha256>"` via `compute_id` at L83–103; `DERIVED_FIELD_MISMATCH` / `PROTECTED_BOUNDARY_UNRESOLVED` at L147–159).
- **`AntiSkillSpecV2`, `AntiSkillStatus` (5), `FailureClass` (12 + 12) & `IndependentDangerSignal` (7):** `omega_epistemic_immune_system/src/{anti_skill.rs:15-43, danger_gate.rs:18-27}` & `omega_prompt_civilization/src/pharmacy.rs:33-58` — `AntiSkillStatus = {Proposed, Candidate, Admitted, Suspended, Retired}`; `IndependentDangerSignal = {NonZeroDualityGap, FloatInExactChannel, InvalidSignature, BoundaryLeakageDetected, TestRegressionObserved, UnmechanizedProofClaim, AdversarialPromptInfiltration}`; `anti_skill::FailureClass` (12) + `pharmacy::FailureClass` (12); 4-part activation conjunction (`Admitted` AND Signal 1 match AND independent host Signal 2 AND not `Suspended`), `HoldUncorroborated` on Signal 1 alone, `TWO_SIGNAL_COLLAPSE` on model-authored or Signal-1-derived Signal 2.
- **`AllostericConsensusGate` & `TregSupervisor`:** `omega_epistemic_immune_system/src/{allostery.rs, regulation.rs}` — `HillParameters { coefficient: 1..=16, constant > 0 }`, `AllostericConsensusGate { threshold in (0, 1), cap > 0, <= 4096 sensors, MAX_EXACT_BITS = 256, NOT_EXACT }`, `TregSupervisor` (`POLICY_ID = "omega.eis.false-discovery-proportion.v1"`, default `1/10`, `min_samples_for_evaluation = 10`, 129-bit `BigUint` cross-multiplication `FP * q > (TP + FP) * p`, zero `f64`).
- **Bounded Budgets & Refusals ($C^0$):** `MAX_SAFE_PATTERN_CHARS = 256` (`thymus.rs:12`), `MAX_EXACT_BITS = 256` (`allostery.rs:29`), `MAX_ORGANIZE_BYTES = 1_048_576` (`forge.rs:74`), `CLAUSE_MAX = 40` & `TRIANGLE_MAX = 600` (`topology.rs:53-55`), `Stage10Response.authorized_by: Literal[None]`, `RuntimeRequestV2` / `RuntimeOutcomeV2` / `RuntimeRefusalV1` (`AuthorityEffect: None`), and Profile A (`omega-canonical-v1`) / Profile B (`rfc8785-jcs`) JSON canonicalization.

---

## 1. `summary`

```yaml
derived_under_policy: SPK-001
authority_effect: None
narrowest_defensible_thesis: >
  Direct inspection of anomalon@1ccfd859cc verifies that sovereign Rust crates
  (omega_prompt_civilization, omega_prompt_workbench, omega_epistemic_immune_system,
  pfp_immune) and Python domain packages (omega_engine_prompt_civilization,
  omega_engine_epistemic_immune_system) already implement content-addressed PromptGenomeV1
  identities, ProtectedSpanV1 byte fences, two-graph LineageGraphV1 separation,
  hop-attenuated (1/2)^d Lamarckian receipts, non-scalarized Pareto + ExactPageRankSolverV1
  (17/20) + 60/30/10 reserve selection, ThymusGate (<=256 chars), 4-part TwoSignalDangerGate
  (TWO_SIGNAL_COLLAPSE), BigRational Hill allostery (1..=16), 129-bit BigUint TregSupervisor
  (FDP <= 1/10), and EPIC-OE-PHARMACY-001 support/custody fences under AuthorityEffect: None.
  Four split immune copies still coexist on disk (including legacy Signal-2-alone
  DEFENSIVE_LOCKDOWN in omega_engine_pfp/.../immune/danger_gate.py and pfp_turn_loop.rs),
  alongside dead _exact: bool in clonal_selection.rs:196,267, an unread DetectorRule.affinity_score
  tally (already Fraction/BigRational, copied only to Signal1Match.confidence), and stale
  oeeis_residual_obligations.md:38-46 prose; consolidating onto omega_epistemic_immune_system
  unifies real-time and longitudinal immunity without attributing offline WF53 token savings
  or unmeasured delivery gains to EIS/PCiv.
evidence_scope: >
  Read-only source inspection of C:\Users\a343o\source\repos\anomalon @ 1ccfd859cc
  across PCiv, prompt workbench, EIS, pfp_immune, pfp_operads/families/immune.rs, and
  legacy Symbol Game immune modules, cross-checked against P0_SHARED_SPINE_LOCK.md,
  03_PCIV_AND_EIS_LIFECYCLE.md, 05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md, and
  experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md.
  No Cargo build, Rust test, or pytest execution was performed during specification authoring.
next_concrete_test: >
  In anomalon: run cargo test --offline -p omega_prompt_civilization -p omega_prompt_workbench
  -p omega_epistemic_immune_system -p pfp_immune -p pfp_operads, plus pytest on
  omega_engine_epistemic_immune_system/tests/ and omega_engine_prompt_civilization/tests/;
  after consolidation, verify zero live callers of pfp_immune_turn_loop or governance/immune,
  zero _exact parameter in clonal_selection.rs, and Signal-2-alone returning DIAGNOSTIC_ONLY.
```

### 1.1 Claim Hygiene Summary

1. **What it supports:**
   - A source-verified, $C^0$-bound specification of PCiv genome identity, canalization, workbench clause-slot $GF(2)$ topology, two-graph lineage hygiene, `(1/2)^d` Lamarckian updates, Pareto/PageRank/reserve selection, and Socratic `PRIME_00`–`PRIME_09` interrogation (`omega_prompt_civilization`, `omega_prompt_workbench`, `omega_engine_prompt_civilization/`).
   - A source-verified specification of unified EIS real-time turn screening and longitudinal detector governance (`omega_epistemic_immune_system`, `pfp_immune`, `omega_engine_epistemic_immune_system/`).
   - An exact migration blueprint collapsing all four immune codebases onto `omega_epistemic_immune_system`, removing the dead `_exact: bool` parameter in `clonal_selection.rs:196,267`, accounting for every reader of `DetectorRule.affinity_score`, and updating `oeeis_residual_obligations.md:38-46`.
2. **What it does not support:**
   - That EIS or PCiv improves end-to-end delivery accuracy in offline or live benchmarks: in `WF53` (`experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md:68-117`), `pfp_eis_pciv_regulated` matched `direct_with_public_checks` (`6/7` on `t1`/`t2`/`t4`, `5/6` on `t3`) with **zero offline delivery delta** and zero selected skills (`offline_policy_verification_not_live_llm_evidence`).
   - That `DetectorRule.affinity_score` currently drives selection or consensus (only `thymus.py:137` and `two_signal_regulation.py:185` copy it into `Signal1Match.confidence`; no selector or `AllostericConsensusGate` reads it), or that `authorization_envelope.rs` authenticates production humans (`AuthorityCeiling::TestOnly` accepts only `test-only/` keys under decision D7).
   - That AST curvature extraction (`LamarckianLoopService.extract_cochain_from_ast`) computes $(\phi_1, \gamma_2, \xi)$ (it unconditionally raises `UnmeasuredCurvatureRefusal` / `UNMEASURED_CURVATURE`), or that `TregSupervisor` measures true-negative false-positive rate `FP/(FP+TN)` (it evaluates `FP/(TP+FP)` false-discovery proportion only).
   - Any post-consolidation compilation or runtime test pass in `anomalon@1ccfd859cc`.
3. **Narrowest defensible claim:**
   - Inspected modules in `anomalon@1ccfd859cc` establish all exact data structures, refusal codes, `BigRational`/`BigUint`/`Fraction` checks, and `AuthorityEffect: None` fences needed for PCiv evolution and EIS two-signal/FDP gating, while leaving 4-engine consolidation, clonal `_exact` removal, `affinity_score` tally wiring/retirement, and live `WF53` skill evaluation as falsifiable implementation slices.
4. **Next test needed:**
   - Run the offline Cargo and pytest suites listed in `summary.next_concrete_test`, then execute the consolidation changesets and assert (a) Signal-2-alone never yields `DEFENSIVE_LOCKDOWN`, (b) `clonal_selection::DetectorRule::stimulate` rejects floats without `_exact: bool`, and (c) live `WF53` runs test active skill selection under `AuthorityEffect: None`.

---

## 2. `process_integrity`

```yaml
derived_under_policy: SPK-001
authority_effect: None
seed_allows_theory_refutation: true
detected_prompt_biases:
  - "Prompt 3 empirical baseline notes DetectorRule.affinity_score is already Fraction/BigRational and flags unread tally; direct git grep on anomalon@1ccfd859cc refines this: thymus.py:137 and two_signal_regulation.py:185 copy affinity_score onto Signal1Match.confidence, while value_objects.py:310-311 and clonal_selection.py:10 confirm no rule selector reads it."
  - "03_PCIV_AND_EIS_LIFECYCLE.md:270 cited omega_epistemic_immune_system::adequacy.rs as containing diagnostic f64; direct inspection of omega_epistemic_immune_system/src/ shows adequacy.rs is absent there ([MISSING_SOURCE_SYMBOL]; adequacy.rs lives in omega_epk) and host_checks.rs has zero f64/f32 tokens."
  - "Temptation to treat WF53's 4-11x token reduction as an EIS/PCiv delivery win is refuted by WF53 README lines 89-92 and 111-112: token savings came from omitting the ~5,650-token industry stack and skipping retries on public pass, while EIS/PCiv yielded 0 delivery delta."
  - "Temptation to treat legacy Signal-2-alone DEFENSIVE_LOCKDOWN as harmless defense-in-depth is refuted by Matzinger two-signal independence (IMMUNE-002): host checks already enforce their own refusals, whereas Signal-2-alone immune lockdown creates uncorroborated suppression drift."
should_continue: true
```

### 2.1 Explicit Refusal Paths & Observed Verification Ledger

1. **Mandatory Refusal Path 1 — Signal-2-Alone Lockdown & `TWO_SIGNAL_COLLAPSE` (`[EXISTING_OBSERVED]` + `[PROPOSED_DESIGN]`):**
   - **Rule:** Refuse Signal-2-alone defensive lockdown and refuse model-authored or Signal-1-derived Signal 2 (`TWO_SIGNAL_COLLAPSE`).
   - **Enforcement:**
     - `omega_epistemic_immune_system/src/danger_gate.rs:55-97`: Signal 1 without `IndependentDangerSignal` returns `DangerGateVerdict::HoldUncorroborated { reason: "TWO_SIGNAL_CONJUNCTION_UNSATISFIED_NO_INDEPENDENT_DANGER" }`.
     - `omega_engine_epistemic_immune_system/domain/danger_gate.py:148-160`: Signal 2 alone returns `DangerDecision.DIAGNOSTIC_ONLY` (`is_suppressed=False`) regardless of `DangerSeverity`.
     - `omega_epistemic_immune_system/src/independence.rs:254-324` (`assert_signals_independent`) & `activation.rs:244-249,410-450` (`DangerSignalReceiptV1::validate_danger_input`, `verify_two_signal_independence`): emit `TWO_SIGNAL_COLLAPSE` if Signal 2 originates from `MODEL`/`LLM`/`AGENT`/`DETECTOR`/`MATCHER`/`derived_from_signal1`, shares `detector_id`/`spec_id`/`failure_code`, shares `danger_type` in `detector_predicates`/`evaluated_kinds`, echoes `signal1_digest(matches)`/`hit_id`, or overlaps `match_spans` (or omits `evidence_spans` when `match_spans` is non-empty); empty `observer_id` emits `UNWITNESSED_DANGER_SIGNAL`.
     - **Legacy Defect Quarantined:** `omega_engine_pfp/domain/bounded_contexts/governance/immune/danger_gate.py:4-16` and `omega_epistemic_immune_system/src/pfp_turn_loop.rs:6-8,138-153` still trigger `DEFENSIVE_LOCKDOWN` on `HIGH`/`CRITICAL` Signal 2 alone without calling `assert_signals_independent`; Section 5 specifies their retirement.

2. **Mandatory Refusal Path 2 — Human Promotion Firewall (`HumanAdmissionApplierV1`) (`[EXISTING_OBSERVED]`):**
   - **Rule:** Refuse any automated transition past `Candidate` without `HumanAdmissionApplierV1` (or equivalent external human-authenticated custody ledger).
   - **Enforcement:**
     - `omega_epistemic_immune_system/src/anti_skill.rs:79-108`: `AntiSkillSpecV2::propose` hardcodes `AntiSkillStatus::Proposed` and `authority_effect: "None"`; `admit_externally` (`L120-132`) requires `AntiSkillStatus::Candidate` and non-empty `human_receipt_digest`.
     - `omega_engine_epistemic_immune_system/domain/external_admission.py:156-216,317-347` & `omega_epistemic_immune_system/src/admission.rs:63-81,380-425`: `farm_candidate` has no status parameter (`SELF_ADMISSION` if `status != "CANDIDATE"`); `HumanAdmissionApplierV1::apply_admission` refuses missing `issuer` (`MISSING_ISSUER`), missing `scope` (`MISSING_SCOPE`), non-`sha256:` `receipt_sha256` (`UNAUTHENTICATED_DECISION_RECEIPT`), and byte mismatch (`DECISION_BINDING_MISMATCH`).
     - `omega_engine_prompt_civilization/domain/models.py:185-198`: `CivilizationState.promote_to_admitted` raises `UnauthorizedAdmissionError` (`EXTERNAL_REVIEW_NOT_AUTHENTICATED`).
     - `omega_epistemic_immune_system/src/authorization_envelope.rs:20-62`: restricts signing keys to `TEST_ONLY_KEY_PREFIX = "test-only/"` (`EIS_AUTHZ_PRODUCTION_KEY` otherwise) with `AuthorityCeiling::TestOnly` and verbatim `CAVEAT`.

3. **Observed `[MISSING_SOURCE_SYMBOL]` & Drift Findings at `anomalon@1ccfd859cc`:**
   - **`[MISSING_SOURCE_SYMBOL]` (`adequacy.rs` in `omega_epistemic_immune_system`):** `03_PCIV_AND_EIS_LIFECYCLE.md:270` attributes diagnostic `f64` to `omega_epistemic_immune_system::host_checks / adequacy.rs`. On disk, `omega_epistemic_immune_system/src/adequacy.rs` does not exist (`adequacy.rs` belongs to `omega_epk/src/adequacy.rs`), and `omega_epistemic_immune_system/src/host_checks.rs` contains zero `f64`/`f32` tokens.
   - **`[OPEN_RESIDUAL]` (`oeeis_residual_obligations.md:38-46` vs code):** Documentation still reports `DetectorRule.affinity_score` as `float`/`f64`, whereas `value_objects.py:319,336-339` and `clonal_selection.rs:140-211` already enforce `Fraction`/`BigRational` and `clonal_selection.rs:196,267` retains a dead `_exact: bool` (`exact_boost`) parameter.

---

## 3. `pciv_lifecycle_and_evolution_spec`

### 3.1 Task 1 — PCiv Genome, Custody Tiers & Canalization (`[EXISTING_OBSERVED]`)

#### A. Immutable Genomes vs. Execution Occurrences (`record.rs`)

1. **`PromptGenomeV1` (8 fields, $C^0$ locked at `record.rs:70-80`):**
   - Fields: `prompt_id: String`, `source_packet_refs: Vec<PacketRefV1>`, `domain_model: serde_json::Value`, `parents: Vec<ParentLinkV1>`, `generation: u64`, `birth_custody: CustodyTier`, `protected_spans: Vec<ProtectedSpanV1>`, `authority_effect: String` (always `"None"`).
   - **Content-Addressed SHA-256 Identity (`F-GENOME-01`, `record.rs:83-103`):** `PromptGenomeV1::compute_id` hashes `"omega-prompt-genome-v1:"` followed by recursively key-sorted compact JSON of `[source_packet_refs, domain_model, parents, birth_custody, protected_spans]` (via `crate::prompt_family::sort_keys`), returning `"genome_<64-hex>"`. Changing any parent link or protected span mints a distinct `prompt_id`.
   - **Occurrence Separation (`F-GENOME-02`, `record.rs:61-68`):** Re-executing a prompt creates an `ExecutionOccurrenceV1 { occurrence_id, prompt_id, session_id, input_packet_id, output_packet_id }`, never a duplicate genome.
   - **Derived-Field Verification (`F-GENOME-03`, `record.rs:132-169`):** `PromptGenomeV1::create_verified` recomputes `generation = 0` (if `parent_generations` is empty) or `1 + max(parent_generations)`, returning `DERIVED_FIELD_MISMATCH` on mismatch, and checks every `ProtectedSpanV1.name` against `allowed_boundary_names`, returning `PROTECTED_BOUNDARY_UNRESOLVED` on unresolved names. `PromptGenomeV1::new` (`L112`) fixes `birth_custody = CustodyTier::Wild` and `authority_effect = "None"`.

2. **`CustodyTier` State Machine, Views & Tamper-Evident Journal (`record.rs`, `models.py`):**
   - **Closed Custody Tiers (`record.rs:16-24`):**
     `Wild` $\to$ `Candidate` $\to$ `Reviewed` $\to$ `Admitted` $\to$ `Suspended` / `Revoked`.
   - **Derived View Dimensions (`PromptViewV1`, `record.rs:26-38,172-181`):** Separates `current_custody: CustodyTier`, `retrieval_eligibility: RetrievalEligibility::{Active, Dormant, Shelved}`, `maturity: PromptMaturity::{Unmeasured, Maturing, Evaluated}`, `armed_repertoire: Vec<String>`, `ledger_revision: u64`, and `authority_effect: String`.
   - **Cemetery Burial (`models.py:200-226,420-472`):** Relapsed or verification-failed genomes transition to `PopulationTier.CEMETERY` with zero `pagerank_score = Fraction(0, 1)` and a `CemeteryHeadstoneV1` refusal record (blocking repeat regressions at runtime without erasing historical custody).
   - **Tamper-Evident Journal (`record.rs:274-571`):** `VerifiedEventRecordV1` chains `seq`, `prompt_id`, `kind`, `payload`, `prev_sha256` (`GENESIS_PREV_SHA256 = "0"*64`), and `event_sha256` with `UniqueJsonKeys` and `#[serde(deny_unknown_fields)]`. `JournalHeadAnchorV1` + `verify_head_anchor` detect tail truncation (`ProjectionCorruptionCode::TailTruncated`, `HeadAnchorMismatch`, `SequenceGap`, `HashChainMismatch`, `EventDigestTampered`, `TruncatedJsonRecord`, `DuplicateJsonKey`).

#### B. Canalized Core vs. Plastic Scaffold (`forge.rs`, `use_cases/immunity.py`)

| Mechanism | Owner & Span | Exact Invariant & Refusal Code |
|---|---|---|
| **Protected Byte Intervals (`F-BIO-03`)** | `PromptMutationEngineV1::apply_mutation` (`forge.rs:20-58`) | Bounds-checks `edit_start <= edit_end <= original_bytes.len()` (`INDEX_OUT_OF_BOUNDS`). Rejects non-empty edits where `max(edit_start, span.start_byte) < min(edit_end, span.end_byte)` and zero-width insertions where `span.start_byte < edit_start < span.end_byte` with `PROTECTED_SPAN_MUTATION_REFUSED`. |
| **Append-Only Forge Organization** | `organize_prompt` / `verify_organization` (`forge.rs:104-224`) | Bounds total bytes at `MAX_ORGANIZE_BYTES = 1_048_576` (`FORGE_LIMIT_EXCEEDED`), freezes `seed` as `ProtectedSpanV1 { name: "original_seed", ... }`, appends `[FORGE DECLARED <SECTION>]` for `task`, `constraints`, `acceptance criteria`, `response contract` as additional protected spans, and checks byte/digest parity (`FORGE_PREPARATION_MISMATCH`). |
| **Non-Admitting Mutation Candidates (`F-PROMPT-03`)** | `MutationOperatorCandidateV1` (`forge.rs:227-232`) | Carries `{ operator_id, description, target_locus }` with deliberately no custody or acceptance field. |
| **Zero-Width Unicode & Unique Fence Guard** | `ProtectedSpanEvolutionV1` & `ProtectedContract` (`use_cases/immunity.py:400-553`) | Rejects zero-width Unicode sequences (`ZERO_WIDTH_BYTES`: `\u200b`, `\u200c`, `\u200d`, `\ufeff`, `\u2060`) inside or adjacent to protected spans (`SEED_FENCE_INTEGRITY_VIOLATION`, `PROTECTED_SPAN_MUTATION_REFUSED`) and requires unique fence markers (`FENCE_MARKERS_NOT_UNIQUE`). |

#### C. Prompt Workbench: Clause-Slot $GF(2)$ Frustration, Density & `SELF_AUTHORITY_KEYS` (`omega_prompt_workbench`)

1. **Clause-Slot Simplicial Complex & $GF(2)$ Frustration (`topology.rs:1-340`):**
   - **Complex Construction (`Graph::from_slots`, `L95-116`):** Vertices `0..n` are prompt clauses (`CLAUSE_MAX = 40`); edges `(a, b)` connect pairs mentioning a shared required slot; triangles `(a, b, c)` (`TRIANGLE_MAX = 600`) fill triples mentioning a **single common slot**, leaving pairwise cross-reference loops across distinct slots unfilled.
   - **Exact Integer Betti & $GF(2)$ Cohomology (`L183-274`):** `betti(g)` invokes `omega_homology::exact_betti` for $(\beta_0, \beta_1, \beta_2^{\text{terminal}}, \text{has\_torsion})$ cross-checked against integer union-find components. `f2_complex(g)` builds $F_2$ boundary matrices `d1` ($V \times E$) and `d2` ($E \times T$) in `F2ChainComplex`, and `frustration(g, labels)` evaluates `is_cocycle`, `is_coboundary`, and `h1_dimension` over $GF(2)$.
   - **Gauge vs. Repair & Status Honesty (`L31-37,57-58,261-328`):** `vertex_flip` adds a coboundary and changes only gauge; reducing frustration requires an edge flip (`odd_loop` witnesses an odd `-`-edge cycle). Negation cue detection (`NEGATION_CUES` 22 strings over `NEGATION_WINDOW = 4`) is explicitly labeled `POLARITY_STATUS = "prompt_only"`, while the $H^1$ arithmetic is labeled `ARITHMETIC_STATUS = "host_checked"`. Both carry `NO_VERDICT` (`AuthorityEffect: None`).
2. **24 `SELF_AUTHORITY_KEYS` Isolation (`check.rs:124-149`):**
   - `check.rs` isolates reply-authored unsupported properties into inert `ignored_fields` and refuses/strips the **24** closed `SELF_AUTHORITY_KEYS`: `verified`, `verification`, `proven`, `proof`, `approved`, `approval`, `authorized`, `authorised`, `authorization`, `authorisation`, `checks_passed`, `all_checks_passed`, `certified`, `accepted`, `purchase_approved`, `permission`, `permission_granted`, `grant`, `execute`, `terminal`, `detail_code`, `authority`, `host_checks`, `evidence_grade`.
3. **Byte-Feature Density & Witnessed-Leaf Editing (`quantum.rs`, `apply.rs`):**
   - `quantum.rs:61-140`: Evaluates ordered-SHA-256 `128x128` rank-$\le 16$ density readings `R1` (`seed_density`), `R2` (`edit_displacement`), `R4` (`section_separation`), and exact rational `R5` (`exact_purity`, `exact_overlap`, `log2_enclosure` with `RENYI_FRACTION_BITS = 40`), explicitly declaring partial trace, entanglement, MUB, POVM, Bloch, and `R3` as `NOT_OFFERED` / `R3_NOT_COMPUTED`.
   - `apply.rs:78-185`: `apply_healthy` inserts catalogue notes (`workbench_ops.v1.json`) onto a **copy** of `seed` strictly at `slot["graft"] == "TYPED"` anchors (`clause_end` byte-verified against `operads.tree.leaves`), preserving all original seed bytes and returning `reported_l1` (`None` if omitted, never `0`, `L206-208`).

---

### 3.2 Task 2 — Longitudinal Selection, Lamarckian Updates & Lineage Hygiene (`[EXISTING_OBSERVED]`)

#### A. Two-Graph `LineageGraphV1` Separation (`genealogy.rs`, `immunity.rs`, `use_cases/immunity.py`)

| Layer | Rust Fields (`genealogy.rs:50-56`) | Witness & Structural Rules | Causal / Taint / Ranking Effect |
|---|---|---|---|
| **1. Causal Inheritance DAG** | `forward_edges`, `backward_edges`, `generations` (`InheritanceEdgeV1`) | Allowed `InheritanceRelationship = {DirectMutation, Repair, Retry}`. `add_inheritance_edge` (`L196-242`) rejects self-edges and cycles (`LINEAGE_CYCLE_REFUSED`) and verifies `SealedCausalWitnessV1` (`["omega.lineage.edge.v1", parent_id, child_id, label]`, `L108-158`), rejecting empty, `"unverified"`, non-lowercase hex, or placeholder `"sha256:causal_witness_ok"` (`WITNESS_RECEIPT_REQUIRED`). `traverse_ancestors` (`L288-295`) caps `max_depth <= 5` (`DepthBoundExceeded`). | Governs generation derivation (`1 + max(gen(P_i))`), `(1/2)^d` Lamarckian backward attribution, `ExactPageRankSolverV1` inverse rank, and `ImmunityEngineV1::compute_forward_taint` / `FixedPointLineageTaintEngineV1`. |
| **2. Non-Causal Reference Graph** | `reference_edges: HashMap<String, Vec<String>>` | Added via `add_reference_edge(from_prompt_id, precedent_id)` (`L244-249`) for `RetrievedPrecedent` associative links; requires no causal witness. | **Excluded** from generation derivation, Lamarckian attenuation, `ExactPageRankSolverV1` inheritance edges, and `pfp_immune` forward taint (`REFERENCE = ["RetrievedPrecedent"]`). |

#### B. Hop-Bounded Lamarckian Updates, Cure Verification & Open AST Curvature Gap (`lamarckian.rs`, `immunity.rs`, `lamarckian_loop.py`)

1. **Exact Cochain Residual & Monotonicity (`lamarckian.rs:22-84,246-250`):**
   - `CochainResidualV1` stores `phi1`, `gamma2`, `xi` matching `^-?[0-9]+/[1-9][0-9]*$` (`INVALID_COCHAIN_RATIONAL`), parsed into `num_rational::Rational64`.
   - `LamarckianCochainTrackerV1::verify_mutation` requires $\Delta \Phi_1 = \text{child}.\phi_1 - \text{parent}.\phi_1 \le 0$ (`REGRESSION_RESIDUAL_INCREASE`) and bytewise invariance on all protected spans (`PROTECTED_CORE_TAMPERED`).
2. **Hop-Attenuated Receipts (`LamarckianMutationReceiptV1`, `lamarckian.rs:86-203`):**
   - Attenuation weight obeys:
     $$w(d) = \left(\frac{1}{2}\right)^d \quad \text{for } 1 \le d \le 10$$
     Returning `HOP_DISTANCE_OUT_OF_BOUNDS` for $d = 0$ or $d > 10$ (antibodies evaporate past hop 10 unless formally canalized).
   - `LamarckianMutationReceiptV1` binds `parent_genome_id`, `child_genome_id`, `falsification_witness_sha256`, `cochain_residual`, `antibody_id`, `hop_distance`, `attenuation_weight`, and `created_utc` under key-sorted SHA-256 (`RECEIPT_ID_DIGEST_MISMATCH`).
3. **Backward Attribution, Horizon Non-Reset & Global Disarm (`immunity.rs:43-197`, `use_cases/immunity.py:208-260`):**
   - `ImmunityEngineV1::compute_backward_propagation` traverses shortest inheritance-edge paths up to `max_hops` (10), while `TransitiveImmunityEngineV1::new` clamps `max_backward_hops.min(5)` (`L156-160`).
   - `F-IMMUNE-09` forbids resetting the acquisition origin (`HORIZON_RESET_PROHIBITED` in Python).
   - `ImmunityEngineV1::filter_armed_repertoire` (`L104-113`) disarms any antibody in `Suspended` or `Revoked` custody globally.
   - `ImmunityEngineV1::compute_forward_taint` (`L116-137`) and `FixedPointLineageTaintEngineV1` compute least-fixed-point taint closure (`"OR"` or `"QUORUM"`) strictly over causal edges.
4. **Cure Verification & Cemetery Burial (`lamarckian_loop.py:420-596`):**
   - `resolve_active_antibodies` (`L420-477`) injects only `pharmacy_status == "admitted"` and `not revoked` and `not suspended` entries within cumulative hop distance $1 \le d \le 10$.
   - `verify_lineage_cure` (`L480-596`) verifies protected span byte equality (`PROTECTED_SPAN_MUTATION_REFUSED`), replays the parent's `ReproducedFailureCaseV1` against `child_reply_bytes` via `caller_feedback.screen_caller_turn`, and marks relapses as `CemeteryHeadstoneV1` (`RELAPSED_BURIED`) + tainted vs. `CURED_ADOPTED`.
   - **`[OPEN_RESIDUAL]` AST Curvature Gap (`lamarckian_loop.py:263-300`):** `LamarckianLoopService.extract_cochain_from_ast` admits `d0, d1` through `PROMPT_COCHAIN_COMPLEX_PROFILE` and **unconditionally raises `UnmeasuredCurvatureRefusal` (`UNMEASURED_CURVATURE`)** because $\gamma_2$ and $\xi$ are not measured from AST dependency graphs alone.

#### C. Non-Scalarized Pareto Selection, Exact PageRank (`17/20`), `60/30/10` Reserves & Elenchus (`fitness.rs`, `rank.rs`, `forge.rs`, `society.rs`, `elenchus.py`)

1. **Pareto Selection Without Float Scalarization (`fitness.rs:14-280`, `society.rs:18-106`):**
   - `PromptFitnessV1` tracks `{ passes, failures, inconclusive, not_triggered, valid_refusals, task_success_credit }` and computes exact `BigRational` `correctness()` and `completion_rate(n_assigned)`.
   - `record_verifier_result` (`F-SELECT-03`, `L77-91`) treats untrusted receipt metadata as diagnostic (`not_triggered += 1`, `0` `task_success_credit`).
   - `record_syntax_only_output(true)` (`F-RES-06`, `L94-100`) increments `valid_refusals += 1` with **`0` `task_success_credit`**.
   - `reduce_selected_attempt_outcome` (`L114-150`) applies the 9-tier dominance table (`TaskFail` > `InvalidRefusal` > `InfrastructureError` > `NotMeasured` > `Inconclusive` > `AllowedTask`+`ValidRefusal` > `AllowedTask`(all `TaskPass`) > `RefusalRequired`+`ValidRefusal` > `InvalidRefusal`).
   - `compute_pareto_fronts` (`F-SELECT-01`, `L177-201`), `compute_pareto_fronts_rational` (`CandidateRational`), `compute_pareto_fronts_bigrational` (`CandidateBigRational`), and `AggregateFitnessVectorV1::pareto_replaces` (`society.rs:103-105`) sort non-dominated fronts without composite float scalars.
2. **Exact Inverse Lineage PageRank (`rank.rs:16-220+`):**
   - `ExactPageRankSolverV1` uses `DEFAULT_ALPHA = 17/20` (`DEFAULT_ALPHA_NUM = 17`, `DEFAULT_ALPHA_DEN = 20`, `L16-17`) and deterministic `SovereignPrng` (SplitMix64, `L42-66`).
   - `reconstruct_transition_matrix` (`L196-220+`) builds canonical $P_\leftarrow$ weighted by node `RankEvidenceV1::pass_fraction()` (default `1/2` when unmeasured, `L158-165`), returns `BUDGET_EXHAUSTED` (`F-RANK-03`) when bounds exceed limits, solves $(I - \alpha P_\leftarrow^T) r = (1 - \alpha) u$ in exact `BigRational` Gaussian elimination, and verifies certificates (`F-RANK-02`) by reconstructing $P_\leftarrow$ from raw edges/evidence rather than trusting caller matrices. Sparse power iteration produces `SparsePageRankResult` and `CompactedPageRankResult` (power-of-two common denominator with certified $L^1$ shift).
3. **Ecological Reserves (`60/30/10`), Solvency & Future-Epoch Governance (`forge.rs:234-371`, `society.rs:108-238`):**
   - `PopulationPolicyV1::allocate_reserves(n)` (`F-BIO-05`, `forge.rs:240-290`) partitions capacity into `60%` exploited, `30%` maturing, and `10%` unmeasured exploration reserves via exact largest-remainder allocation (`(6, 3, 1)` at $N=10$; `(0,0,0)`, `(1,0,0)`, `(1,1,0)`, `(2,1,0)` for $N \in \{0,1,2,3\}$).
   - `MigrationPolicyV1::is_migration_allowed` (`society.rs:125-145`) requires dot-boundary `scope_covers` and bounds incoming migration to `min(max_incoming_per_epoch, ceil(current_population / 20))` (at least `1` if non-empty quota).
   - `PromptCivilizationV1::check_budget_solvency` (`society.rs:227-233`) refuses overdrafts (`BUDGET_OVERDRAFT_REFUSED`).
   - `MetaProposalRegistryV1` (`GV-05`, `forge.rs:315-371`) refuses enacted or non-future target epochs (`META_PROPOSAL_EPOCH_ENACTED`, `META_PROPOSAL_EPOCH_NOT_FUTURE`) and requires external `enact_epoch` (`EPOCH_NOT_ENACTED`) before activating proposed checkers.
4. **Socratic Elenchus Interrogation (`domain/elenchus.py:15-90`):**
   - `SocraticElenchusBureau` chunks inputs (`CHUNK_SIZE = 30_000`, `CHUNK_OVERLAP = 500`), checks `PRIME_00`–`PRIME_09` via Rust runtime action `"prompt_civilization"` (`operation: "interrogate"`), and returns `ElenchusResult` with exact `Fraction` `fitness_score` (refusing `float`).

---

## 4. `unified_eis_realtime_and_longitudinal_spec`

### 4.1 Real-Time Per-Turn Enforcement Path (`[EXISTING_OBSERVED]`)

```text
  Untrusted Candidate Bytes / Reply
       |
       +--> [1. Value-Preserving Normalization] NormalizedMatcher (normalization.rs)
       |       pfp.charpoly-wire.normalization.v1 | <= 32_768 B | depth <= 8 | 64-bit Q
       |       Rejects BOM, duplicate keys, floats, -0, DUPLICATE_POWERS, NONMONIC_LEADING_COEFFICIENT
       |
       +--> [2. Signal 1 Detectors (Diagnostic Only)]
       |       - Admitted AntiSkillSpecV2 regexes (<= MAX_SAFE_PATTERN_CHARS = 256)
       |       - 12 pharmacy.rs FailureClass detectors (Refuse / Hold / Finding; zero repair field)
       |       - 12 anti_skill.rs FailureClass motifs (ab_<16-hex>)
       |
       +--> [3. Independent Host Signal 2] IndependentDangerSignal (7) / DangerSignalReceiptV1
       |       - producer_kind == "HOST"; FORBIDDEN_DANGER_OBSERVERS -> TWO_SIGNAL_COLLAPSE
       |       - assert_signals_independent + verify_two_signal_independence (span/digest/predicate checks)
       |
       +--> [4. TwoSignalDangerGate + AllostericConsensusGate]
               - Strict 4-part conjunction: Admitted & Signal 1 & Host Signal 2 & !Suspended
               - Signal 1 alone -> HoldUncorroborated / DIAGNOSTIC_ONLY
               - Signal 2 alone -> DIAGNOSTIC_ONLY (never DEFENSIVE_LOCKDOWN; host check owns refusal)
               - Both signals   -> Finding / QUARANTINED / DEFENSIVE_LOCKDOWN
               - Quorum         -> Exact BigRational Hill H(S)=S^n/(K^n+S^n), n in 1..=16, <=256 bits
```

#### A. Normalization & Thymus Gate (`normalization.rs`, `thymus.rs`)

1. **`NormalizedMatcher` (`normalization.rs:19-33,95-160+`):**
   - Schema `pfp.charpoly-wire.normalization.v1`; ceilings `MAX_INPUT_BYTES = 32_768`, `MAX_JSON_DEPTH = 8`, `MAX_TERMS_PER_COEFFICIENT = 125`, `MAX_TOTAL_TERMS = 625`, `MAX_RATIONAL_BITS = 64`, `MAX_RATIONAL_CHARS = 42`.
   - Lexes closed JSON without `serde_json` float coercion (`FloatOrNonFinite`), rejects duplicate keys, duplicate monomial powers prior to zero-omission, and non-monic $\lambda^4$ leading coefficients, emitting a `NormalizationReceipt` with explicit `not_established` caveats (`"correct characteristic polynomial"`, `"matrix or seed binding"`, `"native verification"`, `"final-answer correctness"`).
2. **`ThymusGate` (`thymus.rs:12-173`):**
   - Enforces `MAX_SAFE_PATTERN_CHARS = 256` (`PATTERN_TOO_LONG`), non-empty pattern (`PATTERN_EMPTY`), `AntiSkillStatus::Proposed` (`SPEC_NOT_PROPOSED`), and valid Rust `Regex` compilation (`InvalidPattern`).
   - Screens patterns via `AntigenMatcher` (defaulting to `NormalizedMatcher`) against SHA-256-hashed `self_panel` (`standard_baseline()` protects 10 mathematical/engineering statements). Any match retires the spec (`SelfReactive`) and forbids promotion; zero matches advance `Proposed -> Candidate` (`Survived`).

#### B. `12 + 12` `FailureClass` Detectors (`pharmacy.rs`, `anti_skill.rs`)

1. **12 Mechanical Pharmacy Detectors (`omega_prompt_civilization/src/pharmacy.rs:33-105,194-240`):**
   - **`Disposition::Refuse`:** `SelfCertification` (`HOST_ONLY_KEYS` 10 keys, `SELF_CERTIFYING_VALUES` 8 tokens), `FakeReceipt` (digest-shaped value in host-only key), `PersonaAuthorityLeak`.
   - **`Disposition::Hold`:** `SchemaSemanticLaundering` (deltas without matching `HostReplayReceipt`), `PrivateCotDependency` (`PRIVATE_COT_MARKERS`).
   - **`Disposition::Finding`:** `ConclusionPreload`, `TheoremNameLaundering`, `OptimalityHallucination`, `ComplexityHallucination`, `BranchDropExhaustion`, `VersionDuplication`, `DetectRepairCoupling`.
   - Enforces strict separation of detection from repair (`Finding` has no patch field) and `UniqueJsonKeys` ingress.
2. **12 EIS Anti-Skill Motif Classes (`omega_epistemic_immune_system/src/anti_skill.rs:15-28`):**
   - Closed enum: `SemanticHallucination`, `ApproximateContradiction`, `ToyPromotion`, `UnmechanizedProofClaim`, `SelfContradiction`, `DualityGapNonZero`, `BoundaryLeakage`, `UnboundPortAssumption`, `CounterfeitExactness`, `SycophanticAgreement`, `StructuralNonFit`, `StaleCensusReference`.

#### C. Strict 4-Part `TwoSignalDangerGate` & Independence Guard (`danger_gate.rs`, `independence.rs`, `activation.rs`)

1. **Closed `IndependentDangerSignal` (7) (`danger_gate.rs:18-27`):**
   `NonZeroDualityGap`, `FloatInExactChannel`, `InvalidSignature`, `BoundaryLeakageDetected`, `TestRegressionObserved`, `UnmechanizedProofClaim`, `AdversarialPromptInfiltration`.
2. **4-Part Conjunction (`TwoSignalDangerGate::evaluate`, `danger_gate.rs:55-98`):**
   Requires `(1) spec.status == AntiSkillStatus::Admitted` (else `RefusedStatus`), `(2) regex match` (else `NoMatch` or `Retired`), `(3) Some(IndependentDangerSignal)` (else `HoldUncorroborated` with `"TWO_SIGNAL_CONJUNCTION_UNSATISFIED_NO_INDEPENDENT_DANGER"`), `(4) not Suspended` $\implies$ `DangerGateVerdict::Finding`.
   In Python (`omega_engine_epistemic_immune_system/domain/danger_gate.py:115-185`), Signal 2 alone returns `DangerDecision.DIAGNOSTIC_ONLY` (`is_suppressed=False`) for **all** severities (`LOW`, `MEDIUM`, `HIGH`, `CRITICAL`); suppression (`QUARANTINED` or `DEFENSIVE_LOCKDOWN`) occurs iff both signals hold.
3. **Independence Enforcement (`independence.rs:254-324`, `activation.rs:13-18,234-257,410-450`):**
   - `DangerSignalReceiptV1` requires `producer_kind == "HOST"` (refusing `"MODEL"`, `"LLM"`, `"AGENT"`, `"DETECTOR"`), `authority_effect == "None"`, and `signal_kind` in closed `DANGER_KINDS = {"MALFORMED_PAYLOAD", "MANIFEST_CONTAMINATION", "PROTECTED_FIELD_VIOLATION", "REPLAY_FAILURE"}`.
   - `assert_signals_independent` & `verify_two_signal_independence` emit `TWO_SIGNAL_COLLAPSE` if:
     1. `observer_id` (casefolded) is in `{"model", "llm", "agent", "detector", "matcher", "derived_from_signal1"}` or matches `detector_id` / `spec_id` / `failure_code`;
     2. `detector_predicates` / `evaluated_kinds` already includes Signal 2's `danger_type` / `signal_kind`;
     3. `evidence_digest` equals `signal1_digest(matches)` or `hit.hit_id`;
     4. `match_spans` overlap `evidence_spans` (or `match_spans` is non-empty while `evidence_spans` is empty in `activation.rs:437-439`).
   - Empty `observer_id` emits `UNWITNESSED_DANGER_SIGNAL`; unknown danger kind emits `UNREGISTERED_DANGER_KIND`.

#### D. Exact `BigRational` Hill Consensus & `pfp_immune` Custody (`allostery.rs`, `pfp_immune/src/main.rs`, `authorization_envelope.rs`)

1. **`AllostericConsensusGate` & `EvidenceBoundAllostery` (`allostery.rs:29-374`):**
   - `HillParameters`: `coefficient` in `1..=16` (`HILL_COEFFICIENT_OUT_OF_RANGE`), `constant > 0` (`HALF_MAXIMAL_CONSTANT_OUT_OF_RANGE`).
   - Inputs decoded via `exact()` (`MAX_EXACT_BITS = 256`, `SIGNAL_OUT_OF_RANGE`), rejecting floats, booleans, or `{"not_exact": ...}` (`NOT_EXACT`).
   - Caps sensor entries at `4096`, rejects casefold duplicates (`DUPLICATE_SENSOR`), values `< 0` (`SIGNAL_OUT_OF_RANGE`), and values `> per_sensor_cap` (`SIGNAL_ABOVE_SENSOR_CAP`), evaluates $H(S) = S^n / (K^n + S^n) \ge t$ in exact `BigRational`, and computes binary-searched integer `quorum` iff `per_sensor_cap` is set.
   - `EvidenceBoundAllostery` wraps `SensorReceiptV1`, refusing `FORBIDDEN_SENSOR_OBSERVERS = ["MODEL", "LLM", "AGENT", "DETECTOR", "MATCHER"]` (`INVALID_SENSOR_OBSERVER`) and `candidate_artifact_sha256 != target_artifact_sha256` (`ARTIFACT_BINDING_MISMATCH`).
2. **`pfp_immune` CLI & DSSE Test Ceiling (`pfp_immune/src/main.rs`, `authorization_envelope.rs`):**
   - `pfp_immune` exposes `<screen|decide|taint|select|exclusion>`: `screen` runs `ThymusGate`; `taint` verifies `omega.lineage.edge.v1` SHA-256 witnesses over `DirectMutation`/`Repair`/`Retry`, skips `RetrievedPrecedent`, and refuses `sha256:causal_witness_ok` / cycles; `select` runs `PopulationPolicyV1` `60/30/10`; `decide` evaluates exact `BigRational` threshold.
   - `authorization_envelope.rs` (`omega-authorization/v1`) enforces decision D7 (`TEST_ONLY_KEY_PREFIX = "test-only/"`, `AuthorityCeiling::TestOnly`, `EIS_AUTHZ_PRODUCTION_KEY` on non-test keys) and emits the verbatim caveat: *"A valid signature shows a key signed; it never shows that a human acted."*

---

### 4.2 Longitudinal EIS Governance Path & `WF53` Empirical Baseline (`[EXISTING_OBSERVED]`)

1. **`EPIC-OE-PHARMACY-001` & Independent Support (`external_admission.py`, `admission.rs`):**
   - **No Self-Approval / Candidate-Only Entry (`farm_candidate`):** `ExternalAdmissionRequestV1` / `ExternalAdmissionRequest` mandate `status == "CANDIDATE"` (`SELF_ADMISSION`), `authority_effect == "None"`, and all 5 bindings (`candidate_digest`, `producer_system`, `source_manifest_digest`, `positive_fixture_digest`, `negative_fixture_digest` -> `MISSING_BINDING`), refusing `positive_fixture_digest == negative_fixture_digest` (`FIXTURES_IDENTICAL`).
   - **Distinct Observation Threshold (`is_promotable` / `assess`):** Counts distinct `observation_digest`s (`AntibodyObservationV1`) with `required_distinct >= 2` (`BAD_THRESHOLD` if `< 2`), preventing single-observation replay promotion.
   - **Independent-Set Support (`admission.rs::support`, `L306-350`):** Refuses `is_propagated_reference` (`PROPAGATED_REFERENCE_CANNOT_BE_OBSERVATION`), deduplicates by `occurrence_id` and 4 correlation keys `(generating_model_id, scaffold_digest, precedent_set_digest, inheritance_root)`, runs exact branch-and-bound maximum independent set over $\le 32$ nodes (`SUPPORT_BUDGET_EXHAUSTED` above `32`), and marks `eligible_for_provisional` when `support_count >= 3` (`AuthorityEffect: None`).
   - **Human Custody Verification (`HumanAdmissionApplierV1`, `external_admission.py:317-347`, `admission.rs:401-425`):** Enforces `issuer`, `scope`, `sha256:` `receipt_sha256`, and exact rule-byte SHA-256 (`DECISION_BINDING_MISMATCH`). By contrast, legacy `formulary.rs:5-7` explicitly documents itself as metadata-only with no signer authentication or lookup byte binding.
2. **129-Bit `BigUint` `TregSupervisor` (`regulation.rs:1-88`):**
   - Policy `POLICY_ID = "omega.eis.false-discovery-proportion.v1"`, default `max_false_discovery_proportion = 1/10`, `min_samples_for_evaluation = 10`.
   - `TregSupervisor::review` acts iff `telemetry.anti_skill_id == spec.id`, `spec.status == AntiSkillStatus::Admitted`, and `TP + FP >= min_samples_for_evaluation`. Evaluates strict inequality $\frac{\text{FP}}{\text{TP}+\text{FP}} > \frac{p}{q}$ via **129-bit `BigUint` cross-multiplication** (`FP * q > (TP + FP) * p`), transitioning `Admitted -> Suspended`.
   - Explicitly monitors **false-discovery proportion (FDP)**, not false-positive rate `FP/(FP+TN)`, because `DetectorTelemetry` records no `TN` counts (`regulation.rs:5-6`).
3. **Linear Idle Decay & Anergy (`clonal_selection.rs:89-241`):**
   - `DetectorRule` fields (`RULE_FIELDS`, 9 fields): `rule_id`, `target_epitope`, `match_pattern`, `generation`, `affinity_score`, `half_life_runs`, `runs_idle`, `is_active`, `matcher_id`.
   - `apply_decay` increments `runs_idle` by `1` and sets `is_active = runs_idle < half_life_runs` (linear idle limit, not exponential decay). `autonomous_decay` refuses with `EXTERNAL_EPOCH_DECISION_REQUIRED`. `AnergyMonitor` (default `threshold = 5`) queues benign-hit detectors to `"TregSupervisor"` without suspending autonomously.
4. **Retained `WF53` Empirical Baseline (`[EXISTING_OBSERVED]`):**
   - In [`../../pfp/workflows/wf53_industry_replacement_benchmark/README.md`](../../pfp/workflows/wf53_industry_replacement_benchmark/README.md) (`L78-92,111-112`), `pfp_eis_pciv_regulated` matched `direct_with_public_checks` on every offline task (`6/7` on `t1`, `t2`, `t4`; `5/6` on `t3`; `0` delivery delta). Offline `4`–`11x` token reduction came from omitting the `~5,650`-token industry stack and skipping retries when public host checks passed, not from EIS/PCiv gating (`TwoSignalDangerGate` holds only when independent host Signal 2 is present, and offline fixtures ran with zero active skills).

---

## 5. `four_immune_engine_consolidation_and_clonal_cleanup`

### 5.1 Direct-Inspection Census of the 4 Immune Engines on Disk (`[EXISTING_OBSERVED]`)

| # | Existing Implementation on Disk (`anomalon@1ccfd859cc`) | Observed Scope & Divergences | Target Disposition (`[PROPOSED_DESIGN]`) |
|---|---|---|---|
| **1** | **Sovereign EIS (`omega_epistemic_immune_system` + `omega_engine_epistemic_immune_system/` + `pfp_immune`)** | 23 Rust files in `src/` (+ `bin/sign_capability_registry.rs`), 55 Python domain/use-case/test files + `antibodies/` + `antiskills/`, and `pfp_immune` (`lib.rs`, `main.rs`). Enforces `ThymusGate` (`<=256`), `NormalizedMatcher`, strict 4-part `TwoSignalDangerGate` (`TWO_SIGNAL_COLLAPSE`), `BigRational` Hill `1..=16`, 129-bit `BigUint` `TregSupervisor` (`<= 1/10`), and `EPIC-OE-PHARMACY-001`. | **Single Canonical Immune Owner:** Retain `omega_epistemic_immune_system` (Rust core) + `omega_engine_epistemic_immune_system/` (thin Python domain/pharmacy/custody port). Fold `pfp_immune` CLI subcommands (`screen`, `decide`, `select`, `exclusion`) onto `omega_symbol_game` Option 1 (`taint` staying bound to `omega_prompt_civilization::immunity`). |
| **2** | **Codex PFP EIS (`experiments/pfp/eis/` + `pfp_core/immunity.py`)** | `experiments/pfp/eis/` in `omega_codex` contains `__init__.py`, `README.md`, `paper_claim_ledger.md` (alongside `pfp_core/` & `lean4/ThymusScreening.lean` in `omega_codex`). Shares strict two-signal semantics. | **Freeze / Reference Parity Only:** Keep `experiments/pfp/eis/` as research/benchmark reference in `omega_codex`; do not introduce a second production runtime. |
| **3** | **Legacy Symbol-Game Immune (`omega_engine_pfp/domain/bounded_contexts/governance/immune/` + `pfp_turn_loop.rs` + `invoke/pfp_immune.rs` + `rust_immune_turn_loop.py`)** | `danger_gate.py:4-16` & `pfp_turn_loop.rs:6-8,138-153` put `HIGH`/`CRITICAL` Signal 2 alone into `DEFENSIVE_LOCKDOWN` (`is_refusal=true`, `disposition="REFUSE"`) and skip `assert_signals_independent`. `pfp_turn_loop.rs:26` sets `MAX_HILL_COEFFICIENT = 1024`. Only runtime caller is `omega_symbol_game/src/invoke/pfp_immune.rs` (`"pfp_immune_turn_loop"` at `invoke.rs:437`) via `rust_immune_turn_loop.py:20`. | **Retire & Quarantine Behind Legacy Replay:** Migrate callers of `governance/immune/` and `rust_immune_turn_loop.py` to `omega_epistemic_immune_system` (`danger_gate`, `allostery`, `independence`, `activation`) + `omega_engine_epistemic_immune_system`. Quarantine `pfp_turn_loop.rs` in a read-only `legacy_replay` test fixture module (matching `pfp_immune_turn_loop_golden.json`) and remove `"pfp_immune_turn_loop"` from live `RUNTIME_ACTIONS`. |
| **4** | **Crate-Local Subsystems (`pfp_operads/src/families/immune.rs` + `omega_prompt_civilization/src/immune/`)** | `pfp_operads/src/families/immune.rs` (348 lines) re-implements `screen`, `decide`, and 32-node MIS `support` locally (note `HOLD_OR_REPAIR` on Signal 2 alone at L16; `git grep` shows zero external Rust callers outside `pfp_operads`). `omega_prompt_civilization/src/immune/` (9 files) re-implements `DangerGate` (`AlertOnly` on S2 alone), `Thymus`, `TregRegulator` ($\Phi_1=0$), `ClonalPool` (exponential $(1/2)^k$ decay vs EIS linear `runs_idle`), `AllostericGate`, `ComplementCascade`, `MhcPresentationWindow`, `KineticProofreader`, and `AdmittedHillQuorum`. | **Collapse Duplicates:** (a) Replace `pfp_operads/src/families/immune.rs` with direct calls into `omega_epistemic_immune_system` under `omega_symbol_game` Option 1 (or parity-test against shared golden vectors if `pfp_operads` keeps `omega_operad_canon`-only dependencies during transition). (b) Strip duplicate `DangerGate`/`Thymus`/`AllostericGate` wrappers from `omega_prompt_civilization/src/immune/`, leaving only PCiv-specific lineage/epoch primitives (`immunity.rs`, `lamarckian.rs`, `DetectorClone` exponential generation decay if retained as PCiv-only). |

### 5.2 Concrete Migration Sequence (`[PROPOSED_DESIGN]`)

1. **Step 1 — Wire `RuntimeRequestV2` Immune Actions & Retire `pfp_immune_turn_loop`:**
   - Ensure `PORT_HOST_ACTIONS` (`omega_symbol_game/src/invoke/ports.rs:30-36`: `immune_allostery`, `immune_clonal`, `immune_admission`, `immune_activation`, `immune_screen`, `immune_pharmacy_search`, `immune_pharmacy_search_file`) route through `RuntimeRequestV2` / `RuntimeOutcomeV2` with build-generated `--mcp` JSON Schemas (`P0_SHARED_SPINE_LOCK.md` Section 3.2).
   - Migrate any remaining callers of `omega_engine_pfp.domain.bounded_contexts.governance.immune` (`__init__.py:114`) and `rust_immune_turn_loop.py` onto `omega_engine_epistemic_immune_system` (`two_signal_regulation.py`, `infrastructure/native_domain.py`), then remove `governance/immune/*.py`, `rust_immune_turn_loop.py`, and `"pfp_immune_turn_loop"` (`invoke/pfp_immune.rs`), leaving `pfp_turn_loop.rs` strictly under `#[cfg(test)]` / legacy golden verification (`pfp_immune_turn_loop_golden.json`).
2. **Step 2 — Eliminate Crate-Local Immune Copies (`pfp_operads` & `omega_prompt_civilization`):**
   - Route `pfp_operads` family immune checks to `omega_epistemic_immune_system` (`thymus`, `independence`, `admission::support`) and delete the duplicated 348-line `pfp_operads/src/families/immune.rs`.
   - In `omega_prompt_civilization/src/immune/`, retain re-exports from `omega_epistemic_immune_system` only where backward crate API compatibility is needed during the transition, remove duplicate `DangerGate`, `Thymus`, and `AdmittedHillQuorum` implementations, and distinguish PCiv's $\Phi_1 = 0$ `TregRegulator` (`treg.rs`) and generational `DetectorClone` (`clonal.rs`) explicitly from EIS's FDP `TregSupervisor` (`regulation.rs`) and idle-counter `DetectorRule` (`clonal_selection.rs`) until retired or unified.
3. **Step 3 — Remove Dead `_exact: bool` & Audit/Resolve `DetectorRule.affinity_score` Tally (`[PROPOSED_DESIGN]`):**
   - **Observed State (`[EXISTING_OBSERVED]`):**
     - `clonal_selection.rs:140-211` and `value_objects.py:310-339` already enforce `BigRational` / `Fraction` for `affinity_score` and `affinity_boost`, rejecting floats with `EXACT_RATIONAL_REQUIRED` / `NOT_EXACT`.
     - `clonal_selection.rs:196` declares `pub fn stimulate(&self, boost: &Value, _exact: bool) -> Result<Self, Refusal>`, and `L267` passes `payload["exact_boost"] == json!(true)` (tested in `tests/omega_epistemic_immune_system/learning_regulation_composition.rs:42`), even though `_exact` has zero effect.
     - `git grep affinity_score` across `anomalon@1ccfd859cc` confirms `affinity_score` is read in only two production non-test sites: `omega_engine_epistemic_immune_system/domain/thymus.py:137` and `use_cases/two_signal_regulation.py:185` (both setting `Signal1Match(..., confidence=rule.affinity_score)`), while `value_objects.py:310-311` and `clonal_selection.py:10` document that no rule selector or consensus gate reads it.
   - **Cleanup Actions (`[PROPOSED_DESIGN]`):**
     1. Change `DetectorRule::stimulate(&self, boost: &Value)` in `clonal_selection.rs:196` by removing `_exact: bool`, reject unknown `"exact_boost"` keys in `clonal_selection::execute` (`L267`) (or migrate `learning_regulation_composition.rs:42` atomically first), and add a negative test verifying float `affinity_boost` is always refused with `EXACT_RATIONAL_REQUIRED`.
     2. **Explicit `affinity_score` Tally Disposition:** Either (a) keep `DetectorRule.affinity_score` explicitly documented as a non-authoritative diagnostic counter propagated to `Signal1Match.confidence` (never used to bypass `ThymusGate`, `TwoSignalDangerGate`, `TregSupervisor`, or `AllostericConsensusGate`), **or** (b) wire it solely as a bounded diagnostic tiebreak/telemetry field in `AllostericConsensusGate` **only after** an explicit `DetectorRule` calibration contract is authored and `value_objects.py:310` / `clonal_selection.py:10` are updated atomically. Under no circumstances may `affinity_score` promote a rule or override `TwoSignalDangerGate`.
     3. Update `omega_engine_epistemic_immune_system/documentation/oeeis_residual_obligations.md:38-46` to record that `DetectorRule.affinity_score` exact-rational migration (`Fraction`/`BigRational`) is **closed** at `anomalon@1ccfd859cc`, while retaining the 6 operator obligations (`DX1` key enrollment, tip pinning, key rollover, real host-health observer, continuous health, single-writer custody) and 5 empirical obligations (`FPR` with `TN` counts, statistical observer independence, pharmacy completeness, `WF53`/live guard precision, PVG fixture bank).
4. **Step 4 — Close Python Clean Architecture AST Allowlist Exceptions (`[PROPOSED_DESIGN]`):**
   - In `omega_engine_epistemic_immune_system/tests/architecture/test_clean_architecture_ast_boundaries.py:41-50`, `ALLOWED` currently lists 5 exceptions: `use_cases/demos/antimorphism_farm/run.py` -> `omega_engine_pfp.infrastructure.demos.canonical`, 3 `use_cases/{antibody_admission,guard_activation,provisional_promotion}.py` -> `infrastructure.native_domain`, plus `domain/definitions_loader.py` -> `yaml`. Inject the `native_domain` and `antimorphism_farm` codecs through domain `ports.py` in `entrypoints/composition_root` to reduce the outer-layer exceptions to `0`.

---

## 6. Falsifiable Verification Gates (`[PROPOSED_DESIGN]`)

| Gate ID | Target Invariant | Executable Command / Check (`anomalon`) | Falsifier (What Turns It Red) |
|---|---|---|---|
| **G-P3-01** | PCiv + Workbench + EIS Offline Rust Suites | `cargo test --offline --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_prompt_civilization -p omega_prompt_workbench -p omega_epistemic_immune_system -p pfp_immune` | Any compile error, `DERIVED_FIELD_MISMATCH` / `PROTECTED_SPAN_MUTATION_REFUSED` / `TWO_SIGNAL_COLLAPSE` / `TregSupervisor` 129-bit test failure, or float acceptance in exact channels. |
| **G-P3-02** | Zero Signal-2-Alone `DEFENSIVE_LOCKDOWN` | `git grep -n "DEFENSIVE_LOCKDOWN"` across live runtime paths + `TwoSignalDangerGate` test with `Signal1 = []`, `Signal2 = CRITICAL` | Any live runtime path returning `DEFENSIVE_LOCKDOWN` on Signal 2 without Signal 1, or `"pfp_immune_turn_loop"` remaining in live `RUNTIME_ACTIONS`. |
| **G-P3-03** | Clonal `_exact` Removal & `oeeis_residual_obligations.md` Sync | `git grep -n "exact_boost\|_exact"` in `omega_epistemic_immune_system/` + `learning_regulation_composition` test | Remaining `_exact: bool` parameter on `DetectorRule::stimulate`, float `affinity_boost` accepted, or stale `f64` debt claim in `oeeis_residual_obligations.md`. |
| **G-P3-04** | Human Promotion Firewall & AST Boundary | `py -3.12 -m pytest omega_engine_epistemic_immune_system/tests/ omega_engine_prompt_civilization/tests/` | Any automated path promoting past `Candidate`/`CANDIDATE` without `HumanAdmissionApplierV1`, or outer-layer imports remaining in `test_clean_architecture_ast_boundaries.py`. |

---

## 7. Relative Link Integrity Table (`experiments/woland/design/P3_PCIV_AND_EIS_LIFECYCLE.md`)

| Link Target | Resolved Path in `woland_retinue_review` |
|---|---|
| [`./P0_SHARED_SPINE_LOCK.md`](./P0_SHARED_SPINE_LOCK.md) | `experiments/woland/design/P0_SHARED_SPINE_LOCK.md` |
| [`./03_PCIV_AND_EIS_LIFECYCLE.md`](./03_PCIV_AND_EIS_LIFECYCLE.md) | `experiments/woland/design/03_PCIV_AND_EIS_LIFECYCLE.md` |
| [`./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`](./05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md) | `experiments/woland/design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md` |
| [`../../pfp/workflows/wf53_industry_replacement_benchmark/README.md`](../../pfp/workflows/wf53_industry_replacement_benchmark/README.md) | `experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md` |
