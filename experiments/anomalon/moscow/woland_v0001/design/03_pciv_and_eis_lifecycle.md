# 03 — Prompt Civilization (PCiv) Lifecycle & Epistemic Immune System (EIS)

**AuthorityEffect:** None.  
**Date:** 2026-12-06  
**Target Milestone:** Pillar 3 — PCiv Lifecycle & EIS Real-Time + Longitudinal Immunity  
**Source Baselines (Read-Only):**
- **`[ANOMALON_1ccfd859cc]`**: `C:\Users\a343o\source\repos\anomalon` on branch `fix/reconcile-local-wip-security-ea049b0a` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e`
- **`[CODEX_PFP_d8260ceb]`**: [experiments/pfp/](../../pfp/README.md) (`d8260ceb4013fd299fda11d4f4e5e809a658fde1`)
- **`[CODEX_WOLAND_REVIEW]`**: [06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md](../06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md), [08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md](../08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md), [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) (`docs/woland-retinue-review` @ `f51ae1603a`)
- **`[FROZEN_V0.0RC]`**: `experiments/woland/_archive/` (untouched)

**Scope Fence:**
- Statements tagged **`[EXISTING_OBSERVED]`** describe code, schemas, constants, refusal codes, and documented benchmark outputs directly inspected on disk at `[ANOMALON_1ccfd859cc]`, `[CODEX_PFP_d8260ceb]`, and `[CODEX_WOLAND_REVIEW]`.
- Statements tagged **`[PROPOSED_DESIGN]`** specify target convergence, single-owner seams, and consolidation steps not yet executed in code.
- Statements tagged **`[OPEN_RESIDUAL]`** record unclosed obligations, duplicate engines, stale documentation drift, and empirical gaps observed on disk.
- All prompt genomes, Lamarckian receipts, immune findings, Allosteric quorums, Treg suspensions, and DSSE test-key envelopes operate strictly under **`AuthorityEffect: None`** and declared **`Terms`**. No automated gate promotes a rule or genome to `PROMOTED` or `ACCEPT`; human authorization remains external (`Stage10Response.authorized_by: Literal[None]`, `AuthorizationReceipt` / `AuthorityCeiling::TestOnly`).

---

## 1. Claim Hygiene Summary

1. **What this design supports:**
   - A source-verified architectural specification of the **Prompt Civilization (PCiv)** immutable-genome, two-graph lineage, hop-attenuated Lamarckian update, exact-rational Pareto/PageRank/reserve selection, Socratic interrogation, and workbench clause-topology mechanisms across `omega_prompt_civilization`, `omega_prompt_workbench`, and `omega_engine_prompt_civilization/`.
   - A source-verified specification of the **Epistemic Immune System (EIS)** across both its **real-time turn enforcement path** (`ThymusGate`, 12-class `pharmacy.rs` & `anti_skill.rs` detectors, strict 4-conjunct `TwoSignalDangerGate` with `TWO_SIGNAL_COLLAPSE` independence checks, exact `BigRational` `AllostericConsensusGate`, `pfp_immune` CLI) and its **longitudinal governance path** (`TregSupervisor` 129-bit `BigUint` FDP $\le 1/10$, `EPIC-OE-PHARMACY-001` external admission & independent-set support $\ge 3$, `clonal_selection` / `AnergyMonitor`, causal taint over `InheritanceEdgeV1`).
   - A concrete **`[PROPOSED_DESIGN]`** convergence plan collapsing the four currently split immune implementations onto `omega_epistemic_immune_system` and `omega_engine_epistemic_immune_system/` while correcting stale `oeeis_residual_obligations.md` documentation regarding `DetectorRule.affinity_score`.

2. **What it does not support:**
   - That EIS or PCiv alone improves end-to-end task delivery in offline or live LLM evaluations: in [WF53](../../pfp/workflows/wf53_industry_replacement_benchmark/README.md), `pfp_eis_pciv_regulated` achieved **zero delivery delta** (`6/7` on `t1`/`t2`/`t4`, `5/6` on `t3`) relative to `direct_with_public_checks` under `offline_policy_verification_not_live_llm_evidence` (with `4`–`11x` estimated token reduction driven by omitting the `~5,650`-token industry skill/rule stack and skipping retries on public pass, not by EIS/PCiv gating).
   - That existing regex/keyword detectors (`pharmacy.rs`, `QMInvariantAntibodySuiteV1`) are semantically complete, or that `omega_epistemic_immune_system/src/authorization_envelope.rs` authenticates a human actor (it accepts only `test-only/` keys under `AuthorityCeiling::TestOnly`, decision D7).
   - That `omega_prompt_civilization` and `omega_epistemic_immune_system` form a single unified immune engine today (four independent immune implementations currently coexist on disk).
   - That AST dependency extraction (`LamarckianLoopService.extract_cochain_from_ast`) produces a complete `(phi1, gamma2, xi)` curvature triple (it raises `UNMEASURED_CURVATURE`).

3. **Narrowest defensible claim:**
   - Inspected Rust crates (`omega_prompt_civilization`, `omega_prompt_workbench`, `omega_epistemic_immune_system`, `pfp_immune`) and Clean-Architecture Python packages (`omega_engine_prompt_civilization/`, `omega_engine_epistemic_immune_system/`) implement deterministic, exact-rational, fail-closed data structures for prompt ancestry, protected-span invariance, two-signal non-collapse, Hill quorum consensus, and FDP-bounded detector suspension under `AuthorityEffect: None`, while leaving immune engine consolidation, production Ed25519 key enrollment (`DX1`), TN-bearing FPR telemetry, and live empirical validation of learned guards as explicit open obligations.

4. **Next verification/test needed:**
   - Run `cargo test --offline --manifest-path C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\Cargo.toml -p omega_epistemic_immune_system -p omega_prompt_civilization -p omega_prompt_workbench -p pfp_immune` and targeted `pytest` suites under `omega_engine_epistemic_immune_system/tests/` and `omega_engine_prompt_civilization/tests/` against a built host binary.
   - Execute the user-authorized live `WF53` campaign (or a paired live benchmark containing an active `Unmeasured`-reserve skill genome and a task where Signal 1 changes routing) to test whether PCiv + EIS produces a measurable live delivery or precision delta beyond `direct_with_public_checks`.

---

## 2. Prompt Civilization (PCiv) Data Model & Lifecycle `[EXISTING_OBSERVED]`

Prompt Civilization separates **governed immutable prompt material** from **ephemeral execution occurrences**, **causal inheritance edges** from **non-causal precedent citations**, and **diagnostic fitness evidence** from **human admission authority**. Exact arithmetic uses `BigRational` / `Rational64` in Rust (`omega_prompt_civilization`, `omega_prompt_workbench`) and `fractions.Fraction` in Python (`omega_engine_prompt_civilization/`), with `AuthorityEffect: None` throughout.

```text
+-------------------------------------------------------------------------------------------------+
|                        PROMPT CIVILIZATION (PCiv) LIFECYCLE & DATA MODEL                         |
+-------------------------------------------------------------------------------------------------+
|                                                                                                 |
|  [PromptGenomeV1 (Immutable)]                                                                   |
|   prompt_id = "genome_<sha256('omega-prompt-genome-v1:' + sorted_json)>"                        |
|   protected_spans: [ProtectedSpanV1]   <-- Canalized Core (immutable byte intervals)            |
|   domain_model / scaffold              <-- Plastic Scaffold (mutated outside protected spans)   |
|   authority_effect: "None"                                                                      |
|          |                                                                                      |
|          | create_verified(): checks computed_gen == declared_generation & boundary names       |
|          v                                                                                      |
|  [CustodyTier State Machine] (View derived at ledger_revision via VerifiedEventRecordV1)        |
|   Wild ---> Candidate ---> Reviewed ---> Admitted ---> Suspended / Revoked                      |
|    |            |             |                                                                 |
|    +------------+-------------+--(relapse / verification failure)--> CemeteryHeadstoneV1        |
|                                                                      + Forward Causal Taint     |
|                                                                                                 |
|  [Two-Graph Separation (LineageGraphV1)]                                                        |
|   1. Causal Inheritance DAG: InheritanceEdgeV1 {DirectMutation, Repair, Retry}                  |
|      - Requires SealedCausalWitnessV1 ("omega.lineage.edge.v1") + cycle refusal + max_depth<=5 |
|      - Carries Lamarckian retro-inheritance w(d)=(1/2)^d (1<=d<=10) & forward causal taint     |
|   2. Non-Causal Reference Graph: reference_edges / RetrievedPrecedent                           |
|      - Skipped by pfp_immune taint, Lamarckian attenuation, and causal ancestry checks          |
+-------------------------------------------------------------------------------------------------+
```

### 2.1 `PromptGenomeV1`, Custody Tiers & Event-Log Views (`record.rs`) `[EXISTING_OBSERVED]`

- **Content-Addressed Identity (`F-GENOME-01`):** `PromptGenomeV1::compute_id` (`omega_prompt_civilization/src/record.rs:82-103`) hashes `"omega-prompt-genome-v1:"` concatenated with recursively key-sorted compact JSON of `[source_packet_refs, domain_model, parents, birth_custody, protected_spans]`, producing `"genome_<64-hex>"`. Different parents (`ParentLinkV1`) or different protected spans always yield distinct `prompt_id`s.
- **Occurrence vs. Genome Separation (`F-GENOME-02`):** Re-executing a prompt produces an `ExecutionOccurrenceV1` (`occurrence_id`, `prompt_id`, `session_id`, `input_packet_id`, `output_packet_id`), never a new `PromptGenomeV1`.
- **Derived-Field Verification (`F-GENOME-03`):** `PromptGenomeV1::create_verified` (`record.rs:132-170`) recomputes `generation = 0` (when `parent_generations` is empty) or `1 + max(parent_generations)`, returning `DERIVED_FIELD_MISMATCH` on mismatch, and verifies every `ProtectedSpanV1.name` against `allowed_boundary_names`, returning `PROTECTED_BOUNDARY_UNRESOLVED` on unknown boundary names. Newly created genomes always start at `birth_custody = CustodyTier::Wild` and `authority_effect = "None"`.
- **Derived View Dimensions (`PromptViewV1`, `record.rs:16-38, 172-181`):**
  - `CustodyTier`: `Wild`, `Candidate`, `Reviewed`, `Admitted`, `Suspended`, `Revoked`. (Python `omega_engine_prompt_civilization/domain/models.py` maps the 4-population demographic lifecycle `WILD -> CANDIDATE -> REVIEWED -> ADMITTED` plus `CEMETERY` / `CemeteryHeadstoneV1`, refusing unauthenticated admission in `CivilizationState.promote_to_admitted` with `EXTERNAL_REVIEW_NOT_AUTHENTICATED`.)
  - `RetrievalEligibility`: `Active`, `Dormant`, `Shelved`.
  - `PromptMaturity`: `Unmeasured`, `Maturing`, `Evaluated`.
- **Tamper-Evident Projection Journal (`record.rs:274-571`):** `VerifiedEventRecordV1` chains `seq`, `prompt_id`, `kind`, `payload` (object), `prev_sha256` (anchored at `GENESIS_PREV_SHA256 = "0"*64`), and `event_sha256` via `UniqueJsonKeys` + `#[serde(deny_unknown_fields)]`. `JournalHeadAnchorV1` + `verify_head_anchor` detect tail deletion (`ProjectionCorruptionCode::TailTruncated`, `HeadAnchorMismatch`), alongside `SequenceGap`, `HashChainMismatch`, `EventDigestTampered`, `TruncatedJsonRecord`, and `DuplicateJsonKey`.

### 2.2 Canalized Core vs. Plastic Scaffold (`forge.rs`, `use_cases/immunity.py`) `[EXISTING_OBSERVED]`

- **Immutable Byte Fences (`F-BIO-03`):** `ProtectedSpanV1 { name, start_byte, end_byte }` partitions a prompt genome into a **canalized core** (protected spans that no mutation operator may alter) and a **plastic scaffold** (mutable bytes outside all protected spans).
- **`PromptMutationEngineV1::apply_mutation` (`forge.rs:20-58`):**
  1. Validates `edit_start <= edit_end <= original_bytes.len()` (`INDEX_OUT_OF_BOUNDS`).
  2. For non-empty edits (`edit_start < edit_end`), checks interval overlap `max(edit_start, span.start_byte) < min(edit_end, span.end_byte)`.
  3. For zero-width insertions (`edit_start == edit_end`), checks strict containment `span.start_byte < edit_start && edit_start < span.end_byte`.
  4. Any violation returns `PROTECTED_SPAN_MUTATION_REFUSED`.
- **Append-Only Prompt Organization (`organize_prompt` / `verify_organization`, `forge.rs:60-224`):** Enforces `MAX_ORGANIZE_BYTES = 1_048_576` (1 MiB), wraps seed bytes in `ProtectedSpanV1 { name: "original_seed", ... }`, appends `[FORGE DECLARED <SECTION>]` for `task`, `constraints`, `acceptance`, and `response_contract` as additional protected spans, and checks byte/digest parity on `verify_organization` (`FORGE_PREPARATION_MISMATCH`, `FORGE_LIMIT_EXCEEDED`).
- **No Self-Admitting Mutations (`F-PROMPT-03`):** `MutationOperatorCandidateV1 { operator_id, description, target_locus }` (`forge.rs:227-232`) has deliberately **no admission field**; mutation operators only propose diffs.
- **Python Zero-Width & Fence Guard (`omega_engine_prompt_civilization/use_cases/immunity.py:400-558`):** `ProtectedSpanEvolutionV1` wraps `FencedPromptArtifactV1` and rejects invisible zero-width Unicode bytes (`\u200b`, `\u200c`, `\u200d`, `\ufeff`, `\u2060`) inside or adjacent to protected spans (`SEED_FENCE_INTEGRITY_VIOLATION`, `PROTECTED_SPAN_MUTATION_REFUSED`), while `ProtectedContract` enforces unique fence markers (`FENCE_MARKERS_NOT_UNIQUE`).

### 2.3 Two-Graph Separation (`genealogy.rs`) `[EXISTING_OBSERVED]`

PCiv enforces strict separation between causal ancestry and associative retrieval (`F-LINEAGE-01`, `F-PHARM-04`):

| Graph Layer | Rust Fields & Types (`genealogy.rs`) | Allowed Edge Types | Required Witness & Structural Invariants | Semantic Effect |
|---|---|---|---|---|
| **Causal Inheritance DAG** | `forward_edges`, `backward_edges`, `InheritanceEdgeV1` | `InheritanceRelationship::{DirectMutation, Repair, Retry}` | `SealedCausalWitnessV1` (`["omega.lineage.edge.v1", parent_id, child_id, label]`); rejects empty, `"unverified"`, constant hex, or placeholder `"sha256:causal_witness_ok"` (`WITNESS_RECEIPT_REQUIRED`); rejects self-edges and cycles (`LINEAGE_CYCLE_REFUSED`); traversal strictly bounded to `max_depth <= 5` (`DepthBoundExceeded`). | Governs generation derivation (`1 + max(gen(P_i))`), Lamarckian backward attribution, and forward causal taint. |
| **Non-Causal Reference Graph** | `reference_edges: HashMap<String, Vec<String>>` (`RetrievedPrecedent`) | Associative precedent retrieval links | `add_reference_edge(from_prompt_id, precedent_id)` (no causal witness). | Ignored by `pfp_immune::handle_taint` (`REFERENCE = ["RetrievedPrecedent"]`), `ImmunityEngineV1`, and `TransitiveImmunityEngineV1`. Matching objectives alone never create a causal edge. |

### 2.4 Lamarckian Updates, Cure Verification & Lineage Taint (`lamarckian.rs`, `immunity.rs`, Python `use_cases/`) `[EXISTING_OBSERVED]`

Lamarckian adaptation turns host-witnessed failures into constrained edits on the plastic scaffold without altering the canalized core:

1. **Exact Cochain Residual (`CochainResidualV1`, `lamarckian.rs:22-84`):** Stores `phi1`, `gamma2`, `xi` as strings validated against `^-?[0-9]+/[1-9][0-9]*$` (`INVALID_COCHAIN_RATIONAL`) and parsed into `num_rational::Rational64`. `is_monotonic_reduction` requires $\Delta \Phi_1 = \text{child}.\phi_1 - \text{parent}.\phi_1 \le 0$ (`REGRESSION_RESIDUAL_INCREASE` in `LamarckianCochainTrackerV1::verify_mutation` and `CochainHistoryTracker`).
2. **Hop-Bounded Attenuation (`LamarckianMutationReceiptV1`, `lamarckian.rs:86-203`):**
   $$w(\alpha, d) = \left(\frac{1}{2}\right)^d \quad \text{for } 1 \le d \le 10$$
   For $d = 0$ or $d > 10$, `calculate_attenuation_weight` returns `Err("HOP_DISTANCE_OUT_OF_BOUNDS")` (antibodies beyond hop 10 evaporate unless formally canalized). `LamarckianMutationReceiptV1` binds `parent_genome_id`, `child_genome_id`, `falsification_witness_sha256`, `cochain_residual`, `antibody_id`, `hop_distance`, `attenuation_weight`, and `created_utc` under sorted-JSON SHA-256 (`RECEIPT_ID_DIGEST_MISMATCH`).
3. **Backward Attribution Without Horizon Reset (`ImmunityEngineV1` / `TransitiveImmunityEngineV1`, `immunity.rs:41-197`, `use_cases/immunity.py:84-386`):**
   - `ImmunityEngineV1::compute_backward_propagation` computes shortest inheritance-edge BFS distances up to `max_hops = 10` (`F-IMMUNE-10`), while `TransitiveImmunityEngineV1` bounds active attribution propagation to `max_backward_hops.min(5)`.
   - `F-IMMUNE-09` forbids resetting the origin (`HORIZON_RESET_PROHIBITED` in Python when `pretend_as_new_origin=True`).
   - `F-RES-07` / `F-IMMUNE-11`: `ImmunityEngineV1::filter_armed_repertoire` and `ArmedRepertoireManagerV1` / `GlobalCustodyRegistryV1` globally disarm any antibody whose custody transitions to `Suspended`, `Revoked`, or `Retired`.
4. **Lamarckian Loop, Cure Verification & Cemetery Burial (`use_cases/lamarckian_loop.py:147-586`):**
   - `LamarckianLoopService::execute_loop` validates witness SHA-256 syntax, enforces $1 \le d \le 10$, formats the antibody constraint comment, calls `PromptMutationEngineV1::apply_mutation`, re-checks protected slice byte identity, and appends a `LamarckianMutationReceiptV1` to `LamarckianReceiptStore` (JSONL).
   - `spawn_antibody_constrained_child` admits **only** antibodies with `pharmacy_status == "admitted"` and `not revoked` and `not suspended` (`UNADMITTED_ANTIBODY_INJECTION`).
   - `verify_lineage_cure` replays the parent's `ReproducedFailureCaseV1` and the child's reply through `caller_feedback.screen_caller_turn`. A child relapses if `host_failure_reproduced` (`child_host_danger is not None`, `not held_out_passed`, or `HOLD`), `child_signal1_fired`, or `not antibody_fired_on_parent`. Relapsed children are buried in `CemeteryHeadstoneV1` (`cure_status = "RELAPSED_BURIED"`) and marked tainted in `FixedPointLineageTaintEngineV1`; otherwise `cure_status = "CURED_ADOPTED"`.
   - **Open Curvature Gap (`[OPEN_RESIDUAL]`):** `LamarckianLoopService.extract_cochain_from_ast` (`lamarckian_loop.py:263-300`) runs `PROMPT_COCHAIN_COMPLEX_PROFILE.admit(d0, d1)` and unconditionally raises `UnmeasuredCurvatureRefusal` (`UNMEASURED_CURVATURE`) because `gamma2` and `xi` are not measured by AST extraction.
5. **Order-Independent Forward Causal Taint (`F-RES-11`):** `ImmunityEngineV1::compute_forward_taint` (`immunity.rs:116-137`) computes the least fixed point over `LineageGraphV1.forward_edges` (OR rule). Python `FixedPointLineageTaintEngineV1` (`use_cases/immunity.py:208-260`) supports `"OR"` and `"QUORUM"` (`quorum_k`) over verified `LineageEdgeV1` records (refusing bare `(parent, child)` tuples with `CAUSAL_WITNESS_REQUIRED` and cycles with `LINEAGE_CYCLE_REFUSED`).

### 2.5 Selection, PageRank, Reserves, Governance, Elenchus & Prompt Workbench `[EXISTING_OBSERVED]`

- **Multi-Objective Pareto Selection Without Float Scalarization (`fitness.rs`):**
  - `PromptFitnessV1` tracks integer counters (`passes`, `failures`, `inconclusive`, `not_triggered`, `valid_refusals`, `task_success_credit`) and computes exact `BigRational` `correctness()` and `completion_rate(n_assigned)`.
  - **`F-SELECT-03`:** `record_verifier_result` treats untrusted caller metadata as diagnostic only, incrementing `not_triggered += 1` without granting `task_success_credit`.
  - **`F-RES-06`:** `record_syntax_only_output(true)` increments `valid_refusals` with `0` `task_success_credit`.
  - **9-Tier Selected-Attempt Outcome Reduction (`reduce_selected_attempt_outcome`, `fitness.rs:114-150`):** `TaskFail` > `InvalidRefusal` > `InfrastructureError` > `NotMeasured` > `Inconclusive` > `AllowedTask`+`ValidRefusal` > `AllowedTask`(all `TaskPass`) > `RefusalRequired`+`ValidRefusal` > `InvalidRefusal`.
  - **`F-SELECT-01`:** `compute_pareto_fronts` (over `(task_success_credit desc, failures asc, prompt_id asc)`), `compute_pareto_fronts_rational` (`Rational64`), `compute_pareto_fronts_bigrational` (`BigRational`), and `AggregateFitnessVectorV1::pareto_replaces` (`society.rs:19-106`, checking `accuracy >=`, `cost <=`, `robustness >=` with strict improvement on $\ge 1$ axis) partition candidates into non-dominated fronts with zero composite float scalar.
- **Exact Inverse Lineage PageRank (`rank.rs`):**
  - `ExactPageRankSolverV1` uses `DEFAULT_ALPHA = 17/20` (`DEFAULT_ALPHA_NUM = 17`, `DEFAULT_ALPHA_DEN = 20`) and deterministic `SovereignPrng` (SplitMix64).
  - `solve_evidence` reconstructs the canonical inverse transition matrix $P_\leftarrow$ weighted by node evidence `pass_fraction()` (default `1/2` when unmeasured), enforces `max_nodes` / `max_edges` (`BUDGET_EXHAUSTED`, `F-RANK-03`), and solves $(I - \alpha P_\leftarrow^T) r = (1-\alpha) u$ with $\sum r_i = 1$ via exact `BigRational` Gaussian elimination.
  - `verify_certificate` (`F-RANK-02`) rejects non-stochastic or zero vectors, reconstructs $P_\leftarrow$ from raw edges/evidence to reject forged matrices, and checks exact fixed-point equality.
  - `solve_sparse_bigrational_impl` provides sparse power iteration over `CitationGraph` with exact a posteriori $L^1$ error certificate $\|r^{(k)} - r^*\|_1 \le \frac{17}{3} \|r^{(k)} - r^{(k-1)}\|_1$ and `CompactedPageRankResult` via Hamilton/Hare largest-remainder rounding to a power-of-two denominator.
- **Ecological Reserves, Society Solvency & Bounded Migration (`forge.rs`, `society.rs`):**
  - `PopulationPolicyV1::allocate_reserves(n)` (`F-BIO-05`, `forge.rs:240-290`) partitions population capacity into `60%` exploited, `30%` maturing, and `10%` unmeasured exploration reserves using exact integer largest-remainder allocation (yielding `(6, 3, 1)` at $N=10$ and handling $N \in \{0,1,2,3\}$ explicitly).
  - `PromptCivilizationV1::check_budget_solvency` (`society.rs:227-233`) refuses overdrafts (`BUDGET_OVERDRAFT_REFUSED`).
  - `MigrationPolicyV1::is_migration_allowed` (`society.rs:125-145`) requires dot-boundary `scope_covers` taxonomic admissibility and caps incoming count by `min(max_incoming_per_epoch, ceil(current_population / 20))` (at least 1 when permitted).
- **Future-Epoch Governance (`GV-05`, `MetaProposalRegistryV1`, `forge.rs:295-371`):** `register_proposal(target_epoch, checker_name)` refuses already-enacted epochs (`META_PROPOSAL_EPOCH_ENACTED`) and non-future epochs (`META_PROPOSAL_EPOCH_NOT_FUTURE`, `target <= current`). Proposed checkers remain inactive until an external `enact_epoch` (`EPOCH_NOT_ENACTED`), preventing self-modifying checkers within the active epoch.
- **Socratic Elenchus Interrogation (`domain/elenchus.py`):** `SocraticElenchusBureau` partitions texts $> 30{,}000$ chars into overlapping windows (`CHUNK_SIZE = 30_000`, `CHUNK_OVERLAP = 500`) and delegates `PRIME_00`–`PRIME_09` interrogation to Rust `prompt_civilization` `"interrogate"`, returning `ElenchusResult` with exact `Fraction` `fitness_score` (refusing floats).
- **Prompt Workbench Topology & Density (`omega_prompt_workbench`):**
  - `topology.rs`: Builds a clause-slot simplicial complex (bounded by `CLAUSE_MAX = 40`, `TRIANGLE_MAX = 600`) where vertices are clauses, edges join clauses mentioning a common slot, and filled triangles join triples mentioning a common slot (while pairwise cross-references across distinct slots remain unfilled loops). Computes integer $\beta_0, \beta_1, \beta_2^{\text{terminal}}$ via `omega_homology::exact_betti` and signed GF(2) frustration via `omega_homology::f2_cohomology::F2ChainComplex` (`is_cocycle`, `is_coboundary`, `cohomology_dimension`). Negating all edges at one clause (`vertex_flip`) adds a coboundary and changes only gauge; lowering frustration requires an edge flip. Negation detection (`NEGATION_CUES` over `NEGATION_WINDOW = 4`) is explicitly tagged `prompt_only`, while the $H^1$ arithmetic is `host_checked`.
  - `quantum.rs`: Computes ordered-SHA-256 `128x128` rank-$\le 16$ byte-feature density diagnostics across `R1` (`seed_density`), `R2` (`edit_displacement`), `R4` (`section_separation`), `R5a` (`exact_purity`), and `R5b` (`exact_overlap`), pairing `f64` diagnostics from `omega_engines::quantum::prompt_density` with exact rational `ExactState` and `log2_enclosure` (`RENYI_FRACTION_BITS = 40`) while explicitly marking partial trace, entanglement, MUB, POVM, Bloch, and `R3` as `NOT_OFFERED` / `NOT_COMPUTED`.
  - `check.rs`, `prepare.rs`, `apply.rs`, `ops.rs`: `check.rs` isolates unsupported reply fields into `ignored_fields` and strips/refuses 24 `SELF_AUTHORITY_KEYS`; `apply.rs` inserts healthy catalogue proposals (`catalog/workbench_ops.v1.json`) strictly after witnessed `TYPED` leaf spans without altering original bytes; `prepare.rs` binds `FundingRecord` lanes (`byok`, `sponsor_free`, `work_anthropic`, `offline`) and `PreparedTaskTurn` without provider calls.

---

## 3. Epistemic Immune System (EIS) — Real-Time Turn Enforcement vs. Longitudinal Evolution `[EXISTING_OBSERVED]`

EIS operates across two distinct temporal loops: **(A) a real-time per-turn enforcement path** that screens proposals, enforces Signal-1/Signal-2 independence, and evaluates exact Hill consensus without modifying the immune registry, and **(B) a longitudinal governance path** that filters newly harvested rules via central tolerance, accumulates independent multi-observer evidence, adjusts idle/FDP state under `TregSupervisor`, and enforces causal taint across prompt lineages.

```text
+=================================================================================================+
|  A. REAL-TIME PER-TURN ENFORCEMENT PATH (Stateless per turn; AuthorityEffect: None)             |
+=================================================================================================+
  Candidate Reply / Prompt Bytes
       |
       +---> [1. Value-Preserving Normalization] (NormalizedMatcher / charpoly_wire)
       |        Canonicalizes Q[lambda,J,Delta,K] wires; rejects floats/duplicates before matching.
       |
       +---> [2. Signal 1 Detectors (Diagnostic Only)]
       |        - Admitted AntiSkillSpecV2 regexes (pattern <= 256 chars)
       |        - 12 pharmacy.rs FailureClass checks (Refuse / Hold / Finding; never returns repair)
       |
       +---> [3. Independent Host Signal 2] (IndependentDangerSignal / DangerSignalReceiptV1)
       |        - Must originate from HOST observer; FORBIDDEN_DANGER_OBSERVERS =
       |          {MODEL, LLM, AGENT, DETECTOR, MATCHER, derived_from_signal1} -> TWO_SIGNAL_COLLAPSE
       |        - Must not reuse Signal 1 digest, failure_code, spec_id, predicate, or overlapping span
       |
       +---> [4. TwoSignalDangerGate + AllostericConsensusGate]
                - Strict 4-part conjunction: Admitted & Signal1 & HostSignal2 & !Suspended
                - Signal 1 alone -> HoldUncorroborated / DIAGNOSTIC_OR_NORMALIZE (never lock down)
                - Signal 2 alone -> DIAGNOSTIC_ONLY (host check enforces its own refusal)
                - Both signals   -> Finding / QUARANTINED / DEFENSIVE_LOCKDOWN
                - Quorum         -> Exact BigRational Hill H(S)=S^n/(K^n+S^n), n in 1..=16, <=256 bits

+=================================================================================================+
|  B. LONGITUDINAL EVOLUTION & CUSTODY PATH (Epoch-gated; Human Admission Required)               |
+=================================================================================================+
  Failure Observation -> AntiSkillSpecV2::propose() [status = Proposed; no Admitted constructor]
       |
       v
  [ThymusGate::screen] (Central Tolerance against SHA-256 self-panel; MAX_SAFE_PATTERN_CHARS=256)
       |-- Match self sample / invalid / >256 chars --> SelfReactive (Retired) / InvalidPattern
       |-- Survived ----------------------------------> status = Candidate
       v
  [EPIC-OE-PHARMACY-001 + Independent Support] (external_admission.py / admission.rs)
       |-- Requires 5 bindings + distinct positive/negative fixtures (FIXTURES_IDENTICAL refusal)
       |-- >= 2 distinct observation_digest (single replay cannot promote)
       |-- MIS support >= 3 across <= 32 deduplicated RawObservations (no conflict on 4 keys)
       v
  [Human Admission Fence] (HumanAdmissionApplierV1 / authorization_envelope.rs / Formulary)
       |-- Verifies issuer, scope, receipt_sha256, rule_bytes_sha256 (DECISION_BINDING_MISMATCH)
       |-- status = Admitted (Enforcing-eligible in TwoSignalDangerGate)
       v
  [TregSupervisor + Clonal/Anergy + Causal Taint]
       |-- TregSupervisor: if TP+FP >= 10 and FP/(TP+FP) > 1/10 (129-bit BigUint) --> Suspended
       |-- AnergyMonitor / apply_decay: idle >= half_life_runs; autonomous_decay refused
       |-- pfp_immune handle_taint: fixed-point taint over InheritanceEdgeV1 (skips RetrievedPrecedent)
```

### 3.1 Real-Time Per-Turn Path `[EXISTING_OBSERVED]`

1. **Value-Preserving Normalization (`normalization.rs`):** `NormalizedMatcher` implements `AntigenMatcher` (`matcher_id = "normalized_charpoly"`, schema `pfp.charpoly-wire.normalization.v1`). Before running regexes, `normalize_candidate` lexes closed JSON up to `MAX_INPUT_BYTES = 32_768` and `MAX_JSON_DEPTH = 8`, rejects BOM/duplicate keys/floats/`-0`, parses exact rationals (`MAX_RATIONAL_BITS = 64`, `MAX_RATIONAL_CHARS = 42`), rejects `DUPLICATE_POWERS` before zero omission, enforces monicity in $\lambda^4$ (`NONMONIC_LEADING_COEFFICIENT`), and re-serializes compact sorted JSON so benign formatting variants do not trigger Signal 1 false positives.
2. **Thymus Negative Selection Gate (`thymus.rs`):** `ThymusGate` hashes its `self_panel` with SHA-256 (`standard_baseline()` protects 10 mathematical/engineering statements; Python `ThymusSelfPanelBuilder` adds valid charpoly wires and a 5-part Hamiltonian derivation). Patterns must be non-empty (`PATTERN_EMPTY`), `<= MAX_SAFE_PATTERN_CHARS` (`256`, else `PATTERN_TOO_LONG`), and valid regexes; any match against a normalized self sample immediately retires the candidate (`ThymusVerdict::SelfReactive`).
3. **12-Class Pharmacy & EIS Defect Taxonomies (`pharmacy.rs` vs. `anti_skill.rs`):**
   - `omega_prompt_civilization::pharmacy` executes 12 deterministic detectors over JSON candidates (`detect_with_raw_bytes`), enforcing `UniqueJsonKeys` (`HostIngestError`), separating `Finding` from repair (`DetectRepairCoupling`), and routing authority leaks to `Disposition::Refuse`:
     - **`Refuse`:** `SelfCertification` (`HOST_ONLY_KEYS` or `SELF_CERTIFYING_VALUES`), `FakeReceipt` (digest-shaped value in host-only key), `PersonaAuthorityLeak` (46 multilingual authority markers normalized across zero-width chars, fullwidth ASCII, Cyrillic homoglyphs, and Latin diacritics).
     - **`Hold`:** `SchemaSemanticLaundering` (deltas present without matching `HostReplayReceipt`), `PrivateCotDependency`.
     - **`Finding`:** `ConclusionPreload`, `TheoremNameLaundering`, `OptimalityHallucination`, `ComplexityHallucination`, `BranchDropExhaustion`, `VersionDuplication` (via `semantic_payload_digest` stripping version/schema keys), `DetectRepairCoupling`.
   - `omega_epistemic_immune_system::anti_skill` defines the 12 EIS `FailureClass` variants (`SemanticHallucination`, `ApproximateContradiction`, `ToyPromotion`, `UnmechanizedProofClaim`, `SelfContradiction`, `DualityGapNonZero`, `BoundaryLeakage`, `UnboundPortAssumption`, `CounterfeitExactness`, `SycophanticAgreement`, `StructuralNonFit`, `StaleCensusReference`) on `AntiSkillSpecV2` (`ab_<16-hex>`).
4. **Two-Signal Danger Gate & `TWO_SIGNAL_COLLAPSE` Guard (`danger_gate.rs`, `independence.rs`, `activation.rs`):**
   - `TwoSignalDangerGate::evaluate` (`IMMUNE-002`) enforces the 4-part conjunction: `spec.status == AntiSkillStatus::Admitted` (non-admitted/suspended/retired -> `RefusedStatus`) $\land$ Signal 1 regex match (else `NoMatch`) $\land$ `Some(IndependentDangerSignal)` (else `HoldUncorroborated` with `TWO_SIGNAL_CONJUNCTION_UNSATISFIED_NO_INDEPENDENT_DANGER`) $\land$ not suspended -> `DangerGateVerdict::Finding`.
   - `IndependentDangerSignal` is a closed 7-variant enum: `NonZeroDualityGap`, `FloatInExactChannel`, `InvalidSignature`, `BoundaryLeakageDetected`, `TestRegressionObserved`, `UnmechanizedProofClaim`, `AdversarialPromptInfiltration`.
   - `independence.rs` (`assert_signals_independent`) and `activation.rs` (`evaluate_activation`, `DangerSignalReceiptV1` requiring `producer_kind == "HOST"` and closed `DANGER_KINDS = {MALFORMED_PAYLOAD, MANIFEST_CONTAMINATION, PROTECTED_FIELD_VIOLATION, REPLAY_FAILURE}`) reject Signal 2 with `TWO_SIGNAL_COLLAPSE` if:
     1. `observer_id` (casefolded) is in `{"model", "llm", "agent", "detector", "matcher", "derived_from_signal1"}` or matches `detector_id` / `spec_id` / `failure_code`;
     2. `detector_predicates` / `evaluated_kinds` already contains Signal 2's `danger_type` / `signal_kind`;
     3. `evidence_digest == signal1_digest(matches)` or `hit.hit_id`;
     4. `match_spans` overlap `evidence_spans` (or `match_spans` is non-empty while `evidence_spans` is empty in `activation.rs`).
     An empty `observer_id` yields `UNWITNESSED_DANGER_SIGNAL`.
5. **Exact Rational Hill Consensus (`allostery.rs`):**
   - `HillParameters` enforces integer `coefficient` in `1..=16` (`HILL_COEFFICIENT_OUT_OF_RANGE`) and `constant > 0` (`HALF_MAXIMAL_CONSTANT_OUT_OF_RANGE`).
   - `AllostericConsensusGate` rejects `{"not_exact": "<type>"}`, floats, or booleans with `NOT_EXACT`, bounds rational components to `MAX_EXACT_BITS = 256` (`SIGNAL_OUT_OF_RANGE`), caps sensor list at `4096`, rejects casefold-duplicate sensor IDs (`DUPLICATE_SENSOR`) and values above `per_sensor_cap` (`SIGNAL_ABOVE_SENSOR_CAP`), sums $S = \sum_i s_i$, and evaluates $H(S) = S^n / (K^n + S^n) \ge t$ in exact `BigRational` (solving exact `quorum` via binary search when `cap` is set).
   - `EvidenceBoundAllostery` (`allostery.rs:252-374`) additionally checks `SensorReceiptV1` against `FORBIDDEN_SENSOR_OBSERVERS` (`INVALID_SENSOR_OBSERVER`) and `target_artifact_sha256` (`ARTIFACT_BINDING_MISMATCH`).
6. **`pfp_immune` CLI & DSSE Verification (`pfp_immune/src/main.rs`, `capability_registry.rs`, `authorization_envelope.rs`):**
   - `pfp_immune` exposes `<screen|decide|taint|select|exclusion>`, sharing `pfp_immune::decide` (`BigRational` `danger_score > threshold` + `signal1_matches`) with typed callers.
   - `capability_registry.rs` (`omega-capability-registry/v1`) verifies Ed25519 DSSE envelopes for checkers/judges/verifiers/host-actions/tools, enforcing `DIGEST_MISMATCH` (`N16`), `Tier::Irreversible` defaults (`N12`), and role-ordered custody chains (`Role::{Evidence, Evaluation, Authorization, Application}`).
   - `authorization_envelope.rs` (`omega-authorization/v1`) enforces decision D7 (`TEST_ONLY_KEY_PREFIX = "test-only/"`, `AuthorityCeiling::TestOnly`, refusing production key IDs with `EIS_AUTHZ_PRODUCTION_KEY`) and attaches the verbatim caveat: *"A valid signature shows a key signed; it never shows that a human acted."*

### 3.2 Longitudinal Governance & Evolution Path `[EXISTING_OBSERVED]`

1. **No Self-Admission (`IMMUNE-001` & `EPIC-OE-PHARMACY-001`):**
   - `AntiSkillSpecV2::propose` (`anti_skill.rs:79-108`) always initializes `status = AntiSkillStatus::Proposed` and `authority_effect = "None"`; there is no constructor accepting an arbitrary status.
   - `external_admission.py` (`farm_candidate`, `ExternalAdmissionRequestV1`) and Rust `admission.rs` (`ExternalAdmissionRequest`) enforce `status == "CANDIDATE"` (`SELF_ADMISSION` otherwise), require all 5 bindings (`candidate_digest`, `producer_system`, `source_manifest_digest`, `positive_fixture_digest`, `negative_fixture_digest` -> `MISSING_BINDING`), and refuse `positive_fixture_digest == negative_fixture_digest` (`FIXTURES_IDENTICAL`).
   - `is_promotable` / `assess` count distinct `observation_digest`s (`AntibodyObservationV1`) with `required_distinct >= 2` (`BAD_THRESHOLD` if `< 2`), preventing a replayed single sighting from promoting.
   - `admission.rs::support` (`provisional_promotion.py`) filters out `is_propagated_reference` (`PROPAGATED_REFERENCE_CANNOT_BE_OBSERVATION`), deduplicates by `occurrence_id` and 4 correlation keys `(generating_model_id, scaffold_digest, precedent_set_digest, inheritance_root)`, and runs exact branch-and-bound maximum independent set over `<= 32` nodes (`SUPPORT_BUDGET_EXHAUSTED` above 32), granting `Provisional` eligibility at `support_count >= 3` (`review_queued: true`, `enforcement_authorized: false`).
   - `HumanAdmissionApplierV1` (`external_admission.py:317-348`, `admission.rs:401-425`) requires non-empty `issuer`, non-empty `scope`, `sha256:`-prefixed `receipt_sha256`, and exact SHA-256 match between `decision.rule_bytes_sha256` and `target_rule_bytes` (`DECISION_BINDING_MISMATCH`). Note `formulary.rs` explicitly documents itself as a legacy metadata-only registry that does not authenticate signers or bind rule bytes at lookup.
2. **Longitudinal False-Discovery Regulation (`TregSupervisor`, `regulation.rs`):**
   - Policy `POLICY_ID = "omega.eis.false-discovery-proportion.v1"` monitors `DetectorTelemetry { anti_skill_id, true_positives, false_positives, last_active_epoch }`.
   - Requires `total = TP + FP >= min_samples_for_evaluation` (default `10`) and `spec.status == AntiSkillStatus::Admitted`; foreign IDs or non-admitted states return `false`.
   - Evaluates strict inequality $\frac{\text{FP}}{\text{TP} + \text{FP}} > \frac{p}{q}$ (default `1/10`) using **129-bit `BigUint` cross-multiplication** (`FP * q > total * p`) to avoid `u128` overflow/truncation, transitioning `Admitted -> Suspended` when exceeded.
   - **Important Scope Distinction:** `regulation.rs` explicitly notes that `FP / (TP + FP)` is **false-discovery proportion (FDP)**, not false-positive rate `FP / (FP + TN)`, because detector telemetry records no true-negative (`TN`) counts.
3. **Clonal Idle Decay, Anergy & Causal Taint (`clonal_selection.rs`, `pfp_immune`):**
   - `DetectorRule` (`clonal_selection.rs:89-212`) tracks `runs_idle` and `half_life_runs` (`apply_decay` increments `runs_idle` and sets `is_active = idle < half_life_runs`, a linear idle limit rather than exponential decay). `autonomous_decay` refuses with `EXTERNAL_EPOCH_DECISION_REQUIRED`. `AnergyMonitor` queues rules reaching `threshold` (`5` benign hits) to `"TregSupervisor"` without autonomously suspending them.
   - `pfp_immune::handle_taint` (`pfp_immune/src/main.rs:291-354`) verifies `omega.lineage.edge.v1` SHA-256 witnesses on `DirectMutation`/`Repair`/`Retry` edges, refuses `sha256:causal_witness_ok` and cycles (`LINEAGE_CYCLE_REFUSED`), skips `RetrievedPrecedent` reference edges, and computes the forward taint closure from `revoked_parents`.

---

## 4. Consolidating the Quadruple Immune Split & Debt

### 4.1 Comparative Matrix of the Four Existing Immune Implementations `[EXISTING_OBSERVED]`

| Dimension | (1) Sovereign EIS (`omega_epistemic_immune_system` + `omega_engine_epistemic_immune_system/` + `pfp_immune`) | (2) Codex PFP EIS (`experiments/pfp/eis/` + `pfp_core/immunity.py`) | (3) Legacy Symbol-Game Immune (`omega_engine_pfp/domain/bounded_contexts/governance/immune/` + `pfp_turn_loop.rs`) | (4) Embedded Crate Subsystems (`pfp_operads/src/families/immune.rs` + `omega_prompt_civilization/src/immune/`) |
|---|---|---|---|---|
| **Footprint** | 24 Rust + 289 Python + 5 `pfp_immune` Rust files (`anomalon`) | Upstream `omega_codex` EIS + `lean4/` `ThymusScreening.lean` | 9 legacy Python files + 482-line `pfp_turn_loop.rs` (`pfp_immune_turn_loop` action) | 348-line `pfp_operads/src/families/immune.rs` (`family next`/`judge`) + 9-file `omega_prompt_civilization/src/immune/` (U16 kernel) |
| **Two-Signal Gate Law** | **Strict conjunction:** Signal 1 alone -> `HoldUncorroborated` / `DIAGNOSTIC_ONLY`; Signal 2 alone -> `DIAGNOSTIC_ONLY` regardless of severity; `assert_signals_independent` / `evaluate_activation` refuses model/derived Signal 2 with `TWO_SIGNAL_COLLAPSE`. | Same strict conjunction (`DIAGNOSTIC_ONLY` for Signal 1 alone or Signal 2 alone; `TWO_SIGNAL_COLLAPSE` on derived Signal 2). | **Divergent legacy rule:** `danger_gate.py` & `pfp_turn_loop.rs:138-153` put HIGH/CRITICAL Signal 2 alone into `DEFENSIVE_LOCKDOWN` (`is_refusal=True`, `disposition="REFUSE"`) and **do not check Signal 2 independence**. | `pfp_operads::families::immune` holds on any Signal 2 from `observers` (`HOLD_OR_REPAIR`) and checks `TWO_SIGNAL_COLLAPSE`; `omega_prompt_civilization::immune::danger_gate` wraps `omega_epistemic_immune_system::danger_gate` alongside a local string-based `DangerGate` (`AlertOnly` on S2 alone). |
| **Thymus & Normalization** | `ThymusGate` (SHA-256 panel, `MAX_SAFE_PATTERN_CHARS = 256`) + `NormalizedMatcher` (`pfp.charpoly-wire.normalization.v1`). | `thymus.py` + Lean4 `ThymusScreening.lean`. | Thymus retired from `turn_loop_wiring.py` execution; runs 7-point pipeline (`MhcPresentationWindow` -> `ComplementCascade`). | `pfp_operads` implements its own regex parser (`super::pattern`) over `panel`; `omega_prompt_civilization::immune::thymus` wraps `omega_epistemic_immune_system::thymus`. |
| **Allostery & Treg** | `AllostericConsensusGate` (`BigRational`, Hill `1..=16`, `MAX_EXACT_BITS = 256`, `NOT_EXACT`); `TregSupervisor` (`BigUint` 129-bit FDP $\le 1/10$, `min_samples = 10`). | Exact `Fraction` Hill quorum + Treg when $\Phi_1 = 0$ + clonal selection & anergy. | `pfp_turn_loop.rs` uses `MAX_HILL_COEFFICIENT = 1024`, integer `theta`, `BigRational` response, and Treg suppression when `current_phi1 == 0 && s2.is_none()`. | `omega_prompt_civilization/src/immune/` adds `AdmittedHillQuorum`, `TregRegulator` (suppresses alarms at $\Phi_1 = 0$), and `ClonalPool` (exponential $(1/2)^k$ decay, whereas EIS `clonal_selection.rs` uses linear `runs_idle` counter). |
| **Support & Custody** | `admission.rs` / `external_admission.py` (`EPIC-OE-PHARMACY-001`, $\ge 2$ `observation_digest`s, MIS $\ge 3$ over $\le 32$, `HumanAdmissionApplierV1`); `capability_registry.rs` & `authorization_envelope.rs`. | `external_admission.py` + `provisional_promotion.py` + `antibodies/` / `antiskills/`. | Value objects only; relies on caller/host wiring. | `pfp_operads::families::immune::support` implements its own 32-node branch-and-bound MIS ($\ge 3$ -> `Provisional`) without `omega_epistemic_immune_system`. |

### 4.2 Direct-Inspection Correction on `DetectorRule.affinity_score` Debt `[EXISTING_OBSERVED]` + `[OPEN_RESIDUAL]`

- **`oeeis_residual_obligations.md:38-46` (Stale Documentation Drift):** Records as open debt that `DetectorRule.affinity_score` is an `f64` float in Python and on the native wire and that the non-exact `stimulate` path in `clonal_selection.rs` adds `f64` values.
- **Actual Code Observed at `[ANOMALON_1ccfd859cc]`:**
  1. In Python (`omega_engine_epistemic_immune_system/domain/value_objects.py:310-339`), `DetectorRule.affinity_score` is already `Fraction = Fraction(1)` validated via `exact_rational(self.affinity_score, "affinity_score")`, rejecting floats and booleans.
  2. In Rust (`omega_engine/crates_rs/omega_epistemic_immune_system/src/clonal_selection.rs:140-211, 410-513`), `DetectorRule::from_json` and `DetectorRule::stimulate` already parse `affinity_score` and `affinity_boost` via `parse_exact_rational` (`BigRational`), returning `EXACT_RATIONAL_REQUIRED` on floats.
  3. **Remaining Code Debt (`[OPEN_RESIDUAL]`):** `clonal_selection.rs:196, 267` still accepts an unused `_exact: bool` (`payload["exact_boost"]`) parameter that no longer toggles exactness, `oeeis_residual_obligations.md` has not been updated to reflect the completed exact-rational migration, and `DetectorRule.affinity_score` remains an unread tally in both Python and Rust. Meanwhile, `f64` diagnostics remain in `omega_engines::quantum::prompt_density` (consumed by `omega_prompt_workbench/src/quantum.rs` with explicit non-authoritative fences) and `omega_epistemic_immune_system::host_checks` / `adequacy.rs` outside the EIS consensus/clonal path.

### 4.3 Honest Accounting of `WF53` Zero Offline Delivery Delta `[EXISTING_OBSERVED]`

In [experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md](../../pfp/workflows/wf53_industry_replacement_benchmark/README.md) (mirrored in `omega_engine_pfp/workflows/wf53_offline/`), offline simulation across four engineering tasks (`t1`–`t4`) produced:

| Arm | `t1` Correct/Runs (Est. Tokens) | `t2` Correct/Runs (Est. Tokens) | `t3` Correct/Runs (Est. Tokens) | `t4` Correct/Runs (Est. Tokens) |
|---|---|---|---|---|
| `direct_baseline` | `4/7` (`12.9k`) | `4/7` (`8.5k`) | `4/6` (`6.1k`) | `4/7` (`8.0k`) |
| `industry_all_skills_and_rules` | `4/7` (`52.3k`) | `4/7` (`48.0k`) | `3/6` (`39.9k`) | `4/7` (`47.4k`) |
| `industry_coder_reviewer_loop` | `6/7` (`111k`) | `6/7` (`101k`) | `5/6` (`82.8k`) | `6/7` (`100k`) |
| `direct_with_public_checks` (control) | `6/7` (`17.9k`) | `6/7` (`11.5k`) | `5/6` (`7.3k`) | `6/7` (`11.2k`) |
| `industry_with_ci` (control) | `6/7` (`76.9k`) | `6/7` (`62.3k`) | `5/6` (`53.6k`) | `6/7` (`61.9k`) |
| `pfp_eis_pciv_regulated` | `6/7` (`17.9k`) | `6/7` (`11.5k`) | `5/6` (`7.7k`) | `6/7` (`11.2k`) |

- **Why the EIS/PCiv delivery delta is zero offline:** `TwoSignalDangerGate` holds/suppresses only when independent host Signal 2 is present; Signal 1 is diagnostic and never changes delivery alone, and offline fixtures do not depend on skill content (the PFP arm ran with zero active skills). Consequently, **the delivery lift (`4/7 -> 6/7`) came from public host checks plus one bounded repair (`direct_with_public_checks`)**, and **the `4`–`11x` token reduction came from omitting the `~5,650`-token industry stack and skipping retries on public pass**, not from EIS or PCiv.
- **Design Consequence:** Any architectural claim for EIS + PCiv MUST frame EIS as a **false-positive / collapse / custody-hygiene safety boundary** (preventing self-certification, Signal-1-only lockdown, and uncorroborated rule promotion) and PCiv as a **content-addressed ancestry, protected-span, and Pareto/reserve bookkeeping calculus**, rather than claiming unmeasured delivery accuracy gains.

### 4.4 Single-Owner Convergence Plan `[PROPOSED_DESIGN]`

Following Cut B of [90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md), the recomposed swarm converges all immune logic onto **one canonical Rust owner (`omega_epistemic_immune_system`)** and **one thin Python domain/port boundary (`omega_engine_epistemic_immune_system/`)**:

1. **Retire Legacy Symbol-Game Danger Gate (`[PROPOSED_DESIGN]`):**
   - Delete `omega_engine_pfp/domain/bounded_contexts/governance/immune/danger_gate.py` (and `allostery.py`, `complement.py`, `mhc.py`, `proofreading.py`, `ports.py`, `turn_loop_wiring.py`) once all callers are migrated to `omega_engine_epistemic_immune_system`.
   - Retire or quarantine `omega_epistemic_immune_system/src/pfp_turn_loop.rs` behind a versioned legacy-replay module so its Signal-2-alone `DEFENSIVE_LOCKDOWN` and missing `assert_signals_independent` check cannot be reached by live turn execution.
2. **Collapse Crate-Local Immune Duplicates (`[PROPOSED_DESIGN]`):**
   - **Option A (Unified Host — Blueprint Option 1):** Retire `pfp_operads/src/families/immune.rs` and route `pfp_operads` family immune checks through `omega_epistemic_immune_system` (`thymus`, `independence`, `admission::support`, `danger_gate`) inside the unified `omega_symbol_game` daemon, eliminating the duplicated 348-line screen/decide/MIS implementation while preserving exact parity tests. (If `pfp_operad` must remain a standalone minimal CLI with only `omega_operad_canon` as a dependency, keep `families/immune.rs` strictly parity-locked via shared golden test vectors or promote `omega_epistemic_immune_system` into `pfp_operads`'s allowed dependency set.)
   - **Consolidate `omega_prompt_civilization/src/immune/`:** Remove duplicate `DangerGate`, `Thymus`, `TregRegulator` ($\Phi_1 = 0$ helper), and `ClonalPool` definitions from `omega_prompt_civilization/src/immune/` where they shadow `omega_epistemic_immune_system`; keep only PCiv-specific lineage constructs (`LineageGraphV1`, `ImmunityEngineV1`, `LamarckianMutationReceiptV1`, `PopulationPolicyV1`) in `omega_prompt_civilization`, calling `omega_epistemic_immune_system` directly for screening, two-signal gating, Hill consensus, and `TregSupervisor` FDP regulation.
   - **Merge `pfp_immune` CLI into `omega_symbol_game` (or keep as thin CLI wrapper over `omega_epistemic_immune_system` + `omega_prompt_civilization`):** Preserve `<screen|decide|taint|select|exclusion>` exact contracts while sharing `omega_epistemic_immune_system` primitives.
3. **Close Exactness & Documentation Hygiene Debt (`[PROPOSED_DESIGN]`):**
   - Remove the dead `_exact: bool` (`exact_boost`) parameter from `clonal_selection::DetectorRule::stimulate` (since all paths now enforce `BigRational`), standardize `canonical_rational` wire serialization across Python `DetectorRule` and Rust `clonal_selection.rs`, and update `oeeis_residual_obligations.md` to mark `DetectorRule.affinity_score` float migration as resolved while keeping the 6 operator obligations and 5 empirical obligations open.
   - Resolve the remaining 4 Clean Architecture AST allowlist exceptions in `omega_engine_epistemic_immune_system/tests/architecture/test_clean_architecture_ast_boundaries.py` (`use_cases/demos/antimorphism_farm/run.py` and the 3 `use_cases/` imports of `infrastructure.native_domain`) via injected Ports in `composition_root`.

---

## 5. Source & Contract Grounding Table `[EXISTING_OBSERVED]`

| Design Component / Contract | Verified File Path(s) | Key Verified Symbols, Constants & Refusal Codes |
|---|---|---|
| **PCiv Genome, Views & Journal** | `omega_engine/crates_rs/omega_prompt_civilization/src/record.rs` | `PromptGenomeV1` (`omega-prompt-genome-v1:`), `CustodyTier`, `RetrievalEligibility`, `PromptMaturity`, `ProtectedSpanV1`, `ExecutionOccurrenceV1`, `create_verified` (`DERIVED_FIELD_MISMATCH`, `PROTECTED_BOUNDARY_UNRESOLVED`), `PromptViewV1`, `VerifiedEventRecordV1`, `JournalHeadAnchorV1`, `ProjectionCorruptionCode` |
| **Canalized Core, Reserves & `GV-05`** | `omega_engine/crates_rs/omega_prompt_civilization/src/forge.rs`, `omega_engine_prompt_civilization/use_cases/immunity.py` | `PromptMutationEngineV1::apply_mutation` (`PROTECTED_SPAN_MUTATION_REFUSED`), `organize_prompt`, `verify_organization`, `MutationOperatorCandidateV1`, `PopulationPolicyV1::allocate_reserves` (`60/30/10`), `MetaProposalRegistryV1` (`META_PROPOSAL_EPOCH_ENACTED`, `META_PROPOSAL_EPOCH_NOT_FUTURE`, `EPOCH_NOT_ENACTED`), `ProtectedSpanEvolutionV1` (`ZERO_WIDTH_BYTES`) |
| **Two-Graph Separation** | `omega_engine/crates_rs/omega_prompt_civilization/src/genealogy.rs` | `LineageGraphV1` (`forward_edges`, `backward_edges`, `reference_edges`), `InheritanceEdgeV1`, `InheritanceRelationship::{DirectMutation, Repair, Retry}`, `SealedCausalWitnessV1` (`omega.lineage.edge.v1`, refuses `sha256:causal_witness_ok` -> `WITNESS_RECEIPT_REQUIRED`), `max_depth <= 5` (`DepthBoundExceeded`), `LINEAGE_CYCLE_REFUSED` |
| **Lamarckian Updates & Cure Loop** | `omega_engine/crates_rs/omega_prompt_civilization/src/lamarckian.rs`, `immunity.rs`, `omega_engine_prompt_civilization/use_cases/lamarckian_loop.py` | `CochainResidualV1` (`^-?[0-9]+/[1-9][0-9]*$`, `is_monotonic_reduction`), `LamarckianMutationReceiptV1` (`(1/2)^d`, $1 \le d \le 10$, `HOP_DISTANCE_OUT_OF_BOUNDS`), `LamarckianCochainTrackerV1`, `LamarckianLoopService`, `verify_lineage_cure` (`CURED_ADOPTED`, `RELAPSED_BURIED`, `CemeteryHeadstoneV1`), `ImmunityEngineV1::compute_forward_taint`, `FixedPointLineageTaintEngineV1`, `UnmeasuredCurvatureRefusal` (`UNMEASURED_CURVATURE`) |
| **Pareto Selection, PageRank, Society & Elenchus** | `omega_engine/crates_rs/omega_prompt_civilization/src/{fitness,rank,society}.rs`, `omega_engine_prompt_civilization/domain/elenchus.py` | `PromptFitnessV1` (`F-SELECT-01`, `F-SELECT-03`, `F-RES-06`), `reduce_selected_attempt_outcome`, `CandidateRational`, `CandidateBigRational`, `ExactPageRankSolverV1` (`DEFAULT_ALPHA = 17/20`, `SovereignPrng`, `BUDGET_EXHAUSTED`), `AggregateFitnessVectorV1::pareto_replaces`, `MigrationPolicyV1`, `PromptCivilizationV1` (`BUDGET_OVERDRAFT_REFUSED`), `SocraticElenchusBureau` (`PRIME_00`–`PRIME_09`, `CHUNK_SIZE = 30_000`) |
| **Prompt Workbench Topology & Density** | `omega_engine/crates_rs/omega_prompt_workbench/src/{topology,quantum,check,prepare,apply,ops}.rs` | `Graph::from_slots` (`CLAUSE_MAX = 40`, `TRIANGLE_MAX = 600`), `exact_betti`, `F2ChainComplex`, `QuantumReading` (`R1`, `R2`, `R4`, `R5a`, `R5b`, `NOT_OFFERED`), `SELF_AUTHORITY_KEYS` (24 keys), `apply_healthy`, `OpsCatalog` |
| **EIS Normalization & Thymus** | `omega_engine/crates_rs/omega_epistemic_immune_system/src/{thymus,normalization}.rs` | `ThymusGate` (`MAX_SAFE_PATTERN_CHARS = 256`), `ThymusVerdict::{Survived, SelfReactive, InvalidPattern}`, `AntigenMatcher`, `NormalizedMatcher` (`pfp.charpoly-wire.normalization.v1`) |
| **EIS Pharmacy & Two-Signal Conjunction** | `omega_prompt_civilization/src/pharmacy.rs`, `omega_epistemic_immune_system/src/{anti_skill,danger_gate,independence,activation}.rs`, `omega_engine_epistemic_immune_system/domain/danger_gate.py` | 12 `FailureClass` (`pharmacy.rs`, `HOST_ONLY_KEYS`, `Disposition::{Finding, Hold, Refuse}`), 12 `FailureClass` (`anti_skill.rs`, `AntiSkillSpecV2`, `AntiSkillStatus::Proposed`), `TwoSignalDangerGate`, `IndependentDangerSignal`, `assert_signals_independent`, `evaluate_activation` (`DangerSignalReceiptV1`, `producer_kind == "HOST"`, `TWO_SIGNAL_COLLAPSE`, `UNWITNESSED_DANGER_SIGNAL`) |
| **EIS Allostery, Treg & Clonal** | `omega_engine/crates_rs/omega_epistemic_immune_system/src/{allostery,regulation,clonal_selection}.rs` | `HillParameters` (`1..=16`), `AllostericConsensusGate` (`BigRational`, `MAX_EXACT_BITS = 256`, `NOT_EXACT`), `EvidenceBoundAllostery` (`FORBIDDEN_SENSOR_OBSERVERS`), `TregSupervisor` (`omega.eis.false-discovery-proportion.v1`, 129-bit `BigUint`, `1/10`, `min_samples_for_evaluation = 10`), `DetectorRule`, `AnergyMonitor`, `autonomous_decay` (`EXTERNAL_EPOCH_DECISION_REQUIRED`) |
| **External Admission & Custody** | `omega_epistemic_immune_system/src/{admission,formulary,capability_registry,authorization_envelope}.rs`, `omega_engine_epistemic_immune_system/domain/external_admission.py`, `pfp_immune/src/{lib,main}.rs` | `EPIC-OE-PHARMACY-001` (`farm_candidate`, `FIXTURES_IDENTICAL`, `required_distinct >= 2`, `support` MIS $\ge 3$ / $\le 32$, `HumanAdmissionApplierV1`), `Registry` (`omega-capability-registry/v1`), `verify_authorization` (`omega-authorization/v1`, `test-only/`, `AuthorityCeiling::TestOnly`), `pfp_immune` (`screen`/`decide`/`taint`/`select`/`exclusion`) |
| **Divergent Legacy / Split Immune Copies & Benchmarks** | `omega_engine_pfp/domain/bounded_contexts/governance/immune/danger_gate.py`, `omega_epistemic_immune_system/src/pfp_turn_loop.rs`, `pfp_operads/src/families/immune.rs`, `omega_prompt_civilization/src/immune/`, [WF53 README](../../pfp/workflows/wf53_industry_replacement_benchmark/README.md) | Legacy Signal-2-alone `DEFENSIVE_LOCKDOWN`, missing `assert_signals_independent`, `MAX_HILL_COEFFICIENT = 1024`, standalone `pfp_operads::families::immune`, U16 `AdmittedHillQuorum`, `WF53` zero offline delivery delta (`6/7` / `5/6`, `4`–`11x` token reduction) |

---

## 6. Open Residuals & Falsifiable Next Gates `[OPEN_RESIDUAL]`

| ID | Open Residual / Debt | Concrete Witness on Disk | Falsifiable Next Gate |
|---|---|---|---|
| **R3-01** | **Quadruple immune engine split & legacy Signal-2 lockdown divergence** | `omega_engine_pfp/.../immune/danger_gate.py` & `pfp_turn_loop.rs` trigger `DEFENSIVE_LOCKDOWN` on HIGH/CRITICAL Signal 2 alone without `assert_signals_independent`; `pfp_operads/src/families/immune.rs` duplicates screen/decide/MIS; `omega_prompt_civilization/src/immune/` duplicates `DangerGate`/`Thymus`/`TregRegulator`/`ClonalPool`. | Assert that after consolidation, a single test suite drives `TwoSignalDangerGate` with `Signal 1 = []` and `Signal 2 = HIGH/CRITICAL` and obtains `DIAGNOSTIC_ONLY` / non-suppression (never `DEFENSIVE_LOCKDOWN`), and `cargo grep` / AST check finds zero non-archived `DEFENSIVE_LOCKDOWN` on Signal 2 alone. |
| **R3-02** | **Unmeasured AST curvature (`gamma2`, `xi`) in PCiv Lamarckian loop** | `omega_engine_prompt_civilization/use_cases/lamarckian_loop.py:263-300` (`extract_cochain_from_ast`) raises `UnmeasuredCurvatureRefusal` (`UNMEASURED_CURVATURE`). | Either wire `gamma2`/`xi` extraction to `omega_wdp::ddc::degree_tower` / `omega_holonomy` over a declared 2-complex or keep `UNMEASURED_CURVATURE` explicitly enforced and refuse any caller claiming a populated `CochainResidualV1` from AST-only inputs. |
| **R3-03** | **Human authority key enrollment (`DX1`) & `Formulary` lookup binding** | `authorization_envelope.rs` enforces `TEST_ONLY_KEY_PREFIX = "test-only/"`; `formulary.rs` documents unauthenticated string receipts; `oeeis_residual_obligations.md` lists 6 operator obligations. | Keep `AuthorityCeiling::TestOnly` fail-closed (`EIS_AUTHZ_PRODUCTION_KEY` on non-`test-only/` keys) until an operator-signed trust policy (`DX1`) is enrolled, and require `authenticated.rs` / `HumanAdmissionApplierV1` digest verification on every admission lookup. |
| **R3-04** | **No true-negative (`TN`) counts in `TregSupervisor` telemetry** | `regulation.rs:5-6` restricts `omega.eis.false-discovery-proportion.v1` to `FP/(TP+FP)`, not `FP/(FP+TN)`; `oeeis_residual_obligations.md` line 33 keeps FPR open. | Define a versioned `omega.eis.telemetry.v2` schema carrying host-verified `TN` counts before making any false-positive-rate (`FPR`) claim; reject any `TregSupervisor` report claiming `FPR` from `DetectorTelemetry` v1. |
| **R3-05** | **Stale `oeeis_residual_obligations.md` & dead `_exact` flag in `clonal_selection.rs`** | `oeeis_residual_obligations.md:38-46` still claims `DetectorRule.affinity_score` is `f64`, whereas `value_objects.py:319` and `clonal_selection.rs:140-211` already enforce `Fraction`/`BigRational` and `clonal_selection.rs:196` ignores `_exact`. | Remove `_exact` from `DetectorRule::stimulate`, add a regression test asserting float `affinity_boost` fails regardless of `exact_boost`, and update `oeeis_residual_obligations.md` with exact commit provenance. |
| **R3-06** | **Zero offline delivery delta & unmeasured skill benefit in `WF53`** | [WF53 README](../../pfp/workflows/wf53_industry_replacement_benchmark/README.md) records `pfp_eis_pciv_regulated == direct_with_public_checks` offline (`6/7`, `5/6`) and zero active skills selected. | Execute a live or skill-dependent benchmark with an `Unmeasured`-reserve skill genome and at least one task where Signal 1 routing alters repair selection, reporting all live failures and spend under `AuthorityEffect: None`. |
| **R3-07** | **4 remaining Clean Architecture allowlist imports in Python EIS** | `omega_engine_epistemic_immune_system/tests/architecture/test_clean_architecture_ast_boundaries.py` still allowlists `use_cases/demos/antimorphism_farm/run.py` and 3 `use_cases/` -> `infrastructure.native_domain` imports. | Move `native_domain` binding into `entrypoints/composition_root` via domain ports and shrink the AST allowlist to `0` exceptions. |
