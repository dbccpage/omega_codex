# Actors, intuition, institutions, and witnessed decisions — Claim Ledger

`AuthorityEffect: None.` Consolidated 2026-12-27 from `atlas/999_consolidation/claims.md`
(base main `dcf97bc1703a846237c51de9a7107deaf392af33`), carried over without
status changes. Statuses are **source-stated**: the consolidation pass did not
re-run the Rust tests, Lean checks, or experiments named as evidence. Python
passes are finite computational evidence; Lean checks conditional statements;
neither verifies empirical premises (the source ledger's own scope note).

---

Status applies only to the scope named here. Python passes are finite computational
evidence; Lean checks conditional statements; neither verifies empirical premises.
Source IDs below are defined in the [source map](sources.md); "Research §n" refers to the [research core](research_core.md). Test names are in
[`code/rust/tests/finite_decisions.rs`](../../code/rust/tests/finite_decisions.rs). Verification commands and axiom output
are retained in the [delivery record](institution.md#delivery-record) and `evidence/`.

| Stable ID | Statement | Status | Assumptions | Source | Proof / executable evidence | Empirical obligations | Novelty status |
|---|---|---|---|---|---|---|---|
| ACT-01 | Forward transcript need not identify reverse query | Proved by finite countermodels; tested | Separate uncoupled maps; declared two-model family | ORPNI-001/002 | Research §2; `code/rust/tests/finite_decisions.rs` in `finite_decisions.rs`: `reverse_countermodels_respond_only_to_the_independent_receipt` | Independent contextual receipts and model adequacy in any application | Elementary non-identifiability; no novelty claim |
| ACT-02 | Valid compressed policy iff occupied fibers share an action | Prose proof; Lean checked; 585 cases checked | Finite P, stipulated A, nonempty action carrier for total extension | ORPNI-002; GEN | Research §3; `policy_iff_fibers`; exhaustive policy enumeration | Justify permissions, model admission, and mandates | Elementary selection criterion |
| ACT-03 | Query factors iff constant on relevant fibers | Prose proof; Lean checked | Total maps; nonempty output carrier for unused labels | GEN; LEVIN-001/002 | Research §3; `query_iff_fibers`; task-switch tests | Measurement and correspondence fidelity | Standard factorization |
| ACT-04 | Pairwise overlap misses the three-way conflict | Proved by explicit sets; tested | Exact fixture action sets | Task specification; JAV | Research §4; `code/rust/tests/finite_decisions.rs` in `finite_decisions.rs`: `pairwise_intersections_miss_the_minimal_triple` | None for finite statement | Established decision-region setting; reformulation |
| ACT-05 | Action minimax cost 1, identification cost 11 | Proved lower/upper bounds; executable replay | Exact two deterministic tests; positive prices; full declared family | Task specification; PFP/FQM/ENG cost-method antecedents | Research §5; `code/rust/tests/finite_decisions.rs` in `finite_decisions.rs`: `matches_frozen_demo_results_and_checks_legacy_receipts`, `adaptive_cost_can_be_smaller_than_fixed_cost` | Measure actual prices and test reliability before transfer | Fixture/application, not new optimization theorem |
| ACT-06 | Indistinguishable conflicting subset certifies no solution | Prose proof; independent certificate checker tested | Fixed witness family; stationary deterministic outcomes | LEVIN-002; JAV | Research §5; `code/rust/tests/finite_decisions.rs` in `finite_decisions.rs`: `budget_exhaustion_and_signature_impossibility_are_distinct` | Audit channel completeness and availability | Elementary finite consequence |
| GOV-01 | Feasibility does not supply authority | Implemented fixture boundary; tested | Mandate supplied independently by caller | ORPNI-002; GEN; LGGR | `code/rust/tests/finite_decisions.rs` in `finite_decisions.rs`: `refuses_receipt_tampering_and_checks_mandate_separately` | Real identity, policy authentication, delegation, revocation | Governance application; no authentication claim |
| REC-01 | Replay detects altered cost, assumptions, branch coverage, action, budget, and unjustified exclusion | Tested scoped behavior | Trusted fixture and journal outside submitted receipt | LEVIN-002; PFP/FQM/ENG checker precedent | `code/rust/src/finite_decisions/replay.rs`; `code/rust/tests/finite_decisions.rs` in `finite_decisions.rs`: `refuses_receipt_tampering_and_checks_mandate_separately`, `receipt_replay_checks_submitted_cost_without_optimizing` | Authentic external receipts, reliable transport and storage | Reference implementation; no general security theorem |
| ECON-01 | Compression and cost shifting can raise later correction cost | Candidate hypothesis plus explicit accounting counterexamples | Declared cost allocation and task environment | ORPNI-002; TOW/SIMS/KG | Research §6 arithmetic and boundary table | Controlled studies, costs, incentives, error measurement | Candidate institutional application; no equilibrium theorem |
| ECON-02 | Retained receipt can have positive option value after task change | Finite example tested; conditional expected arithmetic | Four states, linked y receipt; for expectation stipulated task-change probability p | ORPNI-002; GEN/LGGR | `task_switch`; net saving `8p-2` | Estimate p, retention/retrieval costs, admissibility | Application; no universal retention optimum |
| INT-01 | Intuition as compressed proposal ranking can help, but requires separate checking | historical | Equal visible tables, declared 16-unit cap, charged cache preparation | Task specification; LEVIN-002; SIMON | historical: Python reference removed 2026-11-15 (`9b6570f`); no live implementation; archived source under `dag/derivations/publication_records/evidence/economics-v2-source-20261101/witnessed_decisions/` | Learned mechanism, calibration, explanation and biological evidence | Candidate mechanism, not established cognition theory |
| INST-01 | Joint linked receipts can determine a query neither actor can answer | Finite example proved and tested | Correct correspondence; four-state x/y model | GEN; LGGR | Research §8; parity and constant-map tests | Correspondence and retention in actual institutions | Established background reused by illustration |
| LIM-01 | More computation alone cannot separate identical evidence within the stated class | Conditional consequence, not universal intelligence limit | Same evidence channel, permitted interventions and admitted model class | ORPNI-001; GEN | ACT-01 countermodel argument | Justify actual evidence-channel restrictions | Elementary underdetermination |
| INTG-01 | Action-set policy planning is callable through Anomalon adapters | Locally integrated and tested v2 slice | Integer costs, bounded finite tables, trusted local native executable | Native action_observation owner | [Current implementation](institution.md); real cognitive caller tests | Full deployment, general rational prices, authenticated mandates and field validation outstanding | Integration result, not a new mathematical theorem |

Lean's two named declarations depend on exactly `propext`, `Classical.choice`,
and `Quot.sound` in the checked toolchain. No custom axioms, `sorry`, or `admit`
are used. The broader prose and empirical agenda are not Lean-formalized.

## Current institutional milestone ledger

Dated extraction ledgers retain source attribution; this section owns current implementation status.

| ID | Classification | Evidence | Scope and outstanding obligation |
|---|---|---|---|
| INS-01 | proved, tested, implemented | lean4/Institution.lean and code/rust/tests/proof_obligations.rs | Reserve ambiguity and bit sufficiency under the declared synthetic domain |
| INS-02 | historical | historical: Python reference removed 2026-11-15 (`9b6570f`); no live implementation; archived source under `dag/derivations/publication_records/evidence/economics-v2-source-20261101/witnessed_decisions/` | Local roles, trusted caller inputs, independently retained history head required |
| INS-03 | proved, tested | transmission/revision non-promotion declarations; transfer tests | Protocol model, not verified Python refinement or universal completeness |
| INS-04 | tested | `replay_reserve_obligations --check`; `code/rust/src/bin/replay_reserve_obligations.rs`; `code/rust/tests/proof_obligations.rs` | The 11 cases are those of `dag/derivations/proof_knowledge_obligations/fixtures/cases.json` (checklist and executable: 2 of 2 supported, 1 of 1 refuted, 8 of 8 abstained, 0 of 9 unsupported; proof promotion 8 of 9), not the earlier Python set |
| ENG-02 | implemented, locally integrated, tested | native action_observation owner; cognitive caller tests | Integer costs and finite caps; AuthorityEffect None; no full-engine/deployment claim |
| SYN-01 | hypothesized | dated Genesis synthesis | Institutional completeness, consciousness, ontology remain open |
| COM-01 | normative | revised communication guidance | Honest optional participation; no empirical response-effect claim |
| ECO-02 | unresolved empirical claim | economics study protocol | Synthetic computational measurements cannot establish institutional welfare or incentives |
| ECO-03 | implemented, tested, measured locally | [controlled results](../experiments/economics.md), code/rust/src/economics_benchmark.rs | 2,178 trials; equal acquisition; separate clocks/bytes/counts; no empirical institutional superiority |
| INT-02 | implemented, tested, measured locally | [learned ranking results](../experiments/ranking.md), code/rust/src/bin/ranking_experiment.rs | Train-only linear fit, structurally disjoint held-out tasks, isolated numeric proposer, equal caps; mixed finite results, no general cognition claim |
| LEARN-01 | implemented, tested, measured locally | [longitudinal results](../experiments/longitudinal.md); code/rust/src/longitudinal.rs; code/rust/src/longitudinal/checker.rs | 360 synthetic episodes, 3,600 checked rounds; evidence retention grows fixed query capacity, latest-answer retention loses it; checklist matches ledger. Fixed world and supplied source/correspondence interventions; no general intelligence or empirical institutional claim |
| LEARN-02 | tested negative control | trusted_misreport condition; independent query/certificate checks and truth sidecar | Admitted false observations can yield internally checked wrong answers; integrity and conditional validity do not establish truth. Source-error discovery and authenticated admission remain open |
| CW-DAG-01 | defined; scoped catalogue inventory tested | [Gemini review and local DAG](../../atlas/archive/005_cognitive_warfare_and_optimization/README.md); bin `audit_cogwar` at `code/rust/src/bin/audit_cogwar/main.rs` | Lexical coverage, UID variants and prerequisite structure only; mechanisms, source-discovery experiment and domain pilots remain proposed. No universal cognition geometry, empirical efficacy, new native integration or authority claim |
