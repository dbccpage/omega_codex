# Executable institutional reasoning

Status, 2026-10-31: local synthetic reference and separately tested Anomalon action-set
path. This page is the run guide, the engine contract, the delivery record and the
pre-publication review. Decisions are in the
[development review](../../atlas/archive/004_institutional_knowledge_and_witnessed_difference/README.md#11-development-review-and-decisions-2026-10-31); claim status is in
the [claim ledger](claims.md); connections are in the [programme crosswalk](README.md#genesis-to-reality-dependency-crosswalk).

Project Anomalon, codename Bolin, IS the Omega Engine, the integrated executable
reasoning system. Reference research does not imply production integration.

## What runs

```powershell
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin finite_decisions_demo
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin replay_reserve_obligations -- --check
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository --record evidence/institution-run
```

Verification is read-only unless a **new** record directory is named; existing receipts
are never overwritten. Frozen archives preserve source bytes; link validation covers
active Markdown paths and heading anchors, not archive links or remote URLs.

The demo starts with 121 compatible states (101 true, 20 false), retains a checked
total theorem, requests evidence about B, resolves positive and negative branches,
checks each receipt independently, and applies a local simulated mandate.
Counts are not probabilities. A hash binds bytes, not a truthful source.

## Public reference interface

Dated note, 2026-11-16 (wo_008): this section is the removed Python reference. Those modules were removed on 2026-11-15 in commit `9b6570f`. The bullets below are unchanged historical text. They are not a live implementation.

- `reserve_request()`: declared model, predicate, scope, checker, proof packet and local policy.
- `evaluate(request)`: deterministic receipt with separate proof, support, obligation and authorization fields.
- `institution_checker.check(trusted_request, receipt)`: independently enumerates and validates the submitted result; never calls its producer.
- `Ledger(initial)`, `append(kind, data)`, `Ledger.replay(initial, events, trusted_head)`: versioned JSON event chain.
- `compare(left, right, correspondence)`: admitted partial mapping, conflicts and unmatched witnesses.
- `retrospective_breach(obligation, discovery)`: explicit historical applicability/capability check, not fact discovery.

Registered reserve predicates are `both_nonnegative` and `total_threshold`.
Registered observations are `total`, `b`, and `b_nonnegative`.
No arbitrary supplied code or theorem is executed. The Lean adapter compiles the
repository-owned declarations, records source/toolchain/axioms, rejects additional
packet premises, and treats unavailable execution as unevaluated.

The CLI accepts `evaluate REQUEST.json`, `check REQUEST.json RECEIPT.json`,
`init REQUEST.json`, `replay INITIAL.json EVENTS.json TRUSTED_HEAD`, and
`append INITIAL.json EVENTS.json TRUSTED_HEAD KIND DATA.json`. Results go to stdout;
callers save JSON explicitly. `compare LEFT_BUNDLE.json RIGHT_BUNDLE.json MAPPING.json`
accepts the bundles emitted by init/replay/append. Use a separately trusted genesis
and head when replaying untrusted histories.

## Institutional lifecycle

Observation, withdrawal, supersession, waiver and revision change the presentation
version. Revisions may change the model, claim, scope, verifier or policy.
An unsupported verifier remains in history but cannot yield a checked evaluation.
Testimony and interpretation are retained separately from evaluation and authorization.
Each non-authorization event invalidates the cached evaluation; a fresh receiving
evaluation is necessary before authorization. New local IDs need no global registry.

An explicit waiver changes an open obligation to waived without adding evidence.
Evidence from another scope is rejected, opens a scope obligation and cannot discharge
the current evidence requirement. Inconsistent evidence never yields vacuous support.
Proof acceptance alone never determines the evidence verdict. Conversely, independent
finite evidence may support a claim even when an unrelated proof packet is rejected.

Roles, source identity and policy are caller-supplied, not authenticated identity
management. No external action occurs. A complete replacement history could be rehashed
by an attacker: custody requires an independently retained trusted head.

## Formal and experimental evidence

[Institution.lean](../../lean4/Institution.lean) proves the two-state ambiguity, impossibility
of a total-only exact readout, Boolean-observation sufficiency under Domain, and narrow
protocol non-promotion properties: eight new conditional declarations alongside the
original two finite declarations. These are mathematical models of the contract;
no verified refinement from Python or Rust into Lean is claimed.

The frozen [11-case suite](../../dag/derivations/institutional_decisions/fixtures/institution_cases.json) precedes comparison scoring.
The competent interval checklist and executable evaluator both obtain 2/2 supported,
2/2 refuted and 7/7 correct abstention outcomes, with 0/9 unsupported acceptances.
The deliberately bad proof-promotion baseline has 8/9 unsupported acceptances.
This establishes no superiority over the checklist. The ledger adds reproducible
receipts, lifecycle handling and automated enforcement. Additional raw metrics record
obligation accuracy, authorization, integrity detection and deterministic replay; the
wrong-actor, waiver, revision and checker-timeout boundaries have direct tests.

Dated note, 2026-11-16 (wo_008): both suites are named here. The paragraph above is the earlier Python comparison on `dag/derivations/institutional_decisions/fixtures/institution_cases.json` (2/2 supported, 2/2 refuted, 7/7 abstention, 0/9 unsupported acceptances). The reserve suite is the 11 cases of `dag/derivations/proof_knowledge_obligations/fixtures/cases.json`: checklist and executable 2 of 2 supported, 1 of 1 refuted, 8 of 8 abstained, 0 of 9 unsupported; proof promotion 8 of 9. Those reserve counts are what `replay_reserve_obligations --check` and `code/rust/tests/proof_obligations.rs` pin. The earlier Python set is not that suite.

The first accounting study covered all 121 states under three workflows, each correct
in 121/121 cases. Runtime, verification time and retained JSON bytes were measured
locally; observation units and payer allocations are stipulated; shared Lean preparation
is reported separately. This is not institutional field evidence or an incentive result.
The earlier `witnessed_decisions.economics` remains historical; the current
[controlled economics study](../experiments/economics.md) (2,178 raw trials, all methods
726/726 correct, repair and receipts adding measured work) supersedes it.

## Native boundary

Anomalon's `omega_wdp::action_observation` owns the new version-2 action-set algorithm.
A focused Rust host compiles that exact source, avoiding a full engine dependency build.
The P4 `plan_actions` method and cognitive-operation `ActionObservationRequest` invoke
solve and then a separate native check process; missing or stale binaries refuse.
The focused host is anomalon `omega_engine/crates_rs/omega_wdp_action_host/` (it compiles the owner by `#[path]`). Woland's contact with this repository is the [binding page](woland_binding.md).

The native contract accepts 1–12 states, at most 10 deterministic instruments, positive
integer costs capped at 1,000,000,000, an observation budget, a bounded compute limit,
per-state permitted action sets, and a nonempty context map. Empty state input is
inconsistent, and zero instruments are valid. Complete Bellman rows witness optimality
within this finite model. The shared engine CheckReceipt and custody issuer are reused;
all native outputs retain AuthorityEffect None. Native check replies bind both request
and certificate digests; a loss need not be stalled.

Legacy pair/query and distinct-image contracts retain their existing behavior; their
previously unexposed adapter paths are not silently replaced by this integer-cost v2
path. Native v2 supports bounded integer-cost finite tables, not every proposed
[v1 field](#engine-contract-v1). General rational prices, future-operation preservation,
authenticated mandates, and full engine deployment remain separate obligations.

## Engine contract v1

Status: this research-to-Anomalon v1 contract remains a future design. The implemented
v2 integer-cost action-set slice ([native boundary](#native-boundary)) has local native
caller tests; it does not implement every v1 field.

### Ownership and versions

This repository owns the institutional research reference, its action-set
fixtures, and its institutional economics and intuition hypotheses.
Theory of Adaptive Reasoning owns WCGR research, including search, observation
selection, reachability and control. Anomalon owns the production implementation and
future adapter; it must integrate these capabilities into the engine itself. Omega
Codex owns foundational exposition. Existing WDP query-completion owners and pinned
implementations are cited, not reassigned or forked by this contract.

Wire identifier: `institution-witness-decision/v1`. The following types specify a
future adapter; they are not claimed to be a deployed or fully validated wire API.
Breaking semantics requires v2; a receipt binds the exact request, schema, reference
version and source commits. No private engine source is copied here.

```text
DecisionRequestV1 {
  request_id: string; schema: literal "institution-witness-decision/v1";
  task_query: {kind: "action" | "identity" | "query", query_table?: map<ModelId,Value>};
  presentation_context: {observer: ActorId, subject: ActorId, policy_ref: string,
                         access_ref: string, task_ref: string, instrumentation_ref: string,
                         history_ref: string, direction: string};
  model_assumptions: list<{id: string, statement: string, source_ref: string,
                           status: "stipulated" | "externally_witnessed"}>;
  model_catalog: map<ModelId, ModelDefinition>;
  witness_catalog: map<TestId, {outcomes: map<ModelId,Value>, cost: PositiveInteger,
                                cost_unit: string, preconditions: list<ConstraintRef>}>;
  constraint_provenance: list<{constraint: string, source_ref: string, scope: string}>;
  admissible_actions: map<ModelId, list<ActionId>>;
  authority_policy: {policy_ref: string, principal: ActorId, mandate_ref?: string};
  budget: {path_observation_units: NonnegativeInteger, compute_limit: ResourceLimit};
  trusted_observations: list<ObservationReceiptRef>;
}
DecisionReceiptV1 {
  request_digest: string; assumptions_digest: string; schema: string;
  status: "certified_actionable" | "unresolved_budget" | "impossible_witness_family";
  chosen_test?: TestId; proposed_action?: ActionId; policy_tree?: Tree;
  rejected_alternatives: list<{id: string, reason: string,
                               kind: "heuristic_rank" | "witness_exclusion", evidence_ref?: string}>;
  residual_uncertainty: {compatible_models: list<ModelId>, unresolved_queries: list<string>,
                         model_completeness: "assumed" | "not_established"};
  impossibility_certificate?: IndistinguishableConflict;
  cost: {observation: NonnegativeInteger, verification: NonnegativeInteger,
         precomputation: NonnegativeInteger, unit: string};
  authorization: {status: "pending" | "denied" | "authorized", policy_ref: string};
  replay_reference: {request_ref: string, fixture_digest: string, journal_ref: string,
                     checker_version: string, source_commit: string};
}
```

A heuristic rank cannot exclude a compatible model. Constraint-satisfying states,
reachable trajectories, representable configurations and compatible models need
distinct types in a WCGR adapter. An empty family means inconsistent evidence/model
admission, not vacuous authority. A receipt reports unresolved obligations instead of
using an empty intersection or absent field as permission.

### Actual research API and checking boundary

`core.solve(fixture, budget, target="action"|"identity") -> dict` creates a version-1
policy receipt. `checker.check(fixture, receipt, budget, target)` independently checks
its tree or impossibility certificate. `checker.replay(fixture, receipt, journal,
mandate, budget, target)` follows caller-supplied observations and gates the leaf action.
`demo` calls these functions and has been run. The future contract's general query
mode, rich context objects, compute limits and authenticated mandates are not implemented.

Local receipts carry the fixture digest, full assumption list, budget, target, replay
command, and either a full policy with exact residual models or an impossibility subset.
Alternative tree branches retain possible outcomes; the intuition harness records
rejected proposals separately. Observation provenance in the toy is the literal
`synthetic-oracle-v1`; it is not a cryptographic identity. The checker trusts the
separately supplied fixture/journal and checks plan validity, not acquisition truth,
model completeness, global optimality, or a real-world mandate. Mutation tests cover
assumptions, prices, residuals, actions, missing branches, and budget changes.

### Historical v1 integration status

The table describes the original v1 milestone; the [native boundary](#native-boundary)
records the implemented v2 slice. Each cell means exactly its stated scope. “Checked”
means separate code-path replay, not a second human review. Source presence is not
execution evidence.

| Capability | Specified | Implemented | Independently checked | Integrated into Anomalon | Callable | Validated |
|---|---|---|---|---|---|---|
| Finite reference action policy | Yes | Python v1 | Tree/certificate replay and adversarial tests | No | Local `solve/check/replay` | Synthetic fixtures only |
| Fiber and query statements | Yes | Prose + Lean | Lean 4.35.0, named axiom census | No | Lean check command | Conditional mathematics only |
| Existing WDP query-cost code | Upstream source | Source found at pins | Not rerun here | Existing placement found; new capability unverified | Named functions present; not executed here | No new validation |
| Institutional action-set adapter | This v1 design | No | No | No | No | No |
| WCGR reachability/control adapter | Boundary only | No | No | No | No | No |
| Empirical intuition/economics | Agenda | Toy comparison/accounting only | Synthetic regression checks | No | Local illustration only | No institutional/biological validation |

Before advancing integration cells: agree authoritative production owner and version;
implement the overlapping-action terminal predicate without collapsing it to pairwise
query conflicts; bind context, constraints, costs and trusted observations; authenticate
mandates; expose a real engine entry point; replay these fixtures plus noisy/misspecified
and task-change controls through that entry point; retain exact source SHAs and execution
receipts. Production admission must explicitly handle resource exhaustion and observation
outcomes outside the model family.

## Delivery record

Dated delivery reports are historical snapshots; the [pre-publication review](#pre-publication-review)
gives the current findings.

### Reference v1: `codex/witnessed-decisions`, 2026-10-31

**Inspection.** The local checkout began at `6bec5916a2db5b4380f99f3ec7b40d60de8f9338`
(large README index, seven unrelated untracked Markdown files, left unchanged and
unstaged). Refreshed remote main `f335e1e9360f3b586aea1c96c28ba25bb5a630f2` held only
README, LICENSE and ignore rules; the branch starts there. Old and requested repository
names resolve to GitHub repository ID 1439211145. No applicable AGENTS.md, site, Python
or Lean project, or build configuration existed; the installed Lean toolchain allowed a
dependency-free two-theorem file without Lake or downloaded libraries. The wiki was
inspected at `7aca625c3b03e7d29b9d731f58085060750bf803`. The manuscript stayed canonical
in the [research core](research_core.md) (then `docs/research.md`); wiki additions are
navigation only. The historical README index is preserved in Git.

**Historical checks.** The recorded run used the following commands:

```powershell
& 'C:\Users\a343o\anaconda3\python.exe' -m unittest discover -s dag/derivations/institutional_decisions -p 'test_*.py' -v
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin finite_decisions_demo
& 'C:\Users\a343o\anaconda3\python.exe' -m witnessed_decisions.intuition
lean +leanprover/lean4:v4.35.0 lean4/Finite.lean
```

Results and input hashes: [verification.json](../../dag/derivations/publication_records/evidence/verification.json),
[test log](../../dag/derivations/publication_records/evidence/python-tests.txt), [demo](../../dag/derivations/publication_records/evidence/demo.json),
[comparison](../../dag/derivations/publication_records/evidence/intuition.json), [Lean output](../../dag/derivations/publication_records/evidence/lean.txt).
All **11 tests passed**, including **585** fiber-policy cases and **144** exhaustive
two-state comparisons against an independent closed-form optimum; a separate fixture
(adaptive cost 2, fixed cost 3) prevents conflating the objectives. The policy checker
does not invoke the solver and certifies conditional feasibility and cost; optimality
rests on the recurrence proof, fixture lower bounds and the exhaustive comparison.
Both Lean declarations reported exactly `propext`, `Classical.choice` and `Quot.sound`.
The intuition output has 36 enumerated runs: under the shifted singleton-action task the
cached baseline makes one incorrect proposal in three models, while the checked cached
version returns two unresolved cases and one valid proposal within the same cap. Uniform
ordering covers both permutations (six cases per environment), so raw counts need their
denominators; these are illustrations, not statistical generalization. The local-link
check covered target paths, not remote availability or rendered anchors. No hosted CI,
Rust/Cargo build, upstream Lean replay, engine integration, field study, biological
replication or public deployment was run.

**Environment.** Sandbox network calls failed; authorized elevated GitHub CLI reads
succeeded. The Windows `py` launcher could not start its Store interpreter; Python 3.10.9
at the explicit Anaconda path ran. A non-elevated branch write was denied by the sandbox;
authorized elevated creation succeeded. None were test failures or caused source changes.
An unrelated untracked `research/2026-10-31_proof_obligations_and_witnessed_difference/`
directory appeared and was left unstaged; staging used explicit owned paths.

**Metadata.** All six requested writes (description and topics on three repositories)
were rejected with HTTP 403 `Resource not accessible by personal access token`: the
account reports admin permission but the credential lacks the endpoint capability.
Nothing changed. [Requested payload](../../dag/derivations/publication_records/evidence/metadata-requested.json) and
[before/after/error receipt](../../dag/derivations/publication_records/evidence/metadata-result.json) are retained;
The retired metadata script attempted the change set, skipping
matching fields. This is an authorization failure, not an approval-review rejection;
README prose is not an About update. The target repository remained private, wiki
enabled, Pages absent, homepage `www.anomalon.com`; the other two remained public with
null homepages; permissions, merge settings and feature flags were unchanged.

**Delivery.**

- Implementation commit `4ceb3a192099dc6a8d019481548c5c16c9f47e5f` on
  `codex/witnessed-decisions`, pushed. Every source hash in `dag/derivations/publication_records/evidence/verification.json`
  matched `git show HEAD:path` (zero mismatches); the report/navigation receipt is a later
  documentation-only commit.
- [Draft PR #3](https://github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence/pull/3)
  targets `main` at `f335e1e9360f3b586aea1c96c28ba25bb5a630f2`; open, not merged, no hosted CI asserted.
- Wiki research route pushed at `ebf455859457412fb8a6a685b5fb97f236e6768e` and read back; only Home, sidebar
  and the new page changed, pinning the implementation commit and labelling the draft.
  [Patch](../../dag/derivations/publication_records/evidence/wiki-navigation.patch) and [receipt](../../dag/derivations/publication_records/evidence/wiki-result.json) retained.
  The published wiki pages were emptied on 2026-11-15. The route those pages pointed at is
  [paper 004](../../atlas/archive/004_institutional_knowledge_and_witnessed_difference/README.md)
  and the [research core](research_core.md).

Operations used: `git fetch origin`, `git ls-tree`, `git ls-remote`,
`git switch -c codex/witnessed-decisions origin/main`, explicit-path `git add`,
`git diff --cached --check`, `git commit`, `git push -u origin codex/witnessed-decisions`;
for the wiki, a temporary clone, three committed paths, push to master and `git ls-remote`.
Authenticated `gh api` read metadata, pins and raw sources; the GitHub connector created
the PR. The retired metadata script issued only PATCH description and PUT topics with
read-before/after snapshots. A final custody check corrected a transcription typo in the
LEVIN-001 hash against unchanged original bytes; the wiki then pinned source revision
`6047c917d944e8df241fc2b4c11811dc12727747`.

### Institutional milestone, 2026-10-31

The reference implements finite evidence admission and support, independent receipt
checking, scoped obligations and waivers, local simulated mandates, an append-only
institutional event history, partial correspondence, and revision/transfer handling.
The CLI emits inspectable JSON.

Anomalon's native action-set owner, focused host, P4 adapter and cognitive caller:
local commit `1019096787938db15c5127876a8c075b0ba33768` on `codex/institution-action-sets`
(legacy contracts intact). Six active wiki chapters and Home: local commit
`1a183b5903528f9c1efc418117946a7034f836f4` on `codex/institution-guidance`. Neither was
pushed at delivery. The original dirty checkout was preserved; work used the isolated
`codex/institution-ledger` worktree from main `41a64cd58f30f178e75a56a58a1606f295df8b1c`.
Source variants and the original communication note were byte-preserved in the then `research/archive`;
the communication note is now in [paper 004 sources](../../atlas/archive/004_institutional_knowledge_and_witnessed_difference/sources/dating_message_optimization_8_levels.original.md)
and the superseded variants remain in Git history.

Verification at delivery:

- 28 reference Python tests, including exhaustive finite-policy regressions.
- Original two Lean declarations plus eight institutional declarations; no sorryAx or custom axioms.
- 4 focused native Rust tests.
- 22 focused engine Python tests: new real native-caller checks plus legacy P4/wave2 regressions.
- Active local Markdown path/anchor checks and changed wiki navigation.
- Staged native source hashes matched the final source-verification manifest.

A broader P4/wave1/wave2 run passed 22 of 23 tests; the bounded-routing test needs the
unbuilt `evaluate_wdp_functionals` executable. No full-engine build/CI or deployment is
claimed; the focused host compiles the canonical owner source rather than replacing it.
Reference outputs: `dag/derivations/publication_records/evidence/institution-20261031-final/` (preceding capture
`dag/derivations/publication_records/evidence/institution-20261031/`). Native outputs and a real caller receipt: Anomalon's
`omega_engine/crates_rs/omega_wdp/action_host/evidence/`, final normalized-source test
binding in `final/`, preceding capture retained.

Dated note, 2026-11-16 (wo_008): anomalon commit `d9e518657` removed `omega_wdp/action_host/evidence/`, `evidence/review/` and `final/`. The delivery sentences above are unchanged.

The next experiment then specified, since run as the [learned-ranking study](../experiments/ranking.md):
isolate a proposal process from the oracle, freeze training and held-out task families,
charge preparation, check every action independently, and compare against exact
enumeration, uniform ordering and a competent checklist, keeping the cached-order demo labeled.

## Pre-publication review

Reviewed reference commit b615610e5fe7cd1b25eb78eae1bc4196b4ed9441,
Anomalon commit 1019096787938db15c5127876a8c075b0ba33768, and wiki
commit 1a183b5903528f9c1efc418117946a7034f836f4 (2026-10-31).

| Finding | Reproduction and correction |
|---|---|
| Receipt replay could accept a proof-checker outage | A forged supported receipt with a matching not_evaluated proof result was accepted. Replay now rejects unavailable proof evaluation, including ledger admission. |
| Python equality admitted numeric type substitutions | Boolean/float witness coordinates compared equal to integer states; Boolean sequence numbers could match integer event indices. Witnesses now require exact integer types and event replay compares canonical digests. |
| Malformed nested records could crash replay | A list in counts reached .values(). Receipt and request record shapes now fail closed; malformed inputs produce diagnostic outcomes. |
| Missing historical fields could establish a breach | Missing role, snapshot and time compared as None == None. Complete string correspondence and nonnegative integer event ticks are now required. |
| Produced receipts aliased caller data | Mutating request scope/state after evaluation could mutate the receipt. The producer now returns an independent snapshot. |
| Native loss metadata overstated stalling | No winning policy does not imply no refining observation. The native checker reports whether a strictly refining initial observation exists. |
| Native protocol/caller failures escaped typed refusals | Non-object replies, malformed action payloads and an invalid legacy refusal enum could raise exceptions. They now return typed refusals; duplicate/nonfinite replies and duplicate nested native request keys are rejected. |
| Native acceptance lacked explicit response binding | Check replies now carry exact request and certificate digests, validated before the engine CheckReceipt is constructed. |
| Wiki navigation contradicted revised teaching | Home and sidebar still promoted withdrawn geometry, ratio and personal-case claims. Active navigation now reflects the revised chapters; catalogues are labeled historical. |

The source-manifest check also detects newly added source files instead of checking
only the previously recorded names. Historical receipts and source archives were
retained unchanged.

**Validation.** The reviewed reference passes 33 Python tests, both original Lean
declarations and eight institutional declarations, the 11-case comparison, the
121-state accounting study, and active Markdown links/anchors; receipts are under
`dag/derivations/publication_records/evidence/review-20261031/`. The reviewed native slice passes 6 Rust tests and 27 Python
caller/legacy tests; receipts are in Anomalon's
`omega_engine/crates_rs/omega_wdp/action_host/evidence/review/`. The focused host uses
the same owner source exported by omega_wdp; this is not a full-workspace build or
hosted-CI result.

Dated note, 2026-11-16 (wo_008): anomalon commit `d9e518657` removed `omega_wdp/action_host/evidence/`, `evidence/review/` and `final/`. The validation paragraph above is unchanged.

**Publication.** The user authorized two separate PRs and publication of the corrected
wiki. Reference and native branches target their existing main branches; the wiki
publishes by fast-forward to its existing master. PR opening does not merge either code branch.

## Remaining obligations

- The separate wave1 routing test still requires the unrelated evaluate_wdp_functionals executable; no full-engine pass is claimed.
- Roles, policy, observation sources and correspondence are trusted local configuration (see [lifecycle](#institutional-lifecycle)).
- The native integration covers action-set planning/checking, not deployment of the complete institutional ledger.
- Compute admission units count subset/instrument slots; they are not a CPU-time upper bound. A separate process timeout bounds native execution.
- Synthetic runtime/storage measurements do not establish institutional or biological effects; verdict accuracy and Lean-refinement limits are stated under [formal and experimental evidence](#formal-and-experimental-evidence).
- Historical corpus catalogues have not undergone a fresh claim-by-claim scientific or source-availability audit.
- Real institutions need measured costs, reliable observations, justified model admission, correspondence, authenticated mandates, appeal policies and external validation. The v1 intuition comparison uses cached orders and stipulated cost units, not learned biological inference. Expected-cost objectives need distributions; equilibrium claims need games. Noise, changing contexts, model enlargement, production adapters and independent external review remain future work. Neither terminology nor this finite implementation establishes novelty.
- Learning, biology, consciousness, quantum ontology and the upstream Genesis-to-WDP bridge retain their separately stated obligations.
