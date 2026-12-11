# Woland → Aleph: a small swarm that learns from verified work

**Design date:** 11 December 2026. **Inspected repository:** `dbccpage/omega_codex` at `1f954edb02650b6f3dc7de635d4c55ef083ed291`. **Status:** implementation design and validated starter artifacts; the live swarm and proof gate described here have not been implemented or run by this packet.

## 1. The first product

Build a narrow live Aleph campaign inside the maintained Woland implementation. Gemini Hydrogen on LOW proposes and maintains the goal frontier. Ordinary code schedules attempts, accounts for quotas, retrieves premises, invokes workers, runs Lean, and stores evidence. Astra, Gemini Neo, and Carbon review integrated milestone outputs. Fugu Max and Ultra are optional specialists through the existing Sakana subscription, independent of OpenRouter.

The first visible result is a connected, checked Aleph extension, accompanied by reusable proof experience. Full-corpus embedding, a new theorem kernel, a 22-model debate, and completion of every Moscow estate are not prerequisites.

The first learning claim is operational and measurable: after retaining verified experiences, the system solves a frozen unseen set with fewer model requests or a higher verified solve rate under the same budget. Hosted model weights need not change for the overall solver to improve. Weight training is a separate later project with separate compute and evaluation requirements.

### Fixed role assignment

| Role | Owner | Work |
|---|---|---|
| Campaign planner | Gemini Hydrogen, explicit LOW | Select useful goals, propose decomposition, interpret accumulated failures, prepare milestone packets |
| Runtime supervisor | Deterministic Rust code | Readiness, leases, quotas, timeouts, process isolation, receipts, integration state |
| Local prover | Available native Lean tactics | Bounded tactic search before spending a model request |
| Proof workers | Selected OpenRouter, NVIDIA direct, Cohere, Groq routes | One small frozen obligation and relevant premises per request |
| Optional specialist | Fugu Max/Ultra via Sakana | Selected hard decomposition or repair tasks when subscription quota is available |
| Final reviewers | Astra, Gemini Neo, Carbon | Mathematical relevance, assumptions, finite scope, architecture, and integrated results |
| Proof authority | Pinned Lean kernel and verifier contract | Check proof validity for the actual requested declaration and environment |

Hydrogen remains the orchestrator. Its planning calls occur at useful events—new frontier, repeated structural failure, interface revision, or milestone completion. A database poll or successful leaf proof does not require another planner call. The runtime can continue an approved frontier while the planner is idle.

## 2. What already exists

[PR #1234](https://github.com/dbccpage/omega_codex/pull/1234) is merged. It consolidates callable v001–v012 contracts into `src/rust/omega_engine/woland_v013`, one library and CLI with compatibility profiles. The PR reports 64 tests and 52 parity fixtures; those reported runs were not rerun for this design. Its compiler-present Lean parity remained unverified.

| Current owner under `woland_v013/src` | Useful implementation | Extension needed |
|---|---|---|
| `canon.rs`, `validate.rs` | Canonical hashes and strict wire validation | Goal, environment, and proof-specific contracts |
| `catalog.rs`, `catalog_cmd.rs` | Stage metadata with prerequisites | Dependency-ready execution and scheduling |
| `genome.rs` | Content IDs, locked event storage, replay, atomic writes | Task leases, general cycle rejection, verified experience relations |
| `lean.rs`, `lean/compiler.rs` | One snippet's compiler exit record | Aleph imports, trusted target, actual theorem audit, bounded execution |
| `budget.rs` | Refused/unknown/settled distinction | Durable request and token accounting; real usage settlement |
| `receipt.rs` | Canonical historical receipt | New versioned live-call and proof receipts |
| `mine.rs`, `screen.rs` | Pattern grouping and negative-control screening | Evidence-bound tactic/premise mining and transfer evaluation |
| `roster.rs`, `templates.rs` | Validated role/template descriptions | Actual provider bindings and prompt rendering |

The current `lean` command only allows a single explicit `import Init`. It returns a successful command envelope when a compiler exit was recorded, including a nonzero exit. It does not establish theorem acceptance. The legacy success helper also hardcodes `model_called:false`; the budget and receipt formats accept only zero integer spend. These meanings are deliberate compatibility contracts. Introduce new commands and schema versions rather than silently changing their interpretation.

The older `code/rust/anomalon/omega_engine/crates_rs/omega_woland/src/kernel_observation.rs` already records useful source/harness/toolchain/process bindings. Its hardcoded mathematical target and documented missing kernel census make it a donor, not an already integrated general verifier. Preserve provenance and inspect licenses before copying implementations across crate boundaries.

The current roadmap assigns related obligations to v015 (sealed intake), v017 (durable budget), v018 (bound handoff), v019 (evidence replay), and v022 (mining). Pull a narrow campaign through those obligations. A real end-to-end pilot need not wait for unrelated OP-18 or full-estate integration.

## 3. Minimal architecture

```mermaid
flowchart TD
    H["Hydrogen LOW"] --> Q["Goal DAG and leases"]
    Q --> R["Premise retrieval"]
    R --> T["Bounded local tactics"]
    T --> W["Eligible model worker"]
    T --> V["Frozen proof verifier"]
    W --> V
    V --> E["Verified experience"]
    V --> F["Classified failure"]
    F --> Q
    E --> Q
    E --> M["Candidate tactic or policy"]
    M --> X["Held-out replay"]
    X --> R
    E --> I["Integrated milestone"]
    I --> A["Astra, Neo, Carbon"]
```

The tactic-to-worker edge is used only when local search remains unsolved. A failed proof is retained as a classified attempt, not as a mathematical refutation. Model responses are candidates; the verifier creates acceptance evidence.

### One local coordinator, a small worker pool

Start on one machine with SQLite and a content-addressed artifact directory. Use two proof-worker slots and at most two concurrent Lean checks as initial local caps; benchmark memory and compile contention before increasing them. These are starting policies, not claims about available hardware or provider entitlements.

Use one coordinator as the writer of accepted state. SQLite transactions handle claims; workers return artifacts. PostgreSQL can replace the queue store if the system later spans hosts. `SKIP LOCKED` is a PostgreSQL technique, not a reason to make a database service or pgvector an MVP dependency.

Proof-only workers need isolated generated modules against a pinned read-only environment. They do not each need a full writable copy of 170,000 sources. Reserve worktrees for module construction, migration, and integration tasks. A worktree separates edits; process isolation and resource limits provide the execution boundary.

### Suggested additive owner

Extend the current maintained crate with a module such as:

```text
src/rust/omega_engine/woland_v013/src/aleph/
  contract.rs       goal and receipt schemas
  queue.rs          transactional store, readiness, fencing
  supervisor.rs     finite campaign steps
  verifier.rs       trusted Lean harness and audit
  retrieval.rs      source/declaration/experience lookup
  providers.rs      narrow provider port and route policies
  learning.rs       candidate memory and measured promotion
```

These paths are proposed, not present commands or completed implementations. Keep provider-specific byte transport in a thin adapter or existing compatible host boundary. Do not import the entire historical Moscow graph just to make one proof request.

## 4. Goal and evidence contracts

A goal has a stable logical identity and immutable revisions. Each revision binds its target, mathematical profile, environment, and permitted changes. A changed theorem or definition interface creates a new revision with a recorded reason.

Future nodes can remain planning blueprints until their prerequisite interfaces exist. Once those interfaces are accepted, materialize each runnable challenge from the immutable base plus identified accepted prerequisite artifacts, elaborate it, and freeze its environment and target. Later interface changes produce new revisions rather than mutating the running task.

Separate four relations:

1. **Dependency:** a checked prerequisite required by the selected proof strategy.
2. **Decomposition proposal:** a possible way to reduce a goal.
3. **Attempt:** one local or model-guided effort on a fixed revision.
4. **Experience:** data tied to actual attempts and verifier receipts.

`goal.parent` alone cannot represent shared lemmas. Use a many-to-many prerequisite table. Initially keep one selected decomposition per goal, with AND dependencies. Alternatives remain proposals or attempts. Require a checked composition lemma `Q₁ → … → Qₙ → P` before treating the children as a sufficient decomposition of P. Completing children without the composition theorem does not close the parent.

Claim tasks atomically. Every claim increments a lease epoch. Completion must compare the epoch and owner before changing goal state. A late worker may preserve a useful candidate artifact but cannot overwrite a newer attempt. Revalidate a late proof through a fresh claim before accepting it.

The supplied `queue.sql` and `QUEUE_NOTES.md` are the database starter. They do not establish proof validity: the trusted supervisor owns verifier invocation and acceptance transactions.

### Freeze the mathematics, not just the text

The verifier binds the repository commit, package, toolchain, lockfiles, trusted target bytes, elaborated target expression, universe/binder information, resolved constants, relevant definition closure, and trust policy. The unchanged string `theorem t : Good` does not preserve a problem if `Good` was redefined.

For a leaf proof, send a trusted statement and accept only a proof expression. For construction work, provide the required interface and specification; check a value together with proofs of its required properties. For refutation, require the exact negation or a typed counterexample certificate. Review praise cannot discharge these obligations.

The new receipt separates actual execution, local proof success, selected integration success, and operational authorization. A signature authenticates the receipt producer; it does not replace Lean verification. The existing Woland four-way distinction remains useful here.

## 5. The proof gate

The pinned Lean kernel judges proof validity. A trusted challenge fixes the requested mathematics. Deterministic policies judge imports, axioms, paths, quotas, and execution. The final reviewers assess whether the accepted work advances the intended program.

For native Aleph acceptance require:

- Exact target/environment binding and a required declaration that actually exists.
- Completed successful compilation and a matching-toolchain kernel recheck.
- A transitive axiom census, rejecting `sorryAx`, new unapproved axioms, and evaluator-trust shortcuts under the selected policy.
- A transitive import census excluding Mathlib from the native closure.
- Required finite positive and negative controls.
- A build of the affected native integration target, separately reported from local success.

Do not accept a worker's own `#print axioms` transcript as an authenticated census. The host controls the audit and captures its output. Do not rely on a substring scan for `native_decide`; inspect proof dependencies and permitted elaboration settings. An axiom allowlist does not establish “no containers”: an ambient infinite carrier can be introduced without a new axiom. Finite interfaces and mathematical meaning need their own checks.

Run untrusted elaboration without network, provider secrets, or write access to the trusted baseline. Bound time, memory, output, and Lean heartbeats; kill the process tree on timeout. A worker never supplies a shell command. Keep provider calls outside the proof execution process.

Start with capability probes for the actual native environment: `rfl`, constructors, cases/induction, `simp`, `omega`, `decide`, and other already available tactics. Do not add Aesop, Mathlib, or an unavailable search tactic merely to follow a generic ladder.

The official proof-validation guidance includes challenge/solution comparison of transitively used definitions. Use the compatible tooling for the pinned package. `lean4export` now reports integration into Lean core from 4.35.0, while the reviewed Aleph and Math packages use 4.33.0 and 4.34.1. Indexing must respect these versions; a newer exporter is not automatically compatible with old build artifacts.

## 6. Route by measured usefulness and independent quota pools

The provided `provider_routes.json` preserves the user's models and roles. It is a proposed manifest, not a currently supported v013 configuration. All routes begin unconfigured; the runtime enables a route after its real binding, credentials, quota, and applicable budget are known. Credentials stay in the deployment environment and never enter goal packets, logs, or model memory.

| Provider | Verified public fact | Scheduling consequence |
|---|---|---|
| OpenRouter | Free variants share 20 RPM; 50/day or 1,000/day after the qualifying all-time credit purchase. Current docs include a fee tolerance near the nominal $10 threshold. | One shared free pool; read `/api/v1/key` for actual daily counters. Rotating models does not reset that allowance. |
| NVIDIA direct | Developer Program exposes free prototyping endpoints. A universal numeric current quota was not verified. | Independent pool; begin with one in-flight request as local policy, adapt to account evidence and 429 responses. |
| Cohere | Trial access has 1,000 calls/month and model-specific request limits. | Preserve a monthly pool as well as per-model limits. Use selected tasks rather than consuming it through indiscriminate retries. |
| Groq | Organization/model request and token ceilings; actual account limits can differ from the public table. | Reserve both requests and tokens. A large prompt can exhaust TPM before RPM becomes relevant. |
| Sakana | API subscription includes Fugu Max and Ultra; it is separate from OpenRouter. | Subscription-only optional route, paid overage disabled, account reset/remaining quota supplied when known. |
| Gemini | Hydrogen supports explicit LOW; unsupported thinking-budget settings are rejected. | Use the actual Google/harness adapter with LOW. Account for orchestration separately from free workers. |

Do not silently replace Astra, Gemini Neo, or Carbon with inferred API model IDs. Keep their existing invocation bindings configurable and use them only for final review packets. If their existing interface is an agent harness or manual handoff, deliver the same packet there.

The direct NVIDIA Super route needs `nvidia/nemotron-3.5-super-vl-120b-a12b`; it is not obtained simply by removing `:free` from the OpenRouter name. Every route records requested and returned model identity and rechecks catalog availability before activation.

The optional OpenRouter deposit is an external account action, not an allowance to spend the balance through paid fallback. Start worker routing with paid fallback disabled. Fugu can remain quota-paused while all other work proceeds. No assumed Sunday reset enters the scheduler.

### Selection and retry policy

Use a two-dimensional decision: mathematical strategy and provider availability. Begin with bounded local tactics, retrieval-assisted cheap proof attempts, then a changed strategy or decomposition. Route to a specialist when measured results justify it and its quota is available. Do not make every difficult goal wait for one model.

A practical cold-start policy is:

- Activate two independent provider routes first; retain others as eligible fallback/specialist candidates after their own canaries.
- Limit a leaf to three mathematical model attempts before Hydrogen sees a concise failure packet. Retry with a materially changed premise bundle, strategy, or model.
- Give a small exploration share to alternate routes after initial calibration; update success estimates by task family rather than advertising an unmeasured “best prover.”
- Rank ready goals by usefulness to the selected campaign, prerequisites they unblock, estimated success, and scarce request/token/verification capacity. Avoid optimizing raw theorem count.
- Expand concurrency only when actual model and Lean throughput show that the extra work helps.

As an initial local experiment, use a maximum of 100 model requests across the pilot, subject to every provider's smaller actual cap, and no more than 20 of those from Cohere. Reserve separate caps for Hydrogen and final reviews. These are adjustable local budgets, not provider entitlements or expected solve counts.

Distinguish transport outcomes. A 401 pauses authentication; a 403 is classified using the provider's authorization and budget metadata, then pauses the affected binding or budget pool. A 402 pauses the spending pool; a 429 honors reset/backoff; a missing model refreshes that route; a timeout after dispatch becomes outcome-unknown until reconciled. Such failures do not prove the goal false and should not consume the mathematical failure counter. They may still consume provider request/token allowance and always consume a separately bounded transport retry budget.

Maintain a durable call intent before send. Reserve all applicable pools atomically. Use request IDs and idempotency only where the provider supports them. A lost response does not justify an automatic refund or unlimited resend. Fugu's total usage may already include internal orchestration; preserve raw telemetry and avoid adding the same tokens twice.

## 7. Retrieval before full-corpus embedding

The Math README documents a real intake around 189,000 Lean sources. There is no evidence for assuming most of the user's corpus consists of `.lake` or worktree accidents. Inventory the selected Git-tracked source roots and owning packages, then label exact copies, generated artifacts, and currently unbuildable closures separately.

A tracked-file census can begin with `git ls-files -z -- '*.lean'`, scoped to declared roots and processed with a NUL-aware program. An unscoped filesystem walk counts extra worktrees and caches. Hashing identical source bytes creates a deduplication index; it does not authorize deletion or collapse semantically distinct declarations.

Keep declaration occurrences separate from normalized clusters. An occurrence retains source commit, path, declaration name, package, toolchain, imports, license, and proof provenance. Identical theorem types can still have different proofs, dependencies, and names. A structural normalization hash is a retrieval feature, not the theorem's sole acceptance identity.

Use this retrieval order:

1. Exact names, aliases, and repository text search.
2. Identifier tokens and type-head/constant features.
3. Import and dependency neighbors.
4. Verified experiences for the same target family.
5. Small candidate reranking.
6. Optional embeddings when measured misses justify them.

Store a few relevant statements and proof patterns in each request, typically a bounded packet of several thousand tokens. The route caps in the manifest are starting limits, not promises that every task fits. If the goal needs more context, reframe it, select another route, or explicitly budget a larger packet.

Start with Aleph and the donor closures required by the current campaign. Extract the rest in the background, with version-matched tooling. Do not stop mathematical progress until every source elaborates. Do not fix `halfvec(1024)` before choosing an embedding model and measuring a benefit; SQLite lexical search and dependency features suffice to start.

Keep native and external environments separate. A Mathlib theorem can supply an idea or an external comparison; its proof is not admitted into the no-Mathlib native closure merely because a worker found it useful.

## 8. What the machine learns

Every accepted attempt supplies the actual proof, useful premises, target features, tactic trace where available, resource use, and relevant failure history. Candidate experience can change four things:

- **Retrieval:** which premises or examples are useful for a goal shape.
- **Local tactics:** which short proof skeletons solve a family with checked side conditions.
- **Routing:** which provider/model succeeds on which type of obligation at what quota and latency cost.
- **Curriculum:** which reusable lemma would remove a repeated obstruction across several goals.

Learning candidates remain separate from promoted policy. A mined pattern must identify the receipts that support it, be replayable, and survive negative controls. A generalized lemma becomes an ordinary new Lean goal. A tactic script may fail safely on a new goal; it may never weaken the verifier or rewrite the task to declare success.

At first, simple frequency tables, premise rankings, and checked proof templates are enough. Introduce bandit routing or learned rankers only after the logs contain enough evidence. No persistent model debate is required to maintain counters.

### Measure transfer

Separate calibration, new research, and held-out evaluation:

- Calibration replays known lemmas to test the pipeline.
- New-work goals are obligations the current native library has not already discharged.
- Holdouts test whether retained experience helps on unseen task families.

Holdouts must not import the target as an already available theorem or retrieve its original proof under an alias. Split by source/dependency family where possible. Repeatedly tuning on the same holdout turns it into training data; maintain a separate final evaluation set as the program grows.

Compare baseline and learned policies on the same frozen goals, environment, request/token limits, and verification resources. Report solved goals, useful downstream reuse, LLM calls avoided, attempts per solution, verification CPU time, regressions, and uncertainty from stochastic provider responses. Include exact replay artifacts. A single lucky run or a rising generated-file count is insufficient evidence of improvement.

## 9. Aleph can consume Woland in stages

Make the runtime itself a later subject of finite formalization:

1. Specify finite goal states, dependency graphs, lease ownership, budget reservations, and receipt binding.
2. Prove acyclicity preservation, stale-worker exclusion, prerequisite readiness, and bounded accounting invariants under the stated failure model.
3. Generate exhaustive small traces and counterexamples from the Lean model.
4. Compare those traces with the Rust implementation and state exactly which correspondence is tested or proved.
5. Replace selected runtime pieces with checked or extracted implementations when the refinement obligations are discharged.

The general mathematics stays in Aleph's dotted reading-address structure. The reserved `Aleph/Woland` area is appropriate for the eventual formal model of the swarm itself, subject to the repository's current conventions. Do not move unrelated mathematics there.

Self-amendment is a candidate patch to retrieval, scheduler, tactics, normalizer, or runtime. The current verifier and acceptance suite evaluate it. The candidate cannot alter its own test targets, trusted policy, or score during the trial. A new checker runs alongside the current one before any promotion; equality on finite tests alone does not prove complete checker equivalence.

For QM, relativity, and computation, start connected donor campaigns after the proof loop works. Preserve each source statement, extract the finite/native core, prove the comparison it supports, and keep continuum or Mathlib semantics in external bridges. A finite model of a physical theory does not establish the full physical theory without its comparison and interpretation obligations.

## 10. Five implementation slices

| Slice | Deliverable | Acceptance |
|---|---|---|
| 1. One real proof | Frozen challenge, bounded Aleph runner, declaration/axiom/import audit, receipt | Accept one valid native proof; reject changed definitions, forbidden axioms, fake success, and stale evidence |
| 2. One real campaign | SQLite DAG, immutable revisions, atomic claims, fencing, artifact store | Diamond dependency reuse; cycle refusal; concurrent claim and crash-recovery controls |
| 3. Live cheap workers | Hydrogen planning adapter, two independent worker routes, shared quota accounting | A real configured canary per route and one accepted model-produced proof; limits and paid fallback enforced |
| 4. Experience reuse | Premise/tactic memory, error taxonomy, routing metrics | Fixed-budget replay comparing baseline and updated policy on unseen goals |
| 5. Integrated growth | Complete the finite-diagram campaign and final review packet | All selected obligations checked together, source/axiom/import evidence, reviewer findings resolved or explicitly open |

These are deliverable gates, not calendar promises. Build Slice 1 and the queue in parallel where their contracts are fixed. Source indexing can run throughout. Fugu availability and full-corpus normalization do not block any slice.

The first connected campaign is specified in `WORKER_CONTRACT_AND_FIRST_CAMPAIGN.md`: the finite inverse-system extension developed in the preceding Aleph prompts. Reinventory current source before assigning work so existing results count as reuse rather than new discovery.

## 11. Review packet and success criterion

Send Astra, Neo, and Carbon the same integrated packet with different review focuses: theorem/assumption quality, adversarial counterexamples and missing cases, and implementation/replay integrity. These are review assignments; no unsupported claim about each model's superiority is implied. Preserve independent findings before synthesis.

The packet contains exact theorem statements, changed definitions, finite positive and negative examples, source and environment pins, actual verifier receipts, integration results, usage by provider pool, learning evaluation, and unresolved goals. A reviewer can require a corrected contract or stronger theorem; it cannot override kernel rejection.

The first success is a new connected Aleph result produced through real worker calls, independently checked and integrated, with useful experience available to the next campaign. The first learning success is a measured improvement on a frozen unseen set. The eventual scientific ambition remains a research trajectory supported by those receipts.

## Source register

Repository sources below were inspected at `1f954edb02650b6f3dc7de635d4c55ef083ed291`; use that immutable pin when replaying this review.

- [PR #1234](https://github.com/dbccpage/omega_codex/pull/1234).
- [Maintained v013 source](https://github.com/dbccpage/omega_codex/tree/1f954edb02650b6f3dc7de635d4c55ef083ed291/src/rust/omega_engine/woland_v013).
- [Lean exit recorder](https://github.com/dbccpage/omega_codex/blob/1f954edb02650b6f3dc7de635d4c55ef083ed291/src/rust/omega_engine/woland_v013/src/lean.rs) and [compiler adapter](https://github.com/dbccpage/omega_codex/blob/1f954edb02650b6f3dc7de635d4c55ef083ed291/src/rust/omega_engine/woland_v013/src/lean/compiler.rs).
- [Historical kernel observation adapter](https://github.com/dbccpage/omega_codex/blob/1f954edb02650b6f3dc7de635d4c55ef083ed291/code/rust/anomalon/omega_engine/crates_rs/omega_woland/src/kernel_observation.rs).
- [v013–v025 roadmap](https://github.com/dbccpage/omega_codex/blob/1f954edb02650b6f3dc7de635d4c55ef083ed291/experiments/anomalon/omega_engine_moscow/woland_v0001/documentation/07_roadmap_v013_v025.md).
- [Math intake and build scope](https://github.com/dbccpage/omega_codex/blob/1f954edb02650b6f3dc7de635d4c55ef083ed291/fm/lean/Math/README.md).
- [OpenRouter limits](https://openrouter.ai/docs/api_reference/limits).
- [NVIDIA NIM access](https://docs.api.nvidia.com/nim/docs/product).
- [Cohere limits](https://docs.cohere.com/v2/docs/rate-limits).
- [Groq limits](https://console.groq.com/docs/rate-limits).
- [Sakana pricing and subscription](https://console.sakana.ai/pricing).
- [Hydrogen parameters](https://docs.cloud.google.com/gemini/platform/models/gemini/4-hydrogen).
- [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and [lean4export](https://github.com/leanprover/lean4export).
