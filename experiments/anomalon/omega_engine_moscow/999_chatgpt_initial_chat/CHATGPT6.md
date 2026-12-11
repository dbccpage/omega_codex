**Build the first working swarm inside the maintained Woland v013, with Hydrogen on LOW directing a goal DAG, independent cheap proof workers, and a learning loop driven by verified results.** The immediate objective should be one connected Aleph extension that the system can construct, check, integrate, and learn from.

I’ve turned that into a concrete design, an implementation prompt, and a tested queue starter:

- **WOLAND_ALEPH_SWARM_DESIGN.md[WOLAND_ALEPH_SWARM_DESIGN.md](sandbox:/workspace/scratch/1115ed4d6173/WOLAND_ALEPH_SWARM_DESIGN.md)** — architecture, provider strategy, proof gate, learning loop, and implementation sequence.
- **WOLAND_ALEPH_SWARM_BUILD_PROMPT.md[WOLAND_ALEPH_SWARM_BUILD_PROMPT.md](sandbox:/workspace/scratch/1115ed4d6173/WOLAND_ALEPH_SWARM_BUILD_PROMPT.md)** — the prompt to hand to the agent implementing this in your repository.
- **WOLAND_ALEPH_SWARM_DESIGN_PACK.zip[WOLAND_ALEPH_SWARM_DESIGN_PACK.zip](sandbox:/workspace/scratch/1115ed4d6173/WOLAND_ALEPH_SWARM_DESIGN_PACK.zip)** — both documents, the worker contract, first mathematical campaign, provider configuration, SQLite schema, transaction notes, eight passing tests, and validation receipts.

The queue starter is executable and tested. **The new Rust supervisor, provider integration, and Aleph proof gate are specified in the handoff; they have not been implemented or run by this packet.**

## 1. Start from the Woland implementation you already have

[PR #1234](https://github.com/dbccpage/omega_codex/pull/1234) is merged. At the repository revision I inspected, `1f954edb02650b6f3dc7de635d4c55ef083ed291`, the maintained implementation is:

[`src/rust/omega_engine/woland_v013`](https://github.com/dbccpage/omega_codex/tree/1f954edb02650b6f3dc7de635d4c55ef083ed291/src/rust/omega_engine/woland_v013)

There is useful machinery here already: canonical serialization and hashes, validation, stage prerequisites, receipt conventions, event storage and replay, budgets with distinct refused/unknown/settled outcomes, and preliminary mining and screening. The Moscow documents also supply a substantial contract history. The task is to connect a narrow selection of those parts into a working Aleph campaign.

The audit found four gaps that determine the first implementation slice:

| Existing component | What it currently establishes | What the live Aleph swarm needs |
|---|---|---|
| Lean command | Records the compiler’s exit for a restricted snippet | Verifies the requested Aleph declaration in its actual environment |
| Stage catalog and roster | Describes stages, prerequisites, roles, and modes | Claims ready work and runs it |
| Historical budgets and receipts | Handles the existing zero-cost compatibility contracts | Records actual calls, usage, reservations, and uncertain outcomes |
| Mining | Groups supplied traces and supplied success indicators | Learns from attempts bound to genuine verification receipts |

The most consequential detail is the current Lean command. It permits only a single explicit `import Init`. Its command envelope can say `ok: true` while the recorded compiler exit is nonzero. That makes sense for a command whose job is to **record an exit**, but that envelope cannot serve as the swarm’s “theorem accepted” signal. The source and its test explicitly preserve this distinction. [Current Lean command](https://github.com/dbccpage/omega_codex/blob/1f954edb02650b6f3dc7de635d4c55ef083ed291/src/rust/omega_engine/woland_v013/src/lean.rs)

Consequently, the implementation prompt calls for an **additive, versioned Aleph campaign API**. Keep the historical contracts intact and give live proof acceptance its own meaning.

There is also useful earlier verification work in [`kernel_observation.rs`](https://github.com/dbccpage/omega_codex/blob/1f954edb02650b6f3dc7de635d4c55ef083ed291/code/rust/anomalon/omega_engine/crates_rs/omega_woland/src/kernel_observation.rs): it binds source, harness, target, toolchain, process arguments, and outputs. It needs adaptation because its mathematical target is hardcoded and some verification work is explicitly unfinished. It is a strong donor for the new gate.

## 2. Give models mathematical work; let ordinary code run the machinery

Your model allocation is sensible. I preserved it exactly.

| Role | Owner | Responsibility |
|---|---|---|
| Orchestrator | **Gemini Hydrogen, LOW** | Select useful goals, propose decompositions, interpret repeated failures, prepare integrated milestones |
| Supervisor | **Deterministic Rust** | Queue readiness, leases, quotas, timeouts, verification, receipts, integration |
| Local proof search | **Available native Lean tactics** | Attempt bounded strategies before a model request |
| Proof workers | **OpenRouter, NVIDIA direct, Cohere, Groq** | Solve one small obligation using a bounded premise packet |
| Optional specialists | **Fugu Max/Ultra through Sakana** | Selected difficult decompositions or repairs when subscription quota permits |
| Final reviewers | **Astra, Gemini Neo, Carbon** | Review the integrated mathematics, assumptions, architecture, and remaining gaps |
| Mathematical proof authority | **Pinned Lean kernel** | Check the actual proof of the actual requested declaration |

Hydrogen should intervene when something needs judgment:

- A new campaign frontier becomes available.
- Several attempts reveal a structural problem.
- A definition or decomposition needs revision.
- A useful milestone is ready for review.

It does not need a call for every queue poll, successful leaf, or rate-limit response. The supervisor can continue executing the approved frontier while Hydrogen is idle.

That distinction saves calls and makes behavior reproducible.

```mermaid
flowchart TD
    H["Hydrogen LOW"] --> Q["Ready goals"]
    Q --> T["Bounded local tactics"]
    T -->|"Unsolved"| W["Eligible model worker"]
    T --> V["Lean verification"]
    W --> V
    V -->|"Failure evidence"| Q
    V -->|"Accepted proof"| E["Verified experience"]
    E --> Q
    E --> L["Learning evaluation"]
    L -->|"Improved policy"| Q
    V --> I["Integrated milestone"]
    I --> R["Astra, Neo, Carbon"]
```

For the initial local deployment, I recommend **two model-worker slots and at most two concurrent Lean checks**, then adjust using actual memory and compilation measurements. Those are starting policies, not assumptions about your machine.

Use SQLite and content-addressed files initially. A proof worker can receive an isolated generated module against a read-only baseline; it does not need its own writable copy of the entire mathematical estate. Reserve worktrees for tasks that genuinely edit or integrate modules.

## 3. Use independent provider capacity deliberately

The useful part of the proposed escalation ladder is bounded local work followed by increasingly informed attempts. Its weakness is treating model identity as the main strategy.

A goal can be stuck because it needs a missing lemma, a corrected interface, better premises, a different tactic, or a stronger model. Hydrogen should classify that failure and change the relevant thing.

Provider availability is a separate constraint.

### Verified provider facts

| Provider | What matters for this design |
|---|---|
| **OpenRouter free models** | Share a free-request allowance: currently 20 requests/minute, with 50/day or 1,000/day after the qualifying credit purchase. Switching free models does not reset that pool. |
| **NVIDIA direct** | Offers free prototyping access through its Developer Program. Treat its capacity as independent of OpenRouter and discover the actual account limits. |
| **Cohere trial** | Has a 1,000-call monthly allowance and model-specific request limits. Preserve the monthly allowance rather than spending it through indiscriminate retries. |
| **Groq** | Applies request and token limits at organization/model scope. Reserve both; a long proof packet can exhaust token capacity before request capacity. |
| **Sakana/Fugu** | Your monthly API subscription is a separate route. Fugu’s availability should affect its own tasks, not halt the whole campaign. |
| **Gemini Hydrogen** | Supports an explicit LOW thinking level. Configure that through the actual Google adapter or your existing harness. |

The OpenRouter figures come from its current documentation; failed requests can also count against the free daily allowance. Your proposed $10 purchase is useful for that allowance increase, but the runtime should inspect the actual key counters instead of inferring entitlement from the current balance. [Handle 402 and 429 Errors](https://openrouter.ai/docs/api_reference/limits?utm_source=chatgpt.com)

NVIDIA documents the free prototyping route, but I did not verify a universal numeric quota that should be hardcoded for your account. Cohere and Groq likewise need their applicable account limits represented explicitly. [docs.api.nvidia.com](https://docs.api.nvidia.com/nim/docs/product?utm_source=chatgpt.com)

You were also correct about Fugu: Sakana’s API subscription includes the Fugu models independently of OpenRouter. I have left its remaining quota and reset time unknown until your account supplies them. Nothing in the initial campaign waits for Sunday. [console.sakana.ai](https://console.sakana.ai/pricing?utm_source=chatgpt.com)

Hydrogen’s LOW setting is documented. Its adapter needs to use the supported thinking-level parameter rather than assuming every provider accepts the same generic settings. [docs.cloud.google.com](https://docs.cloud.google.com/gemini/platform/models/gemini/4-hydrogen?utm_source=chatgpt.com)

One concrete model-mapping correction: the direct NVIDIA Super endpoint uses **`nvidia/nemotron-3.5-super-vl-120b-a12b`**. Simply removing `:free` from the OpenRouter identifier does not produce that direct identifier. [build.nvidia.com](https://build.nvidia.com/nvidia/nemotron-3.5-super-vl-120b-a12b/deploy?utm_source=chatgpt.com)

### Initial routing policy

Start with one eligible OpenRouter route and one direct NVIDIA route, or another independently available provider if either is unavailable. Add routes after small canary checks.

For each leaf:

1. Run bounded native tactics.
2. Retrieve a small set of relevant declarations and successful proof patterns.
3. Make a cheap model attempt.
4. On failure, change the premises, strategy, or worker.
5. After three mathematical model attempts, send Hydrogen a compact failure packet.

Three is an adjustable starting cap. A compiler error caused by a missing lemma should lead to a lemma task; repeating the same prompt against six models is unlikely to help.

Transport failures need separate treatment. A rate limit pauses the affected pool. An authentication failure pauses the binding. A lost response after dispatch leaves usage uncertain. None of those means the mathematical goal is false, although they may consume quota.

The supplied registry has **19 routes and 11 quota pools**, with paid fallback disabled and all live bindings initially unconfigured. Unknown allowance means unknown—not unlimited.

The accounting also handles a subtle case correctly: **one request can consume a monthly allowance and a model rate limit while incurring its monetary cost only once.**

## 4. Make goals immutable, but allow the program to revise its mathematics

A single `parent` column does not adequately represent your goal DAG. Useful lemmas will have several consumers.

Use separate records for:

- A logical goal and its immutable revisions.
- Selected prerequisite edges.
- Alternative decomposition proposals.
- Individual attempts.
- Verification receipts.
- Reusable experience.

Suppose Hydrogen proposes:

\[
Q_1,\;Q_2,\;Q_3 \Longrightarrow P.
\]

The swarm needs a checked composition obligation showing that those children really suffice for \(P\). Three completed child tasks do not, by themselves, prove the parent.

There is also a practical sequencing issue: a future goal cannot have its final elaborated type frozen before its prerequisite interfaces exist. Keep it as a planning blueprint. Once those interfaces are accepted, materialize the challenge against the identified prerequisite artifacts and freeze that revision.

If the interface later changes, create another revision. Preserve the old attempts and why they became obsolete.

### Prevent stale workers from changing current results

Every task claim increments a lease epoch. Completion must match the current:

- Goal revision.
- Attempt identity.
- Worker identity.
- Lease epoch.

A delayed worker may return a useful proof, but it cannot overwrite a later attempt’s state. Its candidate can be checked again under a fresh claim.

This is why the starter includes transaction and concurrency tests. The queue is part of the system’s ability to learn accurately: confused task identities produce confused experience.

## 5. “The kernel is the judge” needs an exact challenge around it

I agree with the principle for mathematical proof validity. But the verifier must establish **what was proved**.

A frozen statement string is insufficient:

```lean
theorem target : Good := ...
```

That text remains unchanged if somebody changes the definition of `Good`.

The challenge must bind the target’s elaborated meaning and the relevant environment. Lean’s own validation guidance discusses challenge/solution comparison, including transitively used definitions, precisely because a successful proof must be connected to the intended problem. [lean-lang.org](https://lean-lang.org/doc/reference/latest/ValidatingProofs/?utm_source=chatgpt.com)

For proof leaves, the cleanest worker contract is:

> The host supplies the imports, trusted definitions, theorem statement, permitted dependencies, and audit commands. The worker supplies a proof expression.

Construction tasks need a related contract: supply a structure or function together with proofs of a frozen specification.

The new Aleph receipt should establish:

1. **Execution:** the expected process actually ran and completed successfully.
2. **Target:** the required declaration exists with the intended elaborated type.
3. **Environment:** the proof uses the pinned package, definitions, and toolchain.
4. **Trust:** the transitive axiom and import dependencies satisfy the selected policy.
5. **Kernel validity:** the proof passes the compatible recheck.
6. **Integration:** the affected native target still builds.
7. **Scope:** required positive and negative examples pass.

A failed proof attempt remains a failed attempt. To refute \(P\), the system needs a proof of the specified negation or a suitable counterexample certificate.

For native Aleph, the gate excludes transitive Mathlib imports, `sorryAx`, unapproved axioms, and disallowed evaluator-trust paths. A substring scan for `native_decide` is insufficient; the host must inspect dependencies.

Also, **an axiom allowlist cannot establish your finite-carrier discipline**. An infinite ambient type can enter a formulation without introducing a new axiom. Your trusted interfaces, definitions, and review obligations must enforce the mathematical scope.

Candidate elaboration should run without provider credentials, network access, or permission to modify the trusted baseline, under time, memory, output, and heartbeat limits. A worktree isolates edits; it does not provide that execution boundary.

## 6. The first learning loop should improve a measurable decision

Your aim—having the machine improve from its own mathematical work—is implementable in stages.

The first version can learn these things without changing a hosted model’s weights:

| Learned object | Evidence it uses | How it can help |
|---|---|---|
| Premise ranking | Which premises appeared in accepted proofs | Supply better context with fewer tokens |
| Tactic templates | Successful proof structures and applicable side conditions | Solve related goals locally |
| Failure signatures | Compiler diagnostics and unsuccessful strategies | Avoid repeating known mistakes |
| Decomposition patterns | Children plus a proved composition result | Split related goals more effectively |
| Provider estimates | Verified outcomes by task family and usage | Allocate scarce calls better |
| Generalized lemmas | Repeated successful special cases | Propose a reusable theorem as a new proof goal |

That is a substantive form of system learning: its later behavior improves because of retained, validated experience.

But the improvement must be measured.

Use three separate sets:

- **Calibration:** known proofs used to establish that the machinery works.
- **Growth:** actual new campaign obligations.
- **Holdout:** frozen problems excluded from the learning update.

Compare the old policy and updated policy on the same holdout goals under the same environment and budget. Measure:

- Verified solutions.
- Model calls avoided.
- Attempts per accepted solution.
- Verification time and resource cost.
- Downstream reuse.
- Integration regressions.

A holdout cannot quietly import the theorem it is supposed to discover. Renamed copies and close dependency duplicates also need to stay on the same side of the evaluation split.

Start with counters, retrieval scores, and a small template store. Add elaborate learning machinery only when these measurements show what it should optimize.

### Let Woland improve itself through the same discipline

A proposed change to the scheduler, retrieval policy, or verifier becomes a candidate patch. Evaluate it against the **previous frozen gate and regression suite**.

A change to the checker requires its own review and comparison obligations. The system cannot revise the acceptance rule during the same run whose success it is claiming.

This gives you a controlled path toward self-improvement: proposals can be autonomous while acceptance remains anchored to explicit evidence.

## 7. Your mathematical estate should feed the swarm immediately

I would not adopt the assumption that your file count is mostly worktree or `.lake` duplication.

The repository’s own [Math README](https://github.com/dbccpage/omega_codex/blob/1f954edb02650b6f3dc7de635d4c55ef083ed291/fm/lean/Math/README.md) records an intake of roughly 189,000 Lean sources. It also records incomplete build coverage and missing provenance for some intake revisions. That supports treating this as a substantial source estate requiring classification.

Count tracked source occurrences within their owning packages. Then distinguish:

- Exact byte copies.
- Separate declarations with similar statements.
- Generated material.
- Buildable dependency closures.
- Sources whose imports or toolchains are unavailable.
- Candidate finite mathematics suitable for Aleph.
- External mathematics requiring a bridge.

Do not wait for the whole census to finish before running a campaign.

For the initial finite-diagram work, index Aleph and the relevant donor closure. Retrieve in this order:

1. Exact declaration names and aliases.
2. Identifier and type features.
3. Import and dependency neighbors.
4. Verified experiences.
5. A small reranking pass.
6. Embeddings when measured retrieval misses justify them.

Your normal forms belong here too, but their roles must remain explicit.

A cheap structural normal form can cluster related declarations and improve search. It does not, by itself, certify semantic equivalence. Preserve each declaration’s path, name, environment, proof dependencies, and provenance even when several share a normalization hash.

For each normalizer—including a future BQNF integration—record:

- Its input language.
- Its version.
- What equivalence it intends to preserve.
- Its termination or resource bound.
- Its soundness theorem, when available.
- Its explicit unsupported cases.

The reviewed native and nested Math packages use different Lean versions. The official `lean4export` repository now reports integration into Lean core from 4.35.0, so extraction must be version-matched; the newest exporter should not be assumed compatible with your existing artifacts. [Official lean4export](https://github.com/leanprover/lean4export)

## 8. Give the swarm a connected first mathematical campaign

The starter contract uses the finite-diagram extension from our preceding work. It has shared prerequisites, parallel branches, positive examples, and a counterexample—enough to exercise the system meaningfully.

First, replay three existing `RestrictionTransport` results as calibration:

- `obstruction_iff_on_image`
- `joint_has_no_own_obstruction`
- `lower_obstruction_need_not_lift`

These already exist and must be reported as replayed controls. [Inspected RestrictionTransport source](https://github.com/dbccpage/omega_codex/blob/1f954edb02650b6f3dc7de635d4c55ef083ed291/fm/lean/Aleph/0.2.3.3.0.RestrictionTransport.lean)

Then inventory current Aleph before assigning the following candidate growth tasks:

| Node | Mathematical deliverable | Depends on |
|---|---|---|
| **G0** | Finite directed-poset and inverse-system interfaces, report/demand compatibility, inhabited fixture | Inventory |
| **G1** | Witnesses bound to the actual system maps; adapter to existing `Cert`; factorization obstruction | G0 |
| **G2** | Witness restriction with identity and composition laws | G1 |
| **G3** | Partial-section coherence and downward-closed support | G2 |
| **G4** | Construct a greatest index from finite directedness data | G0 |
| **G5** | Show compatible state sections are determined by their greatest-stage value | G0, G4 |
| **G6** | Turn a full witness section into compatible endpoint sections and a section-level obstruction | G2, G5 |
| **G7** | Three-stage positive example, lower-only witness without full extension, integration and DAG update | G3, G6 |

This gives the scheduler genuine parallel work after G0. It also forces a useful distinction: an obstruction selected at a lower stage need not lift to a full compatible witness section.

`none` means no selected evidence; it must not be interpreted as proof that no obstruction exists.

General mathematical results remain under unused dotted reading addresses in `fm/lean/Aleph`. Your reserved Woland area is for the later formalization of swarm behavior.

## 9. How Aleph can absorb Woland, QM, and relativity

There is a practical progression from this first campaign to your larger aim.

### Woland

Formalize finite models of the system you are building:

- Task states and allowed transitions.
- Dependency readiness.
- Lease ownership and stale-result rejection.
- Receipt binding.
- Bounded budgets.
- Evidence promotion.
- Policy-change acceptance.

Prove the invariants of those models in Aleph. Then compare Rust execution traces against them and establish a refinement or extraction relationship.

A theorem about the Lean model does not automatically prove the Rust implementation correct; the bridge between their behaviors becomes an explicit obligation.

### Quantum mechanics

Select one connected finite construction with existing donor material: finite states and reports, exact coefficient presentations, finite operators, obstruction witnesses, or a particular measurement calculation.

The migration task should preserve the actual theorem and its assumptions. A finite-dimensional formulation may still use an infinite scalar field, so “finite-dimensional” alone does not settle whether the entire formulation belongs in the native finite layer.

Where necessary, prove a finite presentation in Aleph and an external comparison theorem to the richer host formulation.

### Relativity and other continuum mathematics

The same discipline applies to finite diagrams, discrete transport, bounded observations, and finite certificates. Specify exactly what each finite construction represents and what its comparison theorem establishes.

For a continuum target, the remaining work may include compatibility, convergence, completeness, or interpretation assumptions. Those belong in explicit bridge obligations.

This lets the swarm expand Aleph while preserving the meaning of the mathematics it absorbs. It can make progress on finite native results and external comparisons in parallel.

## 10. The implementation sequence is short and concrete

The build prompt orders the work into five slices:

| Slice | Required result |
|---|---|
| **1. Real proof gate** | Accept a valid native Aleph proof and reject changed targets, imported `sorry`, unapproved axioms, forged audit output, and compiler failure |
| **2. Durable campaign** | Immutable goal revisions, shared prerequisites, atomic claims, lease fencing, receipt-bound completion |
| **3. Live workers** | Hydrogen LOW plus two independently eligible worker routes, actual quota accounting, bounded calls |
| **4. Useful memory** | Retrieval from relevant declarations and verifier-bound experience; one measured policy update |
| **5. Connected growth** | Complete the selected finite-diagram obligations, build the affected native target, and prepare final review packets |

Astra, Neo, and Carbon receive the integrated packet: exact statements, hypotheses, changed files, examples and counterexamples, verification receipts, import/axiom census, integration results, and unresolved findings. Their reviews assess the contribution and expose gaps; agreement cannot override a failed proof.

### What I actually tested

The delivered queue starter passed all eight checks:

- AND readiness requires verified prerequisites.
- Concurrent claims produce one winner.
- Frozen contracts and sealed dependencies cannot be mutated.
- Experience must reference an accepted receipt.
- One call can consume two quota pools without duplicating cost.
- Equal normalization hashes preserve separate declaration occurrences.
- Self-edges and longer dependency cycles are rejected.
- Stale lease-epoch completion is refused.

These tests used disposable databases and fictitious proof/cost artifacts. They establish queue behavior, not a Lean theorem or live provider execution.

**The next implementation target is one genuine Aleph obligation passing through the entire loop: frozen challenge → local tactics or model candidate → trusted verification → accepted receipt → integrated result → reusable experience.** The build prompt makes that the first working slice, followed by the connected campaign. That gives Woland a concrete mechanism for growing Aleph and a measurable basis for improving how it works.

---

# Woland Swarm — Excavation 000: Omega Engine v0

:chatgpt-content-reference{index="1"}[Download the first excavation notes](sandbox:/mnt/data/woland_design_notes/000_omega_engine_v0_first_excavation.md)

I suggest we treat this as an archaeological exercise rather than an architecture migration. Nothing from v0 is sacred, including its mathematics, terminology, and division of responsibilities. Equally, nothing should be discarded merely because we subsequently developed a more sophisticated vocabulary for it.

The documents we produce should accumulate discoveries, objections, unresolved questions, and eventually decisions.

## 1. The original Omega Engine

The March 2026 [Omega Engine textbook](https://github.com/dbccpage/omega_codex/blob/main/experiments/anomalon/omega_engine_moscow/_design_docs/omega_engine_v0/_textbooks/001_the_omega_engine.md) proposed five fundamental operations:

\[
\Omega=\mathcal T\circ V\circ\mathcal H\circ\mathcal E\circ\mathcal P
\]

| Operation | Original conception | Underlying idea |
|---|---|---|
| Perception | Functor from text to presheaves | Interpret |
| Branching | Everettian decomposition | Explore alternatives |
| Healing | Hodge decomposition | Remove obstruction |
| Verdict | Categorical decision gate | Evaluate |
| Trace | Filtered colimit | Remember |

Strip away the categorical mathematics, quantum mechanics, and implementation details, and we have something interesting:

**Interpret → Explore → Repair → Evaluate → Remember**

But why these five operations? Why this ordering? Are they fundamental, or are they simply the operations we happened to identify in March?

## 2. What I would retain

| ID | Idea | Disposition |
|---|---|---|
| V0-01 | Distinction between original input and perceived input | Strong retain |
| V0-02 | Preservation of competing hypotheses | Strong retain |
| V0-03 | Obstruction-directed repair | Strong retain |
| V0-04 | Separation of generation from verification | Strong retain |
| V0-05 | Preservation of failed reasoning attempts | Strong retain |
| V0-06 | Extraction of recurring structural failures | Retain and investigate |
| V0-07 | Human- and machine-readable presentations of reasoning | Retain, simplify |
| V0-08 | Literary characters representing distinct faculties | Retain as vocabulary, not necessarily architecture |

### Perception is particularly interesting

In the original design, perception was treated as a means of converting unstructured input into mathematical structure.

Through our subsequent work on projection obstruction, we can now see that perception itself may introduce an obstruction. 

\[
p:X\longrightarrow Y
\]

\[
p(x)=p(y),\qquad x\ne y
\]

The representation may have already erased the distinction necessary to solve the problem.

This means that the first failure of Woland might occur **before any reasoning takes place**.

An otherwise perfect reasoning engine could fail because it reasons correctly about an inadequate presentation.

That belongs in our collection.

## 3. What I would throw out or quarantine

The original [grounding analysis](https://github.com/dbccpage/omega_codex/blob/main/experiments/anomalon/omega_engine_moscow/_design_docs/omega_engine_v0/_textbooks/000_grounding_analysis.md) was already attempting to distinguish established mathematics from architectural constructions.

I would go considerably further.

| Concept | Recommendation | Reason |
|---|---|---|
| Woland's omniscience | Discard | Contradicts the containerless position |
| Mandatory five-stage pipeline | Discard | No demonstrated necessity |
| Everettian branching | Remove physical interpretation | Alternative hypotheses do not require quantum mechanics |
| Born weighting of candidates | Quarantine | Requires justification for this application |
| Hodge healing | Retain as specialized mathematical instrument | Not necessarily a universal repair mechanism |
| SBE density matrices | Quarantine | Token coherence has not been established as epistemic coherence |
| AdS/CFT reasoning analogies | Archive | Introduces substantial conceptual baggage |
| Universal convergence of reasoning | Remove as a core assumption | Requires precisely specified carriers, operations and invariants |
| Fixed character responsibilities | Reconsider | A faculty need not correspond to a permanent agent |
| Automatic antibody synthesis | Retain as research | Recurring failures do not automatically justify new constraints |

I would particularly resist discarding the SBE experiments entirely. There might be useful mathematics buried there, but it should earn its place through experiments rather than occupy a foundational position.

## 4. Two excellent ideas buried in v0

### The Unified Global Trace and Unified Narrative System

The [UGT](https://github.com/dbccpage/omega_codex/blob/main/experiments/anomalon/omega_engine_moscow/_design_docs/omega_engine_v0/unified_trace_system.md) and [UNS](https://github.com/dbccpage/omega_codex/blob/main/experiments/anomalon/omega_engine_moscow/_design_docs/omega_engine_v0/unified_narrative_system.md) distinguish machine-readable reasoning records from human- and LLM-readable research narratives.

I would retain both ideas but investigate whether they should be two projections of the same underlying record.

\[
\begin{aligned}
R&\longrightarrow P_{\text{machine}}(R)\\
R&\longrightarrow P_{\text{human}}(R)
\end{aligned}
\]

Neither presentation necessarily preserves everything relevant in \(R\).

This is already an interesting application of our own mathematics to the architecture of Woland.

### Compost and crystallization

The original [motif-mining document](https://github.com/dbccpage/omega_codex/blob/main/experiments/anomalon/omega_engine_moscow/_design_docs/omega_engine_v0/_textbooks/textbook_failure_patterns_motif_mining.md) contains an important idea: failed reasoning is potentially reusable intellectual material.

I would keep the compost metaphor.

A failed attempt can contain a useful lemma, a counterexample, an inadequate representation, a previously unidentified obstruction, or even the beginnings of an entirely different mathematical construction.

We should not equate rejection of the whole with rejection of its parts.

That is precisely what we are doing with these design documents.

---

## 5. The first fundamental question

I want to stop at the beginning of the original pipeline.

The Omega Engine v0 starts with **input**.

But we have subsequently spent considerable effort developing admission, demand, primitive difference, witnessed obstruction, and the creation of structure.

What, then, is the fundamental unit of work in Woland?

| Possibility | Woland's purpose |
|---|---|
| Prompt | Produce a satisfactory answer |
| Proposition | Establish, refute, or qualify a claim |
| Demand | Satisfy an expressed requirement |
| Witness | Establish or preserve a distinction |
| Obstruction | Remove an impediment or construct new structure |

These are not necessarily equivalent.

Suppose I give Woland a mathematical problem that is badly formulated. A prompt-oriented engine attempts to answer it. An obstruction-oriented engine might challenge its formulation, change its representation, develop new mathematics, and eventually return to the original demand.

**Should Woland fundamentally be an engine for solving presented problems, or an engine for removing witnessed obstructions?**

The latter would suggest something considerably more general than a conventional LLM swarm. It would also connect directly to our S(n) and MSS-N construction:

\[
\text{Find obstruction}
\]

\[
\text{Remove obstruction or create structure}
\]

Perhaps the five original operations are not primitives at all. Perhaps they are faculties that emerge from these rules.

I would like to examine that possibility before we proceed to the Forge, the Sieve, or the Tower.

---

**Excavation status:** I retrieved the v0 directory, read the grounding analysis, both unified recording specifications, the motif-mining document, and the first 190 lines of the principal textbook. The remaining textbooks have been inventoried but not yet substantively reviewed. I have not independently verified the historical mathematical proofs or runtime claims. All dispositions above are proposals, not ratified decisions, and no repository files have been modified.

---

