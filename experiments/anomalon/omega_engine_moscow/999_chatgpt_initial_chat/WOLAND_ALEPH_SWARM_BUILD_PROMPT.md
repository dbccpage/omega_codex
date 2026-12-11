# Implementation prompt: start the Woland Aleph growth loop

You are implementing a small working Aleph proof swarm in `dbccpage/omega_codex`. Use this packet's `DESIGN.md`, `WORKER_CONTRACT_AND_FIRST_CAMPAIGN.md`, `provider_routes.json`, and queue artifacts as reviewed design inputs. They are proposed contracts, not features already supported by the executable.

The user wants Gemini Hydrogen on LOW as orchestrator; cheap independent OpenRouter, NVIDIA, Cohere, and Groq workers; Fugu Max/Ultra through a separate existing Sakana subscription when quota is available; and Astra, Gemini Neo, and Carbon only for final integrated reviews. Preserve that allocation.

Work through the useful implementation to a reviewable result. Do not stop after another architecture document. Establish the baseline, build the proof gate and task loop, run the available checks, and complete the first connected campaign to the extent the environment and actual proof obligations permit. Record concrete blockers without converting them into success.

## 1. Inspect and reuse before changing code

Read `AGENTS.md` and current repository instructions. Reinspect current HEAD. The reviewed baseline was `1f954edb02650b6f3dc7de635d4c55ef083ed291`; PR #1234 was merged and selected `src/rust/omega_engine/woland_v013/` as the maintained implementation.

Read its manifest, dispatch, canonicalization, validation, `lean`, `budget`, `receipt`, `catalog`, `genome`, `mine`, and `screen` modules. Read the dated appendix to `experiments/anomalon/omega_engine_moscow/woland_v0001/design.md` and the v013–v025 roadmap. Distinguish current executable code from historical external-source descriptions.

Preserve compatibility profiles. In particular:

- The existing `lean` command records an exit and permits only Init imports; its `ok` flag is not proof acceptance.
- Historical receipts and budgets accept only integer zero cost.
- Legacy success envelopes declare that no model/socket was used.
- The stage catalogue and roster describe data, not live scheduling.

Introduce an additive, versioned Aleph campaign API with truthful result semantics. Do not silently widen old contracts or declare their historical tests equivalent to new live behavior. Keep the crate thin and preserve licenses/provenance when reusing older implementations.

Inspect `code/rust/anomalon/omega_engine/crates_rs/omega_woland/src/kernel_observation.rs` for existing process/source/axiom binding ideas. Adapt the relevant interface instead of claiming its hardcoded target already verifies Aleph.

## 2. Implement one real proof gate first

Use the actual native Aleph Lake package and pinned toolchain. Reuse existing buildable native imports. Do not change the toolchain to make a new exporter convenient, and do not bring Mathlib into Aleph.

Build a trusted challenge artifact with target source, actual elaborated type, definition/environment fingerprint, required declaration names, and permitted outputs. A leaf worker supplies only a proof expression; the host supplies imports, declaration wrapper, and audit commands.

Implement bounded isolated execution. Candidate elaboration has no provider credentials, network access, or ability to edit the trusted environment. Enforce process-tree timeout, memory/output limits, and available Lean heartbeat limits. Worktrees are edit isolation, not the sandbox.

The verifier must independently obtain:

- Actual execution and completed exit statuses.
- The declaration that was produced and its elaborated target type.
- Target/definition/environment equivalence at the stated scope.
- Transitive import and axiom dependencies.
- Kernel recheck using version-compatible tooling.
- Required positive/negative example results and selected integration build.

Reject `sorryAx`, unapproved axioms, forbidden imports, unapproved evaluator-trust proof paths, changed target meanings, and fabricated audit output. Do not trust a model's check result. Source scanning can help but cannot substitute for the proof/dependency checks.

Use official challenge/comparator tooling if compatible with the owning package. Otherwise use matching Lean APIs/exporters and a trusted recheck path. Do not claim a comparator/external-checker stage ran when unavailable. Make its compatibility work explicit rather than upgrading the project silently.

Record the new `AlephProofReceipt` schema and commands. Unit/integration controls must include a valid proof, a nonzero compiler exit inside a superficially successful envelope, an imported sorry, a new axiom, a changed definition behind the same printed target, forged audit text, and stale environment evidence. These are required checks of concrete acceptance risks.

Run the three existing RestrictionTransport results as calibration. They are already proved and must not count as newly discovered mathematics.

## 3. Implement the smallest durable campaign

Use SQLite on one host initially, with the supplied schema as a starting point. Preserve its immutable goal revisions, separate dependencies, cycle checks, declaration-occurrence provenance, lease epoch, and attempt identities. Update schema/version documentation if implementation choices require changes.

Implement these operations behind a narrow store interface:

1. Register a frozen environment and goal revision.
2. Add and seal the selected AND dependencies.
3. Atomically claim an eligible goal and increment its lease epoch.
4. Store an immutable attempt and its candidate artifacts.
5. Invoke the verifier and attach the receipt.
6. Complete the claim with an epoch/owner compare-and-swap.
7. Release dependents only when the actual prerequisite contract is satisfied.
8. Recover abandoned attempts without accepting stale completion or refunding unknown provider usage.

Separate alternative decomposition proposals from selected prerequisite edges. Require a checked composition obligation to show that the selected children imply the parent. A refuted prerequisite does not satisfy a parent expecting a proof of that prerequisite.

Keep artifacts content-addressed and receipts immutable. The database can enforce structural consistency, but only the verifier/supervisor may write accepted-proof state. A caller-supplied `check_passed:true` is not evidence.

Prove the software behavior with focused controls: shared prerequisite/diamond, general cycle, duplicate claim, expired worker, stale epoch, crash after artifact retention, and target-revision mutation. Reuse existing queue/storage infrastructure if it already meets the same contract without importing the whole historical estate.

## 4. Connect planner and two worker routes

Adapt the proposed provider registry to the implemented contract. Do not treat a documented model name as proof of account access. Resolve exact native IDs, account quota pools, current limits, supported parameters, and billing caps from actual configuration.

Hydrogen must use LOW via its native adapter or the user's existing agent harness. Do not send unsupported `thinking_budget` or assume a generic sampling configuration applies.

Begin with one eligible OpenRouter free route and one NVIDIA direct route if available; another verified independent provider can take an unavailable slot. Cohere and Groq are additional workers with their actual account/month/token limits. Add routes incrementally after bounded canaries. Fugu is optional and subscription-only with no paid overage; its quota pause never blocks other eligible work.

Read keys from deployment configuration without displaying them. Keep paid fallback off. The user's intended OpenRouter deposit is separate from permission to spend its balance on paid models. Orchestrator and review usage must have their own configured entitlement/caps.

Before every call, reserve request, token, and applicable monetary/subscription units across all relevant pools. Journal the intent before dispatch; record requested and returned model, provider request ID, actual usage, finish reason, rate-limit headers, and timing. Preserve outcome-unknown after an ambiguous post-send failure. Bound retries and reconcile rather than automatically refunding.

For a rate limit, pause the affected route/pool and continue eligible work elsewhere. For a Lean failure, retain the diagnostic and change the mathematical strategy. A transport failure is not a theorem refutation.

The deterministic supervisor runs the queue between planner interventions. Hydrogen receives compact frontier/failure summaries, not a call for every poll. Review models receive only integrated milestone packets.

## 5. Add retrieval and the first learning loop

Index the current campaign's Aleph declarations and relevant donor closures first. Count tracked source occurrences and byte hashes without assuming the large Math corpus is accidental duplication. Preserve provenance when clustering identical content.

Implement exact/name/token/type-feature/dependency retrieval before requiring embeddings. Store accepted proofs, premise selections, tactic traces where available, failure classes, and usage. Keep retrieval hashes separate from acceptance fingerprints.

Probe available local tactics per environment and try bounded native strategies before a model call. No new Mathlib dependency for a convenient tactic.

Create one measurable update: a premise ranking, checked tactic template, or provider-routing estimate learned from actual verifier-bound attempts. Evaluate the updated policy against the previous frozen policy on the same unseen task set and budget. Exclude the target proof and already available target theorem from holdout imports/retrieval. Record negative results and uncertainty; improvement is not guaranteed.

Every generalized lemma is a new proof goal. Every runtime/policy change is a candidate patch evaluated by the old trusted gate and regression suite. Keep verifier amendments separate from the run they would judge.

## 6. Execute the connected Aleph campaign

Use the eight-node finite-diagram campaign in the worker contract, with the full finite-diagram prompt from the preceding work as mathematical specification when available. Inventory current results before assigning new work.

Implement generic structures and theorems, not only example checks. Preserve the partial/full witness distinction, greatest-stage theorem, and lower-only no-lift counterexample. Keep general mathematical proofs in unused dotted reading addresses under Aleph. The reserved Woland area is for the later formalization of swarm semantics.

After the kernel proof gate accepts individual nodes, build their selected integration target and regenerate the current Aleph DAG. At the reviewed layout the generator is:

```bash
python3 fm/lean/Aleph/Education/build_aleph_dag.py
```

Compile only the relevant native and donor closures. Record preexisting failures separately from introduced regressions; do not spend the campaign building the entire 170,000-source estate to claim broad coverage.

## 7. Completion evidence

Return a runnable implementation and a concise operator runbook with exact commands that actually exist after the changes. Label any proposed command before implementation. Show:

- Changed source paths and schema versions.
- Actual Rust/Lean versions and baseline results.
- Proof-gate acceptance/rejection controls.
- Queue concurrency/recovery checks.
- Provider capability and quota discovery results, with secrets removed.
- Which live canaries and proof calls actually ran, and their recorded usage.
- Accepted theorem statements and local/integrated receipts.
- Retrieval/learning evaluation against a frozen baseline.
- A final packet for Astra, Neo, and Carbon with unresolved findings visible.

If credentials, quotas, tools, or a mathematical proof are unavailable, preserve the useful completed work and identify the exact remaining requirement. Never report fixture execution as a live model call, a stored exit as a proof, an open goal as refuted, or a roadmap entry as an implementation.
