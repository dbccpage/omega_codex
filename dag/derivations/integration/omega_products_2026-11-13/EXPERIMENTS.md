# Agent systems, tests, and the effort envelope

This is a proposed sequence of reviewed slices. Agreement to one does not authorise the later ones. The budget is a limit on work to attempt, not a promise of discovery.

**What the four products could give agents before 2030**

The near-term application is a swarm that proposes freely but must state what its outputs mean, what evidence supports them, what remains unresolved, and what work was spent. There is no need to predict a particular future model or wait until 2030: the bounded experiment can use deterministic worker adapters on the laptop, then optionally substitute real agents.

| Contribution | Useful agent behaviour | What it cannot establish by itself |
|---|---|---|
| Question-relative representations | Reuse a result when the task-relevant distinctions and allowed continuations match | That two similar prompts mean the same thing |
| Priced observation | Ask the discriminating tool question before launching more workers | Optimal tool use under unknown/noisy response distributions |
| Typed obstructions | Return an incompatible constraint set, missing read, failed precondition, or exhausted budget | Truth of an unvalidated translation from natural language |
| Objects + functions + relations | Share one representation of tasks, capabilities, facts, and transformations | Correct distributed transactions without a consistency protocol |
| Independent checking | Accept a candidate from an unreliable solver when its finite certificate checks | General factual accuracy, moral judgement, or correctness of every software tool |
| Incremental dependency tracking | Recompute only evidence affected by a changed input | Safe invalidation without dependency completeness |
| ATPU backend | Offload a measured repeated kernel at an edge device or local checker | Faster language-model inference on the first board |

Skills, anti-skills, prompt families, repair transforms, and solvers can be typed transformations. They must declare input/output contracts and the conditions under which composition is valid. For example, a transformation that changes an observation vocabulary cannot reuse an old quotient certificate without a transport proof or recheck. More agents do not supply a missing observation merely by discussing the same report.

The immediate economic hypothesis is fewer redundant calls and fewer erroneous downstream actions at equal task completion. The physical hypothesis is lower cost for a repeated local kernel. These should be tested separately: a successful agent experiment does not prove hardware advantage, and a faster gate does not prove a better swarm.

**One-week target**

After agreement on S1 below, aim for a laptop demonstrator in one working week: one shared finite contract, a tiny executable AutoP profile, ordinary Rust execution, and an independent result checker. It should exhibit the two hidden-chord cases and reject a forged/stale result. This is achievable without paid model calls, a GPU, or the arrival of parts. Approximately 28 engineering hours and 4 hours of user review is a planning allowance, not a measured delivery forecast.

The breadboard is the next slice. With components delivered and working firmware, it may fit the same week; it is not part of the laptop-only promise. The full language, a broad new mathematical foundation, and a new high-performance chip are not one-week deliverables.

**A programme capped at 300 engineering hours**

For a conservative budget, count implementation, integration, debugging, and review as engineering effort even when agents perform much of it. Separately track actual human participation. The intended human workload is roughly 40 hours plus a 10-hour reserve, primarily decisions, review, assembly, and measurements. Agents handle source audits, code, tests, documentation, and most iteration. These are planning estimates; actual logs decide whether the cap is being approached.

| Slice | Concrete outcome | Engineering allowance | User participation within allowance |
|---|---|---:|---:|
| S1: shared C5 contract | Tiny source profile → typed case/read/edit → checked Rust result and explicit residual | 28 h | 4 h |
| S2: ordinary language semantics | Records/entities, pure methods, finite set queries, explicit effects; one coherent interpreter | 44 h | 5 h |
| S3: preservation and evidence | Selected Lean statements, independent finite comparisons, version/evidence binding | 52 h | 6 h |
| S4: physical C5 | Rust firmware, assembly, 512 input checks, manual hidden-chord experiment, perfboard option | 36 h | 10 h |
| S5: agent experiment | Controlled worker composition, three task families, ablations, fair baseline report | 48 h | 7 h |
| S6: one hardware research branch | Physical existing FPGA checker **or** incremental/local kernel comparison, selected after results | 42 h | 8 h |
| Reserve | Unexpected integration, parts, review, reproduction | 50 h | Up to 10 h |
| **Total ceiling** | **One useful prototype family and evidence of its limits** | **300 h** | **About 50 h ceiling intended** |

Do not spend all 300 hours merely because they are allocated. A branch stops if it has no worthwhile incremental result. A new semiconductor process, full HoTT replacement, production database, complete OS/network stack, training frontier models, and a competitive GPU fabrication programme are outside this cap. Quantum and continuum branches remain mathematical proposals rather than additions to the first product implementation.

**S1: the first concrete slice for agreement**

Source: Omega Codex `51089225b5af46283e956ddc5c77ea1f445ffadb`, DER-342, DER-338, DER-339; the exact Rust/Lean carrier and existing census in [PROVENANCE.md](PROVENANCE.md). Reference the AutoP parser and relational profile at Anomalon `a3303b18e23ca76ee95bdb864c8292b19657eda5`; reconstruct only the small syntax needed, not the compiler tree.

Admissions: F₂; four named vertices and five ordered edges; a finite immutable state; an edit-permission mask; a trusted deterministic observation interface; stated nonnegative read prices; a finite budget. Hidden data is owned by the observation service and cannot enter the public program input. No physical measurement claim at this stage.

Intended result: a tiny versioned text profile declares the public case and read offers, requests one informative measurement, produces a permitted edit, and obtains a checked result or typed residual. The two hidden completions select different actions. The serialized contract is designed to be reused by S4. The first profile does not implement the entire surface language illustrated in LANGUAGE.md.

Checks: direct vertex-label enumeration is independent of the parity-based planner; cover all 1,024 edge-word/edit-mask pairs, the existing 392 feasible hidden pairs, and the 27 positive price triples used by the current tests. Add relevant negative cases for malformed source, stale source version, hidden-state leakage through the public API, unsupported syntax, forbidden edits, forged readings/results, and budget stop. Include ties and explicitly selected zero-price cases; do not call the 27 positive triples exhaustive over natural prices.

For an agreed implementation, use pinned Lean 4.33.0 and the Rust workspace. Run relevant existing `checks_g08` chord-square tests and any changed module receipt checks; run repository-required gates from CONTRIBUTING.md, including `cargo test --offline --workspace` and `lake build` as applicable. No legacy-project build or large dependency download is part of this proposal.

Unresolved decisions made reviewable here: the exact tiny grammar, what an instrument receipt establishes, tie-breaking, whether to include zero-price instruments in the first parser profile, and how runtime costs are distinguished from abstract prices. Proposed defaults are deterministic tie-breaking by instrument ID, zero-price support, immutable reads, and separate abstract-price and elapsed-time fields.

**Experiment design**

Use three task families with public input, evaluator-only ground truth, and fixed train/development/held-out splits where a learned policy is introduced:

| Family | Initial scope | Baseline and question |
|---|---|---|
| Information acquisition | Existing finite hidden-chord cases; later states ≤16, instruments ≤6 | Read-all, fixed cheapest sufficient suite, ordinary adaptive planner, Omega planner. Does the added structure reduce calls after planner overhead? |
| Relational updates | Finite typed sets, joins, projections; initially up to 10,000 rows and 100 updates | Full recomputation and indexed/incremental Rust. Does rechecking only affected dependencies improve total work without stale outputs? |
| Constraints and repairs | C5 exhaustive cases, then sparse F₂ boards bounded to fit laptop memory | Packed-bit Gaussian elimination/checking and ordinary constraint code. Do reusable certificates and worker composition improve completion per budget? |

Begin with deterministic proposers and controlled injected failures. Compare one worker, four workers sharing only outputs, and four workers sharing checked evidence and dependencies. Hold total compute/tool-call budgets fixed. If LLM workers are later used, hold model/version, prompts, tokens, tools, and concurrency budgets fixed too; repeat runs because their outputs vary. No paid API spend is required for the first experiment.

Measure correctness on held-out cases; false accepts; valid answers rejected; unresolved/stopped counts; observation count and declared price; solver, checker, and transport time; total elapsed time; peak memory; evidence bytes; and affected tuples/constraints. Record physical device results in a separate table. Formal checker correctness is conditional on its specification; mutation counts and test agreement are not a universal proof of the implementation.

Ablate one mechanism at a time: observation planning, behavioural reuse, incremental invalidation, and certificate reuse. Include an ordinary implementation of the same algorithm. Otherwise a win could merely reflect a better algorithm, different input information, or more work budget. Do not evaluate only against a deliberately wasteful read-all swarm.

**Predeclared continuation criteria**

1. Correctness: zero false accepted results on the full declared corpus, with every intentionally invalid mutation rejected or explicitly stopped. Report the finite scope even when all pass.
2. Software utility: target at least 20% less total charged work on one held-out family without a material loss of completion, compared with the strongest applicable ordinary baseline. This is a product continuation threshold, not a mathematical constant. Report slower cases and certificate overhead.
3. Hardware: the first board passes functional checks. Speed is not its acceptance criterion. Continue a performance branch only after there is a plausible transport-inclusive improvement over packed-bit CPU and ordinary hardware alternatives.
4. Novelty: identify a theorem, compiler property, representation, or measured tradeoff absent from the closest comparison. A new notation or a stack of familiar techniques is insufficient.
5. Effort: stop or rescope a slice when its allowance is consumed without its stated result. Returning an honest negative finding satisfies the investigation; silently adding months does not.

**What to put before the user's external reviewers**

The packet should contain the source-pinned finite statement, one page connecting the four products, a reproducible laptop transcript, the schematic/BOM, real board traces when available, fair baseline results, and the remaining obligation. In particular, distinguish an algebraic advantage from a hardware advantage and a novel architecture from a new physical component. This makes the conversation about a testable object rather than a broad claim to replace existing disciplines.

Implementation stops at the repository's discussion boundary: [AGENTS.md](../../../../AGENTS.md) says, “Before implementing a new reconstruction slice, present its source, assumptions, intended result, checks, and unresolved questions. Wait for the user's agreement on that slice.” This record supplies those items for S1. It does not start S1 or pre-authorise S2–S6.
