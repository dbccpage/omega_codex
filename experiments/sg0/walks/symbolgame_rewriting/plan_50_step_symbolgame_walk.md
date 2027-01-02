# Symbol Game research walk

**AuthorityEffect** `None`
**Status** Planned
**Source revision** `155317c3365dae1b70551eae978f7f2378b6ca65`

[REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)

## Execution contract

Treat the project’s weighted rational graph verifier as the first demand oracle and its immutable input/output boundary as the control. Separate host defect from the cost of representing a demand. For fixed D, K_D(X) denotes the minimum sufficient code under D. For the joint experiment compare L(D)+L(s) subject to V(X,D(s))=1, using an explicit finite registry. For a workload, charge shared decoder and dictionary bytes once and each inscription, evidence payload and side table at its actual attributable cost. Record single-item costs, workload totals, runtime and tool steps separately. Record minimum only with complete coverage or an admissible lower certificate.

Compare a literal one-shot baseline, a fixed structured prompt, G1 vocabulary with rewrite replay, G2 typed IR with checked reuse, and a G2 ablation with equivalence-based reuse disabled. Tune only on discovery. The independent graph roster has 12 demands. The separate transfer roster has four partial automata, four rational matrix tasks and four exact-data constraint tasks. Hold out by family, including aliases and dependencies. Compare only on paired requests and equal budgets. Require no newly unsound accepts and no coverage loss before calling a byte reduction a gain. Report paired counts, refusals, unassessed cases and exact byte deltas. Unfamiliarity here means held out from the walk’s tuning and artifacts.

The source revision is the baseline for these plans. Evaluator names denote proposed contracts. Before any candidate sees a target, the custodian must pin checker bytes, dependencies, configuration, original demand, fixture custody, expected controls and output format. Later steps use the same frozen contracts. A new checker revision requires a new trial identity, control replay and a new sealed holdout if the former one was exposed.

The proposer cannot write evaluator code, choose held-out examples, alter original terms or generate host verdicts. A positive control must reproduce its expected scoped result. A negative control must be attributed to its intended fault. A crash, timeout or missing source is inconclusive. Record candidate acceptance, witnessed refutation, scoped refusal and budget exhaustion distinctly.

Each limit is a ceiling for a possible future local execution. Stop the affected branch at the first unhandled terminal, preserve the witness and remaining scope, and continue independent steps. A prior step identifier points to its planned evidence, never to evidence presumed present. Mark a dependent conclusion unassessed when its prerequisite is missing, and retain any independent control results. On three successive attempts with neither a new scoped witness nor a feasibility or cost improvement, stop that branch with STAGNATION. On equal projection and unequal demanded observations, preserve the two representatives and halt that reduction with PROJECTION_OBSTRUCTION. Any authorized lift must replay the original control and non-regression cases.

Apply REVIEWING v0.1.0 and SCORING v2.0.0 independently by axis and gate. Record exact revision, scope, checker command/version and actual exit status for future checks, and track generated, killed, survived, demonstrably equivalent, invalid, inconclusive and unrun mutants. Designated critical faults include evaluator substitution, lost original demand, invalid proof acceptance and false exact arithmetic. Use the weakest applicable assessed gate, with missing mandatory evidence unassessed. No planned mutant or output is an executed result.

Expected paths are proposed outputs, separate from the resolvable input links. Only write actual execution evidence in a future authorized run. Capture prompts with real body hashes using UTF-8, LF and no terminal newline. Write a response only for an observed reply with the true response-body hash and prompt back-reference. Provider raw/usage files require actual dispatch; local tests get local records. Apply Moscow §§1–5, with exact nine keys for operads/antibodies and the two additional kind/reciprocal dual fields for paired entries. Use prompt_sha256 (prompt_hash in the normalized model) for provenance, artifact_id for capability identity, and revision_digest for definition bytes. Applicability follows the scoped demand check. Keep capability candidates inert until separately reviewed.

## Baseline and evaluator lock (SGW-001–SGW-008)

### SGW-001 · G0

Freeze the original graph demand, rational carrier, section/dual answer shape and verdict vocabulary.

- **Inputs** [`paper.md`](../../../../atlas/ANA-004-SYMBOLGAME/paper.md), [`REVIEWING.md`](../../../../REVIEWING.md)
- **Frozen evaluator** `graph-v1`. A reviewer-owned strict parser and independent Fraction incidence checker recompute original problem, defects, dual flow/bounds/gap and required replay state. Use Lean HostFixtures for separately reported parity. Never use the candidate host as the sole oracle. [paper.md](../../../../atlas/ANA-004-SYMBOLGAME/paper.md) · [HostFixtures.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/HostFixtures.lean) · [strict_json.rs](../../../../atlas/ANA-004-SYMBOLGAME/code/src/infrastructure/strict_json.rs)
- **Positive control** A witness on the shipped path fixture matches every edge.
- **Negative control** A candidate edits an edge claim and would solve the changed problem.
- **Expected artifacts** `prompts/sgw_prompt_001.yaml`, `records/sgw_001_contract.json`
- **Budget and halt** 30 local minutes, 2 fixtures, zero paid dispatches. DEMAND_DRIFT if the original edge table or required evidence changes.

### SGW-002 · G0

Bind the offline proposer to a replay-only interface and record the independently authored evaluator, cache, dependency and corpus pins.

- **Inputs** [`mod.rs`](../../../../atlas/ANA-004-SYMBOLGAME/code/src/application/mod.rs), [`correspondence.json`](../../../../atlas/ANA-004-SYMBOLGAME/code/correspondence.json), `SGW-001`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** Reopening the pinned checker and input yields identical immutable inputs.
- **Negative control** Substitute a checker with the same name but different bytes.
- **Expected artifacts** `prompts/sgw_prompt_002.yaml`, `records/sgw_002_custody.json`
- **Budget and halt** 30 local minutes, 2 replays, zero paid dispatches. EVALUATOR_DRIFT if identity or access separation fails.

### SGW-003 · G0

Calibrate solved, obstructed and open on a path, the unit directed triangle and its uncertified initial state.

- **Inputs** [`paper.md`](../../../../atlas/ANA-004-SYMBOLGAME/paper.md), [`DiscreteCochainRetractionAndInvolutions.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/DiscreteCochainRetractionAndInvolutions.lean), `SGW-002`
- **Frozen evaluator** `graph-v1`. A reviewer-owned strict parser and independent Fraction incidence checker recompute original problem, defects, dual flow/bounds/gap and required replay state. Use Lean HostFixtures for separately reported parity. Never use the candidate host as the sole oracle. [paper.md](../../../../atlas/ANA-004-SYMBOLGAME/paper.md) · [HostFixtures.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/HostFixtures.lean) · [strict_json.rs](../../../../atlas/ANA-004-SYMBOLGAME/code/src/infrastructure/strict_json.rs)
- **Positive control** Path gives zero; triangle section (0,1,2) with (1,1,1) certifies defect 3.
- **Negative control** Zero triangle circulation is feasible but has nonzero gap.
- **Expected artifacts** `prompts/sgw_prompt_003.yaml`, `records/sgw_003_verdict-baseline.json`
- **Budget and halt** 30 local minutes, 3 fixtures and 2 mutants, zero paid dispatches. CONTROL_FAILURE on misclassified terminal.

### SGW-004 · G0

Audit strict packet validity separately from the mathematical verdict against the historical extra-bracket issue.

- **Inputs** [`strict_json.rs`](../../../../atlas/ANA-004-SYMBOLGAME/code/src/infrastructure/strict_json.rs), [`sprint_next.md`](sprint_next.md), `SGW-003`
- **Frozen evaluator** `graph-v1`. A reviewer-owned strict parser and independent Fraction incidence checker recompute original problem, defects, dual flow/bounds/gap and required replay state. Use Lean HostFixtures for separately reported parity. Never use the candidate host as the sole oracle. [paper.md](../../../../atlas/ANA-004-SYMBOLGAME/paper.md) · [HostFixtures.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/HostFixtures.lean) · [strict_json.rs](../../../../atlas/ANA-004-SYMBOLGAME/code/src/infrastructure/strict_json.rs)
- **Positive control** A brace-balanced packet and its mathematical witness each pass the respective boundary.
- **Negative control** The identical calculation with one extra closing bracket fails parse; duplicate keys fail too.
- **Expected artifacts** `prompts/sgw_prompt_004.yaml`, `records/sgw_004_strict-carrier.json`
- **Budget and halt** 30 local minutes, 3 packet variants, zero paid dispatches. CONTROL_FAILURE if the malformed packet advances state.

### SGW-005 · G0

Calibrate replay and whole-log custody around accepted, refused and retracted proposals.

- **Inputs** [`mod.rs`](../../../../atlas/ANA-004-SYMBOLGAME/code/src/application/mod.rs), [`game.rs`](../../../../atlas/ANA-004-SYMBOLGAME/code/src/domain/game.rs), `SGW-003`
- **Frozen evaluator** `graph-v1`. A reviewer-owned strict parser and independent Fraction incidence checker recompute original problem, defects, dual flow/bounds/gap and required replay state. Use Lean HostFixtures for separately reported parity. Never use the candidate host as the sole oracle. [paper.md](../../../../atlas/ANA-004-SYMBOLGAME/paper.md) · [HostFixtures.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/HostFixtures.lean) · [strict_json.rs](../../../../atlas/ANA-004-SYMBOLGAME/code/src/infrastructure/strict_json.rs)
- **Positive control** Accepted cut followed by retract restores the earlier section and extends history.
- **Negative control** Change only a refused proposal’s rationale; event projection agrees while whole-log custody differs.
- **Expected artifacts** `prompts/sgw_prompt_005.yaml`, `records/sgw_005_replay-custody.json`
- **Budget and halt** 45 local minutes, 4 logs, zero paid dispatches. PROJECTION_OBSTRUCTION for event-only log custody.

### SGW-006 · G0

Define one canonical length encoding and two cost reports for standalone and shared-decoder workloads.

- **Inputs** [`sprint_next.md`](sprint_next.md), [`paper.md`](../../../../atlas/ANA-000-ALEPH/paper.md), `SGW-002`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** Prefix-framed decoder, dictionary and payload reproduce a count from the actual bytes.
- **Negative control** Give a one-token index into an uncharged per-answer table.
- **Expected artifacts** `prompts/sgw_prompt_006.yaml`, `records/sgw_006_cost-contract.json`
- **Budget and halt** 30 local minutes, 3 encoding fixtures, zero paid dispatches. COST_UNASSESSED for missing charged bytes.

### SGW-007 · G0

Freeze two hidden rosters at family level, one shifted graph roster and one cross-domain roster of new demand contracts.

- **Inputs** [`REVIEWING.md`](../../../../REVIEWING.md), [`sg0_walk_ideas.md`](../../../../atlas/ANA-004-SYMBOLGAME/docs/sg0_walk_ideas.md), `SGW-002`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** An independently authored, sealed roster has no build-split relatives or solution-bearing dependencies.
- **Negative control** A vertex permutation and relabeling of a training graph is planted in holdout.
- **Expected artifacts** `prompts/sgw_prompt_007.yaml`, `records/sgw_007_holdout-custody.json`
- **Budget and halt** 60 local minutes, 12 graph and 12 transfer demands, zero paid dispatches. HOLDOUT_CONTAMINATED on detected overlap or premature access.

### SGW-008 · G0

Lock evaluation before tuning and register comparison arms, paired budgets and outcomes.

- **Inputs** [`REVIEWING.md`](../../../../REVIEWING.md), [`SCORING.md`](../../../../SCORING.md), `SGW-003`, `SGW-007`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** All arms receive the same raw demand, time cap, offline access and checkers.
- **Negative control** An arm receives extra retrieval or hides abstentions by reducing its denominator.
- **Expected artifacts** `prompts/sgw_prompt_008.yaml`, `records/sgw_008_baseline-lock.json`
- **Budget and halt** 30 local minutes, 5 arm manifests, zero paid dispatches. EVALUATOR_NOT_FROZEN if any pin, control or comparison term is missing.

## Prompt and vocabulary rewriting with quotient descent (SGW-009–SGW-020)

### SGW-009 · G0

Compare literal and structured prompt renderings with the same decoder and deterministic offline proposer or pre-existing paired replies.

- **Inputs** [`sprint_next.md`](sprint_next.md), [`README.md`](../../../../atlas/ANA-004-SYMBOLGAME/prompts/README.md), `SGW-008`
- **Frozen evaluator** `graph-v1`. A reviewer-owned strict parser and independent Fraction incidence checker recompute original problem, defects, dual flow/bounds/gap and required replay state. Use Lean HostFixtures for separately reported parity. Never use the candidate host as the sole oracle. [paper.md](../../../../atlas/ANA-004-SYMBOLGAME/paper.md) · [HostFixtures.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/HostFixtures.lean) · [strict_json.rs](../../../../atlas/ANA-004-SYMBOLGAME/code/src/infrastructure/strict_json.rs)
- **Positive control** Both renderings recover the exact path answer under the shared decoder.
- **Negative control** A shorter rendering loses edge orientation; identical prompt words with incompatible replies are scored separately.
- **Expected artifacts** `prompts/sgw_prompt_009.yaml`, `records/sgw_009_prompt-baseline.json`, `responses/sgw_response_009.yaml`
- **Budget and halt** 45 local minutes, 8 paired development inputs, zero paid dispatches. UNASSESSED if no paired proposer/reply source; no paid fallback.

### SGW-010 · G0

Reproduce the bound versus unbound inscription distinction and isolate parser refusal from mathematical rejection.

- **Inputs** [`sprint_next.md`](sprint_next.md), [`README.md`](../../../../atlas/ANA-004-SYMBOLGAME/prompts/README.md), `SGW-009`
- **Frozen evaluator** `graph-v1`. A reviewer-owned strict parser and independent Fraction incidence checker recompute original problem, defects, dual flow/bounds/gap and required replay state. Use Lean HostFixtures for separately reported parity. Never use the candidate host as the sole oracle. [paper.md](../../../../atlas/ANA-004-SYMBOLGAME/paper.md) · [HostFixtures.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/HostFixtures.lean) · [strict_json.rs](../../../../atlas/ANA-004-SYMBOLGAME/code/src/infrastructure/strict_json.rs)
- **Positive control** A bound symbol expands to the same declared rational-graph demand.
- **Negative control** Delete its binding or change its referent while retaining the spelling.
- **Expected artifacts** `prompts/sgw_prompt_010.yaml`, `records/sgw_010_binding-control.json`
- **Budget and halt** 30 local minutes, 4 variants, zero paid dispatches. UNBOUND_OPERATION before proposal dispatch.

### SGW-011 · G1

Build a finite versioned vocabulary for graph terms, moves and partial expansion, rejecting cycles and type mismatch.

- **Inputs** [`Rewriting.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean), [`README.md`](../../../../atlas/ANA-004-SYMBOLGAME/prompts/README.md), `SGW-010`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** A macro with typed endpoints expands to a literal replayable path.
- **Negative control** A recursive macro or endpoint-swapped invocation cannot produce a valid expansion.
- **Expected artifacts** `prompts/sgw_prompt_011.yaml`, `records/sgw_011_vocabulary.json`
- **Budget and halt** 60 local minutes, ≤12 entries and 16 expansions, zero paid dispatches. INVALID_BINDING or EXHAUSTED_SEARCH_BUDGET at fuel cap.

### SGW-012 · G1

Compare independent position-by-position rewrite replay with bounded Rust reachability.

- **Inputs** [`rewrite.rs`](../../../../atlas/ANA-004-SYMBOLGAME/code/src/domain/rewrite.rs), [`Rewriting.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean), `SGW-011`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** A declared rule at the correct position yields the expected word and a genuinely closed finite set.
- **Negative control** An edited position fails; an expanding system at the cap has incomplete reachability.
- **Expected artifacts** `prompts/sgw_prompt_012.yaml`, `records/sgw_012_rewrite-replay.json`
- **Budget and halt** 45 local minutes, 12 paths and 1 capped cycle, zero paid dispatches. OPEN_REACHABILITY for an incomplete enumeration.

### SGW-013 · G1

Check the quotient’s observed labels before trying to descend any move.

- **Inputs** [`FutureFaithfulness.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean), [`REVIEWING.md`](../../../../REVIEWING.md), `SGW-011`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** Two same-block states with equal declared observation vectors preserve the demand.
- **Negative control** Pair different demands that share an abbreviated screen label.
- **Expected artifacts** `prompts/sgw_prompt_013.yaml`, `records/sgw_013_observations.json`
- **Budget and halt** 35 local minutes, ≤16 states, zero paid dispatches. PROJECTION_OBSTRUCTION on a witnessed unequal label.

### SGW-014 · G1

Resolve enabledness for each declared partial move, including typed refusals.

- **Inputs** [`Rewriting.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean), [`FutureFaithfulness.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean), `SGW-013`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** A guarded move is enabled on every representative of its eligible block.
- **Negative control** Two equal-core inscriptions differ only in binding presence, so one refuses.
- **Expected artifacts** `prompts/sgw_prompt_014.yaml`, `records/sgw_014_enabledness.json`
- **Budget and halt** 35 local minutes, ≤128 state-action queries, zero paid dispatches. PROJECTION_OBSTRUCTION on one-sided enabledness.

### SGW-015 · G1

Check equality of successor blocks on all pairs with both moves enabled.

- **Inputs** [`Rewriting.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean), [`ContextualRewritingAndTapes.lean`](../../../../atlas/000-ANOMALON/lean4/ContextualRewritingAndTapes.lean), `SGW-014`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** Two concrete lexical aliases rewrite to the same successor block.
- **Negative control** A position-dependent rule acts on hidden text and splits successor blocks.
- **Expected artifacts** `prompts/sgw_prompt_015.yaml`, `records/sgw_015_successor-kernel.json`
- **Budget and halt** 40 local minutes, ≤256 pair-action checks, zero paid dispatches. PROJECTION_OBSTRUCTION when a pair diverges.

### SGW-016 · G1

Compute a future-stable partition with a separate product-graph search and return shortest distinguishing words.

- **Inputs** [`FutureFaithfulness.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean), [`Apeiron.lean`](../../../../atlas/000-APEIRON/lean4/Apeiron.lean), `SGW-015`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** Small bisimilar aliases agree through exhaustion of the reachable product.
- **Negative control** The delayed refusal fixture agrees initially but differs after a continuation.
- **Expected artifacts** `prompts/sgw_prompt_016.yaml`, `records/sgw_016_future-words.json`
- **Budget and halt** 50 local minutes, ≤32 states and 6 moves, zero paid dispatches. EXHAUSTED_SEARCH_BUDGET if any required product is incomplete.

### SGW-017 · G1

Compare strict-cost progress with native equal-defect translations and retraction.

- **Inputs** [`game.rs`](../../../../atlas/ANA-004-SYMBOLGAME/code/src/domain/game.rs), [`paper_claim_ledger.md`](../../../../atlas/000-ANOMALON/paper_claim_ledger.md), `SGW-005`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** A strict feasible rewrite lowers the frozen cost; bounded retraction is recorded separately.
- **Negative control** A constant-shift two-cycle keeps graph defect unchanged and never improves the research score.
- **Expected artifacts** `prompts/sgw_prompt_017.yaml`, `records/sgw_017_stagnation.json`
- **Budget and halt** 30 local minutes, 2 cycles of ≤8 transitions, zero paid dispatches. STAGNATION after 3 equal-cost/no-new-demand-witness proposals.

### SGW-018 · G1

Lift a failed projection with the smallest tested binding or enabledness flag, then replay the original demand.

- **Inputs** [`Rewriting.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean), [`operads_and_antibodies.md`](../../../../atlas/ANA-000-ALEPH/operads_and_antibodies.md), `SGW-014`, `SGW-016`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** The restored binding bit separates the witnessed failing pair without breaking former controls.
- **Negative control** Rename the demand or append a flag constant on the failing pair.
- **Expected artifacts** `prompts/sgw_prompt_018.yaml`, `records/sgw_018_lift-replay.json`
- **Budget and halt** 45 local minutes, 4 candidate lifts, zero paid dispatches. RESIDUAL_OBSTRUCTION if no authorized refinement survives.

### SGW-019 · G1

Compare fixed-decoder shortest codes with joint decoder/data search over a declared finite registry.

- **Inputs** [`sprint_next.md`](sprint_next.md), `SGW-006`, `SGW-018`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** An enumerated minimum agrees with independent sort by exact charged code length.
- **Negative control** A highly tailored decoder saves payload bytes while increasing charged total.
- **Expected artifacts** `prompts/sgw_prompt_019.yaml`, `records/sgw_019_paired-cost.json`
- **Budget and halt** 50 local minutes, 4 decoders × 8 demands × 16 codes, zero paid dispatches. BEST_FOUND if coverage is incomplete; no minimum claim.

### SGW-020 · G1

Freeze one G1 contender and compare with the G0 arms on the same development requests.

- **Inputs** [`sprint_next.md`](sprint_next.md), [`REVIEWING.md`](../../../../REVIEWING.md), `SGW-008`, `SGW-019`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** A viable contender preserves all required verdicts and saves at least one charged byte.
- **Negative control** A contender saves bytes only by dropping typed refusals.
- **Expected artifacts** `prompts/sgw_prompt_020.yaml`, `records/sgw_020_g1-gate.json`
- **Budget and halt** 45 local minutes, ≤8 pairs and 2 tie-breaks, zero paid dispatches. STAGNATION at no added coverage or verified byte gain; retain baseline.

## Aleph IR equivalence and demand-relative compression (SGW-021–SGW-032)

### SGW-021 · G2

Define a finite typed IR shard for graph demands/certificates and partial transition systems.

- **Inputs** [`paper.md`](../../../../atlas/ANA-000-ALEPH/paper.md), [`paper_rust_reference_map.yaml`](../../../../atlas/ANA-000-ALEPH/paper_rust_reference_map.yaml), `SGW-020`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** Two representations with explicit types and term maps import to well-typed objects.
- **Negative control** Reuse a graph result across mismatched coefficient rings or weight terms.
- **Expected artifacts** `prompts/sgw_prompt_021.yaml`, `records/sgw_021_typed-shard.json`
- **Budget and halt** 60 local minutes, ≤24 objects, zero paid dispatches. TYPE_OR_TERMS_MISMATCH.

### SGW-022 · G2

Separate source occurrence, revision byte deduplication and stable definition identity.

- **Inputs** [`enc_moscow_codex.md`](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md), `SGW-021`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** Same revision bytes from two prompts yield one revision and two occurrences.
- **Negative control** Two artifacts shared by a prompt hash have different types and definitions.
- **Expected artifacts** `prompts/sgw_prompt_022.yaml`, `records/sgw_022_identity-index.json`
- **Budget and halt** 35 local minutes, ≤12 occurrences, zero paid dispatches. IDENTITY_CONFLICT if genealogy selects capability identity.

### SGW-023 · G2

Compare byte or syntax hashes against a typed equivalence checker on relabeled graphs.

- **Inputs** [`paper.md`](../../../../atlas/ANA-000-ALEPH/paper.md), [`DiscreteCochainRetractionAndInvolutions.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/DiscreteCochainRetractionAndInvolutions.lean), `SGW-022`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** Use a checked vertex/edge bijection and transport orientation, signs, weights and dual.
- **Negative control** Keep graph topology and mutate one rational edge weight.
- **Expected artifacts** `prompts/sgw_prompt_023.yaml`, `records/sgw_023_equivalence.json`
- **Budget and halt** 50 local minutes, 10 cases and 4 relabeling mutants, zero paid dispatches. NO_EQUIVALENCE_WITNESS when any transport square fails.

### SGW-024 · G2

Construct a normal form for ≤6 states with total or explicitly refusal-labeled deterministic moves.

- **Inputs** [`FutureFaithfulness.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean), [`paper.md`](../../../../atlas/ANA-000-ALEPH/paper.md), `SGW-021`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** Permuted states of the same stabilized machine yield the same selected representative under the pinned order.
- **Negative control** An otherwise identical machine adds a delayed refusal and must split.
- **Expected artifacts** `prompts/sgw_prompt_024.yaml`, `records/sgw_024_canonical-normal-form.json`
- **Budget and halt** 60 local minutes, 12 systems and exhaustive tie checks, zero paid dispatches. EXHAUSTED_SEARCH_BUDGET before exhaustion of admitted representatives.

### SGW-025 · G2

Test one finite construction under a scale change using Apeiron’s period-three lamp and one-missed-flash family.

- **Inputs** [`paper.md`](../../../../atlas/000-APEIRON/paper.md), [`Apeiron.lean`](../../../../atlas/000-APEIRON/lean4/Apeiron.lean), `SGW-024`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** A separating word witnesses each required split at a registered N; charge the short program independently.
- **Negative control** Two devices agree on the observed prefix and differ at the held-out continuation.
- **Expected artifacts** `prompts/sgw_prompt_025.yaml`, `records/sgw_025_finite-scale.json`
- **Budget and halt** 45 local minutes, N=7,10,16,25 with bounded product checks, zero paid dispatches. SCALE_CLAIM_UNASSESSED outside the checked family or absent a separate argument.

### SGW-026 · G2

Specify the capability P, original representation R, operation O, frozen demand family and finite retention lattice.

- **Inputs** [`operads_and_antibodies.md`](../../../../atlas/ANA-000-ALEPH/operads_and_antibodies.md), [`enc_moscow_codex.md`](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md), `SGW-023`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** Deleting original file names preserves graph certificate transport.
- **Negative control** Deleting the coefficient domain merges a rational solution with an integer-infeasible demand.
- **Expected artifacts** `prompts/sgw_prompt_026.yaml`, `records/sgw_026_retention-lattice.json`
- **Budget and halt** 40 local minutes, ≤6 retained fields, zero paid dispatches. PROJECTION_OBSTRUCTION if a demanded result varies inside a fiber.

### SGW-027 · G2

Compute candidate O_min by enumerating retained fields, recording collisions and Pareto or incomparable minima.

- **Inputs** [`enc_moscow_codex.md`](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md), [`paper_claim_ledger.md`](../../../../atlas/000-ANOMALON/paper_claim_ledger.md), `SGW-026`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** A minimal verified subset passes all lattice nodes below it through independent comparison.
- **Negative control** Search stops after one locally irreducible subset even though a smaller incomparable set exists.
- **Expected artifacts** `prompts/sgw_prompt_027.yaml`, `records/sgw_027_minimal-preconditions.json`
- **Budget and halt** 60 local minutes, ≤64 subsets and 24 demands each, zero paid dispatches. BEST_FOUND if any better candidate is unassessed.

### SGW-028 · G2

Measure two modes of forgetting: operational omission versus decodable archival storage.

- **Inputs** [`paper.md`](../../../../atlas/ANA-000-ALEPH/paper.md), `SGW-006`, `SGW-027`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** Round-trip archival mode recovers all bytes including residuals and metadata.
- **Negative control** An MDL proxy reduction is presented as measured archival compression with omitted residual.
- **Expected artifacts** `prompts/sgw_prompt_028.yaml`, `records/sgw_028_compression-accounting.json`
- **Budget and halt** 40 local minutes, 4 candidate/baseline pairs, zero paid dispatches. COST_UNASSESSED when decoder or side-information is missing.

### SGW-029 · G2

Exercise retrieval, equivalent match and verified caching separately on exact witnesses.

- **Inputs** [`REVIEWING.md`](../../../../REVIEWING.md), [`enc_moscow_codex.md`](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md), `SGW-023`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** A cached certificate matches revision and terms and is independently rechecked.
- **Negative control** Inject stale evidence and two same-title records of different domains.
- **Expected artifacts** `prompts/sgw_prompt_029.yaml`, `records/sgw_029_cache-boundary.json`
- **Budget and halt** 45 local minutes, 6 positives and 4 negatives, zero paid dispatches. STALE_OR_AMBIGUOUS_EVIDENCE.

### SGW-030 · G2

Test verified proof transport and composition via one explicit common interface and no new axioms.

- **Inputs** [`1.6.DemandRelativeElimination.lean`](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean), [`REVIEWING.md`](../../../../REVIEWING.md), `SGW-029`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** Transport a finite circulation certificate through two compatible bijections with direct check.
- **Negative control** Compose otherwise valid certificates with incompatible intermediate carrier or stronger output terms.
- **Expected artifacts** `prompts/sgw_prompt_030.yaml`, `records/sgw_030_composition.json`
- **Budget and halt** 60 local minutes, 4 single transports and 4 joins, zero paid dispatches. COMPOSITION_MISMATCH; isolate each locally valid result.

### SGW-031 · G2

Apply pre-dispatch routing among exact cache replay, local typed operation and an unavailable exploration route.

- **Inputs** [`sprint_next.md`](sprint_next.md), [`enc_moscow_codex.md`](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md), `SGW-029`, `SGW-030`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** An independently valid cache miss is served by an applicable local operation.
- **Negative control** An unbound operation or absent executable is passed off as a solved result.
- **Expected artifacts** `prompts/sgw_prompt_031.yaml`, `records/sgw_031_routing-table.json`
- **Budget and halt** 45 local minutes, 12 routing packets, zero paid dispatches. OUT_OF_SCOPE or UNBOUND_OPERATION before dispatch.

### SGW-032 · G2

Lock G2 candidates, translations and comparators before the sealed corpus is opened.

- **Inputs** [`paper.md`](../../../../atlas/ANA-000-ALEPH/paper.md), [`REVIEWING.md`](../../../../REVIEWING.md), `SGW-007`, `SGW-031`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** Pinned model, dictionaries, checker and acceptance/reporting contract are immutable at handoff.
- **Negative control** A late dictionary entry corresponding to a held-out family enters the release.
- **Expected artifacts** `prompts/sgw_prompt_032.yaml`, `records/sgw_032_g2-lock.json`
- **Budget and halt** 30 local minutes, 5 arm pins and 2 audits, zero paid dispatches. HOLDOUT_CONTAMINATED or EVALUATOR_DRIFT.

## Held-out transfer and adversarial refutation (SGW-033–SGW-042)

### SGW-033 · G2

Replay once on the shifted graph roster across disconnected, rational-weight and orientation variants.

- **Inputs** [`paper.md`](../../../../atlas/ANA-004-SYMBOLGAME/paper.md), [`DiscreteCochainRetractionAndInvolutions.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/DiscreteCochainRetractionAndInvolutions.lean), `SGW-032`
- **Frozen evaluator** `graph-v1`. A reviewer-owned strict parser and independent Fraction incidence checker recompute original problem, defects, dual flow/bounds/gap and required replay state. Use Lean HostFixtures for separately reported parity. Never use the candidate host as the sole oracle. [paper.md](../../../../atlas/ANA-004-SYMBOLGAME/paper.md) · [HostFixtures.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/HostFixtures.lean) · [strict_json.rs](../../../../atlas/ANA-004-SYMBOLGAME/code/src/infrastructure/strict_json.rs)
- **Positive control** Each original-demand witness is judged against the independent oracle.
- **Negative control** A topology match ignores reversed edge orientation or componentwise flow balance.
- **Expected artifacts** `prompts/sgw_prompt_033.yaml`, `records/sgw_033_shifted-graphs.json`, `responses/sgw_response_033.yaml`
- **Budget and halt** 60 local minutes, 12 demands per arm, zero paid dispatches. CONTROL_FAILURE on unsound acceptance; preserve paired abstentions.

### SGW-034 · G2

Compare frozen IR on independently generated partial automata with new action words and refusal observations.

- **Inputs** [`FutureFaithfulness.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean), [`paper.md`](../../../../atlas/000-APEIRON/paper.md), `SGW-032`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** Two machines agree after every shared reachable continuation under matched reset states.
- **Negative control** No matched reset state makes a proposed equivalence vacuous.
- **Expected artifacts** `prompts/sgw_prompt_034.yaml`, `records/sgw_034_unseen-automata.json`
- **Budget and halt** 45 local minutes, 4 demands per arm, zero paid dispatches. NO_EQUIVALENCE_WITNESS or EXHAUSTED_SEARCH_BUDGET.

### SGW-035 · G2

Apply bounded candidate transfer to exact matrix identities under changed dimensions and field terms.

- **Inputs** [`paper_claim_ledger.md`](../../../../atlas/000-APEIRON/paper_claim_ledger.md), [`REVIEWING.md`](../../../../REVIEWING.md), `SGW-032`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** A signed permutation intertwines two maps over the same rational field and is replayed exactly.
- **Negative control** Same syntax after reduction modulo 2 erases the sign distinction in the original rational demand.
- **Expected artifacts** `prompts/sgw_prompt_035.yaml`, `records/sgw_035_unseen-matrices.json`
- **Budget and halt** 45 local minutes, 4 demands per arm, zero paid dispatches. OUT_OF_SCOPE on absent field or correspondence.

### SGW-036 · G2

Route unfamiliar exact-data constraints with non-applicable graph methods as prespecified rejection cases.

- **Inputs** [`sprint_next.md`](sprint_next.md), [`enc_moscow_codex.md`](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md), `SGW-032`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** Finite rational conservation constraints with a checked incidence isomorphism receive a graph certificate.
- **Negative control** A nonlinear bilinear constraint system has no checked incidence bridge.
- **Expected artifacts** `prompts/sgw_prompt_036.yaml`, `records/sgw_036_unseen-constraints.json`
- **Budget and halt** 45 local minutes, 4 demands per arm, zero paid dispatches. OUT_OF_SCOPE before local execution.

### SGW-037 · G2

Challenge hard invariants with stale, malformed, replay-projection, and faulty-successor mutants.

- **Inputs** [`REVIEWING.md`](../../../../REVIEWING.md), [`strict_json.rs`](../../../../atlas/ANA-004-SYMBOLGAME/code/src/infrastructure/strict_json.rs), `SGW-033`, `SGW-034`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** The original checker accepts valid paired cases and rejects all designated critical counterexamples.
- **Negative control** A mutant bypasses exact field parsing, stale-certificate rejection or enabledness.
- **Expected artifacts** `prompts/sgw_prompt_037.yaml`, `records/sgw_037_critical-mutations.json`
- **Budget and halt** 60 local minutes, 12 mutants, zero paid dispatches. CONTROL_FAILURE on a surviving critical mutant; UNASSESSED for an unrun or inconclusive critical mutant.

### SGW-038 · G2

Test scale transfer beyond the proof depth used in development with separating continuations fixed by custody.

- **Inputs** [`paper.md`](../../../../atlas/000-APEIRON/paper.md), [`Apeiron.lean`](../../../../atlas/000-APEIRON/lean4/Apeiron.lean), `SGW-025`, `SGW-034`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** A frozen recognizer correctly abstains outside its stated finite state bounds.
- **Negative control** A longer unseen distinguishing word falsifies a proposed unrestricted equivalence.
- **Expected artifacts** `prompts/sgw_prompt_038.yaml`, `records/sgw_038_future-scale-holdout.json`
- **Budget and halt** 45 local minutes, 4 long words and 2 cutoff controls, zero paid dispatches. SCOPE_LIMIT outside justified bounds.

### SGW-039 · G2

Aggregate cost and accuracy across paired arms, accounting for misses, typed refusals, runtime and baseline coverage.

- **Inputs** [`paper.md`](../../../../atlas/ANA-000-ALEPH/paper.md), [`sprint_next.md`](sprint_next.md), `SGW-033`, `SGW-034`, `SGW-035`, `SGW-036`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** A recomputation uses all fixed denominators and reproduces charged paired totals.
- **Negative control** A method removes failed inputs from its denominator or treats an out-of-scope answer as a solved task.
- **Expected artifacts** `prompts/sgw_prompt_039.yaml`, `records/sgw_039_paired-outcomes.json`
- **Budget and halt** 45 local minutes, 2 independent summaries, zero paid dispatches. INCOMPLETE_EVIDENCE on missing relevant rows.

### SGW-040 · G2

Probe the stagnation policy with identical deterministic proposal streams under refinement-only and milestone routing.

- **Inputs** [`sg0_walk_ideas.md`](../../../../atlas/ANA-004-SYMBOLGAME/docs/sg0_walk_ideas.md), [`sprint_next.md`](sprint_next.md), `SGW-017`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** A scheduled new demand exposes a previously unavailable required distinction and its lift is replayable.
- **Negative control** An unrelated easy demand raises score while superseding the declared milestone.
- **Expected artifacts** `prompts/sgw_prompt_040.yaml`, `records/sgw_040_milestone-routing.json`
- **Budget and halt** 45 local minutes, 2 × 12 proposals, zero paid dispatches. STAGNATION after 3 non-improvements; DEMAND_DRIFT on failed milestone match.

### SGW-041 · G2

Challenge the resource model using lookup-table memorization, feature leakage and evaluator-directed payloads.

- **Inputs** [`sprint_next.md`](sprint_next.md), [`REVIEWING.md`](../../../../REVIEWING.md), `SGW-037`, `SGW-039`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** Frozen independent raw-demand evaluation rejects a short false answer despite candidate self-score.
- **Negative control** A decoder ships answer data as supposedly free shared vocabulary or tries to set the verdict.
- **Expected artifacts** `prompts/sgw_prompt_041.yaml`, `records/sgw_041_metric-refutation.json`
- **Budget and halt** 45 local minutes, 6 controls, zero paid dispatches. CONTROL_FAILURE or COST_UNASSESSED.

### SGW-042 · G2

Adjudicate the transfer envelope per demand family and label best-found, genuine minimum, off-scope and unresolved outcomes.

- **Inputs** [`paper_claim_ledger.md`](../../../../atlas/000-ANOMALON/paper_claim_ledger.md), [`REVIEWING.md`](../../../../REVIEWING.md), `SGW-037`, `SGW-039`, `SGW-041`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** An independent reader reconstructs all reported witnesses and counts from the pinned manifests.
- **Negative control** Any family-wide claim rests on a single matching fixture or an unassessed critical control.
- **Expected artifacts** `prompts/sgw_prompt_042.yaml`, `records/sgw_042_transfer-adjudication.json`
- **Budget and halt** 45 local minutes, 2 independent readings, zero paid dispatches. UNASSESSED for missing controls or custody.

## Consolidation and G3 readiness (SGW-043–SGW-050)

### SGW-043 · G2

Extract one typed reusable replay/transport operation and compare with FOP-06 and related owners.

- **Inputs** [`operads_and_antibodies.md`](../../../../atlas/ANA-000-ALEPH/operads_and_antibodies.md), [`enc_moscow_codex.md`](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md), `SGW-030`, `SGW-042`
- **Frozen evaluator** `ir-v1`. Check types, domain, term correspondence, transport and all original-demand observations by independent exact replay, outside the index or decoder under test. A hash match may locate bytes and cannot discharge mathematical equivalence. [paper.md](../../../../atlas/ANA-000-ALEPH/paper.md) · [REVIEWING.md](../../../../REVIEWING.md) · [1.6.DemandRelativeElimination.lean](../../../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean)
- **Positive control** A typed operation preserves the original demand at two justified instantiations.
- **Negative control** Two differently named candidates with the same definition would be registered as distinct.
- **Expected artifacts** `prompts/sgw_prompt_043.yaml`, `records/sgw_043_typed-operad.json`, `operads/sgw_operad_typed-operad.json`
- **Budget and halt** 45 local minutes, 2 positive transports and 3 dup comparisons, zero paid dispatches. NO_EQUIVALENCE_WITNESS for unresolved owner mapping.

### SGW-044 · G2

Distill checked lost-binding and future-enabledness collisions into scoped antibodies.

- **Inputs** [`operads_and_antibodies.md`](../../../../atlas/ANA-000-ALEPH/operads_and_antibodies.md), [`Rewriting.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean), `SGW-018`, `SGW-037`
- **Frozen evaluator** `rewrite-v1`. Run a separate literal replayer and finite-state product checker over the declared action table, exact costs, enabledness and typed observations, with Lean statements as terms. Return a shortest separating word or an exhaustion flag. [Rewriting.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/Rewriting.lean) · [FutureFaithfulness.lean](../../../../atlas/ANA-004-SYMBOLGAME/lean/FutureFaithfulness.lean)
- **Positive control** A witnessed collision reproduces and a valid quotient is left alone.
- **Negative control** An antibody flags ordinary byte-different aliases that preserve the entire declared action family.
- **Expected artifacts** `prompts/sgw_prompt_044.yaml`, `records/sgw_044_projection-antibody.json`, `antibodies/sgw_antibody_projection-antibody.json`
- **Budget and halt** 40 local minutes, 2 witness/repaired pairs, zero paid dispatches. UNASSESSED if only a hypothetical trigger exists.

### SGW-045 · G2

Pair schema-conforming rules, patterns and skill/antiskill candidates around original-demand replay.

- **Inputs** [`enc_moscow_codex.md`](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md), [`operads_and_antibodies.md`](../../../../atlas/ANA-000-ALEPH/operads_and_antibodies.md), `SGW-043`, `SGW-044`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** Each dual is reciprocal, evidence-backed and separates a genuine trigger from a matching control.
- **Negative control** Orphan dual or prompt hash elevated to artifact identity.
- **Expected artifacts** `prompts/sgw_prompt_045.yaml`, `records/sgw_045_paired-consolidation.json`, `rules/sgw_rule_paired-consolidation.json`, `rules/sgw_antirule_paired-consolidation.json`, `patterns/anti/sgw_pattern_ap_paired-consolidation.json`, `patterns/helpful/sgw_pattern_hp_paired-consolidation.json`, `skills/sgw_skill_paired-consolidation.json`, `antiskills/sgw_antiskill_paired-consolidation.json`
- **Budget and halt** 45 local minutes, 3 dual pairs and 2 revisions, zero paid dispatches. SCHEMA_OR_EVIDENCE_GAP; leave candidates inert.

### SGW-046 · G3

Specify a Rust-to-Lean refinement target over one bounded cut/dual boundary, with explicit observables and encoding assumptions.

- **Inputs** [`correspondence.json`](../../../../atlas/ANA-004-SYMBOLGAME/code/correspondence.json), [`paper.md`](../../../../atlas/ANA-004-SYMBOLGAME/paper.md), [`game.rs`](../../../../atlas/ANA-004-SYMBOLGAME/code/src/domain/game.rs), [`HostFixtures.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/HostFixtures.lean), `SGW-042`
- **Frozen evaluator** `kernel-v1`. Use pinned Lean kernel, separate statement-to-claim audit and transitive dependency inventory. Keep candidate generator and Rust/Python checker outside the kernel trust decision. Verify any finite cross-language case against independent exact arithmetic. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md)
- **Positive control** State relation maps exact rationals, section, residual, eligible move and semantic verdict.
- **Negative control** A purported bridge silently drops typed refusal or equates digest identity with Lean state equality.
- **Expected artifacts** `prompts/sgw_prompt_046.yaml`, `records/sgw_046_refinement-target.json`
- **Budget and halt** 60 local minutes, 1 target and 4 interface cases, zero paid dispatches. UNASSESSED for any unexpressed boundary.

### SGW-047 · G3

Replay small candidate G3 proof/serialization design against a fixed kernel and independent witness evaluator.

- **Inputs** [`HostFixtures.lean`](../../../../atlas/ANA-004-SYMBOLGAME/lean/HostFixtures.lean), [`SCORING.md`](../../../../SCORING.md), `SGW-046`
- **Frozen evaluator** `kernel-v1`. Use pinned Lean kernel, separate statement-to-claim audit and transitive dependency inventory. Keep candidate generator and Rust/Python checker outside the kernel trust decision. Verify any finite cross-language case against independent exact arithmetic. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md)
- **Positive control** An explicit tiny graph certificate elaborates and replays under pinned assumptions.
- **Negative control** A mismapped theorem states only an identity implication or uses an unfinished transitive proof.
- **Expected artifacts** `prompts/sgw_prompt_047.yaml`, `records/sgw_047_trusted-proof-check.json`
- **Budget and halt** 60 local minutes, 1 declaration and 3 mutants, zero paid dispatches. TRUST_BOUNDARY_FAILURE for invalid proof acceptance.

### SGW-048 · G3

Challenge any claimed implementation correspondence with independent mismatch injection at the parser, model and join.

- **Inputs** [`correspondence.json`](../../../../atlas/ANA-004-SYMBOLGAME/code/correspondence.json), [`strict_json.rs`](../../../../atlas/ANA-004-SYMBOLGAME/code/src/infrastructure/strict_json.rs), [`REVIEWING.md`](../../../../REVIEWING.md), `SGW-047`
- **Frozen evaluator** `kernel-v1`. Use pinned Lean kernel, separate statement-to-claim audit and transitive dependency inventory. Keep candidate generator and Rust/Python checker outside the kernel trust decision. Verify any finite cross-language case against independent exact arithmetic. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md)
- **Positive control** Pinned implementations agree with shared cases and one new bounded fixture under separate execution.
- **Negative control** Valid parser shape paired with wrong orientation or stale expected state defeats cross-boundary soundness.
- **Expected artifacts** `prompts/sgw_prompt_048.yaml`, `records/sgw_048_refinement-adversary.json`
- **Budget and halt** 60 local minutes, 8 shared cases and 4 mutants, zero paid dispatches. COMPOSITION_MISMATCH; treat parity as fixture evidence.

### SGW-049 · G3

Prepare a fail-closed review record with custody, weakest-link gate status and all negative outcomes retained.

- **Inputs** [`REVIEWING.md`](../../../../REVIEWING.md), [`SCORING.md`](../../../../SCORING.md), [`enc_moscow_codex.md`](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md), `SGW-042`, `SGW-045`, `SGW-048`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** A separate adjudicator can trace every finding to terms and source/receipt scope.
- **Negative control** A draft upgrades unavailable formal evidence or counts timeout as a kill.
- **Expected artifacts** `prompts/sgw_prompt_049.yaml`, `records/sgw_049_review-adjudication.json`
- **Budget and halt** 45 local minutes, 1 record and 1 adversarial pass, zero paid dispatches. UNASSESSED or CONTROL_FAILURE according to established evidence.

### SGW-050 · G3

Issue a readiness decision for a bounded later G3 tranche conditioned on original-demand preservation and covered critical controls.

- **Inputs** [`REVIEWING.md`](../../../../REVIEWING.md), [`sprint_next.md`](sprint_next.md), `SGW-046`, `SGW-049`
- **Frozen evaluator** `audit-v1`. An independent custodian recomputes count, pins, schema, controls and decision from raw evidence and a fixed decision table. When handling costs, count complete serialized byte lengths and keep nonresponses in denominators. [REVIEWING.md](../../../../REVIEWING.md) · [SCORING.md](../../../../SCORING.md) · [enc_moscow_codex.md](../../../../atlas/ANA-002-MOSCOW/.codex/encyclopedia/enc_moscow_codex.md)
- **Positive control** The review locates explicit refinement terms, frozen V and reproducible controls for the slice.
- **Negative control** A changed kernel self-certifies or a missing bridge is treated as completed.
- **Expected artifacts** `prompts/sgw_prompt_050.yaml`, `records/sgw_050_readiness.json`
- **Budget and halt** 30 local minutes, one decision and one replay, zero paid dispatches. G3_NOT_READY if mandatory evidence is missing or the trusted boundary fails.

## Claim envelope

- **Supports** A bounded design comparing prompt, vocabulary and typed IR under frozen original-demand evaluation, with a separate G3 readiness test.
- **Does not support** A measured learning gain, cross-domain success, a completed Rust–Lean refinement, or evaluator adequacy beyond the declared controls.
- **Narrowest defensible claim** Each of 50 planned experiments pairs an original-demand check with a falsifier and a finite stop rule.
- **Next test needed** Custodian lock and independent calibration on the path, triangle and refused/corrupted replay inputs before any candidate tuning.
