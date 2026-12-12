# Woland — 002: First consolidation

**Date:** 2026-12-11
**Status:** working excavation; proposed dispositions only.
**AuthorityEffect:** None.

This note compresses the first fourteen supplied documents into a working register. It is not a new architecture, a replacement for the mathematical monographs, or permission to delete source material.

## 1. The three strands

| Strand | Recovered contribution |
| --- | --- |
| March Omega Engine | Perception, competing candidates, obstruction repair, verdict, trace; learning from failures. |
| August Symbol Game / Moscow operads / PFP | Explicit local contexts, typed checks, repair vs extension, bound evidence, partial composition, representation losses. |
| December Woland–Aleph | A concrete experiment in which a small swarm constructs, checks, integrates and learns from native Lean mathematics. |

The strands are not three competing engines. The first supplies faculties and experimental instruments; the second supplies distinctions and constraints; the third is a proposed application in which to test them. Do not infer that the third defines the general engine.

## 2. Small mathematical spine recovered from the Symbol Game

Primitive Difference in OE-001 v3 is a nullary mark `<>`, not a pair, metric, graph, or carrier. Executable structure is declared downstream:

$$
C=(X_C,Q_C,\operatorname{check}_C,\mathcal R_C).
$$

`check(q,x)` returns `Pass`, `Fail(witness)`, or `Unknown(reason)`.

$$
\Omega_C(x)=\{(q,w):\operatorname{check}_C(q,x)=\operatorname{Fail}(w)\}.
$$

An empty failure set is not enough: every required check must pass for acceptance. Retain the entire status map. This describes the declared executable context, not all reality or everything an actor could observe.

Same-context repair (R1): a licensed partial operation or composable path that resolves the obligation while preserving protected distinctions and not silently changing context.

Structural exhaustion:

$$
E_C(x)\iff \forall y\in\operatorname{Reach}_C(x),\ \exists q,w:\operatorname{check}_C(q,y)=\operatorname{Fail}(w).
$$

The reachability universe must be complete for the declared repairs; unknown, timeout, and failure to find a path do not establish exhaustion.

Extension (R2): the August text licenses assessment only after exhaustion. A candidate adds explicit structure, binds it to an obstruction, preserves the old language at the specified scope, supports descent on old data, and is assessed for relative minimality. The lift/descent law is $U(\iota(x))=x$ on old data; it is not unrestricted semantic conservativity. Ties and open obligations survive.

Decision pending: may Woland propose or explore extensions before R1 is exhausted? This would modify the August rule, not merely rename it. Keep exploration, necessity, assessment, and admission distinct. Do not choose a policy here.

Source: OE-001 §§1–6; Excavation 001 §3A.

## 3. Recovered faculties (not a pipeline)

| ID | Faculty or distinction | Retain without the original machinery |
| --- | --- | --- |
| W-01 | Perception | Original stimulus and its presentation are not identical. |
| W-02 | Construction and branching | Construct alternatives; do not collapse disagreement into a vote or average. |
| W-03 | Obstruction and repair | Identify a failed obligation; change a candidate, representation, or context explicitly. |
| W-04 | Critique and checking | A critique proposes an issue; a checker establishes a scoped result. Bind both to the relevant candidate. |
| W-05 | Integration | A locally successful result must still meet the receiving context's composition requirements. |
| W-06 | Trace and narrative | Preserve evidence, failures, unknowns, and context changes; present them appropriately to different recipients. |
| W-07 | Compost | Reuse valid fragments, counterexamples, tactics, and observations from unsuccessful attempts. |
| W-08 | Crystallization | Promote a specific artifact or policy only under its own checks; promotion is not proof or external authority in general. |
| W-09 | Cost and effects | Account for resources and permissions independently of mathematical validity. |

The five March operations Perception → Branching → Healing → Verdict → Trace are a particular organization of some faculties, not an established universal sequence. The literary vocabulary remains useful: Hella (preflight), Begemot (generation), Koroviev (critique), Woland (assessment), Margarita (mathematical and safety checks kept separate), Bezdomny (failure mining), Abadonna (cost), Pilate (constraint auditing, residuals and compression). These descriptions are recovered from The White Barn; no permanent assignment of faculty to actor or model is imposed. The other characters/roles need not be erased from the historical material.

### Perception as a possible obstruction

For an explicitly declared presentation $p:X\to Y$ and demand-relative readout $d:X\to D$,

$$
p(x)=p(y),\quad d(x)\ne d(y) \quad\Longrightarrow\quad \nexists f:Y\to D\;\text{with }d=f\circ p.
$$

This is an elementary scoped factorization obstruction: the needed distinction was lost before subsequent reasoning. A finer presentation may help; it is not automatically available. The formula is a consolidation of the earlier projection observation, not an assumption of a global carrier.

## 4. Encounters, packets, composition and memory

Keep the following separate: demand, its presentation (prompt), transmitted artifact (packet), occurrence of an attempt, operation, execution policy, and evidence accessible to a recipient.

OE-001's candidate transport kernel is
`(contract_id, task_id, payload, optional_parent_id)`
with a derived canonical digest. Do not impose it as ontology. Typed equality matters: byte equality, semantic equivalence, result equivalence and provenance are distinct. A digest binds encoded content; it is not proof, authenticity or permission.

A single parent cannot by itself express every multi-input encounter. A specialized fiber can bind ordered input occurrences, types, provenance, and effects. Preserve refined port distinctions (`Audit.hype_hits` versus `Audit.verdict`), partial/fail-closed composition, and capability narrowing when permissions apply. Dependent evidence cannot inherit a bound invalid witness; an independent or repaired candidate need not inherit the rejection. Repeated operation labels may be collapsed only when the relevant state/effect equivalence has been established.

Operads: retain ordered substitution as a capability. Compare an ordinary typed DAG with the operadic construction using the same small multi-input task, argument permutations, shared prerequisite, nested substitution, checks and effects. Adopt the larger apparatus only if it supplies a needed distinction, theorem or practical compression. Fixed seat counts and workflows are not requirements.

DDA / UGT / UNS: the old trace and narrative specifications provide machine-oriented JSONL and a research narrative respectively. The August DDA binds before/after context and state, operation, evaluator, status, invariants, replay and provenance. Preserve the information needed for a particular comparison or replay; store referenced artifacts instead of repeated copies. A candidate design is to render both views from bound local records:

$$
R \mapsto P_{\rm machine}(R),\qquad R\mapsto P_{\rm narrative}(R).
$$

Here $R$ denotes the record in scope, not a universal observer or necessarily a single global log. Either view can lose distinctions. Do not mandate seven acts or a full spectral report per ordinary request. Preserve raw artifacts and occurrence identity; a summary is not a substitute for evidence.

Learning: retain successful and unsuccessful attempts, including infrastructure failures and unresolved checks. An attempt classified as failed overall may contain independently useful parts. A frequent failure motif is a hypothesis for a detector, tactic or repair, not a verified antibody. Test against successful occurrences and unseen examples; keep policy changes separately gated.

## 5. Instruments, experiments and claims to keep separate

| Instrument | Treatment |
| --- | --- |
| $\ell^1$ obstruction / Hodge split / dual witness / cohomological floor $\Phi$ | Preserve specialized mathematics and donor references. Require a declared cochain complex, metric, admissible operations and scope. Do not turn $\Phi$ into a universal truth score. |
| SBE | Preserve the concrete text-feature experiment, not its proposed epistemic interpretation. For nonzero feature matrix $F$, $\rho = F^\dagger F / \operatorname{Tr}(F^\dagger F)$. Purity, rank, entropy and basis-dependent coherence are properties of this representation. They do not independently establish semantic correctness or entanglement. |
| QUIP, Everett, CDCL, MCTS, gauge healing, ablation, rotations, thimbles | Keep as candidate tools and historical implementation donors. Branch search and learned constraints do not require physical many-worlds semantics. Validate actual pruning/repair laws and resource bounds. |
| Perception functors, adjunction, filtered colimit, categorical convergence, holography, e-graphs | Preserve the source claims for separate mathematical or engineering audits. Composing named stages is not a proof that they are functors. |
| Prompt representations | Retain raw, structured, relational, symbolic, operadic, e-graph, diagram and cochain forms as candidates, not compulsory stages. Compare against a raw baseline with identical task and verifier. |
| Quantum deliberation | Separate finite mathematical constructions from empirical claims about reasoning. Preserve the December Mathlib sketch as an uncompiled donor, not part of the native Aleph proof closure. |

Concrete historical warning: the comprehensive textbook §14 documents that the collegial healing loop reverts candidates when text-derived purity decreases. The source itself identifies the mismatch: text structure does not determine code correctness. A shorter valid proof and a truncated fragment cannot be distinguished by purity alone. Local search stagnation likewise does not establish a globally irreducible obstruction.

The March composition theorem (§8) requires a separate audit. Its displayed composite has type `Text → Trace`, yet its iteration $\Omega^t$ is asserted without an explicit `Trace → Text` feedback map. Defect, cohomology and rejection outcomes also need compatible carriers/readouts. This is a specific typing/scope gap in the exposition, not a refutation of the underlying specialized $\ell^1$ theorems.

Quantum sketch: preserve the independent mathematical questions:

- Density states, POVM effects and their Born readouts; measurement receipts need actual probability/post-state/seed binding.
- Hermitian tripotent rewrite operator $r$, $L_r = r^2 - r$, and $L_r^2 = 2L_r$; distinguish general zero modes from normalized uniform states on particular rewrite orbits.
- Clifford/Majorana relations and MUB catalogues as domain-specific structures.
- Product Gibbs input, unitary evolution and learned observable in EQCM; the propagator is supplied, not proved equal to the Hamiltonian exponential.
- The authority-tagged envelope is an interface example. Its public constructor and final theorem assuming `eff = .none` do not establish a runtime non-escalation guarantee.

The sketch's claimed word/counting interpretations need orbit hypotheses; its fidelity interface is axiomatized by properties rather than a construction. The accompanying README identifies a separate Core Lean algebraic core and rational test suite, not supplied in this batch. Do not infer their contents or certify the sketch.

## 6. Aleph pilot — the applied test, not a foundation

The December design and implementation prompt already supply much of the same plan. Keep the following compact brief and retain the longer prompt as an execution donor until the implementation has been audited.

Roles as specified for this experiment: Gemini Hydrogen LOW plans; deterministic Rust supervises; native Lean tactics run bounded attempts; independent OpenRouter, NVIDIA direct, Cohere and Groq workers propose proofs; Fugu Max/Ultra via the existing separate Sakana subscription are optional specialists; Astra, Gemini Neo and Carbon review integrated milestones. The pinned Lean kernel plus the exact challenge and policy checks establish proof acceptance, not reviewer agreement.

Historical baseline is the maintained `src/rust/omega_engine/woland_v013/` at `1f954edb02650b6f3dc7de635d4c55ef083ed291` as reported by the design. Its command success is not theorem success; its historical Lean path records an `Init`-only compiler exit, receipts/budgets have zero-cost semantics, and stage metadata is not a scheduler. Reinspect HEAD and reuse working code. Add truthful versioned live contracts rather than widening old meanings silently.

| Slice | Minimum result |
| --- | --- |
| 1. Proof gate | Frozen elaborated target and environment; isolated bounded proof execution; actual declaration, transitive axiom/import audit and compatible kernel recheck. Reject changed target meanings, `sorry`, unapproved axioms, forged/stale evidence. Native Aleph stays no-Mathlib. |
| 2. Durable campaign | Immutable goal revisions, selected AND dependencies and checked composition implication, separate alternative decompositions, attempts and receipts. Atomic leases with epoch fencing; retain late artifacts without accepting stale completions. Test diamond, cycle, concurrency and recovery. SQLite is a pilot choice. |
| 3. Live workers | Local tactics and bounded independent worker routes. Journal before dispatch, reserve actual quota/cost pools, retain unknown usage after ambiguous send. No paid fallback. Transport failure is not mathematical refutation. |
| 4. Reuse | Retrieve exact names, type features and dependencies first. Separate declaration occurrences from normalized retrieval clusters. Learn a tactic, premise ranking or routing policy from verifier-bound experience. |
| 5. Integrated growth | Reinventory the finite-diagram campaign; separate known calibration from new results, build native integration target, regenerate DAG, compare learning against frozen unseen goals under equal budgets. Final review includes unresolved obligations. |

The supplied design describes a tested queue starter elsewhere, not a live supervisor or proof gate. Its worker contract/eight-node campaign, provider manifest, SQL and test receipts are referenced but not supplied in this batch. Do not reconstruct them by guesswork. Account access, prices, quotas and current repository state are not verified here. Keep explicit authorization and mathematical validity separate. A proposed runtime/self-amendment is assessed by the existing trusted gate, not by the candidate itself.

## 7. Negative evidence register — preserve even if the design changes

The excavation reports the following historical controls, not independently reproduced in this review:

| Control | Recorded outcome |
| --- | --- |
| WF52 | 0/24 live runs free of mathematical errors; peak 88/100; native-binary custody drift. |
| WF53 | Offline full regulated loop equal to direct with public checks. |
| Guest showcase | Zero sealed holdout delta; full loop equal to PFP alone. |
| R2–R4 | Reported −0.001 in-prompt mathematical guidance; +0.268 deterministic host enforcement. |
| COPP-v2-COMPACT | 14.30× input token compression (18,162 vs 1,270); lexical measurement; empty-output acceptance in a seed arm. |
| Isolation | World B sandbox unavailable on specified platforms; World C POSIX path reported fail-closed. |

Source: Excavation 001 §§3C, 4. These constrain future experiments; they do not establish a theorem that multi-agent reasoning is useless. Preserve the original receipts when available.

## 8. Open decisions (do not settle by compressing)

1. Primitive unit of work: prompt, demand, proposition, witness, obstruction, or something preceding them? Is a prompt merely a presentation of a demand?
2. R1/R2: can hypothetical extensions be explored before certified exhaustion?
3. Participants: persistent identities with private histories, or capabilities assembled for each encounter? What must a recipient know about a particular occurrence?
4. Composition: what does the operad add that typed argument routing and a DAG do not?
5. Communication: is a common packet required, or can each encounter declare its own relation/contract? Which distinctions must survive its projections?
6. Memory: distinguish recording, sharing, using as a hypothesis, relying on as evidence, and authorizing execution. May unverified proposals enter shared research memory under a clear status?

Start with question 1. Do not design a universal runtime schema, ratify role counts, or require a fixed pipeline to answer it. Do not silently revise the August OESOS law to match the newer research vocabulary.

## 9. Source custody and compression decisions

| Supplied file | Disposition / unique material to retain |
| --- | --- |
| `000_omega_engine_v0_first_excavation(1).md` | Fold working summary into §§1,3–5,8; retain original Git blob custody and read scope. |
| `001_symbol_game_operads_prompts(1).md` | Fold register/questions into §§2,4–5,7–8; retain source pins and exact negative controls. |
| `CHATGPT6.md` | Largely duplicates excavation 000 and Aleph design; fold distinctive perception and dual-view observations into §§3–4. Archive original review and source scope. |
| `WOLAND_ALEPH_SWARM_DESIGN(1).md` | Pilot brief §6; retain detailed source register, provider/retrieval/evaluation specifications as implementation reference. |
| `WOLAND_ALEPH_SWARM_BUILD_PROMPT(1).md` | Execution handoff overlapping design; keep until its detailed acceptance controls have been checked against actual implementation. |
| `the_symbol_game_and_packets(1).md` | Mathematical reference, OE-001 v3.0.0 (Aug 8). §§1–12 give core; §§16–22 preserve mechanization, implementation and open frontiers. Not superseded by this note. |
| `the_symbol_game_and_packets_claim_ledger(1).md` | v2.1.1 (Aug 3), 51 untyped rows, historical corrections. Keep as lineage, not synchronized v3 evidence. |
| `001_the_omega_engine.md` | March mathematical reference, especially §§2–9; retain layer distinctions, original definitions, proofs and claims for audit. |
| `textbook(20261211-195043).md` | Historical implementation reference; §§2–8 code paths, §§13–14 recording and explicit purity mismatch, Appendix F sprint history. Not proof of current behavior. |
| `the_white_barn.md` | Literary interpretation and role vocabulary; keep as a short independent source. |
| `unified_narrative_system.md` | Historical narrative view contract; consolidate with trace at concept level only. |
| `unified_trace_system.md` | Historical machine view contract; retain schema and compatibility evidence if consumers exist. |
| `quantum_reasoning_mathlib_sketch.lean` | Archive as uncompiled specification; independent quantum mathematical obligations in §5. |
| `README(20261211-195102).md` | Custody pointer to absent quantum paper, compiled core and tests. Preserve. |

Review scope: all fourteen attachments were opened and indexed; detailed examination focused on architecture, core definitions, evidence boundaries, explicit miswirings, pilot contracts and the Lean sketch. This is not a line-by-line theorem audit, execution of code, reproduction of the negative controls, or new external repository inspection. No source or implementation has been modified. Source order here is conceptual, not a proposed migration or inferred chronological ordering of the uploads.

