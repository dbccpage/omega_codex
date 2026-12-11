# Woland Swarm — Excavation 001
## The Symbol Game, operads, and prompt representations

Date: 2026-12-11  
Status: provisional excavation; no architectural decision ratified.

## Sources and inspection scope

- [Moscow operads directory](https://github.com/dbccpage/omega_codex/tree/main/experiments/anomalon/omega_engine_moscow/operads): `README.md` (dbb83c8e), `01_architecture_and_three_stratum_spec.md` (e6dcc04c), `02_woland_swarm_operads_wiring.md` (308ca3bb), `03_cross_repo_parity_and_decisions.md` (2acaccde). Directory inventoried; remaining implementation, manifests, nested `002_oeop`, DAG and tests not audited.
- [PFP prompt directory](https://github.com/dbccpage/anomalon/tree/main/omega_engine_pfp/infrastructure/yaml/prompts): `README.md` (9c841d64), `prompt_template.yaml` (d4458694), `templates/template_operad_compressed.yaml` (00a996b2; selected sections), `reprs/template_repr_raw.yaml` (760d4df4), `finite_qm/workflow.yaml` (a396c210; stages P0–P5). Other representation templates, schemas, large finite-QM catalog and implementation not audited.
- Supplied `the_symbol_game_and_packets.md`, OE-001 v3.0.0 (2026-08-08), especially §§0–15, 18–19, 22.
- Supplied `the_symbol_game_and_packets_claim_ledger.md`, v2.1.1 (2026-08-03), header and claim/status register. It belongs to an earlier edition than the monograph; it is not a synchronized v3 claim ledger.

GitHub blob prefixes identify the inspected documents, not a single pinned repository commit across all reads. Historical test counts and benchmark outcomes below are reported by the documents; no tests, provider calls or proof compilation were performed. No source files changed.

## 1. The recovered idea

The August Symbol Game is more economical than the March Omega Engine in one crucial respect: obstruction is not automatically a number, graph, density matrix or cohomology class. A declared check may pass, fail with a witness, or be unknown.

    C = (X, Q, check, R)

The monograph calls the set of witnessed failures `Omega_C(x)`. Unknown is neither zero obstruction nor a witnessed failure. Preserve the whole status map so that an empty failure set is not mistaken for all obligations passing.

This makes the March five-stage pipeline optional rather than primitive. A concrete demand, a presentation, a check and a failed or missing obligation might be enough to explain why a further operation exists.

The following are distinct questions:
- Did the representation preserve the relevant distinctions?
- Does the candidate satisfy its declared task obligations?
- Can the candidate be composed with a second operation?
- What evidence warrants that judgment?
- May any external effect be performed?

No answer to one of them automatically answers the others.

## 2. Salvage register

| Fragment | Disposition | Reason / source |
|---|---|---|
| SG-01: Pass / Fail(witness) / Unknown(reason) | Strong retain | Small and adequate generic obligation status; Symbol Game §2. |
| SG-02: repair versus context extension versus authority | Strong retain | Distinguishes different changes; §§3–6, 8, 11. |
| SG-03: search failure versus exhaustion | Strong retain | Empty or timed-out search cannot prove no repair; §5. |
| SG-04: exhaustion as mandatory precondition to exploring extensions | Reconsider | Appropriate for claiming exhaustion-driven minimality, possibly destructive for creative research; §§3–6. |
| SG-05: typed equality and protected distinctions | Strong retain | Byte identity, meaning, result and provenance can diverge; §§8–10. |
| SG-06: four-field kernel | Retain as candidate common transport, not ontology | Contract, task, payload, optional parent; derived digest. Multi-input provenance needs a richer fiber; §§7–11. |
| SG-07: DDA | Simplify | Retain replayable history and explicit change of context. Fixed letters are optional interface classifications; §7. |
| SG-08: consequence-indexed fibers and stage deletion | Strong retain | No reason to run the same lifecycle for chat, math and consequential code; §§11–12. |
| OP-01: exact port refinement / erasure | Strong retain | `Audit.hype_hits` and `Audit.verdict` both erase to `Audit` but are not interchangeable. Moscow stratum 1, OP-18. |
| OP-02: ordered typed substitution | Retain as capability; benchmark general operadic machinery | Supports reusable multi-input operations. Symbol Game FD-06 explicitly asks for a smallest DAG counterexample. |
| OP-03: capability narrowing under composition | Retain for actual permissions | A child must not silently acquire capabilities denied to its parent; Moscow wiring §1. |
| OP-04: idempotent workflow quotient | Retain conditionally | Adjacent repetitions may collapse only when the relevant state/effect law holds. Not valid for merely repeated operation labels. Moscow stratum 2. |
| OP-05: hereditary rejection of a bound failed occurrence | Retain narrowly | A dependent result cannot inherit invalid evidence. A replacement candidate or independent alternate branch need not inherit that rejection. Moscow wiring. |
| OP-06: distinct construction, discrimination, check, critique, integration | Retain as capabilities | Blind initial proposals and candidate-bound critique are useful; fixed seat count and permanent role assignment are not yet justified. |
| OP-07: three-state budget ledger | Retain for metered execution | Refused before dispatch, dispatched with unresolved charge, settled; timeout is not proof of zero charge. |
| OP-08: fixed C10, four wings, five tiers, eight DDC letters, 22 gates | Quarantine as implementation vocabulary | Preserve working code and tests; do not claim necessity for the general swarm. |
| PR-01: original prompt separate from its representations | Strong retain | Raw byte binding permits comparison; it does not prove preservation of intent. Prompt README and raw representation. |
| PR-02: prompt, packet, stage, mode | Strong retain as distinctions | Instruction, bound communication object, execution transition and policy have different jobs. Prompt README. |
| PR-03: raw, structured, relational, symbolic, operadic, egraph, diagram, cochain | Retain as experimental representation menu | Do not require every task to go through all eight. README inventories them; individual implementations not audited. |
| PR-04: compressed environment / operation skeleton / span table | Experiment | Promising concise local language. Recorded compression is not verified semantic performance. |
| PR-05: fixed universal MSS-0 system prompt / SPK-001 stamp / word blacklist | Remove from generic default; archive as specialty profile | Prompt file injects an undeclared topology and restricts language regardless of problem. Self-authored stamp confers no evidence. |
| PR-06: finite-QM P0–P5 profile | Retain as a specialized workflow | Domain mining, candidate witness, host checks, repair, challenge and records are sensible here; not a universal lifecycle. |

## 3. Four tensions to investigate

### A. Does R1 priority prohibit discovery?

The Symbol Game requires true structural exhaustion before R2 extension assessment. But a research swarm cannot in general decide exhaustion of an open mathematical search space (FO-03).

Consider solving x² = 2 with x in Q. An exhaustive enumeration of rationals never finishes, while an independently supplied proof of irrationality establishes the required impossibility. A useful extension to R can be proposed before that proof is known, even if its status as an *exhaustion-licensed* extension remains unestablished.

Separate:
- exploring a hypothetical extension;
- certifying that a declared context is exhausted;
- assessing whether the extension conserves old claims and resolves a named obstruction;
- admitting the extension to a shared context.

Provisional recommendation: speculative extension proposals may be cheap and reversible; no promotion, minimality claim or exhaustion claim follows. Strict R1 priority can remain a policy in finite closed domains. This changes the monograph's literal R2 assessment rule and needs Jeremy's decision.

### B. Does Woland actually need operads?

The strongest reason to retain operadic semantics is reusable, ordered multi-input substitution. The strongest reason to avoid making it foundational is that a typed DAG and explicit argument routing may already implement the required finite workflows.

Toy seam:
    Lemma_A × Lemma_B -> Conclusion

This is already expressible by typed function application and DAG edges. If an operad adds value, show the concrete additional invariant, theorem, compositional equivalence, or reduction in repeated specification.

Use one task, same checkers and evidence, compare the DAG and operad versions. Include shared proof reuse (fan-out), reordered arguments, nested substitution, and effects. Do not infer operational semantics from port matching. A well-typed operation Q -> Q can still return an incorrect rational.

OP-18 subcolour erasure is worth keeping regardless of the outcome: it is a direct finite example of lost distinctions at a typed interface.

### C. Does the prompt help thought or merely regulate its presentation?

The PFP prompt README makes prompts untrusted stimuli. The generated generic template nevertheless mandates MSS-0 topology, the 38-glyph system, a policy stamp and extensive forbidden wording. A structural response schema permits zero `sections` for the empty template.

These may be useful for a specific exercise. They do not establish generic reasoning fidelity. A model can utter a policy stamp and produce a schema-valid wrong result. Banning the word “proves” can also obstruct the accurate description of an actual proof.

The compressed template's seven stored pilots report 18,162 versus 1,270 input tokens (14.30x). The records are historical and lexical; the classifier accepted empty text in a seed arm of pilot 008. Keep the compression observation and discard the inference of semantic improvement. Require a non-vacuity control before any efficacy claim.

Suggested matched test: exact same source task; raw, concise structured, and operadic renderings; same model, budget, and independent verifier. Report token cost, completed obligations, semantic errors, and refusal separately. Retain failures. Do not tune on the final evaluation tasks.

### D. Can a packet express a swarm encounter?

The four-field kernel carries one optional parent. Two independent contributors may have identical payloads but different upstream evidence. The monograph already allows richer contract fibers and multiple evidence roots at FD-06; do not treat this as a refutation of the kernel.

A task that combines A and B needs an ordered, typed list of input bindings when argument order matters, plus provenance for both. A root output with the same payload and one parent cannot distinguish all ancestry histories unless the payload/contract fiber carries the missing information.

Separate the transmitted artifact, its semantic interpretation, the occurrence of a proposal, and the witnesses available to a particular recipient. A digest binds content under a specified encoder, not the observer's actual knowledge or its source's authenticity.

This connects the v0 trace/narrative idea to a locally accessible history, rather than a universal observer. No final choice of event schema is required.

## 4. Evidence worth preserving even if the architecture is discarded

The Moscow decision register records six negative controls. They should survive any cleanup:

- WF52: 0/24 live runs free of mathematical errors, peak 88/100; native-binary custody drift.
- WF53: offline full regulated loop equal to direct with public checks.
- Guest showcase: zero sealed holdout delta, full loop equal to PFP alone.
- R2–R4: reported -0.001 for in-prompt mathematical guidance, +0.268 for deterministic host enforcement.
- COPP-v2-COMPACT: reported 14.30x input compression; lexical only and empty-output false acceptance.
- Sandbox isolation unavailable on specified World B platforms; World C's POSIX path remains fail-closed per register.

These are specific reported tests, not a universal negative theorem about swarms. No raw receipts were independently reproduced in this pass. They argue for a simple baseline and scope-specific tests before rebuilding all layers.

## 5. Documentation discrepancy

The uploaded monograph is v3.0.0, August 8; the ledger is v2.1.1, August 3. The latter reports 51 untyped rows and historical corrections including proof labels on conjectures and illustrative paths that did not exist. The monograph explicitly replaces the v2 omnibus and changes source precedence.

Do not copy the old ledger wholesale into a new Woland design or treat its VERIFIED labels as current evidence. Keep the ledger as lineage and recover only claims that can be rebound to the correct statement and artifact. This is a documentation scope mismatch, not a finding that the older proofs are false.

## 6. Questions for Jeremy

1. Is strict R1 exhaustion required even to *think about* an extension, or only to claim that an extension was necessitated and admit it? Can Woland investigate several new contexts while old-context repair remains open?
2. What is a prompt to us? A demand, a presentation of a demand, an experimental stimulus, a contract, or something else? Can Woland identify a different demand than the one its author expressed, and how would it obtain agreement before changing the task?
3. Are Woland's characters persistent individuals with private histories, or capabilities an arbitrary participant can acquire and compose? Do we require identity of the observer across time, or only identity of the witnessed act?
4. What do we actually want operads to do that an ordinary typed DAG cannot do economically? Reusable substitution, synthesis of new workflows, proof of composition, or a language LLMs can reason in?
5. What is the smallest useful packet *between two independent participants*? Is a common wire kernel indispensable, or does a local relation/contract suffice?
6. May unverified ideas enter shared research memory as clearly marked proposals, with separate gates for executing them or claiming them as results? Otherwise promoted-only operand selection risks excluding the material needed to discover new structure.

Start discussion with question 1. No new architecture, role count, schema or repository migration is adopted in this excavation.
