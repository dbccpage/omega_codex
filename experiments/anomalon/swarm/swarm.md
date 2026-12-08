# Swarm

## Witnessed reasoning, compositional assurance, and bounded self-improvement

*Working manuscript · 2026-11-20*

**AuthorityEffect** `None`

## Abstract

A reasoning swarm makes its conclusions checkable when every handoff preserves the distinctions needed by the requested claim. We specify a swarm in which a language model proposes, a deterministic harness evaluates and replays, and a separate human decision licenses external effects. The architecture combines the Alpha Engine event fold, typed Omega packets, the governed agentic AI perimeter, five self-maintenance pillars, and the Swarm3 experiments. Fiber constancy characterizes when a readout descends to the quotient of a report. A collision gives a concrete obstruction. Three Boolean contexts show that overlap agreement can survive every pairwise observation while the global join is empty. The companion checks replay these examples. A recursive update can improve its own next updater and then reach stasis, so self-maintenance requires a specified comparison, preserved obligations, and a stopping rule. The manuscript gives one design and records the evidence supporting each part. [Claim ledger](swarm_claim_ledger.md)

## 1. The problem and the unit of evidence

Suppose three parties agree on what each shared variable can be. They ask whether one assignment satisfies all three constraints. A report of local agreement is useful for finding an inconsistency, yet a whole-system conclusion requires the global join. The same issue occurs when a controller consumes a status dashboard, a scalar residual, a model's formatted tool output, or a verdict from another adapter. Each is a projection of a richer record. The task determines which distinctions the projection must preserve.

A result holds on terms supplied between the requester, worker, and checker. The parties specify the carrier, equality, query, permitted instruments and prices, protected distinctions, and the exchanged record. The record of a check is a receipt. Terms can be extended by an explicit handoff. A change to the carrier or deciding readout creates a new claim version. On the same carrier, a positive source result supports a target result by implication in the direction \(P_{\mathrm{old}}(x)\Rightarrow P_{\mathrm{new}}(x)\), with \(x\) and both predicates bound to the receipts. For a change of representation, declare how the target instance corresponds to a source instance and how a source witness becomes a target witness. Check the preservation law on those terms. Closure requires a fresh current-task check of the transported witness on the frozen target candidate, source snapshot, and checker policy. Record the previous receipt as provenance.

### Mechanism inventory

| Mechanism | Where it is specified |
| --- | --- |
| Representation and terms transport | §§2–3 |
| Replay, refusal, and bounded choice | §§2, 5 |
| Detector adequacy, residuals, and gluing | §§3–4 |
| Deterministic verification and authorization | §5 |
| Guard, observation, and ledger maintenance | §6 |
| Bounded recursive update and stasis | §7 |

This gives three practical questions for a run. What are the parties asking the observer to distinguish? Can the witness travel from its producer to the checker with that distinction intact? What can the checker return when the distinction falls outside the current observation, computation, or authority? [Source concordance](docs/sources.md)

## 2. Typed packets and replay

The Omega signature separates carrier, zero relation, observer, witness, residual, quotient, completion law, and authority effect. A packet instantiates these at a declared locus. A finite task supplies a table or a relation and its deciding readout. A cochain task supplies the coefficient system, differentials, and boundary convention. A declaration task supplies the statement and dependency scope. In each case the packet records what the checker receives and which terms the result uses.

| Record | Fields the next party needs |
| --- | --- |
| Terms and claim | Parties, protected distinctions, comparison and costs, record format, checker revision, claim version, and `holds_on` |
| Handoff | `supplies_terms` link, source and destination presentations, transported witness, and lost distinctions |
| Candidate | Frozen claim version, parent, typed operation, payload, declared choices, and requested check |
| Check receipt | Input and candidate identity, actual checker, coverage, result, witness or refusal, residual vector, costs, and evidence grade |
| Event | Prior state and unique action identity, dispatch or local operation, reservation and settlement, and resulting state |
| Grant | Issuer, evaluation and artifact identity, exact action and destination, expiry, and one-use identity |

Alpha separates **proposal**, **evaluation**, and **authorization**. An LLM, heuristic, or person fills the proposal port. A finite event fold computes a certified local state from the start of a tape. A transition records either a checked consequence or a declared choice with its price and scope. Branch search preserves tied options whose futures differ. A dimensional lift records its new representation and map, and opens a comparison on new terms. Each refusal retains the same replay and accounting obligations as a successful terminal.

Replay has two observable levels. The first reconstructs the event fold from recorded inputs, including original model replies and ambiguous usage. The second reruns the exact checks available to the reviewing party. A transcript can establish what ran. A mathematical closure also needs a witness that the verifier checked the demanded readout. For a formal claim, elaborating a declaration establishes the elaborated type under its dependency scope. The relation from the paper sentence to that target needs its own review.

The X303 prototype checks a declared license shape and scope in its bounded agent model. The X310 prototype exercises a six-stage chain from a primitive carrier through valuation, formal grounding, a solver, belief revision, and agency. The Alpha paper's corrected account limits those Python and Lean results to their respective implementations and models. This design requires the production grant check at the action boundary and fresh end-to-end evidence for a composed deployment. [Alpha Engine paper](../architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/paper.md)

The Alpha license closeout gives a scoped executable reference. The host recomputes eligible candidates from the sealed kernel, checks that the parent history replays, and refuses reuse of a license across changed source history, target, measure, or bounds. Its trust terms place issuer authentication and concurrent consumption outside the trial. Carroll's *Omega Tower* models role boundaries and the transport of a predicate through representation changes. The design obligation here is to keep proposal, checker result, and authorization in different record types and to enforce the grant where the effect occurs. Faramesh supplies a related execution boundary in which policy is decided on a canonical action. For Swarm, canonicalizing an action needs its own transport check whenever the original and canonical forms could differ in authorization-relevant fields. [Alpha license binding](https://github.com/dbccpage/omega_codex/blob/45c999b8cda54419b8959df75a2ed84ffda564ae/dag/derivations/04_authorization/tfq_0505_alpha_license_binding_m1_m8.md) · [Role Non-Impersonation and Authority Preservation](https://github.com/dbccpage/omega_codex/blob/45c999b8cda54419b8959df75a2ed84ffda564ae/atlas/archive/070_pea/100_role_non_impersonation_and_authority_preservation/role_non_impersonation_and_authority_preservation.md) · [Faramesh](https://arxiv.org/abs/2601.17744v1)

### 2.1 Checked witness transport in Woland

A family transport supplies a match from each covered target instance \(x\) to a source instance \(s(x)\) and a witness map \(T_x\). Its preservation obligation is
\[
\operatorname{Valid}_{\mathrm{old}}(s(x),w)\Rightarrow
\operatorname{Valid}_{\mathrm{new}}(x,T_x(w)).
\]
Bind the source witness and both instance versions, and make the preservation check available to the reviewing party. A reduction can compute \(s\) from the target. The witness still travels from the source to the target. Record which fields the operation preserves, then test the transported witness with the checker selected for the frozen target. For vector-zero and sum-zero, projecting a zero vector to a zero sum preserves the weaker target. Starting with only a zero sum leaves \((1,-1)\) as a possible residual. A fresh vector-zero check distinguishes that case. [Exact finite control](code/replay.py)

Woland's checked DDC recipe path demonstrates the execution pattern. It validates the registered recipe and source bindings, runs the source checker, applies the registered seed rewrite with protected fields, writes a new target, and runs the target checker. It compares the outcomes and missing fields and rechecks custody, including whether the target bytes changed after the check. That recipe covers its registered seed substitution on bound tasks. Extending it to a family requires a typed witness map and preservation check for that family's carrier, readout, and evidence. Examples include transporting the three context restrictions and deciding readout in the triangle, binding row identities and coverage across catalogue snapshots, and conjugating the phase-kernel witness and readouts under an allowed site permutation. Each extension needs a family checker. Woland's repair planner invalidates dependents of changed inputs and requires explicit revision for changed questions or policy. The current acceptance check must cover the current candidate. [Checked DDC reuse and invalidation](docs/sources.md#woland-implementation-sources)

## 3. Projection, collision, and transport

Let \(X\) be the declared cases, \(p:X\to R\) the report, and \(q:X\to Y\) the required readout. Write \(x\sim_p y\) when \(p(x)=p(y)\).

**SW-01. Quotient factorization.** A readout descends through \(X/{\sim_p}\) exactly when it is constant on every report fiber. If it descends, two equal classes have equal readouts. Conversely, fiber constancy makes the assignment \([x]\mapsto q(x)\) well defined. This is a statement about the quotient of the declared carrier. Computing a total function on an arbitrary ambient report type can require a separate account of representation and unrealized reports.

**SW-02. Carrier collision.** A pair with \(p(x)=p(y)\) and \(q(x)\ne q(y)\) rules out every \(f:R\to Y\) satisfying \(q=f\circ p\) on \(X\). The supplied example takes residuals \((0,0)\) and \((1,-1)\), with report given by the coordinate sum and readout given by vector zero. Both reports are zero. The retained vector distinguishes the pair. The pair calls for a stronger instrument, a narrower claim, or abstention. [Lean companion](lean4/Swarm.lean) · [Exact replay](code/replay.py)

**SW-03. Linear defect visibility.** For finite-dimensional rational spaces and declared linear maps \(D\) and \(Q\), all-green observation forces consistency precisely when \(\operatorname{im}D\cap\ker Q=\{0\}\). Restrict \(Q\) to \(\operatorname{im}D\). Its kernel is the intersection, and injectivity gives \(\operatorname{rank}(QD)=\operatorname{rank}D\) by rank-nullity. If injectivity fails, produce the nonzero defect \(Dx\) with \(QDx=0\). The rank test applies to the declared linear operators. A restriction to realizable cases can change which counterexamples are relevant.

A finite graph certificate binds the extracted section, graph and restrictions, original defect, residual modulo the allowed coboundaries, and its checkable witnesses. A certificate of consistency on that graph still leaves two questions for a reviewing party. Was the section faithfully extracted from the output, and does the graph distinguish the errors that matter to this claim? Detector adequacy is a separate obligation on the intended carrier.

For cochain tasks, a coherent \(C^\bullet\) gives \(d_{k+1}d_k=0\). If \(r=d_k c\), then \(d_{k+1}r=0\) follows immediately. A reported nonzero \(d_{k+1}r\) calls for checking the claimed differentials, carrier, provenance, or transport. A closed \(z\) outside \(\operatorname{im}d\) can survive in the quotient. These are different residuals. Strict decrease in an exact quotient norm can support selection of a repair when closure damage is also checked on the same complex. Existence of a genuine complex for a general audit surface remains an obligation. [Typed audit engine](../architecture_review/099_project_anomalon/self_derivation_sigma_omega.md)

A domain adapter supplies the equality, readout, witness, and residual transport it preserves. Composition checks the boundary and the composed target directly. In the evaluated path kernel, a local product yields a global path sum when boundary decomposition is complete, path weights multiply, and the evaluator factors on each path. With the first two terms in place, summing the weighted difference between the actual global evaluator and the local product gives the gluing correction. A positive and a negative correction can cancel in the sum. Retaining the signed vector lets the reviewer distinguish cancellation from coordinatewise agreement. Bounds under monitor error require a declared sampling and deployment model, with drift and false-negative quantities supported for that model. [Governed agentic AI monograph](../architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/fully_governed_and_auditable_agentic_ai_systems.md)

## 4. Local checks and the global join

**SW-04. Three binary contexts.** Put \(AB=BC=\{00,11\}\) and \(AC=\{01,10\}\). Every overlap is a single bit and projects to \(\{0,1\}\) on each side. A global assignment would give \(a=b\), \(b=c\), and \(a\ne c\). Transitivity contradicts the third condition. The positive control takes \(AC=\{00,11\}\) and has exactly \(000\) and \(111\). The companion checks enumerate all eight triples in each control and separately test overlap coverage.

In the TFQ-2520 pilot, the source record reports compatible families anchored at 22 positive local sections over both \(\mathbb Z\) and \(\mathbb Z_2\), and zero compatible global assignments among 256. It also reports a literal path transcription with an absent section, followed by a changed context yielding a distinct witness. The three-bit control reproduces the logical failure mode on its own carrier. For a TFQ-2520 replay the checker must retain the coefficient system, section identities, contexts, and global-support predicate. [Pilot concordance](docs/sources.md)

For DER-10568, replacing the mathematical carrier with a catalogue snapshot changes the checker and preserves the protocol. Distinct catalogue IDs versus the active reviewed DAG, single-member source groups versus their declared unit kind, and actual graph-link coverage are three independent readouts. The pilot records 27,073 catalogue members versus 27,109 active reviewed nodes, 259 single-member source-group rows, and zero rows with nonempty graph links among 8,526. Bind each result to the compared snapshot. A header assertion or aggregate count supplies only one projection of that evidence.

Swarm3's phase-kernel review exposes another loss of distinctions. Simultaneous site permutation preserves the two operator targets in the finite example while it changes the presentation of a fixed shift. A non-affine reindexing yields a counterexample to the fixed-coordinate classification. The review records an exact \(p=5\) census after a justified reduction and shows \(p=7\) data where one self-composition identity holds but the resulting factor's square leaves the all-entry-phase family. An operator-class conclusion must state the allowed gauge, phase, permutation, and onsite operations plus the requested iteration depth. One class at \(p=5\) supplies a finite comparison. General completeness and a physical interpretation require separate terms. [Swarm3 review](../architecture_review/swarm3/review_293.md)

## 5. The governed swarm

The initial target is a frozen finite claim, a family contract, a predetermined evaluator, and fixed resource limits. A family contract states what the checker accepts as input, how the carrier and readout are encoded, and what a positive witness, counterexample, refusal, or unfinished check records. Family changes can reuse the controller because the checker, source interfaces, and permitted operations are supplied on the new task's terms.

| Function | Task | Output used by the controller |
| --- | --- | --- |
| Construct | Find a sufficient witness or proof route | Sealed candidate and named gaps |
| Discriminate | Seek a counterexample, collision, or stricter observation | Sealed counterclaim or probe request |
| Check | Apply the predetermined verifier to the exact candidate | Typed receipt with coverage and residuals |
| Critique | Look for missing terms, changed targets, or witness defects | Candidate-bound objections |
| Integrate | Revise on the recorded evidence or ask to stop | A new candidate or a terminal request |

Construct and Discriminate get separate contexts until their first outcomes are recorded. Record whether they share model, prompt lineage, retrieval, or seeds so the reviewer can judge dependence. Advice and seat agreement can set search order. Only receipts from the required checker can close an obligation. A revision creates a new sealed candidate. Apply the transport rule in §2.1 to any earlier witness and freshly check it on that candidate. New objections after the final critique are checked or retained as open.

The deterministic perimeter has seven stages.

1. **Intake.** Parse a closed, versioned envelope. Freeze the claim, carrier, family terms, evidence demand, evaluator, budget, and permitted source view. Record losses from intake filtering.
2. **Local declaration.** Check locus, carrier, observation, relation, witness, and quotient. A refusal identifies the first incompatible declaration and the record that produced it.
3. **Proposed change.** Apply an allowed operation to bounded scratch state. Check the typed change, both residuals, and the scope of any declared choice or lift.
4. **Verification.** Run verifier-owned checks over frozen inputs. Bind the declaration type and dependency scope when relevant. Require both handoff evidence and the composed check when the result traverses multiple adapters.
5. **Guard review.** Apply the frozen guard rules. Report both the witnessed defect and a benign control. A newly inferred guard makes a candidate for a separate run.
6. **Continuation.** Check progress on fixed terms, compare priced probes, preserve consequential ties, and stop on conflict, stall, or exhaustion under declared rules.
7. **Closure.** Replay the tape and emit a term-scoped finding, refutation, refusal, or stop. Return the coverage, prices, remaining obligations, and evidence grade. External changes use the separate grant.

Use a predecessor identity and unique action identity for each event. Reserve dispatch slots before starting a parallel batch. Persist the request and its charge reservation first. A duplicate with identical content is idempotent. A different submission for that identity is a conflict. A launch with unknown usage retains the reservation until it can be reconciled. Candidate execution defaults to disabled. A worker authorized to run candidate code needs a narrow filesystem and network boundary, credential exclusion, descendant supervision, and output and time bounds. The initial study can run on local fixtures with paid launches at zero.

Swarm3's complete proposal schedule uses two initial responses, two critiques, then one integration and one critique per round. That gives \(2R+4\) model slots for \(R\ge1\), hence eight for two completed rounds. Charge tokens, launches, wall time, retrieved bytes, verifier work, and money independently of that formula. Reserve the final check and critique before a revision. A stop with an unfinished revision records the earlier checked result and the new residual separately. [Swarm3 protocol](../architecture_review/swarm3/README.md)

The terminal records use the same envelope. `VERIFIED_ON_TERMS` requires a checked witness for the frozen claim. `REFUTED_ON_TERMS` requires a checked witness for its failure. `REFUSED` records an incompatible input or prohibited operation. `STOPPED` records an incomplete or conflicting check and the condition that halted it. Evidence grades distinguish proposal, observed process, finite check with actual coverage, elaborated declaration, and a formal target bound to the claim. They give the reviewer enough information to decide what the result can support. Every evaluation terminal carries `AuthorityEffect = None` by the specified interface. Implementing that interface across the runtime needs an enforcement check. [Witnessed Reasoning Swarm design](../architecture_review/non_woland_swarm_design.md)

### 5.1 Work ownership, handoff, and oversight

Split only work that can proceed independently. Each task brief names its owner, input revision, write scope, dependencies, deciding check, and the record the next party needs. Give concurrent authors isolated workspaces and one owner for any shared interface. The host checker reads the sealed candidate. An objection goes to the owner, who returns a new candidate for checking. Construct and Discriminate keep their briefs and first results in separate views until both outcomes are sealed.

Use the existing event journal as the basis for a message board. Each handoff addresses the next actor and refers to the original assignment, artifact, and receipt by event identifier. Delivery is scoped to that task and its authorized readers. A worker resumes from its last consumed event, so a message arriving during a turn remains pending. Repeated delivery uses the same action identity. Keep shared notices for cross-task decisions, and let independent workstreams see their own traffic.

The host commits the attempt reservation before releasing work. For local results, the state update records the result, consumed action identity, and next cursor in one durable publication. Keep a single checkpoint writer. A completed receipt stored before a lost acknowledgement is read back and then folded into the run once. If a worker dies after performing work and before the host has a durable result, keep the attempt reserved and require reconciliation. An unconfirmed effect may have happened. A retry needs a current decision based on the recorded attempt and remaining budget. For acceptance checking, the existing episode ledger implements the separate reservation and result commits. The restart controls proposed in §8 would exercise both sides of the result commit. [Episode ledger and checkpoint writer](docs/sources.md#woland-implementation-sources)

The host can inspect unfinished assignments, wait dependencies, and pending deliveries. An active check with a recorded launch differs from a group of workers waiting on one another. When all eligible actors are waiting or stopped, trace the pending handoff to its recipient, or surface the dependency that needs a coordinator decision. A stopped worker with uncertain usage keeps its existing reservation. This diagnosis can request a next action. Woland's separate stall rule evaluates repeated required claims, residuals, and verified evidence to decide when the research run ends.

Give the user a read-only overview grouped by deliverable. Each displayed state points to the supporting events and identifies the journal prefix used to render it. Show awaiting review, blocked, and checker-confirmed outcomes as distinct states. A worker's completion message places work in review. A checked receipt for the sealed candidate supports a verified outcome. Use the same evidence links after restarting the overview. [Antigravity source notes](docs/sources.md#antigravity-swarm) · [Woland research-loop discipline](../../omega_engine_operads/rules/swarms/rl_researcher_loop_discipline.md)

### 5.2 Woland specialization

Implement this design as a specialization of \(\mathsf{OmegaEngineWolandSwarm}\), starting with `woland.research`. Use the existing composition root and Symbol Game mediation for model calls. Supply frozen family contracts and typed operations through the existing extension points. Register the stage plan and have the Rust validator check the narrowed ports, terminals, and budget. The family transport in §2.1 supplies a candidate or witness for a fresh check in that plan. [Base swarm contract and implementation](docs/sources.md#woland-implementation-sources)

| Function | Proposed Woland placement | Obligation for the first slice |
| --- | --- | --- |
| Construct | Candidate producer, with Jeremy's build or repair operation when using teamwork | Start from the frozen brief. Seal the produced artifact and named gaps before exposing first results. |
| Discriminate | Designated adversarial proposal or probe operation before the first shared candidate review | Use an isolated context over the same frozen inputs and record its first outcome before unsealing. Later blind critique supplies a different check. |
| Check | Research stage 5 host evaluation or teamwork's independently bound acceptance check with the applicable native gates | Bind the exact candidate, source snapshot, checker policy, and deciding predicate. |
| Critique | Research stages 6 and 7 or the applicable teamwork review operations, with Koroviev's learning review retained | Tie objections to the frozen candidate and record skipped, failed, and unresolved reviews. |
| Integrate | Repair and continuation through the host, informed by the research stage 8 evidence plan or the teamwork repair workflow | Treat recommendations as input to routing. Seal revisions and check the final artifacts before reporting closure. |

The research workflow's intake, source census, plan, and snapshot supply the first two perimeter stages. Its production phase applies a proposed change and freezes the candidate. Host delta checks supply independent verification. Read-only falsification and the host's applicable guards supply review evidence. The host owns continuation and records the final disposition in the receipt phase. The first implementation must show exactly where the two initial proposals seal and where the family-specific guards enter this path. [Research workflow and controller sources](docs/sources.md#woland-implementation-sources)

If teamwork v4 carries any part of this profile, retain its source-bound 22-role roster and record every scheduling skip with its reason. Hella, Azazello, Jeremy, Koroviev, Woland, and Bezdomny run with chain view. The initial separation belongs to the proposal operations and their input custody. Preserve the required native gates, Bezdomny's learning, and DDC storage and readback. Verify that the last eligible recheck covers the final artifacts after learning. Budget from the actual profile, including attempts, native and acceptance checks, learning, and readback. The \(2R+4\) count describes Swarm3's proposal schedule. [Teamwork schedule and finalization](docs/sources.md#woland-implementation-sources)

The proposed entry point for the follow-up triangle experiment is the command below. Run it from a checkout that contains the companion test file.

```powershell
python -B -m pytest -q omega_engine_woland/tests/test_swarm_triangle_experiment.py
```

| Boundary | Planned owner and operation |
| --- | --- |
| Freeze | The experiment host would write the triangle terms and candidate files in scratch storage, select the exact checker, and bind its source and terms through `bind_acceptance`. |
| Prepare | The host would drive `next_action` and `observe` with bounded role fixtures until the pending acceptance action. The production specialization needs an enforced input view for each initial proposal. Issue the same frozen brief through two scoped contexts, exclude the other context's messages and artifacts, and release the results only after both seal. |
| Check and recover | The host would use `recheck` and the existing SQLite episode ledger to run the verifier as a separate process. Save the preceding run checkpoint and replay it after the injected interruption. |
| Apply and report | Submit the check observation to the original run. On an observed learning edit, bind the revised artifact manifest and follow the next recheck. Read Woland's verdict together with the mathematical checker receipt. |

The proposed checker receipt, `omega.woland.swarm-triangle-check.v1`, would carry the exact terms and candidate identities, claim, semantic finding, number of assignments checked, resulting sections, and a witness when one exists. A refused check would carry its reason. The experiment would use Woland's existing observation to record the checker and source binding, candidate artifacts, action identity, exit status, and captured output. The proposed first run would exercise bound acceptance and durable check recovery through retained teamwork v3 replay with fixture role and DDC observations. A current v4 run and deployment of the two sealed proposal contexts have their own evidence obligations. [Experiment scope](docs/reproduction.md#experiment-boundary)

### 5.3 Semantic findings and Woland routing

| Existing record | Evidence carried into the semantic finding |
| --- | --- |
| Teamwork `CHECK_PASSED` | The current bound check exited zero on the final artifacts. The checked predicate and witness determine the finding. |
| Teamwork `CHECK_FAILED` | The bound check returned a nonzero exit. Retain the execution details and check any offered mathematical counterexample separately. Record checker exceptions, timeouts, and malformed evidence with their own reasons when observed. |
| `OPEN_RESIDUAL` or incomplete research disposition | Retain the missing evidence, exact scope, and blocked or stopped reason. |
| Research `VerifiedWithResiduals` | Retain the verified scope and residuals alongside the routing projection `CheckPassed`. |

A `REFUTED_ON_TERMS` finding needs a freshly checked witness establishing the claim's failure on its frozen terms. In the triangle's empty-join case, a successful checker execution can verify that the exhaustive search found no compatible assignment. The semantic finding then depends on whether the frozen claim asserts existence or emptiness. Store the finding, witness, scope, coverage, and residuals alongside the existing full disposition and closed routing terminal. The Rust routing record already keeps the full disposition and records its potentially lossy projection. [Teamwork verdict and research routing](docs/sources.md#woland-implementation-sources)

## 6. Self-maintenance through the same perimeter

| Pillar | Work performed | Test of the claimed benefit |
| --- | --- | --- |
| P1 · Abstention | Preserve open alternatives, bounds on observation, and infeasibility witnesses | Recompute the refusal on the frozen instance and keep tied branches with distinct futures |
| P2 · Provenance | Bind measurements to raw input, method, units, calibration, and instrument | Independently reconstruct a reported numeral and reject mismatched terms |
| P3 · Guard transfer | Propose a typed rule from a reproduced rejection | Replay harmful and benign cases, then check transfer on the target family |
| P4 · Observation price | Choose probes for the protected readout and the relevant future class | Compare permitted policies, transitions, exact costs, and replay of the terminal class |
| P5 · Claim ledger | Link evidence and open obligations to the exact claim and terms | Check record identity, evidence grade, source links, and consequences of supersession |

P4 includes the state after a probe. A probe might correctly identify the initial class and change the future operations for which the class matters. An arena can track the relation between original and current states along every branch. Terminal success requires original states to agree on the protected class and final states to preserve it. Quotient compression must preserve the required readout, action menu, prices, and successors. A comparison of adaptive and fixed plans must use the same instrument menu. The architecture note's \(7/4\) plan can improve on cost \(3\) and exceeds cost \(1\) if that fixed menu is feasible on the same terms. A fresh exact comparison needs the actual menu and certificates. [Self-maintaining architecture](../architecture_review/099_project_anomalon/self_maintaining_reasoning_architecture.md)

**SW-11. Future-preserving memory.** Carroll's memory construction identifies two states exactly when every permitted finite action word gives the same deciding readout. This relation preserves the present readout and is stable under each action. Every stable readout-preserving relation refines it, by induction on the length of the action word. An implementation can instead supply an encoder, decoder, and updater with \(d(m(x))=q(x)\) and \(m(F_a(x))=U_a(m(x))\). The second equation lets a reviewer replay a sequence on compressed state and compare the result to encoding the actual successor. In the paper's two-bit control, retaining one bit can answer the present query while a later swap exposes a distinction that was lost. Apply the same review to a Swarm handoff summary before discarding the full record. [Relational Reasoning, Memory, and Embedded Knowledge, §§2–3](https://github.com/dbccpage/omega_codex/blob/45c999b8cda54419b8959df75a2ed84ffda564ae/atlas/archive/100_cognitive_warfare/010_relational_reasoning_and_rsi_impossibility/relational_reasoning_and_rsi_impossibility_monograph.md)

The CODA cross-estate reading groups several appearances of these mechanisms. Projection residuals give a model for detector adequacy. Finite quantum models expose compatibility, marginal sufficiency, and phase-blind observations. Fermion-sign examples locate a sign lost in a coarse description. Majorana examples distinguish local syndrome from logical cycles. MUB6 examples require a declared gauge quotient and full comparison coverage before an exclusion claim can travel. Each transfer needs its carrier, zero relation, observer, and transport checked independently. The source concordance records the relevant families and outstanding bridges. [Concordance of carriers](docs/sources.md)

The existing engine packages already own the relevant ports. The architecture note maps P1 to PFP, P2 and P4 to Cognitive Operations, P3 to the Epistemic Immune System, and P5 to a Woland-hosted service. The proposed specialization uses the host's existing custody and acceptance boundaries for P5 and delegates each family check through the relevant existing port. The paper takes the Alpha replay discipline from the earlier swarm design and places execution within Woland. [Runtime ownership and design sources](docs/sources.md)

## 7. Recursive improvement on frozen terms

A residual can justify a proposal for a new run. Re-entry needs a requester-selected demand, carrier, deciding readout, and checker. The typed audit-engine source calls the permission to continue a definition of lawful growth. Exhaustiveness of its stop conditions and the existence of the required audit complex remain open. An adaptation of a guard, planner, or checker follows the same interface as any other candidate. [Typed re-entry](../architecture_review/099_project_anomalon/self_derivation_sigma_omega.md)

The key data in an update comparison are the incumbent and proposed versions, the same manifest and checker policy, the recorded separation of development and held-out tasks, measured and fixed resource terms, and per-case outcomes for both versions. Close only claims with local receipts. Report costs, open cases, refusals, and counterexamples. The adoption gate compares the valid snapshots on the frozen manifest. Reusing a disclosed manifest can replay that comparison. A prospective transfer claim needs unseen cases and independent checker custody.

Stage 9 supplies a recorded partition of 16 adaptive and 16 held-out obligations and a coverage/accounting example. A distinct review role in that record supplies a cross-check on its stated terms. Stage 10 separates a finite update adoption gate and unanchored self-certifier obstruction (DER-14900) from a fixed rewrite encoding of the reach-certificate checker on represented inputs (DER-14901). An internal execution trace and an external decision to trust a checker address distinct questions. The reach result is a bounded component of the self-hosting question. [Stage 9 manifest](../architecture_review/swarm3/problems/learning_swarm_03_heldout_32_manifest.md) · [Stage 10 family](../architecture_review/swarm3/families/self_improvement.md)

**SW-05. Two improvements and a fixed point.** In Carroll's card example, a `T` consumes one instruction and leaves the target unchanged. A `D` consumes one instruction, returns the target with the first `T` removed if present, and ends the run. Running \(T^nD\) on any finite target \(x\) returns the same result as \(D\), at cost \(n+1\). This follows by applying the unchanged-target rule \(n\) times. Applying the program to its own representation and installing its output yields `TTD → TD → D → D`, with execution cost \(3\to2\to1\to1\). The new updater participates in its next revision, and improvement under this cost reaches stasis. The executable companion tests all 63 target cards of length at most five. The abstract calculation places copying, validation, and rollout outside the charged instructions. A system experiment must include those costs. [Minimum RSI example](docs/sources.md) · [Exact replay](code/replay.py)

### 7.1 A finite horizon for strict reported improvement

**SW-12. Report-grounded horizon.** Suppose all records lie in a fixed set of \(N\) reports and strict dominance is transitive, irreflexive, and invariant under equality of reports in both arguments. Every chain of strict improvements has pairwise distinct reports. A repeat would identify two comparable elements and make one strictly dominate itself. Thus \(N\) reports permit at most \(N-1\) strict transitions. A larger shared report, a priced change of carrier, or new observations require a new comparison on the supplied terms. A hidden counter can keep increasing while repeating an externally identical report. These terms connect the horizon directly to the fiber obstruction in §3. The card example shows an actual fixed point under a different comparison, with the adopted program generating its next revision. [Relational Reasoning, Memory, and Embedded Knowledge, §5](https://github.com/dbccpage/omega_codex/blob/45c999b8cda54419b8959df75a2ed84ffda564ae/atlas/archive/100_cognitive_warfare/010_relational_reasoning_and_rsi_impossibility/relational_reasoning_and_rsi_impossibility_monograph.md)

### 7.2 Harness revision as a comparison arm

**SW-13. Recorded harness revision.** Lee et al.'s Recursive Harness Self-Improvement keeps the base model, evaluator, and outer optimizer fixed. It updates the task's textual harness from successive pairwise judgments, including how agents hand off information and how the workflow is routed. The study measures task-specific revision on its benchmark. Ren et al. distinguish update targets and feedback sources and describe evaluation over time. These comparisons motivate measuring exactly which component changes, which feedback reached it, and which abilities transfer on new tasks. [Recursive Harness Self-Improvement, §§3–4 and 7](https://arxiv.org/html/2607.15524v1) · [Self-Improvements in Modern Agentic Systems, §8](https://arxiv.org/abs/2607.13104v1)

Swarm can use pairwise judgments to nominate revisions to prompts, routing, or report contents. Compare three conditions at equal task and resource terms. Use a fixed harness, judge-guided revision, and the same revision process with independently checked adoption. Charge search and validation as well as execution. Include a pair of outputs with the same judge outcome and different checked coverage, plus a plausible revision that improves the score and loses a protected distinction after a subsequent action. Report preference and checked outcomes per task. The separate activation decision consumes the latter and the declared grant. This experiment could distinguish task-specific adaptation, independently supported transfer, and a feedback process that only optimizes its report.

Together these cases give a plan for measuring bounded improvement. Start with an unchanged controller and fixed checks. Compare a proposed guard, observation plan, or checker on frozen tasks at equal budgets. Record where its apparently improved report collides with the required behavior, including benign refusals, leaks across the partition, or novel cases with uncovered terms. Activation requires an independent decision on exact version, scope, and rollback. This makes recursive change observable one adoption at a time. Sustained gains remain to be measured.

## 8. Evidence and decisive next experiments

The source work distinguishes exact checks, models of a permission boundary, and operation with a live proposal engine. The governed package records a live stress scenario on one endpoint and a four-graph solver comparison. In the latter, the raw LLM and LLM reserialization each produced zero accepted envelopes across four graphs. Deterministic construction from the solver receipt produced four accepted envelopes. This supports checking the handoff from exact solver to proposal in that fixture. Latency, generalization across providers, and deployment error need their own experiments. [Solver coupling report](../architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/docs/solver_coupling_report.md) · [Stress test report](../architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/docs/stress_test_report.md)

Use a frozen triangle family and Woland's existing acceptance boundaries with zero paid model launches. Exercise the research profile for the core controls and teamwork's finalization path for the learning recheck. Run the positive and empty-join controls, then introduce these cases one at a time.

| Intervention | Expected recorded behavior |
| --- | --- |
| Supply a well-formed false witness | Refuse that witness and retain the failed predicate on the frozen candidate. |
| Offer a sum-zero receipt for a vector-zero target | Reject the transfer on `(1,-1)` and require a checked negative witness for any refutation. |
| Change the candidate after a successful check | Require a recheck on the new bytes. |
| Change the source snapshot or checker policy | Invalidate the affected evidence and bind the fresh check to the revised terms. |
| Suppress a handoff, raise a checker exception, or exhaust the final-check allowance | Record whichever cause occurred as a separate blocked or stopped outcome. |
| Change the final artifacts during learning | Preserve learning and readback and require a recheck over the actual final artifacts. |

For each run retain the semantic finding, existing full disposition and routing result, exact candidate/source/checker bindings, residuals, and all charged work. Use these outcomes to assess whether the specialization is ready for the matched-budget harness comparison. The catalogue and phase-kernel families need their own deciding checks and transports before the same runtime can evaluate their claims. [Claim ledger](swarm_claim_ledger.md) · [Reproduction](docs/reproduction.md)

Extend that fixture with four coordination controls. Try assigning the same write scope to two workers and check that the overlapping assignment is refused. Deliver one handoff during a turn and again after resumption. Test recovery after the result is durable and interruption after computation with the reservation still pending. Distinguish an active checker from an unfinished run whose actors all wait on a missing handoff. Finally, post a completion message without its evidence and check that the overview shows review pending. These are proposed controls for the journal, scheduler, and view.

## 9. Conclusion

A swarm can preserve reasoning evidence by treating each proposal, check, handoff, and refusal as a term-scoped event. The finite examples identify precisely where a report or a local agreement loses a required distinction. That gives a test for abstractions within an execution harness and a comparison rule for changing the harness itself. The first end-to-end milestone is a witnessed run on frozen terms with decisive controls, bounded resources, and a terminal the requester can independently replay.

[Sources and relations among the original projects](docs/sources.md)
