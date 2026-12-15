# OEWAS: a monograph of the operad atlas

**AuthorityEffect:** None. This monograph is a reading of the thirty notes in this atlas. It does not raise their claim state. A green test is evidence for the predicate that test names. Shadow mode remains the system description until the production conditions at the end are independently evidenced.

The frozen review base is `c86134f8c05c2b530607e3ec0c882c63d230d3f6`: 231 tracked paths, 166 under the OEWAS package and 65 under `.agents/operad`. That commit is a historical snapshot. Later notes, especially chapters 23 through 29, record a newer path and must not be silently folded back into the frozen inventory. Untracked caches and bytecode were outside the evidence set.

## 1. How to read a sentence in this atlas

| Label | Meaning |
| --- | --- |
| `IMPLEMENTED` | A concrete code path exists in the reviewed tree. |
| `TESTED` | A named test exercises a bounded behavior. |
| `DECLARED` | A schema, document, or manifest states a contract. |
| `PROPOSED` | A research-mapped improvement, not current behavior. |
| `HISTORICAL` | Design context that is not normative for the snapshot. |
| `NONCLAIM` | A tempting reading the evidence does not support. |

Evidence, strongest first: exact source bytes and Git identity; a replayable test on a named checkout; a canonical digest over fields that are actually enumerated; schema validation and typed construction; a prose contract; a diagram or a research analogy. A stronger-looking name does not move an artifact up that ladder. A `VerificationReceipt` that records only operation identifiers does not commit to schemas, source, lifecycle, or the composition graph.

The V3 authority enum is ordered `None < EvidenceOnly < FactOnly < StateTransition`. The reviewed package declares `AuthorityEffect: None`. The order is a type-level ceiling. It is not a license that a higher effect has been granted. Generators and agents do not acquire human authority by emitting a schema-conforming artifact.

Four bounded contexts share words and do not share one aggregate or one persistence schema:

| Context | What is there | What must not be inferred |
| --- | --- | --- |
| OEWAS V3 | Documents, operations, catalogs, lifecycle facets, handlers, ports, adapters | Production cutover, complete execution, global authority |
| Local operad | Ten colours, planar profiles, partial substitution, units, witnesses | A symmetric action, equivariance, behavioral equivalence |
| Legacy and migration | V1/V2 snapshots, an Adversary projection, a successor-byte manifest | Semantic preservation or successor admission |
| `.agents/operad` | Registry, compatibility API, dispatch, residual diagnostics, compiler | Execution, promotion authority, contractivity |

The implemented dependency direction is frontends, then application commands and ports, then domain values and the planar scaffold, with infrastructure adapters underneath. Architecture tests enforce part of that direction. They do not make it strict: the application operad compiler reads files and YAML directly, and signing, outbox dispatch, migration, local-operad services, and anti-skill admission remain separate subsystems.

## 2. What the package is

OEWAS is a shadow-mode package. It has skill documents, catalogs, a limited planar typed-composition scaffold, workflow-graph validation, legacy projections, an evidence-oriented anti-skill admission boundary, and SQLite and API adapters. The `.agents/operad` tree adds a reference registry, residual diagnostics, dispatch that returns `RESOLVED_NOT_EXECUTED`, and a skill-compiler pipeline.

Together those surfaces give syntax, custody, and refusal. They are not, on the evidence in this atlas, a production workflow executor, a symmetric operad, a lossless CommonMark parser, an event-sourced store, a contractivity proof, or a proof that a migration preserved meaning.

Words, used narrowly:

- A **skill document** is parsed source plus spans, operands, operations, and compositions.
- An **operation** is a typed input profile, one output colour, a lifecycle, and an authority ceiling it may not exceed.
- A **composition** substitutes a child operation into an ordered parent slot.
- A **catalog** aggregates documents and operations for one estate and epoch.
- A **capability slice** is a bounded selection. It is not execution authority, and it is not a proved sub-operad.
- A **residual** is a diagnostic difference. It is not automatically a metric, a contraction, or a proof.
- **Admission** is a governed state transition. It needs evidence and, where specified, a human decision.

## 3. The ten colours and the planar law

The local colour universe is:

```text
State  Proof  Paper  Code  Contract
Receipt  Ledger  Diagram  Audit  Post
```

An operation has an ordered input profile and one output colour. Substitution is planar. Slot order matters. There is no implemented permutation action. The narrow description is a coloured non-symmetric multicategory, or a planar typed-operad scaffold:

```text
parent : (A, B, C) -> D
child  : (X, Y)    -> B
parent ∘_1 child : (A, X, Y, C) -> D
```

Colour and profile compatibility are checked. Sequential associativity witnesses re-check structural typing. They do not establish that two implementations have the same effect.

| Property | State |
| --- | --- |
| Ordered typed profiles | `IMPLEMENTED` |
| Partial substitution | `IMPLEMENTED`, partly `TESTED` |
| Identity construction | `IMPLEMENTED`, with forgeability and signature gaps |
| Sequential association | `IMPLEMENTED`, partly `TESTED`, typing only |
| Symmetric action, equivariance, behavioral equivalence, contractivity | `NONCLAIM` |

Identity operations and registries exist, and the atlas records the gaps as invariant failures rather than missing prose: a unit identifier can be forged, an existing unit is not always checked against the requested signature, duplicate identifiers can overwrite entries, operands need not be shown to belong to the same operad, and planar trees do not fully validate arity and boundary.

The higher-operad adapter checks a subset of slot, profile, and schema conditions. It has accepted a negative slot because it checked only an upper bound. It does not fully enforce duplicate slots, complete coverage, supplied child identities, expected boundaries, schema references, or validator identities. Empty bindings can succeed. `authorize_term` always refuses with `LICENSE_WITNESS_REQUIRED`. That refusal is the sound ceiling: a term may be describable and still unlicensed.

A capability slice is useful only when every operation it names resolves in the owning catalog. Migration code has constructed successor operations and returned slices without persisting all of them, so the slice alone does not assure resolvability.

Wiring-diagram operads (Spivak, Yau, and the normal-form papers cited in chapter 03) are external motivation for generators, equations, and replayable normal forms. They are not evidence that this code implements those theories.

## 4. Documents, catalogs, workflows, and the store

The parser accepts a limited declaration language and generates meaning from it. Chapter 02 records a confirmed slot-type defect: parsed composition slots were not normalized to validated nonnegative integers, and the end-to-end parser/adapter test for that normalization was still an open priority. Estate-root containment and path-traversal rejection are likewise on the priority-zero list, not described as done in the frozen review.

A catalog is compiled, verified, and projected. Licensed-term compilation stays behind the license witness. Post-load verification of SQLite must not be called integrity verification until catalog and journal rows round-trip. Digests that cover only operation identifiers are not commitments to schemas or graphs. All-zero digest sentinels and fabricated lifecycle evidence are to be rejected before an admitted state.

Workflow validation checks a graph. It does not execute the workflow and does not establish soundness. Known gaps include resolving operations against a catalog and analyzing completion and dead tasks beyond acyclicity. The controller, HTTP surface, and command-line surface exist as adapters. Port names are not uniformly one protocol.

SQLite is the unit of work, with a WAL journal in the V3 test guide. The outbox does not establish exactly-once delivery. Open defects named in chapter 12 include no-subscriber behavior, partial fan-out, retry, and concurrent dispatch. An HMAC envelope binds the fields it actually covers. It does not establish an independent asymmetric signer. Supply-chain attestations are declared material, not a completed cross-party threat model. A receipt checklist is only as strong as the fields in the digest.

Migration has three claims that must stay apart: a byte manifest of successor files, a projection of a legacy Adversary package, and a semantic claim that meaning survived. Four-host byte parity is the first. It is not the third. V1 and V2 models are legacy. Custody is a procedure for those bytes. It is not admission of the successor as the same system.

## 5. The reference operad and the skill compiler

The reference tree owns registry, residual diagnostics, dispatch, and the skill compiler. Dispatch resolves a registered operation and returns `RESOLVED_NOT_EXECUTED`. Residuals and quotients are diagnostics. Scalar-to-contractive promotion is an open defect: a row that says `contractive` without a certificate is a lie, and chapter 12 records `validate_operad.py` exiting 1 with 26 residual-honesty errors of that kind (13 signature rows and 13 `SKILL.md` frontmatter fields) at the 2026-10-15 reproduction.

HoTT words in that tree are a software metaphor. They are not a formal HoTT development.

Chapter 12 reproduces twelve structural defects on `origin/main` at `201dc8d` (2026-10-15), under `workflows_agents_skills/skill_operad/`. They are historical findings. Chapter 27 describes a later resolver boundary and must be read before treating every one of them as still live. The reproduced list, kept because the atlas kept it:

1. `run` let a detector or executor exception escape instead of returning a typed refusal.
2. `run` trusted `anti.slot`; the slot check lived only in the inventory checker, so `slot: 3` could raise `IndexError`.
3. The run receipt stored output digests only. Two runs on two different clean files could be byte-identical.
4. `compose` treated inputs as a multiset, while `run` mapped each port name to one value. A repeated colour would be fed twice from one map entry. No minimal tree then had two such leaves.
5. Each detector rescanned files, so one file was read four times and could change between the check and the use.
6. An arity-1 op named `id_*` with matching colours and an empty residual was dropped as an identity, whatever its body did.
7. A composite of arity above 1, called with a one-tuple, unpacked it and evaluated the first inner op on the element.
8. The outer residual was added twice.
9. Composite ids `f"{o}_o{slot}_{i}"` gave `(a ∘1 b) ∘1 e` and `a ∘1 (b ∘1 e)` the same id.
10. `ensure_symmetric_closure` added every permutation of every op of arity above 1 and ignored the `equivariant` flag. The 10-ary op alone would add 3,628,799 ops. Another module checked the flag, so the two implementations disagreed.
11. `permute` appended the permutation to the name, so a second permute did not name the composed permutation. Equivariance of `∘_i` was not checked.
12. Unit compositions were written into the composition table and then read back, so the printed unit line was not evidence for the unit laws.

Also recorded there: `associativity_laws` empty in both copies of `composition_matrix.json`; tests compared colour lists on hand-written signatures; the primary composition matrix named an outer op `rip-papers` that was neither an op nor a skill, and two synthesized meta-skills with no directory; `quotient_operad.py` used bare imports and failed with `ModuleNotFoundError` on `evidence_observations`.

Chapter 27, verified the same day, states the boundary it claims for the native path: identity is a structural input leaf, and a name that looks like an identity does not remove an operation; residuals accumulate once; executor and detector failures become typed refusals; unavailable detectors do not count as cleared guards; repeated colours need an ordered value sequence rather than a colour-keyed map; tuple outputs stay one slot; the path is planar and does not generate permutations or automatic symmetric closure. Nested substitution is zero-based: `(A ∘_i B) ∘_(i+j) C = A ∘_i (B ∘_j C)`. Independent-slot interchange has a separate reindexing law. That chapter does not say every item in the reproduced list was closed. It says which boundary the native runner now states.

The bounded host catalog in that chapter supplies 15 operations and eight guards across five skills: silent-failure hunting, claim-hygiene scanning, test isolation, source-byte audit, and comment-purge proposals. The purge adapter checks Python AST preservation and does not silently rewrite files. Unimplemented meta-operations return `NOT_EXECUTABLE`. A successful finite run is not a theorem and not an admission of a new detector.

## 6. Operad v2: small ops, anti-ops, and a checker

Chapter 26. The v1 signature registered each skill as one coarse operation (251 skills when the chapter was written; 232 operations, one per skill, at `201dc8d`). The steps lived as prose in `SKILL.md`. A swarm could not wire an anti-skill to one step.

V2, schema `core.oewas.op_inventory.v2`, refines a skill into ops with typed ports, a planar wiring tree, and anti-ops that guard one slot of one op. Models are frozen and refuse unknown keys. A port is one of the ten colours or a declared subcolour such as `Audit.hype_hits`. An op with a `path::symbol` binding is `BOUND`. An op without one is `PROSE`. An anti-op names the op it guards, the slot, the port it inspects, and a refusal code.

The checker codes are the falsifiers:

| Code | Fails when |
| --- | --- |
| `OI1_SCHEMA` | The file does not match the models. |
| `OI2_PORT` | A colour is outside the ten, or a subcolour was not declared. |
| `OI3_DUPLICATE_OP` | An op or anti-op id is repeated. |
| `OI4_WIRING` | The tree names an unknown op, or arity or port fails. `ArityMismatch` and `ColorMismatch` come from `planar.formal_compose`. |
| `OI5_REFINES` | The leaves, as base colours, are not the coarse source in order, or the root is not the coarse target. |
| `OI6_UNUSED_OP` | A declared op is absent from the wiring. |
| `OI7_ANTI_OP` | The guard names a missing op, a missing slot, or the wrong port. |
| `OI8_BINDING` | The bound file or symbol is missing. |

Swapping two scanners that both yield `Audit.hype_hits` can still type-check locally and fail `OI5_REFINES` because the leaf order becomes `(Code, Paper)` instead of the coarse source. The fast PR gate runs this checker when the inventory, the v1 signature, the checker, or `domain/planar.py` changes. Otherwise it reports `NOT_CHECKED`. Nothing in the inventory executes a skill or grants authority.

## 7. Polarity: skills are not inverted by anti-skills

Chapter 13, dated 2026-08-20, status `mathematical_wip`. An anti-skill is not `f^{-1}`. In a multicategory an inverse need not exist. An anti-skill is an operation of opposite polarity.

- `O+` maps inputs and constraints to candidate artifacts.
- `O-` maps a candidate and a context to findings and unmet obligations.
- Repair maps a subject plus findings to a localized repair proposal.
- The gate is external. It is not an internal operadic self-promotion. The host dispositions are Hold, Repair, or Refuse.

The historical loop this spec factorizes is the v0.0.1 trace mine: 235 records in `unified_oe_trace.jsonl` (191 `COMPOSTED`, 27 `PROMOTED`, 13 `COAL`, 4 `CRYSTALLIZED`), 137 fingerprints, 56 stored reasoning graphs, 25 node-failure motif files, 14 antibodies, and the thresholds in `courage/solve.py`: recurrence `n ≥ 3` to activate a candidate, `n ≥ 5` to rewrite. A weighted historical example is `2 × 3 = 6` for `auto_false_lemma.json`. Thirty promoted morphism manifests, 4 hardened cache entries, and 20 fitness vectors sit beside that corpus. Recurrence and PageRank propose candidates. They do not write the admitted registry.

Prompt conditioning is not a projection onto a token manifold. A typed packet changes `p_t(· | x_<t, context)`. Where constrained decoding is installed, it renormalizes onto an allowed token set and leaves the rest at zero. That enforces syntax. It does not enforce semantic truth. The Symbol Game, in this note, is typed context conditioning followed by host-side validation and refusal.

Four precision corrections travel with the anti-skill: frequency is a seeding heuristic; PageRank is a ranking heuristic; Lamarckian language is a metaphor conditioned on an explicit fitness vector; the subject and the protected fields of a repair stay fixed. Forward synthesis builds a candidate. Backward traversal lists the obligations the candidate has not met. The gate is outside both.

Chapter 21 adds the zero-sum admission game between those two portfolios, convergence telemetry that is supposed to halt rather than cycle, and a StructureBench risk vector. Chapter 22 states the same split as corpus-grounded discovery: constructive portfolio `O+`, adversarial portfolio `O-`, unary and binary and triplet relations, deterministic verification, an optional perceptual audit, and an independent replay. Those chapters are specifications of that protocol. They are not a report that the protocol has been admitted.

## 8. The applied workflow that does not yet import

Chapter 14 reviews a proposed `OEASWorkflowOperad` and eight Python modules. No source was modified. The architectural table is kept: colour is a port, a generator is a skill invocation, a tree is a workflow, an algebra is a runtime, an agent binding is a partial implementation, policy is an external gate, a receipt is an evaluation record. The Python under review did not implement that table.

The blockers:

- `OEAS-IMP-001`. The application imports `PlanarColoredOperad` from `colored_operad`. The supplied module is `coloured_operad.py` and defines `ColouredOperad`.
- `OEAS-IMP-002`. Seeding eight colours is not a fence, because `add_operation` inserts every colour it sees. `register_skill("x", ["Unadmitted"], "MintedAuthority")` succeeds.
- `OEAS-IMP-003`. `Proof`, `Audit`, `Receipt`, and `Ledger` as unrestricted outputs collapse a proposal into an epistemic status. The review asks for candidate colours that become admitted colours only at an external port.
- `OEAS-IMP-004`. Agent capability binding is dead data.
- `OEAS-IMP-005`. Composition discards the workflow tree.
- `OEAS-IMP-006`. The algebra cannot interpret a workflow.
- `OEAS-IMP-007`. No evaluation receipt exists.
- `OEAS-IMP-008`. Identity recognition is forgeable by string prefix.
- `OEAS-IMP-009`. The associativity witness shows signature coincidence only.
- `OEAS-IMP-010`. `PlanarTree` cannot construct or graft the advertised tree.

The tower the review wants kept, with each level marked `Defined`, `Represented`, `Computed`, or `Verified`, includes coloured and planar operads, trees, algebras, modules, monoidal and symmetric enrichment, quadratic relations and Koszul duality, and little-disk structures. Keeping the mathematics is not a claim that the algorithms exist. Symmetric enrichment in that list is aspiration beside the `NONCLAIM` on a symmetric action in chapter 03.

## 9. Seven acts, deep modules, and a production sketch

Chapter 18 specifies an adversary workflow of seven acts. They are a state machine and a claim-discipline document, not a measured run:

1. Patriarch's Ponds: intake and the problem envelope.
2. The Variété: break false consensus and sycophancy.
3. Griboyedov House: the loss ledger and bureaucratic ossification.
4. The 9-dot gauge break: leave the frame the previous acts were using.
5. The Great Ball: adversarial stress and a falsification firewall.
6. The basement cell: extraction into a mechanized check, named as Lean or an AST kernel.
7. Flight into dawn: a terminal gate and a receipt archive.

The 9-dot break is Act IV. Panel personae are domain protocols. Compilation targets a 9-step tape and typed sinks. The run artifacts are bounded. The chapter's own claim discipline is the ceiling.

Chapter 19 specifies skill consolidation: a 5-layer deep module, 8 preserved composite entrypoints, and 33 micro-skills mapped onto parents, with archived candidates whose knowledge is absorbed rather than left as separate skills. Acceptance is mechanical. The chapter does not say the migration has been executed.

Chapter 20 is the V3 production sketch: four Clean Architecture layers, three rings, a coloured multicategory graded by an epistemic sort and a data sort, a lossless CommonMark claim with gap-free contiguity, SQLite-WAL and an outbox, Kahn scheduling of a multi-agent DAG, a FastAPI router at `/api/oewas/v3`, and manifest signing. Chapter 12's stable nonclaims still govern this sketch. The regex fence parser is not a complete CommonMark parser. The outbox is not exactly-once. HMAC is not asymmetric attribution. A production sketch that asserts those properties is ahead of the evidence.

Chapter 16 is the test guide: end-to-end pipeline, v1/v2 to v3 migration, outbox atomicity and at-least-once dispatch, concurrent idempotency, an ASGI stress test, a 120-request burst, SQLite WAL, the higher-operad adapter, a skill-migration manifest parity check, DAG compilation, projection signatures, and CLI exit codes including CP1252 safety. A named suite is evidence for that suite. Chapter 09 lists the falsifiers still missing: parser agreement, semantic mutations, provenance, workflow soundness, reference-operad laws, and compiler promotion.

Chapter 15 inventories an archive: 57 crates under `sentinel/engine/crates/` in that note, the Simplex Cosmos stack, historical Rust subsystems, the `.atp` AutoP language, and the Python estate. Chapter 17 is the integration plan that would connect OEWAS to the Symbol Game, to swarms, to an OEOS sandbox, and at last to that kernel. Phases 2 through 5 are plan. Phase 1 is the bounded-context synchronization the note calls current. Counts and paths in that inventory are as of the note. They are not a live crate census.

## 10. Load, scope, and what the operad does not do at session start

Chapter 25 reviews agent setup. The findings it states with evidence:

- Sibling `CLAUDE.md` files dominate the always-loaded context.
- 39 of 40 agents cannot be spawned as written.
- Hooks and safety directives are prose in Claude sessions.
- Skill descriptions are cut to names for 70% of skills.
- The operad registers whole skills. Nothing composes through it at run time.
- Swarms pick skills by their own lists, not by operadic substitution.
- Mirroring is byte-exact and copies code and logs four times.
- Rules are duplicated; some prose restates a check the machine already enforces; some rules lack ids.
- Skills sit inside the size budget and near it.

Chapter 24 answers part of the load with rule scoping: an always-loaded budget, and path-scoped rules that load on first touch. The checks are R9 in `skill_compiler/rule_scope.py`. The chapter lists what that gate does not cover. Chapter 28 fits the skill listing into the same budget and likewise lists what it does not yet do. Neither chapter makes the operad a runtime composer. That negative is finding F5.

Chapter 23 is the consolidation plan: exact residuals, result imports, compiler profiles, teaching claims, a caller census that is blocked, one colour owner that is blocked, immune availability, and one Adversary bundle. Several steps are marked `PROPOSED`. Colour-ledger sites on the stale map are not the live JSON homes. Tomorrow's demo contract in that chapter is a contract for a demo, not a production cutover. Chapter 29 is the adversary management ladder: how to build, inspect, run through the IDE or Python, continue a campaign only after an explicit charge decision, and what was observed on the continuation dated 2026-10-16.

## 11. What this atlas refuses to say

Stable nonclaims, from chapter 12, kept here in one place because every later sketch has to survive them:

- The composition layer is not a symmetric operad and has no equivariance proof.
- Structural association is not behavioral equivalence.
- Residual rows do not prove contraction, quotient admissibility, or promotion.
- Capability slices are not proved sub-operads.
- Graph validation is not execution or workflow soundness.
- The regex fence parser is not complete CommonMark.
- SQLite storage is not a lossless event-sourced aggregate.
- The outbox does not establish exactly-once delivery.
- HMAC does not establish independent asymmetric signer attribution.
- Four-host byte parity does not establish semantic migration.
- A generated or retrieved skill or workflow does not auto-acquire admission or authority.
- HoTT terminology in the reference tree is not a formal HoTT development.
- Research citations do not validate this repository.

Historical numbered documents and duplicated images stay tracked for provenance. They are superseded as operational guidance because they mix implemented, historical, and proposed states and overstate parser, persistence, operad, execution, signing, and production properties. Retiring them is a separate governed change.

## 12. What a production claim would have to show

Until all of the following are independently evidenced, `AuthorityEffect: None` and shadow mode remain the system-level description.

- One canonical model, with versioned compatibility adapters.
- Persistence round-trip and concurrency tests that cover the aggregate.
- Typed refusals for untrusted input.
- An executor and effect model with authorization checks.
- Workflow completion and recovery semantics.
- Durable subscriber-specific outbox delivery.
- A threat model for provenance and authentication.
- Exact-SHA replay receipts and mutation coverage.
- Readiness and integrity probes.
- Explicit human approval for any cutover that would bear authority.

Priority zero in the same chapter is the safety work in front of that list: nonnegative composition slots and a parser test; semantic SQLite round-trip before the word integrity is used; domain-separated digests and mutation tests; estate-root containment; HMAC fields bound and the primitive named; outbox failure modes; reference-operad unit closure after any symmetric expansion, with validator errors fatal; no scalar-to-contractive promotion; skill-compiler budget and promotion checked against the current register; colour paths and the immune port kept honest, with immune decisions on `ImmuneScreenPort`.

The research program in chapter 10 is allowed behind those gates and not instead of them: a declared grammar tested against constrained decoding, a bounded provenance graph, candidate workflow memory that a human still admits, attestations only under a written threat model, and planar normal forms for structural equivalence without an execution claim.

The thirty source notes remain the atlas. This monograph is their order: claim states, the planar law, the store, the reference defects and the later resolver boundary, polarity, the reviews that refuse a fake proof colour, the sketches that are still sketches, the load findings, the nonclaims, and the production bar.
