# Woland's Retinue v0.1: typed instruction ingress

**Status:** Design contract and migration plan; not a claim of production cutover.
**AuthorityEffect:** None. **Owner:** OEWAS compiles instructions; OEEIS admits antiskills; Woland executes bounded bouts.

## Decision

One `OmegaEngineWolandSwarm` is the ordinary execution root. Governing councils
and paper repair/review may retain separately named swarm specializations because
their independent decision procedures need explicit boundaries. Research,
software development, project management, cognitive operations, teamwork preview,
and swarm development become *workload profiles* and typed operations, not
additional sovereign swarm classes. A profile can only narrow the base's ports,
terminals, and budget. It cannot create a new authority principal.

This is not a claim that the current runtime already does this. The current
`specializations.py` now declares only the two exempt subclasses. The seven
ordinary workloads, including the research loop, use narrowed profiles on the
Woland base. The OEWAS compiler is not yet mandatory at Woland ingress. Until
the cutover gates below
pass, `canonical_cutover=false` and old entrypoints remain compatibility shims.

> **Status at `201dc8d` (2026-10-15).** The paragraph above overstates the
> current binding in three ways. The research and researcher profiles in
> `omega_engine_woland/use_cases/base_swarm/specializations.py:39,81` require
> the `/research` and `/deep-research` skills, which do not exist, so
> `omega_engine_woland/tests/spine/test_swarm_specialization_gate.py` fails 2 of
> 23. The retinue tiers in `omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml` and
> the stage routes in `omega_engine_woland/infrastructure/research/stage_routes.py` are strings,
> not OEWAS op ids. Woland does not call the OEWAS op resolver. Binding
> retinue steps and research routes to typed op terms is workstream I3 of
> [EPIC-OE-OEWAS-012](https://github.com/dbccpage/the_symbol_game/blob/82eab88b4b7ec3cd88367796971b3cda174ef0d5/omega_engine_ppo/plans/epics/oewas/epic_oe_oewas_012_woland_operad_binding_and_management_ladder_pilot_plan.md).
> See also the status section in [`00_index.md`](00_index.md).

## The smallest unit and the categorical levels

Store short, task-independent **instruction clauses** at
`omega_engine_operads/catalog/operands/v1/<domain>/<id>.md`.
The target file contract contains one immutable UTF-8 body with a stable ID,
versioned input and output colour/schema references, an exact source digest,
dependencies, authority ceiling, effect class, and applicability predicate.
The checked-in specimen has no applicability predicate yet. A clause is an
operand: data supplied to an operation. It is **not** itself an operad, a
skill, an executable, or an admission. A source byte interval and digest is a
provenance slice; a categorical span instead needs two typed legs
`input <- evidence -> output`. Do not use the word *span* to grant the latter
semantics to a substring.

Use a small, ordered, coloured multicategory as the v0.1 composition model.
Colours are versioned contracts `(colour_id, schema_ref, schema_digest,
validator_digest)`, not English tags. An operation has an ordered input
boundary `(C1,...,Cn) -> D`, an executor binding, an effect bound, and a
residual policy. Substitution into slot `i` is permitted only when the child
output contract equals the parent input contract byte-for-byte; no implicit
coercion, permutation, weakening, or effect escalation. Identity and nested
substitution must compile to the same canonical boundary and trace under the
declared comparison. If a dependency is absent, stale, cyclic, duplicated,
unadmitted, or wrong-coloured, compilation refuses with a typed residual.

Text instruction composition is not automatically semantic composition.
The compiler can prove that declared interfaces and source digests fit; it
cannot prove that a model obeyed the instructions. Verification remains an
external test/checker obligation. Higher categorical 2-cells should represent
explicit, replayable transformations between *compiled plans* (for example,
an approved revision with preserved boundary and effect), not a slogan about
all prompts being equivalent. No general HCT coherence or mathematical truth
claim is earned by v0.1.

The implemented candidate slice reads only explicit files from that location,
refuses aliases/path escapes, requires one operand and operation per file,
checks a closed colour vocabulary and exact schema/validator boundaries, and
compiles nested ordered substitution into a source-bound digest. It has
finite source/tree/depth limits. The checked-in
[`claim_hygiene.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operads/catalog/operands/v1/woland/claim_hygiene.md)
is intentionally unbound; it demonstrates where a small clause lives and
must be refused until real validators/executor and independent admission are
available. `CandidateInstructionPlanV01.admission` is always `Unadmitted`.
The candidate compiler now carries the union of declared effects and tool
references, operation count, and total instruction bytes. It refuses any
undeclared ceiling widening before returning a plan. An explicit task-shape
selector matches workload profile ID and digest, domain ID, and exact ordered colour/schema/
validator boundaries and externally required operation IDs, then chooses the
unique least-node applicable plan;
ties, malformed matching routes, and missing matches refuse. It binds the
request digest, every considered route (including boundary mismatches), chosen
route, and ceilings in a selection
digest, but its result is still `Unadmitted`. The actual task domain/profile
must be independently bound; objective prose cannot select or admit itself.
Three more small, intentionally unbound Woland clauses now cover checker
receipt binding, critic JSON, and fixture/ablation authority ceilings. Their
[`migration_inventory.json`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_operads/catalog/operands/v1/woland/migration_inventory.json)
pins the legacy skill's exact SHA-256 and source line/byte spans. The three
operand bodies now equal those UTF-8 source slices byte-for-byte, excluding
the source line ending. Coverage remains partial and semantic equivalence
remains unverified. No legacy prose has been
removed or promoted on the strength of that inventory.

## Independent instruction admission decision

The human-approved OEWAS governance manifest is the **instruction-plan**
admission authority for v0.1. OEEIS keeps separate authority over anti-skill
specification admission and guard activation. Neither authority may stand in
for the other. Store approved instruction manifests and detached signatures
under `omega_engine_operads/governance/instruction_admission/v1/`,
not among operands or in `.agents`. Keep the operator-maintained OpenSSH
`allowed_signers` trust root outside that source/manifest tree; copying a
public key or an `approved_by` string into the manifest does not create trust.

The implemented verifier accepts one canonical JSON decision signed in the
`oewas-woland-instruction-v0.1` SSH namespace. It refuses unless the trusted
signer identity, exact bout-request digest, task-shape digest, workload profile
ID and digest, domain, deterministic selection digest, selected route, plan
digest, and selected source snapshot digest all match. Source bytes, validator
and executor claims still must be freshly read and compiled before that check.
The signature shows possession of an operator-trusted key, not that the
instructions are semantically correct or that a model obeyed them. A verified
decision is evidence with `AuthorityEffect: None`; it does not mutate the
`Unadmitted` candidate or authorize dispatch by itself.
The present manifest binds one exact request digest: it is a scoped v0.1
custody pilot, **not** a reusable approval of a whole skill family. Reusable
plan grants would need a separate signed applicability/ceiling contract and a
per-run selection attestation; deleting `request_digest` alone from this
manifest would widen authority without defining those obligations.

An opt-in Woland ingress adapter now re-reads each configured operand file,
recompiles and reselects the candidate route, verifies the detached decision,
and emits bounded canonical native transport bytes in a typed request-bound
receipt. It refuses an in-repository signer trust root. An operator fixes the
Woland workload profile and domain at adapter construction; the adapter
rejects conflicting route/task claims, hashes the declared profile's canonical
wire form, and requires a matching native specialization verdict on each call.
An explicit immutable task shape fixes the request digest, ordered input/output
colours, and effect/tool/text/node ceilings before source selection. A changed
request refuses. The adapter configuration is immutable and requires absolute
manifest, signature, and signer-root paths. The operator must still establish
the external provenance of that task contract; the adapter cannot infer it
from objective prose or source files.
The default composition root does not configure this adapter.

No human-signed production manifest, production trusted-signer binding, or
live plan-consumption/receipt-persistence binding is checked in. The current
Woland clauses have zero validator/executor digests and therefore cannot be
selected as valid plans for admission. The synthetic signature test checks
the verifier contract and tamper refusals only. `canonical_cutover=false`.

## Custody and execution order

1. OEWAS reads the selected source files and a separate admission ledger.
   Content may request admission but never grants it. Hash exact bytes before
   parsing; reject symlinks, escapes, duplicate IDs, and mismatched locks.
2. Resolve an explicit workload profile and task input contracts. Select the
   smallest applicable operation DAG by stable IDs; expand dependencies,
   type-check ordered slots, enforce effect and resource budgets, and emit a
   canonical plan digest plus source/validator/executor digests. Ambiguous
   applicability is a refusal, not a model-selected tie-break.
3. Woland checks that the plan's licensed ports and terminal set are subsets
   of the native-validated workload profile. No plan is supplied by a model.
4. OEEIS independently supplies an admitted, active antiskill snapshot bound
   to the same task/plan digest. At *pre-dispatch* and *pre-seal*, `REFUSE`
   blocks; `HOLD`, missing profile, stale evidence, or unavailable OEEIS
   cannot be promoted to a pass. Candidate-only mined residuals do not enter
   executable guidance. The verdict comes from checker evidence, never prose.
5. Seal the native five-file run bundle with its source snapshot, selected IDs
   and order, plan digest, profile, host/checker receipts, rejected candidates,
   and native terminal. The Python outer pre-seal decision runs *after* that
   native seal, so it must not mutate the bundle or add a sixth file to it.
   Instead, persist a separate content-addressed OEEIS attestation outside
   the native run directory that joins the exact native bundle/receipt hashes
   to the request, task shape, plan, manifest, active registry/profile snapshot,
   both OEEIS stage decisions, and final routed terminal. Replay must verify
   both artifacts and reproduce the same plan and routing decision; model text
   is not a deterministic input unless frozen by digest.

`.agents` remains a *discovery and host projection* surface: `AGENTS.md`,
`/woland`, two exempt swarm shims, and a bounded number of governance links.
Rules are projections from versioned contracts, not a parallel authoritative
policy system. `.claude`, `.codex`, and `.grok` shims may be generated from
the same OEWAS manifest, with a four-host parity gate. Do not copy operand
bodies into these folders. OEEIS records live in its own estate and cannot be
self-approved by OEWAS frontmatter or by Woland narrative.

The parity gate now checks byte identity for the Woland skill, its references,
agent projection, and base-swarm rule across all four hosts. At this stage it
protects against *drift*, not duplication: each host still carries nine Woland
skill files (84,610 bytes). Do not delete those instructions before their
clauses have been inventoried, typed, and independently admitted; first make
the central catalog the source of truth, then replace host copies with short
generated entrypoint shims.

## Retinue v0.1 migration matrix

| Old surface | v0.1 role | Port ceiling to preserve |
|---|---|---|
| `OmegaEngineResearchSwarm` | `research` workload profile | base ports |
| `OmegaEngineCognitiveOperationsSwarm` | `cognitive_operations` profile, synthetic-only | base ports |
| `OmegaSwarmDeveloper` | `swarm_developer` profile | base minus CODA/LGGR |
| `OmegaEngineSoftwareDevelopmentSwarm` | `software_development` profile | base minus CODA/LGGR |
| `OmegaEngineProjectManagementSwarm` | `project_management` profile | base minus CODA/LGGR/envelope |
| `TeamworkPreviewSwarm` | `teamwork_preview` profile | base minus CODA/LGGR/envelope |
| `OmegaEngineResearcherSwarm` | `researcher` profile for WF_RESEARCH_PFP | base minus CODA/LGGR |
| Governing councils | exempt explicit specialization | base minus CODA/LGGR |
| Paper repair/review | exempt explicit specialization | base ports |

Moving these to the base class *without* workload-profile injection and native
validation would widen several licenses; it is prohibited. The research-loop
controller remains authoritative for its own checkpoints and budget even after
its wrapper is renamed from `ResearcherSwarm` to `ResearchLoopUseCase` (done).

## Cutover gates and v0.2 boundary

The v0.1 cutover requires executable tests for source/admission separation,
wrong colour, missing/stale digest, duplicate/cycle, ambiguous task selection,
effect/port/budget widening, OEEIS `HOLD` and `REFUSE` before dispatch and seal,
deterministic plan replay, and four-host projection parity. Then migrate all
non-exempt callers, remove their swarm classes, and only then set the cutover
flag. A doc or parser test alone is not that cutover.

Current implementation status: the class collapse, narrowed profile factory,
candidate-only source reader, structural composition tests, and deterministic
candidate task-shape selection tests are present.
The outer Woland route now downgrades an authorized native bout to
`RequiresLift` when pre-seal anti-skill clearance is missing or held, while
preserving the native receipt. Non-fixture calls through the Woland base now
require a bound `CLEAR` anti-skill decision at the new closed `PRE_DISPATCH`
stage before the native bout port; missing runtime yields `HOLD` and refusal.
This metadata screening now binds a canonical digest of every bout-request
field, including carrier input, ablation flags, and compute budget, but is not a
content verifier or instruction-plan admission. That request digest is the
SHA-256 of the request's canonical JSON (sorted keys, compact separators,
`ensure_ascii=True`), the same canonical form as every other digest on this
seam, so an operator minting `task_shape.request_digest` reproduces exactly
that encoding. The bout service has a
pre-dispatch ingress port *before both its native fast path and Python fallback*;
non-fixture requests now refuse with `INSTRUCTION_INGRESS_UNBOUND` when no
independently bound verifier exists, even if a Python caller omits the strict
flag. When an instruction verifier is injected, the same service still refuses
non-fixture execution unless an independently bound active anti-skill gate
returns subject-bound `CLEAR`. Fixture-only service requests remain a non-authorizing compatibility
path. The CLI has no admission binding yet, so every non-fixture bout refuses
at its own earliest ingress, before provider construction and credential lookup.
The Python service composition root does not construct an explicit OpenRouter
turn executor. A direct non-fixture runtime build with `provider=openrouter`
now refuses before output setup; a Python fallback service configured that
way also refuses at composition. The native provider path **through the bout
service** requires its instruction and anti-skill pre-dispatch gates. A
hash-only ingress receipt now refuses non-fixture service calls; a supplied
plan must be canonical, match the receipt digests, and reach a native consumer.
The Python fallback refuses a supplied plan rather than silently dropping it.
These transport checks do not establish an independent production admission
issuer or make the native live path available. The exported
`run_native_bout(live=True)` helper and direct Rust host invocation bypass the
Python service, so the native host now refuses **every** live bout before
routing-table load, credential lookup, transport, ledger, or journal. This is
a temporary safety gate, not plan admission: it can only be relaxed after the
native host checks, consumes, and persists the exact selected instruction plan.
An explicitly injected mediated transport remains a trusted caller seam, not
a production plan admission.
The fixture custody slice transports a bounded ordered-body payload from an
injected typed service ingress through the native port to the native host.
The host recomputes its length-framed UTF-8
body digest and source-snapshot digest, appends the exact bodies to every
captured seat prompt, and stores the full payload in `summary.json` plus the
plan, manifest, and body digests in `receipt.json` (also on captured refusal).
Python constructs this payload from a signed-selection verifier result, but a
synthetic fixture can exercise the transport without a human signature. A
service-level fixture regression checks prompt consumption and persisted
receipt custody end-to-end. That shows byte flow and persistence, not
production admission. `live=true`
still refuses before it can consume even a syntactically valid payload; the
native host has no independently configured human signer trust root or
task/plan-bound OEEIS decision yet.
The Woland composition root passes the same anti-skill adapter to its base
swarm and underlying service. The production adapter now holds an immutable
active-registry/profile snapshot. The outer route retains its pre-dispatch
decision and checks pre-seal stage, request-and-native-receipt-bound subject,
registry, and profile against it; an untyped response, exception, profile
drift, non-content-addressed live receipt, or non-`CLEAR` decision cannot
promote an authorized native result. A base-swarm call still evaluates
pre-dispatch twice with different producer identities. The inner service's
subject now binds the exact OEWAS plan, source snapshot, and signed-decision
digests as well as every request field; a stale plan receipt refuses before
the anti-skill gate. The signed-decision digest is evidence-scope data, **not**
OEEIS `approval_reference` or action authority. The outer pre-dispatch and
pre-seal decisions still do not share that plan-bound subject, and neither
decision is persisted as one task/plan-bound OEEIS snapshot receipt. The
separate outer attestation described above is therefore a cutover requirement,
not an implemented feature.
The default port is a seam, not an admission implementation. Signed
instruction-plan verification is available through the opt-in OEWAS adapter,
but no production manifest, external signer root, or externally sourced task
contract is configured at Woland's composition root. Independent
binding of task applicability to the live
request, Woland's production plan check and live plan consumption,
active OEEIS profile binding, and receipt replay are **not** yet implemented.
The seam now rejects a bare `Ok(None)` from an injected verifier: it requires
an exact typed receipt naming a compiled plan, source snapshot, admission
receipt, verifier, and SHA-256 binding of every bout-request field. For a
non-fixture bout, it also requires bounded canonical plan bytes; hash-only,
mutated, or unconsumed payloads refuse before execution. A stale request
binding refuses before native or Python execution. These are transport and
custody checks only; the composition root still supplies no independent
issuer, and a constructed receipt cannot self-authorize a plan.
The fixture compatibility path must not be described as v0.1 cutover.
The separate graph lane now refuses a live `--gateway-factory` before task
read, provider import, or output creation; the programmatic graph builder also
refuses an injected live gateway. Deterministic native catalog enumeration and
explicit fixture graph runs remain non-authorizing. The alternate
`run_ddc_operad_bout` path is covered by a regression test showing that its
non-fixture request reaches the service's typed ingress refusal before a run is
written. `persist-run` persists caller-supplied material and has no provider
dispatch, but its input origin and admission status are not yet bound to a
compiled instruction plan. The historical `retinue_sandbox` provider has been
quarantined as fixture-only: without `OPENROUTER_OFFLINE=1`, it returns a typed
`SandboxLiveRetired`-labeled failure before credential discovery, provider construction,
or network access. Its direct adapter/HTTP code was removed, while retained
research artifacts were not deleted. The full production import-mediation scan
now passes with an empty unparseable-file exception set. This is a model-access
boundary, not evidence that the separate toy sandbox is the v0.1 Woland base.
The sandbox's historical live-stub and demo suites are still failing; current
quarantine and checker controls have only the scoped passes reported in the PR.

Graph replay exposed and now repairs a separate pre-existing custody mismatch:
the native writer emits `receipt.json`, `novella.md`, `dda_actions.jsonl`,
`ddc.jsonl`, and `summary.json`, but graph replay expected only four. Replay
now requires exactly those five regular files, checks the receipt digest for
both tapes, and checks their byte parity. This is bundle integrity, not OEWAS
admission or a claim that every Woland run records a typed plan.

The Master and Margarita `operator_registry.yaml` already states the crucial
separation `Persona != Operator != Skill != Verifier != Authority`. Retinue
characters select bounded strategies; an operator has typed inputs/outputs;
neither is a checker. The PFP `gates/gate_register.yaml` lists 13 primary, 10
inter-, and 3 empirical gate declarations, but its README explicitly says
these do not replace compiled verification. Treat those YAML files as source
contracts to bind to concrete validators, not as automatic proof of passage.

The separate deep-researcher candidate in `codex/typed-research-review-20261007`
is *inactive*. Its `engine_algebra_requirement_20261007` addendum sketches a
v0.2 typed engine family, including snapshot/source-span/claim/result types,
changed-region and unchanged-dependency obligations, and identity/composition
tests. Its host closeout records `NeedsExternalOracle` and unresolved complete
inventory. Therefore v0.1 must **not** import or activate it. A follow-on PR
may pilot one representation change with independent oracle and custody; only
then consider promoting those engine-algebra concepts into Woland.
