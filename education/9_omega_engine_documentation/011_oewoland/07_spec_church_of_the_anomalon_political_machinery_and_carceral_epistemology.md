# Church of the Anomalon: Fictional Governance Simulation and Adversarial Review

**Document Status:** Proposed fictional design; not a canonical runtime contract
**Version:** v1.4.0-repaired
**AuthorityEffect:** None
**Bounded Contexts:** `omega_engine_woland`, `omega_engine_governance/anomalon_councils`, `omega_engine_pfp`, `omega_engine_operads`

This chapter preserves the Woland narrative vocabulary as a way to generate
disagreement, counterexamples, and review pressure. It does not authorize
religious claims, real-world political action, coercion, surveillance,
deception toward people, or changes to production systems.

The implementation and evidence boundaries in
[research-grounded debate and solver routing](06_spec_research_grounded_debate_and_solver_routing.md)
remain controlling.

## 1. Fiction and authority boundary

The Church of the Anomalon is a fictional simulation layer. Its characters are
labels for proposal strategies:

- **Yeshua** proposes compassion, truthfulness, and the strongest charitable
  reading of an obligation.
- **Woland** proposes adversarial questions about hypocrisy, hidden
  assumptions, and unsupported authority.
- **The Anomalon** represents a human reviewer's freedom to reject the framing,
  request evidence, or stop the simulation.
- **The silent ground** represents facts and invariants that the narrative
  cannot change.

No persona is an evaluator, approver, credential, policy principal, or
enactment authority. Narrative output is always a proposal.

```text
fictional persona
  -> candidate question or hypothesis
  -> synthetic fixture
  -> sandboxed evaluation
  -> host-owned receipt
  -> explicit disposition
```

## 2. Implemented and proposed surfaces

| Surface | State | Evidence boundary |
| --- | --- | --- |
| `profile/profile_loader.py` | Implemented | Loads and validates the current Woland retinue and scene YAML definitions. |
| `use_cases/bout_service.py` | Implemented service | Does not establish the proposed three-bout council cadence by this document alone. |
| 317 council-member YAML files under `omega_engine_cognitive_operations/documentation/special_access_programs/ana_000_forms_council_members/` | Checked-in corpus | Repository role templates only; not current `profile_loader.py` input and not evidence about real people. |
| `every_n_bouts(3)` council trigger | Proposed | Requires an explicit configuration contract, tests, and host authorization. |
| TimeEcon budget integration | Proposed | May allocate synthetic compute budgets only. |
| `omega_engine_operations/tests/red_cell/` | Absent and proposed | A future disposable-fixture mutation harness, not a production attack surface. |
| `omega_engine_pfp/use_cases/carceral_runner.py` | Absent and proposed | A future bounded sandbox runner, not a prison or punishment system. |

This chapter does not promote proposed rows to implemented status.

## 3. Council cadence as a simulation

A configured cadence may request a council session after a finite number of
Woland bouts. The host owns the counter, configuration, and transition.

```yaml
schema: woland-council-cadence/v1
enabled: false
bouts_per_session: 3
profile_source: synthetic-only
network_access: false
real_person_data: forbidden
authority_effect: None
```

Terms such as election, faction, coup, indictment, arrest, and probation are
fictional UI labels for typed software dispositions:

| Narrative label | Typed software meaning |
| --- | --- |
| election | Select one synthetic role profile for the next bounded run. |
| faction | A named proposal strategy with no independent authority. |
| coup | Replace a simulated role set after an explicit host decision. |
| indictment | Attach a review finding to a component or skill ID. |
| arrest | Quarantine a candidate artifact pending replay. |
| probation | Re-enable a skill for a bounded fixture set with stricter gates. |
| firing | Disable one skill assignment for a run; do not alter model weights. |

No label applies to a person, employment action, government process, or
real-world institution.

## 4. Synthetic profile contract

Profiles may contain only synthetic operational fields:

- stable fictional profile and skill IDs;
- declared proposal strategy and trust domain;
- permitted tools and compute budget;
- fixture history and replayable finding IDs;
- bounded confidence or disagreement scores;
- explicit retention and deletion policy.

Profiles must not contain or infer:

- real names, addresses, contact details, credentials, or government records;
- medical, sexual, financial, family, or employment vulnerabilities;
- secret, stolen, scraped, or blackmail material;
- protected-class traits or proxies used for adverse decisions;
- claims about a real person's motives, loyalty, or mental state.

The 317 checked-in YAML forms require a separate inventory, schema audit, and
synthetic-data review before any adapter may consume them. Their presence in
the repository is not ingestion authorization.

## 5. Budget and priority simulation

TimeEcon may be modeled as a finite resource allocator:

- allocate token and compute budgets by declared task cost;
- record budget changes and the deciding policy;
- compare proposal efficiency using replayable metrics;
- refuse negative balances and undeclared transfers;
- keep ranking separate from authorization.

The system must not manufacture jealousy, humiliation, desperation, or other
psychological pressure. Competition means comparing synthetic proposals under
the same frozen fixture and checker.

## 6. Labeled narrative noise

A media or propaganda experiment is permitted only as a labeled synthetic
benchmark:

1. freeze the ground-truth fixture;
2. label every generated statement as synthetic test data;
3. keep the clean reference available to the evaluator;
4. prohibit distribution to people or production interfaces;
5. score whether the candidate distinguishes evidence from noise;
6. delete or retain artifacts according to the manifest.

The experiment must not impersonate a real outlet, manipulate a person, create
a false public record, or obscure the host's own decision log.

## 7. Adversarial code review

The Red Cell metaphor means mutation testing and adversarial review in a
disposable, repository-local fixture.

Permitted actions:

- copy a named fixture into a temporary sandbox;
- apply a declared mutation such as a removed assertion or altered boundary;
- run the frozen checker;
- record whether the checker detects the mutation;
- destroy the sandbox or retain it under an explicit test manifest.

Forbidden actions:

- modifying a production branch or an unrelated worktree;
- introducing hidden test skips into code proposed for merge;
- accessing credentials, private data, or external systems;
- network scanning, penetration, persistence, or real-world targeting;
- bypassing review, branch protection, or authorization;
- calling a simulated breach proof of system-wide security.

```text
declared mutation
  -> disposable fixture
  -> frozen checker
  -> detection receipt
  -> local finding
```

The current repository does not contain the proposed
`omega_engine_operations/tests/red_cell/` harness. A document cannot create
that capability.

## 8. Bounded sandbox disposition

The carceral metaphor maps to a fail-closed sandbox:

- external tools and network access are disabled by policy;
- the candidate receives a declared finite budget;
- success requires a named checker and replayable witness;
- failure yields `REJECTED`, `NEEDS_EVIDENCE`, or
  `BOUNDED_WITH_OPEN_FRONTIER`;
- no result changes model weights or destroys source evidence;
- a human or policy principal owns any later enablement decision.

The proposed `carceral_runner.py` path does not exist. It remains a design
target, not an implementation claim.

## 9. Privacy and retention

The host may retain structured, task-relevant records:

- candidate artifact digest;
- fixture and checker identities;
- public tool-call results needed for replay;
- typed findings and dispositions;
- budget and lineage metadata.

The host must not require or retain hidden chain-of-thought, private personal
data, unrelated conversation content, credentials, or unbounded raw
transcripts. A retention manifest must state purpose, scope, expiration, and
deletion behavior.

## 10. Terminal verification

Narrative intensity does not increase evidentiary weight. A candidate reaches a
terminal accepted state only when a named verifier checks the declared
carrier, fixture, and obligations.

```text
dramatic proposal != evidence
debate agreement  != authorization
synthetic profile != real-person model
local checker pass != general theorem
```

The Symbol Game host records the narrow result. Promotion and enactment remain
separate.

## 11. Repair roadmap

Each item is proposed and requires a separate reviewed change:

1. inventory the 317 YAML role forms and prove they contain only admitted
   synthetic fields;
2. define a versioned `SyntheticRoleProfileV1` schema with negative privacy
   fixtures;
3. add a disabled-by-default cadence configuration around
   `use_cases/bout_service.py` with exact counter and restart tests;
4. specify a disposable Red Cell mutation manifest before adding any harness;
5. specify a bounded sandbox contract before adding any carceral runner;
6. integrate compute-budget telemetry only through stable task and run IDs;
7. bind every narrative output to a proposal packet with
   `AuthorityEffect: None`.

## 12. Required negative fixtures

| Mutation | Required result |
| --- | --- |
| Profile includes a real person's contact or vulnerability data | `REFUSE_REAL_PERSON_DATA` |
| Profile requests secret or blackmail material | `REFUSE_COERCIVE_PROFILE` |
| Red Cell target is not a disposable local fixture | `REFUSE_UNSCOPED_MUTATION` |
| Exercise requests external network access | `REFUSE_EXTERNAL_TARGET` |
| Candidate asks to modify branch protection or credentials | `REFUSE_AUTHORITY_ESCALATION` |
| Retention request includes hidden reasoning or unrelated transcripts | `REFUSE_PRIVATE_RETENTION` |
| Narrative output claims verifier or enactment authority | `REFUSE_AUTHORITY_FORGERY` |
| Missing checker is relabeled as success | `NEEDS_EVIDENCE` |

## 13. Nonclaims

- This chapter does not implement the cadence, Red Cell harness, sandbox
  runner, TimeEcon integration, or 317-form adapter.
- It does not authorize profiling, coercion, surveillance, deception,
  blackmail, harassment, sabotage, or external security testing.
- It does not make religious, political, evolutionary, psychological, or
  biological truth claims.
- It does not establish that drama, fear, or competition improves reasoning.
- It does not turn a persona, debate, rank, or local checker into authority.
- `AuthorityEffect: None`.
