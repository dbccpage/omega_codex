# Deterministic intelligence miner V1

AuthorityEffect: None. Epic `EPIC-OE-V1RC-000`, Ticket 0.6.

`mine_intelligence` consumes a frozen finite tuple of observations and an
explicitly injected independent host replay port. It returns content-addressed
review candidates and typed residuals. It performs no provider calls, filesystem
writes, workflow execution, skill synchronization, registry admission, or rule
installation. Prompts 1–5 remain future authored initiatives.

## Input and host contract

`MiningObservationV1` retains exact candidate, carrier, and source-event bytes.
Its digest binds all three content digests, the candidate identifier, a closed
trigger, and explicit failure-class/pattern fields. The replay port must validate
the source event's custody, independently rerun the candidate's exact declared
host checker, verify the native exact cochain measurement certificate and LGGR
joint-kernel witness when applicable, and bind the returned evidence to the full
observation digest. Repeating a stored verdict is not replay.

The use case checks receipt-byte digests and exact candidate identifiers against
the existing `CandidateCheckV1` and strict JSON receipt parser. Every checker,
measurement, and joint-kernel receipt must bind `observation_ref`,
`candidate_content_sha256`, `carrier_context_sha256`, and `source_event_sha256`.
Checker receipts additionally contain `candidate_id`, `checker_id`, and
`verdict`. Missing, duplicate, contradictory, or substituted fields produce
`MINING_EVIDENCE_REFUSED` and no candidate for that observation.

For a skill, the measurement receipt records `status: MEASURED`, exact rational
`phi1` and `gamma2`, `backend`, and `certificate_verified: true`; these must agree
with the independently replayed `ObstructionMeasurementV1`. It retains
`certificate_hex` and its `certificate_sha256`. The joint-kernel receipt records
`status: CERTIFIED`, `witness_hex`, and `witness_sha256`; empty or mismatched
evidence cannot qualify. The miner checks custody and eligibility; the injected
trusted host adapter owns mathematical and joint-kernel verification. There is
no default passing adapter, and a missing replay port yields
`MINING_REPLAY_UNAVAILABLE`. No receipt flag alone independently certifies math.

For a refutation, the reproduced REJECTED checker receipt also binds `trigger`,
`failure_class`, and `target_pattern`. Prose labels, filenames, critic opinions,
and caller-supplied truthy flags never produce an antibody by themselves.

## Candidate routing

| Trigger | Required independently replayed evidence | Output |
| --- | --- | --- |
| `EXACT_REPAIR` | ACCEPTED exact checker, certified measured Phi1 = Gamma2 = 0, certified bound LGGR witness | `SKILL` candidate |
| `KOROVIEV_REFUTATION` or `FALSE_GREEN` | REJECTED exact checker with matching typed defect | `ANTIBODY` candidate |
| `STRUCTURAL_DEFECT` | REJECTED exact checker with matching typed defect in at least the declared threshold of distinct source events | `INVARIANT_RULE` candidate |

The recurrence threshold is a required exact integer at least two. It is review
policy, not a mathematical result. Identical source-event digests count once,
including when a row is repeated under another candidate identifier. Distinct
source events do not establish statistical or observer independence. Insufficient
recurrence remains `MINING_RECURRENCE_PENDING`.

Skill identities bind the exact candidate and carrier content. Antibody and rule
identities bind kind, failure class, and target pattern; run IDs, timestamps,
receipt identities, and sighting counts are excluded. Observations and evidence
digests remain attached separately. This preserves the existing immune-system
distinction between rule identity and observation identity. Every result remains
`CANDIDATE` with `AuthorityEffect: None`. Human review, executable positive and
negative fixtures, the immune admission contract, skill hygiene, and host parity
remain subsequent gates; this miner supplies no path around them.

## Local verification

`omega_engine_woland/tests/intelligence_mining/test_intelligence_miner.py` checks
deterministic batch order, source-event deduplication, recurrence eligibility,
exact threshold types, null/refusing hosts, and swapped/corrupt/missing receipt
and witness evidence. Its local exact JSON-value checker reruns its bounded
predicate. Synthetic cochain certificates and joint-kernel bytes test the port
and custody boundary only; they are explicitly not native mathematical evidence.

What it supports: deterministic, replay-gated harvesting of inert candidates
from declared finite evidence with explicit provenance and residuals.

What it does not support: automatic admission, general convergence, universal
human-to-cochain mapping, or mathematical verification from receipt flags alone.

The narrowest defensible claim: with an independently verifying bound host port,
this miner emits review candidates only when their exact eligibility conditions
and evidence custody checks pass.

## Native graph replay adapter

The declared [graph execution path](graph_tasks_v1.md) now binds this port to
`GraphIntelligenceReplayAdapter`. It authenticates candidate, task, source-event,
checker and native certificate bytes before independently rerunning graph
permissions, projection certificate verification and the declared LGGR D/Q maps.
Native critic counterexamples are reproduced before antibody harvesting. A skill
requires exact zero measurements and complete declared observer coverage.

Persisted replay requires an externally retained receipt digest and the exact
five-file Woland bundle, including both byte-identical tape copies. Every native subprocess is followed by a custody
recheck. Corrupted evidence, non-regular controls and unreadable inventories
refuse replay. Same-run mining uses immutable byte anchors; neither path infers
correctness from a stored verdict or mines an automatic admission.

The graph replay tests exercise real native certificates, observer maps and
corruption controls. The generic miner tests above retain their synthetic scope.
These checks support the declared finite graph slice only; live model performance
and learned guard admission remain separate evaluations.
