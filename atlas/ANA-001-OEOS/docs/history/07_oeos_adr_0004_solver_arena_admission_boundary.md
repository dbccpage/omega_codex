# ADR 0004: Solver Arena Admission Boundary

| Field | Value |
| --- | --- |
| Status | Accepted architecture decision |
| Date | 2026-09-08 |
| AuthorityEffect | None |
| Program | `OE-OEOS-001` |

## Context

Routing a task among solvers, models, agents, skills, memories, and topologies
requires comparative evidence. Unverified self-improvement or an LLM judge
cannot establish success, safety, replayability, or eligibility.

## Decision

AG Arena remains the evaluation and routing-policy proposal context. OEOS may
dispatch an isolated trial and link its receipt, but does not own the scorer or
admit the result. A competitor binds solver IDs, host executor, provider and
model deployment, topology, skill set, memory snapshot, anti-skill profile,
budget, and exact implementation digests.

The initial code and pull-request corpus is frozen and split by issue family
and source lineage. Holdout cases are excluded from all memory and training
projections. Trials use temporary archived source snapshots, never Git
worktrees. Development trials use deterministic fixtures or cassettes; live
provider trials require explicit authorization.

Independent tests and mutation-sensitive gates score success, false success,
unresolved and refusal rate, replay determinism, cost, latency, tokens, skill
fidelity, anti-skill hits, and human intervention. An LLM may propose a route,
summary, skill, anti-skill, or policy, but may not judge its own success or
activate any candidate.

A human admission binds one exact proposal digest, repository and task-family
scope, ordered fallback list, and 30-day expiry. At least 30 lineage-disjoint
holdout cases per admitted family, zero critical authority violations and
false successes, complete deterministic replay, and the program's explicit
performance thresholds are mandatory. No eligible, healthy, admitted route
within budget yields `NO_HEALTHY_ADMITTED_ROUTE`.

## Consequences

- Arena policy may reorder eligible routes but cannot make an ineligible route
  eligible.
- Independently verified failure clusters can produce anti-skill candidates;
  repeatable successful routines can enter the existing OEWAS skill-candidate
  compiler. Both paths require exact human admission.
- Routing rolls out independently as `STATIC`, `OBSERVE`, then `ADMITTED`.
- Rollback restores a previous unexpired admitted digest; canonical receipts
  are retained.

## Rejected Alternatives

- Creating a second evaluator outside AG Arena.
- Live online policy updates.
- Training on held-out cases or their memory projections.
- Autonomous skill, anti-skill, or routing-policy promotion.
