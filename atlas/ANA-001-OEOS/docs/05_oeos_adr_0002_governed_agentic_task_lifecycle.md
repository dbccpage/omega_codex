# ADR 0002: Governed Agentic Task Lifecycle

| Field | Value |
| --- | --- |
| Status | Accepted architecture decision |
| Date | 2026-09-08 |
| AuthorityEffect | None |
| Program | `OE-OEOS-001` |

## Context

IDE, MCP, CLI, Codex, and Claude entrypoints can currently execute without one
outer lifecycle that binds the repository revision, capability evidence,
selected route, invoked skills, anti-skill checks, inner receipts, and an
independent verifier result. Native host activity is not evidence merely
because it may have occurred.

## Decision

OEOS owns one local-first governed task lifecycle and is the only canonical
host gateway for attestable agentic runs. The closed task-state contract is
`SUBMITTED`, `QUEUED`, `PREFLIGHT`, `RUNNING`, `NEEDS_INPUT`, `VERIFYING`,
`COMPLETED`, `REFUSED`, `FAILED`, `CANCELLED`, with recoverable
`STATUS_UNKNOWN`.

Before dispatch, OEOS binds an exact task envelope, capability snapshot, route
plan, repository and HEAD snapshot, requested skills, action limits, budgets,
memory snapshot, anti-skill profile, and policy digest. It emits hash-chained
lifecycle events and distinct skill-use evidence for `SELECTED`,
`CONTEXT_BOUND`, `INVOKED`, and `OUTPUT_USED`. No stage implies a later stage.

OEOS reuses the existing OEWAS plan and executor abstractions for the outer
execution DAG. Woland, Symbol Game, providers, and domain solvers retain their
inner DAGs, semantic traces, and receipts. The sealed outer receipt links those
artifacts by exact digest and records independent verification; it does not
reinterpret or promote their evidence.

`HostExecutorId`, `ProviderId`, and `ModelDeploymentId` remain distinct closed
identities. Runtime catalog registration, reachability, health, and
authorization are separate capability facets. A missing observation is
unknown, never healthy or authorized.

## Consequences

- CLI and the loopback OEOS API are the canonical submission surfaces.
- MCP and VS Code integrations are thin clients with no admission policy.
- Native sessions lacking an OEOS task ID are `UNOBSERVED` and excluded from
  governed receipts and learning.
- A worker may perform a mutating task only while holding the single-writer
  checkout lease. OEOS never auto-stashes, cleans, resets, or creates a Git
  worktree.
- All receipts retain `AuthorityEffect: None`; task completion grants no inward
  mathematical, evidentiary, licensing, policy, or Engine authority.

## Rejected Alternatives

- A parallel `omega_engine_harness` bounded context, because it would duplicate
  lifecycle and policy ownership.
- Inferring skill invocation from route selection or instruction inclusion.
- Treating provider health, configuration, reachability, and authorization as
  one boolean.
- Preserving the Operations FastAPI control plane as a second facade after OEOS
  becomes canonical.
