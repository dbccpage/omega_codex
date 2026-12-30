# ADR 0001: OEOS Host Boundary and System Execution Waist

| Field | Value |
| --- | --- |
| Status | Accepted architecture decision |
| Date | 2026-08-14 |
| AuthorityEffect | None |
| Controlling baseline | `final_omega_engine_system_architecture_20260812.md` |

## Context

Earlier documents used `OE-OS` both for the machine host and for the complete
Omega Engine execution stack. That ambiguity reverses the dependency rule: a
host implementation can then appear to own mathematical objects, evaluator
decisions, licenses, or Engine transitions merely because it wires them.

## Decision

`OEOS` is the canonical name. `OE-OS` is retained only as a legacy spelling in
historical documents and compatibility surfaces.

OEOS is the outer host and distribution ring. It owns machine effects,
adapters, process and resource control, composition, executable entrypoints,
deployment, upgrade, and rollback. It implements ports declared by inward
layers. It is not the L1-L5 mathematical estate and is not a mathematical
kernel.

The eight-stage artifact waist belongs to the whole Omega Engine system. Its
mathematical, evidentiary, evaluator, licensing, and Engine stages retain their
existing inward ownership. OEOS may execute a requested host operation, store
exact bytes, and compose the implementations, but it cannot create:

- a mathematical fact or witness;
- an evidentiary promotion;
- an evaluator decision or terminal verdict;
- an `ActionLicense`;
- an Engine state transition.

A host capability and a kernel `ActionLicense` are distinct, closed types.
There is no parser, coercion, constructor, or conversion from one to the other.
They must NEVER share a common base class, interface, or trait that would allow
accidental widening or polymorphic substitution. A host capability permits an
enumerated machine operation within a resource scope. An `ActionLicense` is an
inward governance artifact authorizing one typed Engine transition. Possession
of either never implies possession of the other.

## Consequences

- Layer 1 host services belong to OEOS.
- Layers 2 through 7 in the architecture specification describe the whole execution
  waist and remain kernel, application, or governance responsibilities.
- Residual solver roles are an open research catalogue of domain-facing consumers
  of the waist, not OEOS components and not a closed basis or complete closure theorem.
- Process, sandbox, cryptographic, atomicity, telemetry, and replay statements
  are requirements until their exact implementation profiles are independently
  verified ("Verification status: not yet independently verified for profile P").
- Text is more precise than diagrams on ownership; text controls over diagrams.
- OEOS contracts remain `proposed`, `runtime_enforcement: false`, and
  `AuthorityEffect: none` until that verification exists.
- Residual algebra ownership is pending audit; if a separate generic owner is proven necessary,
  its only permitted name is `residual_algebra_theory` (retaining existing pure mathematics in
  `homology_theory` and `higher_operad`).

## Compatibility

The existing `omega_engine_operating_system/adapters/oeop` package is a
reference adapter and legacy consumer. This decision does not reinterpret its
digest domains, promote its receipts, or change its runtime behavior.
