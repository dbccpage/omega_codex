# J001 - Implement the set-theoretic spine as one rooted module

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A013](A013_fable_frontier_transport.md), [E003](E003_projection_fiber_primitive_difference.md), [E004](E004_split_retraction.md), [E005](E005_fiber_quotient_equivalence.md), [E006](E006_induced_idempotent.md), [E007](E007_ambient_dynamics.md), [E008](E008_projection_escape_residual.md), [E011](E011_fiber_dynamics_congruence.md), [E012](E012_unique_descended_dynamics.md), [E014](E014_descent_agreement.md), [E021](E021_projection_nonconflation.md)
- **Authority effect:** `None`

## Target statement

Create and cold-build the minimal endpoint module with theorem statement hashes.

## Invariant

One canonical Lean module exposes fiberPD, split-presentation quotient equivalence, escape,
congruence, factorization, and the nonconflation matrix.

## Boundary

The module imports only set-theoretic PrimitiveDifference machinery and no graph, algebra,
norm, or quantum package.

## Witness

All four Bool×Bool fixtures elaborate and replay in the module.

## Falsifier

An accidental import of a stronger branch or deletion of a load-bearing hypothesis fails an
import and mutation audit.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J001_set_theoretic_spine.lean`

- lean4/shared_kernel/primitive_difference.lean

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

This module is the mandatory result; optional branches cannot be used to prove it by
circular import.
