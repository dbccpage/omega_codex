# [TFQ-2641] Action equals variety is a posited principle

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `IMPORTED_ASSUMPTION`
> **DAG node**: `VAR-ACTION-EQUALS-VARIETY`
> **Parent record**: `TFQ-2639`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

Barbour and Smolin posit that the action of the system is its variety and that the state is one at which V is, at least locally, maximal at fixed N (abstract; Sec. 3). On a finite set of states a maximum always exists, so the principle needs no derivative, no stationarity condition and no limit; what it needs is the choice of V. The paper gives several inequivalent varieties (eqs. 1, 5, 6, 7) and no rule that selects one. In this repository the action is also supplied: the finite path sums TFQ-0239, TFQ-0242, TFQ-0243 take a declared discrete Lagrangian as input, and the finite cost Phi_1 is a minimum of a convex function, not a stationary point. Neither system derives the action from its primitives.

## Evidence

Quoted principle of the source; the comparison with TFQ-0239, TFQ-0242, TFQ-0243 is Derived here from those source records.

Lean:

- none

Exact checks:

- none

## Limits

The choice of variety is an input. A derivation would have to fix D_ij (or K_ij) from declared primitives and show that the resulting extremum is unique up to the symmetry of the problem; neither the source nor this repository does this.

The full record of the source, with what is finite, what is shown and what each continuum step costs, is in [tfq_2639_variety_barbour_smolin_1992.md](tfq_2639_variety_barbour_smolin_1992.md).
