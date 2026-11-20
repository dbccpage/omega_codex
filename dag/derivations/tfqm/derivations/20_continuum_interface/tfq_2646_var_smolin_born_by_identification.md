# [TFQ-2646] Smolin 2015: the Born rule holds by the identification rho = |Psi|^2

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `IMPORTED_ASSUMPTION`
> **DAG node**: `VAR-SMOLIN-BORN-BY-IDENTIFICATION`
> **Parent record**: `TFQ-2643`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

The ensemble density rho is identified as the probability density of configurations in the limit N -> infinity (eq. 22) and the wave is defined as Psi = sqrt(rho) exp(iS/hbar) (eq. 53), so |Psi|^2 = rho holds by construction; the Born rule is not derived. The convergence of a single subsystem's density to rho (eq. 55) is stated as not shown.

## Evidence

Read from the source; the reading that the Born rule is built into the definition of Psi is Derived here.

Lean:

- none

Exact checks:

- none

## Limits

Imported by the source. In the classical-action paper the rule is a postulate (CAW-BORN-RULE-RETAINED), and in this repository the route to the Born form is conditional (FQ-GAP-BORN-UNIQUENESS-GLEASON). In all three the Born weights are an input, not an output of the primitives.

The full record of the source, with what is finite, what is shown and what each continuum step costs, is in [tfq_2643_variety_smolin_2015.md](tfq_2643_variety_smolin_2015.md).
