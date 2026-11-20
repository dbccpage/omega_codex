# [TFQ-2647] Smolin 2015: finite-N departures from quantum mechanics

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `OPEN`
> **DAG node**: `VAR-SMOLIN-FINITE-N-DEPARTURES`
> **Parent record**: `TFQ-2643`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

The source states that for N = 1 the dynamics is classical, for N = 2 there is no quantum potential because it is a three-body interaction, and from N = 3 the quantum potential enters; the leading correction is of order N^(-2/d) (eq. 32), giving nonlinear Schrodinger and Hamilton-Jacobi equations (eqs. 57-59) with an energy shift estimated in eqs. 61-62 that depends on a free parameter. These are the testable finite-N claims of the source.

## Evidence

Stated 2026-11-11 from the source; the index convention is read from eqs. 6 and 12 and the ambiguity of eqs. 8-9 is recorded; the PDF extraction garbles the exponents of eqs. 57-62, which must be read from the published version before any check.

Lean:

- none

Exact checks:

- none

## Limits

Open as a claim about dynamics; its finite part is decidable. Eq. 6 defines the view of i from k for k != i, and eq. 12 writes the triple interaction as a sum over distinct indices; eqs. 8-9 do not say whether the inner index k may equal i or j. Under the eq. 12 reading (k distinct from i and j) the inner sum is empty for N = 2, so V = 0 and the N = 2 sentence holds; under a reading that lets k equal i or j it need not. Eq. 56 writes the N = 3 case explicitly. Both cases are finite: with rational positions V is an exact fraction, so N = 2 and N = 3 should be exact regression fixtures under each reading, with the eq. 56 configurations as the N = 3 fixture. Revised 2026-11-11 after review: an earlier version said the check was blocked on a missing convention.

The full record of the source, with what is finite, what is shown and what each continuum step costs, is in [tfq_2643_variety_smolin_2015.md](tfq_2643_variety_smolin_2015.md).
