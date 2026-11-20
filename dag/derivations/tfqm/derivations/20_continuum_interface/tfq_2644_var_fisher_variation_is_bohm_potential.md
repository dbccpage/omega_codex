# [TFQ-2644] The variation of the variety term is the quantum potential, the term the classical-action wave drops

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `COMPUTATIONALLY_CHECKED`
> **DAG node**: `VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL`
> **Parent record**: `TFQ-2643`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

In one, two and three dimensions: (1) the Euler-Lagrange derivative with respect to rho of (hbar^2/8m) (grad rho)^2 / rho is Q = -(hbar^2/2m) Lap sqrt(rho) / sqrt(rho), so the coefficients 1/8 of Smolin eq. 31 and 1/2 of eq. 52 agree; (2) with a = sqrt(rho), the Schrodinger residual of a exp(iS/hbar), divided by the phase, is -a times the Hamilton-Jacobi residual with Q added plus (i hbar / 2a) times the continuity residual, so the wave is exact when both equations hold with Q; (3) without Q the residual is -Q a. Item (3) is the same term as CAW-SCHRODINGER-RESIDUAL-IDENTITY: the classical-action construction of Lohmiller and Slotine omits exactly the term that the large-N variety supplies. The two papers meet at one identity: one sets Q to zero by assuming Lap sqrt(rho) = 0, the other produces Q from a limit of a finite sum.

## Evidence

Exact SymPy for arbitrary functions rho, a, S, V of (x, t) in d = 1, 2, 3; imports no repository code.

Lean:

- none

Exact checks:

- `dag/derivations/20_continuum_interface/checks/var-fisher-variation-is-bohm-potential.py`

Rust:

- `code/rust/src/variety_fisher/tests/fisher_q_identities.rs::euler_lagrange_of_fisher_term_is_q_in_one_two_three_dimensions`
- `code/rust/src/variety_fisher/tests/fisher_q_identities.rs::residual_splits_into_hamilton_jacobi_with_q_and_continuity`
- `code/rust/src/variety_fisher/tests/fisher_q_identities.rs::without_q_the_real_part_is_minus_q_a`
- `code/rust/src/variety_fisher/tests/fisher_q_identities.rs::controls_fail`

## Limits

Checks the continuum identities only; it says nothing about whether the finite variety of eq. 9 tends to the Fisher term. That limit is VAR-SMOLIN-LARGE-N-ADMISSIONS. The items are in Lean in part, in a ring with derivations where rho = a*a has an inverse (so rho has no zeros), with the Euler-Lagrange expression written out by hand: item (1) as the ring identity fisherEL = -4 k Lap(a) ai in one, two and three dimensions (VAR-FISHER-EL-IS-Q-LEAN; the agreement of the coefficients 1/8 and 1/2 is arithmetic outside Lean); item (2) only as the implication that the wave is exact when both equations hold with Q, and item (3) as the residual -2 fisherEL (a E) under the classical equations, both in one and three dimensions only (VAR-WAVE-EXACT-WITH-Q-LEAN). A Rust test file (code/rust/src/variety_fisher/tests/fisher_q_identities.rs) checks items (1) to (3) exactly, as polynomial identities, on 216 listed polynomial instances in one, two and three dimensions (plus stationary ones), with controls that must fail; these are instances, not a proof for all functions, and the expected sides are written from the same formulas as the SymPy check, so the Rust test is a second implementation, not an independent derivation.

The full record of the source, with what is finite, what is shown and what each continuum step costs, is in [tfq_2643_variety_smolin_2015.md](tfq_2643_variety_smolin_2015.md).
