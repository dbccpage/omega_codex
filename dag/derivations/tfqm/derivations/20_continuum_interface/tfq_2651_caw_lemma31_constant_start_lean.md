# [TFQ-2651] In Lean: the constant-start wave is a counterexample to Lemma 3.1 as printed

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `PROVED_LEAN`
> **DAG node**: `CAW-LEMMA31-CONSTANT-START-LEAN`
> **Parent record**: `TFQ-2625`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

In any commutative ring with derivations Dt, Dx, with u = 1 + c x t^2, u*ui = 1, m*mi = 1, c and lambda constant, Dt t = 1, Dx t = 0, Dt x = 0, Dx x = 1, 2 m c = 3 lambda and 2 V = -2 lambda x^3 - 9 lambda^2 t^2 x^4 mi: (a) phi = lambda t x^3 and the amplitude ui satisfy the classical Hamilton-Jacobi and continuity equations; (b) with I*I = -1, h*hi = 1, Dx I = Dx hi = 0 and the phase laws for E, the doubled Schrodinger residual is S[ui E] = 2 h^2 mi c^2 t^4 ui^3 E; (c) it is not zero whenever 48 c^2 is not zero and E is invertible. This is the second counterexample of CAW-LEMMA-3-1-AS-STATED, kernel-checked. The value 18/125 at x = t = m = hbar = lambda = 1 (undoubled) follows from (b) by arithmetic and is not stated in Lean.

## Evidence

lean4/ClassicalActionCounterexamples.lean compiled with Lean 4.35.0 (Lean core only); cs_classical_equations, cs_residual and cs_residual_ne_zero report only propext, Classical.choice and Quot.sound. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json.

Lean:

- `lean4/ClassicalActionCounterexamples.lean::ClassicalActionCounterexamples.cs_classical_equations`
- `lean4/ClassicalActionCounterexamples.lean::ClassicalActionCounterexamples.cs_residual`
- `lean4/ClassicalActionCounterexamples.lean::ClassicalActionCounterexamples.cs_residual_ne_zero`

Rust:

- none

Files:

- `lean4/ClassicalActionCounterexamples.lean` (theorems `cs_classical_equations`, `cs_residual`, `cs_residual_ne_zero`)
- replay receipt `dag/derivations/evidence/lean_receipts/least_action_lean_replay.json`

## Limits

G-MODEL2 (open, layer CS): ui and E are ring elements with supplied laws standing for 1/(1 + c x t^2) and exp(i lambda t x^3/hbar); the region 1 + c x t^2 > 0 and the initial data a(x,0) = 1, phi(x,0) = 0 are not expressed in an abstract derivation ring. Over a ring where 48 c^2 is zero the nonzero statement can fail; over a Q-algebra it is the same as c^2 not zero, and over a field of characteristic 0 the same as c not zero. Ledger: dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json.

The parent record, with the source and what each continuum step costs, is [tfq_2625_caw_lemma_3_1_as_stated.md](tfq_2625_caw_lemma_3_1_as_stated.md).
