# [TFQ-2650] In Lean: the Gaussian at rest is a counterexample to Lemma 3.1 as printed

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `PROVED_LEAN`
> **DAG node**: `CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN`
> **Parent record**: `TFQ-2625`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

In any commutative ring with derivations Dt, Dx, let G stand for exp(-x^2/4 sigma^2) through the law 2 Dx G = -(x si si) G, with sigma*si = 1, Dx si = 0, Dx x = 1 and Dt G = 0. Then (a) with phi = 0 and V = 0 the classical Hamilton-Jacobi and continuity residuals vanish for the amplitude G; (b) the doubled Schrodinger residual satisfies 4 S[G] = h^2 mi si^4 (x^2 - 2 sigma^2) G; (c) S[G] is not zero whenever 2 is not zero and h, m, sigma and G are invertible (h*hi = 1, m*mi = 1, G*Gi = 1). This is the first counterexample of CAW-LEMMA-3-1-AS-STATED, kernel-checked: both classical equations hold and the wave is not exact.

## Evidence

lean4/ClassicalActionCounterexamples.lean compiled with Lean 4.35.0 (Lean core only); gaussian_classical_equations, gaussian_residual and gaussian_residual_ne_zero report only propext, Classical.choice and Quot.sound. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json.

Lean:

- `lean4/ClassicalActionCounterexamples.lean::ClassicalActionCounterexamples.gaussian_classical_equations`
- `lean4/ClassicalActionCounterexamples.lean::ClassicalActionCounterexamples.gaussian_residual`
- `lean4/ClassicalActionCounterexamples.lean::ClassicalActionCounterexamples.gaussian_residual_ne_zero`

Rust:

- none

Files:

- `lean4/ClassicalActionCounterexamples.lean` (theorems `gaussian_classical_equations`, `gaussian_residual`, `gaussian_residual_ne_zero`)
- replay receipt `dag/derivations/evidence/lean_receipts/least_action_lean_replay.json`

## Limits

G-MODEL (open, layer CS): G is a ring element with the supplied derivative law; that a differential ring realizes exp(-x^2/4 sigma^2) with that law is admitted. A finite model satisfying every hypothesis is recorded in dag/derivations/overclaim/reviews/2026-11-11_least-action-mechanization.md (F_3[x]/(x^3), Dx = d/dx, Dt = 0, sigma = si = h = m = 1, G = 1 + 2x^2), so the hypotheses are consistent. The verdict concerns Lemma 3.1 as printed; Theorem 3.2 is not decided (CAW-KERNEL-RESTRICTED-CLAIM). Ledger: dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json.

The parent record, with the source and what each continuum step costs, is [tfq_2625_caw_lemma_3_1_as_stated.md](tfq_2625_caw_lemma_3_1_as_stated.md).
