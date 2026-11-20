# [TFQ-2649] In Lean: with the quantum potential put back, the classical-action wave is exact

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `PROVED_LEAN`
> **DAG node**: `VAR-WAVE-EXACT-WITH-Q-LEAN`
> **Parent record**: `TFQ-2644`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

In the same ring setting, with I*I = -1, h*hi = 1, Dx I = Dx hi = 0, the phase laws Dt E = I hi (Dt phi) E and Dx E = I hi (Dx phi) E, a*ai = 1, Dx k = 0 and 8 k = h^2 mi: (1) if the doubled Hamilton-Jacobi residual with Q added vanishes (H + 2 fisherEL = 0) and the continuity residual vanishes, the doubled Schrodinger residual of a*E is zero; (2) if instead the classical equations hold (H = 0 and C = 0), the doubled Schrodinger residual of a*E equals -2 fisherEL (a*E), read as -2 Q a E through VAR-FISHER-EL-IS-Q-LEAN. Both are proved in one dimension and in three dimensions (constant isotropic mass). So the wave sqrt(rho) exp(i phi/hbar) is exact when Q is put back into Hamilton-Jacobi, and without it the defect is exactly -2 fisherEL (a E), the hand-written Euler-Lagrange expression of the Fisher term, the term CAW-SCHRODINGER-RESIDUAL-IDENTITY shows the classical-action construction drops.

## Evidence

lean4/VarietyFisher.lean compiled with Lean 4.35.0 (Lean core only); wave_exact_with_q, wave_exact_with_q3, residual_is_minus_q and residual_is_minus_q3 report only propext, Classical.choice and Quot.sound. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json.

Lean:

- `lean4/VarietyFisher.lean::VarietyFisher.wave_exact_with_q`
- `lean4/VarietyFisher.lean::VarietyFisher.wave_exact_with_q3`
- `lean4/VarietyFisher.lean::VarietyFisher.residual_is_minus_q`
- `lean4/VarietyFisher.lean::VarietyFisher.residual_is_minus_q3`

Rust:

- none

Files:

- `lean4/VarietyFisher.lean` (theorems `wave_exact_with_q`, `wave_exact_with_q3`, `residual_is_minus_q`, `residual_is_minus_q3`)
- replay receipt `dag/derivations/evidence/lean_receipts/least_action_lean_replay.json`

## Limits

F-EL (open, layer CS): fisherEL is the Euler-Lagrange formula written out by hand; that it is the variation of the Fisher integral is admitted (VAR-FISHER-EL-IS-Q-LEAN). Proved as implications from the stated equations, not as hypothesis-free identities. Two dimensions is not stated (it would follow from the three-dimensional theorem with a zero derivation; not written). exp(i phi/hbar) enters only through its derivative law; rho has no zeros (F-RING). Ledger: dag/derivations/evidence/least_action/variety_fisher/admissions.json.

The parent record, with the source and what each continuum step costs, is [tfq_2644_var_fisher_variation_is_bohm_potential.md](tfq_2644_var_fisher_variation_is_bohm_potential.md).
