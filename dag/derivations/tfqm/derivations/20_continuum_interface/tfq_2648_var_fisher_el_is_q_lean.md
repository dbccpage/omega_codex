# [TFQ-2648] In Lean: the Euler-Lagrange expression of the Fisher term is the quantum potential

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `PROVED_LEAN`
> **DAG node**: `VAR-FISHER-EL-IS-Q-LEAN`
> **Parent record**: `TFQ-2644`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

In any commutative ring with derivations (Lean core only, the setting of fm/lean/Math/Analysis/ClassicalActionWave.lean), let rho = a*a with a*ai = 1 (so rhoi = ai*ai is 1/rho) and let k be a constant (D k = 0 for each derivation D). The Euler-Lagrange expression of the Fisher density k (D rho)^2 / rho, written fisherEL D k rho rhoi = -(k (D rho)^2 rhoi^2) - D(2 k (D rho) rhoi) and summed over the derivations in two and three dimensions, equals -4 k Lap(a) ai, where Lap(a) is D D a, Dx Dx a + Dy Dy a, or Dx Dx a + Dy Dy a + Dz Dz a. With k = hbar^2/8m (Smolin eq. 31) the right side reads -(hbar^2/2m) Lap(sqrt rho)/sqrt rho, Bohm's Q of eq. 52; that reading (4 * 1/8 = 1/2) is arithmetic over the reals and is not stated in Lean, where 2 need not be invertible and Q is not defined.

## Evidence

lean4/VarietyFisher.lean compiled with Lean 4.35.0 (Lean core only); fisher_variation_is_bohm_potential, fisher_el_eq_q, fisher_el_eq_q2 and fisher_el_eq_q3 report only propext, Classical.choice and Quot.sound. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json. Six false variants are rejected (dag/derivations/evidence/least_action/variety_fisher/mutations).

Lean:

- `lean4/VarietyFisher.lean::VarietyFisher.fisher_variation_is_bohm_potential`
- `lean4/VarietyFisher.lean::VarietyFisher.fisher_el_eq_q`
- `lean4/VarietyFisher.lean::VarietyFisher.fisher_el_eq_q2`
- `lean4/VarietyFisher.lean::VarietyFisher.fisher_el_eq_q3`

Rust:

- none

Files:

- `lean4/VarietyFisher.lean` (theorems `fisher_variation_is_bohm_potential`, `fisher_el_eq_q`, `fisher_el_eq_q2`, `fisher_el_eq_q3`)
- replay receipt `dag/derivations/evidence/lean_receipts/least_action_lean_replay.json`
- mutants `dag/derivations/evidence/least_action/variety_fisher/mutations/m1.lean` to `m6.lean`

## Limits

F-EL (open, layer CS): fisherEL is the formula dL/drho - sum_c D_c(dL/d(D_c rho)) written out by hand; that it is the functional derivative of the integral, with boundary terms dropped, is admitted, not proved. The identification of -4 k Lap(a) ai with Q is not a Lean statement: fisher_el_eq_q, fisher_el_eq_q2, fisher_el_eq_q3 and fisher_variation_is_bohm_potential carry no hypothesis 8 k = h^2 mi, and Q needs 1/2 in the ring. F-RING (open, layer CS): sqrt(rho) and 1/rho are ring elements with supplied laws, and a*ai = 1 means rho has no zeros, so nodal states are not covered. Nothing here touches the passage from the finite variety of eq. 9 to eq. 31, which is VAR-SMOLIN-LARGE-N-ADMISSIONS. Ledger: dag/derivations/evidence/least_action/variety_fisher/admissions.json.

The parent record, with the source and what each continuum step costs, is [tfq_2644_var_fisher_variation_is_bohm_potential.md](tfq_2644_var_fisher_variation_is_bohm_potential.md).
