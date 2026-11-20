# [TFQ-2629] Lemma 3.1 does not extend to quaternion actions of varying direction

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `REFUTED`
> **DAG node**: `CAW-QUATERNION-ACTION-CHAIN-RULE`
> **Parent record**: `TFQ-2623`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

The source states that eq. (3.2) holds for quaternion actions. For the pure quaternion path A(s) = (pi/2)(cos s i + sin s j), exp(A(s)) = cos s i + sin s j, whose derivative -sin s i + cos s j differs from A'(s) exp(A(s)) = -(pi/2) k and from exp(A(s)) A'(s) = (pi/2) k. The exponential chain rule used in the proof holds only when the action commutes with its derivatives, for example a fixed rotation direction, which is the case used in Section 4(b).

## Evidence

Exact SymPy: quaternion_exp_closed_form and quaternion_chain_rule_fails.

Lean:

- none

Exact checks:

- `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

## Limits

Witness in SymPy only; the Pauli and Dirac derivations with fixed direction are not checked here (see CAW-RELATIVISTIC-EXTENSIONS).

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
