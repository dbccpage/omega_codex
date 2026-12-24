# [TFQ-2632] Example 4.1: a classical local account of the EPR correlation fails

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `REFUTED`
> **DAG node**: `CAW-BELL-SPINOR-DETECTOR`
> **Parent record**: `TFQ-2622`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

The source states that the classical correlation of two spinning particles is exactly -n1.n2 when Bell's binary detectors are replaced by a classical spinor detector pair. Any model whose two local readouts are numbers in [-1, 1] determined by the local setting and a shared variable with a nonnegative distribution has |CHSH| <= 2, while -n1.n2 reaches 2 sqrt 2 at the standard settings. The detector of eq. (4.31) returns a spinor, not a number, and the source's correlation (4.27) is the inner product of the two readouts, which is not an average of products of local outcomes; so it does not give a local model of the +-1 records the experiments report.

## Evidence

Existing kernel-checked theorems in CHSHNormAdmission.lean (deterministic_local_bound, positive_mixture_bound, l2_attainment); read against eqs. (4.26)-(4.31) on 2026-11-11.

Lean:

- `fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean::CHSHNormAdmission.deterministic_local_bound`
- `fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean::CHSHNormAdmission.positive_mixture_bound`
- `fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean::CHSHNormAdmission.l2_attainment`

Exact checks:

- none

## Limits

The bound and the 2 sqrt 2 witness are proved in Lean (existing module); the reading of eqs. (4.26)-(4.31) as a vector-valued readout is prose.

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
