# [TFQ-2634] Lemma 3.4, oscillator and Coulomb examples: imported results

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `OPEN`
> **DAG node**: `CAW-QUANTIZATION-AND-COULOMB`
> **Parent record**: `TFQ-2622`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

Open: check whether Lemma 3.4 (periodic-branch quantization) alone yields the oscillator spectrum hbar omega (k + N/2) and the hydrogen spectrum. In the source the oscillator eigenfunctions come from the Taylor expansion of Feynman's Gaussian kernel and the hydrogen case from the Duru-Kleinert time reparametrization with Kustaanheimo-Stiefel quaternion coordinates; both are imported exact results for quadratic actions. A planning review found that the rule of Lemma 3.4 as applied on p. 13 (omega = G/(hbar k)) with the fixed-energy relation E = -2 M omega^2 gives a level four times deeper than the hydrogen ground level at k = 1, and that p. 14 uses omega = G/(2 hbar k), a factor 2 apart; these findings are not yet rechecked here.

## Evidence

Read against Lemma 3.4 and Examples 3.9-3.10 on 2026-11-11; no check run.

Lean:

- none

Exact checks:

- none

## Limits

Imported structure: Feynman Gaussian kernel expansion; Duru-Kleinert transformation.

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
