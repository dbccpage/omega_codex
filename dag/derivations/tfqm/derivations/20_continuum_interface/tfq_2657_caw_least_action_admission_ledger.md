# [TFQ-2657] The price list of the classical-action mechanization: what is admitted, at which layer, and what is paid

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `OPEN`
> **DAG node**: `CAW-LEAST-ACTION-ADMISSION-LEDGER`
> **Parent record**: `TFQ-2622`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

The steps that the new Lean and Rust packages for the classical-action construction of Lohmiller and Slotine do not prove are rows in two ledgers, with a CODA layer (null when the step stays finite; CS for a continuum step stated symbolically; CS_Q for a continuum step that would carry the quantum reading) and a mark. Layer CS, open: G-MODEL (a differential ring realizes exp(-x^2/4 sigma^2) with the supplied derivative law), G-MODEL2 (a differential ring realizes the constant-start data 1/(1 + c x t^2) and its phase factor exp(i lambda t x^3/hbar) through their derivative laws; the region 1 + c x t^2 > 0 and the initial data a(x,0) = 1, phi(x,0) = 0 are not expressed in the ring, as CAW-LEMMA31-CONSTANT-START-LEAN states), and E-PRES (each Rust case is realized by its intended function). Finite and open: E-NOTPORTED (15 of the 27 Python checks are not ported to Rust). No row is paid, and no row has layer CS_Q or Q.

## Evidence

Ledger rows, not a derivation: dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json, dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json.

Lean:

- none

Rust:

- none

Files:

- `dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json`
- `dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json`

## Limits

Open by construction: this node lists what remains to be paid. Paying G-MODEL, G-MODEL2 and E-PRES means exhibiting the realization (a differential ring of functions on a declared region with the stated laws), which is a continuum step at layer CS. The older open nodes of this construction (CAW-KERNEL-RESTRICTED-CLAIM, CAW-KERNEL-PROPAGATOR-EQUIVALENCE, CAW-RELATIVISTIC-EXTENSIONS, CAW-QUANTIZATION-AND-COULOMB) are not repriced here.

The parent record, with the source and what each continuum step costs, is [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
