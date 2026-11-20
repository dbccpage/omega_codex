# [TFQ-2658] The price list of the variety mechanization: what is admitted, at which layer, and what is paid

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `OPEN`
> **DAG node**: `VAR-LEAST-ACTION-ADMISSION-LEDGER`
> **Parent record**: `TFQ-2645`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

The steps that the Lean and Rust packages for Barbour and Smolin 1992 and Smolin 2015 do not prove are rows in four ledgers, with a CODA layer (null when the step stays finite; CS for a continuum step stated symbolically; CS_Q for a continuum step that would carry the quantum reading) and a mark. Layer CS, open: F-EL (the hand-written Euler-Lagrange expression is the functional derivative of the integral, boundary terms dropped), F-RING (sqrt rho, 1/rho and the phase are ring elements with supplied laws, so rho has no zeros), S-RSCALE (R = r'/N with a declared r'), S-FAMILIES (the two configuration families are declared here, not by the source), S-BOUNDARY (the Fisher integral is taken between the end points of the support), S-EQ30 (V_N/A compared with the eq. 30 bracket as printed, an observation on the raw variety), S-ASYM (the limit (V/A)/N -> 2 pi^2/3). Layer CS, paid by a hand proof only: S-INT (the Fisher integral of the declared density is 7/96). Layer CS_Q, OracleNeeded(Convergence): S-GAP (no bound, for any N, on the renormalised gap |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho| with Z_V(N), C_R, the map to rho, the cutoff scaling and the boundary hypotheses declared) and S-QP-IDENT (that the finite N = 3 variety is Bohm's quantum potential). Finite and open: B-FIN (indiscernible at every radius iff at radius N - 1), B-N5, B-N6-COUNT, B-N6-MAXV and VARIETY-SUM (not proved in Lean), S-EQ7, S-THETA, S-A, S-EQ4-EQ9 and S-EQ56 (points the source leaves undecided). Finite and paid by exact computation: B-N7, the readings S-K-K1, S-K-K2, S-K-K3 and S-CUT-C0, S-CUT-C1, S-CUT-INF, S-D1 and S-COINCIDENT. No row has layer Q. Two further limits are stated on the nodes, not as ledger rows: the two-dimensional wave theorem is not written (VAR-WAVE-EXACT-WITH-Q-LEAN), and reading -4 k Lap(a) ai as Q needs 1/2 in the ring (VAR-FISHER-EL-IS-Q-LEAN).

## Evidence

Ledger rows, not a derivation: dag/derivations/evidence/least_action/variety_fisher/admissions.json, dag/derivations/evidence/least_action/variety_graph_lean/admissions.json, dag/derivations/evidence/least_action/variety_graph_engine/admissions.json, dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json.

Lean:

- none

Rust:

- none

Files:

- `dag/derivations/evidence/least_action/variety_fisher/admissions.json`
- `dag/derivations/evidence/least_action/variety_graph_lean/admissions.json`
- `dag/derivations/evidence/least_action/variety_graph_engine/admissions.json`
- `dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json`

## Limits

Open by construction: this node lists what remains to be paid. The first continuum price is S-GAP: a bound, for each finite N and a declared family, on |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho|, with the normalisation Z_V(N) (eq. 29), the subtracted constant C_R, the map from the configurations to rho, the cutoff scaling r' and the boundary and support hypotheses all declared (VAR-SMOLIN-LARGE-N-ADMISSIONS). The raw comparison does not do: by eq. 30 the raw variety is a constant 1/R^2 term minus the Fisher term plus corrections, and on the families computed so far, with A independent of N, V_N/A grows with N and no tabulated series approaches the eq. 30 bracket (VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST; S-A, S-EQ30).

The parent record, with the source and what each continuum step costs, is [tfq_2645_var_smolin_large_n_admissions.md](tfq_2645_var_smolin_large_n_admissions.md).
