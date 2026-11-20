# VAR-SMOLIN-LARGE-N-ADMISSIONS

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `OPEN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The passage from the finite variety of eq. 9 to the Fisher term of eq. 31 uses these admissions, each named so that it can be paid or refused: (S1) configurations in R^d, not a finite set; (S2) sums over the N systems become integrals against a density rho as N -\> infinity (eq. 22); (S3) rho exists and is smooth enough for a second-order Taylor expansion on the scale a (eq. 28); (S4) the short-distance cutoff a(z) = (N rho(z))^(-1/d) from nearest-neighbour spacing (eqs. 24-25); (S5) N -\> infinity with r' = N^(1/d) R held fixed (eq. 26); (S6) total derivatives and O(N^(-2/d)) terms dropped (eqs. 30-31); (S7) adjustable normalisations Z, Z_V, Z_KE, Z_0 (eqs. 23, 29, 38, 47); (S8) the constant A and hbar inserted so that the prefactor is hbar^2/8m (eqs. 10, 16); (S9) the phase bridge, in four parts: (S9a) a continuous phase w(x) interpolating the N phases w_k (eq. 33); (S9b) S is defined only modulo 2 pi hbar (eq. 16), so a branch of S = -i hbar log w must be chosen on each region where S is used; (S9c) U(1) winding: around every closed loop the phase changes by an integer multiple of 2 pi hbar, and that integrality is the Takabayashi-Wallstrom condition the source notes in Sec. 2.1, which the hydrodynamic equations alone do not impose; (S9d) the momentum p = grad S (eq. 13) needs S differentiable, which fails where rho = 0, so those points are excluded from the region and the exclusion must be stated; (S10) the density of one subsystem converges to the ensemble density, which the paper says "has not been shown" (eq. 55). No error bound is given for any step.

## Grade

Evidence grade **E0** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 0
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite at least one in-repo file that bears on the statement

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Eqs. 31-32 state an asymptotic rate (corrections of order N^(-2/d)) but no certified finite-N bound with constants and conditions. The quantity to certify is not the raw variety against the Fisher term: by eq. 30 the raw variety is a constant 1/R^2 term minus the Fisher term plus corrections, and the Fisher term enters with a positive sign only in the potential energy U_V = -(hbar^2/8m) V (eqs. 10, 31) after the constant is removed. A certificate would bound, for each N, |-(hbar^2/8m) (Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2 / rho| with every ingredient declared: the normalization Z_V(N) (eq. 29), the subtracted constant C_R, the map from configurations to rho (S4), the cutoff scaling r' (S5), and the boundary and support hypotheses under which total derivatives are dropped (S6). Without such a bound the continuum claim terminalizes at the QM-001-C11 fence as OracleNeeded(Convergence). First target: d = 1, a declared family of rational configurations, where V_N is an exact fraction. Revised 2026-11-11 after review: an earlier version compared V_N with the Fisher term directly.

## Source status

Listed 2026-11-11 from the full text of 1506.02938 v1; no step has been checked here.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md`

- file: [dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md)
- sha256 (`lf-normalised`): `85dada81aab295fc6f2a846a96a54ad607ac4748dd2dc3fcd9fdafa8013ce723`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2645_var_smolin_large_n_admissions.md`

- file: [dag/derivations/20_continuum_interface/tfq_2645_var_smolin_large_n_admissions.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2645_var_smolin_large_n_admissions.md)
- sha256 (`lf-normalised`): `1081d595843d3d390cd3deaa0e0355eb8c980176e9c526266464a85bb5c3dc1a`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2645
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:1506.02938`

## Routes

Incoming (1):

- `VAR-R-SMOLIN-LARGE-N-ADMISSIONS` `GAP_NO_DERIVATION`: [VAR-SMOLIN-2015-SOURCE](VAR-SMOLIN-2015-SOURCE.md) (SOURCE_RECORD)

Outgoing (2):

- `VAR-R-LEAST-ACTION-ADMISSION-LEDGER` `GAP_NO_DERIVATION`: [VAR-LEAST-ACTION-ADMISSION-LEDGER](VAR-LEAST-ACTION-ADMISSION-LEDGER.md) (OPEN)
- `VAR-R-SMOLIN-FINITE-N-DEPARTURES` `GAP_NO_DERIVATION`: [VAR-SMOLIN-FINITE-N-DEPARTURES](VAR-SMOLIN-FINITE-N-DEPARTURES.md) (OPEN)
