# VAR-LEAST-ACTION-ADMISSION-LEDGER

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `OPEN`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The steps that the Lean and Rust packages for Barbour and Smolin 1992 and Smolin 2015 do not prove are rows in four ledgers, with a CODA layer (null when the step stays finite; CS for a continuum step stated symbolically; CS_Q for a continuum step that would carry the quantum reading) and a mark. Layer CS, open: F-EL (the hand-written Euler-Lagrange expression is the functional derivative of the integral, boundary terms dropped), F-RING (sqrt rho, 1/rho and the phase are ring elements with supplied laws, so rho has no zeros), S-RSCALE (R = r'/N with a declared r'), S-FAMILIES (the two configuration families are declared here, not by the source), S-BOUNDARY (the Fisher integral is taken between the end points of the support), S-EQ30 (V_N/A compared with the eq. 30 bracket as printed, an observation on the raw variety), S-ASYM (the limit (V/A)/N -\> 2 pi^2/3). Layer CS, paid by a hand proof only: S-INT (the Fisher integral of the declared density is 7/96). Layer CS_Q, OracleNeeded(Convergence): S-GAP (no bound, for any N, on the renormalised gap |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho| with Z_V(N), C_R, the map to rho, the cutoff scaling and the boundary hypotheses declared) and S-QP-IDENT (that the finite N = 3 variety is Bohm's quantum potential). Finite and open: B-FIN (indiscernible at every radius iff at radius N - 1), B-N5, B-N6-COUNT, B-N6-MAXV and VARIETY-SUM (not proved in Lean), S-EQ7, S-THETA, S-A, S-EQ4-EQ9 and S-EQ56 (points the source leaves undecided). Finite and paid by exact computation: B-N7, the readings S-K-K1, S-K-K2, S-K-K3 and S-CUT-C0, S-CUT-C1, S-CUT-INF, S-D1 and S-COINCIDENT. No row has layer Q. Two further limits are stated on the nodes, not as ledger rows: the two-dimensional wave theorem is not written (VAR-WAVE-EXACT-WITH-Q-LEAN), and reading -4 k Lap(a) ai as Q needs 1/2 in the ring (VAR-FISHER-EL-IS-Q-LEAN).

## Grade

Evidence grade **E1** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite a Lean, Rust or Python symbol that exists in an in-repo file

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Open by construction: this node lists what remains to be paid. The first continuum price is S-GAP: a bound, for each finite N and a declared family, on |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho|, with the normalisation Z_V(N) (eq. 29), the subtracted constant C_R, the map from the configurations to rho, the cutoff scaling r' and the boundary and support hypotheses all declared (VAR-SMOLIN-LARGE-N-ADMISSIONS). The raw comparison does not do: by eq. 30 the raw variety is a constant 1/R^2 term minus the Fisher term plus corrections, and on the families computed so far, with A independent of N, V_N/A grows with N and no tabulated series approaches the eq. 30 bracket (VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST; S-A, S-EQ30).

## Source status

Ledger rows, not a derivation: dag/derivations/evidence/least_action/variety_fisher/admissions.json, dag/derivations/evidence/least_action/variety_graph_lean/admissions.json, dag/derivations/evidence/least_action/variety_graph_engine/admissions.json, dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2658_var_least_action_admission_ledger.md`

- file: [dag/derivations/20_continuum_interface/tfq_2658_var_least_action_admission_ledger.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2658_var_least_action_admission_ledger.md)
- sha256 (`lf-normalised`): `d060bbc79c8a9e8dad42fc65a6a3d0b21ca7560dc27b2318785b31f055d3b60a`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2658
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/least_action/variety_fisher/admissions.json`

- file: [dag/derivations/evidence/least_action/variety_fisher/admissions.json](../../../../../../dag/derivations/evidence/least_action/variety_fisher/admissions.json)
- sha256 (`lf-normalised`): `f52ac164ce8717fcb4ea2ffdc58ade5801b4f715498e42482395195a160564e7`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json`

- file: [dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json](../../../../../../dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json)
- sha256 (`lf-normalised`): `869b48eeb72c4347ca9e6534d67c19596a7cc3a575a67286d4cbc503444a7b85`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/variety_graph_engine/admissions.json`

- file: [dag/derivations/evidence/least_action/variety_graph_engine/admissions.json](../../../../../../dag/derivations/evidence/least_action/variety_graph_engine/admissions.json)
- sha256 (`lf-normalised`): `8ec74acb7a96abbc65a5b98b6840da007ab2573a403ab7eabdf382f12e81743c`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/variety_graph_lean/admissions.json`

- file: [dag/derivations/evidence/least_action/variety_graph_lean/admissions.json](../../../../../../dag/derivations/evidence/least_action/variety_graph_lean/admissions.json)
- sha256 (`lf-normalised`): `1d9a6e25d14722c4b519202900c596c45a1e6017b7bc6c964b80c1f7090d609f`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:1506.02938`
- `external:arxiv:hep-th/9203041`

## Routes

Incoming (1):

- `VAR-R-LEAST-ACTION-ADMISSION-LEDGER` `GAP_NO_DERIVATION`: [VAR-SMOLIN-LARGE-N-ADMISSIONS](VAR-SMOLIN-LARGE-N-ADMISSIONS.md) (OPEN)

Outgoing (0):

