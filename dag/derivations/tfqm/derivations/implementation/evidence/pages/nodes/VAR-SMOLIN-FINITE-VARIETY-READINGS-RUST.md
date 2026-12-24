# VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> An exact Rust engine (rational arithmetic, no floating point) computes V/A of eq. 9 of arXiv:1506.02938v1 for N points on a line with rational coordinates, with the views of eq. 6, under three readings of the k-range of the inner sum (K1: k differs from i and j, as in eq. 12; K2: k may equal i or j and the undefined view is dropped; K3: every k, the undefined view set to 0) and three cutoff settings (Theta(0) = 0, Theta(0) = 1, and R = infinity). K2 and K3 give the same value in every setting (dropping the undefined view and setting it to 0 give the same squared term), so the nine settings are six distinct ones. (1) N = 1: V/A = 0 in every setting. (2) N = 2: under K1, V/A = 0 for every distance D and cutoff, so the sentence 'A single pair would have no quantum potential, as that is a three body interaction' holds; under K2 and K3, V/A = 1/(2 D^2) at distance D below R, so it does not hold. (3) N = 3: V/A varies with the positions in all nine settings. (4) At R = infinity, V/A under K1 is 4(N-2)/N^3 times the sum over i \< j of 1/D_ij^2, and under K2 and K3 it is 4(N-1)/N^3 times the same sum; for the uniform family x_k = k/N under K1 this is 4(N-2)/N times the sum over m = 1..N-1 of (N-m)/m^2, at least 4(N-1)(N-2)/N (its m = 1 term). These are hand identities (the cancellation 1/((a-b)(a-c)) + 1/((b-c)(b-a)) + 1/((c-a)(c-b)) = 0 removes every three-point cross term), checked exactly on random rational configurations for N = 2..14 and, for the uniform family, for N \<= 24 and N = 32, 64, 100, 200. (5) For a uniform family and the family of quantiles of rho = 1/(2 sqrt x) on \[1, 4\] (Fisher integral 7/96), at N = 8, 16, ..., 512 and three scalings of R: in all 30 series (17 of them with distinct values: K2 and K3 agree throughout, and some cutoff settings coincide) V_N/A increases strictly at every step, V_512/V_256 lies strictly between 3/2 and 5/2, and the difference from the leading terms of eq. 30 is larger in size at N = 512 than at N = 8. With A independent of N, no tabulated series approaches the eq. 30 bracket. (6) Eq. 56 as transcribed does not equal V/A at N = 3; read with every term squared and every sign plus it equals (27/2) V/A under K1 at R = infinity on the printed configurations.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 7
- cited Lean, Rust or Python symbols found in their in-repo files: 9
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 5
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Items (1), (3), (5) and (6) are exact computations on the listed configurations and N; items (2) and (4) are hand identities checked exactly on listed cases (under K1 at N = 2 the inner sum is empty); nothing here bounds, for any N, the renormalised gap |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho| of VAR-SMOLIN-LARGE-N-ADMISSIONS, gives a rate or takes a limit; the gap of V_N/A to the eq. 30 bracket in the table is an observation on the raw variety, not that target (S-GAP and S-QP-IDENT, layer CS_Q, OracleNeeded(Convergence); S-ASYM, the limit (V/A)/N -\> 2 pi^2/3, layer CS, open). The readings K1-K3 and the cutoff value Theta(0) are not fixed by the source (S-K, S-CUT, S-THETA); eq. 7 as printed cannot make a view infinite beyond R (S-EQ7); the constant A is not given (S-A), and eq. 4 and eq. 9 normalise differently (S-EQ4-EQ9). Whether the varying N = 3 term is Bohm's quantum potential is not decided. The families are declared by this package, not by the source (S-FAMILIES). The overclaim scanner checks this node against its Rust run record, dag/derivations/evidence/least_action/verification.json. Ledger: dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json.

## Source status

code/rust/variety_fisher (crate tfqm_variety_fisher): cargo test passes (33 tests: 27 in the library and 6 in tests/fisher_q_identities.rs, which checks the identities of VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL on listed polynomial instances; two ignored release tests compare the full table with dag/derivations/evidence/least_action/variety_fisher_engine/table_output.txt and the fast sum with the triple sum up to N = 64). An adversarial review recomputed the pair identity, the N = 2 values, the Fisher integral and 120 table rows with its own exact code, and all agreed; its one panic and seven surviving mutants were fixed in a further round. Grade L4C. The replay harness (code/rust/sciences/physics/verification/least_action_replay/lib.rs) reran the default and ignored tests of this crate on 2026-11-11, all passing, and recorded the run, the toolchain, and the hashes of the crate sources, the expected outputs and the build inputs (the workspace Cargo.toml and Cargo.lock and the sources of the local governance crate) in dag/derivations/evidence/least_action/verification.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/sciences/physics/verification/least_action_replay/lib.rs`

- file: [code/rust/sciences/physics/verification/least_action_replay/lib.rs](../../../../../../../../code/rust/sciences/physics/verification/least_action_replay/lib.rs)
- sha256 (`bytes`): `6ebddbd42120318140cd4b0cc6fb086b8002af99477a9b7a0d469e6b81956155`
- cited in: node.source
- note: no test is cited for this symbol; its crate is least_action_replay
- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs)
- sha256 (`bytes`): `3a953ed3bc5f0e3440b3dd7501b3903a201141da08739b05c9d43d5efe63b9db`
- cited in: node.rust, node.source, record TFQ-2656

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `eq56_readings` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_fisher eq56_readings` |
| `f0_closed_form_equals_triple_sum_and_bound_holds` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_fisher f0_closed_form_equals_triple_sum_and_bound_holds` |
| `f0_k1_infinite_closed_form` (rust_symbol) | yes | yes | yes | - | - |
| `full_table_matches_the_recorded_table` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_fisher full_table_matches_the_recorded_table` |
| `n2_hand_values` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_fisher n2_hand_values` |
| `r_infinite_variety_is_a_sum_of_pair_terms` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_fisher r_infinite_variety_is_a_sum_of_pair_terms` |
| `render_declared_table` (rust_symbol) | yes | yes | yes | - | - |
| `variety` (rust_symbol) | yes | yes | yes | - | - |
| `variety_fast` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2656_var_smolin_finite_variety_readings_rust.md`

- file: [dag/derivations/20_continuum_interface/tfq_2656_var_smolin_finite_variety_readings_rust.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2656_var_smolin_finite_variety_readings_rust.md)
- sha256 (`lf-normalised`): `d636d4cb6e0e28e5b90f0081b6cfbce6c9504a8c6c8159a31f10130003ccb476`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2656
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json`

- file: [dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json](../../../../../../dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json)
- sha256 (`lf-normalised`): `869b48eeb72c4347ca9e6534d67c19596a7cc3a575a67286d4cbc503444a7b85`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/variety_fisher_engine/mutation_receipt.json`

- file: [dag/derivations/evidence/least_action/variety_fisher_engine/mutation_receipt.json](../../../../../../evidence/least_action/variety_fisher_engine/mutation_receipt.json)
- sha256 (`lf-normalised`): `bf170027213f4f509a01bac732ea19a912b1d0847c87698f1f7b6ed850bc5c53`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/variety_fisher_engine/report.md`

- file: [dag/derivations/evidence/least_action/variety_fisher_engine/report.md](../../../../../../dag/derivations/evidence/least_action/variety_fisher_engine/report.md)
- sha256 (`lf-normalised`): `8fd070ac45ead8eda414c4bf4feec52d223cdc5f2cccb7a1dc6cdd7bbdc365fc`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/variety_fisher_engine/table_output.txt`

- file: [dag/derivations/evidence/least_action/variety_fisher_engine/table_output.txt](../../../../../../evidence/least_action/variety_fisher_engine/table_output.txt)
- sha256 (`lf-normalised`): `50bef5bad016e883e8347a15ba90a1c775d594c26224ca837dc37bc2d445e24e`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/verification.json`

- file: [dag/derivations/evidence/least_action/verification.json](../../../../../../dag/derivations/evidence/least_action/verification.json)
- sha256 (`lf-normalised`): `9bdf0e8d4721fc3baec15280a0946ad919a802fec254601cc35edbb5a0e04c93`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:1506.02938`

## Routes

Incoming (1):

- `VAR-R-SMOLIN-FINITE-VARIETY-READINGS-RUST` `COMPUTED`: [VAR-SMOLIN-2015-SOURCE](VAR-SMOLIN-2015-SOURCE.md) (SOURCE_RECORD)

Outgoing (0):

