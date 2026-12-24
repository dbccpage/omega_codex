# [TFQ-2656] In Rust: Smolin's finite variety computed exactly in one dimension, under each reading the source leaves open

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `COMPUTATIONALLY_CHECKED`
> **DAG node**: `VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST`
> **Parent record**: `TFQ-2647`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

An exact Rust engine (rational arithmetic, no floating point) computes V/A of eq. 9 of arXiv:1506.02938v1 for N points on a line with rational coordinates, with the views of eq. 6, under three readings of the k-range of the inner sum (K1: k differs from i and j, as in eq. 12; K2: k may equal i or j and the undefined view is dropped; K3: every k, the undefined view set to 0) and three cutoff settings (Theta(0) = 0, Theta(0) = 1, and R = infinity). K2 and K3 give the same value in every setting (dropping the undefined view and setting it to 0 give the same squared term), so the nine settings are six distinct ones. (1) N = 1: V/A = 0 in every setting. (2) N = 2: under K1, V/A = 0 for every distance D and cutoff, so the sentence 'A single pair would have no quantum potential, as that is a three body interaction' holds; under K2 and K3, V/A = 1/(2 D^2) at distance D below R, so it does not hold. (3) N = 3: V/A varies with the positions in all nine settings. (4) At R = infinity, V/A under K1 is 4(N-2)/N^3 times the sum over i < j of 1/D_ij^2, and under K2 and K3 it is 4(N-1)/N^3 times the same sum; for the uniform family x_k = k/N under K1 this is 4(N-2)/N times the sum over m = 1..N-1 of (N-m)/m^2, at least 4(N-1)(N-2)/N (its m = 1 term). These are hand identities (the cancellation 1/((a-b)(a-c)) + 1/((b-c)(b-a)) + 1/((c-a)(c-b)) = 0 removes every three-point cross term), checked exactly on random rational configurations for N = 2..14 and, for the uniform family, for N <= 24 and N = 32, 64, 100, 200. (5) For a uniform family and the family of quantiles of rho = 1/(2 sqrt x) on [1, 4] (Fisher integral 7/96), at N = 8, 16, ..., 512 and three scalings of R: in all 30 series (17 of them with distinct values: K2 and K3 agree throughout, and some cutoff settings coincide) V_N/A increases strictly at every step, V_512/V_256 lies strictly between 3/2 and 5/2, and the difference from the leading terms of eq. 30 is larger in size at N = 512 than at N = 8. With A independent of N, no tabulated series approaches the eq. 30 bracket. (6) Eq. 56 as transcribed does not equal V/A at N = 3; read with every term squared and every sign plus it equals (27/2) V/A under K1 at R = infinity on the printed configurations.

## Evidence

code/rust/variety_fisher (crate tfqm_variety_fisher): cargo test passes (33 tests: 27 in the library and 6 in tests/fisher_q_identities.rs, which checks the identities of VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL on listed polynomial instances; two ignored release tests compare the full table with dag/derivations/evidence/least_action/variety_fisher_engine/table_output.txt and the fast sum with the triple sum up to N = 64). An adversarial review recomputed the pair identity, the N = 2 values, the Fisher integral and 120 table rows with its own exact code, and all agreed; its one panic and seven surviving mutants were fixed in a further round. Grade L4C. The replay harness (code/rust/sciences/physics/verification/least_action_replay/lib.rs) reran the default and ignored tests of this crate on 2026-11-11, all passing, and recorded the run, the toolchain, and the hashes of the crate sources, the expected outputs and the build inputs (the workspace Cargo.toml and Cargo.lock and the sources of the local governance crate) in dag/derivations/evidence/least_action/verification.json.

Lean:

- none

Rust:

- `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs::variety`
- `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs::variety_fast`
- `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs::render_declared_table`
- `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs::f0_k1_infinite_closed_form`
- `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs::n2_hand_values`
- `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs::r_infinite_variety_is_a_sum_of_pair_terms`
- `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs::f0_closed_form_equals_triple_sum_and_bound_holds`
- `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs::eq56_readings`
- `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs::full_table_matches_the_recorded_table`

Files:

- Rust crate `code/rust/variety_fisher` (`variety`, `variety_fast`, `render_declared_table`, `f0_k1_infinite_closed_form`)
- table `dag/derivations/evidence/least_action/variety_fisher_engine/table_output.txt` with its summary block
- ledger `dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json`
- report `dag/derivations/evidence/least_action/variety_fisher_engine/report.md`

## Limits

Items (1), (3), (5) and (6) are exact computations on the listed configurations and N; items (2) and (4) are hand identities checked exactly on listed cases (under K1 at N = 2 the inner sum is empty); nothing here bounds, for any N, the renormalised gap |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho| of VAR-SMOLIN-LARGE-N-ADMISSIONS, gives a rate or takes a limit; the gap of V_N/A to the eq. 30 bracket in the table is an observation on the raw variety, not that target (S-GAP and S-QP-IDENT, layer CS_Q, OracleNeeded(Convergence); S-ASYM, the limit (V/A)/N -> 2 pi^2/3, layer CS, open). The readings K1-K3 and the cutoff value Theta(0) are not fixed by the source (S-K, S-CUT, S-THETA); eq. 7 as printed cannot make a view infinite beyond R (S-EQ7); the constant A is not given (S-A), and eq. 4 and eq. 9 normalise differently (S-EQ4-EQ9). Whether the varying N = 3 term is Bohm's quantum potential is not decided. The families are declared by this package, not by the source (S-FAMILIES). The overclaim scanner checks this node against its Rust run record, dag/derivations/evidence/least_action/verification.json. Ledger: dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json.

The parent record, with the source and what each continuum step costs, is [tfq_2647_var_smolin_finite_n_departures.md](tfq_2647_var_smolin_finite_n_departures.md).
