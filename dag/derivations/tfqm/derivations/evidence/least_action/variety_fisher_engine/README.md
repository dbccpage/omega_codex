# variety_fisher_engine

Exact finite computation of Smolin's variety (L. Smolin, arXiv:1506.02938v1, eqs. 6-12, 24-26, 30-31, section 4) for N points on a line with rational coordinates (d = 1). The source was read from a text extraction of the PDF and not checked against the published version. No bound, rate or convergence statement is proved here.

## Files

| File | What it is |
|---|---|
| `code/rust/sciences/physics/quantum_physics/verification/gleason_checks/lib.rs` | The crate `tfqm_variety_fisher`: validated types `Config` and `Cutoff`, the views of eq. (6), `variety` (direct triple sum of eq. (9), returns V/A), `variety_fast` and `variety_fast_all` (O(N^2) rearrangement, accepted only through tests that equal the triple sum), the N = 3 closed forms, eq. (56) readings, families F0 and F1, the Fisher integral of F1, `render_table` (decisions, tables and the summary block), the closed form and bound for F0, and the tests. |
| `admissions.json` | One row per step that leaves the finite, each with layer, mark and the finite replacement. Pure finite choices carry layer null; S-GAP and S-QP-IDENT are CS_Q and OracleNeeded(Convergence). |
| `table_output.txt` | The full text produced by `render_declared_table(&DECLARED_NS)`: decisions for N = 1, 2, 3 and the V_N/A tables for N = 8..512. Fractions only. |
| `mutation_receipt.json` | The recorded mutation campaign (14 named mutants, killed or survived, and R). A test regenerates it and compares byte for byte. |

## Rerun

```
cd code/rust
cargo test -p tfqm_variety_fisher                       # fast tests, includes the mutation campaign and N = 8, 16 rows
cargo test --release -p tfqm_variety_fisher -- --ignored  # slow: triple sum up to N = 64, and the full table (about 3 minutes)
TFQM_WRITE_EVIDENCE=1 cargo test --release -p tfqm_variety_fisher -- --ignored full_table   # regenerate table_output.txt (then rerun)
```

## Readings and what holds under each

Open choices of the source are explicit parameters (admissions S-K, S-CUT): K1 skips k = i and k = j (the k-range of eq. 12); K2 keeps those k and drops the undefined view; K3 keeps all k with the undefined view set to 0. C0 and C1 set Theta at distance exactly R to 0 or 1; R = infinity is also run. Coincident points are refused.

| Source sentence (section 4) | K1 | K2 and K3 (keep k = i, j) |
|---|---|---|
| N = 1: "no confusion possible and no quantum potential" | V/A = 0 (empty sum) | V/A = 0 |
| N = 2: "A single pair would have no quantum potential, as that is a three body interaction." | holds under K1: V/A = 0 for every D, R and C0/C1 | does not hold under K2 and K3: V/A = 1/(2 D^2) at distance D below R, a two-point term |
| N = 3: "At this point the quantum potential enters." | V/A varies with the positions (grid in the table); whether the varying term is Bohm's quantum potential is not decided | V/A varies (grid in the table); same remark |

For R = infinity and d = 1 the value is a sum of two-point terms (hand proof in the tests): K1 gives 4(N-2)/N^3 times the sum over pairs of 1/D^2, K2 and K3 give 4(N-1)/N^3 times it. With a finite R it is not pair additive. K2 and K3 are algebraically equal. Eq. (56) as transcribed is not confirmed: three readings of its exponents are compared with V/A (admission S-EQ56).

## Growth with N (observation on the table only)

The summary block at the end of `table_output.txt` is computed from the rows. Over the seven tabulated N = 8..512, in all 30 series (17 of them with distinct values: K2 and K3 agree throughout, and some cutoff settings coincide) V_N/A increases strictly at every step, V_512/V_256 lies strictly between 3/2 and 5/2, and |gap| at N = 512 exceeds |gap| at N = 8; under scaling (a), the R = r'/N of eq. (26), the bracket 1/R^2 - Fisher grows like N^2/9 and outgrows V_N/A. With A independent of N, no tabulated series approaches the eq. (30) bracket; this is an observation on seven values of N, not a limit.

For F0, K1, R = infinity the value has the closed form 4(N-2)/N times the sum over m = 1..N-1 of (N-m)/m^2 (`f0_k1_infinite_closed_form`, tested equal to the triple sum), and V/A >= 4(N-1)(N-2)/N from the m = 1 term (`f0_k1_infinite_lower_bound`). That V/A/N tends to 2 pi^2/3 = 4 zeta(2) is not computed or proved here (admission S-ASYM, OPEN).

## Not claimed

No bound, for any N, on the renormalised gap |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho| (S-GAP), with its normalisation Z_V(N), constant C_R, map to rho, cutoff scaling and boundary hypotheses; none of these is fixed here. The gap of V_N/A to the eq. (30) bracket in the table is an observation on the raw variety at seven values of N, not that target. The normalisation A and the relation of eq. (4) to eq. (9) are open (S-A, S-EQ4-EQ9).

## Runnable regression test for the Bohm-potential identities

`code/rust/variety_fisher/tests/fisher_q_identities.rs` is the Rust form of `checks/independent/var-fisher-variation-is-bohm-potential.py`, with a small exact polynomial type over `BigRational` in x, y, z, t. In d = 1, 2 and 3 it checks (1) the Euler-Lagrange expression of (hbar^2/8m)(grad rho)^2/rho on rho = a^2 equals Q, (2) the real and the imaginary part of the Schroedinger residual of a exp(iS/hbar) divided by the phase, and (3) that without Q the real part differs from the classical bracket term by -Q a (and is -Q a, with imaginary part 0, on stationary instances). Every identity is multiplied by the power of a that clears denominators, so each is an equality of polynomials.

Instances: 4 amplitudes a (each with a nonzero constant term and t-dependence), 3 phases S, 2 potentials V, 3 pairs (hbar, m) = (3/2, 2/3), (2, 5), (1/3, 7/2), in each of 3 dimensions (216 instances), plus stationary instances S = -e t, V = e with a at t = 0 (e = 3/2 and -5/7).

Tests: `euler_lagrange_of_fisher_term_is_q_in_one_two_three_dimensions`, `residual_splits_into_hamilton_jacobi_with_q_and_continuity`, `without_q_the_real_part_is_minus_q_a`, `controls_fail` (coefficient 1/4 in place of 1/8, Q left out, continuity term with the wrong sign: each must fail on every instance), and two tests of the polynomial type and the instance list.

Not checked: these are identities on the listed polynomial instances, not a proof for all functions (the general ring identities are in `lean4/VarietyFisher.lean`); the Euler-Lagrange partial derivatives are written out by hand, so the functional-derivative reading is an admission; nodal amplitudes are not covered.

Mutants of the test file, each applied alone and run with `cargo test --offline --release -p tfqm_variety_fisher --test fisher_q_identities` (all 10 killed):

| Mutant | Outcome |
|---|---|
| `diff` drops linear terms (exponent test `> 1`) | killed, 6 tests fail |
| sign flipped in polynomial multiplication | killed, 3 tests fail |
| sign flipped in subtraction | killed, 4 or more tests fail |
| Euler-Lagrange without the divergence term | killed (identity test and controls) |
| positive Euler-Lagrange test with 1/4 in place of 1/8 | killed |
| Laplacian over the first coordinate only | killed |
| wrong sign of the cross term in the phase derivative | killed |
| Q numerator with the wrong sign | killed |
| kinetic coefficient hbar^2/m in place of hbar^2/2m | killed |
| `at_zero` keeps terms linear in the variable | killed |
