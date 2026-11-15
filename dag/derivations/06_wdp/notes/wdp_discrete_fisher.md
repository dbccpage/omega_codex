# A finite Fisher form and its exact change (fourth slice of the three-principles study)

Module: `lean4/WitnessedDifference/DiscreteFisher.lean`, DAG node DER-336.
Receipt: `dag/derivations/09_information/lean_receipts/wdp_discrete_fisher_verification.json` (32 theorems; 3 use no axiom, 4 use
`propext`, 25 use `propext` and `Quot.sound`).
Finite check: `code/rust/checks/checks_g07/src/check_discrete_fisher.rs` (binary
`check_discrete_fisher`), label FINITE_COMPUTATION.
Owed: OWE-116.

This is the fourth slice of the study "Three action principles, one witness?" (2026-11-12).
It takes one term of one equation of Smolin's 2015 paper and asks what it says on a finite
table of numbers, with no limit taken. It imports no other module. The statement of the
related claim in theory_of_finite_quantum_mechanics was not read before this slice was
written; the two are to be compared afterwards.

Nothing here is about a physical system or an experiment. The module states no integral, no
derivative, no limit and no equation of motion.

## Source, and what is Supplied

L. Smolin, "Quantum mechanics and the principle of maximal variety", arXiv:1506.02938,
version 1 (9 June 2015). The equations below were read from a text extraction of that
version, not checked against the published version, and are Supplied.

| Equation | As read | Used here |
| --- | --- | --- |
| (31) | U_V = (hbar^2 / 8m) times the integral of rho ((1/rho) d rho)^2, plus a term of order N^(-2/d); "the term whose variation gives the Bohmian quantum potential" | the integrand, on a finite table |
| (52) | U_Q = -(hbar^2 / 2m) (second derivative of sqrt rho) / sqrt rho | the form the change is compared with |
| (6) to (9) | the variety as a sum over particle positions | not treated |

Readings chosen here, each a declared assumption:

1. A table `a` of integers stands for sqrt rho, so rho_k = a_k^2. In the source's notation
   (d rho)^2 / rho = 4 (d sqrt rho)^2; the finite form used is 4 times the sum of
   (a_{k+1} - a_k)^2. The constant hbar^2 / 8m is left out.
2. "Variation" is read as the exact change of the sum when one entry is moved by e.
3. The second derivative is read as the second difference a_{j+1} + a_{j-1} - 2 a_j.
4. Lean states the chain (entries in a row, an interior entry moved). The closed ring is
   covered by the finite check only.

## Statements

1. `amp_step`, `energy_bump`: moving an interior entry `a j` by `e` changes the sum of
   squared differences by exactly `e * (2 * (2 a_j - a_{j-1} - a_{j+1})) + 2 e^2`. The
   coefficient of `e` is minus twice the second difference. There is no further remainder.
2. `first_order_zero_iff`, `amp_step_min`, `amp_step_min_strict`, `amp_step_not_flat`: the
   coefficient of `e` is zero exactly when the second difference is zero; then every
   nonzero move raises the two neighbouring terms; otherwise the moves by +1 and -1 give
   different values.
3. `rho_step`: moving `a j` by `e` moves `rho j` by `e * (2 a_j) + e^2`. With statement 1,
   the first-order change of 4 times the sum per unit change of `rho j` is
   -4 (second difference of a at j) / a_j. The two coefficients and their cross-multiplied
   link are Lean statements (statement 7); the quotient as a fraction is computed by the Rust
   check `checks_g07::check_discrete_fisher`.
4. `mid_exact`: (b^2 - a^2)^2 = (b - a)^2 (a + b)^2. Dividing the squared difference of two
   neighbouring rho values by the square of the mean of their square roots gives
   4 (b - a)^2 with no remainder.
5. `forward_split`, `forward_defect_positive`, `forward_defect_negative`:
   (b^2 - a^2)^2 = 4 (b - a)^2 a^2 + (b - a)^3 (b + 3a). Dividing by the left value rho = a^2
   leaves a remainder of third order in the difference, positive on the table 1, 2 and
   negative on the table 2, 1.
6. `mean_split`, `mean_le`: 2 (b^2 - a^2)^2 = 4 (b - a)^2 (a^2 + b^2) - 2 (b - a)^4. Dividing
   by the mean of the two rho values leaves a remainder of fourth order that is never
   positive.
7. The density coefficient, cross-multiplied, over the integers with no division. For a
   move `e` of the middle entry `c` between neighbours `p` and `q`:
   - `density_coeff_cross`: `d * (2c) = 2 (2c - p - q)` iff `d c + (p + q - 2c) = 0`;
   - `density_coeff_all_moves`: `e * (2 (2c - p - q)) = d * (e * (2c))` for every integer
     `e` iff `d c + (p + q - 2c) = 0`, so the first-order change of the sum is `d` times the
     first-order change of the density exactly when `d c` is minus the second difference;
   - `density_coeff_unique`: for `c ≠ 0` at most one such `d`;
   - `density_coeff_zero_iff`: for `c ≠ 0` such a `d` is zero iff `p + q = 2c`;
   - `density_coeff_unique_needs_nonzero`: without `c ≠ 0` uniqueness fails (`c = 0`,
     `p + q = 0`, `d = 0` and `d = 1`);
   - `density_coeff_not_integral`: for `p = 0, c = 2, q = 1` (second difference -3) no
     integer `d` has `d * 2 = 3`. The coefficient is a fraction in general; the integer
     statement is the cross-multiplied one.
   No limit and no continuum expression is stated (OWE-116), and nothing about the slopes
   of the forward and mean forms. Factor of four: `d` is the coefficient for the pair sum
   G = `energy` itself; the finite check reports slopes of 4 G per unit of rho, so its slope
   is 4 d (at the witness `0, 2, 1`: slope 6, d = 3/2).

Supporting: `sq_nonneg`, `sq_pos`, `bump_at`, `bump_off`, `energy_bump_before`,
`energy_bump_at`, `energy_bump_after`, and six lemmas that write 2x, 3x, 4x as sums.

Task, comparison class and cost measure of the one minimum (statement 2). Task: choose the
entry a_j given its two neighbours. Comparison class: all integer moves e of that one
entry. Cost measure: the sum of the two squared differences that contain it.

## What this says about the source's sentence

On a finite table the sentence "the variation of this term gives the quantum potential" is
exact for one way of writing the term and not for the other two tried:

| Way of writing one term from rho | Compared with 4 (b - a)^2 | First-order change equals -4 (second difference) / a |
| --- | --- | --- |
| divide by the squared mean of the square roots | equal | at every site (5994 of 5994) |
| divide by the left rho | remainder (b - a)^3 (b + 3a) / a^2, either sign | at 666 of 5994 sites |
| divide by the mean of the two rho | remainder -2 (b - a)^4 / (a^2 + b^2), never positive | at 666 of 5994 sites |

The price of reading either of the last two rows as the quantum potential is the stated
remainder. This slice does not say which way of writing the term the source intends, and it
states no limit in which the remainders vanish.

## Finite check

`cargo run --offline --release --manifest-path code/rust/Cargo.toml -p checks_g07 --bin check_discrete_fisher`,
exact fractions. Rings of N = 3, 4, 5, 6 points with entries 1, 2, 3: 1080 rings.

- Ring step: 29970 cases (ring, site, move), 0 failures of
  G(a + e at j) - G(a) = -2 e (second difference) + 2 e^2.
- Forward remainder: positive on 925 rings, negative on 143, zero on the 12 constant rings.
- Mean remainder: positive on 0 rings.
- Rings with zero second difference at every site: 12, the constant rings.
- Family a = (M, M + 1, M, M - 1) at the site of M + 1: the forward form's first-order
  change differs from -4 (second difference) / a by the fraction 7111/532400 of it at
  M = 10, 6105601/41212040000 at M = 100, and 6010506001/4012012004000000 at M = 1000.
  Three values; no limit is claimed.
- Cross-multiplied, as exact integers, at all 5994 sites: the first-order coefficient of
  4 G in a_j is -8 (second difference), that of rho_j is 2 a_j, and slope * a_j =
  -4 (second difference) for the first form, with 0 failures. The slope itself is not an
  integer at 1332 of the 5994 sites.

## Mutations

`code/rust/checks/checks_g09/tests/test_discrete_fisher_mutations.rs`, 9 mutants, each fails to compile; 8 of them are
also refuted in the mutant file by concrete integers. The docstring of the test lists the
variants left out because the changed statement is still true.

The same suite holds 6 further mutants (M10 to M15), one for each statement-7 theorem: each fails
to compile, and each is refuted in the mutant file by concrete integers applied to the mutated
theorem. 15 mutants in all. Run with
`OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_discrete_fisher_mutations`.
