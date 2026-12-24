# Four-Run Tally Ladder Gluing Joint, `1/sqrt(2)` Incommensurability, and Retention Attenuation (`DER-11101`)

## Source and Scope

- Lean module: `fm/lean/Math/WitnessedDifference/TallyLadderFourRun.lean` (`WitnessedDifference.TallyLadderFourRun`, receipt `dag/derivations/03_finite_obstruction/tally_ladder/evidence/four_run_lean.json`).
- Rust kernel and check: `code/rust/math/information_theory/information/tally_ladder_four_run.rs`, `code/rust/checks/checks_g07/tests/test_gaussian_born_and_ladder.rs`.

## Results Checked on Terms

1. **Exact `N = 4` contraction cap and gluing joint**:
   - Extends `DER-11100` (`c_1 = 2, c_2 = 1, c_3 = 4/5`) to four runs, establishing `c_4 = 2/3` (`four_run_cap_two_thirds`) and the exact algebraic residual decomposition isolating the interior gluing joint `(b + c) * (d1 + d3)` (`four_run_gluing_joint`).
   - Resolves the open regime switch between `2 N / (N^2 - N + 2)` (`N <= 3`: `2, 1, 4/5`, which would give `4/7` at `N = 4`) and `2 / (N - 1)` (`2/3` at `N = 4`).
2. **Decisive negative on reaching `1/sqrt(2)`**:
   - Every finite tally ladder cap `c_N` is rational (`Q`), and no rational `c = p / q` satisfies `c^2 = 1/2` (`two_mul_sq_ne_sq`, `no_rational_sq_eq_half`). Therefore no finite step of the rational tally ladder reaches `1/sqrt(2)` (`(1/sqrt(2))^2 = 1/2`); `1/sqrt(2)` is only quadratic (`c^2 = 1/2`) or requires `Z[sqrt(2)]` scalar extension terms (`OWE-16`, `OWE-17`).
3. **Memoryless-with-retention attenuation**:
   - The two-channel update `(a', b') = (alpha a, b + (1 - |alpha|) |a|)` keeps total `L_1` budget `|a'| + b' = |a| + b` for `|alpha| <= 1` and attenuates the coherent component geometrically `|a_k| = |alpha|^k |a_0|`.

## Claim Hygiene Summary

1. **What it supports**: Exact rational cap `c_4 = 2/3` and gluing-joint factorization at `N = 4`, exact refutation of `c^2 = 1/2` over `Q` (answering Item 10 in the negative for rational ladder caps), and exact `L_1`-keeping geometric attenuation under retention.
2. **What it does not support**: Exact attainment of irrational unitary amplitude `1/sqrt(2)` within rational tally caps without `Z[sqrt(2)]` terms.
3. **Narrowest defensible claim**: All 39 theorems in `WitnessedDifference.TallyLadderFourRun` check in Lean 4.33 core within `{propext, Quot.sound}`, and `test_gaussian_born_and_ladder` checks the 625-point four-run grid, denominator bounds, and retention trajectories.
4. **Next test needed**: Establish the symbolic `c_N = 2 / (N - 1)` sum-of-squares certificate uniformly for all `N >= 4` in Lean.
