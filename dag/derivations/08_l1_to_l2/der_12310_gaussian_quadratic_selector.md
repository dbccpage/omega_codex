# Gaussian Quadratic Selector, Quarter-Turn Terms, Sylvester Sectors, and Non-Separable Readouts (`DER-12310`, `DER-12311`, `DER-12312`, `OWE-10301`)

## Source and Scope

- Lean module: `fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean` (`WitnessedDifference.GaussianQuadraticSelector`, receipt `dag/derivations/06_wdp/evidence/lean_receipts/wdp_gaussian_quadratic_selector_verification.json`).
- Rust kernel and check: `code/rust/math/information_theory/information/gaussian_quadratic_selector.rs`, `code/rust/checks/checks_g07/tests/test_gaussian_born_and_ladder.rs`.

## Results Checked on Terms

1. **`DER-12310` + `OWE-10301` (`H_{2^k}` PSD quadratic classification and quarter-turn terms)**:
   - For separable anchored nonnegative readouts `sum_j u_j(z_j)` on `Z[i]^(2^k)` (`k >= 1`, covering `N = 2, 4, 8`), weight-keeping under recursive Sylvester Hadamard mixing `sylvester k` holds iff `c = 2^k` and every `u_j` equals one nonzero rational positive-semidefinite binary quadratic form `A m^2 + 2 B m n + C n^2` (`separable_sylvester_iff_psd`, `h2_separable_iff_psd`, `h4_separable_iff_psd`, `h8_separable_iff_psd`).
   - Rank-one `m^2` and anisotropic `2 m^2 + 2 m n + n^2` keep weight for all `k >= 1` (`anisotropic_witnesses_keep_weight`).
   - Quarter-turn invariance `q(i z) = q(z)` (`OWE-10301`, `quarter_turn_invariance_terms`) selects the isotropic norm `A (m^2 + n^2)` (`quarter_turn_iff_isotropic`), and for any finite pair list `pairs` an explicit anisotropic PSD form keeps weight across all `Z[i] x Z[i]` while agreeing with a scalar multiple of `m^2 + n^2` on axis inputs (`no_finite_pair_list_forces_square`).
2. **`DER-12311` (Cyclic `C_4` DFT mixing)**:
   - Under four-sector cyclic DFT mixing `c4Mix` (`(x0+x1+x2+x3, x0+i x1-x2-i x3, x0-x1+x2-x3, x0-i x1-x2+i x3)`), separable weight-keeping holds iff `c = 4` and all four sector maps equal `A (m^2 + n^2)` with `A > 0` (`cyclic_c4_forces_isotropic`), because `c4Mix` embeds the quarter-turn `i` inside its second and fourth rows.
3. **`DER-12312` (Non-separable `H_2` readouts and separability test)**:
   - Every nonzero pair in `Z[i] x Z[i]` peels uniquely into `H_2^depth(seed)` with `seed` outside `Im(H_2)` (`orbitDecomp_spec`, `general_h2_uniqueness`), and `seedReadout` realizes every rational multiplier `c >= 0` (`every_nonneg_multiplier_realized`).
   - Separability holds iff `R(a, b) = R(a, 0) + R(0, b)` (`separable_iff_axis_sum`); `quadNonSep(a, b) = 3 x^2 + 2 x y + y^2` and `symNonSep` show that neither `c = 2` quadraticity nor swap plus sector-sign symmetries derive separability without cross-sector additivity terms.

## Claim Hygiene Summary

1. **What it supports**: Exact algebraic classification of separable Sylvester `H_{2^k}` and cyclic `C_4` weight-keepers on `Z[i]`, explicit linkage to quarter-turn invariance `OWE-10301` on Sylvester sectors, and exact seed-orbit classification of non-separable `H_2` readouts.
2. **What it does not support**: Derivation of cross-sector additivity (`separable_iff_axis_sum`) from `H_2` weight-keeping alone, or continuum Hilbert-space Gleason theorems.
3. **Narrowest defensible claim**: All 86 theorems in `WitnessedDifference.GaussianQuadraticSelector` check in Lean 4.33 core within `{propext, Quot.sound}`, and `test_gaussian_born_and_ladder` checks the finite witnesses and adversary constructions.
4. **Next test needed**: Check whether composing `H_2` with independent single-sector phase gates narrows the non-separable quadratic cone at `c = 2`.
