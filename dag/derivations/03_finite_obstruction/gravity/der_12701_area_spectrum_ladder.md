# DER-12701 · Area spectrum as a finite fixture

Milestone 7, item 6 of [the ten milestone plan](../../08_spine/milestones/top_ten_milestones.md). Register of what is missing: [README](README.md).

## Statement

In fm/lean/Math/WitnessedDifference/AreaSpectrumLadder.lean (new core-only derivation; no imports; axioms within propext and Quot.sound; integers only, spins doubled, n = 2j and k = 2m; a formal identity on integer tables kept as a finite fixture of the loop-quantum-gravity area spectrum, not a theory of gravity). Terms: the spin-j ladder with weights m = -j..j and squared raising coefficient (j - m)(j + m + 1), four times which is ladder n k = (n - k)(n + k + 2) (su2_ladder_terms, OWE-10702); the reading of the Casimir as an area and the factor 8 pi gamma l_P^2 are imported and not claimed. (1) On every weight the Casimir is the same: ladder n k + k^2 + 2k = n(n + 2), four times j(j + 1), for all integers n and k (casimir_on_ladder). (2) Consecutive coefficients differ by the weight: ladder n (k - 2) - ladder n k = 4k, the doubled form of [J+, J-] = 2 J_z (ladder_commutator). (3) The coefficient vanishes at the top weight and below the bottom one and is positive strictly inside, so the ladder has n + 1 weights (ladder_ends, ladder_positive_inside). (4) The squared levels n(n + 2) are 0, 3, 8, 15; the smallest nonzero is 3 at spin one half; they strictly increase with gap 2n + 3 (area2_values, area2_smallest, area2_gap, area2_strict_mono). (5) For n at least 1, n(n + 2) is never a perfect square, since n^2 < n(n + 2) < (n + 1)^2 (area2_not_square): no nonzero level is a rational multiple of the unit. Rust (code/rust/checks/checks_g02/src/six_j.rs) checks the ladder identities on every weight for n up to 40 and the non-square property and gap for n up to 10,000. Seven statement mutations fail to compile. Not claimed: that the Casimir is an area, the value of gamma or l_P (OWE-10704), the area of several punctures (a sum of square roots, not compared here), or any theory of gravity.

## Axiom dependencies

From the receipt `dag/derivations/03_finite_obstruction/gravity/evidence/area_spectrum_ladder_lean.json`, toolchain leanprover/lean4:v4.33.0: 9 theorems; `area2_values` uses no axioms, the rest use at most `propext` and `Quot.sound`.

## Finite check

`code/rust/checks/checks_g02/tests/test_area_spectrum_six_j.rs` (`one_casimir_on_every_weight_of_the_ladder`, `area_levels_are_increasing_unevenly_spaced_and_never_squares`); `code/rust/checks/checks_g09/tests/test_area_spectrum_ladder_mutations.rs` holds 7 statement mutations that must fail to compile.

## What this is and is not

Derived, on the ladder terms: the Casimir is one number on the whole ladder, and its levels are `n(n+2)/4` in the square, with smallest nonzero `3/4` at spin one half, never the square of a rational. Assumed: the ladder coefficients and that a Casimir is read as an area (OWE-10702). Missing: units (OWE-10704), several punctures, and any theory of gravity.
