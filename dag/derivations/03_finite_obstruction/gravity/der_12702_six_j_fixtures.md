# DER-12702 · Exact SU(2) 6j symbols as finite fixtures

Milestone 7, item 6 of [the ten milestone plan](../../08_spine/milestones/top_ten_milestones.md). Register of what is missing: [README](README.md).

## Statement

FINITE_COMPUTATION, Rust only, no Lean. In code/rust/checks/checks_g02/src/six_j.rs (new), SU(2) 6j symbols are computed exactly, with spins doubled, by the Racah formula (su2_racah_terms, OWE-10703: the formula is supplied, not derived here from the recoupling of ladder representations): each symbol is kept as a rational Racah sum S times the square root of a rational D, the product of four squared triangle coefficients, so its square and sign are exact; no floats. code/rust/checks/checks_g02/tests/test_area_spectrum_six_j.rs checks: the closed form {a b c; 0 c b} = (-1)^(a+b+c)/sqrt((2b+1)(2c+1)) for all admissible a, b, c up to spin 3; the values {1 1 1; 1 1 1} = 1/6 and {1/2 1/2 1; 1/2 1/2 0} = 1/2; all 24 tetrahedral symmetries, exactly, on every admissible symbol with spins up to 3; orthogonality, sum over x of (2x+1)(2p+1){a b x; c d p}{a b x; c d q} = delta_pq, exactly, for all a, b, c, d up to spin 2 (for p different from q the rational factor multiplying the common root is shown to be zero); and that inadmissible triads are refused. Kept as fixtures for TFQM's loop-quantum-gravity targets. Not claimed: a spin-foam amplitude, the Ponzano-Regge asymptotics (which relate 6j symbols to the Regge action of a tetrahedron and need a real host), or any theory of gravity.

## What this is and is not

A fixture, checked exactly: each 6j symbol is a rational times the square root of a rational, so the closed form, the 24 symmetries and orthogonality are equalities of rationals, not of rounded numbers. Assumed: the Racah formula (OWE-10703). Not here: recoupling as a derivation, the Biedenharn–Elliott identity, the Ponzano–Regge asymptotics, or spin foams.
