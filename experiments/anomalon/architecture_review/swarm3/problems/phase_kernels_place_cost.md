FAMILY: phase_kernels
# Place-dependent kernels: next finite classification

This replaces the earlier p=5 fixed-coordinate question, which has an explicit
counterexample. The original question and evidence remain in PR #293 history;
`dag/derivations/10_quantum_intake/schrodinger_from_terms.md` section 6 records the
counterexample and the complete p=5 canonical census. Freeze this text as the new
run's claim_v1; do not treat it as the old claim with a silently changed equivalence.

## Claim C7

Let p=7, and let zeta have exact order 7 in the characteristic-zero cyclotomic
integers Z[zeta]. For any W:(Z/7)^2 -> Z/7, set Kxy=zeta^(Wxy). If

1. K K* = 7I, and
2. K^2 = lambda K' for some nonzero cyclotomic scalar lambda and a matrix K' whose
   every entry is a power of zeta,

must there be a single bijection sigma:Z/7 -> Z/7, constants a!=0,b, and functions
f,g:Z/7 -> Z/7 such that, for every x,y,

Wxy = a(sigma(y)-sigma(x))^2 + b(sigma(y)-sigma(x)) + f(y)-f(x)+g(x) mod 7?

Prove C7, or give an explicit counterexample with exact mass/composition witnesses
and a separating invariant valid under this entire displayed family.

This is a family-membership question. Arbitrary onsite g is permitted in the family
but is NOT declared a harmless change of dynamics. For dynamics equivalence the
allowed changes are simultaneous site permutation, diagonal phase conjugation and
global phase; transport the shift and readouts as well. Independent row and column
permutations do not generally preserve self-composition. A nonconstant mixed
difference only excludes the fixed-shift family and is insufficient to refute C7.

## Completed smaller scope

At p=5, W=(sigma(y)-sigma(x))^2, sigma=(0,2,1,3,4), refutes the fixed-coordinate
version and passes both target tests. It is inside the displayed broader family.
Dephase Axy=Wxy-Wx0-W0y+W00. After diagonal conjugacy/global phase, retain
Wxy=Axy+s(y),s(0)=0. The full p=5 mass-keeping corpus has 144 such A and 625 residual
profiles each. Exactly480 of 90,000 self-compose, precisely

Axy=k u(x)u(y), s(y)=c u(y)^2+d u(y),

where u fixes 0,1 and permutes Z/5, k,c!=0, and d is arbitrary. The complete Rust
regression is `complete_p5_census_modulo_diagonal_conjugacy_and_global_phase` in
`phase_kernels_swarm/place_cost_p5.rs`; independent exact integer enumeration has
reproduced these counts, and the Rust regression passes natively (2026-11-17). A
formal Lean completeness proof remains open. No p=7 completeness follows from that
result.

## Search and proof discipline

- A complete corpus needs a reconstruction/completeness argument. Searching only
  symmetric Fourier-type Axy=k u(x)u(y) does not cover arbitrary mass keepers.
- Keep the residual profile s: dephased Axy=xy alone identifies s=0 (square has zeros)
  and s=y^2 (square is a nonzero scalar times a phase matrix).
- Charge each canonical candidate, include normalization cost, and state exactly
  which p=7 families were covered. Never enumerate 7^49 raw tables by default.
- A useful intermediate result is a Lean proof that the canonical reduction
  preserves both target properties and reconstructs every input. Mark this as a
  narrower claim_v2; it does not establish C7.
- An all-odd-prime forward construction is useful background. An all-prime converse
  is a separate, stronger target; do not substitute a bounded census for it.
- Exhausted budgets, unavailable tools and unresolved completeness are UNKNOWN or
  PROOF_GAP, not mathematical counterexamples.

## Deliverable

One exact claim and its terms; proof or explicit counterexample; one self-contained
integer-only Rust test file with fixed expected outputs and negative controls;
optional core-only Lean statements; declared search coverage; a statement of at
most 500 characters; and the required JSON record. Replay the p=3 counts
(486 mass keepers, 324 self-composers, 18 translation invariant) as a calibration.
