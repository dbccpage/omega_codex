# Presentation-indexed hardness: one worked case

AuthorityEffect: None. Worked example, entered 2026-11-13 from Jeremy's proposal of
the same date. It is not a complexity result and it says nothing about P versus NP
([OWE-51] is unchanged). No competition data is included or needed.

DAG nodes: the exact fixture is [DER-363]; the open question of section 8 is
[OWE-119]. Each status below is one of PROVED, MEASURED, CITED, OPEN, and the four
are kept apart. PROVED here means a short written argument in this note; none of it
is checked in Lean. The Rust fixture checks instances of the same algebra exactly.

## 1. The claim, stated narrowly

The same fitting problem changes its problem class depending on which part of it
is **admitted** (fixed in advance, at a price) and which part is **searched**.

In this case:

- Admitting the basis U leaves a problem that is linear in the remaining unknown
  G, with a convex relaxation.
- The hardness does not disappear. It moves into the choice of U, which is the
  priced admission.

This matches the programme's rule that a presentation is an admission with a
cost, not a free view.

## 2. The case

The tensor hypercontraction (DF-THC) fit used in the VQCC chemistry track, with
N = 76 orbitals.

- **Unknowns:** unit vectors u_b (the basis U, from Givens angles), and weights
  w_r of shape B x C for each of R blocks.
- **Target:** the two-body tensor T.
- **Model:** for each block r, the sum over c of X_rc (x) X_rc, with
  X_rc = sum_b w_r[b,c] u_b u_b^T.
- **Score:** the Frobenius error_2, with a 20 mHa gate.

## 3. What follows from the algebra (PROVED, elementary)

Write P_b = u_b u_b^T and G_r = w_r w_r^T. Expanding the square,

    sum_c X_rc (x) X_rc
      = sum_c sum_{b,b'} w_r[b,c] w_r[b',c] P_b (x) P_b'
      = sum_{b,b'} G_r[b,b'] P_b (x) P_b'.

Call the right side M(G_r).

1. **With U free**, this is a structured low-rank symmetric tensor decomposition.
   Tensor rank and best low-rank approximation are NP-hard in general (section 6).
   That is a statement about the general problem class. It is not a measurement
   of this instance.
2. **With U fixed**, the tensors P_b (x) P_b' are constants, so M is linear in G.
   The squared error |M(G) - T|^2 is then a convex quadratic in G. Its normal
   equations are A g = c with A = K (x) K, where K[b,d] = (u_b . u_d)^2 is the
   Frobenius Gram matrix of the projectors, g is G written as a vector, and
   c[b,b'] = <P_b (x) P_b', T>. A does not depend on G. The matrices G that are
   symmetric and positive semidefinite form a convex cone, so least squares over
   that cone is a convex problem, a semidefinite program. This is the relaxation
   that drops the constraint rank(G) <= C.
3. **What remains nonconvex** is recovering w with C columns from G, that is,
   enforcing rank(G) <= C. For C < B the set of positive semidefinite matrices of
   rank at most C is not convex: e_1 e_1^T and e_2 e_2^T have rank 1 and their
   midpoint has rank 2. If the relaxed optimum has rank above C, cutting it down
   is a heuristic. A unique optimum is not guaranteed: when the projectors are
   linearly dependent (always the case once B exceeds n(n+1)/2, and K is then
   singular), M has a kernel, and the fixture shows zero-residual positive
   semidefinite G of two different ranks for one target. The weights are never
   unique: w and wR give the same G for every rotation R of the C columns.

**Correction kept from the proposal.** An earlier summary said the fixed-U refit
was "convex, so it is easy and has one best answer". That overstated it. The
precise statement is items 2 and 3: convex in G under the positive semidefinite
relaxation; nonconvex at the rank-C constraint; uniqueness not guaranteed.

## 4. What was measured (fixed U, float64)

MEASURED, outside this repository. The numbers below are copied from the proposal,
which cites the report `reports/chemistry_bridge_2026-11-13/g1_fixed_U.md` in the
project files. The basis comes from Syed Asad Ali's public Apache-2.0 entry, refit
with U held fixed. Nothing in this repository reproduces these runs, and neither
the report nor the factorisation is stored here.

| Experiment | error_2 | Reading |
|---|---|---|
| Refit weights only, U fixed, all 8 blocks | 17.10 mHa floor | below the 20 gate; about 2.9 mHa of headroom in the weights alone |
| Drop one of the 8 blocks, refit weights | 207 to 258 mHa (blocks 0 to 2 tried) | no block is spare |
| Cut C to 32, refit weights (200 steps) | 72.6 mHa | red |
| Cut C to 26, refit weights (200 steps) | 164.6 mHa | red |
| Free-float refit of U too, then snap U's words to the 8-bit grid | 15.12 then 145.30 mHa | the searched part (U) is where projection breaks |

Reading, as given in the proposal:

- Once U is admitted, the remaining fit reaches the floor.
- Every attempt to economise (fewer blocks or columns) fails sharply.
- Every attempt to search U fails after the forced projection to the grid.
- The cost sits in U.

These are runs of a local optimiser for a fixed number of steps. They are upper
bounds on the error reached by that procedure. They are not lower bounds: the
table does not show that no rank-26 or seven-block fit under the gate exists.

## 5. The price

Admitting U costs the search over U. In this case the admitted U was not found
here at all: it was taken from another entrant's public submission. The last row
of the table is the receipt for what the search costs when it is attempted: a
free refit of U reaches 15.12 mHa in floats and 145.30 mHa after the projection to
the 8-bit grid that the format requires. No count of steps, bits or time for
finding a U is recorded, so the price is named and not yet measured.

## 6. Status table

| Item | Status |
|---|---|
| Model is linear in G_r for fixed U | PROVED (algebra above) |
| Fixed-U least squares over G_r positive semidefinite is convex | PROVED (standard SDP fact) |
| Rank-C recovery is nonconvex; no uniqueness guarantee | PROVED as a general fact; instance behaviour MEASURED only |
| General tensor decomposition is NP-hard | CITED (Hastad 1990; Hillar and Lim 2013), not re-proved here |
| Fixed-U numbers in section 4 | MEASURED, float64, not exact |
| "Choosing a presentation can move a problem out of a hard class" as a general law | OPEN; this is one example, not evidence for the law |
| Any bearing on P vs NP | NONE; fixing U changes the problem, so no hard instance is solved |

Cited sources: J. Hastad, "Tensor rank is NP-complete", Journal of Algorithms 11
(1990) 644-654. C. J. Hillar and L.-H. Lim, "Most tensor problems are NP-hard",
Journal of the ACM 60(6) (2013), article 45. Neither is re-derived or checked here.

What the repository adds to each row:

| Item | In this repository |
|---|---|
| Linear in G | Written argument (section 3). Exact instances in the fixture: the expansion identity, additivity and homogeneity in G, and A = K (x) K with the gradient equal to A g - c. |
| Convex over the semidefinite cone | Written argument. The fixture checks the exact convexity identity of the squared error on segments. No semidefinite program is solved. |
| Rank-C nonconvex, no uniqueness | Written argument. The fixture exhibits one target with zero-residual semidefinite G of ranks C and C + 1, a target whose only zero-residual G has rank C + 1, and two weight matrices with one G. |
| NP-hard in general | Citation only. |
| Fixed-U numbers | Copied table only. |
| General law | [OWE-119], open. |
| P vs NP | No edge to or from [OWE-51]. |

## 7. The exact fixture

`code/rust/checks/checks_g07/src/check_fixed_basis_fit.rs`, run with

    cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --bin check_fixed_basis_fit --
    cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_fixed_basis_fit

It is synthetic and exact: rational arithmetic, no floats, no solver, no
competition data. The unit vectors are columns of products of rational Givens
rotations (Pythagorean triples), so each has norm exactly 1. The weights are
small integers from a fixed generator with a recorded seed.

- **Instance A:** n = 4, B = 5, C = 2, two blocks, each with its own target built
  from its known weights. The projector pairs are independent (rank K = 5).
- **Instance B:** n = 2, B = 4, C = 2, with P_0 + P_1 = P_2 + P_3, so the
  projectors are dependent (rank K = 3).

The fourteen checks: unit basis; the expansion identity; linearity in G; the
model is quadratic and not additive in w; the normal equations A g = c with
A = K (x) K; the convexity identity on segments; the true G is symmetric, positive
semidefinite, of rank C, with zero residual and solves the normal equations; on
instance A it is the only solution; a target built from C + 1 columns has its
only zero-residual G at rank C + 1, so no B x C weights fit it exactly; w and wR
give one G; on instance B, G + t k k^T with k = (1, 1, -1, -1) is positive
semidefinite with zero residual and rank C + 1 for the tried t; and three refusal
controls (a perturbed G, a truncated Gram matrix, indefinite input to the
semidefiniteness test).

Limits of the fixture. It checks two instances, not all sizes. It says nothing
about how hard any search is. It does not touch the 76-orbital case. Each block
is fitted to its own target; if blocks share U and are summed into one target,
only the sum of the G_r enters M, and the blocks then act as one G of rank at
most R C. Which of the two readings the contest format uses is not recorded here.

## 8. The open question

OPEN, recorded as [OWE-119]. When a family of presentations is admitted, is the
hardness of the search over the family ever lower than the hardness of the
unpresented problem? Nothing here supports or refutes it. A statement of it that
could be answered needs a declared problem, a declared family, a cost model and
a comparison class; none of these is fixed yet.

## 9. Limits

- One instance and one model family.
- The measurements are float64 under the verifier's own formula, and are not
  reproduced in this repository.
- The cited hardness is for general tensor problems. No reduction from a known
  hard problem to this structured family, at these sizes, is given or cited, so
  the free-U problem of this case is not shown to be hard. The phrase "hard in
  general" in section 1 of the proposal is read with that limit.
- Kaggle Competition Data and factorisations derived from it must not enter the
  repository (contest rule B4b). Only the fixture and the published numbers are
  here.
