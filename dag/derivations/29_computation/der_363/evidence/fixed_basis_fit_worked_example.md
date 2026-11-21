# Presentation-indexed hardness: one worked case

AuthorityEffect: None. Worked example, entered 2026-11-13 from Jeremy's proposal of
the same date. It is not a complexity result and it says nothing about P versus NP
([OWE-51] is unchanged). No competition data is included or needed.

DAG nodes: the exact fixture is [DER-363]; the open question of section 8 is
[OWE-119]. Each status below is one of PROVED, MEASURED, CITED, OPEN, and the four
are kept apart. PROVED here means a short written argument in this note; none of it
is checked in Lean. The Rust fixture checks instances of the same algebra exactly.

## 1. The claim, stated narrowly

The fitting problem's variables and feasible set depend on which part is
**admitted** (fixed in advance, at a stated price) and which part is **searched**.
This changes its algebraic formulation; no separation of complexity classes is
established here.

In this case:

- Admitting the basis U leaves a problem that is linear in the remaining unknown
  G, with a convex relaxation.
- Choosing U is an additional search whose cost must be accounted for. Neither
  its hardness nor a transfer of hardness into U is established here. The rank
  constraint on G also remains after U is fixed.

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

The convex optimisation and factorisation statements below are over real
matrices. The Rust fixture uses rational inputs and supplied rational factors;
it does not assert that every rational positive semidefinite G has a rational
B x C factor.

1. **With U free**, this is a structured low-rank symmetric tensor decomposition.
   Tensor rank and best low-rank approximation are NP-hard in general (section 6).
   That is a statement about the general problem class. It is not a measurement
   of this instance.
2. **With U fixed**, the tensors P_b (x) P_b' are constants, so M is linear in G.
   The squared error |M(G) - T|^2 is then a convex quadratic in G. Its
   unconstrained normal equations are A g = c with A = K (x) K,
   where K[b,d] = (u_b . u_d)^2 is the
   Frobenius Gram matrix of the projectors, g is G written as a vector, and
   c[b,b'] = <P_b (x) P_b', T>. The gradient is 2(A g - c).
   A does not depend on G. The matrices G that are
   symmetric and positive semidefinite form a convex cone, so least squares over
   that cone is a convex problem, a semidefinite program. This is the relaxation
   that drops the constraint rank(G) <= C. Its boundary optima need not satisfy
   A g = c: with B = n = 1 and T = -1, the objective is (g + 1)^2;
   its unconstrained minimiser is -1, while its minimum over g >= 0 is at 0.
3. **What remains nonconvex** is optimising over G with rank(G) <= C.
   For 1 <= C < B, take G1 = sum_{i=1}^C e_i e_i^T and
   G2 = sum_{i=2}^{C+1} e_i e_i^T. Both have rank C and are positive
   semidefinite, but their midpoint has rank C + 1. For C = 0 the feasible
   set is {0}; for C >= B the rank bound is redundant. Once a real positive
   semidefinite G of rank at most C is supplied, a B x C factor w can be
   obtained by spectral factorisation and zero padding. Nonconvexity alone is
   not a hardness result. Truncating an arbitrary relaxed optimum without an
   optimality argument is a heuristic. A unique optimum is not guaranteed: when the projectors are
   linearly dependent (always the case once B exceeds n(n+1)/2, and K is then
   singular), M has a kernel, and the fixture shows zero-residual positive
   semidefinite G of two different ranks for one target. Nonzero weights are
   not unique over the reals: w and wR give the same G for every orthogonal R
   on the C columns (in particular w and -w differ). G = 0 has only w = 0.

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
| Refit weights only, U fixed, all 8 blocks | 17.10 mHa attained | reported fit below the 20 gate by about 2.9 mHa; no optimality certificate |
| Drop one of the 8 blocks, refit weights | 207 to 258 mHa (blocks 0 to 2 tried) | these three runs miss the gate; necessity of every block is not established |
| Cut C to 32, refit weights (200 steps) | 72.6 mHa | red |
| Cut C to 26, refit weights (200 steps) | 164.6 mHa | red |
| Free-float refit of U too, then snap U's words to the 8-bit grid | 15.12 then 145.30 mHa | this reported refit misses the gate after snapping |

The proposal interpreted these runs as reaching a floor, ruling out spare
blocks, and locating the cost in U. The supported reading is narrower:

- One reported fixed-U fit is below the gate.
- The reported reduced-block and reduced-column refits miss the gate.
- The reported free-U refit misses the gate after projection to the grid.
- Neither an optimum nor the search cost of U has been certified.

These are runs of a local optimiser for a fixed number of steps. They are upper
bounds on the minimum error in each stated feasible class, assuming the reported
fits and scoring are valid; the underlying outputs are unavailable here. They
are not lower bounds: the
table does not show that no rank-26 or seven-block fit under the gate exists.

## 5. The price

Accounting for U requires stating how it was obtained and which costs are
charged. In this case the admitted U was taken from another entrant's public
submission. The last row
of the table reports a loss of fit quality after quantisation, not a receipt for
search cost: a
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

Primary sources: [Hastad's paper](https://www.cs.cornell.edu/courses/cs6241/2019sp/readings/Hastad-1990-rank.pdf)
and [Hillar and Lim](https://arxiv.org/abs/0911.1393). These concern general
tensor problems; they supply no reduction for this structured free-U family.
The rank row of the preserved status table applies to 1 <= C < B; the
boundary cases and the distinction between optimisation and factorisation are
stated in section 3.

What the repository adds to each row:

| Item | In this repository |
|---|---|
| Linear in G | Written argument (section 3). Exact instances in the fixture: the expansion identity, additivity and homogeneity in G, and A = K (x) K with half the squared-error gradient equal to A g - c. |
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
