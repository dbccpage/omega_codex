# DER-363. Fixed-basis fit: the exact fixture

## §1. Statement

For unit vectors `u_b` in `Q^n` with `P_b = u_b u_b^T`, and weights `w` of
shape `B x C`, the model of one block is

    sum_c X_c (x) X_c,   X_c = sum_b w[b][c] P_b.

Write `G = w w^T` and `M(G) = sum_{b,d} G[b][d] P_b (x) P_d`.

The node is a finite computation in exact rational arithmetic on two
synthetic instances. It is Rust only; there is no Lean module.

| Instance | n | B | C | Projectors |
| --- | --- | --- | --- | --- |
| A | 4 | 5 | 2 (two blocks) | independent, rank K = 5 |
| B | 2 | 4 | 2 | dependent, `P_0 + P_1 = P_2 + P_3`, rank K = 3 |

| Check | Result on the instances |
| --- | --- |
| Unit basis | every `u_b . u_b = 1` exactly |
| Expansion | the model equals `M(w w^T)` |
| Linear in G | `M(a G1 + b G2) = a M(G1) + b M(G2)` for symmetric `G1`, `G2` |
| Not linear in w | doubling `w` multiplies the model by 4; the model is not additive in `w` |
| Unconstrained normal equations | `A = K (x) K` with `K[b][d] = (u_b . u_d)^2`; half the squared-error gradient read off the residual equals `A g - c` |
| Convexity identity | `t f(G1) + (1-t) f(G2) - f(t G1 + (1-t) G2) = t (1-t) |M(G1 - G2)|^2 >= 0` |
| True G | symmetric, positive semidefinite, rank C, zero residual, solves `A g = c` |
| Only solution on A | rank A = 25; elimination returns the true G |
| Rank bound binds | a target from `C + 1` columns has its only zero-residual G at rank `C + 1` |
| Weights not unique | `w` and `w R` give one G and one tensor |
| Relaxed optimum not unique on B | `G + t k k^T`, `k = (1, 1, -1, -1)`, is positive semidefinite with zero residual and rank `C + 1` for `t` in `{1/2, 1, 7}` |

No minimum or lower bound is stated for any task.

## §2. Derivation

The expansion is the square written out:
`X_c (x) X_c = sum_{b,d} w[b][c] w[d][c] P_b (x) P_d`, and summing over `c`
gives the coefficient `G[b][d]`. With the basis fixed the tensors
`P_b (x) P_d` are constants, so `M` is linear and `|M(G) - T|^2` is a convex
quadratic with Hessian `2 A`, where `A` is the Gram matrix of those tensors.
The Frobenius inner product of `P_b (x) P_d` with `P_e (x) P_f` is
`(u_b . u_e)^2 (u_d . u_f)^2`, which is the entry of `K (x) K`.

On instance B, `sum_b k[b] P_b = 0`, so `M(k k^T)` is the tensor square of the
zero matrix. Adding `t k k^T` with `t >= 0` keeps positive semidefiniteness
and the residual, and raises the rank when `k` is outside the range of `G`.

These arguments are written here and in the atlas entry. They are not
checked in Lean. The fixture checks the instances.

## §3. Evidence

- Check: `code/rust/checks/checks_g07/src/check_fixed_basis_fit.rs`, binary
  `check_fixed_basis_fit` (14 lines, all `PASS`; three are refusal controls).
- Tests: `code/rust/checks/checks_g07/tests/test_fixed_basis_fit.rs`
  (values worked by hand, the instance sizes, broken helpers that each check
  must refuse, an independent minors oracle for rank and semidefiniteness,
  rational weights, rank-bound midpoints and a constrained boundary optimum).
- Arithmetic: `num-bigint` and `num-rational`; no floating point and no solver.
  Positive semidefiniteness is decided by exact symmetric elimination, rank by
  exact elimination.
- Unit vectors: columns of products of rational Givens rotations built from
  Pythagorean triples. Weights: integers in -3..3 from a fixed linear
  congruential generator, seed 20261113. The rank conditions are checked,
  not assumed.

Commands:

    cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --bin check_fixed_basis_fit --
    cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_fixed_basis_fit

## §4. Provenance and scope

Source: Jeremy's proposal of 2026-11-13, "presentation-indexed hardness, one
worked case", entered as
[the atlas worked example](../../../atlas/computation_complexity_pvnp/fixed_basis_fit_worked_example.md).
There is no legacy repository source. The fixture is new and synthetic.

Edges: from `OWE-01` (requires_admission; the DAG requires the Lean core host
of every derived node, though no Lean is used here) and to `OWE-119`
(motivates_bridge; the open question about searching a family of
presentations).

Scope and limits:

- Two instances. Not a statement for all `n`, `B`, `C`.
- No semidefinite program is solved, and no search cost is measured.
- The hardness of general tensor rank and low-rank approximation (Hastad
  1990; Hillar and Lim 2013) is cited in the atlas entry only. It is not
  used here, and no reduction to this structured family is given.
- The float64 measurements in the atlas entry are not reproduced.
- No competition data, and no factorisation derived from it, is in the
  fixture or in the repository.
- Fixing the basis changes the problem. No instance of the free-basis
  problem is solved, and the node has no bearing on `OWE-51`.
