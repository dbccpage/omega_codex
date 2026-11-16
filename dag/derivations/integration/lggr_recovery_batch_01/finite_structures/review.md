# Finite fixtures

Each theorem is the source fixture from `LggrVIII`, at that type. The historical name is kept when the proved statement is fixed arithmetic rather than a convergence or operator theorem. In particular:

- `discrete_hodge_harmonic_orthogonality_and_decomposition` is the vector `h = (3,0,0)`. It does not quantify the general Hodge decomposition.
- `product_of_experts_disjoint_support_collapse_vs_mixture` assumes the two expert sums are positive and concludes the mixture sum is at least 2, plus the concrete `(1,0)` versus `(0,1)` collapse. It does not close `ProductOfExperts`.
- `kraus_trace_preservation_and_blindspot_residual`, the cup product, Mayer–Vietoris, Regge, closed-loop, and Jacobian theorems are the extracted arithmetic fixtures. Rank literals in the Jacobian fixture are literals. The Jacobian proof keeps `s1 ≠ s2` out of the `omega` context and uses `Int.sub_eq_zero` for the nonzero handoff. The receipt allows `propext` and `Quot.sound`.
- `disjoint_colliding_pairs_additive_error_lower_bound` uses two colliding pairs. The disjointness hypothesis is unused by the source argument, and this file keeps that strength.

The six history fixtures live in the histories module, not here.
