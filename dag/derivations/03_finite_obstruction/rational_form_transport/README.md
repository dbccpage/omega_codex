# DER-9164 · Rational form transport and the coordinate square criterion

## Supplied inputs and claim boundary

Supply a rational c, the form H=[[1,c],[c,1]] and the transport T=[[0,-1],[1,2c]]. The scalar is TFQ-0617's constructive rational quotient `FiniteHermitianization.Q`. "Standard rational Euclidean coordinates" means a rational 2x2 matrix S with S^T S=H. Neither the form, the transport nor this meaning of coordinates is derived from a receipt. No phase, probability rule, physical carrier or continuum is obtained.

## Derivation

(a) The quadratic value splits as x^T H x = (x+cy)^2 + (1-c^2)y^2. With c^2<1 the second term is positive when y≠0, and the first is x^2>0 when y=0 and x≠0. So H is positive definite. Matrix multiplication gives T^T H T = H for every rational c, with no order hypothesis. T has determinant one and satisfies T^2=2cT-I.

(b) If S^T S=H then det(S)^2 = det(S^T S) = 1-c^2 by the Lagrange identity, so 1-c^2 is a rational square. Conversely, if s^2=1-c^2 then S=[[1,c],[0,s]] has S^T S=H. The same S carries T to the rational rotation R=[[c,-s],[s,c]]: ST=RS. A rotation-shaped matrix [[c,-b],[b,c]] with determinant one has b^2=1-c^2, so no rational orthogonal image of this shape exists without the square.

(c) At c=1/2 the gap is 3/4. A rational s with s^2=3/4 would give integers with 4n^2=3m^2 and m>0. TFQ-0661's `mod_three_descent` excludes this. Hence no rational S realizes H. The transport is the integer matrix [[0,-1],[1,1]] with T^3=-I and T^6=I. Its readings e1^T H T^n e1 are 1/2,-1/2,-1,-1/2,1/2,1, all rational, by the recurrence u(n+1)=2c u(n)-u(n-1).

The distinction is exact. T is a rational symmetry of a rational positive-definite form, and iterating it needs nothing irrational. A realization in standard rational coordinates additionally asks for the rational unit-circle point (c,s), which exists exactly when 1-c^2 is a square. [DER-9162](../transport_identifiability/README.md) works on unit Gaussian-rational pairs; its carrier is exactly the square case (`three_fifths_square_case` recovers its rotation (3/5,4/5)). The value c=1/2 has no element in that carrier, yet (H,T) carries it over the rationals.

## Exact Lean and Rust correspondence

[Atlas claim](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9164) · [DAG DER-9164](../../../derivation_dag.json) · [Lean module](../../../../fm/lean/Math/WitnessedDifference/RationalFormTransport.lean) · [Lean receipt](evidence/lean.json) · [Rust check](../../../../code/rust/checks/checks_g09/tests/test_rational_form_transport.rs).

| Claim | Lean theorem(s) | Rust test |
| --- | --- | --- |
| Positive definite for c^2<1 | `quad_split`, `form_positive_definite` (helpers `sq_nonneg`, `sq_pos`, `le_of_lt`, `pos_add_nonneg`, `gap_pos`) | `transport_preserves_the_form_and_the_form_is_positive_on_979_values` |
| T^T H T = H, T^2 = 2cT - I, det T = 1 | `transport_preserves_form`, `transport_square`, `transport_det`, `transport_recurrence` | same test |
| Square criterion | `det_sq_gram`, `triangular_realizes`, `realization_iff_square` | `square_cases_realize_and_conjugate_to_a_rotation`; `bounded_search_finds_a_realization_exactly_when_the_gap_is_a_square` |
| Square case conjugates T to a rotation | `triangular_intertwines`, `orthogonal_shape_forces_square`, `three_fifths_square_case` | `square_cases_realize_and_conjugate_to_a_rotation` |
| Obstruction at c=1/2 | `no_rational_root_three_quarters`, `half_has_no_realization`, `half_transport_cube` | `half_is_an_obstruction_with_an_integer_transport_of_order_six` |

All 21 theorems use no axioms beyond `propext` and `Quot.sound`. The Rust target uses its own reduced `i128` rationals with checked multiplication. It checks the form identities on all 979 rationals m/n with n≤40 and |m|<n, positivity on every nonzero integer vector in [-4,4]^2, the 25 square cases, an independent bounded search for the two columns of S (entries k/q, q≤13) on eight values, and the order-six transport at c=1/2. A degenerate control at c=1 vanishes on (1,-1). Finite checks are receipts for instances; the quantified statements are the Lean theorems.
