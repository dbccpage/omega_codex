# Closed-cell containment for seed 2312

The level-zero chart is the radius-`r` ball in four real coordinates. Its enclosing cube is `r[-1,1]^4`. The deposited tree splits that cube once. Each of the sixteen bit vectors chooses a closed half-interval on each axis. The verifier checks the addresses and both endpoints, so adjacent children meet on the same face. This establishes coverage of the chart ball on the terms of its parametrization.

The seed index supplies the tree digest and scope. The actual center, radius, frame, orientation and box count come from element 2312 of the original seed atlas. The five fields in [seed-chart.json](seed-chart.json) reproduce that element's `theta0`, `Mth`, `r`, `o` and `k`. The upstream compressed atlas has SHA-256 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf`. The tree and leaf tar together have the indexed certificate digest `51469cd5125493d5af8f73ff0205b4acf455ee1d1e471fdc056941a20bdcadbc`. The deposited data carry the authors' notice. [Pinned atlas](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/seed_atlas/results/seed_atlas_certificate.json.gz) · [Seed index](../../classification/balls.tsv) · [Upstream license](../../../classification/evidence/b2312/LICENSE)

For each child let `u` be the center of its normalized cube, `M` the seed frame, and `t` and `s` the seed and leaf centers. Both implementations read the printed hexadecimal coordinates as exact dyadic rationals. They check that the leaf uses the same frame, orientation and box count and evaluate

```text
M d = t - s + r M u
h = leaf_radius - r
h > 0  and  h² > d·d .
```

Here `r` is also the child's circumradius because each of its four half-edges has length `r/2`. The strict inequality therefore encloses the entire closed cell. For this seed all 16 comparisons succeed on the supplied representatives with zero phase wraps. Python solves the linear equations directly. Rust compares integer-rational determinants using Cramer's rule. They share a reader that authenticates and unpacks the deposited archive.

From the repository root run

```sh
python3 -B atlas/papers/006_quantum_mechanics_and_gravity/006_mub/implementation/code/python/check_parity.py --ct-seed-geometry
```

Both verifiers require a positive seed radius and exactly four center coordinates in every chart. They rejected zero and negative seed radii and a fifth coordinate added to either center. Both checked all 16 cells of the deposited seed. On the first cell they rejected a leaf radius reduced to the seed radius and a face moved inward by exactly `1/10^12` in chart coordinates. These controls mutate the mathematical inputs after the archive checks. The matching refusal codes were `cell_not_contained` and `incomplete_split`.

Independent classification still requires the Stage C preconditions, construction of the complete column-pattern cover, and the inequalities for each excluded or classified pattern. The geometry receipt reports zero normal-form leaves replayed. The separate upstream replay records eight empty and eight classified leaves. [Upstream replay receipt](../../classification/b2312-replay.json)

## The two side systems at each center

The deposited horizontal phase matrix gives a dephased phase at entry `(i,j)` by subtracting entries `(i,0)` and `(0,j)` and adding `(0,0)`. Read the six side phases in rows 1–2 and columns 3–5. Transpose for the column system. Write the two complete phase rows as `u,v`. Their first three entries are fixed by the four seed phases, including the leading zero. The other six entries are variables. The map `F` consists of the real and imaginary parts of the following three sums.

```text
sum_j exp(i u_j)       sum_j exp(i v_j)       sum_j exp(i (u_j-v_j))
```

Each component of a sampled exponential has error below `e = 2^-72`. Both implementations evaluate the degree-80 Taylor polynomial by Horner's rule on a grid of spacing `2^-90`, refusing arguments of magnitude above 8. Rounding at each step propagates additively to at most `exp(8) 2^-90` per component. The integral Taylor remainder is bounded by `8^81/81!`. Their sum is smaller than `e`.

Let `Y` be the exact rational inverse of the sampled Jacobian at the proposed six phases, and `h = 2^-32`. Over the closed cube of radius `h`, each entry of the true Jacobian differs from the sampled entry by at most `2h + e`. Each phase difference moves by at most `2h`, and the derivatives of sine and cosine have absolute value at most one. If `f` is the infinity norm of the sampled residual, the check evaluates

```text
||Y||∞ ( f + 6e + 6(2h+e)h ) < h .
```

This gives both strict self-mapping and a contraction for `x ↦ x − Y F(x)` on that cube. Each successful comparison certifies a unique zero there. For the resulting side matrix `S` with first row all ones, the verifier also checks the sign of the imaginary part of `perm(S) det(S)^2 conjugate(product(S))` against the deposited orientation, reversing the sign for the transposed system. Expanded out, this expression has 216 unit-product terms with 12 phase factors apiece. Each sampled factor differs from its value at the root by at most `h + 2e`. Telescoping the products and using `(1+2e)^11 < 2` gives total error below `216 × 24 × (h+2e)`. [Pinned upstream center equations and signature](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/seed_atlas/cert/wholeball.py#L135-L181)

All 32 local side systems passed in both languages. Replacing a deposited side phase and reversing the declared orientation each produced `center_side_not_certified` on the first cell. These center checks leave the full-cell continuation and the normal-form pattern inequalities open.

## Unitary completion at the centers

On the two certified side cubes, let E be the upper-left seed block, B the upper-right side and C the lower-left side. All their entries have modulus one. The two systems of Gram equations give EE* + BB* = 6I and E*E + C*C = 6I. The completion formula in the source is D = −CE*(B*)⁻¹. [Upstream formula](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/seed_atlas/cert/patches.py#L24-L43)

Both implementations use the rational Taylor samples above. Each differs from its unit-modulus entry by at most δ = 2⁻³² + 2·2⁻⁷² in the complex plane. Each product of two samples differs from the exact product by at most 2δ + δ² < 3δ. The first row of B consists of ones, so its determinant has six two-factor terms. Subtracting 18δ from the larger absolute component of the sampled determinant gives a positive lower bound s for |det B|. Each cofactor has absolute value at most two, hence every column sum of |(B*)⁻¹| is at most 6/s.

Let D₀ consist of the nine unit-modulus entries proposed in the dephased record. The cross-row residual R = CE* + D₀B* has six terms per entry. For each sampled entry the verifier checks

```text
6 (|Re R_sample| + |Im R_sample| + 18δ) < 2⁻²² s .
```

Since D₀ − D = R(B*)⁻¹, every entry of D is within 2⁻²² of its proposed value. The completed matrix divided by √6 is unitary. Indeed BB* = 6I − EE* is positive definite, and E*E and EE* have the same eigenvalues. Thus C*C = 6I − E*E is invertible. The identity I + E*(6I − EE*)⁻¹E = 6(6I − E*E)⁻¹ gives CC* + DD* = 6I, and the defining equation for D makes the cross block zero.

The 16 checks cover 144 proposed entries. Replacing the first child's (3,3) phase by its (3,4) phase, with zero-based indices, preserves both oriented side checks and produces `center_completion_not_certified`. Exact unimodularity of the nine inferred entries, continuation across each cell, and the normal-form verdicts are separate obligations.

## Continuation of the side roots across each child ball

The four-parameter ball has coordinates `w`, with Euclidean norm at most the deposited child radius. For the two horizontal side rows, use the recorded seed frame for the four corner phases and the dephased `U` matrix for the six unknown phases. This gives an affine prediction at each `w`. The vertical calculation transposes the phase and tangent matrices. The unknown correction `x` ranges over a closed six-dimensional cube of maximum norm `ρ = 1/64`.

Each of the three complex Gram equations is a sum of six terms of the form `exp(i(t+d·w+m·x))`. The six-vector `m` contains the integer coefficients of the unknown phases. Its one-norm is 0, 1 or 2. The verifier forms the real six-row Jacobian for the correction at the center and rounds its rational approximate inverse onto a grid of spacing `2^-40`, obtaining `Y`. All subsequent inequalities check this particular matrix. Let `u = YF`. For a scalar component of `u`, let `C` be the sum of `|z| ‖m‖₁²` over the exponential terms, where `z` is the pair of entries of the selected row of `Y` acting on the real and imaginary parts of the equation.

- The bound `A` for `|u(w,0)|` uses the absolute center value, the Euclidean norm of the four-variable gradient and the Frobenius norm of its Hessian. Their coefficients are collected before taking norms. Each term contributes a Taylor remainder at most `|z| δ³/6`, where `δ = r ‖d‖₂`.
- The bound `B` for the row sum of `I − ∂u/∂x(w,0)` uses its center values and the Euclidean norms of its gradients in `w`. The second-order remainder for each term contributes at most `‖m‖₁ |z| δ²/2`. Moving throughout the correction cube increases the bound by at most `Cρ`.
- For the sampled exponential, the uncertainty in each weighted real or imaginary coefficient is at most `e (|Re z|+|Im z|)`. Both checkers include this uncertainty through the quadratic Taylor terms. Each square root used for a norm is rounded upward with integer arithmetic.

For every row the strict inequality `A+(B+Cρ)ρ < ρ` holds on the entire child ball. The map `x ↦ x−YF(w,x)` sends the cube into its interior with a uniform contraction factor below one. This also forces `Y` and the correction Jacobian to be nonsingular. At each parameter it gives a unique zero in the tube, continuous in the parameter. At the center the previously certified zero lies in the tube.

Orientation persists along each side. For this row order the coefficient identity is `8i det J = conjugate(Ψ) − Ψ`, where `Ψ = perm(S) det(S)² / product(S)` and `J` is the real Gram Jacobian. Replacing each real/imaginary row pair by the complex equation and its conjugate contributes a factor of `−2i`. Both implementations expand the resulting determinant and the two side signatures independently as Laurent polynomials in six variables. Their 48 nonzero coefficients agree. Nonsingularity prevents the imaginary part of the signature from crossing zero. In particular the side blocks stay invertible throughout the ball. [Upstream Gram-map identity](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/PROOF.md#22-existence-uniqueness-the-converse-and-coverage)

A changed tangent leaves the center phases and center completion intact. Setting one horizontal tangent coordinate to 64 breaks the child-ball enclosure on the first cell. Entrywise flatness of the forced corner and the full pattern inequalities remain separate obligations.

## Matching parent and child branches

The parent phases and 144 tangent coordinates come from the same original atlas element as the five chart fields. To reproduce the extraction, decompress the pinned atlas, select `seeds[2312]`, and serialize its `P`, `U`, and `gauge` fields with Python's `json.dumps(..., sort_keys=True, indent=2)` and a final newline. The SHA-256 of those bytes is `0b0a0d463b500a0b9a5cb1b1239f5644bfa42922bae6c6837627496f0970e424`. The parent passes the same center orientation and whole-ball contraction as its children. [Parent phase data](parent-phases.json) · [Authors’ license](../../../classification/evidence/b2312/LICENSE)

Each child has a convenient point in common with the parent. In child coordinates it is `w = M⁻¹(t_parent − t_child)`. The exact squared-norm check puts this point strictly inside the child radius. At that parameter, the parent root lies within a cube of radius `2⁻³²` around the dephased parent-center phases. The child predicts the dephased phases of `P_child + U_child w`. For each of the six labelled phases, in each orientation, both verifiers check that the absolute difference between these two predictions plus `2⁻³²` is strictly smaller than the child's tube radius `1/64`. Thus the parent root lies inside the child's uniqueness region. The calculation uses the deposited labels and phase representatives throughout.

The parent and child balls have a convex intersection in the common frame. On each intersection equality of the two labelled side solutions is closed by continuity and locally open by the nonsingular correction Jacobian. Equality at the parent center therefore identifies the branches on the entire intersection. The side branches determine the same forced unitary completion there. Exchanging two peripheral columns of the parent phase and tangent arrays preserves its Gram equations, orientation and contraction, but fails the first overlap test. The full-completion flatness and Stage C classification obligations remain open.
