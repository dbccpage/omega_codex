# Closed-cell containment for seed 2312

The level-zero chart is the radius-`r` ball in four real coordinates. Its enclosing cube is `r[-1,1]^4`. The deposited tree splits that cube once. Each of the sixteen bit vectors chooses a closed half-interval on each axis. The verifier checks the addresses and both endpoints, so adjacent children meet on the same face. This establishes coverage of the chart ball on the terms of its parametrization.

The seed index supplies the tree digest and scope. The actual center, radius, frame, orientation and box count come from element 2312 of the original seed atlas. The five fields in [seed-chart.json](seed-chart.json) reproduce that element's `theta0`, `Mth`, `r`, `o` and `k`. The upstream compressed atlas has SHA-256 `33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf`. The tree and leaf tar together have the indexed certificate digest `51469cd5125493d5af8f73ff0205b4acf455ee1d1e471fdc056941a20bdcadbc`. The deposited data carry the authors' notice. [Pinned atlas](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/seed_atlas/results/seed_atlas_certificate.json.gz) · [Seed index](../balls.tsv) · [Upstream license](LICENSE)

For each child let `u` be the center of its normalized cube, `M` the seed frame, and `t` and `s` the seed and leaf centers. Both implementations read the printed hexadecimal coordinates as exact dyadic rationals. They check that the leaf uses the same frame, orientation and box count and evaluate

```text
M d = t - s + r M u
h = leaf_radius - r
h > 0  and  h² > d·d .
```

Here `r` is also the child's circumradius because each of its four half-edges has length `r/2`. The strict inequality therefore encloses the entire closed cell. For this seed all 16 comparisons succeed on the supplied representatives with zero phase wraps. Python solves the linear equations directly. Rust compares integer-rational determinants using Cramer's rule. They share a reader that authenticates and unpacks the deposited archive.

From the repository root run

```sh
python3 -B experiments/mub_derivations/code/python/check_parity.py --ct-seed-geometry
```

Both verifiers require a positive seed radius and exactly four center coordinates in every chart. They rejected zero and negative seed radii and a fifth coordinate added to either center. Both checked all 16 cells of the deposited seed. On the first cell they rejected a leaf radius reduced to the seed radius and a face moved inward by exactly `1/10^12` in chart coordinates. These controls mutate the mathematical inputs after the archive checks. The matching refusal codes were `cell_not_contained` and `incomplete_split`.

Independent classification still requires the branch-overlap check, the Stage C preconditions, construction of the complete column-pattern cover, and the inequalities for each excluded or classified pattern. The geometry receipt reports zero normal-form leaves replayed. The separate upstream replay records eight empty and eight classified leaves. [Upstream replay receipt](../b2312-replay.json)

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
