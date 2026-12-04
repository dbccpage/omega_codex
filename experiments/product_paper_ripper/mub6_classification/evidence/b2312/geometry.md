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

Both verifiers checked all 16 cells. On the first cell they rejected a leaf radius reduced to the seed radius and a face moved inward by exactly `1/10^12` in chart coordinates. These controls mutate the mathematical inputs after the archive checks. The matching refusal codes were `cell_not_contained` and `incomplete_split`.

Independent classification still requires the branch-overlap check, the Stage C preconditions, construction of the complete column-pattern cover, and the inequalities for each excluded or classified pattern. The geometry receipt reports zero normal-form leaves replayed. The separate upstream replay records eight empty and eight classified leaves. [Upstream replay receipt](../b2312-replay.json)
