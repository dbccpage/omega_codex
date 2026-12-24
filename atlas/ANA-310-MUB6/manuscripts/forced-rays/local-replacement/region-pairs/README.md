# Two products of phase regions on two Fourier–Diţă tiles

For each reference pair in either row, any two completing orthonormal bases have a cross pair of rays with squared overlap separated from 1/6 by the stated strict gap. The perturbation may vary independently by ±3/2000 in **each real and imaginary entry of the unscaled matrix**, including its first row and column. The phases of the dephased flat rays and the two parameters are measured in turns. [Supplied two-page note](mub-two-region-pairs.pdf) · [Revised paper, §§5–6](../paper.pdf)

| Closed tile | Parameter a | Parameter b | Labels | Candidate six-cliques | Unordered pairings, including diagonals | Strict gap |
|---|---|---|---:|---:|---:|---:|
| Reflected active leaf | [−7/128, −5/96] | [11/96, 15/128] | 51 | 12 | 78 | > 1/40 |
| Near Fourier | [−1/4096, 0] | [0, 1/4096] | 68 | 310 | 48,205 | > 1/64 |

The near tile contains the Fourier center. One unperturbed corner already lies outside its centered box of component radius 3/2000. At row 1, column 3 (zero-based), moving $a$ from zero to $-1/4096$ changes the imaginary part by $\sin(2\pi/4096)>3/2000$. The parameters are in turns. A separate ray-cover replay at the single Fourier center succeeds with independent component radius **1/200**. Each variable Fourier–Diţă entry contains one phase depending on $a$ or $b$. Since $|e^{2\pi it}-1|\le 2\pi |t|$ and $3/2000+2\pi/2048<1/200$, this includes the full collared square $[-1/2048,1/2048]^2$. Its parameter area is sixteen times that of the original near tile. A normalized ordered reference basis within maximum column Euclidean distance **1/500** also qualifies, since $\sqrt6/500<1/200$. The standard six-point Fourier matrix differs from the center by the row and column permutations $j=3r_2+2r_3$, $k=3c_2+4c_3$ modulo six, with $r=3r_2+r_3$ and $c=3c_2+c_3$. [Fourier-centered replay](COVERAGE.md)

## Six unordered type cases

The four bits record a candidate's hits on $L_1,R_1,L_2,R_2$. The reflected multiplicities for 1100, 0111 and 1011 are 3, 9 and 0. The near-Fourier multiplicities are 86, 160 and 64. The verifier reads each clique once and then checks the following table. The 78 and 48,205 candidate-pair totals are consequences of the clique counts. [Exact label indices](regions.json) · [Core Lean proof](TwoProducts.lean)

| First type | Second type | Available product |
|---|---|---|
| 1100 | 1100 | 1 |
| 1100 | 0111 | 1 |
| 1100 | 1011 | 1 |
| 0111 | 0111 | 2 |
| 0111 | 1011 | 1 or 2 |
| 1011 | 1011 | 2 |

An identical physical basis has distinct orthogonal rays. The same *candidate* six-set can also describe different physical bases. When any label is shared, every coordinatewise phase difference there is less than 1/8 turn in absolute value, so the real part of the sum of six phasors exceeds 7/2. The squared overlap then exceeds 49/144. Dropping identical candidate sets leaves 66 and 47,895 unordered pairings. Invoking the shared-label bound leaves 59 and 24,967 pairs with disjoint label sets. The finite minimum below specifies which test it counts.

## A square-root-free test on each label product

Write $v_j=e^{2\pi i\Delta_j}$ with $v_0=1$. The squared modulus $Q=6+2\sum_{j<k}v_j\cdot v_k$ equals 36 times the normalized squared overlap on unit vectors. For an arc of midpoint $m$ and half-width $r<\pi/2$ radians, let its three vertices be $e^{i(m-r)},e^{i(m+r)},e^{im}/\cos r$. In the midpoint frame the arc satisfies $x\ge\cos r$ and $x\cos r\pm y\sin r\le1$. These inequalities enclose the arc in that triangle. A zero-width arc contributes a single vertex. The function $Q$ is affine in each vector separately. Successive convex combinations therefore bound $Q$ by its smallest and largest values on at most $3^5$ vertex tuples. The tangent vertex can have norm above one. There $Q=6+|\sum v_j|^2-\sum |v_j|^2$.

The Python checker uses pairwise cosine differences divided by the positive vertex weights. Lean independently bounds each vertex's Cartesian coordinates and evaluates the last displayed identity. Both use outward rational Taylor bounds and a Machin bracket for π. Each complete product must lie strictly below $6-36\eta$ or strictly above $6+36\eta$. A non-strict endpoint gives only a non-strict conclusion. For possible orthogonality it is enough on these fixtures to check whether both the real and imaginary sum intervals contain zero. This recovers the full lists of 12 and 310 cliques. [Python calculation](box_products.py) · [Lean calculation](CheckDirections.lean) · [Exact gap bounds](box-results.json)

| Tile | Ordered instances | Distinct unordered label pairs | Triangle test below / above | Midpoint test below / above / unresolved |
|---|---:|---:|---:|---:|
| Reflected | 67 | 45 | 48 / 19 | 27 / 17 / 23 |
| Near Fourier | 129 | 129 | 90 / 39 | 82 / 7 / 40 |

For the midpoint test put $q=|z^c|^2$, $L=2\pi\sum_j(h_j+g_j)$ and $t_\pm=6\pm36\eta$. The lower-overlap outcome requires $u=t_--q-L^2>0$ and $u^2>4qL^2$. The higher-overlap outcome requires $v=q-t_+-L^2>0$ and $v^2>4t_+L^2$. These are exactly the strict tests for $|z^c|+L<\sqrt{t_-}$ and $|z^c|-L>\sqrt{t_+}$ using rational inequalities. Optimistic endpoints also fail in all 63 unresolved cases. For reflected labels (24,24), identical phases give $q=36$, an explicit counterexample to using only the low side. The triangle bounds prove the smallest gap exceeds 0.0264424 on the reflected tile and 0.0163618 near Fourier.

The earlier 64-direction calculation reproduced the supplied loss of 320 and 633 possible-unbiased edges. The shifted 32-direction proof remains an independent comparison. The finite minimum uses the 64-direction masks. [Directional replay and original counts](edge-results.json)

## Two products are still necessary with free shared-label rejection

Fix those same masks and count safe products in either orientation. Give the checker a free rejection whenever the two candidate cliques share a label. There are 59 disjoint reflected pairs and 24,967 disjoint near-Fourier pairs. The lower bound already follows from the nine and seven deposited disjoint-pair constraints, respectively. For an uncovered pair the Rust verifier tries each choice of opposite labels. It retains a choice only if every cross pair in the growing product is safe. Any feasible product extends at least one of those branches. The two searches exhaust 97 and 213 distinct states. Removing any single constraint in either list restores feasibility on the reduced list. [Reflected constraints](../../../../implementation/code/tests/fixtures/local-witness/reflected.txt) · [Near-Fourier constraints](../../../../implementation/code/tests/fixtures/local-witness/near_fourier.txt) · [Rust replay](../../../../code/docs/local-witness.md)

Each basis reports a bit for whether it hits both sides of product 1. Use that product if either bit is set. Every basis hits one of its sides, so the other basis can supply the opposite side. If both bits are unset, both bases hit both sides of product 2. The Rust check routes the 78 reflected pairs as 33 and 45, and the 48,205 near-Fourier pairs as 23,005 and 25,200. The hit records supply the actual ray indices. [One-bit Lean lemma](TwoProducts.lean) · [Authenticated short PDF](mub-two-region-pairs-replay.pdf)

## Why one product fails on these masks

A certified product L×R must have every cross pair outside the refined possible-unbiased graph. To handle every unordered pair of candidate six-cliques, it must handle (C,C). Thus every candidate C must meet both L and R. On each tile we provide two left candidates A,B. For each of the 36 choices x∈A and y∈B, a listed right candidate consists entirely of labels possibly unbiased to x or y. If x and y belonged to L, that candidate could not meet R. Two right candidates suffice on the reflected tile and seven near Fourier. The lower bound uses all candidate cliques as the task and the pinned 64-direction edge relation as the criterion for a certifiable overlap. Some graph cliques or edges could be unrealizable by actual bases. This accounts for exactly what the count of two measures. [Witness lists](regions.json)

## Continuous coverage and the formal boundary

Two integer replays cover the original tiles. The first bisects all five phases. The second projects onto the first four, takes the union of fifth-phase arcs from the eligible labels and excludes the complement using all six column equations. The larger centered box has a separate five-phase proof. [Continuous proofs, counts, controls and timing](COVERAGE.md) · [Four-dimensional replay](replay_fibers.py)

Lean 4.33.0 checked the six unordered type cases (nine ordered reductions), the semantic two-case exclusion and the conditional quartet-landing theorem. The first two use `propext`, and the landing theorem uses `propext` and `Quot.sound`. Both numerical Lean modes recomputed the candidate lists' type counts and checked every product. Continuous enclosure soundness still needs integration with Mathlib's `CertifiedRay` and edge interfaces. [Two-case proof](TwoProducts.lean) · [Quartet landing](QuartetLanding.lean) · [Existing geometric checker](https://github.com/dbccpage/omega_codex/blob/68bf90c0f9fe2a04ff6f778a1254cb29b6b5d90f/fm/lean/MUB/CoverTreeSoundness.lean#L601-L625)

At $(a,b)=(1/2,0)$ the reference matrix swaps rows 1 and 4 of the Fourier center. Applying that swap to the product ray $(1,i)\otimes(1,\omega,\omega)/\sqrt6$ gives phase turns $(0,7/12,1/3,1/4,1/3,7/12)$. The checker verifies all six column norms in $\mathbb Z[X]/(X^4-X^2+1)$, and the flat amplitudes give standard unbiasedness. The circular sup-distance to the reflected label union is 155/1536 turns and to the near union 5/24 turns. This obstructs a single unchanged label cover in those coordinates. The parameter here is Fourier-equivalent, so it also illustrates how transporting the labels can recover a valid chart. For a hypothetical quartet, one of its six transitions landing in a certified chart would suffice. Universal landing remains open.

## Run the checks

From this directory the following commands use the checked-in data, Python 3.12, a C++17 compiler and Lean 4.33.0.

~~~sh
python -B -O box_products.py
python -B -O ../region_pairs.py
python -B -O test_regions.py
python -B replay_coverage.py
python -B replay_fibers.py
python -B check_lean.py --lean /path/to/lean
~~~

The standalone Rust checker reconstructs the refined masks and checks the stronger minimum and selector with a single command. [Rust instructions](../../../../code/docs/local-witness.md)

The raw label sources are `fm/lean/Math/MUB/dita_torus_lean_slice.json` and `code/rust/math/mub/dita_fourier_tile.json`. The reflected collar comes from `fm/lean/Math/MUB/ReflectedSlices.lean`. All three blob hashes at the research checkout agree with the supplied revision. The edge and cover drivers authenticate the file bytes before use. [Pinned repository](https://github.com/dbccpage/omega_codex/tree/68bf90c0f9fe2a04ff6f778a1254cb29b6b5d90f)
