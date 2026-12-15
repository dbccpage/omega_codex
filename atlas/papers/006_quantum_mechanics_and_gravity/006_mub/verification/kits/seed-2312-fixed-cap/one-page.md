# One forced ray excludes a fourth basis

Fix two mutually unbiased orthonormal bases in $\mathbb C^d$. Call an orthonormal basis a *completion* if it is unbiased to both. We ask whether two completions can be unbiased to each other.

**Lemma.** Suppose every completion contains a ray in the same set $K$, and every $x,y\in K$ satisfy $|\langle x,y\rangle|^2>1/d$ for unit representatives. Then the fixed pair cannot extend to four mutually unbiased bases.

**Proof.** Given two completions, take a ray in $K$ from each. Their squared overlap exceeds $1/d$. Unbiasedness requires equality on every pair of rays. This one pair rules it out. $\square$

**A single set for three dimension-six seeds.** In the labelled chart fix the first phase of a flat ray to zero. In units of $1/192$ turn, take the closed box $K$ with circular center $(128,14,0,126,114)$ and half-widths $h=(15,15,29,13,11)$. For two rays in $K$, their wrapped phase differences satisfy $\delta_0=0$ and $|\delta_j|\le 2\pi(2h_j/192)$. By $\cos t\ge 1-t^2/2$,
$$
|\langle x,y\rangle|^2
\ \ge\ \frac{1}{36}\left(6-2(22/7)^2\sum_{j=1}^5(2h_j/192)^2\right)^2
\ =\ \frac{2413658641}{12745506816}\ >\ \frac16 .
$$
The quantity in parentheses is positive.

For the other hypothesis, use the Cárdenes Wuttig–Tindall whole-seed cover of possible rays. Discard only closed bins wholly inside the tested box. In the remaining graph, each vertex covers a cluster too small to contain two orthogonal rays, and the edges retain every possible orthogonality between clusters. A completion avoiding the box would give a six-clique. Here are the exhaustive counts.

| Seed | Tested box | Outside vertices | Outside six-cliques |
| --- | --- | ---: | ---: |
| 2312 | Original | 551 | 0 |
| 2343 | Original | 916 | 0 |
| 2206 | Enlarged | 709 | 0 |

The original half-widths $(8,8,22,6,4)$ are coordinatewise smaller, so a hit there also hits $K$. This proves the lemma's two hypotheses on all three seed regions, on the cover and arithmetic terms of the replay. On seed 1912 the enlarged-box graph still has a six-clique. A proof for all reference pairs would need a witness covering those remaining cases. [Graph receipts and checks](README.md)
