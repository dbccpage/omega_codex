# Eight rays at the standard Fourier pair

Jeremy H. Carroll's set consists of six translated Björck rays and two quadratic-phase rays. Grassl's Theorem 2 supplies the count of 48 distinct common unbiased rays and the exhaustiveness of the 16 completing bases. The checker constructs the rays in the exact field $\mathbb Q(12^{1/4},i)$, verifies Fourier unbiasedness and orthonormality, and exhibits eight disjoint bases. Each of the 16 bases meets the selected set exactly once. [Two-page proof, p. 1](../../manuscript/forced-rays/mub-forced-cap-two-page-proof.pdf) · [Grassl, Theorem 2](https://arxiv.org/pdf/quant-ph/0406175v2#page=6) · [Bengtsson et al., equations 22–23](https://arxiv.org/pdf/quant-ph/0610216#page=12)

Run in this directory with Python and SymPy (replayed with 1.14.0).

~~~sh
python check_fourier.py
~~~

The check recovers the 28 off-diagonal overlaps with multiplicities (2, 1, 10, 6, 6, 3), their exact minimum distance $(3\sqrt3-5)/6$ from $1/6$, and the parity obstruction in all 216 selections of one ray from each of three specified completions. Same-ray overlaps equal 1. The permitted gap works on both sides of $1/6$. The numerical radius of a neighborhood of reference matrices is a separate proof task. [Reading edition and next proofs](../../manuscript/forced-rays/README.md)
