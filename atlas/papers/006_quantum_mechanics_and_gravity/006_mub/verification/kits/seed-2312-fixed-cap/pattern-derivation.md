# The 215 column patterns over seed 2312

**Statement.** In the normalized four-coordinate chart of Cárdenes Wuttig and Tindall's seed 2312, a third basis unbiased to both references can occur only where
$$
\|u\|_2^2+u_3-\sum_{i\ne3}|u_i|>2^{-52}+2^{-106}.
$$
Every such completion has balanced order-three symmetry on the enclosure terms below. Of the 215 six-colour patterns, 192 are excluded and 23 give a symmetry implication. Eight closed children have no possible pattern. Classification makes a statement about every completion that exists in the pattern.

**Holds on (terms).** The two references are the standard basis and the chart's Hadamard matrix divided by $\sqrt6$. Use the labelled parent branch on its intersection with each child. Rebuild the closed phase bins, their colours and their ordering with CWT at revision `ab10f340db18562797139a8e8cd2abc72aaf9fb4`. The pair tests use CWT's guarded Stage C error bounds. The symmetry tests use its cubic residual and moving-derivative enclosures. The tree and leaf archive have combined SHA-256 `51469cd5125493d5af8f73ff0205b4acf455ee1d1e471fdc056941a20bdcadbc`. Each ordered list of patterns and bin domains also matches the digest inside its leaf. [Seed geometry](../../code/python/ct_seed_geometry.py) · [CWT classification terms](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/TripleClassification/README.md)

**Discharges / extends.** The calculation derives every pattern verdict on these terms. A row-orthogonality argument gives 91 exclusions directly on the closed bins. A search of the graphs of compatible bins gives 101 more. A closed-box calculation followed by a strict contraction classifies the remaining 23. The largest upper bound for a contraction factor is $615729/10^6<1$.

**Counterexamples / excluded scope.** For the Fourier basis, all 60 signed row components pass the feasibility test even with the exact phases on bin faces. Six colours can each have pairwise support and still admit no simultaneous choice. In child `0010`, pattern 9, replacing the proposed moving inverse by the zero matrix preserves its shape, the action and the localized tube. The inverse-defect inequality rejects it. Independent construction of the CWT covers and analytic bounds, and coverage beyond this seed, remain open in the local programme.

**Lean / Rust / receipt pointers.** The new replay is Python with integer arithmetic, guarded Stage C binary64 arithmetic and 160-bit Arb enclosures. The independent seed-geometry replay checks 16 cell enclosures and 32 parent–child side matches. The receipt indexes patterns from zero within each address. [Pattern receipt](pattern-replay.json) · [Replay entry point](check_patterns.py) · [Geometry and side-branch evidence](side-bridge.json)

## Where a completion can occur

Write the parent chart as $\theta=t+rMu$ with $\|u\|_2\le1$. Coordinates are numbered from 1 to 4. All 28 patterns in the eight addresses with third bit zero are excluded. Their pattern tests use the full native child balls. The address records how much of the parent each child must cover.

Let $m$ be the nominal center of one of those children, with $m_i=-1/2$ for a zero bit and $m_i=1/2$ for a one bit. Let $s$ and $r_\ell$ be the deposited child center in phase coordinates and its radius in the shared frame $M$. Put $\varepsilon=2^{-53}$ and $d=M^{-1}(t-s)+rm$. On all eight records the exact rational checks give

$$
h=r_\ell-r(1+\varepsilon)>0,\qquad h^2>d\cdot d .
$$

If $\|u-m\|_2\le1+\varepsilon$, the distance from the corresponding phase point to the actual child center in that frame is $\|d+r(u-m)\|_2\le\|d\|_2+r(1+\varepsilon)<r_\ell$. Thus the entire nominal closed ball of radius $1+\varepsilon$ lies inside the empty child record. The parent and child branches agree on their intersection. The strict containment test for twice this padding fails on address `0000`. [Exact containment check](check_pattern_evidence.py) · [Parent–child identification](../../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/mub6_classification/evidence/b2312/geometry.md#matching-parent-and-child-branches)

For the eight empty children $m_3=-1/2$ and the other three signs are free. The least squared distance to one of their centers is therefore

$$
(u_3+1/2)^2+\sum_{i\ne3}(|u_i|-1/2)^2
=1+\|u\|_2^2+u_3-\sum_{i\ne3}|u_i|.
$$

Any completion must lie strictly outside every one of the eight balls. Comparing with $(1+\varepsilon)^2$ gives the stated inequality. Equivalently,
$u_3(1+u_3)>\sum_{i\ne3}|u_i|(1-|u_i|)+2\varepsilon+\varepsilon^2$.
The sum is nonnegative in the parent chart, so $u_3>\varepsilon$. The geometric exclusion also reaches well into the positive half. For example, $u=(1/2,1/2,1/4,1/2)$ has squared parent norm $13/16$ and squared distance $9/16$ to an empty child center. This bound is in normalized seed coordinates.

## Why row orthogonality eliminates a pattern

Write the dephased columns as $z=(1,e^{2\pi i\phi_1},\ldots,e^{2\pi i\phi_5})$. Their matrix $K$ is unnormalized. For a completing basis $K^*K=6I$, so $KK^*=6I$ as well. Hence for every $r<s$,

$$
\sum_{j=0}^5 z_{rj}\overline{z_{sj}}=0 .
$$

Let $v(z)\in\mathbb R^{30}$ contain the real and imaginary parts of these 15 row products in lexicographic pair order. Given integer weights $a$, let $\ell_a(B)$ be a lower bound on $a\cdot v(z)$ throughout the closed bin $B$. For a pattern with colours $c_0,\ldots,c_5$ and bin lists $\mathcal B_c$, test

$$
\sum_{j=0}^5 \min_{B\in\mathcal B_{c_j}}\ell_a(B)>0 .
$$

Every selection of six columns in those colours then has positive weighted row sum. An orthonormal basis would have weighted row sum zero.

A free phase moves at most one unit on the 192-point grid. A difference of two free phases moves at most two. The endpoints and every interior extremum of sine or cosine are on that grid. The rational trigonometric table encloses each component at a grid point to within $1/16384$. For positive weights the checker takes the component's lower endpoint, and for negative weights it takes the upper endpoint. It sums in integer units of $1/16384$. Linear programming proposed the directions. Substituting a signed coordinate vector suffices for 34 of the 91 patterns. [Integer witnesses](row-separators.json) · [Interval and graph checker](pattern_geometry.py) · [Trigonometric table](../../manuscript/forced-rays/local-replacement/integer_edges.py)

For example, child `1111`, pattern 25 has colours $(4,9,15,19,35,40)$. Take $-\operatorname{Re}(z_0\overline{z_5})$. The six colour minima give the following lower bound on its sum.

$$
\frac{7245-2140-3197+5265+12317-14695}{16384}
=\frac{4795}{16384}>0 .
$$

This single row pair rules out every completing basis in that pattern.

## Why the other decisions follow

**Compatible bins.** Any two columns of the same completion must be orthogonal and must be unbiased to the same chart matrix. Apply the pinned necessary pair tests to every cross-colour bin pair in the pattern. A completing basis selects one bin in each of the six colours and all 15 edges between them. Removing a vertex with no neighbour in some other remaining colour preserves every such selection. After this pruning, branch on one colour and intersect all other domains with the chosen vertex's neighbours. The branches exhaust the possible choices. An empty search excludes a pattern. If a selection survives, all the pruned domains are passed to localization, including bins outside the first selection found. [Stage C pair bounds](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/atlas/stagec.py) · [Search controls](test_patterns.py)

**Symmetry.** Use the real normal-form coordinates of the proposed completion. For a genuine solution, the strong and weak residual norms $s,w$ lie in the closed rectangle given by the colour domains. Round the starting upper endpoints outward to the $2^{-40}$ grid. Split an undecided rectangle into two closed children sharing their midpoint. A rectangle is discharged when it misses the colour enclosure, contradicts a residual bound, or maps wholly inside the proposed tube. In this replay 574 terminal rectangles contradicted a residual bound and 174 lay inside the tube. Together they cover all 23 starting rectangles. [Closed-box checker](pattern_symmetry.py) · [Cubic normal-form estimates](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/TripleClassification/certifier/certifier/normal_form/witness.py)

In the tube, let $d$ be the difference between an exact solution and its image under the proposed order-three action, in the fixed gauge. Both endpoints solve the equations. Integrating their Jacobian along the segment gives $\|d\|\le q\|d\|$ on the moving space. The checked upper bound $q<1$ forces $d=0$. The action fixes the six rays of one basis, has two three-cycles on each of the other two bases, and has multiplicity two for each cube root of unity. [Moving-space implication](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/proof/theorems/TC_triple_classification/family_neighbourhoods/PROOF.md) · [Checked contraction factors](pattern-replay.json)

## Reproduce the result

For the eight exact ball containments and the 91 row proofs, run `python -B check_pattern_evidence.py` in this kit with NumPy installed. The offline checker authenticates all 16 ordered bin-domain lists against their digests in the original leaves and verifies every reported integer row lower bound. It also checks the pinned CWT revision, compares each exclusion or classification with its authenticated leaf, and recounts the methods in the receipt. The full replay below recomputes the graph and symmetry decisions. The compressed domain file contains the JSON preimages regenerated by CWT's `run_cell.setup`. [Offline checker](check_pattern_evidence.py) · [Bin domains](pattern-domains.json.gz) · [Source data licence](../../evidence/ct/b2312/LICENSE)

For all 215 patterns, use Python 3.12, NumPy 2.2.6, SciPy 1.17.0 and python-flint 0.9.0. Supply a NoFourMUBS checkout at the revision above with the certifier, its pinned source files and `proof/seed_atlas/results/seed_atlas_certificate.json.gz` present as original Git bytes. The verifier authenticates these inputs and recomputes the verdict before comparing it with the deposited label. From this kit directory run

```sh
python -X utf8 -B check_patterns.py /path/to/NoFourMUBS --controls --output replay.json
python -B test_patterns.py
```

For one child, add `--cell 0010`. The summarized counts for the full run are 91 row exclusions, 101 graph exclusions and 23 symmetry classifications. The full-seed receipt includes the rejected inverse control.
