# A quantitative witness for the entire Fourier family

## MUB-29 · A cross overlap separates two completing bases

**Statement** Let $H$ be a normalized member of the order-six Fourier family. For any two orthonormal bases $B=(b_i)$ and $C=(c_j)$ individually unbiased to $I$ and $H$, there are indices $i,j$ with

$$
\left|\,|\langle b_i,c_j\rangle|^2-\frac16\,\right|>\frac1{40{,}000}.
$$

**Holds On (Terms)** Complex dimension six, normalized ray representatives, the closed Fourier–Diţă parameter partition and its matching ray-to-label verification. The checker represents each basis by six label indices in its column order. The geometric proof supplies those labels for actual rays.

**Discharges / Extends** The diagram is parameter $\to$ active tile $\to$ six labels per basis $\to$ an omitted possible-unbiased edge $\to$ its two original column indices. The imported Cárdenes Wuttig–Tindall classification supplies a Fourier-family transition in every triple. Applying this theorem to that reference pair in a hypothetical quartet contradicts the required cross overlaps. The product construction gives three bases, so $N(6)=3$ on the classification terms.

**Counterexamples / Excluded Scope** At $(1/2,0)$ an unbiased ray misses both of the original local label unions in their fixed coordinates. This obstructs using either local label list unchanged over the torus. The global argument below transports the actual bases and then uses the labels of the resulting tile. An end-to-end Lean proof still needs the full geometric certificate and the imported classification.

**Lean / Rust / Receipt Pointers** [Indexed clique lemma](ForcedRay.lean) · [Rust selector and quantitative audit](../../../../../code/rust/math/mub/n6_dita_witness.rs) · [Closed partition and computation](../../../implementation/lean4/dita_torus_global_cover.json) · [Run record](fourier-witness-replay.md) · [Cárdenes Wuttig–Tindall, Theorem 3 and Supplementary Proposition S.7](https://arxiv.org/abs/2611.06917) · [Jaming et al., Theorem 1.4](https://arxiv.org/pdf/0902.0882v2#page=5)

### The index is a graph witness

For dimension $d$, fix a symmetric relation on labels recording possible orthogonality and another symmetric relation recording possible compatibility of two rays. Suppose the cover assigns each physical ray to a label, with orthogonality implying an orthogonality edge. A completing basis gives a $d$-clique. If every two candidate $d$-cliques have an absent cross compatibility edge, take its positions in the original lists. A gap certified uniformly over the product of those two labels holds for the associated physical rays. This is `ForcedRay.crossGapOfCliques`. In complex dimension $d$, compatibility for a proposed error $\eta$ means a squared cross overlap within $\eta$ of $1/d$.

In dimension six dephase a flat ray as $(1,e^{2\pi i\phi_1},\ldots,e^{2\pi i\phi_5})/\sqrt6$. The unnormalized overlap is the sum of the six phasors of the phase differences. Integer lower and upper square roots bound the sine and cosine endpoints on the $1/1024$-turn grid. Include all intervening extrema. With $S=2^{28}$, the interval for the squared modulus has integer endpoints $l,h$ in units of $S^2$. The signed lower bound on the normalized gap is

$$
\frac{\max(l-6S^2,6S^2-h)}{36S^2}.
$$

Every omitted compatibility edge, including diagonals, clears $1/40{,}000$. A leaf's stored margin belongs to the ray exclusion and partition checks. The cross-overlap gap is computed separately. The reported independent check covered 3,007,008 label pairs, 1,495,225 omitted unbiased edges and all 725 active graphs. Its smallest bound was $68142414119905/2594073385365405696$. `cross_indices` validates both ordered clique records and scans at most 36 entries for the first absent cross edge.

### A short transport argument, including the seams

In turn coordinates write the unnormalized reference as

$$
F^T(a,b)=\begin{pmatrix}F_3&DF_3\\F_3&-DF_3\end{pmatrix},\qquad
D=\operatorname{diag}(1,e^{2\pi ia},e^{2\pi ib}).
$$

Swapping the upper and lower row with the same qutrit index changes the sign of the corresponding phase in the right block. This gives the translations $(1/2,0)$ and $(0,1/2)$. Cycling the last three columns gives $(1/3,-1/3)$ modulo one. They generate $\Lambda=\mathbb Z(1/2,0)+\mathbb Z(-1/6,1/6)$. Permuting the entries of $D$ and dividing by its first phase gives the linear maps $(a,b)\mapsto(b,a)$ and $(a,b)\mapsto(-a,b-a)$. The same row permutations on both blocks of $F_3$ are compensated by column permutations and phases because each permutation of three indices has the form $r\mapsto c\pm r$ modulo three. Conjugating all vectors and reversing Fourier column indices gives $(a,b)\mapsto(-a,-b)$.

Minimize $q(a,b)=a^2-ab+b^2$ over the translates of a parameter point by $\Lambda$. A minimizer exists because $q$ is positive definite and the lattice is discrete. The linear maps above preserve $q$ and $\Lambda$. Reorder the three real numbers $(0,a,b)$ and subtract their median. Negate and exchange the last two coordinates if needed, to arrange $a\le0$ and $a+b\ge0$. Minimality still holds. In particular

$$
0\le q(a+1/6,b-1/6)-q(a,b)=\tfrac12(a-b)+\tfrac1{12},
$$

so $b-a\le1/6$. The three inequalities describe the closed fundamental triangle. Ties in the nearest-lattice choice and on the tree splits are allowed.

Apply each row operation and each conjugation to *both* completing bases. Column phases and permutations on $H$ preserve the set of reference rays. Swapping the two references in normalized coordinates gives $H^*$ by a common unitary and then $H^{\mathsf T}$ by conjugation. These operations preserve the squared cross overlaps and the positions of the two completing bases' columns. The strict gap therefore transports back. Transporting the entrywise perturbation collar also uses $3/2000>\sqrt2/1000$.

### What the compression measures

For each of the two published refined 64-direction graphs, count safe label products used in either orientation to witness every pair of candidate six-cliques. Give shared-label pairs free rejection. The same two products still suffice, and the disjoint-pair constraints rule out a single product. Each basis sends one bit saying whether it meets both sides of product 1. If either bit is set, use product 1. Otherwise use product 2. Separate hit records supply the actual ray indices. [Products, witness records and fixed-mask lower bounds](region-pairs/README.md)

For a tile with $n$ labels, the products $\{u\}\times\{v: (u,v)\text{ is absent}}$ give an upper bound of $n$ under the same counting convention. The largest deposited tile has 217 labels. This leaves the individual optima away from the two published tiles open. Distinct products, selector bits, ray-index records, certificate bytes and verification time measure different tasks. To count fresh glyphs in $S(n)$, the comparison must also specify the inherited glyph inventory and permitted constructions.
