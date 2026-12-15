# Using topology to reveal all mutually unbiased bases in dimension six

Full reading edition of the uploaded 34-page PDF. The author text, theorem statements, references and supplementary proofs are included. The matching arXiv v1 HTML supplies the mathematical markup and figures. The 82 bibliography numbers and supplementary section headings follow the uploaded PDF. The arXiv rendering supplies the equation and section anchors. [Typeset PDF](https://arxiv.org/pdf/2611.06917v1) · [Paper Ripper review](5_dissection.md)

PDF SHA-256 `2937fd8fd16e4db5c9d93ad9e6889edb4a6b9dbdf3bb2a2e9f0ee7c3f4d5f69b`.

| Source passage | Typeset page |
| --- | ---: |
| Main theorems and seed geometry | [2](https://arxiv.org/pdf/2611.06917v1#page=2) |
| Classification and no fourth basis | [5](https://arxiv.org/pdf/2611.06917v1#page=5) |
| Methods | [7](https://arxiv.org/pdf/2611.06917v1#page=7) |
| References | [11](https://arxiv.org/pdf/2611.06917v1#page=11) |
| Supplement and verification table | [14](https://arxiv.org/pdf/2611.06917v1#page=14) |
| Seed cover and quartet exclusion | [20](https://arxiv.org/pdf/2611.06917v1#page=20) |
| Triple classification | [24](https://arxiv.org/pdf/2611.06917v1#page=24) |
| Finite classification certificate | [31](https://arxiv.org/pdf/2611.06917v1#page=31) |
| Fourier vanishing | [32](https://arxiv.org/pdf/2611.06917v1#page=32) |
| Constellations | [34](https://arxiv.org/pdf/2611.06917v1#page=34) |

Mateo Cárdenes Wuttig Email: mateo.cardeneswuttig@yale.edu Affiliation: Department of Applied Physics, Yale University, New Haven, Connecticut 06520, USA Affiliation: Yale Quantum Institute, Yale University, New Haven, Connecticut 06520, USA Joseph Tindall Affiliation: Center for Computational Quantum Physics, The Flatiron Institute, 162 5th Avenue, New York, New York 10010, USA

5 November 2026 (uploaded PDF)

###### Abstract

Mutually unbiased bases (MUBs) describe complementary quantum measurements: certainty in one basis gives no information about the others. In dimension six, triples of MUBs are known, but whether a fourth basis could exist remained unresolved for over three decades. OpenAI recently reported a proof that none exists. Here we use the topology of the space of complex Hadamard matrices, which describe transitions between MUBs, to characterize all sets in dimension six. We prove that every mutually unbiased triple belongs to a two-parameter family or is a single isolated triple built from the Fourier matrix. Since none of them extend to a fourth basis, this also proves that no four MUBs exist. Our proof rests on a new topological result that all order-six complex Hadamard matrices except Tao’s form a connected space. Connectedness reduces the classification of triples to finitely many overlapping four-dimensional phase balls. We certify with interval arithmetic that these balls cover the space and for every pair of MUBs represented in a ball, we then determine all third bases that extend it. Dimension six is now the first non-prime-power dimension in which all sets of MUBs are classified.

## I Introduction

![Figure 1](figures/figure-1.png)

Figure 1: Schematic structure of our topological proof, which classifies all MUBs in dimension six. a, Four phases $\theta$ fix a dephased $3\times 3$ corner, which can be completed to a Hadamard matrix when the reconstruction invariant $R(\theta)$ is positive. These strict seeds form the region $\Omega=\{\theta:R(\theta)>0\}$, bounded by $R=0$. Explicit paths such as $\theta_{c}$ (see Eq. [8](https://arxiv.org/html/2611.06917v1#S2.E8)) join all local maxima of $R$ (blue points), so $\Omega$ is connected. b, The continuous reconstruction $f_{+}(\theta)$ maps $\Omega$ to Hadamard classes, sending all maxima to one class (blue point). Adding the Fourier matrix $F_{6}$ (green point) gives the connected space $\mathcal{X}$ of all non-Tao Hadamard matrices. c, We cover $\mathcal{X}$ with the image of $2{,}775$ overlapping phase balls, each certified to lie strictly inside $\Omega$, together with a separate chart for $F_{6}$ (green). In each ball, we rule out a triple through a graph search for six mutually orthogonal candidate vectors and local exclusion tests, or we prove that every triple has an order-three symmetry. These symmetric triples are exactly the known types: the two-parameter family (green patch) and the isolated Fourier triple (green point). This approach covers all MUB sets in dimension six, and since the known triples cannot be extended to a quartet, no four MUBs exist.

How many quantum measurements can be complementary, and what forms do they take? Mutually unbiased bases (MUBs) answer this question mathematically. Two orthonormal bases $\mathcal{A}=\{|a_i\rangle\}$ and $\mathcal{B}=\{|b_j\rangle\}$ in $\mathbb{C}^{d}$ are mutually unbiased when

$$
\left|\langle a_i\mid b_j\rangle\right|^{2}=\frac{1}{d}\quad\text{for all }i,j.\tag{1}
$$

Preparing a state in one basis then gives equal probabilities for every outcome of the other measurement basis. MUBs connect this form of complementarity \[[1](#ref-1), [2](#ref-2)\] to state reconstruction \[[3](#ref-3)\], uncertainty relations \[[4](#ref-4)\], quantum key distribution \[[5](#ref-5)\], and entanglement tests \[[6](#ref-6)\]. They are closely tied to complex Hadamard matrices, which describe the transitions between different MUBs \[[7](#ref-7), [8](#ref-8)\].

The largest number of MUBs, $N(d)$, determines how many perfectly complementary measurements a $d$-level quantum system supports. At most $d+1$ are possible, and *complete sets* attaining this bound allow full quantum state reconstruction and exist whenever $d$ is prime or a power of a prime \[[3](#ref-3), [9](#ref-9), [10](#ref-10), [11](#ref-11)\]. Dimension six is the smallest dimension that is not a prime power. Tensor products of MUBs in dimensions two and three give three bases in $\mathbb{C}^{6}\cong\mathbb{C}^{2}\otimes\mathbb{C}^{3}$ \[[10](#ref-10)\], which have been realized with single photons using polarization and three orbital-angular-momentum modes \[[12](#ref-12)\]. In 1991, Zauner conjectured that three MUBs is the maximum in dimension six \[[13](#ref-13), [14](#ref-14)\], a question that remained open for decades \[[15](#ref-15), [16](#ref-16), [13](#ref-13), [14](#ref-14), [17](#ref-17), [18](#ref-18)\].

Most attempts to resolve this conjecture start from a pair of bases, represented by a $6\times 6$ complex Hadamard matrix, and ask whether it is compatible with a third or fourth basis. Many families of such matrices are known \[[19](#ref-19), [20](#ref-20), [21](#ref-21), [22](#ref-22), [23](#ref-23), [24](#ref-24), [25](#ref-25), [26](#ref-26)\], and several have been excluded from participating in three or four MUBs. Grassl ruled out quartets containing the standard and Fourier bases \[[27](#ref-27)\], and Jaming *et al.* extended this to the whole two-parameter Fourier family \[[28](#ref-28)\]. Tao’s isolated matrix does not even admit a third basis \[[29](#ref-29)\], and triples of product bases admit no fourth \[[30](#ref-30), [31](#ref-31), [32](#ref-32)\]. Further work has constrained the structure any quartet must have \[[33](#ref-33), [34](#ref-34), [35](#ref-35), [36](#ref-36), [37](#ref-37), [38](#ref-38), [39](#ref-39)\], and a wide range of analytical and numerical approaches has been explored \[[40](#ref-40), [41](#ref-41), [42](#ref-42), [43](#ref-43), [44](#ref-44), [45](#ref-45), [46](#ref-46), [47](#ref-47), [48](#ref-48), [49](#ref-49), [50](#ref-50), [51](#ref-51), [52](#ref-52), [53](#ref-53), [54](#ref-54), [55](#ref-55), [56](#ref-56), [57](#ref-57), [58](#ref-58), [59](#ref-59)\], including for smaller sets of mutually unbiased vectors known as *constellations* \[[60](#ref-60)\].

None of these results rule out a fourth basis in general \[[61](#ref-61)\]. However, every known triple belongs to one of two types, a two-parameter family and a single isolated triple built from the Fourier matrix \[[50](#ref-50), [62](#ref-62)\]. Both cannot be extended to four MUBs because they are related by a matrix in the Fourier family \[[28](#ref-28)\]. Matolcsi, Matszangosz, Varga and Weiner searched numerically for triples, found only these two types, and conjectured that no others exist \[[63](#ref-63)\], which would also imply Zauner’s conjecture that no four MUBs exist \[[13](#ref-13), [14](#ref-14)\].

Recent months have seen rapid progress on mutually unbiased bases, much of it assisted by AI \[[64](#ref-64), [65](#ref-65), [66](#ref-66), [67](#ref-67)\]. It was recently proved that every order-six complex Hadamard matrix can be reconstructed algebraically from just four phases \[[64](#ref-64)\], building on Szöllősi’s original construction \[[68](#ref-68)\], and larger sets of MUBs than previously known were constructed \[[65](#ref-65)\], including five in dimension twelve, where earlier numerical searches had failed \[[69](#ref-69)\]. Most recently, OpenAI reported a computer-assisted proof that at most three MUBs exist in dimension six \[[70](#ref-70)\]. Their proof covers all Hadamard matrices with balls around nine phases and uses floating-point interval bounds and a graph search inside each ball to exclude a fourth basis. It does not use results on the known Hadamard families and leaves the triplet classification question open.

Here, we classify all sets of MUBs in dimension six up to standard equivalence. Mutually unbiased pairs are given by our reconstruction of order-six complex Hadamard matrices, including pairs that admit no third basis. For triples, we prove the conjecture of Matolcsi, Matszangosz, Varga and Weiner \[[63](#ref-63)\]: every triple is equivalent either to a member of the two-parameter family or to the isolated Fourier triple \[[50](#ref-50), [62](#ref-62)\], which also proves that no four MUBs can exist \[[13](#ref-13), [14](#ref-14), [28](#ref-28)\]. Dimension six thus becomes the first non-prime-power dimension in which all sets of MUBs are classified.

Our proof, sketched in Fig. [1](https://arxiv.org/html/2611.06917v1#S1.F1), rests on the topology of the space of complex Hadamards. First, we simplify our earlier reconstruction \[[64](#ref-64)\] and show that every order-six complex Hadamard matrix except Tao’s can be built from four phases, with the Fourier matrix $F_{6}$ reached as a limit. We then prove that the region of phases on which this reconstruction applies is topologically connected, and so is the space of all non-Tao Hadamard matrices. By connectedness, a finite union of closed balls is the whole space as soon as every boundary point of each ball lies in the interior of another. We use $2{,}775$ balls in the four phase coordinates, plus one additional chart around $F_{6}$, and use interval arithmetic to verify that every triple whose second basis lies in a ball is of a known type. Since Tao’s matrix admits no third basis \[[29](#ref-29)\], this completes the classification of all triples. Finally, we show that our results also give an analytical proof of the Fourier-vanishing conjecture of Matolcsi, Ruzsa and Weiner \[[71](#ref-71)\], for which OpenAI recently reported a computer-assisted proof \[[72](#ref-72)\].

The reconstruction and the connectedness of the space are formalized in Lean \[[73](#ref-73)\]. The cover and the exclusion of quartets in each ball are verified by two independent interval-arithmetic checkers, in Arb and Julia, and Lean proves that these ball certificates then exclude four MUBs. The triple classification, meanwhile, is verified by a single certifier in Arb and exact arithmetic.

Inside each ball, we use the graph-search tests introduced in OpenAI’s proof \[[70](#ref-70)\] to certify where the vectors of a further basis can lie. We reprove the inequalities behind them in Lean, so our proof is logically independent of theirs and relies on none of their certificates \[[70](#ref-70), [72](#ref-72)\].

## II Covering all Hadamard matrices

A set of MUBs can be written as a set of unitary matrices, with each matrix representing one basis and its columns the basis vectors. A complex Hadamard matrix of order $d$ is a $d\times d$ matrix $H$ with entries of unit modulus, $|H_{ij}|=1$, and orthogonal columns, $H^{\dagger}H=dI_{d}$ \[[8](#ref-8), [19](#ref-19)\]. Two bases $A$ and $B$ are then mutually unbiased, in the sense of Eq. ([1](https://arxiv.org/html/2611.06917v1#S1.E1)), exactly when $\sqrt{d}\,A^{\dagger}B$ is a complex Hadamard matrix. Applying the same unitary to every basis preserves unbiasedness, so without loss of generality we take the first basis to be the identity $I_{6}$. Every mutually unbiased pair then has the form $\{I_{6},H/\sqrt{6}\}$ and every triple the form

$$
\{I_{6},\,H/\sqrt{6},\,K/\sqrt{6}\}\,,\tag{2}
$$

where $H$, $K$ and $H^{\dagger}K/\sqrt{6}$ are complex Hadamard matrices.

A hypothetical quartet of MUBs (which we will prove does not exist) can be written as $\{I_{6},H/\sqrt{6},K/\sqrt{6},L/\sqrt{6}\}$, where $L$, $H^{\dagger}L/\sqrt{6}$ and $K^{\dagger}L/\sqrt{6}$ are also Hadamard. We call the pair $(I_{6},H/\sqrt{6})$ *extendable* if such $K$ and $L$ exist. If $H$ is extendable, any member of its equivalence class is, and the converse also holds. Two Hadamard matrices are *equivalent*, written $H^{\prime}\sim H$, if one can be obtained from the other by permuting rows and columns and multiplying them by phases. This means that they lie in the same equivalence class, $H^{\prime}\in[H]$, where $[H]$ is the set of all Hadamard matrices related to $H$ by such operations. Likewise, two sets of MUBs are equivalent if they are related by a common unitary, by rephasing and permuting the vectors within each basis, and by permuting the bases.

### II.1 Minimal four-phase reconstruction

![Figure 2](figures/figure-2.png)

Figure 2: Visualization of the reconstruction invariant $R(\theta)$ and its maxima over the four-seed space $\mathrm{\mathbb{T}}^{4}$. The large torus $\mathrm{\mathbb{T}}^{2}_{12}$ retains the first two seed phases. The smaller torus $\mathrm{\mathbb{T}}^{2}_{34}$ resolves the other two angles at fixed $(\theta_{1}/\alpha,\theta_{2}/\alpha)$ with $\alpha=\arccos(1/4)$. Blue circles mark the 18 seeds which maximize $R(\theta)$ with $R_{\rm max}=3^{13}/2^{12}$. In the projection to $\mathrm{\mathbb{T}}^{2}_{12}$, some of them overlap. Dotted outlines correspond to coordinates on the other side of the tori. The large surface shows $M=\max_{\theta_{3},\theta_{4}}(R/R_{\max})$, while the small surfaces shows $R/R_{\max}$, where gray regions correspond to $R\leq 0$. Both share the same colorbar.

We write the complex Hadamard matrix $H$ in block form $H=\left(\begin{smallmatrix}E&B\\ C&D\end{smallmatrix}\right)$ with $3\times 3$ submatrices. We are free to dephase $H$ such that the entries of the first row and column are unity. The top left corner then leaves us with four free phases:

$$
E(\theta)=\begin{pmatrix}1&1&1\\ 1&e^{{\rm i}\theta_{1}}&e^{{\rm i}\theta_{2}}\\ 1&e^{{\rm i}\theta_{3}}&e^{{\rm i}\theta_{4}}\end{pmatrix}.\tag{3}
$$

This *seed* $\theta=(\theta_{1},\theta_{2},\theta_{3},\theta_{4})$ lies in $\mathrm{\mathbb{T}}^{4}=\mathrm{\mathbb{T}}^{2}_{12}\times\mathrm{\mathbb{T}}^{2}_{34}$, where $\mathrm{\mathbb{T}}=\{z\in\mathbb{C}:|z|=1\}$. We recently proved \[[64](#ref-64)\] that a representative of every complex $6\times 6$ Hadamard matrix can be built from an appropriate seed and a finite choice of algebraic completions, and that, except for Tao’s matrix and a single Karlsson matrix, solving one quadratic and one cubic equation suffices to reconstruct those matrices. Here we simplify this four-phase construction further.

##### The reconstruction invariant $R$.

For a fixed corner $E$, orthogonality requires a block $B$ with entries of magnitude one and $BB^{\dagger}=6I_{3}-EE^{\dagger}$. This, however, does not determine the equivalence class of $B$ uniquely. To distinguish this, we use the complex invariant

$$
\Psi(B)=\frac{\operatorname{perm}(B)\det(B)^{2}}{\prod_{j,k}B_{jk}},\tag{4}
$$

where $\operatorname{perm}$ denotes the permanent and $\operatorname{det}$ the determinant. This quantity is unchanged by rephasing or permuting the rows or columns of $B$. From the initial seed $E$, the formulas in the Methods section define three real quantities $g,\eta,\chi$, which satisfy $g=|\det B|^{2}$, $\eta=|\operatorname{perm}B|^{2}$ and $\chi=-2\operatorname{Re}\Psi(B)$ for every $B$. Thus $E$ fixes both the real part and the absolute value of $\Psi(B)$, with $|\Psi(B)|^{2}=g^{2}\eta$. We now define

$$
R(\theta)=4g^{2}\eta-\chi^{2},\tag{5}
$$

which is a trigonometric polynomial in the four seed phases. Permuting the rows or columns of $E$ and dephasing leaves $R$ unchanged. For a strict seed with $R(\theta)>0$, the imaginary part of $\Psi(B)$ has fixed nonzero magnitude but undetermined sign, giving two conjugate values $\Psi_{\pm}=(-\chi\pm{\rm i}\sqrt{R(\theta)})/2$. Their squared separation is then

$$
R(\theta)=|\Psi_{+}-\Psi_{-}|^{2}=4\bigl(\operatorname{Im}\Psi(B)\bigr)^{2}.\tag{6}
$$

For a strict seed $\theta$, the reconstruction in the Methods section realizes both values and shows that each determines $B$ up to column phases and permutations. Choosing the complex conjugate $\Psi(C)=\overline{\Psi(B)}$ fixes $C$ up to row phases and permutations, while orthogonality uniquely forces the last block $D=-CE^{\dagger}(B^{\dagger})^{-1}$. This conjugate pairing guarantees that $D$ has unit-modulus entries, completing the Hadamard matrix. In the following, we write $H_{+}(\theta)$ for the block completion with corner $E(\theta)$ obtained by choosing $\Psi(B)=\Psi_{-}$ and $\Psi(C)=\Psi_{+}$.

##### Which Hadamard matrices are reached by a strict seed completion.

The Fourier matrix $F_{n}$ is defined through its entries $(F_{n})_{jk}=e^{2\pi{\rm i}jk/n}$ for $j,k=0,\ldots,n-1$. Every order-six Hadamard matrix not equivalent to $F_{6}$ has a strict corner $E$ with $R>0$ (SM Proposition [S.5](https://arxiv.org/html/2611.06917v1#Thmproposition5)), while $F_{6}$ has $R=0$ at every corner. At a strict corner, both sides $B$ and $C$ carry one of the two distinct, complex-conjugate roots $z_{\pm}$ of the quadratic $z^{2}-\frac{\chi}{g}z+\eta=0$, so their labels are either conjugate, $\Psi(C)=\overline{\Psi(B)}$ (matched), or equal. Equal labels occur only for Tao’s matrix (SM Proposition [S.4](https://arxiv.org/html/2611.06917v1#Thmproposition4)).

Suppose a matrix $M$ has a strict corner with equal labels. We show in SM Proposition [S.4](https://arxiv.org/html/2611.06917v1#Thmproposition4) that $M$ must then contain a $3\times 3$ Hadamard subblock. The only order-six Hadamard matrices with such a subblock are, up to equivalence, Tao’s matrix and the two Fourier families. Every strict corner of a Fourier-family matrix is matched, so $M$ is equivalent to Tao’s matrix.

It remains to fix the orientation of a matched completion. Exchanging both block rows and both block columns replaces the horizontal side $B$ by $C$, which reverses the sign of $\operatorname{Im}\Psi(B)$ and preserves $R>0$. After dephasing, the opposite corner therefore represents the same class with the $H_{+}$ orientation. This leads us to the following theorem:

###### Theorem 1 (Minimal four-phase reconstruction).

For every strict seed $\theta$, the matched completion $H_{+}(\theta)$ exists and is unique up to equivalence, and its class depends continuously on $\theta$. Every complex Hadamard matrix of order six outside the equivalence classes of Tao’s matrix and $F_{6}$ is equivalent to $H_{+}(\theta)$ for some strict seed $\theta$.

Theorem [1](https://arxiv.org/html/2611.06917v1#Thmtheorem1) is proved in SM Sec. [1](https://arxiv.org/html/2611.06917v1#A0.SS6). The reconstruction reaches the whole three-dimensional Karlsson family \[[74](#ref-74), [24](#ref-24)\] with $F_{6}$ as a limit \[[64](#ref-64)\]. Note that $\theta\mapsto[H_{+}(\theta)]$ is not an injective construction, because different strict seeds can produce equivalent Hadamard matrices.

### II.2 Connectedness of non-Tao Hadamard matrices

Write $\mathcal{X}=\mathcal{H}_{6}\setminus\{[\mathcal{T}]\}$ for the set of equivalence classes of order-six Hadamard matrices other than Tao’s matrix $\mathcal{T}$, where $\mathcal{H}_{6}$ contains all order-six Hadamard equivalence classes. Two classes are close if they have representatives with nearly equal phases. An explicit distance metric between two equivalence classes is defined in the Methods in Eq. [27](https://arxiv.org/html/2611.06917v1#S5.E27). A space is *connected*, in the topological sense, if it cannot be divided into two nonempty, disjoint open subsets. Equivalently, its only subsets that are both open and closed are the empty set and the set itself.

###### Theorem 2 (Connectedness).

The space $\mathcal{X}$ of non-Tao order-six Hadamard classes is connected.

We first prove that the strict seeds form a connected region $\Omega=\{\theta:R(\theta)>0\}$. Consider any connected component of $\Omega$. Its closure in the phase torus $\mathbb{T}^{4}$ is compact, so $R$ attains a maximum there. This maximum is positive and cannot occur on the boundary, where $R=0$. It therefore occurs inside the component and is a positive local maximum of $R$. Thus every connected component of $\Omega$ contains at least one positive local maximum.

There are exactly eighteen such maxima (SM Proposition [S.1](https://arxiv.org/html/2611.06917v1#Thmproposition1)), all related by row and column permutations of the corner followed by dephasing. They are shown explicitly in Fig. [2](https://arxiv.org/html/2611.06917v1#S2.F2). One such maximal corner is produced by the seed

$$
\theta^{*}=(\alpha,2\alpha,-\alpha,-2\alpha)\,,\tag{7}
$$

where $\alpha=\arccos(1/4)$, giving $R_{\max}=3^{13}/2^{12}$. We join these eighteen seeds by explicit paths along which $R$ stays positive. Each path moves the four corner phases from a maximum to one of nine closed curves on which $R=256$. One of these curves is parametrized by

$$
\theta_{c}(\varphi)=(\varphi,\varphi+\pi,\varphi+\pi,\varphi)\pmod{2\pi}\,,\tag{8}
$$

where $0\leq\varphi\leq 2\pi$. Its nine distinct images under row and column permutations followed by dephasing meet at real corners with entries $\pm 1$. These joins connect all nine curves and therefore all eighteen maxima while $R$ remains positive. The path formulas, their strict positivity and the full joining argument are given in SM Sec. [1a](https://arxiv.org/html/2611.06917v1#A0.SS6.SSS1). Since every component contains a maximum and all maxima have been joined, $\Omega$ is connected. The continuous reconstruction $f_{+}(\theta)=[H_{+}(\theta)]$ therefore has a connected image $\mathcal{A}=f_{+}(\Omega)$.

We can connect the Fourier class (where $R=0$) to this connected image via the continuous Hadamard family

$$
H(t)=\begin{pmatrix}F_{3}&F_{3}\\ F_{3}D(t)&-F_{3}D(t)\end{pmatrix},\tag{9}
$$

where $D(t)=\operatorname{diag}(1,e^{{\rm i}t},1)$ and $0\leq t\leq\pi/2$. For $t>0$, the side-label calculation in SM Sec. [1b](https://arxiv.org/html/2611.06917v1#A0.SS6.SSS2) gives $[H(t)]\in\mathcal{A}$. At $t=0$, $H(0)=F_{2}\otimes F_{3}\sim F_{6}$. This path attaches $[F_{6}]$ to $\mathcal{A}$, so $\mathcal{A}\cup\{[F_{6}]\}$ is path connected.

Tao’s class is isolated and distinct from $[F_{6}]$ \[[8](#ref-8), Lemma 3.3 and Sec. 5.6.4\], so it cannot belong to the connected set $\mathcal{A}\cup\{[F_{6}]\}$ but, by Theorem [1](https://arxiv.org/html/2611.06917v1#Thmtheorem1), all other equivalence classes do. Thus we can identify $\mathcal{X}=\mathcal{A}\cup\{[F_{6}]\}$, proving Theorem [2](https://arxiv.org/html/2611.06917v1#Thmtheorem2).

### II.3 Phase-ball coverage

![Figure 3](figures/figure-3.png)

Figure 3: Phase-ball coverage in seed space. We fix the maximizing seed $(-\alpha,-2\alpha,-2\alpha,2\pi-4\alpha)$, with $\alpha=\arccos(1/4)$, as the reference (purple stars). The tori show the $2{,}775$ stored four-dimensional seed balls projected onto $(\theta_{1},\theta_{2})$ and $(\theta_{3},\theta_{4})$, respectively. The larger plots show coverage near the maximizing seed. Color represents the number of overlapping balls $N_{\theta}$. Gray (in the tori) and white (in the plots) indicate zero. The lower inset shows all $n=4$ balls in the plotted collection that cover the fixed seed in four dimensions, projected as blue ellipses. Dots mark their centers, and lines extend to their boundaries. The upper inset shows the distribution of phase ball radii $r_{j}$.

Connectedness now lets us prove global statements about order-six Hadamard matrices from local statements on overlapping regions of Hadamard classes. We build closed regions of classes by reconstructing matrices as their four seed parameters vary, and on each region we certify a local statement: that every triple inside is of a known type, or that no quartet exists. We then verify that interior parameter points produce open sets of classes, and that every class on the boundary of one region is also represented by an interior point of another. The union $W$ of the regions, with their complex conjugates, transposes and conjugate transposes, is therefore open, and as a finite union of closed sets it is also closed. Since $\mathcal{X}$ is connected, a nonempty $W$ must equal $\mathcal{X}$, so the statements certified on each region hold throughout $\mathcal{X}$.

##### Seed balls.

For each region $j$, we choose a central seed $\theta^{(j)}\in\Omega$, a vector of four corner angles. We vary these angles by adding $M_{j}w$, where $w\in\mathbb{R}^{4}$ contains four real displacement parameters and the fixed invertible $4\times 4$ matrix $M_{j}$ sets the directions and scales of these changes. Allowing $w$ to have Euclidean length at most $r_{j}>0$ gives the closed ellipsoid

$$
B_{j}=\{\theta^{(j)}+M_{j}w:\|w\|_{2}\leq r_{j}\}\subset\Omega,\tag{10}
$$

which we call a *seed ball*, with $w=0$ giving its center. Since $\Omega$ is open, every sufficiently small seed ball lies inside it. We choose $r_{j}$ accordingly and certify $B_{j}\subset\Omega$ by showing that $\operatorname{Im}\Psi(B)$ keeps one sign throughout the closed ball, so that $R=4(\operatorname{Im}\Psi)^{2}>0$ there. The same certificate shows that the matched completion exists throughout the ball with a fixed orientation. Using interval arithmetic, we then bound the reconstructed matrices over the whole closed ball, including its boundary, so that a single local test applies to the entire family (Methods). Different corners can represent the same Hadamard class, so covering $\mathcal{X}$ does not require every equivalent seed to lie in a stored ball.

Figure [3](https://arxiv.org/html/2611.06917v1#S2.F3) illustrates the arrangement of the certified seed balls through projections onto the two pairs of corner phases, with enlarged views around a maximum of $R$. The gaps in these projections need not leave Hadamard classes uncovered, because an equivalent corner can represent the same class inside a certified ball. Most of the $2{,}775$ stored balls have parameter radii $\frac{1}{10}$ or $\frac{1}{8}$ radians.

##### The neighbourhood of $F_{6}$.

The Fourier matrix needs its own phase ball. Its corners all have $R=0$, so no strict seed ball contains it. We therefore add a chart through $F_{6}$ whose coordinates are three shifted corner phases and $y=-2\operatorname{Im}\Psi(B)$, so that $y^{2}=R$. These coordinates continue across $R=0$ and place $F_{6}$ at the origin. We certify one closed ball in this chart and classify every triple that extends a pair $\{I_{6},H/\sqrt{6}\}$ with $H$ in this image.

##### Boundary transfers.

To show that the union $W$ is open, we need two facts. First, the interior of each ball maps to an open set of classes. Nearby Hadamard matrices keep the matching signs of a strict corner, so by matched uniqueness an open set of strict seeds maps to an open set of classes. The chart at $F_{6}$ has the same property across $R=0$ (Methods). Second, every class on the boundary of a ball must lie in the interior of another. We cover each parameter sphere $\|w\|_{2}=r_{j}$ by spherical caps, $117{,}391$ in all, whose union is checked exactly, and on each cap certify a transfer into the interior of another ball or of the $F_{6}$ chart. A transfer either keeps the same corner, or changes corner and checks that the matching signs agree, or enters the chart at $F_{6}$, with row and column permutations, transposition and conjugation allowed throughout.

##### Building the seed ball cover.

To construct the seed ball cover, we build an automated driver program. Starting from an initial ball, it repeatedly takes boundary boxes that no existing ball covers yet. For each one it proposes a new seed center, ellipsoid and transfer target, reconstructs the corresponding Hadamard matrices and runs the local tests. If a test fails, the driver reduces the radius $r_{j}$ and tries again. Separate certifying programs then re-check every enclosure, local test and boundary transfer from the stored data alone \[[75](#ref-75)\].

## III No four mutually unbiased bases

### III.1 Classifying all triples

The known MUB triples form a continuous two-parameter family and a single isolated triple built from the Fourier matrix \[[50](#ref-50), [62](#ref-62)\]. We now prove that these exhaust all triples up to equivalence, as conjectured by Matolcsi, Matszangosz, Varga and Weiner \[[63](#ref-63)\].

Tao’s matrix admits no third basis \[[29](#ref-29)\], so triples must live in $\mathcal{X}$. For all seed balls and around $F_{6}$, we certify that every triple whose second basis $H/\sqrt{6}$ lies in it either does not exist or has an order-three symmetry (Methods). In four balls the certificates cover only the labelling of the bases in which $H$ is the transition closest to Fourier form, as measured by a score defined in Methods. Every triple has such a labelling, so none is missed. The certificates use rigorous enclosures of the vectors unbiased to both $I_{6}$ and $H/\sqrt{6}$, valid for every $H$ in the region at once, and subdivide a region where needed (see Methods and SM Sec. [3](https://arxiv.org/html/2611.06917v1#A0.SS8)).

The symmetry is a unitary $T$ with $T^{3}=I_{6}$ that fixes each vector of one basis up to a phase and permutes the vectors of each of the other two in two cycles of three. Taking the fixed basis to be $I_{6}$, it is diagonal,

$$
T=\operatorname{diag}(1,1,\omega,\omega,\omega^{2},\omega^{2}),\qquad\omega=e^{2\pi{\rm i}/3}.\tag{11}
$$

Because each eigenvalue appears twice, any vector $v$ unbiased to $I_{6}$ satisfies $\langle v,Tv\rangle=0$, so $\{v,Tv,T^{2}v\}$ is automatically orthonormal. Each of the other two bases is therefore fixed by just two vectors, and the triple by twelve phases. Solving the remaining unbiasedness condition shows that every triple with this symmetry, independently of the phase balls, is in the two-parameter family or is the isolated Fourier triple (Methods and SM Sec. [3e](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS5)). Since we have certified that all of our phase balls (and the chart around $F_{6}$) force every triple to have the symmetry, this proves Conjecture 1 of Ref. \[[63](#ref-63)\].

Both types of triple contain a pair related by a matrix in the Fourier family, which has been excluded from a quartet \[[28](#ref-28)\]. This gives our first proof of $N(6)=3$. We therefore, in combination with Theorem [1](https://arxiv.org/html/2611.06917v1#Thmtheorem1), can prove the following theorem.

###### Theorem 3 (Classification of all MUB sets).

Up to equivalence, every nonempty set of MUBs in $\mathbb{C}^{6}$ is one of the following:

1.  1\.

    a single basis $\{I_{6}\}$;

2.  2\.

    a pair $\{I_{6},H/\sqrt{6}\}$, where $H$ is Tao’s matrix, $F_{6}$, or $H_{+}(\theta)$ for a strict seed $\theta$;

3.  3\.

    a triple in the continuous two-parameter family, or the isolated Fourier triple.

No set contains four or more bases.

### III.2 Exclusion of quartets

The same phase ball cover can also be used to exclude quartets directly without classifying triples. In each seed ball, we ask whether $I_{6}$ and $H/\sqrt{6}$ can be joined by two further bases. Every vector of such a basis is unbiased to $I_{6}$, so it is fixed by five phases \[[27](#ref-27), [29](#ref-29), [54](#ref-54), [76](#ref-76)\]. Interval arithmetic encloses all vectors that are also unbiased to $H/\sqrt{6}$, for every $H$ in the ball at once, in finitely many small boxes. We group these boxes into *labels*, small enough that no label contains two orthogonal or two unbiased vectors, and build a graph whose edges record which pairs of labels could still contain orthogonal or unbiased vectors. Two further bases would then need twelve distinct labels, split into two groups of six, with every pair within a group joined by an orthogonality edge and every pair across the groups joined by an unbiasedness edge. An exhaustive search finds no such pattern in any ball (SM Proposition [S.6](https://arxiv.org/html/2611.06917v1#Thmproposition6)). Around $F_{6}$, a separate exclusion rules out quartets for every Hadamard matrix within a phase ball (Methods). Since Tao’s matrix admits no third basis \[[29](#ref-29)\], this proves $N(6)=3$.

This local test follows OpenAI’s recent approach \[[70](#ref-70)\], although our connectedness result (Theorem [2](https://arxiv.org/html/2611.06917v1#Thmtheorem2)) allows us to replace their nine-dimensional cover of $249{,}878$ centres with $2{,}775$ balls in four seed phases.

## IV Outlook and Discussion

Every order-six complex Hadamard matrix other than $F_{6}$ and Tao’s matrix can be built from four phases, and the space of these matrices is topologically connected outside of Tao’s matrix. Connectedness lets us turn questions about the whole space to checks on a finite cover of certified four-dimensional phase balls. We exploit this to obtain a complete classification of all sets of MUBs in dimension six.

First, every MUB pair $\{I_{6},H/\sqrt{6}\}$ is either formed from Tao’s matrix or belongs to this connected space which can be navigated by continuously varying just four phases. Second, every triple $\{I_{6},H/\sqrt{6},K/\sqrt{6}\}$ is equivalent to a member of a continuous two-parameter family or to the isolated Fourier triple, proving the conjecture of Matolcsi, Matszangosz, Varga and Weiner \[[63](#ref-63)\]. Neither type of triple admits a fourth basis \[[28](#ref-28)\], which proves Zauner’s conjecture $N(6)=3$ \[[13](#ref-13), [14](#ref-14)\]. The same cover also excludes quartets directly, giving a second proof that no four MUBs exist, without using the triple classification. Dimension six is thus the first non-prime-power dimension in which all sets of MUBs are classified.

The order-six Hadamard reconstruction is useful beyond classifying MUBs. Its identities give an analytical proof of the Fourier-vanishing conjecture \[[71](#ref-71)\] for which OpenAI previously reported a computer-assisted proof \[[72](#ref-72)\], see SM Proposition [S.8](https://arxiv.org/html/2611.06917v1#Thmproposition8). More broadly, the four-phase coordinates and the connectedness of $\mathcal{X}$ give a compact four-dimensional parameter space, covered by finitely many phase balls, from which to prove statements about order-six Hadamard matrices.

### IV.1 Mutually unbiased constellations

Every triple of MUBs in dimension six is strongly unextendible: no unit vector is unbiased to all three bases. This directly follows from the classification here, since both types of triple are known to be strongly unextendible \[[66](#ref-66), [31](#ref-31)\]. In the notation of mutually unbiased constellations \[[60](#ref-60)\], where $\{n_{1},\ldots,n_{4}\}_{6}$ denotes four groups of $n_{i}$ orthonormal rays with every squared overlap between groups equal to $1/6$, this means that $\{5,5,5,1\}_{6}$ is empty. Since five orthonormal rays fix the sixth, a five is a complete basis. This resolves Problem 10.3 of Ref. \[[61](#ref-61)\] (SM Sec. [5](https://arxiv.org/html/2611.06917v1#A0.SS10.SSS0.Px3)).

Smaller constellations do exist, however. We give exact algebraic examples of $\{5,3,3,3\}_{6}$, $\{5,4,3,1\}_{6}$ and $\{5,5,2,2\}_{6}$ (SM Sec. [5](https://arxiv.org/html/2611.06917v1#A0.SS10)). The first had not been found by numerical searches \[[60](#ref-60)\] and was believed to not exist \[[57](#ref-57), [77](#ref-77), [59](#ref-59)\].

### IV.2 Higher dimensions

After six, the smallest open dimensions are now ten and twelve. Our bound does not pass to multiples of six, because restricting bases to a six-dimensional subspace need not preserve orthonormality or unbiasedness, and dimension twelve already supports five MUBs, more than the tensor-product count of four \[[65](#ref-65)\]. Dimension ten, where the tensor product of dimensions two and five gives three MUBs, is the natural next target for the strategy adopted here: a corner reconstruction of the Hadamard matrices, a scalar whose maxima can be used to prove the space connected, and certified local exclusions from overlapping regions. Proving all, or almost all, order ten Hadamard matrices obey a strict seed completion from a dephased $5\times 5$ corner would be a first step towards such a proof. More generally, establishing an upper bound or specific value for non-prime power dimensions $N(d)<d+1$ (and thus $N(d)<d$ \[[11](#ref-11)\]) would be a major step towards a complete understanding of MUBs \[[61](#ref-61)\].

### IV.3 Physical implications

Our results describe how much freedom complementary measurements in dimension six have, and that freedom shrinks as more measurements are added. A pair of complementary measurements is flexible: since $\mathcal{X}$ is connected (Theorem [2](https://arxiv.org/html/2611.06917v1#Thmtheorem2)), any mutually unbiased pair not involving Tao’s matrix can be deformed continuously into any other, up to equivalence, without losing mutual unbiasedness. Specifically, one basis can be held fixed while the four-phase reconstruction gives explicit coordinates for the other along the path. Tao’s matrix is the only exception: it is an isolated point that no such deformation reaches.

Adding a third measurement removes most of this freedom. Pairs that extend to a triple lie in two-parameter families inside the four-parameter space of pairs, so a generic pair admits no third. Every triple is equivalent to a member of one two-parameter family or to a single isolated triple, so protocols built on three mutually unbiased measurements, such as three-basis key distribution or entropic uncertainty relations, can be optimised over an explicit, low-dimensional set. Even a single extra state is too much: strong unextendibility means that no pure state gives uniform outcome statistics in all three measurements of any triple.

A fourth measurement is therefore impossible. No four orthonormal-basis measurements in dimension six can all be mutually unbiased, even under ideal experimental control, which rules out saturating quantum random access code and Bell-correlation benchmarks that require four MUBs \[[56](#ref-56), [55](#ref-55)\]. A system with more distinguishable states can thus support fewer mutually complementary measurements, as $N(5)=6$, $N(6)=3$ and $N(7)=8$ show, and dimension six now proves that the tensor-product lower bound can be exact \[[10](#ref-10), [65](#ref-65)\].

## V Methods

### V.1 Four-phase reconstruction

We write an order-six complex Hadamard matrix in terms of $3\times 3$ blocks as $H=\left(\begin{smallmatrix}E&B\\ C&D\end{smallmatrix}\right)$ and dephase it, so that its first row and first column consist of ones. The top-left corner is then fixed by four phases $\theta=(\theta_{1},\theta_{2},\theta_{3},\theta_{4})$,

$$
E(\theta)=\begin{pmatrix}1&1&1\\ 1&e^{{\rm i}\theta_{1}}&e^{{\rm i}\theta_{2}}\\ 1&e^{{\rm i}\theta_{3}}&e^{{\rm i}\theta_{4}}\end{pmatrix},\tag{12}
$$

and the first row of $B$ and the first column of $C$ also consist of ones. Orthogonality of the first three rows and of the first three columns of $H$ fixes the overlap matrices of $B$ and $C^{T}$ in terms of $E$ \[[68](#ref-68), [64](#ref-64)\],

$$
\displaystyle G_{h} \displaystyle=BB^{\dagger}=6I_{3}-EE^{\dagger},\tag{13}
$$

$$
\displaystyle G_{v} \displaystyle=C^{T}\bar{C}=6I_{3}-E^{T}\bar{E},
$$

with $\bar{E}$ the complex conjugate of $E$. The diagonal entries of $G_{h}$ all equal $3$, and its off-diagonal entries $s=(G_{h})_{21}$, $t=(G_{h})_{31}$ and $r=(G_{h})_{32}$ are

$$
\displaystyle s \displaystyle=-(1+e^{{\rm i}\theta_{1}}+e^{{\rm i}\theta_{2}}),\tag{14}
$$

$$
\displaystyle t \displaystyle=-(1+e^{{\rm i}\theta_{3}}+e^{{\rm i}\theta_{4}}),
$$

$$
\displaystyle r \displaystyle=-(1+e^{{\rm i}(\theta_{3}-\theta_{1})}+e^{{\rm i}(\theta_{4}-\theta_{2})}).
$$

The reconstruction invariant $R$ of the main text depends only on $X=|s|^{2}$, $Y=|t|^{2}$, $Z=|r|^{2}$ and the combinations

$$
\displaystyle p \displaystyle=X+Y+Z,\tag{15}
$$

$$
\displaystyle J \displaystyle=2\operatorname{Re}(sr\bar{t}).
$$

Explicitly,

$$
\displaystyle R(E(\theta)) \displaystyle=4g^{2}\eta-\chi^{2}\tag{16}
$$

$$
\displaystyle=4(27-3p+J)^{2}(9-p+J)
$$

$$
\displaystyle-\bigl[XY+XZ+YZ-XYZ-
$$

$$
\displaystyle(p-9)(p-18)+(p-15)J\bigr]^{2},
$$

with $g=27-3p+J$, $\eta=9-p+J$, and $\chi$ the expression in square brackets. For a block $B$ with $BB^{\dagger}=G_{h}$ and unit-modulus entries, $g=|\det B|^{2}$ and $\eta=|\operatorname{perm}B|^{2}$. Both overlap matrices give the same $g$, $\eta$, $\chi$ and $R$, and for $R>0$ both are positive definite with $g>0$ (Supplementary Proposition [S.2](https://arxiv.org/html/2611.06917v1#Thmproposition2)). Equation ([16](https://arxiv.org/html/2611.06917v1#S5.E16)) therefore evaluates $R$ directly from the four seed phases.

##### The side blocks.

We write

$$
B=\begin{pmatrix}1&1&1\\ x_{1}&x_{2}&x_{3}\\ z_{1}&z_{2}&z_{3}\end{pmatrix},\qquad|x_{j}|=|z_{j}|=1,\tag{17}
$$

so that $BB^{\dagger}=G_{h}$, which requires

$$
\sum_{j=1}^{3}x_{j}=s,\qquad\sum_{j=1}^{3}z_{j}=t,\qquad\sum_{j=1}^{3}z_{j}\bar{x}_{j}=r.\tag{18}
$$

For $R>0$ these equations have two solutions up to column permutations, distinguished by the invariant $\Psi$ of the main text (see Eq. [4](https://arxiv.org/html/2611.06917v1#S2.E4)), which takes one of the values $\Psi_{\pm}=(-\chi\pm{\rm i}\sqrt{R})/2$. The completion $H_{+}(\theta)$ uses the conjugate pair

$$
\Psi(B)=\Psi_{-},\qquad\Psi(C)=\Psi_{+}.\tag{19}
$$

To construct $B$ from this choice, set $\zeta=-\Psi(B)/g=(\chi+{\rm i}\sqrt{R})/(2g)$. Since $g>0$, this is the root with positive imaginary part of

$$
\zeta^{2}-\frac{\chi}{g}\zeta+\eta=0,\tag{20}
$$

whose roots satisfy $\zeta+\bar{\zeta}=\chi/g$ and $|\zeta|^{2}=\eta$. From the overlap matrix alone we form

$$
\displaystyle P_{1} \displaystyle=rs^{2}+\bar{r}\,t^{2}+(3-Z)st,\tag{21}
$$

$$
\displaystyle P_{2} \displaystyle=t\bar{s}^{2}+r^{2}\bar{t}+(3-Y)r\bar{s},
$$

$$
\displaystyle P_{3} \displaystyle=s\bar{t}^{2}+\bar{r}^{2}\bar{s}+(3-X)\bar{r}\,\bar{t},
$$

and, with $(c_{1},c_{2},c_{3})=(9-Z,9-Y,9-X)$, the unit-modulus numbers

$$
\lambda_{j}=\frac{g+c_{j}\bar{\zeta}}{\overline{P_{j}}},\qquad j=1,2,3,\tag{22}
$$

whose denominators are nonzero for $R>0$ (Supplementary Proposition [S.2](https://arxiv.org/html/2611.06917v1#Thmproposition2)). These give the row products $u=x_{1}x_{2}x_{3}$ and $v=z_{1}z_{2}z_{3}$ and the permanent $\operatorname{perm}B$,

$$
u=\lambda_{1}\bar{\lambda}_{2},\qquad v=\lambda_{1}\bar{\lambda}_{3},\qquad\operatorname{perm}B=\zeta\lambda_{1},\tag{23}
$$

consistent with $|\operatorname{perm}B|^{2}=|\zeta|^{2}=\eta$.

Each row of $B$ now follows from its sum and product. Since the entries have unit modulus, $x_{j}x_{k}=u\bar{x}_{\ell}$ for distinct $j,k,\ell$, so $\sum_{j<k}x_{j}x_{k}=u\bar{s}$, and similarly $\sum_{j<k}z_{j}z_{k}=v\bar{t}$. The entries of the second and third rows are therefore the roots of

$$
\displaystyle\xi^{3}-s\xi^{2}+u\bar{s}\,\xi-u \displaystyle=0,\tag{24}
$$

$$
\displaystyle\xi^{3}-t\xi^{2}+v\bar{t}\,\xi-v \displaystyle=0,
$$

respectively, counted with multiplicity. To assemble the columns, we fix the order of the $x_{j}$ and choose the order of the $z_{j}$ satisfying

$$
\sum_{j=1}^{3}x_{j}z_{j}=st-\operatorname{perm}B,\qquad\sum_{j=1}^{3}\bar{x}_{j}z_{j}=r,\tag{25}
$$

where the first condition follows from $\left(\sum_{j}x_{j}\right)\left(\sum_{k}z_{k}\right)=\sum_{j}x_{j}z_{j}+\operatorname{perm}B$. This determines $B$ uniquely up to column permutations, including when roots repeat (Supplementary Proposition [S.2](https://arxiv.org/html/2611.06917v1#Thmproposition2)). The same procedure applied to $G_{v}$ with $\bar{\zeta}$ gives $C^{T}$, and hence $C$ up to row permutations.

##### The forced block.

Since $g=|\det B|^{2}>0$, $B$ is invertible, and orthogonality between the first and last three rows of $H$ determines

$$
D=-CE^{\dagger}G_{h}^{-1}B.\tag{26}
$$

For the conjugate pair of labels, $D$ has unit-modulus entries and thus $H$ is a complex Hadamard matrix (Supplementary Proposition [S.3](https://arxiv.org/html/2611.06917v1#Thmproposition3)). Reversing both labels gives the other matched completion.

### V.2 Bounds on reconstructed matrices

We work in $\mathcal{X}$, the space of equivalence classes of order-six complex Hadamard matrices, with Tao’s isolated class removed. Here equivalence allows row and column rephasings and permutations. Each class $[H]$ represents a pair of MUBs via $\{I_{6},H/\sqrt{6}\}$.

We measure the distance between two classes through the phases of their entries. Writing $H=e^{{\rm i}Q_{H}}$ entrywise, with a real phase matrix $Q_{H}\in\mathbb{R}^{6\times 6}$, we define

$$
d_{\rm ph}([H],[K])=\inf\,\|Q_{H}-Q_{K}\|_{F},\tag{27}
$$

where the infimum runs over all representatives $e^{{\rm i}Q_{H}}\sim H$ and $e^{{\rm i}Q_{K}}\sim K$, that is, over row and column rephasings and permutations and over the choice of each phase modulo $2\pi$, and $\|\cdot\|_{F}$ denotes the Frobenius norm.

We choose a central seed $\theta_{0}\in\mathbb{T}^{4}$ and describe nearby seeds using four real parameters $w=(w_{1},\ldots,w_{4})$:

$$
\theta(w)=\theta_{0}+M_{\theta_{0}}w,\qquad\|w\|_{2}\leq r_{H},\tag{28}
$$

Here $r_{H}$ is the chosen radius of the ball. The point $w=0$ gives the central seed, and the invertible $4\times 4$ matrix $M_{\theta_{0}}$ maps $w$ to an ellipsoid of seed angles centered around $\theta_{0}$.

For each $w$ in the ball, we reconstruct the order-six Hadamard matrix for the seed $\theta(w)$ by computing $B,C$ as above and $D$ from Eq. ([26](https://arxiv.org/html/2611.06917v1#S5.E26)), choosing $\Psi(C)=\overline{\Psi(B)}$ with $\operatorname{Im}\Psi(B)>0$. This is the other matched completion, $\overline{H_{+}(-\theta(w))}$: the stored balls use this orientation throughout, and since the cover includes conjugates (and, by the block exchange of SM Sec. [1d](https://arxiv.org/html/2611.06917v1#A0.SS6.SSS4), either orientation reaches every class), nothing below depends on the choice. Let $Q(w)$ be its phase matrix, with row and column phases removed by the projection in Supplementary Information, section [2a](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS1). Using interval arithmetic, we verify that $\operatorname{Im}\Psi(B)$ keeps one sign throughout the closed ellipsoid. This gives $R=4(\operatorname{Im}\Psi(B))^{2}>0$ there, and the same matched completion at every seed, so that one enclosure

$$
\begin{gathered}Q(w)=P+Uw+\nu(w),\qquad\|w\|_{2}\leq r_{H},\\ \nu(w)\in\mathbb{R}^{6\times 6},\qquad\|\nu(w)\|_{F}\leq n,\end{gathered}\tag{29}
$$

can describe every Hadamard matrix reconstructed from the ellipsoid. Here $P$ is a stored finite precision approximation of the center phases $Q(0)$, and $U:\mathbb{R}^{4}\to\mathbb{R}^{6\times 6}$ a finite precision approximation of their linear change with $w$. The remainder $\nu(w)=Q(w)-P-Uw$ collects the nonlinear variation and the differences between these approximations and the exact values, and $n$ bounds its Frobenius norm over the whole ball. The radius $r_{H}$ thus bounds the four seed parameters, while the enclosure bounds all $36$ entry phases. The ellipsoid, the reconstruction choice and the enclosure bounds are stored in the certificates we provide \[[75](#ref-75)\].

To obtain $n$, we start from a quadratic approximation of the completion and solve independent combinations of the row-orthogonality equations for a correction that leaves the seed fixed. Bounds on the quadratic term, the correction and rounding then give $n$ (Supplementary Information, section [2b](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS2)).

### V.3 Fourier neighborhood

The pair $\{I_{6},F_{6}/\sqrt{6}\}$ is already known not to belong to a quartet \[[27](#ref-27), [28](#ref-28)\]. No strict seed ball contains $F_{6}$, because every corner of $F_{6}$ has $R=0$, so we add a separate parameterized patch through $F_{6}$, whose image lies within phase distance $0.1636$ of $F_{6}$. We classify every triple on this patch, and exclude quartets (by an exact, Lean-formalized cover) on the larger ball of phase radius $7/40$ around $F_{6}$, which contains it. The reconstruction, exclusion and openness bounds are given in Supplementary Information, section [2c](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS3).

### V.4 Representatives of all MUB triples and the order-three symmetry

Up to equivalence, a triple of MUBs can be written as $\{I_{6},U_{2},U_{3}\}$, with $H=\sqrt{6}\,U_{2}$ and $K=\sqrt{6}\,U_{3}$ in the notation of the main text. Its three transition matrices, $H$, $K$ and $H^{\dagger}K/\sqrt{6}$, are all Hadamard. Below, $\widehat{F}_{n}=F_{n}/\sqrt{n}$ is the normalized Fourier matrix and $\omega=e^{2\pi{\rm i}/3}$.

The isolated Fourier triple is the tensor product of qubit and qutrit MUB triples,

$$
\displaystyle U_{2} \displaystyle=\widehat{F}_{2}\otimes\widehat{F}_{3},\tag{30}
$$

$$
\displaystyle U_{3} \displaystyle=[\operatorname{diag}(1,{\rm i})\,\widehat{F}_{2}]\otimes[\operatorname{diag}(1,\omega^{2},\omega^{2})\,\widehat{F}_{3}].
$$

The continuous two-parameter family is \[[23](#ref-23), [28](#ref-28)\]

$$
\displaystyle U_{2} \displaystyle=\frac{1}{\sqrt{2}}\begin{pmatrix}\widehat{F}_{3}&D\widehat{F}_{3}\\ \widehat{F}_{3}&-D\widehat{F}_{3}\end{pmatrix},\tag{31}
$$

$$
\displaystyle U_{3} \displaystyle=\frac{1}{\sqrt{2}}\begin{pmatrix}R\widehat{F}_{3}&-DS^{\dagger}\widehat{F}_{3}\\ S\widehat{F}_{3}&DR^{\dagger}\widehat{F}_{3}\end{pmatrix},
$$

where the diagonal matrices $D,R,S$ are given explicitly as functions of two seed coordinates $(\theta_{1},\theta_{2})$ in SM Sec. [3h](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS8).

Both of these types of triple have an order-three symmetry: a unitary $T$ with $T^{3}=I_{6}$ that maps each of the three bases to itself. It keeps every vector of one basis fixed up to a phase, and cycles the vectors of each of the other two bases in two groups of three. Up to equivalence, we may take the basis that $T$ keeps fixed to be $I_{6}$. A unitary that fixes every standard basis vector up to a phase is diagonal, and here its diagonal entries are the three cube roots of unity, each appearing twice. Ordering the coordinates accordingly,

$$
T=\operatorname{diag}(1,1,\omega,\omega,\omega^{2},\omega^{2}).\tag{32}
$$

Let $\{I_{6},H/\sqrt{6},K/\sqrt{6}\}$ be a triple on which $T$ acts in this way. Label rows by $(t,a)$, where $t\in\mathbb{Z}_{3}$ picks an eigenspace of $T$ and $a\in\mathbb{Z}_{2}$ one of its two coordinates, and columns by $(s,b)$, where $b\in\mathbb{Z}_{2}$ picks a three-cycle and $s\in\mathbb{Z}_{3}$ a position in it. After row and column rephasings,

$$
\displaystyle H_{ta,sb} \displaystyle=\omega^{ts}(-1)^{ab}x_{t}^{b},\tag{33}
$$

$$
\displaystyle K_{ta,sb} \displaystyle=\omega^{ts}(-1)^{ab}y_{t}^{b}\begin{cases}u_{t},&a=0,\\ v_{t},&a=1,\end{cases}
$$

with twelve unit phases $x_{t},y_{t},u_{t},v_{t}$. These formulas already make $H$ and $K$ Hadamard and the columns of $H^{\dagger}K/\sqrt{6}$ orthogonal, so it remains to impose unit modulus on the entries of $H^{\dagger}K/\sqrt{6}$. This matrix consists of four circulant $3\times 3$ blocks, and a discrete Fourier transform reduces the conditions to equations in their Fourier sums. Generic solutions give the continuous family of Eq. ([31](https://arxiv.org/html/2611.06917v1#S5.E31)). The exceptional solutions have upper circulant blocks with first rows $\omega^{\pm s^{2}+ls}$, $l\in\mathbb{Z}_{3}$, up to constant phases, and give either the continuous family again or the isolated triple of Eq. ([30](https://arxiv.org/html/2611.06917v1#S5.E30)). All degenerate parameter values are included (SM Sec. [3e](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS5)).

### V.5 Local triple classification and coverage

We treat one parameter ball of the cover at a time (Sec. [V.2](https://arxiv.org/html/2611.06917v1#S5.SS2)). By Sec. [V.4](https://arxiv.org/html/2611.06917v1#S5.SS4), it suffices to show that every triple $\{I_{6},H/\sqrt{6},K/\sqrt{6}\}$ with $H$ reconstructed from the ball either does not exist or has the symmetry $T$ (in four balls, every such triple whose first transition has the least $\Gamma_{F}$; see *Ordering* below). Where the tests below are inconclusive on the whole ball, we subdivide its enclosing box in $w$ (see Eq. ([28](https://arxiv.org/html/2611.06917v1#S5.E28))) into four-dimensional *parameter cells* and repeat them on each cell. For about four-fifths of the seed balls, the tests exclude every completing basis $K$, so $\{I_{6},H/\sqrt{6}\}$, with $H$ reconstructed from the ball, cannot extend to a triple.

##### 1. Find every vector unbiased to $I_{6}$ and $H/\sqrt{6}$.

Each column of $K/\sqrt{6}$ is a vector with entries $e^{{\rm i}\phi_{j}}/\sqrt{6}$, with $\phi_{1}=0$. Writing $H_{jk}=e^{{\rm i}Q_{jk}}$, unbiasedness to $H/\sqrt{6}$ requires

$$
f_{k}(\phi,Q)=\frac{1}{6}\left|\sum_{j=1}^{6}e^{{\rm i}(\phi_{j}-Q_{jk})}\right|^{2}-1=0,\qquad k=1,\ldots,6.\tag{34}
$$

We cover the five phases $\phi_{2},\ldots,\phi_{6}$ by closed *vector phase boxes*, and discard a box when verified bounds, uniform over every $H$ in the ball or cell (Sec. [V.2](https://arxiv.org/html/2611.06917v1#S5.SS2)), show that these equations have no solution in it. The retained boxes are grouped into *labels*, each small enough to contain no two orthogonal vectors, so the columns of a completing basis lie in six distinct labels. We call such a choice of six labels a *pattern*, and keep every pattern that passes the pairwise orthogonality tests on all fifteen pairs. These tests follow OpenAI’s approach \[[70](#ref-70)\] (SM Sec. [2d](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS4)).

##### 2. Exclude or classify each pattern.

Pairwise tests do not show that six columns can be chosen consistently. Write $F=0$ for the full set of real orthogonality and unbiasedness equations of the triple. Throughout, $H$ ranges over the ball or cell, and all six columns are tested against the same $H$. Each pattern is resolved by one of the following.

- •

  *Exclusion.* The pattern’s boxes are subdivided and the pairwise tests repeated. A box is removed when it is incompatible with every box of some other label, and the pattern is excluded when no six compatible boxes remain. Alternatively, a verified bound $y^{T}F>0$ for a fixed real vector $y$ excludes it (SM Sec. [3c](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS3)).

- •

  *Normal-form localisation.* Near the continuous family, two directions of the column phases barely affect the equations to first order. About a numerical reference close to a triple, we separate these two directions from the other $28$, and remove the leading quadratic and cubic influence of these two directions on the $28$ by an invertible change of variables, bounding what remains. Verified bounds on the remaining terms, which include the variation of $H$ and do not assume that the reference is exact, confine every solution to a small region. Boxes outside it are discarded, and the pattern goes to the next test with these tighter bounds (SM Sec. [3d](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS4)).

- •

  *Symmetry.* We propose an anchor basis and a column ordering for which the symmetry, conjugated into that basis, should cycle the vectors of the other two bases in two groups of three. The proposed action preserves $F$, and verified derivative bounds show that the phase distance $\varepsilon$ of any solution from these cyclic relations satisfies $\varepsilon\leq q\varepsilon$ with $q<1$. Hence $\varepsilon=0$, and every triple in the pattern has the symmetry (SM Eq. ([106](https://arxiv.org/html/2611.06917v1#A0.E106))). This does not assert that a triple exists.

- •

  *Ordering.* In four of the $2{,}775$ seed balls, patterns along a nearly flat direction are not resolved by the tests above at the cell sizes used. There a pattern may instead be discharged by the score $\Gamma_{F}$ of SM Eq. ([97](https://arxiv.org/html/2611.06917v1#A0.E97)), which is invariant under equivalence, transposition and conjugation. Specifically, if one of the other two transitions has a score strictly below $\Gamma_{F}(H)$ throughout the pattern, the pattern contains no triple whose first transition has the least score of the three (SM Lemma [S.1](https://arxiv.org/html/2611.06917v1#Thmsupplemma1)).

##### 3. Verify coverage.

A parameter cell is discarded only when it is proved to lie strictly outside the original ball, and each retained cell is identified with the ball’s reconstruction branch (SM Sec. [2e](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS5)). On every retained cell, every pattern is excluded, shown to be symmetric or, in the four balls above, discharged by ordering. To see that no triple is missed, order its bases so that the transition between the first two has the least $\Gamma_{F}$ of the three. This transition is not Tao’s matrix, since that matrix admits no third basis \[[29](#ref-29)\], so it has a representative in the cover, where the steps above classify every triple with this ordering. Together with the classification of pairs and the exclusion of quartets, this gives Theorem [3](https://arxiv.org/html/2611.06917v1#Thmtheorem3).

## Acknowledgements

M.C.W. acknowledges the hospitality of the Center for Computational Quantum Physics at the Flatiron Institute, a division of the Simons Foundation.

##### AI assistance and author contributions.

OpenAI’s ChatGPT 6 Astra and Claude Opus 5.5 assisted significantly in developing the proof. M.C.W. and J.T. directed the AI agents in a search for a cover-based proof excluding four MUBs based on the four-dimensional coordinates of Hadamard matrices. The authors reviewed the mathematical arguments and methods developed by the agentic systems, and refined them with a view towards simplicity and efficiency. The authors prepared the manuscript and are responsible for its content.

## Data availability and verification

All code and data are available at <https://github.com/JoeyT1994/NoFourMUBS>. The repository contains the Lean formalisation and the certifiers, and follows the order of this manuscript: from the four-phase reconstruction and connectedness theorems to the phase-ball cover, the exclusion of quartets and the classification of triples. The certificates for the triple classification, including those for the ball at $F_{6}$, are attached to the release [tc-verification-2026-11-04](https://github.com/JoeyT1994/NoFourMUBS/releases/tag/tc-verification-2026-11-04). SM Table [1](https://arxiv.org/html/2611.06917v1#A0.T1) summarizes how each result is verified.

##### Phase-ball cover and quartet exclusion.

Two independent checkers, one using Arb ball arithmetic \[[78](#ref-78)\] and one written in Julia, verify from the stored data that the $2{,}775$ seed balls and the ball at $F_{6}$ cover every non-Tao class: the enclosure of each ball, and the $117{,}391$ boundary caps through which every ball’s boundary transfers into another. The same checkers also verify the exclusion of quartets on every seed ball. At $F_{6}$, they check that the chart lies within phase distance $7/40$ of $F_{6}$, where quartets are excluded by an exact, Lean-formalized cover. The complete check took about $33$ minutes on a $128$-core node in Arb, and $67$ minutes on a $64$-core node in Julia.

##### Triple classification.

On the same phase-ball cover, each of the $2{,}775$ seed balls has its own certificate for its triples, $3.3$ GB in total, and the ball at $F_{6}$ is classified by a separate calculation whose $383{,}829$ shell verdicts are also release assets. The certifier reruns the tests described in the Methods on each ball using only the data stored in its certificate, recomputing every bound in Arb or exact arithmetic, apart from a few floating-point comparisons in the graph-search tests that carry proved error margins (SM Sec. [3g](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS7)). For $2{,}373$ of the phase balls, the tests close the whole ball at once, and checking takes about $20$ s on one core. The other $402$ need refining into smaller cells, so their certificates are dyadic trees, with a median size of $2.5$ MB and a median check of about $90$ s on one $128$-core node. Checking all $2{,}775$ took about $900$ core-hours, under five hours on sixteen nodes of the Flatiron Institute’s Rusty supercomputer.

## References

- <a id="ref-1"></a>\[1\] J. Schwinger (1960) Unitary operator bases. Proceedings of the National Academy of Sciences 46 (4), pp. 570–579. External Links: [Document](https://dx.doi.org/10.1073/pnas.46.4.570), [Link](https://www.pnas.org/doi/abs/10.1073/pnas.46.4.570) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p1.2).
- <a id="ref-2"></a>\[2\] I. D. Ivonovic (1981) Geometrical description of quantal state determination. Journal of Physics A: Mathematical and General 14 (12), pp. 3241. External Links: [Document](https://dx.doi.org/10.1088/0305-4470/14/12/019), [Link](https://doi.org/10.1088/0305-4470/14/12/019) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p1.2).
- <a id="ref-3"></a>\[3\] W. K. Wootters and B. D. Fields (1989) Optimal state-determination by mutually unbiased measurements. Annals of Physics 191 (2), pp. 363–381. External Links: [Document](https://dx.doi.org/https%3A//doi.org/10.1016/0003-4916%2889%2990322-9), ISSN 0003-4916, [Link](https://www.sciencedirect.com/science/article/pii/0003491689903229) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p1.2), [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1).
- <a id="ref-4"></a>\[4\] H. Maassen and J. B. M. Uffink (1988) Generalized entropic uncertainty relations. Phys. Rev. Lett. 60, pp. 1103–1106. External Links: [Document](https://dx.doi.org/10.1103/PhysRevLett.60.1103), [Link](https://link.aps.org/doi/10.1103/PhysRevLett.60.1103) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p1.2).
- <a id="ref-5"></a>\[5\] N. J. Cerf, M. Bourennane, A. Karlsson, and N. Gisin (2002) Security of quantum key distribution using $\mathit{d}$-level systems. Phys. Rev. Lett. 88, pp. 127902. External Links: [Document](https://dx.doi.org/10.1103/PhysRevLett.88.127902), [Link](https://link.aps.org/doi/10.1103/PhysRevLett.88.127902) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p1.2).
- <a id="ref-6"></a>\[6\] C. Spengler, M. Huber, S. Brierley, T. Adaktylos, and B. C. Hiesmayr (2012) Entanglement detection via mutually unbiased bases. Phys. Rev. A 86, pp. 022311. External Links: [Document](https://dx.doi.org/10.1103/PhysRevA.86.022311), [Link](https://link.aps.org/doi/10.1103/PhysRevA.86.022311) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p1.2).
- <a id="ref-7"></a>\[7\] T. Durt, B. Englert, I. Bengtsson, and K. Życzkowski (2010) On mutually unbiased bases. International Journal of Quantum Information 08 (04), pp. 535–640. External Links: [Document](https://dx.doi.org/10.1142/S0219749910006502), [Link](https://doi.org/10.1142/S0219749910006502) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p1.2).
- <a id="ref-8"></a>\[8\] W. Tadej and K. Życzkowski (2006) A concise guide to complex hadamard matrices. Open Systems & Information Dynamics 13 (2), pp. 133–177. External Links: [Document](https://dx.doi.org/10.1007/s11080-006-8220-2) Cited by: [6.4.§](https://arxiv.org/html/2611.06917v1#A0.SS6.SSS4.p2.1.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p1.2), [§II.2](https://arxiv.org/html/2611.06917v1#S2.SS2.p5.1), [§II](https://arxiv.org/html/2611.06917v1#S2.p1.1).
- <a id="ref-9"></a>\[9\] Bandyopadhyay, Boykin, Roychowdhury, and Vatan (2002) A new proof for the existence of mutually unbiased bases. Algorithmica 34 (4), pp. 512–528. External Links: [Document](https://dx.doi.org/10.1007/s00453-002-0980-7), ISBN 1432-0541, [Link](https://doi.org/10.1007/s00453-002-0980-7) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1).
- <a id="ref-10"></a>\[10\] A. Klappenecker and M. RöttelerG. L. Mullen, A. Poli, and H. Stichtenoth (Eds.) (2004) Constructions of mutually unbiased bases. Springer Berlin Heidelberg, Berlin, Heidelberg. External Links: ISBN 978-3-540-24633-6 Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1), [§IV.3](https://arxiv.org/html/2611.06917v1#S4.SS3.p3.1).
- <a id="ref-11"></a>\[11\] M. Weiner (2013) A gap for the maximum number of mutually unbiased bases. Proceedings of the American Mathematical Society 141 (6), pp. 1963–1969. External Links: [Document](https://dx.doi.org/10.1090/S0002-9939-2013-11487-5), 0902.0635 Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1), [§IV.2](https://arxiv.org/html/2611.06917v1#S4.SS2.p1.1).
- <a id="ref-12"></a>\[12\] V. D’Ambrosio, F. Cardano, E. Karimi, E. Nagali, E. Santamato, L. Marrucci, and F. Sciarrino (2013) Test of mutually unbiased bases for six-dimensional photonic quantum systems. Scientific Reports 3 (1), pp. 2726. External Links: [Document](https://dx.doi.org/10.1038/srep02726), ISBN 2045-2322, [Link](https://doi.org/10.1038/srep02726) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1).
- <a id="ref-13"></a>\[13\] G. Zauner (1991) Orthogonale Lateinische Quadrate und Anordnungen, Verallgemeinerte Hadamard-Matrizen und Unabhängigkeit in der Quanten-Wahrscheinlichkeitstheorie \[English: Orthogonal Latin Squares and Arrays, Generalized Hadamard Matrices and Independence in Quantum Probability Theory\]. Diplomarbeit, Universität Wien. External Links: [Link](https://www.gerhardzauner.at/documents/gzdiplthd.pdf) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p4.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p6.1), [§IV](https://arxiv.org/html/2611.06917v1#S4.p2.1).
- <a id="ref-14"></a>\[14\] G. Zauner (1999) Quantendesigns: Grundzüge einer nichtkommutativen Designtheorie. Ph.D. Thesis, University of Vienna. Note: English translation: International Journal of Quantum Information 9, 445–507 (2011) External Links: [Link](https://www.gerhardzauner.at/documents/gz-quantendesigns.pdf), [Document](https://dx.doi.org/10.1142/S0219749911006776) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p4.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p6.1), [§IV](https://arxiv.org/html/2611.06917v1#S4.p2.1).
- <a id="ref-15"></a>\[15\] A. I. Kostrikin, I. A. Kostrikin, and V. Ufnarovski (1981) Orthogonal decompositions of simple Lie algebras (type $A_{n}$). Trudy Matematicheskogo Instituta imeni V. A. Steklova 158, pp. 105–120. Note: English translation: Proceedings of the Steklov Institute of Mathematics 158, 113–129 (1983) External Links: [Link](https://www.mathnet.ru/eng/tm2378) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1).
- <a id="ref-16"></a>\[16\] W. K. Wootters and B. D. Fields (1989) Searching for mutually unbiased observables. In Bell’s Theorem, Quantum Theory and Conceptions of the Universe, M. Kafatos (Ed.), pp. 65–67. External Links: [Document](https://dx.doi.org/10.1007/978-94-017-0849-4%5F9), ISBN 978-94-017-0849-4, [Link](https://doi.org/10.1007/978-94-017-0849-4_9) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1).
- <a id="ref-17"></a>\[17\] O. Krueger and R. F. Werner (2005) Some open problems in quantum information theory. External Links: quant-ph/0504166, [Link](https://arxiv.org/abs/quant-ph/0504166) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1).
- <a id="ref-18"></a>\[18\] P. Horodecki, Ł. Rudnicki, and K. Życzkowski (2022) Five open problems in quantum information theory. PRX Quantum 3, pp. 010101. External Links: [Document](https://dx.doi.org/10.1103/PRXQuantum.3.010101), [Link](https://link.aps.org/doi/10.1103/PRXQuantum.3.010101) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p2.1).
- <a id="ref-19"></a>\[19\] I. Bengtsson, W. Bruzda, Å. Ericsson, J. Larsson, W. Tadej, and K. Życzkowski (2007) Mutually unbiased bases and hadamard matrices of order six. Journal of Mathematical Physics 48 (5), pp. 052106. External Links: ISSN 0022-2488, [Document](https://dx.doi.org/10.1063/1.2716990), [Link](https://doi.org/10.1063/1.2716990) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§II](https://arxiv.org/html/2611.06917v1#S2.p1.1).
- <a id="ref-20"></a>\[20\] K. Beauchamp and R. Nicoara (2008) Orthogonal maximal abelian \*-subalgebras of the $6\times 6$ matrices. Linear Algebra and its Applications 428 (8), pp. 1833–1853. External Links: [Document](https://dx.doi.org/https%3A//doi.org/10.1016/j.laa.2007.10.023), ISSN 0024-3795, [Link](https://www.sciencedirect.com/science/article/pii/S002437950700482X) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-21"></a>\[21\] M. Matolcsi and F. Szöllősi (2008) Towards a classification of $6\times 6$ complex hadamard matrices. Open Systems & Information Dynamics 15 (02), pp. 93–108. External Links: [Document](https://dx.doi.org/10.1142/S1230161208000092), [Link](https://doi.org/10.1142/S1230161208000092) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-22"></a>\[22\] A. J. Skinner, V. A. Newell, and R. Sanchez (2009) Unbiased bases (hadamards) for six-level systems: four ways from fourier. Journal of Mathematical Physics 50 (1), pp. 012107. External Links: ISSN 0022-2488, [Document](https://dx.doi.org/10.1063/1.3059166), [Link](https://doi.org/10.1063/1.3059166) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-23"></a>\[23\] F. Szöllősi (2010) A two-parameter family of complex Hadamard matrices of order 6 induced by hypocycloids. Proc. Amer. Math. Soc. 138 (3), pp. 921–928. External Links: ISSN 0002-9939,1088-6826, [Document](https://dx.doi.org/10.1090/S0002-9939-09-10102-8), [Link](https://doi.org/10.1090/S0002-9939-09-10102-8), [MathReview (Vincenzo Chilla)](https://www.ams.org/mathscinet-getitem?mr=2566558) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§V.4](https://arxiv.org/html/2611.06917v1#S5.SS4.p2.4).
- <a id="ref-24"></a>\[24\] B. R. Karlsson (2011) Three-parameter complex hadamard matrices of order 6. Linear Algebra and its Applications 434 (1), pp. 247–258. External Links: [Document](https://dx.doi.org/https%3A//doi.org/10.1016/j.laa.2010.08.020), ISSN 0024-3795, [Link](https://www.sciencedirect.com/science/article/pii/S0024379510004283) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§II.1](https://arxiv.org/html/2611.06917v1#S2.SS1.SSS0.Px2.p4.1).
- <a id="ref-25"></a>\[25\] N. Barros e Sá and I. Bengtsson (2013) Families of complex hadamard matrices. Linear Algebra and its Applications 438 (7), pp. 2929–2957. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-26"></a>\[26\] A. Bondal and I. Zhdanovskiy (2016) Orthogonal pairs and mutually unbiased bases. Journal of Mathematical Sciences 216 (1), pp. 23–40. External Links: [Document](https://dx.doi.org/10.1007/s10958-016-2885-z), ISBN 1573-8795, [Link](https://doi.org/10.1007/s10958-016-2885-z) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-27"></a>\[27\] M. Grassl (2009) On sic-povms and mubs in dimension 6. External Links: quant-ph/0406175, [Link](https://arxiv.org/abs/quant-ph/0406175) Cited by: [7.4.§](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS4.p2.2), [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§III.2](https://arxiv.org/html/2611.06917v1#S3.SS2.p1.1), [§V.3](https://arxiv.org/html/2611.06917v1#S5.SS3.p1.1).
- <a id="ref-28"></a>\[28\] P. Jaming, M. Matolcsi, P. Móra, F. Szöllősi, and M. Weiner (2009) A generalized pauli problem and an infinite family of mub-triplets in dimension 6. Journal of Physics A: Mathematical and Theoretical 42 (24), pp. 245305. Cited by: [8.7.§](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS7.p9.1.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p4.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p6.1), [§III.1](https://arxiv.org/html/2611.06917v1#S3.SS1.p4.1), [§IV](https://arxiv.org/html/2611.06917v1#S4.p2.1), [§V.3](https://arxiv.org/html/2611.06917v1#S5.SS3.p1.1), [§V.4](https://arxiv.org/html/2611.06917v1#S5.SS4.p2.4).
- <a id="ref-29"></a>\[29\] S. Brierley and S. Weigert (2009) Constructing mutually unbiased bases in dimension six. Phys. Rev. A 79, pp. 052316. External Links: [Document](https://dx.doi.org/10.1103/PhysRevA.79.052316), [Link](https://link.aps.org/doi/10.1103/PhysRevA.79.052316) Cited by: [7.4.§](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS4.p2.2), [8.7.§](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS7.p7.1.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p7.1), [§III.1](https://arxiv.org/html/2611.06917v1#S3.SS1.p2.1), [§III.2](https://arxiv.org/html/2611.06917v1#S3.SS2.p1.1), [§V.5](https://arxiv.org/html/2611.06917v1#S5.SS5.SSS0.Px3.p1.1).
- <a id="ref-30"></a>\[30\] D. McNulty and S. Weigert (2012) All mutually unbiased product bases in dimension 6. Journal of Physics A: Mathematical and Theoretical 45 (13), pp. 135307. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-31"></a>\[31\] D. McNulty and S. Weigert (2012) On the impossibility to extend triples of mutually unbiased product bases in dimension six. International Journal of Quantum Information 10 (05), pp. 1250056. Cited by: [10.§](https://arxiv.org/html/2611.06917v1#A0.SS10.SSS0.Px4.p1.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§IV.1](https://arxiv.org/html/2611.06917v1#S4.SS1.p1.1).
- <a id="ref-32"></a>\[32\] D. McNulty and S. Weigert (2012) The limited role of mutually unbiased product bases in dimension 6. Journal of Physics A: Mathematical and Theoretical 45 (10), pp. 102001. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-33"></a>\[33\] M. Aschbacher, A. M. Childs, and P. Wocjan (2007) The limitations of nice mutually unbiased bases. Journal of Algebraic Combinatorics 25 (2), pp. 111–123. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-34"></a>\[34\] P. O. Boykin, M. Sitharam, P. H. Tiep, and P. Wocjan (2007) Mutually unbiased bases and orthogonal decompositions of Lie algebras. Quantum Information and Computation 7 (4), pp. 371–382. External Links: [Document](https://dx.doi.org/10.26421/QIC7.4-6) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-35"></a>\[35\] L. Chen and L. Yu (2017) Product states and schmidt rank of mutually unbiased bases in dimension six. Journal of Physics A: Mathematical and Theoretical 50 (47), pp. 475304. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-36"></a>\[36\] D. McNulty and S. Weigert (2025) Comment on ‘product states and schmidt rank of mutually unbiased bases in dimension six’. Journal of Physics A: Mathematical and Theoretical 58 (16), pp. 168001. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-37"></a>\[37\] M. Liang and L. Chen (2025) Reply to comment on ‘product states and schmidt rank of mutually unbiased bases in dimension six’. Journal of Physics A: Mathematical and Theoretical 58 (16), pp. 168002. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-38"></a>\[38\] D. Goyeneche (2013) A new method to construct families of complex hadamard matrices in even dimensions. Journal of Mathematical Physics 54 (3), pp. 032201. External Links: ISSN 0022-2488, [Document](https://dx.doi.org/10.1063/1.4794068), [Link](https://doi.org/10.1063/1.4794068) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-39"></a>\[39\] Y. Huang, M. Liang, and L. Chen (2026) Order-six chms containing exactly three distinct elements. Quantum Information & Computation 26 (1), pp. 1–19. External Links: [Document](https://dx.doi.org/10.2478/qic-2026-0001), [Link](https://doi.org/10.2478/qic-2026-0001) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-40"></a>\[40\] P. Jaming, M. Matolcsi, and P. Móra (2010) The problem of mutually unbiased bases in dimension 6. Cryptography and Communications 2 (2), pp. 211–220. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-41"></a>\[41\] M. Matolcsi (2012) A fourier analytic approach to the problem of mutually unbiased bases. Studia Scientiarum Mathematicarum Hungarica 49 (4), pp. 482 – 491. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-42"></a>\[42\] A. S. Maxwell and S. Brierley (2015) On properties of karlsson hadamards and sets of mutually unbiased bases in dimension six. Linear Algebra and its Applications 466, pp. 296–306. Cited by: [9.§](https://arxiv.org/html/2611.06917v1#A0.SS9.p2.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-43"></a>\[43\] M. Matolcsi and M. Weiner (2015) An improvement on the delsarte-type lp-bound with application to mubs. Open Systems & Information Dynamics 22 (01), pp. 1550001. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-44"></a>\[44\] M. N. Kolountzakis, M. Matolcsi, and M. Weiner (2018) An application of positive definite functions to the problem of MUBs. Proceedings of the American Mathematical Society 146 (3), pp. 1143–1150. External Links: [Document](https://dx.doi.org/10.1090/proc/13829) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-45"></a>\[45\] A. S. Bandeira, N. Doppelbauer, and D. Kunisky (2022) Dual bounds for the positive definite functions approach to mutually unbiased bases. Sampling Theory, Signal Processing, and Data Analysis 20 (2), pp. 18. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-46"></a>\[46\] G. McConnell, H. Spencer, and A. Tahir (2021) Evidence for and against Zauner’s MUB conjecture in $\mathbb{C}^{6}$. Quantum Information and Computation 21, pp. 721–736. External Links: [Document](https://dx.doi.org/10.26421/QIC21.9-10-1), [Link](https://www.rintonpress.com/xxqic21/qic-21-910/0721-0736.pdf) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-47"></a>\[47\] M. Reimpell and R. F. Werner (2007) Meaner king uses biased bases. Phys. Rev. A 75, pp. 062334. External Links: [Document](https://dx.doi.org/10.1103/PhysRevA.75.062334), [Link](https://link.aps.org/doi/10.1103/PhysRevA.75.062334) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-48"></a>\[48\] P. Butterley and W. Hall (2007) Numerical evidence for the maximum number of mutually unbiased bases in dimension six. Physics Letters A 369 (1), pp. 5–8. External Links: [Document](https://dx.doi.org/https%3A//doi.org/10.1016/j.physleta.2007.04.059), ISSN 0375-9601, [Link](https://www.sciencedirect.com/science/article/pii/S0375960107006111) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-49"></a>\[49\] P. Raynal, X. Lü, and B. Englert (2011) Mutually unbiased bases in six dimensions: the four most distant bases. Phys. Rev. A 83, pp. 062303. External Links: [Document](https://dx.doi.org/10.1103/PhysRevA.83.062303), [Link](https://link.aps.org/doi/10.1103/PhysRevA.83.062303) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-50"></a>\[50\] D. Goyeneche (2013) Mutually unbiased triplets from non-affine families of complex hadamard matrices in dimension 6. Journal of Physics A: Mathematical and Theoretical 46 (10), pp. 105301. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p4.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p6.1), [§III.1](https://arxiv.org/html/2611.06917v1#S3.SS1.p1.1).
- <a id="ref-51"></a>\[51\] J. Batle, A. Farouk, M. Naseri, and M. Elhoseny (2016) New approach to finding the maximum number of mutually unbiased bases in c6. Applied Mathematics &; Information Sciences 10 (6), pp. 2077–2082. External Links: ISSN 2325-0399, [Link](http://dx.doi.org/10.18576/amis/100609), [Document](https://dx.doi.org/10.18576/amis/100609) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-52"></a>\[52\] B. Gültekin, S. B. Samuel, and Z. Gedik (2026) Generalized numerical construction of mubs: a group theoretical investigation. Journal of Physics A: Mathematical and Theoretical 59 (36), pp. 365303. External Links: [Document](https://dx.doi.org/10.1088/1751-8121/ae99a0), [Link](https://doi.org/10.1088/1751-8121/ae99a0) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-53"></a>\[53\] A. Fatah, I. McLoughlin, and S. Ghafoor (2026) A reproducible software workflow for unanchored approximate mub optimization: a case study in dimension six. External Links: 2607.10615, [Link](https://arxiv.org/abs/2607.10615) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-54"></a>\[54\] H. Führ and Z. Rzeszotnik (2015) On biunimodular vectors for unitary matrices. Linear Algebra and its Applications 484, pp. 86–129. Cited by: [7.4.§](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS4.p2.2), [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§III.2](https://arxiv.org/html/2611.06917v1#S3.SS2.p1.1).
- <a id="ref-55"></a>\[55\] M. P. Colomer, L. Mortimer, I. Frérot, M. Farkas, and A. Acín (2022) Three numerical approaches to find mutually unbiased bases using Bell inequalities. Quantum 6, pp. 778. External Links: [Document](https://dx.doi.org/10.22331/q-2022-08-17-778), [Link](https://doi.org/10.22331/q-2022-08-17-778), ISSN 2521-327X Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§IV.3](https://arxiv.org/html/2611.06917v1#S4.SS3.p3.1).
- <a id="ref-56"></a>\[56\] E. A. Aguilar, J. J. Borkała, P. Mironowicz, and M. Pawłowski (2018) Connections between mutually unbiased bases and quantum random access codes. Phys. Rev. Lett. 121, pp. 050501. External Links: [Document](https://dx.doi.org/10.1103/PhysRevLett.121.050501), [Link](https://link.aps.org/doi/10.1103/PhysRevLett.121.050501) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§IV.3](https://arxiv.org/html/2611.06917v1#S4.SS3.p3.1).
- <a id="ref-57"></a>\[57\] S. Brierley and S. Weigert (2010) Mutually unbiased bases and semi-definite programming. Journal of Physics: Conference Series 254 (1), pp. 012008. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§IV.1](https://arxiv.org/html/2611.06917v1#S4.SS1.p2.1).
- <a id="ref-58"></a>\[58\] S. Gribling and S. Polak (2024) Mutually unbiased bases: polynomial optimization and symmetry. Quantum 8, pp. 1318. External Links: [Document](https://dx.doi.org/10.22331/q-2024-04-30-1318), [Link](https://doi.org/10.22331/q-2024-04-30-1318), ISSN 2521-327X Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1).
- <a id="ref-59"></a>\[59\] L. Mortimer (2025) Mutually unbiased bases as a commuting polynomial optimization problem. Phys. Rev. A 112, pp. 042211. External Links: [Document](https://dx.doi.org/10.1103/m8qd-x1js), [Link](https://link.aps.org/doi/10.1103/m8qd-x1js) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§IV.1](https://arxiv.org/html/2611.06917v1#S4.SS1.p2.1).
- <a id="ref-60"></a>\[60\] S. Brierley and S. Weigert (2008) Maximal sets of mutually unbiased quantum states in dimension 6. Phys. Rev. A 78, pp. 042312. External Links: [Document](https://dx.doi.org/10.1103/PhysRevA.78.042312), [Link](https://link.aps.org/doi/10.1103/PhysRevA.78.042312) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p3.1), [§IV.1](https://arxiv.org/html/2611.06917v1#S4.SS1.p1.1), [§IV.1](https://arxiv.org/html/2611.06917v1#S4.SS1.p2.1).
- <a id="ref-61"></a>\[61\] D. McNulty and S. Weigert (2026) Mutually Unbiased Bases in Composite Dimensions – A Review. Quantum 10, pp. 2051. External Links: [Document](https://dx.doi.org/10.22331/q-2026-04-01-2051), [Link](https://doi.org/10.22331/q-2026-04-01-2051), ISSN 2521-327X Cited by: [10.§](https://arxiv.org/html/2611.06917v1#A0.SS10.SSS0.Px4.p1.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p4.1), [§IV.1](https://arxiv.org/html/2611.06917v1#S4.SS1.p1.1), [§IV.2](https://arxiv.org/html/2611.06917v1#S4.SS2.p1.1).
- <a id="ref-62"></a>\[62\] Á. K. Matszangosz and F. Szöllősi (2024) A characterization of complex hadamard matrices appearing in families of mub triplets. Designs, Codes and Cryptography 92 (12), pp. 4313–4333. Cited by: [6.3.§](https://arxiv.org/html/2611.06917v1#A0.SS6.SSS3.p1.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p4.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p6.1), [§III.1](https://arxiv.org/html/2611.06917v1#S3.SS1.p1.1).
- <a id="ref-63"></a>\[63\] M. Matolcsi, Á. K. Matszangosz, D. Varga, and M. Weiner (2026) Triplets of mutually unbiased bases. Journal of Algebraic Combinatorics 63 (2), pp. 26. External Links: [Document](https://dx.doi.org/10.1007/s10801-026-01506-x), ISBN 1572-9192, [Link](https://doi.org/10.1007/s10801-026-01506-x) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p4.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p6.1), [§III.1](https://arxiv.org/html/2611.06917v1#S3.SS1.p1.1), [§III.1](https://arxiv.org/html/2611.06917v1#S3.SS1.p3.2), [§IV](https://arxiv.org/html/2611.06917v1#S4.p2.1).
- <a id="ref-64"></a>\[64\] M. Cárdenes Wuttig and J. Tindall (2026) A complete classification of complex hadamard matrices of order six. External Links: 2608.18053, [Link](https://arxiv.org/abs/2608.18053) Cited by: [9.§](https://arxiv.org/html/2611.06917v1#A0.SS9.p3.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p5.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p7.1), [§II.1](https://arxiv.org/html/2611.06917v1#S2.SS1.SSS0.Px2.p4.1), [§II.1](https://arxiv.org/html/2611.06917v1#S2.SS1.p1.2), [§V.1](https://arxiv.org/html/2611.06917v1#S5.SS1.p1.6).
- <a id="ref-65"></a>\[65\] M. Cárdenes Wuttig and J. Tindall (2026) More mutually unbiased bases. External Links: 2609.40311, [Link](https://arxiv.org/abs/2609.40311) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p5.1), [§IV.2](https://arxiv.org/html/2611.06917v1#S4.SS2.p1.1), [§IV.3](https://arxiv.org/html/2611.06917v1#S4.SS3.p3.1).
- <a id="ref-66"></a>\[66\] H. Sun (2026) Mutually unbiased bases: common states, completion, and extension obstructions. External Links: 2610.12180, [Link](https://arxiv.org/abs/2610.12180) Cited by: [10.§](https://arxiv.org/html/2611.06917v1#A0.SS10.SSS0.Px4.p1.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p5.1), [§IV.1](https://arxiv.org/html/2611.06917v1#S4.SS1.p1.1).
- <a id="ref-67"></a>\[67\] A. Ranchin (2026) A new non-affine family in the karlsson-szollosi intersection. External Links: 2610.33207, [Link](https://arxiv.org/abs/2610.33207) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p5.1).
- <a id="ref-68"></a>\[68\] F. Szöllősi (2012) Complex hadamard matrices of order 6: a four-parameter family. Journal of the London Mathematical Society 85 (3), pp. 616–632. External Links: [Document](https://dx.doi.org/https%3A//doi.org/10.1112/jlms/jdr052), [Link](https://londmathsoc.onlinelibrary.wiley.com/doi/abs/10.1112/jlms/jdr052) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p5.1), [§V.1](https://arxiv.org/html/2611.06917v1#S5.SS1.p1.6).
- <a id="ref-69"></a>\[69\] J. Wu, Z. Liu, and S. Wu (2026) Numerical search for extensions of tensor-product mutually unbiased bases in non-prime-power composite dimensions up to 100. Information 17 (8). External Links: [Document](https://dx.doi.org/10.3390/info17080796), ISSN 2078-2489, [Link](https://www.mdpi.com/2078-2489/17/8/796) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p5.1).
- <a id="ref-70"></a>\[70\] OpenAI (2026) The maximum number of mutually unbiased bases in dimension six. Note: OpenAI Math Release preprint [OAI:The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026](https://github.com/openai/math/blob/main/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p5.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p9.1), [§III.2](https://arxiv.org/html/2611.06917v1#S3.SS2.p2.1), [§V.5](https://arxiv.org/html/2611.06917v1#S5.SS5.SSS0.Px1.p1.2).
- <a id="ref-71"></a>\[71\] M. Matolcsi, Z. I. Ruzsa, and M. Weiner (2013) Systems of mutually unbiased hadamard matrices containing real and complex matrices. Australasian Journal of Combinatorics 55, pp. 35–47. External Links: [Link](https://real.mtak.hu/7884/) Cited by: [9.§](https://arxiv.org/html/2611.06917v1#A0.SS9.p3.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p7.1), [§IV](https://arxiv.org/html/2611.06917v1#S4.p3.1).
- <a id="ref-72"></a>\[72\] OpenAI (2026) Exact Fourier certificates for complex Hadamard matrices of order six. Note: OpenAI Math Release preprint [OAI:Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026](https://github.com/openai/math/blob/main/preprints/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026.pdf) Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p7.1), [§I](https://arxiv.org/html/2611.06917v1#S1.p9.1), [§IV](https://arxiv.org/html/2611.06917v1#S4.p3.1).
- <a id="ref-73"></a>\[73\] L. d. Moura and S. Ullrich (2021) The lean 4 theorem prover and programming language. In Automated Deduction – CADE 28, A. Platzer and G. Sutcliffe (Eds.), pp. 625–635. Cited by: [§I](https://arxiv.org/html/2611.06917v1#S1.p8.1).
- <a id="ref-74"></a>\[74\] B. R. Karlsson (2011) H2-reducible complex hadamard matrices of order 6. Linear Algebra and its Applications 434 (1), pp. 239–246. External Links: [Document](https://dx.doi.org/https%3A//doi.org/10.1016/j.laa.2010.08.021), ISSN 0024-3795, [Link](https://www.sciencedirect.com/science/article/pii/S0024379510004295) Cited by: [§II.1](https://arxiv.org/html/2611.06917v1#S2.SS1.SSS0.Px2.p4.1).
- <a id="ref-75"></a>\[75\] M. Cárdenes Wuttig and J. Tindall (2026) Using topology to reveal all mutually unbiased bases in dimension six: proofs, certificates and Lean formalisation. Note: <https://github.com/JoeyT1994/NoFourMUBS>GitHub repository, accessed November 3, 2026 Cited by: [§II.3](https://arxiv.org/html/2611.06917v1#S2.SS3.SSS0.Px4.p1.1), [§V.2](https://arxiv.org/html/2611.06917v1#S5.SS2.p4.2).
- <a id="ref-76"></a>\[76\] O. Andersson and I. Bengtsson (2017) Clifford tori and unbiased vectors. Reports on Mathematical Physics 79 (1), pp. 33–51. Cited by: [7.4.§](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS4.p2.2), [§III.2](https://arxiv.org/html/2611.06917v1#S3.SS2.p1.1).
- <a id="ref-77"></a>\[77\] S. Weigert and T. Durt (2010) Affine constellations without mutually unbiased counterparts. Journal of Physics A: Mathematical and Theoretical 43 (40), pp. 402002. Cited by: [§IV.1](https://arxiv.org/html/2611.06917v1#S4.SS1.p2.1).
- <a id="ref-78"></a>\[78\] F. Johansson (2017) Arb: efficient arbitrary-precision midpoint-radius interval arithmetic. IEEE Transactions on Computers 66 (8), pp. 1281–1292. External Links: [Document](https://dx.doi.org/10.1109/TC.2017.2690633) Cited by: [Phase-ball cover and quartet exclusion.](https://arxiv.org/html/2611.06917v1#Sx2.SS5.SSS0.Px1.p1.1).
- <a id="ref-79"></a>\[79\] M. Liang, L. Chen, F. Long, and X. Qiu (2024) The non-$H_{2}$-reducible matrices and some special complex Hadamard matrices. Quantum Information Processing 23 (7), pp. 278. Cited by: [6.3.§](https://arxiv.org/html/2611.06917v1#A0.SS6.SSS3.p8.1.1).
- <a id="ref-80"></a>\[80\] R. Krawczyk (1969) Newton-algorithmen zur bestimmung von nullstellen mit fehlerschranken. Computing 4 (3), pp. 187–201. Cited by: [7.2.§](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS2.p1.1).
- <a id="ref-81"></a>\[81\] W. Tadej and K. Życzkowski (2008) Defect of a unitary matrix. Linear Algebra and its Applications 429 (2), pp. 447–481. External Links: [Document](https://dx.doi.org/https%3A//doi.org/10.1016/j.laa.2008.02.036), ISSN 0024-3795, [Link](https://www.sciencedirect.com/science/article/pii/S0024379508001237) Cited by: [7.3.§](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS3.p2.1).
- <a id="ref-82"></a>\[82\] D. Singer (2004) A bijective proof of borchardt’s identity. The Electronic Journal of Combinatorics 11 (1), pp. R48. Cited by: [9.1.§](https://arxiv.org/html/2611.06917v1#A0.SS9.SSS1.p1.2).

## Supplementary information

Table [1](https://arxiv.org/html/2611.06917v1#A0.T1) summarizes how each of the major results in this work is verified.

| Result                                                                                                                                                    | How it is verified                                                                                                                                                                                                                                 | File location                                 |
|-----------------------------------------------------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|-----------------------------------------------|
| Reconstruction and connectedness (Theorems [1](https://arxiv.org/html/2611.06917v1#Thmtheorem1) and [2](https://arxiv.org/html/2611.06917v1#Thmtheorem2)) | Exact algebra and certificates, fully formalized in Lean                                                                                                                                                                                           | MinimalReconstruction/, Connectedness/, lean/ |
| The seed balls, the Fourier chart and their symmetry images cover every non-Tao class                                                                     | Interval arithmetic, checked by two independent programs in Arb and Julia                                                                                                                                                                          | PhaseCover/                                   |
| No four MUBs exist                                                                                                                                        | The above Arb and Julia programmes exclude quartets in every seed ball. Meanwhile, an exact cover formalized in Lean excludes them near $F_{6}$, and Lean then derives $N(6)=3$ under the atlas hypotheses checked by Arb and Julia | QuartetExclusion/, lean/                      |
| Triples on $2{,}771$ seed balls and minimum-transition triples on the other four are of known type                                                  | One certificate per ball, checked in Arb and exact arithmetic, with binary64 bounds for Stage C                                                                                                                                                    | TripleClassification/                         |
| Every triple near $F_{6}$ is of known type                                                                                                        | A certified core, the two crossings and a shell of cells, checked in Arb and exact arithmetic, with the same Stage C bounds                                                                                                                        | TripleClassification/                         |
| Fourier vanishing (Proposition [S.8](https://arxiv.org/html/2611.06917v1#Thmproposition8))                                                                | Exact identities of the reconstruction, formalized in Lean                                                                                                                                                                                         | MinimalReconstruction/, lean/                 |

Table 1: How each of the major results in this work is verified and where the corresponding files can be found on the corresponding [Github repository](https://github.com/JoeyT1994/NoFourMUBS/tree/tc-verification-2026-11-04).

### 1. Proofs of the reconstruction and connectedness theorems

This section proves the two global results of the main text. We first find the positive local maxima of $R$ on the seed torus and join them by explicit paths of strict seeds, so that the strict seeds form a connected set (Sec. [1a](https://arxiv.org/html/2611.06917v1#A0.SS6.SSS1)). We then construct the two side blocks and the forced fourth block at every strict seed, and show that the completion is unique and continuous (Sec. [1b](https://arxiv.org/html/2611.06917v1#A0.SS6.SSS2)). Section [1c](https://arxiv.org/html/2611.06917v1#A0.SS6.SSS3) shows that the only classes not reached in this way are those of $F_{6}$ and Tao’s matrix, and Sec. [1d](https://arxiv.org/html/2611.06917v1#A0.SS6.SSS4) combines these results.

Theorem [1](https://arxiv.org/html/2611.06917v1#Thmtheorem1) (Minimal four-phase reconstruction; restated)

For every strict seed $\theta$, the matched completion $H_{+}(\theta)$ exists and is unique up to equivalence, and its class depends continuously on $\theta$. Every complex Hadamard matrix of order six outside the equivalence classes of Tao’s matrix and $F_{6}$ is equivalent to $H_{+}(\theta)$ for some strict seed $\theta$.

Theorem [2](https://arxiv.org/html/2611.06917v1#Thmtheorem2) (Connectedness; restated)

The space $\mathcal{X}$ of non-Tao order-six Hadamard classes is connected.

#### 1a. Positive maxima and connected strict seeds

Every component of $\Omega=\{\theta\in\mathbb{T}^{4}:R(\theta)>0\}$ contains a positive local maximum, and we join all maxima.

Use two ordered triples of unit phases, each with product one:

$$
E(\mathbf{e},\mathbf{o})=\begin{pmatrix}1&1&1\\ 1&e_{1}/o_{2}&o_{1}/e_{3}\\ 1&o_{1}/e_{2}&e_{1}/o_{3}\end{pmatrix}.\tag{35}
$$

For $(a,b,c,d)=(e^{{\rm i}\theta_{1}},e^{{\rm i}\theta_{2}},e^{{\rm i}\theta_{3}},e^{{\rm i}\theta_{4}})$, take $\mathbf{e}=(ad,b,c)/\tau$, $\mathbf{o}=(bc,d,a)/\tau$, $\tau^{3}=abcd$. The traces $U=\sum e_{k}$, $V=\sum o_{k}$ range independently over

$$
\Delta(z)=|z|^{4}+18|z|^{2}-8\operatorname{Re}(z^{3})-27\leq 0,\qquad\partial\{\Delta\leq 0\}=\{2e^{{\rm i}t}+e^{-2{\rm i}t}\}.\tag{36}
$$

The cubic $\lambda^{3}-U\lambda^{2}+\bar{U}\lambda-1$ recovers the first triple up to ordering, and similarly for $V$. Roots vary continuously with the trace, including coincidences, and the map from triple phases to seed phases has determinant three. Thus a seed maximum is also a maximum in $U,V$.

###### Proposition S.1 (Positive local maxima).

The positive local maxima of $R$ are the eighteen seeds obtained by row and column permutations and dephasing of

$$
E_{*}=\begin{pmatrix}1&1&1\\ 1&e^{{\rm i}\alpha}&e^{2{\rm i}\alpha}\\ 1&e^{-{\rm i}\alpha}&e^{-2{\rm i}\alpha}\end{pmatrix},\qquad\alpha=\arccos(1/4),\qquad R(E_{*})=\frac{3^{13}}{2^{12}}.\tag{37}
$$

They all attain the global maximum.

###### Proof.

We consider interior and boundary traces in $\Delta\leq 0$; this boundary differs from $R=0$. Put $A=U+V$, $B=U-V$, $u=|A|^{2}$, $v=|B|^{2}$. Then

$$
g=2v-3u,\qquad\eta=v-2u,\qquad\chi=\tfrac{1}{2}(3u-v)(v-u+12)-2\operatorname{Re}(AB^{2}).\tag{38}
$$

If $\Delta(U)<0$ and $\Delta(V)<0$, both traces can vary freely near the point, and $R>0$ gives $v>2u$. If $\chi=0$, $\partial_{v}R=4(2v-3u)(6v-11u)>0$. If $A=0$, rotating $B$ to $\sqrt{v}$ and varying $A=a$ gives $\partial_{a}R=-2v^{2}(v+12)<0$. Otherwise $\partial_{\phi}R=-4\chi v\sqrt{u}\sin\phi$, where $\phi=\arg(AB^{2})$, so $\phi=0$ or $\pi$ at a positive critical point. The $R$-preserving rotation $(A,B)\mapsto(e^{-2{\rm i}\tau}A,e^{{\rm i}\tau}B)$ gives real $A=a\neq 0$ and $B=\sqrt{v}$, with

$$
f(a,v)=4(2v-3a^{2})^{2}(v-2a^{2})-\left[\tfrac{1}{2}(3a^{2}-v)(v-a^{2}+12)-2va\right]^{2}.\tag{39}
$$

Eliminating $v$ from $f_{a}=f_{v}=0$ leaves, apart from $R=0$,

$$
9a^{6}-135a^{5}+854a^{4}-2838a^{3}+5070a^{2}-4392a+1296=0.\tag{40}
$$

Starting with this polynomial and its derivative, take the negative remainders of successive polynomial divisions. The number of sign changes drops by two from $-\infty$ to $+\infty$. Since the polynomial is positive for $a\leq 0$, both real roots are positive. Substitution into $f_{a}=f_{v}=0$ gives $\chi<0$ at both. The variation $A=ae^{{\rm i}\varepsilon}$ has $R^{\prime\prime}=-4\chi av>0$, so neither is a maximum.

Suppose $\Delta(U)=0$ at a smooth boundary point while $\Delta(V)<0$. The same rotation preserves $R$ and gives $U_{\tau}=(e^{-2{\rm i}\tau}A+e^{{\rm i}\tau}B)/2$. If the derivative of $\Delta(U_{\tau})$ at zero is nonzero, one sign of $\tau$ moves $U_{\tau}$ inside, reducing to the preceding case. If that derivative vanishes, write $U=2z+z^{-2}$ and $V=rz-(r+1)z^{-2}$, with $|z|=1$ and $r\in\mathbb{R}$. Then $\left.\frac{d^{2}}{d\tau^{2}}\Delta(U_{\tau})\right|_{0}=-9(r+2)^{2}(2-z^{3}-z^{-3})^{2}/2<0$, so small nonzero $\tau$ again moves $U_{\tau}$ inside. Equality requires three coincident phases or the other trace on the boundary. For three coincident phases, take $U=3$, $V=x+{\rm i}y$. At positive $R$, $\partial_{y}R=0$ forces $y=0$ and $-1<x<-4/5$, where $\partial_{x}R<0$.

With both traces on the boundary, set $c=\cos((t-s)/2)$, $h=\cos(3(t+s)/2)$ for $U=2e^{{\rm i}t}+e^{-2{\rm i}t}$, $V=2e^{{\rm i}s}+e^{-2{\rm i}s}$. Then

$$
R=-256(2c^{2}+1)^{2}(8c^{4}+4c^{3}h-4c^{2}+1)^{2}(16c^{4}+16c^{3}h+4c^{2}h^{2}-4c^{2}-4ch-1).\tag{41}
$$

At $|c|=1$, $R\leq 0$; at $c=0$ the only critical point is the saddle $(0,0)$. For $c\neq 0$, elimination in the interior gives $(4c^{2}-1)(2c^{2}-1)(16c^{4}-4c^{2}-1)=0$. The first two factors give $R=0$. The positive case of the last has $c^{2}=(1+\sqrt{5})/8$, $h=4c^{3}-3c$. At its representative $V=3$, $\cos t=(\sqrt{5}-3)/4$, splitting the repeated phases by $U(\varepsilon)=2e^{{\rm i}t}\cos\varepsilon+e^{-2{\rm i}t}$ gives $R^{\prime\prime}(0)=330(23\sqrt{5}-51)>0$. On $h=1$, positivity requires $-1/2<c<1/2$; the same polynomial root count for $R_{c}(c,1)$ leaves only $c=1/4$. The case $h=-1,c=-1/4$ gives the same traces. Ordering the triples gives the eighteen seeds below. A global maximum is positive and must be among them, so permutation invariance proves the proposition. ∎

##### Joining the maxima.

To join the maxima through $R>0$, let $\mathbf{e}^{(i)}(t)$ have entry $e^{-2{\rm i}t}$ at position $i$ and $e^{{\rm i}t}$ elsewhere, and let $\theta_{ij}(t,s)$ be the seed of $E(\mathbf{e}^{(i)}(t),\mathbf{e}^{(j)}(s))$. The $3\times 3$ positions and two signs of $\alpha$ give the eighteen distinct maxima:

$$
\theta_{ij}(\alpha,-\alpha),\quad\theta_{ij}(-\alpha,\alpha),\qquad i,j=1,2,3.\tag{42}
$$

Join each along $\theta_{ij}(t,-t)$ to $t=\pm\pi/2$. For $c=\cos t\in[0,1/4]$,

$$
R(\theta_{ij}(t,-t))=256(1-2c)(1+2c)^{5}(1+2c^{2})^{2}(4c^{3}-2c+1)^{2}>0.\tag{43}
$$

The endpoints lie on the nine curves $\{\theta_{ij}(t,t+\pi)\}$, where $R=256$. For $i=j=1$ the entries are $(z,-z,-z,z)$, $z=-e^{-3{\rm i}t}$, giving the main-text curve. At $(t,s)=(0,\pi)$ all curves with fixed $j$ meet because $\mathbf{e}=(1,1,1)$; at $(\pi,0)$ all with fixed $i$ meet because $\mathbf{o}=(1,1,1)$. Thus all nine curves and eighteen maxima are joined. Hence $\Omega$ is connected and, being open in four phase coordinates, path connected.

#### 1b. Reconstruction of the side blocks

We write $H[I,J]$ for the submatrix with row set $I$ and column set $J$, both in increasing order, where $I^{c},J^{c}$ denote their complements in $\{1,\ldots,6\}$.

Use the overlaps and invariants of Methods Eqs. ([14](https://arxiv.org/html/2611.06917v1#S5.E14))–([16](https://arxiv.org/html/2611.06917v1#S5.E16)), writing $z=-\Psi(S)/g$ for the reconstruction value $\zeta$. At a strict seed,

$$
z_{\pm}=\frac{\chi\pm{\rm i}\sqrt{R}}{2g}=-\frac{\Psi_{\mp}}{g}.\tag{44}
$$

For the main-text family $H(t)=\left(\begin{smallmatrix}F_{3}&F_{3}\\ F_{3}D(t)&-F_{3}D(t)\end{smallmatrix}\right)$, with $D(t)=\operatorname{diag}(1,e^{{\rm i}t},1)$ and $0\leq t\leq\pi/2$, take $I=\{2,4,6\}$ and $J=\{1,3,5\}$. Then

$$
\Psi(H(t)[I,J^{c}])=-3e^{-2{\rm i}t}(2e^{{\rm i}t}-1)^{3}=\overline{\Psi(H(t)[I^{c},J])}.\tag{45}
$$

Its imaginary part is $-6\sin t(1+\cos t)<0$ for $t>0$. Hence $R=144\sin^{2}t(1+\cos t)^{2}>0$, giving a strict corner with both blocks and opposite signs. This supplies the starting point for existence below and the path to $F_{6}$ at $t=0$.

For either overlap matrix $G$ in Methods Eq. ([13](https://arxiv.org/html/2611.06917v1#S5.E13)), use its $s,t,r,X,Y,Z$ and the reconstruction formulas in Methods. Here $P_{j},c_{j},\lambda_{j}$ for $j=1,2,3$ denote the corresponding Methods quantities with $\zeta=z$, where $z$ is a root from Eq. ([44](https://arxiv.org/html/2611.06917v1#A0.E44)). For $R>0$ the denominators are nonzero and $|\lambda_{j}|=1$, as shown below. A unit-entry block with $BB^{\dagger}=G$ satisfies

$$
g=|\det B|^{2},\qquad\eta=|\operatorname{perm}B|^{2},\qquad\chi=-2\operatorname{Re}\Psi(B),\qquad|\Psi(B)|^{2}=g^{2}\eta.\tag{46}
$$

###### Proposition S.2 (Reconstruction of $B$ and $C$).

For $R(\theta)>0$, both overlap matrices (Methods) are positive definite, $g>0$, and each root determines a block with the required overlap matrix and entries of magnitude one, unique up to column phases and permutations. Construct $C$ by applying this to $C^{T}$. Equations ([46](https://arxiv.org/html/2611.06917v1#A0.E46)) and ([6](https://arxiv.org/html/2611.06917v1#S2.E6)) also hold at $g=0$; only $z$ requires $g>0$.

###### Proof.

Expanding after multiplying by products of the unit entries proves the identities without assuming $g>0$. For $R>0$, $\eta+|\det E|^{2}=36-4p$ and $g=\eta+2(9-p)$ give $p<9$, $g>0$. The principal minors of the overlap matrix $3,9-X,g$ are positive. Also,

$$
|P_{j}|^{2}=g^{2}+c_{j}\chi+c_{j}^{2}\eta=\eta\left(c_{j}+\frac{\chi}{2\eta}\right)^{2}+\frac{R}{4\eta}>0,\tag{47}
$$

which gives $|\lambda_{j}|=1$ using $z+\bar{z}=\chi/g$ and $|z|^{2}=\eta$. To prove existence, write a block with first row $(1,1,1)$ as $S(\phi)$, where $\phi$ gives the six remaining phases. Its overlap map and, by differentiation, its Jacobian are

$$
\displaystyle\gamma(\phi) \displaystyle=(\operatorname{Re}s,\operatorname{Im}s,\operatorname{Re}t,\operatorname{Im}t,\operatorname{Re}r,\operatorname{Im}r),\tag{48}
$$

$$
\displaystyle|\det D\gamma(\phi)| \displaystyle=\tfrac{1}{4}|\operatorname{Im}\Psi(S(\phi))|,
$$

Fix $\Psi(B)=\Psi_{-}$, $\Psi(C)=\Psi_{+}$. The nonzero Jacobians make the seeds admitting both blocks open in $\Omega$. Compactness of the normalized block phases makes this set closed: limits satisfy the overlap equations and retain the chosen roots, whose imaginary parts cannot vanish in $\Omega$. It is nonempty by Eq. ([45](https://arxiv.org/html/2611.06917v1#A0.E45)), so connectedness gives existence throughout $\Omega$. Conjugating the construction at the conjugate seed gives the other roots. The preceding connectedness proof used only $R$.

To prove uniqueness, set the first row to one and write the block as $S=(\mathbf{1};x;y)$. Put $u=\prod_{j}x_{j}$, $v=\prod_{j}y_{j}$. The same identities give

$$
u=\lambda_{1}\bar{\lambda}_{2},\qquad v=\lambda_{1}\bar{\lambda}_{3},\qquad\operatorname{perm}S=z\lambda_{1}.\tag{49}
$$

The cubics in Methods, with $y_{j}$ in place of $z_{j}$, fix the entries of each row up to ordering. Choose an ordering of $x$. The quantities $\sum_{j}y_{j}=t$, $\sum_{j}x_{j}y_{j}=st-\operatorname{perm}S$ and $\sum_{j}\bar{x}_{j}y_{j}=r$ are fixed. If the $x_{j}$ are distinct, the coefficient matrix of these three equations for $y$ is invertible: multiplying column $j$ by $x_{j}$ gives a Vandermonde matrix. If $x=(a,a,b)$ with $a\neq b$, the first two sums fix $y_{3}$ and $y_{1}+y_{2}$, while $v$ fixes $y_{1}y_{2}$. Only an interchange of the first two columns remains. All three $x_{j}$ cannot coincide because $g>0$. This proves uniqueness up to column permutations, including when entries coincide. ∎

###### Proposition S.3 (Completion and continuity).

For any reconstructed blocks $B,C$ with roots $(z_{+},z_{-})$ or $(z_{-},z_{+})$, the formula for the fourth block $D$ gives entries of magnitude one and completes the strict corner to a Hadamard matrix. The first choice defines a continuous map $f_{+}$ from $\Omega$ to Hadamard equivalence classes.

###### Proof.

Block orthogonality gives $HH^{\dagger}=6I_{6}$. For normalized $B,V=C^{T}$ with roots $z,w$, put $W=\bar{V}(|D_{kl}|^{2}-1)_{kl}\bar{B}^{T}$. Each row and column of $D$ has squared norm three, so the first row and column of $W$ vanish. The sums $\sum_{k}S_{ak}\overline{S_{ck}S_{ik}}$ for a normalized block $S$ are affine in its root by Eq. ([49](https://arxiv.org/html/2611.06917v1#A0.E49)) and $z^{2}=(\chi/g)z-\eta$. Substituting these expressions into $W$ and reducing $z^{2},w^{2}$ with their quadratic equations expresses each remaining entry as a linear combination of $z+w-\chi/g$ and $zw-\eta$, with coefficients depending only on the seed. For conjugate roots,

$$
z+w=\chi/g,\qquad zw=\eta\quad\Longrightarrow\quad W=0.\tag{50}
$$

Since $B,V$ are invertible, $W=0$ forces every entry of $D$ to have magnitude one. ∎

##### Continuity and orientation.

The nonzero Jacobians in Eq. ([48](https://arxiv.org/html/2611.06917v1#A0.E48)) give unique analytic local blocks $B,C$ by the implicit function theorem; $g>0$ makes $D$ analytic too. Uniqueness therefore makes $f_{+}$ continuous in the phase distance of Eq. ([65](https://arxiv.org/html/2611.06917v1#A0.E65)), with the local analyticity required below. Corner permutations extend to the full matrix and preserve the roots. Thus all eighteen maximal seeds (see Fig. [2](https://arxiv.org/html/2611.06917v1#S2.F2)) give the same Hadamard class.

#### 1c. Fourier families and exceptional classes

We exclude equal roots at strict Fourier-family corners and identify their only class with $R=0$ everywhere. For $F=F_{3}$ and $v=(1,p,q)$, write \[[62](#ref-62), Eq. (1)\] $\mathcal{F}(p,q)=\left(\begin{smallmatrix}F&D_{v}F\\ F&-D_{v}F\end{smallmatrix}\right)$, $D_{v}=\operatorname{diag}(v)$. Its paired rows $(i,i+3)$ have the same left half and opposite right halves. For every three-element row and column set,

$$
\Psi(\mathcal{F}(p,q)[I,J^{c}])=\overline{\Psi(\mathcal{F}(p,q)[I^{c},J])}.\tag{51}
$$

If the selected rows contain a complete pair, so do the complementary rows. Direct expansion gives $\Psi=0$ when all columns lie in one half and $24$ when both halves are used. Otherwise choose one member of each pair, absorbing its sign into $v_{i}$. If all columns lie in one half, both blocks are equivalent to $F$, with $\Psi=81$.

If both halves are used, column ordering and rephasing give, with $\omega=e^{2\pi{\rm i}/3}$,

$$
E=\begin{pmatrix}1&1&v_{1}\\ 1&\omega&v_{2}\\ 1&\omega^{2}&v_{3}\end{pmatrix},\qquad D=\begin{pmatrix}1&-v_{1}&-v_{1}\\ \omega^{2}&-\omega v_{2}&-\omega^{2}v_{2}\\ \omega&-\omega^{2}v_{3}&-\omega v_{3}\end{pmatrix}.\tag{52}
$$

Reversing columns makes $D$ equivalent to $\bar{E}$, proving Eq. ([51](https://arxiv.org/html/2611.06917v1#A0.E51)).

For $p=e^{{\rm i}\alpha}$, $q=e^{{\rm i}\beta}$, expansion and the four sign choices between paired rows give

$$
\max_{\rm corners}R=36\bigl(|\sin(2\beta-\alpha)|+|\sin(\alpha+\beta)|+|\sin(\beta-2\alpha)|\bigr)^{2}.\tag{53}
$$

It vanishes exactly at $\alpha=a\pi/3$, $\beta=b\pi/3$, $0\leq a,b<6$, $a+b\equiv 0\pmod{3}$. Pair exchanges change the signs of $p,q$; cyclic right-column permutations multiply them by $(\omega^{k},\omega^{2k})$. These set $p=1$, then $q=\pm 1$, whose sign can be removed. Thus every such matrix is equivalent to $F_{2}\otimes F_{3}\sim F_{6}$. Transposition gives the same results for the transposed family.

###### Proposition S.4 (Equal roots at a strict corner).

If $B,C$ at a strict corner do not have conjugate roots, the Hadamard matrix is equivalent to Tao’s matrix.

###### Proof.

The two distinct roots are conjugate, so $B,C$ have equal roots. Compare $H$ with the conjugate-root completion $H_{0}$ having the same first three rows $T=[E\ B]$.

Normalized blocks with different roots cannot share a column. Removing a shared column would leave rank-two matrices with the same overlap matrix, related by a unitary fixing $(1,1)$. It preserves each row’s mean and multiplies its difference by a phase $\lambda$. A row $(u,v)$ keeps entries of magnitude one only if $\operatorname{Im}\lambda\,\operatorname{Im}(u\bar{v})=0$. A nonreal row ratio forces $\lambda=\pm 1$, giving the same block up to a column interchange and hence the same root. Otherwise all rows have $u=\pm v$, allowing infinitely many blocks, contrary to Proposition [S.2](https://arxiv.org/html/2611.06917v1#Thmproposition2).

Put $Q=T^{\dagger}T/6$, $P=I-Q$. These rank-three projections have diagonal $1/2$. The normalized bottom rows of $H,H_{0}$, after taking adjoints, give two orthonormal bases of the range of $P$ sharing no ray. Their two-dimensional spaces of traceless diagonal Hermitian operators intersect only at zero: a common nonzero operator would have a one-dimensional eigenspace. On the range of $P$, the Hermitian operators form a nine-dimensional real space. Each $Pe_{j}e_{j}^{\dagger}P$ is orthogonal to both diagonal spaces under the trace inner product, since its expectation in every basis vector is $1/6$. Six operators in a space of dimension at most five are dependent, so $PD_{w}P=0$ for a nonzero real diagonal $D_{w}$.

Since $|P_{jk}|=|Q_{jk}|$, the Frobenius norms of $PD_{w}P,QD_{w}Q$ agree. Both vanish, giving

$$
QD_{w}+D_{w}Q=D_{w},\qquad(w_{j}+w_{k})Q_{jk}=0\ (j\neq k),\qquad\sum_{j}w_{j}=0.\tag{54}
$$

If all $|w_{j}|$ agree, there are three of each sign; columns of $T$ with the same sign are orthogonal. Otherwise group indices by $|w_{j}|$. Each diagonal block of the projection $Q$ has integer trace equal to half its size, so one block has size two. The corresponding columns of $T$ are proportional and orthogonal to the others. Rephase their direction to $(1,1,1)^{T}$. The other columns are then multiples of the two nonconstant columns of $F_{3}$, both of which occur because $T$ has rank three. In either case $H$ contains a $3\times 3$ Hadamard block.

The classification of order-six Hadamards containing a $3\times 3$ Hadamard subblock is related to Ref. \[[79](#ref-79), Lemma 11\]. We give the argument here with both transpose orientations retained. Normalize this block to $F=F_{3}$, with $\omega=e^{2\pi{\rm i}/3}$. The other three blocks are also order-three Hadamards. Equivalence to $F$, absorbing cyclic permutations and reversals into phases, gives the following form with unit parameters $v=(1,p,q)$, $w=(1,r,s)$:

$$
H(v,w)=\begin{pmatrix}F&D_{v}F\\ FD_{w}&-\tfrac{1}{3}FD_{w}F^{\dagger}D_{v}F\end{pmatrix},\quad D_{v}=\operatorname{diag}(1,p,q),\quad D_{w}=\operatorname{diag}(1,r,s).\tag{55}
$$

The bottom-right block has squared row and column norms three. Flatness leaves four real conditions whose Fourier sums give

$$
a_{\pm}(p,q)a_{\pm}(r,s)=0,\qquad a_{\pm}(p,q)=1/p+\omega^{\pm 1}p/q+\omega^{\mp 1}q.\tag{56}
$$

Both $a_{\pm}(p,q)$ vanish exactly when $p^{3}=1$, $q=p^{2}$, making $v$ a column of $F$. Such a $v$ or $w$ gives a Fourier family or its transpose. Otherwise each pair makes one function vanish. Its three unit summands have product one, so all parameters are cube roots of unity. Cyclic permutations let us set $p=r=1$, leaving $q,s\in\{\omega,\omega^{2}\}$ with $q\neq s$. The two choices are transposes. For $q=\omega^{2},s=\omega$, row order $(1,4,5,2,6,3)$ gives Tao’s symmetric representative. Equation ([51](https://arxiv.org/html/2611.06917v1#A0.E51)) excludes the Fourier families from the assumed equal-root case, leaving Tao’s matrix. ∎

##### Singular minors and conjugate rows.

A singular $3\times 3$ matrix with entries of magnitude one has proportional rows or columns. At rank two, writing one row as $\alpha$ times a second plus $\beta$ times a third gives $2\operatorname{Re}(\bar{\alpha}\beta z_{j})=1-|\alpha|^{2}-|\beta|^{2}$, $|z_{j}|=1$. If $\alpha\beta\neq 0$, a line meets the unit circle at most twice, so two coordinate ratios agree. In an order-six Hadamard, proportional rows in a minor give complete rows $(1,1,1;1,1,1)$ and $(1,1,1;-1,-1,-1)$ after rephasing. The other rows sum to zero on both halves, which are therefore multiples of nonconstant Fourier rows. Orthogonality pairs equal Fourier directions with opposite right phases, giving $\mathcal{F}(p,q)$; proportional columns give its transpose.

Three complete rows $(\mathbf{1};x;\bar{x})$ also force a Fourier family. Orthogonality gives $\sum x_{j}=\sum x_{j}^{2}=0$. Let $e_{k}$ be the sum of all products of $k$ distinct entries of $x$. Orthogonality and $e_{6-j}=e_{6}\bar{e}_{j}$ give $e_{1}=e_{2}=e_{4}=e_{5}=0$. Thus the polynomial with the six entries as roots is

$$
\prod_{j=1}^{6}(T-x_{j})=T^{6}-e_{3}T^{3}+e_{6}.\tag{57}
$$

This is quadratic in $T^{3}$, so the entries are the three cube roots of each of two numbers. Ordering them puts these rows in $[F\ D_{v}F]$ with $v=(1,u,u^{-1})$. Since $a_{\pm}(u,u^{-1})=\omega^{\pm 1}(u^{3}-1)/u$, Eq. ([56](https://arxiv.org/html/2611.06917v1#A0.E56)) makes either $v$ or $w$ a column of $F$, giving a Fourier family or its transpose.

###### Proposition S.5 (Vanishing of $R$ at every corner).

An order-six Hadamard has $R=0$ at all $400$ three-row, three-column corners if and only if it is equivalent to $F_{6}$.

###### Proof.

Every corner has $R\geq 0$ by Eq. ([6](https://arxiv.org/html/2611.06917v1#S2.E6)). If a minor is singular or three rows have the conjugate form above, Eq. ([53](https://arxiv.org/html/2611.06917v1#A0.E53)) gives $F_{6}$. Assume that all corners have $R=0$ and neither preceding reduction applies. We constrain the overlap invariants $p,J$ of a three-row block, then rule out the remaining values using orthogonality of the complete rows.

Normalize three complete rows to $(\mathbf{1};x;y)$ and let $E_{A}$ be the block in column triple $A$. Its overlap entries are $s=\sum_{A}x_{j}$, $t=\sum_{A}y_{j}$, $r=\sum_{A}\bar{x}_{j}y_{j}$. The complementary block has overlaps $-s,-t,-r$, preserving $p$ and reversing $J$. Put $W=XY+XZ+YZ-XYZ$ and $D_{C}=\Psi(E_{C})-\overline{\Psi(E_{C})}=0$. For an invertible block with row products $u,v$, define $\lambda_{1}=-uv\,\overline{\det E_{A}}/\det E_{A}$, $\lambda_{2}=\lambda_{1}/u$, $\lambda_{3}=\lambda_{1}/v$. The identities used for reconstruction give $(g+c_{j}z)\lambda_{j}=P_{j}$ for the real root $z$. This equation remains valid when its coefficient vanishes.

If $J=0$, the two equations $R=0$ give $g=3z^{2}>0$, $p=9-z^{2}$, $W=z^{2}(z+3)^{2}$, $-3\leq z\leq 3$. The values $z=-3,-2$ give $p=0,5$. Otherwise put $\tau=z+3$. The denominators $z(3\tau-X)$ and their relabellings are nonzero: $X=3\tau$ would give $(Y-Z)^{2}=3z(z+2)^{2}\tau^{2}/(3z+8)<0$. Here nonnegativity forces $-3<z<0$ and $3z+8>0$. Relabel and rephase so $s,t>0$. Order the columns so that $A$ consists of columns $1,2,3$. Write $D_{ij}$ for $D_{C}$ when column $i$ of this block is replaced by column $j$, where $i=1,2,3$ and $j=4,5,6$. Expanding the two vanishing sums

$$
\sum_{i=1}^{3}\sum_{j=4}^{6}x_{j}D_{ij}=0,\qquad\sum_{i=1}^{3}\sum_{j=4}^{6}(s-x_{i})y_{j}D_{ij}=0\tag{58}
$$

with these identities gives $XYZ=(1-z)\tau^{3}$. In the separate square-sum elimination over all twenty corners, the moment denominator $(\prod_{i}(3z+9-X_{i}))^{3}$ is nonzero by the case just excluded, and the discarded factor $z^{2}\tau^{4}+(z+2)^{2}XYZ$ is positive. Consequently

$$
(T-X)(T-Y)(T-Z)=(T-\tau)^{2}(T-(1-z)\tau).\tag{59}
$$

Relabel so $X=Y=\tau$ and rephase so $s=t=\sqrt{\tau}$. Then $\lambda_{1}=1$, $\operatorname{perm}E_{A}=z$ and $\sum_{A}x_{j}y_{j}=st-\operatorname{perm}E_{A}=3$. Each summand is one, so $y_{j}=\bar{x}_{j}$. The complementary half has $s^{\prime}=t^{\prime}=-\sqrt{\tau}$ and the same $z$, giving the same conclusion there. This is the conjugate row form already excluded.

For $J\neq 0$, exchange halves so $J>0$. The equations $R(p,\pm J,W)=0$ give

$$
W=\frac{2J^{2}+p(p-3)(p-9)}{p-15},\qquad 4J^{2}+(p-9)^{3}(p-5)=0.\tag{60}
$$

Since $p+J\leq 9$, put $k=2J/(9-p)^{2}>0$. Then $p=9-4/(1+k^{2})$, $J=8k/(1+k^{2})^{2}$. The row-product denominators on the two halves are

$$
L_{j,\pm}=3(9-p)\pm J-\frac{2(1\pm k)c_{j}}{1+k^{2}}.\tag{61}
$$

Expanding $\sum_{C}D_{C}=0$ gives $(sr\bar{t}-\bar{s}\bar{r}t)(X-Y)(Y-Z)(Z-X)=0$. Thus two moduli agree or $sr\bar{t}$ is real. If two moduli agree, relabel so $X=Y$. The equation for $W$ gives their common value $2/(1+k^{2})$ or $(3k^{2}\pm 2k+1)/(1+k^{2})$. If $sr\bar{t}$ is real, $XYZ=16k^{2}/(1+k^{2})^{4}$. Substitution in the second vanishing sum $\sum_{C}(\sum_{j\in C}x_{j}y_{j})D_{C}=0$ rules out all four cases when every $L_{j,\pm}\neq 0$. The resulting nonzero factors are $k^{2}(3k^{4}+2k^{2}+3)$, $k^{2}(3k^{2}+1)^{2}$ and $k^{2}(1+k^{2}Z)$. Hence some denominator vanishes. Factoring their product in these four cases leaves the positive possibilities

$$
k=1/3,\quad k=1,\quad 3k^{3}+k^{2}+k-1=0.\tag{62}
$$

These give $p=27/5$, $p=7$ and $p=p_{*}$, respectively; eliminating $k$ in the last case gives the cubic below. Exchanging halves supplies both signs of $J$. The possibilities obtained in the two cases are

$$
(p,J)=(0,0),\ (5,0),\ (7,\pm 2),\ (27/5,\pm 54/25),\quad\text{or }p=p_{*},\qquad p_{*}^{3}-17p_{*}^{2}+107p_{*}-243=0.\tag{63}
$$

For $p=27/5$, $X=Y=Z=9/5$.

Finally, for any fixed column $c$, orthogonality gives

$$
\sum_{C\ni c}p_{C}=54,\qquad\sum_{C\ni c}J_{C}=0,\qquad\sum_{C\ni c}X_{C}^{2}\geq 54.\tag{64}
$$

The last sum is $54+|\sum_{j}u_{j}^{2}|^{2}$ for the overlap phases $u_{j}$ of two rows. Also, $\sum_{C\ni c}|\det E_{C}|^{2}=108$ yields the middle equality. The cubic for $p_{*}$ has positive derivative and no root modulo five, so its unique real root is irrational and the first equality excludes it. Writing the middle sum as $2A+(54/25)B=0$ with $|A|,|B|\leq 10$ gives $A=B=0$. If $n_{5},n_{7},n_{e}$ count the ten corners with $p=5,7,27/5$, then $25n_{5}+35n_{7}+27n_{e}=270$, $n_{7},n_{e}$ are even and their total is at most ten. Only $(0,0,10)$ and $(8,2,0)$ remain. The first gives $\sum X_{C}^{2}=162/5<54$. In the second, the two $p=7$ corners $C_{1},C_{2}$ have opposite $J$. A column belonging to $C_{1}$ but not to $C_{2}$ lies in $C_{1},C_{2}^{c}$, whose equal nonzero $J$ values contradict the same count at that column. This exhausts the alternatives. Equation ([53](https://arxiv.org/html/2611.06917v1#A0.E53)) proves the converse. ∎

#### 1d. Proof of both theorems

###### Proof of Theorems [1](https://arxiv.org/html/2611.06917v1#Thmtheorem1) and [2](https://arxiv.org/html/2611.06917v1#Thmtheorem2).

Exchanging both block rows and block columns replaces $\left(\begin{smallmatrix}E&B\\ C&D\end{smallmatrix}\right)$ by $\left(\begin{smallmatrix}D&C\\ B&E\end{smallmatrix}\right)$. The new corner is strict, since $R(D)=4(\operatorname{Im}\Psi(C))^{2}=R(\theta)>0$, and the new $B$ has the opposite imaginary-part sign. Uniqueness therefore represents the same class with the $H_{+}$ choice after changing the seed. Thus both choices of conjugate roots reach the same classes as the seed varies; their completions at a fixed seed need not be equivalent.

The continuous image $f_{+}(\Omega)$ is path connected, and Eq. ([45](https://arxiv.org/html/2611.06917v1#A0.E45)) joins it to $[F_{6}]$. Tao’s isolated class, distinct from $[F_{6}]$ \[[8](#ref-8), Lemma 3.3 and Secs. 5.6.1, 5.6.4\], is absent. Propositions [S.5](https://arxiv.org/html/2611.06917v1#Thmproposition5) and [S.4](https://arxiv.org/html/2611.06917v1#Thmproposition4) and the block exchange include every other class. Thus $f_{+}(\Omega)\cup\{[F_{6}]\}=\mathcal{X}$, proving Theorems [1](https://arxiv.org/html/2611.06917v1#Thmtheorem1) and [2](https://arxiv.org/html/2611.06917v1#Thmtheorem2). ∎

### 2. The phase-ball cover and the exclusion of quartets

This section supplies the local half of the proof. The seed balls and the ball at $F_{6}$ are closed regions of classes; we show that their union is open in the phase distance, so that by Theorem [2](https://arxiv.org/html/2611.06917v1#Thmtheorem2) it is the whole non-Tao space, and that no point of it is a quartet edge. Section [2a](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS1) states the result, Sec. [2b](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS2) encloses the reconstructed matrices on a seed ball, Sec. [2c](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS3) gives the chart at $F_{6}$, Sec. [2d](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS4) the vector covers and pair tests that exclude quartets, and Sec. [2e](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS5) the boundary transfers and the closed subdivisions used later for triples.

#### 2a. Phase distance and the seed cover

For real phase matrices, with entrywise exponentials and phases in radians,

$$
d_{\rm ph}([H],[K])=\inf_{\begin{subarray}{c}e^{{\rm i}Q_{H}}\sim H\\ e^{{\rm i}Q_{K}}\sim K\end{subarray}}\|Q_{H}-Q_{K}\|_{F}.\tag{65}
$$

Equivalence allows row and column rephasings and permutations. We use Euclidean vector and operator norms and list phase entries row by row. The projection onto the space $V$ of matrices with zero row and column sums, and the dephased-corner map, are

$$
h(X)=\left(X_{jk}-\tfrac{1}{6}\sum_{m}X_{jm}-\tfrac{1}{6}\sum_{m}X_{mk}+\tfrac{1}{36}\sum_{m,n}X_{mn}\right)_{j,k=1}^{6},\tag{66}
$$

$$
L(Q)=(Q_{ab}-Q_{a1}-Q_{1b}+Q_{11})_{a,b=2,3},\qquad Lh=L.\tag{67}
$$

###### Proposition S.6 (Exclusion on the seed cover; computer-assisted).

Let $W$ be the union of the images of the stored closed seed balls and the closed parameter ball through $F_{6}$, including their conjugates, transposes and conjugate transposes. In the phase distance of Eq. ([65](https://arxiv.org/html/2611.06917v1#A0.E65)), $W$ is open, closed, nonextendable, and contains $F_{6}$ in a patch interior.

###### Proof.

Compactness makes $W$ closed. The checks below establish exclusion, openness of interior images and transfer of every boundary class into an interior image. Hence $W$ is open and connectedness makes it the non-Tao space. Conjugation preserves overlaps; changing to the $H/\sqrt{6}$ basis and conjugating gives $H^{T}$, so exclusion respects the stated symmetries. ∎

#### 2b. Completion enclosures on a seed ball

For a square system $F$ and fixed square $Y$, the uniform bounds \[[80](#ref-80)\]

$$
\|YF(0)\|\leq b,\qquad\sup_{\|z\|\leq\rho}\|I-YDF(z)\|\leq\kappa<1,\qquad b+\kappa\rho<\rho\tag{68}
$$

make $z\mapsto z-YF(z)$ a contraction into the ball interior. The derivative bound implies that $Y$ is invertible, so the fixed point is the unique zero. Uniform bounds give continuous parameter dependence, and joint analyticity gives analytic dependence. This criterion supplies both completion methods below.

The $15$ complex row overlaps give $30$ real equations; row norms are already six. Their derivative and Taylor bounds are

$$
(\Phi_{P}(\delta))_{ab}=\sum_{k}e^{{\rm i}(P_{ak}-P_{bk}+\delta_{ak}-\delta_{bk})},\qquad 1\leq a<b\leq 6,\tag{69}
$$

$$
(J_{P}v)_{ab}={\rm i}\sum_{k}e^{{\rm i}(P_{ak}-P_{bk})}(v_{ak}-v_{bk}),\tag{70}
$$

$$
\|D^{2}\Phi\|\leq 2\sqrt{3},\quad\|D^{3}\Phi\|\leq 2\sqrt{6},\quad\|\Phi_{P}(\delta)-\Phi_{P}(0)-J_{P}\delta\|\leq\sqrt{3}\|\delta\|_{F}^{2},\tag{71}
$$

where $\Phi(q)=\Phi_{0}(q)$; differentiation and Cauchy–Schwarz prove the bounds. At an exact center $q_{0}\in V$, choose $LZ=I_{4}$ and a basis $X$ of $V\cap\ker L$, of dimension $21$. With $J=D\Phi(q_{0})$, verify $(JX)^{T}JX$ invertible and set

$$
\displaystyle W_{1} \displaystyle=((JX)^{T}JX)^{-1}(JX)^{T}, \displaystyle U_{*} \displaystyle=(Z-XW_{1}JZ)M_{\theta_{0}},\tag{72}
$$

$$
\displaystyle H_{2} \displaystyle=-XW_{1}D^{2}\Phi(q_{0})[U_{*},U_{*}], \displaystyle q_{p}(w) \displaystyle=q_{0}+U_{*}w+\tfrac{1}{2}H_{2}[w,w].
$$

For $G(w,z)=W_{1}\Phi(q_{p}(w)+Xz)$, $W_{1}JX=I$, $G(w,0)$ vanishes through second order, and $D_{z}G(0,0)=I$. Contraction on the whole parameter ball follows if

$$
\sup_{\|w\|\leq r_{H}}\|G(w,0)\|+\tau\sup_{\begin{subarray}{c}\|w\|\leq r_{H}\\ \|z\|\leq\tau\end{subarray}}\|D_{z}G(w,z)-I\|<\tau.\tag{73}
$$

The phases $q_{p}(w)+Xz(w)$ have seed $\theta_{0}+M_{\theta_{0}}w$. Near zero, uniqueness identifies them with the analytic Hadamard reconstruction, so all $30$ equations vanish although only $21$ combinations were imposed. The real analytic identity theorem extends this equality to the connected interior, and continuity includes the boundary. Rounding to stored $P,U$ gives $Q=P+Uw+\nu$, $\|\nu\|_{F}\leq n$, provided

$$
n\geq\tfrac{1}{2}\|H_{2}\|r_{H}^{2}+\|X\|\tau+\|q_{0}-P\|_{F}+r_{H}\|U_{*}-U\|.\tag{74}
$$

##### Enclosure on boxes.

Alternatively cover the closed parameter ball by closed boxes $\mathcal{B}$. For the six normalized phases of $B$, let $F(\phi,w)$ be the real and imaginary off-diagonal entries of $S(\phi)S(\phi)^{\dagger}-G_{h}(\theta(w))$, ordered as in $\gamma$. Around a polynomial predictor $\widetilde{\phi}(w)$ verify, entrywise,

$$
|YF(\widetilde{\phi},w)|\leq b,\quad|I-YD_{\phi}F(\widetilde{\phi}+z,w)|\leq A\quad(w\in\mathcal{B},\ |z|\leq\rho),\qquad b+A\rho<\rho,\tag{75}
$$

with $A,b\geq 0$, $\rho>0$. This is Eq. ([68](https://arxiv.org/html/2611.06917v1#A0.E68)) in the norm $\max_{j}|z_{j}|/\rho_{j}$. Apply it also to $C^{T},G_{v}$. For a polynomial $\widetilde{D}$ and approximate inverse $A_{0}$,

$$
\displaystyle D-\widetilde{D} \displaystyle=-(CE^{\dagger}+\widetilde{D}B^{\dagger})(B^{\dagger})^{-1},\tag{76}
$$

$$
\displaystyle(B^{\dagger})^{-1} \displaystyle=\sum_{\ell\geq 0}(I-A_{0}B^{\dagger})^{\ell}A_{0},\qquad\sup_{\mathcal{B}}\|I-A_{0}B^{\dagger}\|_{\infty}<1.
$$

The maximum absolute row-sum norm bounds the geometric tail. For $|z|<1/2$, $|\arg(1+z)-\operatorname{Im}(z-z^{2}/2)|\leq|z|^{3}/[3(1-|z|)]$. Integer phase shifts, projection by $h$, and interval polynomial bounds including rounding then verify

$$
\sup_{w\in\mathcal{B},\,\|w\|\leq r_{H}}\|Q_{\mathcal{B}}(w)-P-Uw\|_{F}\leq n.\tag{77}
$$

Both constructions verify the fixed opposite nonzero signs of $\operatorname{Im}\Psi(B),\operatorname{Im}\Psi(C)$. Propositions [S.2](https://arxiv.org/html/2611.06917v1#Thmproposition2) and [S.3](https://arxiv.org/html/2611.06917v1#Thmproposition3) identify the completion; nearby Hadamards retain an interior seed and these signs, proving openness of interior images. The column and full phase bounds are

$$
r=\max_{c}\|U_{c}\|r_{H}+n,\qquad r_{F}=\|U\|r_{H}+n,\tag{78}
$$

where $U_{c}w$ is column $c$ of $Uw$.

#### 2c. Fourier neighborhood

At $F_{6}$ the side Gram Jacobian is singular, with rank five. Replace the fourth corner phase by $y=-2\operatorname{Im}\Psi(B)$, whose sign selects the matched choice, and use

$$
\theta^{0}=(1,2,2,4)\pi/3,\qquad\xi=(\theta_{1}-\theta_{1}^{0},\theta_{2}-\theta_{2}^{0},\theta_{3}-\theta_{3}^{0},y),\qquad R(E(\theta))=y^{2}.\tag{79}
$$

Since $\partial_{4}R(\theta^{0})=1152\sqrt{3}\neq 0$, the last equation locally recovers $\theta_{4}$. With $\xi=(u_{1},u_{2},u_{3},y)$, $\phi^{0}=(3,4,5,0,2,4)\pi/3$ and $B=S(\phi^{0}+\varphi_{h})$, solve the seven real equations

$$
BB^{\dagger}=G_{h}(\theta),\quad\operatorname{Im}\Psi(B)=-y/2,\quad\theta=\theta^{0}+(u_{1},u_{2},u_{3},t)\tag{80}
$$

for $(t,\varphi_{h})$, and the corresponding system with $(u_{1},u_{3},u_{2},-y)$ for $(t^{\prime},\varphi_{v})$ of $C^{T}$. Contraction on the stored ellipsoid $D_{F}=\{M_{F}w:\|w\|\leq r_{H}\}$, with $r_{H}\simeq 0.13$, verifies both solutions, $g>0$ and $\partial_{4}R>0$ between the resulting phases. Thus $R=y^{2}$ implies $t=t^{\prime}$. Enclosures on overlapping boxes lie in each other’s uniqueness regions, so they agree and contain the exact Fourier solution at zero. The forced-block formula gives an analytic $H_{F}(\xi)$ in the interior, continuous on the closure. Conjugate roots prove the Hadamard equations for $y\neq 0$; continuity proves them at $y=0$.

Choose continuous horizontal phases $Q(\xi)$ on this convex domain. For the orthogonality derivative $J_{F}$ at $F_{6}$, $T_{F}=\ker J_{F}\cap V$ has dimension four \[[81](#ref-81), Theorem 5.2\] and the least singular value on $V\cap T_{F}^{\perp}$ is $\sqrt{3}$. The checks give $\|Q(\xi)-Q(0)\|_{F}\leq 0.1636<R_{G}=0.45$, a singular-value bound $1.7>2\sqrt{3}R_{G}$, and invertibility of $D_{\xi}\operatorname{proj}_{T_{F}}(Q(\xi)-Q(0))$. Two Hadamard displacements of norm at most $R_{G}$ with the same projection satisfy, by Eq. ([71](https://arxiv.org/html/2611.06917v1#A0.E71)),

$$
0\geq(1.7-2\sqrt{3}R_{G})\|\delta_{1}-\delta_{2}\|_{F}.\tag{81}
$$

They coincide; the inverse function theorem therefore puts every nearby Hadamard in the chart, proving openness also at $F_{6}$. Overlap phase lifts agree because their dephased differences are integer multiples of $2\pi$ bounded by $4(0.1636)<2\pi$. For direct quartet exclusion, the sharper residual bound $\sqrt{2}\|\delta\|_{F}^{2}$ gives the normal component $\|\nu\|_{F}\leq\sqrt{2/3}\rho^{2}$. At $\rho=7/40$, the vector and graph tests below pass with $n=2501/100000$, $r=12606/100000$, including rounding. Since $0.1636<7/40$, they exclude quartets throughout the chart.

#### 2d. Complete vector covers and pair tests

For the unbiasedness equations $f_{k}(\phi,Q)$ of Methods Eq. ([34](https://arxiv.org/html/2611.06917v1#S5.E34)), fix $\phi_{1}=0$ and cover the other phases by closed boxes. At a box center $u$ and matrix phases $P$, put $A_{\lambda}=\nabla_{\phi_{2},\ldots,\phi_{6}}(\lambda\cdot f)$ and $B_{\lambda}=\nabla_{Q}(\lambda\cdot f)$. For half-width $a$ radians, Taylor expansion with $Q-P=Uw+\nu$ gives the necessary inequality

$$
|\lambda\cdot f(u,P)|\leq a\|A_{\lambda}\|_{1}+r_{H}\|U^{\dagger}B_{\lambda}\|_{2}+n\|B_{\lambda}\|_{F}+E_{\lambda}.\tag{82}
$$

Here $E_{\lambda}$ bounds the remainder uniformly in both enclosures, and $U^{\dagger}$ is the adjoint. A strict violation for any real $\lambda$ excludes the entire box.

For the explicit bounds, use cycles: $e(t)=e^{2\pi{\rm i}t}$, $(\widehat{w},\widehat{\nu},\widehat{r}_{H},\widehat{n},\widehat{r},\widehat{r}_{F})=(w,\nu,r_{H},n,r,r_{F})/(2\pi)$ and $\widehat{\delta}=(Q-P)/(2\pi)=U\widehat{w}+\widehat{\nu}$; $P$ remains in radians. Cover the five phases \[[27](#ref-27), [29](#ref-29), [54](#ref-54), [76](#ref-76)\] by boxes of side $1/M$, $M=12,24,48,96$, retaining all $32$ children of each split unless excluded. Include the first phase’s zero displacement and subtract the mean. Checking the $32$ vertices gives, for $a=1/(2M)$,

$$
\|x\|\leq X=\sqrt{29/6}\,a,\qquad\|x\|_{1}\leq 5a,\qquad\|x\|_{\infty}\leq 3a/2.\tag{83}
$$

Set $q_{ji}=e(u_{j})e^{-{\rm i}P_{ji}}/\sqrt{6}$, $S_{i}=\sum_{j}q_{ji}$, $S^{\prime}_{i}=\sum_{j}q_{ji}e(x_{j}-\widehat{\delta}_{ji})$ and $K\geq\|e^{{\rm i}P}/\sqrt{6}\|_{\rm op}$. Since unbiasedness requires $|S_{i}^{\prime}|=1$, the bounds

$$
|S^{\prime}_{i}-S_{i}|\leq 2\pi(5a/\sqrt{6}+\widehat{r}),\qquad\|S^{\prime}-S\|_{2}\leq 2\pi(KX+\widehat{r}_{F})\tag{84}
$$

exclude a box when $||S_{i}|-1|$ or $\|(|S_{i}|-1)_{i}\|_{2}$ exceeds the corresponding right side. These follow by applying $|e(t)-1|\leq 2\pi|t|$ first to $x$, then to $\widehat{\delta}$. For the sharper weighted test set $c_{i}=(|S_{i}|^{2}-1)/(4\pi)$, $J_{ij}=-\operatorname{Im}(\bar{S}_{i}q_{ji})$, $B_{ik}=\sum_{j}J_{ij}U_{(j,i),k}$, $v_{i}=S_{i}y_{i}$ and $G_{y}=\max_{j}|\sum_{i}y_{i}\bar{S}_{i}q_{ji}|$. Every solution satisfies

$$
|y\cdot c|\leq a\sum_{j>1}|(J^{T}y)_{j}|+\widehat{r}_{H}\|B^{T}y\|+\widehat{n}\|\operatorname{diag}(y)J\|_{F}+\mathcal{E}_{0}(y),\tag{85}
$$

$$
\displaystyle\mathcal{E}_{0}(y) \displaystyle=\pi\Bigl[\min\{\|y\|_{\infty}(KX+\widehat{r}_{F})^{2},\|y\|_{1}(KX+\widehat{r})^{2}\}+\min\{G_{y}X^{2},\tfrac{3}{2}aK\|v\|_{2}X\}\tag{86}
$$

$$
\displaystyle+\tfrac{2X}{\sqrt{6}}\min\{\|v\|_{2}\widehat{r}_{F},\|v\|_{1}\widehat{r}\}+\tfrac{1}{\sqrt{6}}\min\{\|v\|_{\infty}\widehat{r}_{F}^{2},\|v\|_{1}\widehat{r}^{2}\}\Bigr].
$$

Expanding $|S_{i}^{\prime}|^{2}-1$ with $|e(t)-1-2\pi{\rm i}t|\leq 2\pi^{2}t^{2}$ gives the squared increment and the $x$-only, mixed and $\widehat{\delta}$-only remainders. Cauchy–Schwarz with $\widehat{r}_{F}$ jointly or $\widehat{r}$ columnwise gives the alternatives. Substitute $U\widehat{w}+\widehat{\nu}$ for the matrix-error terms; for $y=e_{i}$, replace these by $\widehat{r}(\sum_{j}J_{ij}^{2})^{1/2}$. Row sums of $J$ vanish, justifying mean subtraction. Finally $f=4\pi c$ gives Eq. ([82](https://arxiv.org/html/2611.06917v1#A0.E82)) in radians with $E_{\lambda}=4\pi\mathcal{E}_{0}(\lambda)$.

The pair overlap in radians is

$$
\langle v(\phi),v(\psi)\rangle=\tfrac{1}{6}\sum_{j}e^{{\rm i}(\psi_{j}-\phi_{j})}.\tag{87}
$$

Group retained boxes into labels, each a mean-zero phase ball of radius $s<0.1$ cycles. A box belongs to a label only if its center distance, minimized over integer windings and mean subtraction, plus $X$ is at most $s$. Within a label the unscaled overlap is at least $6-4\pi\sqrt{6}s>\sqrt{6}$, excluding both orthogonality and unbiasedness. For labels $A,B$, put $Q_{j}=e(u_{j}-v_{j})$, $S=\sum_{j}Q_{j}$, $r_{e}=s_{A}+s_{B}$. Orthogonality requires $|S|\leq 2\pi\sqrt{6}r_{e}$; unbiasedness requires $\bigl||S|-\sqrt{6}\bigr|\leq 2\pi\sqrt{6}r_{e}$. The same Taylor inequalities give the following residual, derivative and remainder triples:

$$
q=\tfrac{1}{2\pi}\binom{\operatorname{Re}S}{\operatorname{Im}S},\quad D=\begin{pmatrix}-\operatorname{Im}Q_{1}&\cdots&-\operatorname{Im}Q_{6}\\ \operatorname{Re}Q_{1}&\cdots&\operatorname{Re}Q_{6}\end{pmatrix},\quad\epsilon=\pi r_{e}^{2}\quad\text{(orthogonality)},\tag{88}
$$

$$
q=\tfrac{|S|^{2}/6-1}{4\pi},\quad D=-\tfrac{1}{6}(\operatorname{Im}(\bar{S}Q_{j}))_{j=1}^{6},\quad\epsilon=\pi r_{e}^{2}(1+|S|/6)\quad\text{(unbiasedness)}.\tag{89}
$$

Combining these equations with each vector’s unbiasedness equations gives, for real weights,

$$
\displaystyle|y_{A}\cdot c^{A}+y_{B}\cdot c^{B}+y_{e}\cdot q|\leq{} \displaystyle s_{A}\|J_{A}^{T}y_{A}+D^{T}y_{e}\|+s_{B}\|J_{B}^{T}y_{B}-D^{T}y_{e}\|\tag{90}
$$

$$
\displaystyle+\widehat{r}_{H}\|B_{A}^{T}y_{A}+B_{B}^{T}y_{B}\|+\mathcal{E}_{A}^{\rm ball}(y_{A})+\mathcal{E}_{B}^{\rm ball}(y_{B})+\epsilon\|y_{e}\|.
$$

Here $\mathcal{E}^{\rm ball}=\widehat{n}\|\operatorname{diag}(y)J\|_{F}+\mathcal{E}_{0}(y)$ with $X=s$ and the $x$-only remainder replaced by $G_{y}s^{2}$. The common Hadamard motion is combined before taking norms. Setting $y_{A}=y_{B}=0$ gives the separate pair tests; $y_{e}=(\operatorname{Re}S,\operatorname{Im}S)$ gives the orthogonality test. Only impossible edges are removed, and a quartet uses at most one vector per label. Absence of the main-text graph pattern therefore excludes quartets on the whole closed ball.

#### 2e. Boundary transfers and closed subdivisions

Each parameter sphere $\|w\|_{2}=r_{H}$ is covered by spherical caps; an exact polar-facet certificate, checked in integers, shows that the caps cover the sphere. For a source cap and strict target $t$, verify agreement of both imaginary-part signs and, for some $N\in\mathbb{Z}^{4}$,

$$
\sup_{w\in\mathrm{cap}}\|M_{t}^{-1}(\theta_{s}(w)-\theta_{t}^{0}+2\pi N)\|_{2}<r_{H,t}.\tag{91}
$$

The bound holds on the whole cap by a $5\times 5$ positive-definite S-lemma witness for the affine predictor of the source ball’s enclosure, which accounts for its remainder; after a corner change use $L$ to extract the seed. Reconstruction uniqueness identifies the classes. For a Fourier target, the stored frame satisfies $D_{F}\subset E_{1/5}$, where

$$
E_{\rho}=\{(u_{1},u_{2},u_{3},y):u_{1}^{2}-u_{1}(u_{2}+u_{3})+\tfrac{7}{4}(u_{2}^{2}+u_{3}^{2})+\tfrac{1}{2}u_{2}u_{3}+(y/24)^{2}\leq\rho^{2}\},\qquad 0\leq\rho\leq 1/5.\tag{92}
$$

Throughout the cap we verify that the signed parameter $\xi^{\prime}$ of Eq. ([79](https://arxiv.org/html/2611.06917v1#A0.E79)) for the transformed source $K$ lies in the interior of $D_{F}$ and that $d_{\rm ph}([K],[F_{6}])<3/20$. The Fourier transfer theorem then gives $K\sim H_{F}(\xi^{\prime})$ without a separate side or orientation test.

For local triple certification on a seed ball, split the enclosing cube $[-r_{H},r_{H}]^{4}$ into all sixteen closed children. A cube $\prod_{i}[a_{i},b_{i}]$ is outside the original ball only when $\sum_{i}\operatorname{dist}(0,[a_{i},b_{i}])^{2}>r_{H}^{2}$; tangencies are retained. Every other terminal cube must lie in a certified local parameter ball, checked at all sixteen vertices of the affine coordinate change or by a bound for their maximum. Each local normal form is

$$
Q_{i}(w_{i})=p_{i}(w_{i})+X_{i}z_{i}(w_{i}),\quad p_{i}(w_{i})=Q_{0i}+U_{i}w_{i}+\tfrac{1}{2}H_{2i}[w_{i},w_{i}],\quad\|z_{i}\|\leq\tau_{i}.\tag{93}
$$

Containment must also identify the original analytic branch. At a seed interior to parent $p$ and child $c$, align the lifted seeds using a peripheral row/column permutation $\Pi$ preserving the corner and an integer phase matrix $N$. Verify

$$
\|X_{p}^{+}(\Pi p_{c}(w_{c})+2\pi h(N)-p_{p}(w_{p}))\|+\|X_{p}^{+}\Pi X_{c}\|\tau_{c}<\tau_{p},\qquad X_{p}^{+}=(X_{p}^{T}X_{p})^{-1}X_{p}^{T}.\tag{94}
$$

Equal lifted seeds put the difference in $\operatorname{ran}X_{p}$; the inequality puts the child’s actual Hadamard in the parent’s uniqueness tube. The reconstructions agree near this seed, hence throughout their connected common interior by the analytic identity theorem, and on its boundary by continuity. At a record’s own center its correction is zero; parent and child may be interchanged. For boundary-only contact, repeat the parent’s contraction on a slightly larger auxiliary ball and identify its branch by the same argument. This changes no original domain. These rules cover every original boundary point and apply also to leaves using the original local classifier.

### 3. Proof of the classification of all MUB sets

On $2{,}771$ seed balls and the Fourier chart every triple is classified; on the other four, the triples whose first transition minimizes the score $\Gamma_{F}$ of Eq. ([97](https://arxiv.org/html/2611.06917v1#A0.E97)) among their three transitions, ties included, are classified. Lemma [S.1](https://arxiv.org/html/2611.06917v1#Thmsupplemma1) shows that this suffices to classify every triple. On each piece of the cover, a pattern is excluded, classified by the order-three symmetry, or discharged by a strict comparison that rules out a minimizing first transition. The symmetric triples are exactly the two known types. Section [3a](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS1) sets up the patterns and the triple equations. Sections [3b](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS2)–[3d](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS4) give the tests that exclude a pattern or force its symmetry: column tubes, basis exclusions, the symmetry criterion, and the normal-form localisation near the family. Section [3e](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS5) solves the symmetric triples exactly, Sec. [3f](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS6) treats the two crossings in the Fourier chart, and Sec. [3g](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS7) states the certificate and proves the theorem. Section [3h](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS8) gives the seeds of every triple.

Theorem [3](https://arxiv.org/html/2611.06917v1#Thmtheorem3) (Classification of all MUB sets; restated; computer-assisted)

Up to equivalence, every nonempty set of MUBs in $\mathbb{C}^{6}$ is a single basis $\{I_{6}\}$; a pair $\{I_{6},H/\sqrt{6}\}$, where $H$ is Tao’s matrix, $F_{6}$, or $H_{+}(\theta)$ for a strict seed $\theta$; or a triple in the continuous two-parameter family, or the isolated Fourier triple. No set contains four or more bases.

#### 3a. Patterns and the triple equations

We use the same $2{,}775$ seed balls and Fourier chart, with their original centers, frames and radii. Each ball’s radius $r_{H}$ bounds its framed four seed coordinates, not all entry phases. Triple equivalence allows a common ambient unitary, independent column phases and permutations, and permutation of the three bases. The complete vector cover retains every column of every completing $K$. Labels contain no orthogonal pair, so enumeration of every six-clique retains every basis. If labels are grouped into colors, each color must be an independent set of this necessary orthogonality graph. A six-column choice is a *pattern*; it may be phantom because pairwise compatibility need not be realizable at one common $H$. Deleting labels lacking a compatible label in another required color preserves actual bases by induction; the remaining enumeration must be complete.

Write $H_{rc}=e^{{\rm i}Q_{rc}}$, $K_{rc}=e^{{\rm i}V_{rc}}$, $x=(Q,V)\in\mathbb{R}^{72}$, and define

$$
\displaystyle O^{H}_{ab} \displaystyle=\sum_{r}e^{{\rm i}(Q_{rb}-Q_{ra})}, \displaystyle O^{K}_{ab} \displaystyle=\sum_{r}e^{{\rm i}(V_{rb}-V_{ra})},\quad a<b,\tag{95}
$$

$$
\displaystyle F^{\rm mix}_{ab} \displaystyle=\frac{|\sum_{r}e^{{\rm i}(V_{rb}-Q_{ra})}|^{2}-6}{6}, \displaystyle F \displaystyle=(\operatorname{Re}O^{H},\operatorname{Im}O^{H},\operatorname{Re}O^{K},\operatorname{Im}O^{K},F^{\rm mix}).
$$

Thus $F$ has $96$ real components, and $F=0$ exactly characterizes the triple $(I_{6},H/\sqrt{6},K/\sqrt{6})$. All phases below are in radians. Each pattern is excluded, classified by symmetry, or discharged by the strict ordering test below.

##### Ordering the three transitions.

For a real phase array $Q$, define the $225$ plaquette differences

$$
(\mathcal{R}Q)_{ik;jl}=Q_{ij}+Q_{kl}-Q_{il}-Q_{kj},\qquad i<k,\ j<l.\tag{96}
$$

Let $a,b$ range over permutations of the labels $0,\ldots,5$, assigned to the six rows and columns, with $a_{1}=b_{1}=0$. Write $v(a,b)_{ik;jl}=(a_{i}-a_{k})(b_{j}-b_{l})$ and let $\operatorname{dist}_{2\pi}$ take the distance of each entry to $2\pi\mathbb{Z}$. The score used throughout the certificates is

$$
\Gamma_{F}(e^{{\rm i}Q})=\frac{1}{15}\min_{a,b}\left\|\operatorname{dist}_{2\pi}\!\left(\mathcal{R}Q-\frac{\pi}{3}v(a,b)\right)\right\|_{2}.\tag{97}
$$

There are $120^{2}=14{,}400$ label pairs. Plaquettes remove row and column phases. Permutations relabel the minimum; translating all row or column labels modulo six restores $a_{1}=b_{1}=0$ without changing a circular distance. Negating one set of labels and interchanging the two sets proves invariance under conjugation, transpose and adjoint. Thus $\Gamma_{F}$ is independent of the representative and of the direction of a transition. Since $\|\mathcal{R}X\|_{2}=6\|h(X)\|_{F}$ and circular distance is $1$-Lipschitz,

$$
|\Gamma_{F}(e^{{\rm i}Q})-\Gamma_{F}(e^{{\rm i}P})|\leq\frac{2}{5}\|h(Q-P)\|_{F}.\tag{98}
$$

###### Lemma S.1 (Minimum transition).

Suppose the cover classifies every triple $(I_{6},H/\sqrt{6},K/\sqrt{6})$ whose transition $H$ satisfies

$$
\Gamma_{F}(H)\leq\Gamma_{F}(K),\qquad\Gamma_{F}(H)\leq\Gamma_{F}(H^{\dagger}K/\sqrt{6}).\tag{99}
$$

Then it classifies every triple. Ties are included.

###### Proof.

Choose a pair of bases whose transition minimizes the same score among the three pairs. Order this pair first and apply the adjoint of its first basis to all three bases. The resulting $H$ satisfies Eq. ([99](https://arxiv.org/html/2611.06917v1#A0.E99)), since reversing a transition takes its adjoint and preserves the score. Tao’s class admits no third basis, so $H$ lies in the non-Tao cover. The assumed classification applies. The conjugation and transpose transfers of the cover preserve both recognized types, as shown in Sec. [3e](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS5). They also preserve Eq. ([99](https://arxiv.org/html/2611.06917v1#A0.E99)): each permutes the three scores while fixing the first, since conjugation maps $(H,K,L)$ to $(\bar{H},\bar{K},\bar{L})$ and exchanging the first two bases maps it to $(H^{\dagger},L,K)$. ∎

For a given pattern, choose $M\in\{K,H^{\dagger}K/\sqrt{6}\}$. Certify a lower bound $g_{H}$ for $\Gamma_{F}(H)$ and an upper bound $g_{M}$ for $\Gamma_{F}(M)$ throughout that pattern. An ordering discharge requires

$$
g_{M}<g_{H}.\tag{100}
$$

Then no triple in the pattern can satisfy Eq. ([99](https://arxiv.org/html/2611.06917v1#A0.E99)). If $H$ ties for the minimum, the strict inequality cannot hold. A center lower bound minimizes over all $14{,}400$ alignments; a center upper bound may use any one alignment. Equation ([98](https://arxiv.org/html/2611.06917v1#A0.E98)) extends them to the whole phase enclosure. For $L=H^{\dagger}K/\sqrt{6}$, first enclose this product using the same $H$ and column tubes, bound its arguments on disks avoiding zero, and then apply the score bound. All comparisons and enclosure errors must be certified. No Fourier-neighborhood classification threshold is used in this reduction.

#### 3b. Uniform phase bounds and column tubes

###### Lemma S.2 (Fourier bounds).

For a finite Fourier sum, derivatives are obtained termwise, and for real $t$

$$
\left|e^{{\rm i}t}-\sum_{j=0}^{m}\frac{({\rm i}t)^{j}}{j!}\right|\leq\frac{|t|^{m+1}}{(m+1)!}.\tag{101}
$$

If a phase increment along a segment is bounded by $(1-s)\beta_{0}+s\beta_{1}$, its integrated quadratic remainder is at most $(\beta_{0}^{2}+\beta_{0}\beta_{1}+\beta_{1}^{2})/6$.

Both statements follow by integrating the Taylor remainder and using $|e^{{\rm i}t}|=1$. Overlaps in Eq. ([95](https://arxiv.org/html/2611.06917v1#A0.E95)) have two-entry frequencies; mixed components are $\frac{1}{3}\sum_{r<s}\cos(V_{rb}-V_{sb}-Q_{ra}+Q_{sa})$. For mean-zero six-vectors $d$, the cubic remainder bounds are $\|d\|^{3}/6$ and $\sqrt{2}\|d\|^{3}/3$, respectively, since $\sum_{r<s}(d_{r}-d_{s})^{2}=6\|d\|^{2}$ and $|d_{r}-d_{s}|\leq\sqrt{2}\|d\|$. Signed terms sharing variables are combined before norms are taken.

Column enclosures share the same seed parameter $w$:

$$
V_{c}=v_{c}+T_{c}w+e_{c},\qquad\mathbf{1}^{T}e_{c}=0,\qquad\|e_{c}\|\leq\epsilon_{c}.\tag{102}
$$

Initially take the full union of retained bins; width $2\pi/M$ gives mean-zero radius $(\pi/M)\sqrt{29/6}$. For column unbiasedness, optionally augmented by orthogonality to enclosed columns, expand in orthonormal mean-zero coordinates as $f=f_{0}+J_{e}e+J_{w}w+J_{n}n+\mathcal{R}$. Any zero satisfies, for any real $A$,

$$
e=-Af_{0}-AJ_{w}w-AJ_{n}n+(I-AJ_{e})e-A\mathcal{R}.\tag{103}
$$

Enclosing this identity refines the tube; using all six errors refines the full basis. Iteration uses established bounds only, retaining residuals, inverse defects, center/carrier changes and reference-column errors. The common quadratic terms, including $J_{H}H_{2}[w,w]/2$, are combined; Lemma [S.2](https://arxiv.org/html/2611.06917v1#Thmsupplemma2) bounds the tails.

If the tubes leave a pattern unresolved, each colour is replaced by its retained closed fine bins at $M=96$, of mean-zero radius $(\pi/96)\sqrt{29/6}$, and the pair tests of Sec. [2d](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS4) are repeated on pairs of bins with the same whole-ball enclosure. Arc consistency then removes a bin only if some other column has no compatible bin, so every bin of an actual basis survives, and an exhaustive six-clique search that finds none excludes the pattern.

#### 3c. Basis exclusions and symmetry

For a full-basis test of $y^{T}F$, put $q=(Q_{0},v_{1},\ldots,v_{6})$, $J=DF(q)$, $B=D^{2}(y^{T}F)(q)$, $\mathcal{L}=(U;T_{1};\ldots;T_{6})$ and $B_{2}=y^{T}J_{H}H_{2}$, reshaped into a $4\times 4$ matrix. Let $I_{H},I_{K}$ insert the horizontal $H$ error and the six mean-zero column errors, and set $N_{H}=\|H_{2}\|r_{H}^{2}/2+\|X\|\tau$, $N_{K}=(\sum_{c}\epsilon_{c}^{2})^{1/2}$. Expansion gives

$$
\displaystyle|y^{T}F(q)|\leq{} \displaystyle r_{H}\|y^{T}J\mathcal{L}\|+\tau\|y^{T}J_{H}X\|+\sum_{c}\epsilon_{c}\|y^{T}J_{K_{c}}\|+\tfrac{1}{2}r_{H}^{2}\|\mathcal{L}^{T}B\mathcal{L}+B_{2}\|\tag{104}
$$

$$
\displaystyle+r_{H}\sum_{a\in\{H,K\}}N_{a}\|\mathcal{L}^{T}BI_{a}\|+\tfrac{1}{2}\sum_{a,b\in\{H,K\}}N_{a}N_{b}\|I_{a}^{T}BI_{b}\|+\mathcal{R}_{3}.
$$

For each complex overlap, multiply $d^{3}/6$ by the norm of its two real weights; for each mixed equation multiply $\sqrt{2}d^{3}/3$ by its absolute weight, and sum for $\mathcal{R}_{3}$. Bound $d$ from the relevant column differences of the normal form and tubes, combining $U_{b}-U_{a}$, $T_{b}-T_{a}$ or $T_{b}-U_{a}$ before norms. The quadratic $J_{H}H_{2}$ term is likewise combined before bounding. A strict failure excludes the pattern. Replacing $y^{T}$ by each row of a left inverse proposal $A$ for the six columns gives the same bound for every component of the six column errors; their norms refine all six tubes together, as in Eq. ([103](https://arxiv.org/html/2611.06917v1#A0.E103)).

Remove common row phases and independent column phases of $H,K$ with the rank-$55$ orthogonal projector

$$
W_{(b,r,c),(d,s,j)}=(\delta_{rs}-1/6)(\delta_{bd}\delta_{cj}-1/12),\qquad b,d\in\{H,K\}.\tag{105}
$$

Joint phase norms refer to this slice, with explicit integer $2\pi$ windings. A proposed physical symmetry fixes the rays of an anchor basis and permutes each other basis in two three-cycles, with eigenvalues $1,\omega,\omega^{2}$ each twice. Let $R,S,T$ be the row, $H$-column and $K$-column permutations; $P$ acts on phases by these permutations. For an identity anchor, $R=I$, $S,T$ have two three-cycles, and $b^{H}_{rc}=-2\pi\ell_{r}p_{S}(c)/3$, $b^{K}_{rc}=-2\pi\ell_{r}p_{T}(c)/3$, with two row labels of each $0,1,2$ and $p$ advancing around each cycle. For an $H$ anchor, $S=I$, $R,T$ have two three-cycles and $b^{H}_{rc}=2\pi p_{R}(r)\ell_{c}/3$, $b^{K}=0$; exchange $H,K$ for a $K$ anchor. The affine map $x\mapsto b+P(x-b)$ exponentiates to common row and independent column operations. It induces $F(b+P(x-b))=YF(x)$: on overlaps, permute pairs, conjugate reversed pairs and apply the cubic-root column phase; on mixed equations, permute indices. Thus $P^{3}=Y^{3}=I$, $Y^{T}Y=I$, $PW=WP$, checked over $\mathbb{Q}(\sqrt{3})$.

Put $G=(I+P+P^{2})/3$, $E=(I-G)W$, $Q_{Y}=I-(I+Y+Y^{2})/3$ and $A=EA_{0}Q_{Y}$ for any real inverse proposal $A_{0}$. For a covered zero, $\bar{x}=b+G(x-b)$ and $e=x-\bar{x}$ satisfy $Ee=e$ and $AF(\bar{x})=0$ by covariance, although $\bar{x}$ need not solve $F=0$. Hence

$$
0=A\int_{0}^{1}DF(\bar{x}+se)e\,ds,\qquad\left\|E-A\int_{0}^{1}DF(\bar{x}+se)E\,ds\right\|\leq q<1\quad\Longrightarrow\quad e=0.\tag{106}
$$

This is $\|e\|\leq q\|e\|$, proving exact physical symmetry. To bound $q$, write $x=b+W(q_{0}-b)+W(\mathcal{L}w+n)$, $\|n_{H}\|\leq N_{H}$, $\|n_{K_{c}}\|\leq\epsilon_{c}$. Set $a=b+GW(q_{0}-b)$, $m=EW(q_{0}-b)$, $C=(I+G)W/2$ and $\mathcal{B}(v)=AD^{2}F(a)[v,E\,\cdot]$. The mean segment displacement is $m/2+C(\mathcal{L}w+n)$, giving

$$
D_{0}=\|\mathcal{B}(m/2)\|+r_{H}\|[\mathcal{B}(C\mathcal{L}_{1})\ \cdots\ \mathcal{B}(C\mathcal{L}_{4})]\|.\tag{107}
$$

If $h,h_{H},h_{K}$ bound the flattened signed map $n\mapsto\mathcal{B}(Cn)$ on the whole error space and its two blocks, take $D_{1}=\min\{h\sqrt{N_{H}^{2}+N_{K}^{2}},h_{H}N_{H}+h_{K}N_{K}\}$. In $F(x)=\operatorname{Re}\sum_{\nu}a_{\nu}e^{{\rm i}\ell_{\nu}\cdot x}$, bound endpoint phase increments from $a$ by $\beta_{0\nu},\beta_{1\nu}$. Apply $GW$ to the averaged endpoint’s carrier and errors, and $W$ with constant displacement $m$ to the solution endpoint. The row support on the errors is

$$
\tfrac{1}{2}r_{H}^{2}\|\ell_{H}H_{2}\|+\tau\|\ell_{H}X\|+\sum_{c}\|\ell_{K_{c}}(I-\mathbf{1}\mathbf{1}^{T}/6)\|\epsilon_{c}.\tag{108}
$$

Lemma [S.2](https://arxiv.org/html/2611.06917v1#Thmsupplemma2) bounds the integrated Jacobian remainder entrywise by

$$
M_{ij}=\sum_{\nu}|(Aa_{\nu})_{i}|\,|(\ell_{\nu}E)_{j}|(\beta_{0\nu}^{2}+\beta_{0\nu}\beta_{1\nu}+\beta_{1\nu}^{2})/6,\tag{109}
$$

$$
q=\|E-ADF(a)E\|+D_{0}+D_{1}+\|M\|<1.\tag{110}
$$

Thus the test includes the inverse defect and every phase error on every averaging segment, without assuming $a$ or $\bar{x}$ is a solution.

#### 3d. Normal-form localisation near the family

Close to the continuous family the triple equations are nearly degenerate, and the tests above need very small cells. The following test localizes every solution in coordinates adapted to the degeneracy. Fix a cell and a pattern with its retained fine bins. Let $F$ now denote the $66$ real orthogonality and mixed unbiasedness equations as a function of the phases $q$ of $H$ and the column-centred phases $y$ of $K$, and write

$$
y=y^{*}+ET\zeta,\qquad G(\zeta)=BF(q^{*},y^{*}+ET\zeta),\qquad\zeta=(\zeta_{s},\zeta_{w})\in\mathbb{R}^{28}\oplus\mathbb{R}^{2},\tag{111}
$$

Here $E\in\mathbb{R}^{36\times 30}$ is the block Helmert isometry onto mean-zero column phases, $T\in\mathbb{R}^{30\times 30}$ is invertible, and $B\in\mathbb{R}^{30\times 66}$ is a left preconditioner; these local symbols are separate from the corner block and symmetry projectors used earlier. A Gauss–Newton search in $(u,y)$, with $q=Q_{0}+Uu$, proposes a reference $(q^{*},y^{*})$ near a triple of the family; the invertible frame $T$ and the left preconditioner $B$ are proposed from the singular value decomposition of $D_{y}F$ there, with the weak block $\zeta_{w}$ along its two smallest singular directions. No proposal is assumed to be exact.

For the $H$ displacement $u$ across the cell, $\|u\|\leq r$, put $\zeta=z+\Lambda u$ with $\Lambda_{w}=0$ and define the cubic normal-form coordinate

$$
\displaystyle\tilde{z}_{s} \displaystyle=z_{s}-q_{2}(z_{w})-q_{3}(z_{w}),\qquad q_{2}(w)=-\tfrac{1}{2}D^{2}_{ww}G_{s}(0)[w,w],\tag{112}
$$

$$
\displaystyle q_{3}(w) \displaystyle=-D^{2}_{sw}G_{s}(0)[q_{2}(w),w]-\tfrac{1}{6}D^{3}_{www}G_{s}(0)[w,w,w].
$$

The shear $(z_{s},z_{w})\mapsto(\tilde{z}_{s},z_{w})$ is invertible, so every zero is retained. The derivative at a proposed reference need not be the identity. Put $L=DG(0)-I$ and $N(\zeta)=G(\zeta)-G(0)-DG(0)\zeta$. At $u=0$, writing $w=z_{w}$ gives the exact strong equation

$$
\displaystyle 0={} \displaystyle G_{s}(0)+\tilde{z}_{s}+L_{ss}\bigl(\tilde{z}_{s}+q_{2}(w)+q_{3}(w)\bigr)+L_{sw}w\tag{113}
$$

$$
\displaystyle+N_{s}(\zeta)+q_{2}(w)+q_{3}(w).
$$

Only the pure weak terms of degrees two and three in $N_{s}+q_{2}+q_{3}$ cancel. The terms $L_{ss}q_{2}$, $L_{ss}q_{3}$, $L_{sw}w$, the strong linear defect and the corresponding weak-block defects remain. To define the slacks without omitting any terms, set

$$
\displaystyle\mathcal{E}(u,t,w)={} \displaystyle BF\!\left(q(u),y^{*}+ET\bigl[(t+q_{2}(w)+q_{3}(w),w)+\Lambda u\bigr]\right)\tag{114}
$$

$$
\displaystyle-G(0)-(t,w).
$$

For $a=s,w$, let $\sigma_{a}(s,w)$ be a non-decreasing certified upper bound for $\|\mathcal{E}_{a}(u,t,v)\|$ on the portion of the retained bin domain being tested, with $\|t\|\leq s$, $\|v\|\leq w$, $\|u\|\leq r$, using the entire certified enclosure of $q(u)$, including its reconstruction error. Thus residuals, derivative defects, carrier errors and the motion of $H$ are all retained. Every zero with $\|\zeta\|\leq R$ and $\|\zeta_{s}\|\leq s_{\rm cap}$ satisfies

$$
\|\tilde{z}_{s}\|\leq\|G_{s}(0)\|+\sigma_{s}(\|\tilde{z}_{s}\|,\|z_{w}\|),\qquad\|z_{w}\|\leq\|G_{w}(0)\|+\sigma_{w}(\|\tilde{z}_{s}\|,\|z_{w}\|).\tag{115}
$$

The bounds on Eq. ([114](https://arxiv.org/html/2611.06917v1#A0.E114)) combine the defect terms above with the nonlinear terms and the Taylor tails of Lemma [S.2](https://arxiv.org/html/2611.06917v1#Thmsupplemma2). Homogeneous weak polynomials use the identity $\|(w_{1}^{d},\ldots,\binom{d}{j}^{1/2}w_{1}^{d-j}w_{2}^{j},\ldots,w_{2}^{d})\|=\|w\|^{d}$. Derivative tensors use Gram flattenings across the strong and weak blocks. For the mixed second derivative, sixteen equally spaced weak directions modulo sign give an upper bound only after multiplication by $\sec(\pi/32)$, which covers the angles between them.

In particular, if $q(u)=q^{*}+Uu+\tfrac{1}{2}H_{2}[u,u]+e_{H}(u)$, the pure quadratic carrier term before bounding is

$$
\displaystyle\tfrac{1}{2}BF_{q}H_{2}[u,u]+\tfrac{1}{2}BF_{qq}[Uu,Uu]\tag{116}
$$

$$
\displaystyle+BF_{qy}[Uu,ET\Lambda u]+\tfrac{1}{2}BF_{yy}[ET\Lambda u,ET\Lambda u],
$$

with derivatives at $(q^{*},y^{*})$ and the $e_{H}$ contribution bounded separately. The mixed term has a positive sign. Signed coefficients are combined before norms are taken.

Let $W=\min(R,w_{\rm cap})$, where $w_{\rm cap}$ bounds the weak norm on the retained bins. From Eq. ([112](https://arxiv.org/html/2611.06917v1#A0.E112)) and $\|q_{j}(v)\|\leq\kappa_{j}\|v\|^{j}$ for $j=2,3$, the initial box for $(\|\tilde{z}_{s}\|,\|z_{w}\|)$ is

$$
[0,\min(R,s_{\rm cap})+\|\Lambda_{s}\|r+\kappa_{2}W^{2}+\kappa_{3}W^{3}]\times[0,W].\tag{117}
$$

For a box $[s_{l},s_{u}]\times[w_{l},w_{u}]$, use $\|\zeta_{s}\|\leq\min(s_{\rm cap},\sqrt{R^{2}-w_{l}^{2}})$. Monotonicity bounds each slack on the retained domain in the box by its value at $(s_{u},w_{u})$. We therefore discard the box only if

$$
s_{l}>\|G_{s}(0)\|+\sigma_{s}(s_{u},w_{u})\quad\text{or}\quad w_{l}>\|G_{w}(0)\|+\sigma_{w}(s_{u},w_{u}).\tag{118}
$$

Otherwise it is retained or subdivided. Both comparisons are strict, so boundary points are retained.

The cap $s_{\rm cap}$ comes from the retained bins after their mean-zero phase displacements $y-y^{*}$ have been mapped to the $30$ coordinates $E^{T}(y-y^{*})$. For any proposed weak point $w_{0}$, put $x_{0}=T(0,w_{0})$ in those coordinates. Every point of the product of bins has $\|\zeta_{s}\|\leq\|T^{-1}\|(\sum_{c}r_{c}^{2})^{1/2}+\|T^{-1}x_{0}-(0,w_{0})\|$, where $r_{c}$ is the largest distance of a transformed bin center from the corresponding five-coordinate block of $x_{0}$, plus its transformed bin radius. The last term is exactly zero for $T^{-1}$; retaining its outward-rounded enclosure is harmless. If some boxes survive, the retained bins are partitioned by their reach into a core and outer parts, recursively. Every six-clique lies in exactly one part, and arc consistency within a part preserves it. Each part is excluded by Eq. ([115](https://arxiv.org/html/2611.06917v1#A0.E115)), emptied, or passed to the symmetry test with the per-column tubes

$$
\|e_{c}\|\leq n_{s}\bigl(s_{u}+\kappa_{2}w_{u}^{2}+\kappa_{3}w_{u}^{3}\bigr)+n_{w}w_{u}\tag{119}
$$

about the moving reference $y^{*}+ET\Lambda u$, where $n_{s},n_{w}$ bound the strong and weak column blocks of $T$ and $\kappa_{2},\kappa_{3}$ bound $q_{2},q_{3}$. There the symmetry test may also use the $u$-dependent preconditioner $(I-\sum_{k}u_{k}V_{k})A$, with $V_{k}E=V_{k}$ chosen to cancel the part of $AM(u)E$ linear in $u$; with $\nu$ and $\mu$ the norms of $[V_{1}\ \cdots\ V_{4}]$ and $[V_{j}V_{k}]_{j,k}$, it gives $q=\mu r^{2}+(1+\nu r)q_{0}$, where $q_{0}$ bounds the other defects of Eq. ([110](https://arxiv.org/html/2611.06917v1#A0.E110)). A pattern passes this test only if every part is excluded or classified. All of its bounds are evaluated in outward-rounded interval arithmetic. A record using the cubic test must be replayed with Eq. ([113](https://arxiv.org/html/2611.06917v1#A0.E113)), the positive mixed term in Eq. ([116](https://arxiv.org/html/2611.06917v1#A0.E116)), and the strict rule ([118](https://arxiv.org/html/2611.06917v1#A0.E118)). The reported classification run used the cubic normal-form verifier on $151{,}156$ leaves across all $402$ refined seed-ball certificates.

#### 3e. Algebraic recognition of the symmetric triples

Move the anchor to the identity by a common unitary and order its eigenspaces as three coordinate pairs. With $t,s\in\mathbb{Z}_{3}$, $a,b\in\mathbb{Z}_{2}$, normalizing the column orbits gives

$$
H_{ta,sb}=\omega^{ts}(-1)^{ab}x_{t}^{b},\qquad K_{ta,sb}=\omega^{ts}(-1)^{ab}y_{t}^{b}\begin{cases}u_{t},&a=0,\\ v_{t},&a=1,\end{cases}\tag{120}
$$

with twelve unit phases. Indeed Fourier-transforming orbit orthogonality in $s$ makes the generators orthogonal in each two-dimensional eigenspace; equal entry moduli give the signs $(-1)^{ab}$. Apply the same normalizing row phases to $H,K$. These formulas make both Hadamard; the remaining condition is flatness of $H^{\dagger}K/\sqrt{6}$.

The transition has four circulant $3\times 3$ blocks. Divide by $\sqrt{6}$ and diagonalize their shifts to obtain unitary blocks

$$
C_{t}=\begin{pmatrix}\alpha_{t}&\beta_{t}\\ z_{t}\bar{\beta}_{t}&-z_{t}\bar{\alpha}_{t}\end{pmatrix},\quad|z_{t}|=1,\qquad\alpha_{t}=\tfrac{1}{\sqrt{6}}\sum_{s}a_{s}\omega^{st},\quad\beta_{t}=\tfrac{1}{\sqrt{6}}\sum_{s}b_{s}\omega^{st},\tag{121}
$$

where $a_{s},b_{s}$ are the top circulants’ unit entries. Put $\gamma=\sum_{s}a_{s+1}\bar{a}_{s}$, $q=|\gamma|^{2}$, $p=\operatorname{Re}(\gamma^{3})$. Unitarity gives $\sum_{s}b_{s+1}\bar{b}_{s}=-\gamma$. The consecutive unit ratios have product one and polynomial $z^{3}-\gamma z^{2}+\bar{\gamma}z-1$; their squared Vandermonde is nonpositive real. Applying this to $a,b$ gives

$$
27-18q-q^{2}\pm 8p\geq 0,\quad q\leq 6\sqrt{3}-9<\tfrac{3}{2},\quad|\alpha_{t}|^{2}=\tfrac{3+2\operatorname{Re}(\gamma\omega^{t})}{6},\quad|\beta_{t}|^{2}=1-|\alpha_{t}|^{2}.\tag{122}
$$

Thus no $\alpha_{t},\beta_{t}$ vanishes, including repeated-root boundaries. For $A_{t}=\bar{\alpha}_{t}\alpha_{t+1}$, $B_{t}=\bar{\beta}_{t}\beta_{t+1}$ and $w_{t}=z_{t}\bar{z}_{t+1}$, flatness gives

$$
\sum_{t}A_{t}=\sum_{t}B_{t}=0,\qquad\sum_{t}w_{t}A_{t}=\sum_{t}w_{t}B_{t}=0,\qquad\prod_{t}w_{t}=1.\tag{123}
$$

If $A,B$ are independent, their common kernel is $\operatorname{span}(1,1,1)$; hence $w_{t}$ is a constant cubic root. An orbit shift and scalar phase make $z_{t}=1$, giving the unitary transition $6^{-1/2}\left(\begin{smallmatrix}C(a)&C(b)\\ C(b)^{\dagger}&-C(a)^{\dagger}\end{smallmatrix}\right)$, $C(a)_{rs}=a_{r-s}$. Its flat factorization is, for $r_{t}=|\alpha_{t}\beta_{t}|$,

$$
x_{t}={\rm i}\alpha_{t}\beta_{t}/r_{t},\quad y_{t}=-{\rm i}\bar{\alpha}_{t}\beta_{t}/r_{t},\quad u_{t}=\alpha_{t}+x_{t}\bar{\beta}_{t},\quad v_{t}=\alpha_{t}-x_{t}\bar{\beta}_{t}.\tag{124}
$$

These entries have modulus one. Solving the two-dimensional factorization equations gives these choices and their signs; each sign change is a common coordinate-pair swap. This is the continuous construction of Sec. [3h](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS8).

If $A,B$ are dependent, $(|\alpha_{t}|^{2}/|\beta_{t}|^{2})(|\alpha_{t+1}|^{2}/|\beta_{t+1}|^{2})$ is constant. Positivity and the amplitude sums force $|\alpha_{t}|^{2}=|\beta_{t}|^{2}=1/2$, hence $\gamma=0$. The three consecutive ratios are therefore the cubic roots in some order, giving, after scalar normalization, $a_{s}=\omega^{\varepsilon s^{2}+ls}$, $b_{s}=\omega^{\eta s^{2}+ms}$, $\varepsilon,\eta=\pm 1$, $l,m\in\mathbb{Z}_{3}$. The Gauss sums are $\alpha_{t}={\rm i}\varepsilon\omega^{-\varepsilon(t+l)^{2}}/\sqrt{2}$ and $\beta_{t}={\rm i}\eta\omega^{-\eta(t+m)^{2}}/\sqrt{2}$; dependence requires $\varepsilon=\eta$. The remaining zero-sum equation has three equal-modulus terms, hence an equilateral triple. Every permutation of cubic roots is affine, giving exactly $w_{t}=\omega^{j}$ or $w_{t}=\omega^{j}\omega^{\varepsilon t}$. The first returns the continuous family. The second gives $z_{t}=z_{0}\omega^{-jt-\varepsilon t(t-1)/2}$. For general unit $z_{t}$, the lift is explicitly

$$
\begin{gathered}x_{t}={\rm i}\bar{z}_{t}\alpha_{t}\beta_{t}/r_{t},\qquad y_{t}=-{\rm i}\bar{\alpha}_{t}\beta_{t}/r_{t},\\ u_{t}=\alpha_{t}+z_{t}x_{t}\bar{\beta}_{t},\qquad v_{t}=\alpha_{t}-z_{t}x_{t}\bar{\beta}_{t}.\end{gathered}\tag{125}
$$

Thus only the output $x_{t}$ of Eq. ([124](https://arxiv.org/html/2611.06917v1#A0.E124)) changes by $z_{t}^{-1}$; its previously computed $y_{t},u_{t},v_{t}$ stay fixed. Quadratic characters cancel in $x_{t},y_{t}$, and $v_{t}=-{\rm i}u_{t}$; orbit shifts and scalar phases remove the linear characters, leaving a tensor-product qubit–qutrit triple.

Both signs give one isolated class by unitary equivalence. For $\widehat{F}_{3}=F_{3}/\sqrt{3}$, $D_{\sigma}=\operatorname{diag}(\omega^{\sigma t^{2}})$ and $P_{\sigma}e_{s}=e_{\sigma s}$, direct summation gives

$$
\widehat{F}_{3}D_{\sigma}\widehat{F}_{3}={\rm i}\sigma D_{-\sigma}\widehat{F}_{3}P_{\sigma}D_{-\sigma},\qquad\sigma=\pm 1.\tag{126}
$$

The common unitary $\widehat{F}_{2}\otimes\widehat{F}_{3}$ and exchange of the first two bases relate the signs up to column monomials. At the product triple the Jacobian of Eq. ([95](https://arxiv.org/html/2611.06917v1#A0.E95)) has rank $55$ on the $55$ dephased variables, so the inverse function theorem isolates its equivalence class. This covers both coefficient cases and all boundary parameters. The basis formulas in Methods Eqs. ([30](https://arxiv.org/html/2611.06917v1#S5.E30)) and ([31](https://arxiv.org/html/2611.06917v1#S5.E31)), and the diagonalization in Sec. [3h](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS8), use normalized factors $\widehat{F}_{n}=F_{n}/\sqrt{n}$; transition Hadamards have unit entries. Common row operations, independent column operations and basis exchange transport the symmetry unitary. Simultaneous conjugation preserves both classified types, and a transpose transfer is basis exchange followed by conjugation. Recognition therefore applies to the original triple.

#### 3f. The two crossings in the Fourier chart

Translate each exact crossing to $x=0$ in the horizontal slice. The certificate gives its two commuting order-three actions, the orthogonal two-dimensional kernel planes $K_{0},K_{1}$ fixed by the respective actions, a normal inverse $A$ with range $V=(K_{0}\oplus K_{1})^{\perp}$, and an obstruction map $B$. For $J=DF(0)$ and $\mathcal{K}=K_{0}\oplus K_{1}$, verify

$$
J\mathcal{K}=0,\qquad BJ=0,\qquad BD^{2}F(0)[u,v]=u\otimes v\quad(u\in K_{0},\ v\in K_{1}).\tag{127}
$$

Independent kernel vectors and the inverse bound below give rank $51$. Average $A$ over the nine-element group and replace $B$ by $\frac{1}{9}\sum_{g}S_{g}^{-1}BY_{g}$, where $S_{g}$ acts on $K_{0}\otimes K_{1}$. This makes both maps equivariant, preserving the identities and norm bounds. For $\mathcal{H}=AF$, $\mathcal{G}=BF$, the bounds used at both crossings are

$$
\begin{gathered}\|I_{V}-AJ|_{V}\|\leq d=10^{-14},\quad\|D^{2}\mathcal{H}(0)\|\leq h_{2}=1167/500,\quad\|D^{2}\mathcal{G}(0)\|\leq g_{2}=147/20,\\ \|D^{3}\mathcal{H}\|\leq 63,\quad\|D^{3}\mathcal{G}\|\leq 105,\\ \|D^{3}\mathcal{H}[\mathbb{R}^{72},K_{0},K_{1}]\|\leq 7,\quad\|D^{3}\mathcal{G}[\mathbb{R}^{72},K_{0},K_{1}]\|\leq 12,\\ \|D^{3}\mathcal{H}[\mathbb{R}^{72},\mathbb{R}^{72},\mathcal{K}]\|\leq 29,\quad\|D^{3}\mathcal{G}[\mathbb{R}^{72},\mathbb{R}^{72},\mathcal{K}]\|\leq 47.\end{gathered}\tag{128}
$$

These are Euclidean multilinear norms, bounded by matrix flattenings. For the $720$ Fourier frequencies, set $D_{ij}=\ell_{i}\cdot\ell_{j}$, $U_{ij}=\ell_{i}\Pi_{K_{0}}\ell_{j}^{T}$, $V_{ij}=\ell_{i}\Pi_{K_{1}}\ell_{j}^{T}$. Exact summation gives

$$
\max_{i}\sum_{j}|D_{ij}|^{3}=308,\quad\max_{i}\sum_{j}|D_{ij}U_{ij}V_{ij}|<\tfrac{7}{2},\quad\max_{i}\sum_{j}|D_{ij}^{2}(U_{ij}+V_{ij})|<61.\tag{129}
$$

The coefficient-amplitude matrices after $A,B$ have norms at most $63/\sqrt{308}$ and $105/\sqrt{308}$. Multiplication by the square roots of these row-sum bounds gives the third-derivative bounds; differentiating and summing signed terms gives the center Hessians. Thus finite matrix and frequency checks verify every input, without a local-solution assumption.

Choose $\rho=1/50$, $R=201/10000$, $\eta=1/1000$. The product $\|k\|\leq\rho$, $\|y\|\leq\eta$, $k\in\mathcal{K}$, $y\in V$, lies in $\|k+y\|<R$. For $y\mapsto y-\mathcal{H}(k+y)$,

$$
q=d+h_{2}R+63R^{2}/2=0.05963971500001<1,\qquad h_{2}\rho^{2}/2+63\rho^{3}/6+q\eta<\eta.\tag{130}
$$

Contraction gives a unique analytic equivariant graph $y=\phi(k)$ containing every zero in the product. With $D=1-q$, $r=\|k\|$, comparison with zero gives $\|\phi(k)\|\leq(h_{2}r^{2}/2+63r^{3}/6)/D\leq Cr^{2}$, $C=3/2$, and $\|k+\phi(k)\|\leq\chi r$, $\chi=1001/1000$. Every zero in the full ball $\|x\|\leq\rho$ belongs to this product: Taylor’s theorem gives $(1-d)\|y\|\leq h_{2}\rho^{2}/2+63\rho^{3}/6$, hence $\|y\|<0.000551<\eta$.

For $f(u,v)=\mathcal{G}(u+v+\phi(u+v))$, equivariance gives $f(u,0)=f(0,v)=0$, since the action fixing each axis has no nonzero fixed vector in the obstruction output. The graph axes need not themselves consist of physical triples. Implicit differentiation gives, with $X=\chi r$,

$$
\displaystyle t(r) \displaystyle=(h_{2}X+29X^{2}/2)/D,\tag{131}
$$

$$
\displaystyle s(r) \displaystyle=[h_{2}+7X+2(h_{2}+29X)t(r)+(h_{2}+63X)t(r)^{2}]/D,
$$

$$
\displaystyle m(r) \displaystyle=g_{2}X+X(47r+105Cr^{2})/2,
$$

$$
\displaystyle\varepsilon(r) \displaystyle=12X+2(g_{2}+47X)t(r)+(g_{2}+105X)t(r)^{2}+m(r)s(r).
$$

These bound respectively $D\phi$, $D^{2}\phi[K_{0},K_{1}]$, $D\mathcal{G}|_{V}$ on the graph, and the defect of $D^{2}f[u,v]$ from $u\otimes v$ for unit $u,v$. The last expression is the chain rule: mixed-Hessian change, two single graph-derivative terms, the double graph-derivative term, and $D\mathcal{G}\,D^{2}\phi$. The resulting polynomial $\varepsilon(r)=\sum_{n=1}^{8}c_{n}r^{n}$ has nonnegative rational coefficients. Integrating over the rectangle from $(0,0)$ to $(u,v)$ yields

$$
\|f(u,v)-u\otimes v\|\leq\delta\|u\|\|v\|,\qquad\delta=\tfrac{7}{12}c_{1}\rho+\sum_{n=2}^{8}\frac{c_{n}\rho^{n}}{n+1}<0.885229<1.\tag{132}
$$

Indeed the first radial moment is at most $\rho/\sqrt{3}<7\rho/12$; for $n\geq 2$, convexity in $\|u\|^{2}/(\|u\|^{2}+\|v\|^{2})$ bounds it by $\rho^{n}/(n+1)$. The displayed constants verify $\delta$ by rational arithmetic. Since $\|u\otimes v\|=\|u\|\|v\|$, a zero has $u=0$ or $v=0$; graph equivariance then supplies one of the two physical symmetries, and recognition applies.

In the Fourier core $\|w\|\leq r_{H}/16$, fourteen of the sixteen patterns pass the ordinary symmetry test. The other two have full joint phase-distance bounds below $0.018312<1/50$, after common gauge and integer-winding alignment with the exact crossings. The crossing theorem therefore covers their entire enclosures. For each closed shell cube $\mathcal{B}$ in the subdivision, the local tests cover $\mathcal{B}\cap\{\|w\|\leq r_{H}\}$. Checking every shell leaf and every core-containment and outside decision covers the original Fourier ball of radius approximately $0.13$, including its boundary. The separate quartet radius $7/40$ is not used for triple classification.

#### 3g. Arithmetic and the global conclusion

Numerical searches propose centers, multipliers, inverses and frames; their stored binary values are exact rational inputs whose defects are verified. The verifier uses outward-rounded interval arithmetic and, for some comparisons in the initial vector cover, binary64 arithmetic with explicit error bounds. For example, $\|M\|<b$ and $\lambda_{\min}(S)>a$ follow from interval $LDL^{T}$ factorizations of $b^{2}I-M^{T}M$ and $S-aI$ with positive pivots. Cell geometry, windings, permutations and graph enumerations are exact.

The numerical tests in Stage C discard a vector box or remove an edge only if a strict comparison survives a margin of $10^{-7}$. We use binary64 arithmetic rounded to nearest with gradual underflow. Dot products use binary64 products and sums, possibly fused. The complex modulus uses a scaled sum of squares or a hypot routine with error at most one ulp. For $u=2^{-53}$ and $\eta=2^{-1075}$, a correctly rounded basic operation with finite result and no overflow satisfies

$$
|\operatorname{fl}(z)-z|\leq u|z|+\eta.\tag{133}
$$

We use the outward bounds on the radii from the phase enclosure, including the error in converting the center to cycles. Frame entries and normalized real weights have magnitude at most one, the input radii in cycles are at most one, and the supplied operator-norm bound $K$ is at most three. A finite proposed weight is used as its exact binary value because the support inequalities hold for every such weight. The bin and center exponentials have complex absolute error at most $8u$.

For each real or complex intermediate $x$, carry bounds $|x|\leq A$ and $|\widehat{x}-x|\leq E$, where $\widehat{x}$ is its computed value. Write $(B,F)$ for a second input and $\varepsilon=2^{-140}$. Before rounding a sum or difference, its error is at most $E+F$. Before rounding a product, its error is at most

$$
AF+BE+EF.\tag{134}
$$

For division by a positive real scalar $y\geq d>F$, the error before rounding is at most $(E+AF/d)/(d-F)$. After each of these operations, for an ideal magnitude bound $M$ and the propagated error $e$, use $e+16u(M+e)+\varepsilon$. This covers the real operations and the real-component evaluation of complex products and scalings in these comparisons. For a sum of $n\leq 36$ terms with bounds $(A,E)$ per term, we use $nE+64nu\,n(A+E)+n\varepsilon$, allowing any addition order. Absolute values of real numbers and selection of minima or maxima do not amplify the largest input error.

For norms we first hold the floating-point inputs fixed. Let $N^{2}$ be a sum of at most $36$ squared components, including the weighted norm $N^{2}=\sum_{ij}y_{i}^{2}J_{ij}^{2}$, for which the implementation squares the two factors separately. The computed nonnegative sum differs from $N^{2}$ by at most $\gamma_{40}N^{2}+2^{50}\eta$, where $\gamma_{40}=40u/(1-40u)$. Indeed, each summand passes through at most three multiplications and $35$ additions. Each input factor is below $2^{16}$ in magnitude, so an additive error in its square is multiplied by at most $2^{33}$ before accumulation. Summing these additive errors gives the stated allowance. Taking a square root gives error at most $128uN+\varepsilon$, including rounding the square root, since $|\sqrt{a}-\sqrt{b}|\leq\sqrt{|a-b|}$ for the additive part. For uncertain inputs we add their Euclidean error using the triangle inequality. In the weighted norm each component $y_{i}J_{ij}$ uses the product error above. This also bounds norms at zero.

We propagate these bounds through the expressions for $S_{i},q_{ji},J_{ij},B_{ik}$ and the remainders in Eqs. ([85](https://arxiv.org/html/2611.06917v1#A0.E85))–([86](https://arxiv.org/html/2611.06917v1#A0.E86)) and ([88](https://arxiv.org/html/2611.06917v1#A0.E88))–([90](https://arxiv.org/html/2611.06917v1#A0.E90)). In particular, the matrix product for $S_{i}$ sums six complex products before division by $\sqrt{6}$. In the joint test we bound $J_{A}^{T}y_{A}+D^{T}y_{e}$, $J_{B}^{T}y_{B}-D^{T}y_{e}$ and $B_{A}^{T}y_{A}+B_{B}^{T}y_{B}$ before taking their respective norms. For each test the table bounds the sum of the absolute errors of the two compared sides. The exact threshold includes the intended decimal margin at the position where the code adds it.

$$
\begin{array}[]{l|c}\text{comparison}&\text{combined absolute error}\\ \hline\cr\text{single-vector component, squared norm and scalar Taylor tests}&2.1\times 10^{-11}\\ \text{weighted vector test}&3.1\times 10^{-11}\\ \text{orthogonal and unbiased edge tests}&2.4\times 10^{-12}\\ \text{joint vector and edge test}&6.3\times 10^{-11}\end{array}\tag{135}
$$

Every bound is strictly below $10^{-7}$. Thus a computed rejection implies that the exact necessary inequality fails. For label containment we separately check the integer grid indices and the radius. Before nearest-integer conversion, each computed midpoint times $192$ differs from its exact integer by less than $1.9\times 10^{-12}$. The wrapped index differences are then exact. Propagating through division by $192$, mean subtraction, the norm and the construction of the inflated radius gives error below $1.5\times 10^{-13}$. The stored radius therefore contains every assigned bin because its additive allowance is $10^{-9}$. The native cover repeats the bin assignment with cutoff $1/50$. For an exact centered distance $d$, $6\cdot 192^{2}d^{2}$ is an integer. Since $6\cdot 192^{2}/50^{2}=88.4736$ and $d+1/50<2$, the distance is more than $10^{-6}$ from the cutoff, so both evaluations assign the same bins. The Stage C bounds also apply to pair tests on retained fine bins. Inconclusive tests, arithmetic failures, resource limits and incomplete enumerations remain unresolved.

A certificate contains the original ball’s center, frame, radius and reconstruction choice, its complete subdivision, and each non-outside leaf’s record, whose containment and branch are checked as in Sec. [2e](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS5). A leaf closed by the tests of the preceding subsections stores nothing else; they are rerun from the record. A normal-form leaf also stores its reference completion, frames and preconditioners and the boxes, parts and tubes used by its normal-form tests. Every bound is recomputed from these exact binary proposals, in Arb or exact arithmetic except for the margined binary64 tests of Stage C bounded above, and symmetry and crossing matrices satisfy the exact identities above. For each ordering discharge, the certificate stores the choice of transition $M$ and the row and column alignment $(a,b)$. The verifier recomputes both score bounds and checks Eq. ([100](https://arxiv.org/html/2611.06917v1#A0.E100)) with the same $\Gamma_{F}$ throughout. A certificate using this discharge is restricted to triples satisfying Eq. ([99](https://arxiv.org/html/2611.06917v1#A0.E99)).

###### Proposition S.7 (Finite triple-classification certificate; computer-assisted).

Suppose the original atlas covers the non-Tao Hadamard classes, every one of its $2{,}775$ original seed balls has a complete certificate classifying at least the triples satisfying Eq. ([99](https://arxiv.org/html/2611.06917v1#A0.E99)), and the entire original Fourier chart has the core and shell certificates just described. Then every MUB triple in $\mathbb{C}^{6}$ is equivalent to a member of the continuous construction or the isolated Fourier triple.

###### Proof.

By Lemma [S.1](https://arxiv.org/html/2611.06917v1#Thmsupplemma1), order the triple as $(I_{6},H/\sqrt{6},K/\sqrt{6})$ with $H$ minimizing $\Gamma_{F}$. If $H$ is in Tao’s class there is no completing basis \[[29](#ref-29)\]; otherwise the atlas, closed subdivisions, branch identifications and column covers retain $H,K$. A zero satisfies neither a strict exclusion nor a strict ordering discharge. Symmetry or crossing and recognition therefore identify the triple, proving the proposition and Conjecture 1 under its finite certification condition. ∎

The verification reports all original seed balls closed, four with minimum-transition scope (ball IDs $1035$, $1217$, $1622$ and $2705$), and a separate complete Fourier-chart calculation.

###### Proof of Theorem [3](https://arxiv.org/html/2611.06917v1#Thmtheorem3).

Up to equivalence every set of MUBs contains $I_{6}$, and every pair is $\{I_{6},H/\sqrt{6}\}$ with $H$ complex Hadamard; by Theorem [1](https://arxiv.org/html/2611.06917v1#Thmtheorem1), $H$ is Tao’s matrix, $F_{6}$ or $H_{+}(\theta)$ for a strict seed $\theta$. Proposition [S.7](https://arxiv.org/html/2611.06917v1#Thmproposition7) classifies the triples. Both types of triple contain a pair whose transition lies in the Fourier family, and no such pair extends to four MUBs \[[28](#ref-28)\]. Hence no set contains four bases; Sec. [2d](https://arxiv.org/html/2611.06917v1#A0.SS7.SSS4) gives a second, direct exclusion of quartets. ∎

#### 3h. Seeds of all mutually unbiased triples

Methods Eqs. ([30](https://arxiv.org/html/2611.06917v1#S5.E30)) and ([31](https://arxiv.org/html/2611.06917v1#S5.E31)) give the isolated Fourier triple and continuous family, with $\omega=e^{2\pi{\rm i}/3}$. We now specify the diagonal matrices $D,R,S$ and the four-phase seeds. All phases are modulo $2\pi$. For $\sqrt{6}U_{2}^{\dagger}U_{3}$, take the upper-left corner; for $\sqrt{6}U_{3}^{\dagger}$, take rows $(1,4,2)$ and columns $(1,2,3)$, dephasing before reading the seed.

The isolated triple tensors corresponding qubit and qutrit MUB bases; all three transition Hadamards are equivalent to $F_{6}$. Its two specified seeds are $(2\pi/3,-2\pi/3,-2\pi/3,2\pi/3)$ and $(0,0,-2\pi/3,2\pi/3)$, respectively; conjugation negates both. For the continuous family start from $(\theta_{1},\theta_{2},\theta_{1}-\theta_{2},\theta_{1})$ and, for $\ell=1,2,3$, set

$$
\beta=\frac{\theta_{2}-2\theta_{1}+2\pi(\ell-1)}{3},\qquad\gamma=-\frac{\theta_{1}+\theta_{2}+2\pi(\ell-1)}{3},\qquad\sigma=e^{-{\rm i}\beta}+e^{{\rm i}(\beta-\gamma)}+e^{{\rm i}\gamma}.\tag{136}
$$

The allowed parameter pairs are exactly those satisfying

$$
|\sigma|^{4}+18|\sigma|^{2}+8\operatorname{Re}(\sigma^{3})-27\leq 0.\tag{137}
$$

Then the roots $\rho_{1},\rho_{2},\rho_{3}$ of $t^{3}+\sigma t^{2}-\bar{\sigma}t-1=0$, counted with multiplicity, have unit modulus. For every ordering, form

$$
A=\begin{pmatrix}1&e^{{\rm i}\beta}&e^{{\rm i}\gamma}\\ e^{{\rm i}\gamma}&1&e^{{\rm i}\beta}\\ e^{{\rm i}\beta}&e^{{\rm i}\gamma}&1\end{pmatrix},\quad B=\begin{pmatrix}1&\rho_{1}^{-1}&\rho_{3}\\ \rho_{3}&1&\rho_{1}^{-1}\\ \rho_{1}^{-1}&\rho_{3}&1\end{pmatrix},\quad H=\begin{pmatrix}A&B\\ B^{\dagger}&-A^{\dagger}\end{pmatrix}.\tag{138}
$$

These functions of $\theta_{1},\theta_{2}$ give a Hadamard matrix. With the normalized Fourier factors specified in Sec. [3e](https://arxiv.org/html/2611.06917v1#A0.SS8.SSS5), compute

$$
\begin{aligned} \lambda_{k}&=(\widehat{F}_{3}A\widehat{F}_{3}^{\dagger})_{kk}/\sqrt{6},&\mu_{k}&=(\widehat{F}_{3}B\widehat{F}_{3}^{\dagger})_{kk}/\sqrt{6},\\ D_{kk}&={\rm i}\epsilon_{k}\lambda_{k}\mu_{k}/|\lambda_{k}\mu_{k}|,&R_{kk}&=\lambda_{k}+D_{kk}\bar{\mu}_{k},\quad S_{kk}=\lambda_{k}-D_{kk}\bar{\mu}_{k},\end{aligned}\qquad k=1,2,3,\quad\epsilon_{k}=\pm 1.\tag{139}
$$

The denominators are nonzero and the diagonal entries have unit modulus throughout the allowed domain. Substitution in Methods Eq. ([31](https://arxiv.org/html/2611.06917v1#S5.E31)) gives $\sqrt{6}U_{2}^{\dagger}U_{3}=H$, whose upper-left corner has the prescribed seed. The second specified corner has seed $(\theta^{\prime}_{1},\theta^{\prime}_{2},-2\pi/3,2\pi/3)$, where

$$
\theta^{\prime}_{1}=\arg\frac{R_{22}S_{22}D_{11}}{R_{11}S_{11}D_{22}},\qquad\theta^{\prime}_{2}=\arg\frac{R_{33}S_{33}D_{11}}{R_{11}S_{11}D_{33}}.\tag{140}
$$

All root orderings, independent signs and repeated-root boundary cases are retained; coincident seed coordinates need not represent equivalent triples.

### 4. Fourier vanishing

This section proves the Fourier vanishing conjecture of Matolcsi, Ruzsa and Weiner from the reconstruction and linear algebra. Sec. [4a](https://arxiv.org/html/2611.06917v1#A0.SS9.SSS1) derives identities between complementary blocks, and Sec. [4b](https://arxiv.org/html/2611.06917v1#A0.SS9.SSS2) uses them to make every row and column moment vanish.

For an order-six Hadamard $H$ and a three-element row set $I$, define \[[42](#ref-42), Sec. 3\]

$$
M_{I}(H)=\frac{1}{6}\sum_{j=1}^{6}\prod_{i\in I}H_{ij}\prod_{k\notin I}\overline{H_{kj}}.\tag{141}
$$

Vanishing means that the entrywise products of complementary row triples are orthogonal. Column phases cancel and row phases give a common unit factor, so simultaneous vanishing respects equivalence.

###### Proposition S.8 (Fourier vanishing).

If $H$ is not equivalent to Tao’s matrix, then $M_{I}(H)=M_{I}(H^{T})=0$ for every three-element set $I$.

For Tao’s symmetric representative $S_{6}$ \[[64](#ref-64), Eq. (10)\], three summands are $1$ and three $\omega^{2}$, so $M_{\{1,2,3\}}(S_{6})=(1+\omega^{2})/2=-\omega/2\neq 0$. We prove the conjecture \[[71](#ref-71), Conjecture 2.3\] from reconstruction and linear algebra, independently of the numerical atlas.

#### 4a. Complementary-block identities

For $H=\left(\begin{smallmatrix}E&B\\ C&D\end{smallmatrix}\right)$, $B,C$ have the same $g,\eta,\chi$. Their $\Psi$ values vanish if $g=0$, coincide and are real if $g>0,R=0$, and are conjugate if $R>0$ by Proposition [S.4](https://arxiv.org/html/2611.06917v1#Thmproposition4). Exchanging column halves gives, in every case,

$$
\Psi(H[I,J])=\overline{\Psi(H[I^{c},J^{c}])},\qquad|I|=|J|=3.\tag{142}
$$

Write $X^{[2]}$ for entrywise squaring and $P_{X}=\prod_{a,b}X_{ab}$. Cayley’s identity \[[82](#ref-82), Theorem 1.2\] gives, for any $3\times 3$ matrix whose entries have magnitude one,

$$
\det X^{[2]}=\operatorname{perm}(X)\det X-2P_{X}\overline{\det X},\qquad\Psi(X)=2|\det X|^{2}+\frac{\det X\det X^{[2]}}{P_{X}}.\tag{143}
$$

The even and odd permanent terms each have product $P_{X}$, and their pairwise-product sums are $P_{X}$ times their conjugate sums. Subtract their sums of squares, using $\sum a^{2}=(\sum a)^{2}-2\sum_{i<j}a_{i}a_{j}$, for the first formula; multiply by $\det X/P_{X}$ for the second. A singular block therefore has a singular entrywise square.

Define $(A_{I})_{ij}=H_{ij}^{2}/\prod_{r\in I}H_{rj}$, $i\in I$, write $A_{I,J}$ for its columns in $J$, and set $\sigma(I,J)=\sum_{i\in I}i+\sum_{j\in J}j$. Jacobi’s identity with $H^{-1}=H^{\dagger}/6$, then Eqs. ([142](https://arxiv.org/html/2611.06917v1#A0.E142))–([143](https://arxiv.org/html/2611.06917v1#A0.E143)), give

$$
\displaystyle\det H[I^{c},J^{c}] \displaystyle=(-1)^{\sigma(I,J)}\frac{\det H}{216}\,\overline{\det H[I,J]},\tag{144}
$$

$$
\displaystyle\det A_{I,J} \displaystyle=(-1)^{\sigma(I,J)}\frac{\overline{\det H}}{216}\,\overline{\det A_{I^{c},J^{c}}}.
$$

For $\det H[I,J]\neq 0$, cancel this factor after substitution. Otherwise Jacobi’s identity and Eq. ([143](https://arxiv.org/html/2611.06917v1#A0.E143)) make both complementary minors of the entrywise squares zero, proving the same relation.

#### 4b. Vanishing of the row and column moments

If $A_{I}$ has rank three, Eq. ([144](https://arxiv.org/html/2611.06917v1#A0.E144)) makes $\overline{A_{I^{c}}}$ rank three. Permute columns to make the first three of $A_{I}$ nonsingular; the complementary three of $\overline{A_{I^{c}}}$ are then nonsingular. Invertible row changes give $A=(I_{3}\ U)$ and $C=(V\ I_{3})$. At $J_{0}=\{1,2,3\}$ both pivot minors equal one, so $\det A_{J}=(-1)^{\sum_{j\in J}j-6}\det C_{J^{c}}$. Exchanging columns $1,4$ gives $U_{11}=-V_{11}$, and the nine exchanges give $V=-U^{T}$. Undoing the row changes yields

$$
A_{I}A_{I^{c}}^{\dagger}=0,\qquad(A_{I}A_{I^{c}}^{\dagger})_{ik}=6M_{\{i,\ell,m\}}(H),\quad i\in I,\quad I^{c}=\{k,\ell,m\}.\tag{145}
$$

These nine moments and their conjugates $M_{S^{c}}=\overline{M_{S}}$ give all eighteen mixed row triples; only $M_{I},M_{I^{c}}$ remain.

A nonsingular $H^{[2]}[I,J]$ supplies such a rank-three $A_{I}$. Its rows form a basis, so any nonzero row $H^{[2]}[k,J]$, $k\notin I$, can replace some row $i\in I$ while preserving nonsingularity. For the resulting triple $I^{\prime}$, Eq. ([145](https://arxiv.org/html/2611.06917v1#A0.E145)) using rows $k,i$ gives $M_{I^{c}}$; its conjugate gives $M_{I}$.

If $H$ is not equivalent to $F_{6}$, Proposition [S.5](https://arxiv.org/html/2611.06917v1#Thmproposition5) gives a strict corner. Its block $B$ has nonreal $\Psi(B)$, so Eq. ([143](https://arxiv.org/html/2611.06917v1#A0.E143)) forces $\det B^{[2]}\neq 0$. For the Fourier matrix we obtain directly

$$
6M_{I}(F_{6})=\sum_{j=1}^{6}e^{2\pi{\rm i}(2\sum_{i\in I}i-21)(j-1)/6}=0,\tag{146}
$$

because $2\sum_{i\in I}i-21$ is odd and therefore not divisible by six. Finally, apply the row result to $H^{T}$. Transposition preserves equivalence and Tao’s representative is symmetric, so $H^{T}$ is non-Tao whenever $H$ is. This proves the column moments as well, and with them Proposition [S.8](https://arxiv.org/html/2611.06917v1#Thmproposition8).

### 5. Mutually unbiased constellations

Each constellation contains $\{\mathbf{e}_{1},\ldots,\mathbf{e}_{5}\}$ from the identity basis. The other vectors are listed without their normalization factor $1/\sqrt{6}$. Put $\omega=(-1+{\rm i}\sqrt{3})/2$, $\mathbf{1}=(1,1,1,1,1,1)^{T}$, and define

$$
\displaystyle\Lambda \displaystyle=\operatorname{diag}(1,1,\omega,\bar{\omega},\omega,\bar{\omega}),\qquad\mathbf{h}=(1,-1,T,Q,-T,-Q)^{T},\tag{147}
$$

$$
\displaystyle\mathbf{x}^{\prime} \displaystyle=(\bar{x}_{2},-1,T\bar{\omega}\bar{x}_{5},Q\omega\bar{x}_{6},-T\bar{\omega}\bar{x}_{3},-Q\omega\bar{x}_{4})^{T},\qquad\mathbf{x}=\mathbf{b},\mathbf{c}.
$$

The three additional groups are

$$
\displaystyle\{5,3,3,3\}_{6}: \displaystyle\{\mathbf{1},\Lambda\mathbf{1},\Lambda^{2}\mathbf{1}\},\quad\{\mathbf{b},\Lambda\mathbf{b},\Lambda^{2}\mathbf{b}\},\quad\{\mathbf{c},\Lambda\mathbf{c},\Lambda^{2}\mathbf{c}\},\tag{148}
$$

$$
\displaystyle\{5,4,3,1\}_{6}: \displaystyle\{\mathbf{1},\mathbf{h},\Lambda^{2}\mathbf{h},\Lambda\mathbf{1}\},\quad\{\mathbf{b},\Lambda\mathbf{b},\Lambda^{2}\mathbf{b}\},\quad\{\mathbf{c}\},
$$

$$
\displaystyle\{5,5,2,2\}_{6}: \displaystyle\{\mathbf{1},\mathbf{h},\Lambda\mathbf{h},\Lambda^{2}\mathbf{h},\Lambda^{2}\mathbf{1}\},\quad\{\mathbf{b},\mathbf{b}^{\prime}\},\quad\{\mathbf{c},\mathbf{c}^{\prime}\}.
$$

The entries are specified separately for each case.

##### $\{5,3,3,3\}_{6}$.

Take

$$
a=\frac{1+{\rm i}\sqrt{15}}{4},\qquad\mathbf{b}=(1,\bar{\omega},1,a,\omega,a)^{T},\qquad\mathbf{c}=(1,\bar{\omega},\bar{a},\omega,\bar{a},1)^{T}.\tag{149}
$$

##### $\{5,4,3,1\}_{6}$.

Take $T=Q=1$ and

$$
\mathbf{b}=(1,-{\rm i},\omega,1,-{\rm i}\omega,-{\rm i})^{T},\qquad\mathbf{c}=(1,e,p,pq,{\rm i}p\overline{de},dpq)^{T}.\tag{150}
$$

The four fixed phases are $d=F(\beta)$, $e=F(\bar{\omega}\beta)$, $p=G(\beta)$ and $q=G(\bar{\omega}\beta)$, where

$$
\displaystyle R \displaystyle=\sqrt{\frac{\sqrt{5}-1}{2}},\qquad\kappa=\sqrt{3}\,R^{3},\qquad\eta=\frac{R-1+{\rm i}R^{2}}{2R^{2}},\qquad\beta^{3}=\frac{R^{2}}{4}(-1+{\rm i}R^{3}),\tag{151}
$$

$$
\displaystyle Y(t) \displaystyle=2R\operatorname{Im}t,\qquad F(t)=-\frac{(Y(t)+1)(2Y(t)-1)}{\kappa}+{\rm i}Y(t),\qquad G(t)=\frac{(1-{\rm i})t}{R}\frac{\overline{t+\eta}}{t+\eta}.
$$

The real square roots are positive; any cube root $\beta$ gives a constellation.

##### $\{5,5,2,2\}_{6}$.

Write $\mathbf{b}=(1,b_{2},\ldots,b_{6})^{T}$, $\mathbf{c}=(1,c_{2},\ldots,c_{6})^{T}$ and set

$$
(T,Q,b_{2},\ldots,b_{6},c_{2},\ldots,c_{6})=\left(\frac{1+{\rm i}t_{j}}{1-{\rm i}t_{j}}\right)_{j=1}^{12}.\tag{152}
$$

The real vector $t$ is the unique solution of

$$
\displaystyle|\mathbf{z}^{\dagger}\mathbf{b}|^{2} \displaystyle=|\mathbf{z}^{\dagger}\mathbf{c}|^{2}=6 \displaystyle\bigl(\mathbf{z}\in\{\mathbf{1},\mathbf{h},\Lambda\mathbf{h},\Lambda^{2}\mathbf{h},\Lambda^{2}\mathbf{1}\}\bigr),\tag{153}
$$

$$
\displaystyle|\mathbf{b}^{\dagger}\mathbf{c}|^{2} \displaystyle=|\mathbf{b}^{\dagger}\mathbf{c}^{\prime}|^{2}=6
$$

in the rational box

$$
\|t-m/10^{7}\|_{\infty}\leq 10^{-6},\qquad\begin{aligned} m=(&88191,-12383399,-17366867,-6227352,-15603052,-1112587,\\ &34985264,13037208,17392983,1296019,-22919921,7181585)^{T}.\end{aligned}\tag{154}
$$

We first find an approximate solution numerically, then use interval arithmetic to prove that the stated box contains exactly one solution of the overlap equations, which specifies the vector entries as exact algebraic numbers. The remaining overlaps follow from the antiunitary map $J\mathbf{x}=(\bar{x}_{2},-\bar{x}_{1},T\bar{\omega}\bar{x}_{5},Q\omega\bar{x}_{6},-T\bar{\omega}\bar{x}_{3},-Q\omega\bar{x}_{4})^{T}$, for which $\mathbf{x}^{\prime}=J\mathbf{x}$ when $x_{1}=1$. Since $J^{2}=-I$ and $\langle J\mathbf{a},J\mathbf{b}\rangle=\langle\mathbf{b},\mathbf{a}\rangle$, $\langle\mathbf{x},J\mathbf{x}\rangle=0$, so $\mathbf{b}\perp\mathbf{b}^{\prime}$ and $\mathbf{c}\perp\mathbf{c}^{\prime}$. $J$ permutes, up to phases, the rays of the orthonormal basis completing the five-vector group, so the first line of Eq. ([153](https://arxiv.org/html/2611.06917v1#A0.E153)) carries over to $\mathbf{b}^{\prime},\mathbf{c}^{\prime}$, the sixth vector by Parseval. Finally $|\langle J\mathbf{b},J\mathbf{c}\rangle|=|\langle\mathbf{b},\mathbf{c}\rangle|$ and $|\langle J\mathbf{b},\mathbf{c}\rangle|=|\langle\mathbf{b},J\mathbf{c}\rangle|$ give the remaining cross overlaps.

##### Strong unextendibility.

Every classified triple is strongly unextendible: no unit vector is unbiased to all three bases. For the continuous normal form this is Ref. \[[66](#ref-66), Corollary 9.1\]; for the isolated Fourier triple, equivalent to a product triple, it is Ref. \[[31](#ref-31)\]. This resolves Problem 10.3 of Ref. \[[61](#ref-61)\]. In a hypothetical $\{5,5,5,1\}_{6}$, complete each five-vector set by its unique orthogonal ray. A unit vector unbiased to the first five members is also unbiased to the sixth, since $|\langle b_{6}|v\rangle|^{2}=1-\sum_{r=1}^{5}|\langle b_{r}|v\rangle|^{2}=1/6$. Applying this successively gives three MUBs and a vector unbiased to all three, contradicting strong unextendibility.
