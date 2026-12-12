# Catalog entries vs PO (MUSE-004 survey)

AuthorityEffect: None. Source: `overview.tex` at openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68, downloaded to survey/overview.tex (328175 bytes, verified local copy).
Every statement below is a **catalog-claim** (verbatim catalog text), NOT a verified proof. Manuscript paths are the catalog's href targets (main branch), not fetched/verified here.

## Ranking by actual mathematical connection to PO

PO reference mechanisms: factorization obstruction (product retraction Pi, normal leakage, demand not factoring through report), nonattainment, quotient observability (Thm 7.9: Phi(omega)<=K(||d1 omega||+||ell omega||), uniformity of K), capacity, retention (H1 retained by ell).
No entry is exact/specialization/generalization of a PO theorem on catalog evidence alone; strongest are shared-mechanism / conditional-bridge.

| Rank | Entry | Classification | Justification |
|---|---|---|---|
| 1 | 373 Nonattainment in three-marginal Coulomb transport | shared-mechanism | Factorization-through-a-report nonattainment: optimum need not be a deterministic function of first particle/marginal; Monge (=factorized/deterministic) infimum equals Kantorovich infimum but is not attained. Directly parallels PO report/demand factorization failure plus nonattainment, but objects (Coulomb transport vs product retraction/quotient) differ; no PO theorem is a special case. |
| 2 | 177 Bounded-degree coboundary expanders in every dimension | conditional-bridge | Uniform coboundary expansion is the quantitative form of quotient observability: a uniform K bounding quotient distance by coboundary/curvature report across an arbitrarily large bounded-degree family, cf. Thm 7.9 and its non-uniform-K example (best K=n) vs K=1 direct-sum family. Bridge is conditional: F2 simplicial expansion vs real l1 cochain Phi; constants/norms do not transfer without a comparison theorem. |
| 3 | 278 Failure of Kohn--Sham ensemble representation | shared-mechanism | Representability obstruction: a ground-state density (report) has no noninteracting ensemble representation by an admissible local potential. Same shape as demand-not-factoring-through-report / state outside retraction image, in DFT variables; not a PO specialization. |
| 4 | 365 Joint metric and connection recovery from one boundary patch | shared-mechanism | Report-fiber observability up to gauge: boundary-patch data determine metric+connection modulo diffeo/gauge (positive), while measurable conductivities give identical full-boundary data (fiber nontrivial). Parallels Thm 7.9 injectivity on H1=ker/B and Local-Green/Global-Red fiber blindness; PDE inverse problem, not PO. |
| 5 | 265 The two-dimensional gapped area law | shared-mechanism | Capacity of factorized approximation: gapped 2D ground states admit PEPS (tensor-network generalization of product states) with polynomial bond dimension and L^-1 error. Connects to PO product-manifold distance/capacity (Sec 5.11) as the approximability side; PO bounds defect growth, this bounds representational cost. |
| 6 | 119 The Courtade--Kumar and Hellinger conjectures | shared-mechanism | Retention under a summary/report: single coordinate retains most mutual information after noise; randomized summaries at fixed initial information. Literal retention/capacity optimization over reports, but information-theoretic, no quotient/cochain structure. |
| 7 | 089 Bounded-distortion $L_1$ embeddings of planar and bounded-treewidth graphs | analogy | Bounded-distortion L1 embedding and bounded flow-cut gaps: l1 geometry of cuts is the ambient geometry of PO Phi (l1 quotient seminorm), and distortion is a K-type constant. No factorization, dynamics, or cohomology statement. |
| 8 | 094 Subpolynomial dimension reduction in $L_p$ | analogy | Dimension/capacity for retaining Lp metric: approximate embedding in n^o(1) vs exact Theta(n^2). Exact-vs-approximate capacity gap echoes retention cost; no obstruction/quotient mechanism. |
| 9 | 289 The strong Kadison--Kastler conjecture | analogy | Stability of an algebraic structure under closeness, with one-sided counterexamples: K-type stability of a quotient/gauge identification (unitary conjugacy). Operator-algebraic; connection is stability-form only. |
| 10 | 325 The complete Crouzeix conjecture | analogy | Norm controlled by a scalar report (numerical range) with sharp universal constant 2: form Phi <= K||report|| as in Thm 7.9, but no quotient, coboundary, or factorization. |
| 11 | 293 A counterexample to the hyperinvariant-subspace problem | analogy | Absence of invariant projection/subspace for a quasinilpotent operator: "projection obstruction" in name and invariant-retention flavour only; no report/demand, product state, or quotient observability. |
| 12 | 281 QAOA optimality for the SK model | analogy | Variational (QAOA) attainment in an ordered limit (size before depth): limit-order/nonattainment flavour and ansatz capacity; no PO mechanism. |
| 13 | 266 Exactly three mutually unbiased bases in dimension six | unrelated | Finite quantum measurement capacity (MUBs in dim 6) with certified computation. Shares only finite-quantum setting; no factorization obstruction, quotient, retention, or nonattainment mechanism. |

## Exact catalog statements (catalog-claim, verbatim)

### 373. Nonattainment in three-marginal Coulomb transport

Catalog statement: "An optimal three-particle Coulomb configuration need not be a deterministic function of the first particle, even for smooth identical spatial densities. The Monge and Kantorovich infima agree, but the Monge infimum is not attained. The same phenomenon occurs for every inverse-power Riesz exponent in each dimension at least two, with a suitable density in each case."

Manuscript path(s):
- `preprints/A-counterexample-to-the-Monge-ansatz-for-the-three-marginal-Coulomb-cost-September-25-2026/paper.pdf` (A counterexample to the Monge ansatz for the three-marginal Coulomb cost) — https://github.com/openai/math/blob/main/preprints/A-counterexample-to-the-Monge-ansatz-for-the-three-marginal-Coulomb-cost-September-25-2026/paper.pdf

### 177. Bounded-degree coboundary expanders in every dimension

Catalog statement: "Constructs arbitrarily large finite $d$-dimensional simplicial complexes, for every $d\ge3$, with uniformly bounded vertex degrees and uniform $\mathbb F_2$ coboundary expansion in every degree below $d$. Together with the known graph and two-dimensional cases, this establishes the existence of such expanders in every positive dimension."

Manuscript path(s):
- `preprints/Bounded-degree-coboundary-expanders-in-every-dimension-September-24-2026/paper.pdf` (Bounded-degree coboundary expanders in every dimension) — https://github.com/openai/math/blob/main/preprints/Bounded-degree-coboundary-expanders-in-every-dimension-September-24-2026/paper.pdf

### 293. A counterexample to the hyperinvariant-subspace problem

Catalog statement: "Constructs a nonzero norm-quasinilpotent operator on every infinite-dimensional separable complex Hilbert space with no nonzero proper closed subspace invariant under every commuting operator. The construction also gives operators with no nontrivial invariant projection in the hyperfinite type $\mathrm{II}_1$ factor."

Manuscript path(s):
- `preprints/Invariant-projection-counterexamples-for-every-irrational-rotation-September-27-2026/paper.pdf` (Invariant-projection counterexamples for every irrational rotation) — https://github.com/openai/math/blob/main/preprints/Invariant-projection-counterexamples-for-every-irrational-rotation-September-27-2026/paper.pdf
- `preprints/Backward-intertwiners-and-a-transitive-commutant-September-27-2026/paper.pdf` (Backward intertwiners and a transitive commutant) — https://github.com/openai/math/blob/main/preprints/Backward-intertwiners-and-a-transitive-commutant-September-27-2026/paper.pdf

### 265. The two-dimensional gapped area law

Catalog statement: "Proves an entropy area law for unique ground states of finite-range Hamiltonians on arbitrary finite induced square-lattice domains, using only a uniform full-system spectral gap and bounds on the local interactions. On open $L\times L$ squares, uniformly gapped nearest-neighbor ground states also admit projected entangled-pair state approximations with polynomial bond dimension and global vector error at most $L^{-1}$."

Manuscript path(s):
- `preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/paper.pdf` (Two-dimensional area law) — https://github.com/openai/math/blob/main/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/paper.pdf
- `preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/paper.pdf` (Polynomial PEPS approximation) — https://github.com/openai/math/blob/main/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/paper.pdf

### 289. The strong Kadison--Kastler conjecture

Catalog statement: "Proves that sufficiently close unital von Neumann algebras on the same Hilbert space are conjugate by a unitary arbitrarily close to the identity, with a universal tolerance in the operator-norm distance between unit balls. Counterexamples show that near-identity conjugacy fails for one-sided near inclusions, and that arbitrarily close norm-separable $C^*$-algebras need not be ambiently unitarily conjugate."

Manuscript path(s):
- `preprints/Universal-strong-Kadison-Kastler-stability-September-23-2026/paper.pdf` (Universal strong Kadison–Kastler stability) — https://github.com/openai/math/blob/main/preprints/Universal-strong-Kadison-Kastler-stability-September-23-2026/paper.pdf
- `preprints/Near-Inclusions-of-von-Neumann-Algebras-Without-Small-Spatial-Embeddings-October-5-2026/near-inclusions.pdf` (Near Inclusions of von Neumann Algebras Without Small Spatial Embeddings) — https://github.com/openai/math/blob/main/preprints/Near-Inclusions-of-von-Neumann-Algebras-Without-Small-Spatial-Embeddings-October-5-2026/near-inclusions.pdf
- `preprints/Close-Separable-Cstar-Algebras-Without-Spatial-Conjugacy-October-5-2026/paper.pdf` (Close Separable $C^*$-Algebras Without Spatial Conjugacy) — https://github.com/openai/math/blob/main/preprints/Close-Separable-Cstar-Algebras-Without-Spatial-Conjugacy-October-5-2026/paper.pdf

### 278. Failure of Kohn--Sham ensemble representation

Catalog statement: "Constructs a three-electron Coulomb molecule with two equal positive-integer-charge nuclei whose absolute ground-state density has no noninteracting ground-state ensemble representation by a single real spin-independent local potential in $L^{3/2}(\mathbb R^3)+L^\infty(\mathbb R^3)$. This disproves Kohn--Sham ensemble representability for that potential class; the required nuclear charge is specified nonnumerically."

Manuscript path(s):
- `preprints/A-Coulomb-Ground-State-Density-without-Kohn-Sham-Ensemble-Representation-September-25-2026/paper.pdf` (A Coulomb ground-state density without Kohn-Sham ensemble representation) — https://github.com/openai/math/blob/main/preprints/A-Coulomb-Ground-State-Density-without-Kohn-Sham-Ensemble-Representation-September-25-2026/paper.pdf

### 365. Joint metric and connection recovery from one boundary patch

Catalog statement: "Zero-frequency measurements on any nonempty open boundary patch determine a smooth metric and smooth unitary connection on a trivial Hermitian rank-two bundle over a compact connected manifold of dimension at least three, up to diffeomorphism and gauge fixed on that patch. Inputs and observations use the same patch. In contrast, distinct uniformly positive bounded measurable scalar conductivities on a three-dimensional ball can have identical full-boundary data."

Manuscript path(s):
- `preprints/Determination-of-a-metric-and-a-unitary-connection-from-one-boundary-patch-October-5-2026/paper.pdf` (Determination of a metric and a unitary connection from one boundary patch) — https://github.com/openai/math/blob/main/preprints/Determination-of-a-metric-and-a-unitary-connection-from-one-boundary-patch-October-5-2026/paper.pdf
- `preprints/Smooth-Anisotropic-Uniqueness-in-the-Calderon-Problem-from-One-Boundary-Patch-September-24-2026/paper.pdf` (Smooth anisotropic uniqueness) — https://github.com/openai/math/blob/main/preprints/Smooth-Anisotropic-Uniqueness-in-the-Calderon-Problem-from-One-Boundary-Patch-September-24-2026/paper.pdf
- `preprints/Nonuniqueness-for-Bounded-Measurable-Scalar-Conductivities-in-Three-Dimensions-September-23-2026/paper.pdf` (Measurable scalar nonuniqueness) — https://github.com/openai/math/blob/main/preprints/Nonuniqueness-for-Bounded-Measurable-Scalar-Conductivities-in-Three-Dimensions-September-23-2026/paper.pdf

### 119. The Courtade--Kumar and Hellinger conjectures

Catalog statement: "Proves the Courtade--Kumar conjecture: among Boolean functions of independent uniform bits, a single coordinate retains the most mutual information after independent bit-flip noise. A stronger theorem treats randomized binary summaries at fixed initial information. The Hellinger conjecture is also proved for every Boolean output bias and noise correlation."

Manuscript path(s):
- `preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026/main.pdf` (Sharp binary-information contraction) — https://github.com/openai/math/blob/main/preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026/main.pdf
- `preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026/main.pdf` (Arbitrary-bias Hellinger contraction) — https://github.com/openai/math/blob/main/preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026/main.pdf

### 089. Bounded-distortion $L_1$ embeddings of planar and bounded-treewidth graphs

Catalog statement: "Resolves the planar and bounded-treewidth cases of the Gupta--Newman--Rabinovich--Sinclair conjecture. Shortest-path metrics of finite connected graphs with arbitrary positive edge lengths embed into real $L_1$ with universal distortion for planar graphs, and distortion depending only on treewidth for bounded-treewidth graphs. The corresponding multicommodity flow--cut gaps are uniformly bounded."

Manuscript path(s):
- `preprints/Planar-Graph-Metrics-Embed-into-L1-with-Constant-Distortion-September-23-2026/paper.pdf` (Planar graph embeddings) — https://github.com/openai/math/blob/main/preprints/Planar-Graph-Metrics-Embed-into-L1-with-Constant-Distortion-September-23-2026/paper.pdf
- `preprints/L1-Embeddings-of-Graphs-of-Bounded-Treewidth-September-23-2026/paper.pdf` (Bounded-treewidth embeddings) — https://github.com/openai/math/blob/main/preprints/L1-Embeddings-of-Graphs-of-Bounded-Treewidth-September-23-2026/paper.pdf

### 281. QAOA optimality for the SK model

Catalog statement: "Proves that QAOA approaches the ground-state energy of the Gaussian zero-field Sherrington--Kirkpatrick model when system size tends to infinity before circuit depth. For every accuracy, finite depth and deterministic angles independent of size and disorder achieve the required limiting expected energy per spin. This also yields leading-order optimal expected MaxCut values on large-degree random regular graphs, with size tending to infinity before degree."

Manuscript path(s):
- `preprints/QAOA-attains-the-SK-ground-state-energy-in-the-thermodynamic-first-limit-September-25-2026/QAOA-attains-the-SK-ground-state-energy-in-the-thermodynamic-first-limit-September-25-2026.pdf` (QAOA attains the SK ground-state energy in the thermodynamic-first limit) — https://github.com/openai/math/blob/main/preprints/QAOA-attains-the-SK-ground-state-energy-in-the-thermodynamic-first-limit-September-25-2026/QAOA-attains-the-SK-ground-state-energy-in-the-thermodynamic-first-limit-September-25-2026.pdf
- `preprints/Full-support-of-the-zero-temperature-Sherrington-Kirkpatrick-order-parameter-September-27-2026/main.pdf` (Full support of the zero-temperature Sherrington-Kirkpatrick order parameter) — https://github.com/openai/math/blob/main/preprints/Full-support-of-the-zero-temperature-Sherrington-Kirkpatrick-order-parameter-September-27-2026/main.pdf

### 094. Subpolynomial dimension reduction in $L_p$

Catalog statement: "For every fixed $1<p<\infty$ and distortion $D>1$, every $n$-point subset of real $L_p$ embeds into $\ell_p^d$ with distortion at most $D$ and dimension $d=n^{o(1)}$, answering Naor's sublinear-dimension question for $p\ne2$. In contrast, exact embeddings require worst-case dimension $\Theta(n^2)$ when $p\ne2$."

Manuscript path(s):
- `preprints/Subpolynomial-dimension-reduction-in-Lp-September-23-2026/paper.pdf` (Subpolynomial dimension reduction in Lp) — https://github.com/openai/math/blob/main/preprints/Subpolynomial-dimension-reduction-in-Lp-September-23-2026/paper.pdf

### 325. The complete Crouzeix conjecture

Catalog statement: "Resolves the complete Crouzeix conjecture: for every bounded operator $A$ on a complex Hilbert space and every finite matrix-valued polynomial $P$, one has $\lVert P[A]\rVert\le2\sup_{z\in W(A)}\lVert P(z)\rVert$, where $W(A)$ is the numerical range. The constant $2$ is sharp, independent of the matrix size, and valid in infinite dimensions."

Manuscript path(s):
- `preprints/A-direct-proof-of-the-complete-Crouzeix-inequality-September-26-2026/paper.pdf` (Direct proof) — https://github.com/openai/math/blob/main/preprints/A-direct-proof-of-the-complete-Crouzeix-inequality-September-26-2026/paper.pdf
- `preprints/The-complete-Crouzeix-theorem-September-23-2026/paper.pdf` (Structural proof) — https://github.com/openai/math/blob/main/preprints/The-complete-Crouzeix-theorem-September-23-2026/paper.pdf

### 266. Exactly three mutually unbiased bases in dimension six

Catalog statement: "Proves $N(6)=3$, resolving Zauner\textquotesingle s dimension-six mutually unbiased bases conjecture: three such bases exist in $\mathbb C^6$, but four cannot. The exclusion is a complete certified computation under the stated binary64 arithmetic and compiler conditions. An independent companion proves the Matolcsi--Ruzsa--Weiner Fourier-vanishing conjecture for order-six complex Hadamard matrices outside Tao\textquotesingle s cubic equivalence class."

Manuscript path(s):
- `preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf` (Maximum number of bases) — https://github.com/openai/math/blob/main/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf
- `preprints/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026.pdf` (Exact Fourier certificates) — https://github.com/openai/math/blob/main/preprints/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026.pdf
