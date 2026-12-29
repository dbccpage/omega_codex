# **Unconditional Edge Reconstruction of Simple Graphs of Linear Density**<sup>∗</sup> 

##### **Abstract** 

We prove unconditionally that every finite simple undirected graph _G_ 0 on _n_ 0 _≥_ 4 vertices with _m_ = _|E_ ( _G_ 0) _| ≥_ 1000 _n_ 0 edges is uniquely determined up to isomorphism by its edge-deck _DE_ ( _G_ 0) = _{{_ [ _G_ 0 _− e_ ] : _e ∈ E_ ( _G_ 0) _}}_ of unlabelled single-edge-deleted spanning subgraphs. In particular, every finite simple graph of minimum degree at least 2000 (or average degree at least 2000, across arbitrary multi-degreed and unbounded-degree sequences) is edge-reconstructible. For general simple graphs without structural, connectivity, Hamiltonicity, or degree-gap hypotheses, this lowers Vladimír Müller’s threshold _m > n_ 0 log2 _n_ 0 ( _J. Combin. Theory Ser. B_ **22** (1977), 281–283) to linear edge density with no logarithmic or iterated-logarithmic factors. The proof introduces a single lexicographic degree-ordered Kruskal minimum spanning tree across all dyadic degree thresholds ∆ _k_ = 2<sup>_k_</sup> _⌈_ 2<sup>_d/_¯16</sup> _⌉_ , showing that any connected counterexample of average degree _d_<sup>¯</sup> _≥_ 2000 concentrates more than 0 _._ 15 _m_ bits of component-multiplicity entropy on low-multiplicity non-bridge components at scales 2∆ _k >_ 2<sup>_d/_¯8</sup> . This entropy is then ruled out by three scale-free automorphism-normalized shift-invariant polynomial mechanisms: a top-down contractive recurrence on gap-free internal-edge component polynomials via pruned Kruskal core trees, high-ratio orbit-freezing and a cumulative-base subgroup chain on the open-neighborhood twin quotient, and half-degree sampling coupled with decision-tree encoding and linearized degree-excess conservation on twin classes of size one or two. 

## **1 Introduction** 

### **1.1 Definitions and Main Results** 

Throughout this paper, a _graph_ means a finite, undirected, simple graph _G_ = ( _V_ ( _G_ ) _, E_ ( _G_ )) without loops or parallel edges, where _E_ ( _G_ ) is a subset of the set (︁ _V_ (2 _G_ ))︁ of 2-element subsets of _V_ ( _G_ ). Two graphs _G_ and _H_ are _isomorphic_ , written _G_ =<sup>_∼_</sup> _H_ , if there exists a bijection _φ_ : _V_ ( _G_ ) _→ V_ ( _H_ ) such that _{u, v} ∈ E_ ( _G_ ) if and only if _{φ_ ( _u_ ) _, φ_ ( _v_ ) _} ∈ E_ ( _H_ ) for all distinct _u, v ∈ V_ ( _G_ ). We denote by [ _G_ ] the unlabelled isomorphism class of _G_ , and by Aut( _G_ ) the automorphism group of _G_ , consisting of all isomorphisms _σ_ : _V_ ( _G_ ) _→ V_ ( _G_ ) from _G_ onto itself. 

For a vertex _v ∈ V_ ( _G_ ), write _NG_ ( _v_ ) := _{u ∈ V_ ( _G_ ) : _{u, v} ∈ E_ ( _G_ ) _}_ for its open neighborhood and _dG_ ( _v_ ) := _|NG_ ( _v_ ) _|_ for its degree; _G_ is _r-regular_ if _dG_ ( _v_ ) = _r_ for every _v ∈ V_ ( _G_ ). Write _δ_ ( _G_ ) := min _v∈V_ ( _G_ ) _dG_ ( _v_ ) and ∆( _G_ ) := max _v∈V_ ( _G_ ) _dG_ ( _v_ ) when _V_ ( _G_ ) _̸_ = _∅_ (and _δ_ ( _∅_ ) = ∆( _∅_ ) := 0), and for _t ∈_ R put _V≥t_ ( _G_ ) := _{v ∈ V_ ( _G_ ) : _dG_ ( _v_ ) _≥ t}_ and _V<t_ ( _G_ ) := _{v ∈ V_ ( _G_ ) : _dG_ ( _v_ ) _< t}_ . For 

> ∗This paper was entirely obtained by Cogentic [4], an agentic framework for mathematical discovery, using Gemini 4 as the base model. There was no human interaction other than the initial prompt for Cogentic to generate a full proof. The Cogentic harness was built by Yang Cai, Vineet Gupta, Yanchen Jiang, Christopher Liaw, Aranyak Mehta, Grigoris Velegkas, and Di Wang. 

1 

_A ⊆ V_ ( _G_ ), write _G_ [ _A_ ] := ( _A, E_ ( _G_ ) _∩_ (︁ _A_ 2 )︁) for the subgraph of _G_ induced by _A_ , and abbreviate _G − v_ := _G_ [ _V_ ( _G_ ) _\ {v}_ ] for _v ∈ V_ ( _G_ ). The _vertex-deck_ of _G_ is the finite multiset 



<!-- Start of picture text -->
D ( G ) := {{ [ G − v ] :  v ∈ V  ( G ) }}<br><!-- End of picture text -->

of cardinality _|V_ ( _G_ ) _|_ , with elements counted with multiplicity. Two graphs _G_ and _H_ satisfying _D_ ( _G_ ) = _D_ ( _H_ ) (hence _|V_ ( _G_ ) _|_ = _|V_ ( _H_ ) _|_ ) are called _hypomorphic_ , and _G_ is _vertex-reconstructible_ if every simple graph _H_ with _D_ ( _H_ ) = _D_ ( _G_ ) satisfies _H_<sup>_∼_</sup> = _G_ . Kelly [11] and Ulam [18] conjectured that every simple graph on at least three vertices is vertex-reconstructible. 

For an edge _e ∈ E_ ( _G_ ), let _G − e_ := ( _V_ ( _G_ ) _, E_ ( _G_ ) _\ {e}_ ) be the spanning subgraph obtained by deleting _e_ . The _edge-deck_ of _G_ is the finite multiset 



<!-- Start of picture text -->
DE ( G ) := {{ [ G − e ] :  e ∈ E ( G ) }}<br><!-- End of picture text -->

of cardinality _|E_ ( _G_ ) _|_ . Whenever _|E_ ( _G_ ) _| ≥_ 1, every card [ _G − e_ ] _∈DE_ ( _G_ ) has _|V_ ( _G_ ) _|_ vertices and _|E_ ( _G_ ) _| −_ 1 edges, so _DE_ ( _G_ ) determines both _|V_ ( _G_ ) _|_ and _|E_ ( _G_ ) _|_ = _|DE_ ( _G_ ) _|_ . A graph _G_ is _edge-reconstructible_ if every simple graph _H_ with _|V_ ( _H_ ) _|_ = _|V_ ( _G_ ) _|_ and _DE_ ( _H_ ) = _DE_ ( _G_ ) satisfies _H_<sup>_∼_</sup> = _G_ . 

Writing _Kr_ for the complete graph on _r_ vertices, _K_ 1 _,r_ for the ( _r_ + 1)-vertex star with one center adjacent to _r_ pairwise non-adjacent leaves, and _⊔_ for vertex-disjoint union (with _pKr_ denoting _p_ vertex-disjoint copies of _Kr_ ), edge-reconstructibility fails on _m ≤_ 3 edges for two classical pairs and their extensions by isolated vertices: at _m_ = 2, the matching 2 _K_ 2 and _K_ 1 _,_ 2 _⊔ K_ 1 share two cards isomorphic to _K_ 2 _⊔_ 2 _K_ 1; at _m_ = 3, the graph _K_ 3 _⊔ K_ 1 and the claw _K_ 1 _,_ 3 share three cards isomorphic to _K_ 1 _,_ 2 _⊔ K_ 1. Harary [9] conjectured in 1964 that every finite simple graph with _m ≥_ 4 edges is edge-reconstructible. By a theorem of Hemminger [10], resting on Whitney’s line-graph isomorphism theorem [19], edge-reconstructibility of isolate-free graphs with _m ≥_ 4 edges is equivalent to vertex-reconstructibility of line graphs on at least four vertices. 

Our main theorem establishes unconditional edge-reconstructibility for all simple graphs of linear edge density _m ≥_ 1000 _n_ 0. 

**Theorem 1.1.** _Every finite simple undirected graph G_ 0 _on n_ 0 _≥_ 4 _vertices with_ 



<!-- Start of picture text -->
m = |E ( G 0) | ≥ 1000  n 0<br><!-- End of picture text -->

_edges is edge-reconstructible._ 

Note that when 4 _≤ n_ 0 _≤_ 2000, every _n_ 0-vertex simple graph has at most (︁ _n_ 20)︁ _<_ 1000 _n_ 0 edges, so Theorem 1.1 holds vacuously on 4 _≤ n_ 0 _≤_ 2000 and takes effect for _n_ 0 _≥_ 2001. Whereas regular and bidegreed graphs were settled classically [11, 15], graphs with three or more distinct degrees previously required average degree exceeding 2 log2 ∆( _G_ 0) + _O_ (1) [5]; Theorem 1.1 settles edge reconstruction for all simple graphs of minimum degree at least 2000 regardless of how many distinct degrees appear or how large ∆( _G_ 0) grows. 

**Corollary 1.2.** _Every finite simple undirected graph G_ 0 _with minimum degree δ_ ( _G_ 0) _≥_ 2000 _is edge-reconstructible._ 

_Proof._ Let _G_ 0 be a finite simple graph with _δ_ ( _G_ 0) _≥_ 2000, so _V_ ( _G_ 0) _̸_ = _∅_ (as _δ_ ( _∅_ ) = 0). Pick _v ∈ V_ ( _G_ 0); then _n_ 0 := _|V_ ( _G_ 0) _| ≥ dG_ 0( _v_ ) + 1 _≥_ 2001 _≥_ 4 and _|E_ ( _G_ 0) _|_ =<sup><u>1</u></sup> 2 ∑︁ _u∈V_ ( _G_ 0)<sup>_dG_</sup> 0<sup>(</sup><sup>_u_)</sup><sup>_≥_1000</sup><sup>_n_0,</sup> so _G_ 0 is edge-reconstructible by Theorem 1.1. 

2 

### **1.2 Related Work** 

Early structural reductions for edge reconstruction were established by Greenwell and Hemminger [8], who proved that the degree sequence of a simple graph with _m ≥_ 4 edges is edge-reconstructible (see also Bondy and Hemminger [3]), and by Greenwell [7], who proved that for every simple graph _F_ with _|E_ ( _F_ ) _| ≥_ 4 and no isolated vertices, _DE_ ( _F_ ) determines _D_ ( _F_ ). Since disconnected graphs on at least three vertices are vertex-reconstructible [11], any minimal counterexample to Harary’s conjecture after removing isolated vertices is connected and fails vertex-reconstructibility as well. 

In 1972, Lovász [13] introduced inclusion–exclusion over spanning-subgraph embeddings to prove that every _n_ -vertex simple graph with _m >_<sup><u>1</u></sup> 2 (︁ _n_ 2)︁ edges is edge-reconstructible. In 1977, Müller [14] refined Lovász’s method by summing over edge subsets of fixed missing-edge parity, proving that _G_ is edge-reconstructible whenever 2<sup>_m−_1</sup> _> n_ !, and in particular whenever _m > n_ log2 _n_ . Nash-Williams [16] cast this parity-counting method into a general mapping-difference lemma. As surveyed by Bondy [2] and by Lauri and Scapellato [12], Müller’s bound _m > n_ log2 _n_ remained for nearly five decades the strongest unconditional density bound valid for arbitrary simple graphs. 

Between 1978 and 2026, substantial progress was achieved for restricted graph families and abstract group actions (using standard asymptotic notation _O_ ( _·_ ) _,_ Ω( _·_ ) _,_ Θ( _·_ ) _, o_ ( _·_ ) as _n →∞_ ): 

- (1) _Bounded-degree and low-degree spanning-tree methods._ Restricting the Lovász–Müller parity sum to subsets containing a fixed spanning tree _T_ 0 _⊆ G_ bounds 2<sup>_m−n_</sup> _|_ Aut( _G_ ) _|_ by the number of edgepreserving bijections on _V_ ( _G_ ) carrying _E_ ( _T_ 0) into _E_ ( _G_ ). Using this principle, Caro, Krasikov, and Roditty [5] (see also Hoffman’s inequality in Bondy [2]) proved edge-reconstructibility when _m > n_ log2 ∆( _G_ )+ _O_ ( _n_ ) and when _G_ admits a bounded-degree spanning tree. On general graphs of linear edge count _m_ = Θ( _n_ ), however, _o_ ( _n_ ) high-degree hubs of degree Θ( _n_ ) can force every spanning tree to have maximum degree Θ( _n_ ), returning _n_ log2 ∆( _G_ ) to Θ( _n_ log _n_ ). 

- (2) _Restricted degree and induced-subgraph families._ Myrvold, Ellingham, and Hoffman [15] proved edge-reconstructibility for bidegreed graphs and graphs with large gaps in their degree sequences. Ellingham, Pyber, and Yu [6] settled edge reconstruction for all claw-free ( _K_ 1 _,_ 3-free) graphs with _m ≥_ 4, and Pyber [17] proved edge-reconstructibility for all sufficiently large Hamiltonian graphs by using a Hamiltonian path as a spanning tree of maximum degree 2. Arbitrary graphs with _m ≥_ 1000 _n_ need not be claw-free or Hamiltonian, and their vertex degrees can populate every integer scale from 1 up to _n −_ 1 with no empty degree interval. 

- (3) _Subset reconstruction under group actions._ Alon, Caro, Krasikov, and Roditty [1] proved that a subset _A_ of a finite set _U_ acted upon by a group Γ0 is reconstructible up to Γ0-equivalence from its 1-element-deleted deck whenever 2<sup>_|A|−_1</sup> exceeds the index of the stabilizer of _A_ in Γ0. In graph reconstruction without degree gaps, deleting an edge or vertex across scales alters vertex degrees and shifts components between isomorphism classes, preventing a direct reduction to a single group-action subset deck unless hub symmetries, bridge components, and twin stabilizers are controlled simultaneously across all scales. 

### **1.3 Architecture of the Proof and Scope of Spanning-Tree Counting** 

We make this monograph completely self-contained from elementary combinatorics, finite group theory, and real and complex analysis: every graph-reconstruction, polynomial, and group-theoretic ingredient—including Kelly’s Lemma, disconnected vertex reconstruction, Greenwell–Hemminger degree-sequence reconstruction, Greenwell’s edge-to-vertex deck reduction, and Müller’s inequality— is proved in full before use. 

3 

Suppose for contradiction that _G_ 0 and _F_ 0 are non-isomorphic graphs on _n_ 0 _≥_ 4 vertices with _m_ = _|E_ ( _G_ 0) _|_ = _|E_ ( _F_ 0) _| ≥_ 1000 _n_ 0 and _DE_ ( _G_ 0) = _DE_ ( _F_ 0). Stripping their equal numbers of isolated vertices in Section 2 produces connected non-isomorphic graphs _G_ and _H_ on _n ≥_ 4 vertices with average degree _d_<sup>¯</sup> = 2 _m/n ≥_ 2000, identical edge-decks, identical vertex-decks, identical degree sequences, and log2 _n >_ 1000. 

The proof that no such pair ( _G, H_ ) exists rests on four pillars developed across Sections 3–8: 

**1.** _Single-MST multi-scale component-entropy reduction (Section 3)._ Single-threshold localization stalls at _m_ = Θ( _n_ log log _n_ ) because a single (log _n_ )<sup>_O_(1)</sup> degree cutoff still allows (log _n_ )<sup>Θ(</sup><sup>_n_)</sup> parent-child embeddings when hubs have degree Θ(log _n_ ) or larger. Instead, we construct a single lexicographic degree-ordered Kruskal minimum spanning tree _T_ of _G_ across all dyadic thresholds ∆ _k_ = 2<sup>_k_</sup> ∆0 with ∆0 = _⌈_ 2<sup>_d/_¯16</sup> _⌉_ . At every scale ∆ _k_ simultaneously, _T_ restricts to a spanning forest of _G_ [ _V<_ ∆ _k_ ( _G_ )], bounds the number of bridge components (those exited by at least two edges of _T_ ) below _|V≥_ ∆ _k_ ( _G_ ) _|_ , and assigns a single canonical _T_ -parent in _V≥_ ∆ _k_ ( _G_ ) _\V≥_ ∆ _k_ +1( _G_ ) to every isomorphism class _T_ of _V≥_ ∆ _k_ ( _G_ )-labelled non-bridge components of _G_ [ _V<_ ∆ _k_ ( _G_ )]; writing _w_ ˜ _T_ for the number of non-bridge copies in class _T_ , canonical permutations within these classes generate a subgroup of Aut( _G_ ) of order at least<sup>∏︁</sup> _k_ ∏︁ _T_<sup>_w_˜</sup><sup>_T_!.In the spanning-tree Lovász–Müller</sup> inequality against an unknown bijection _τ_ : _V_ ( _G_ ) _→ V_ ( _G_ ), low-degree parents ( _dG_ ( _u_ ) _<_ ∆0) are absorbed by degree truncation at 2<sup>_d/_¯8</sup> , while for hubs _u_ with ∆ _k ≤ dG_ ( _u_ ) _<_ 2∆ _k_ an algebraic split separates the global ratio _dG_ ( _τ_ ( _u_ )) _/c_<sup>_∗_</sup> nb<sup>(</sup><sup>_u_)—where</sup><sup>_c∗_</sup> nb<sup>(</sup><sup>_u_)countsthenon-leaf,</sup> non-bridge _T_ -children of _u_ , summed across all hubs at once via concavity of log2 to _O_ ( _n_ log _d_<sup>¯</sup> ) and decoupling _τ_ from ∆ _k_ —from the scale-local terms _w_ ˜ _T_ log2(2∆ _k/_ ˜ _wT_ ). High-multiplicity classes ( _w_ ˜ _T ≥_ 2∆ _k/_ 2<sup>_d/_¯8</sup> ) and high-degree isolated vertices ( _dG_ ( _w_ ) _≥_ 100 log2(2∆ _k_ )) consume at most 0 _._ 27 _m_ bits, forcing more than 0 _._ 15 _m_ bits onto low-multiplicity classes at scales 2∆ _k >_ 2<sup>_d/_¯8</sup> , divided among multi-vertex component classes, open-neighborhood twin classes of size at least 3, and _T_ -leaf open-twin classes of size 1 or 2. We also prune higher-scale isolated-vertex leaves from the contracted core trees to obtain trees whose edge counts and hub-restriction groups govern all three downstream pillars. 

**2.** _Scale-invariant polynomial decay and bounded-degree bridge rigidity (Sections 4–5)._ In Section 4, we prove over C that for every homogeneous polynomial _P_ ( _y_ 1 _, . . . , yM_ ) of degree _N_ 0 satisfying _P_ ( _y_ 1 + _z, . . . , yM_ + _z_ ) = _P_ ( _y_ 1 _, . . . , yM_ ) for all _z ∈_ C, the ratio of the sum of absolute values of all coefficients of _P_ to the modulus of any single coefficient whose exponent vector has entries at most _t_ is at least ( _t_ + 1)<sup>_N_0</sup><sup>_/_(200</sup><sup>_t_)</sup> (and at least (2 _/_ _~~√~~_ 3)<sup>_N_0</sup> when _t_ = 1). The proof pairs _P_ by polynomial duality against monic Charlier polynomials, controlled via a second-derivative van der Corput oscillatory-integral bound and Bessel-function estimates, and combines scaled partial differentiation with top-degree coefficient extraction to isolate any multiplicity band [ _t_ 0 _, t_ 1] without increasing the _ℓ_ 1-coefficient sum. In Section 5, Cauchy’s theorem and Legendre’s prime-valuation formula along shortest paths show that for any connected graph of maximum degree at most ∆fixing a root vertex, and for any hub-automorphism group acting across a single connected component of _G_ [ _V<_ ∆( _G_ )], the restriction to _R_ unfixed target vertices has order at most (16∆)<sup>_R_</sup> , independent of hub degrees. 

**3.** _Pillar I: Gap-free internal-edge component polynomials and top-down contraction (Section 6), and Pillar II: Twin-quotient orbit-freezing and cumulative-base chains (Section 7)._ In Section 6, a piecewise-linear degree functional isolates internal edge-deleted cards of _G_ [ _V<_ ∆ _k_ ( _G_ )] with zero degree gap, yielding a component-multiplicity difference polynomial annihilated by every connected-graph directional derivative via Lie-bracket commutators. Separating component 

4 

shapes appearing at least three times from those appearing once or twice, bounding a bridgecontrolled hub-symmetry index by a two-phase breadth-first encoding that cancels higher-scale isolated-vertex factorials identically, and establishing a top-down contractive recurrence with uniform column sum below 0 _._ 01 bounds the multi-vertex component contribution below 10<sup>_−_60</sup> _m_ . In Section 7, passing to the open-neighborhood twin quotient of _G_ under _D_ ( _G_ ) = _D_ ( _H_ ), we show that band-localized polynomials of degree at least 2 preserve orbit degrees and remain shift-invariant on a band-invariant high-degree-ratio vertex subset, and construct a descending cumulative-base subgroup chain on the twin quotient with reverse-order coset injectivity to bound the size- _≥_ 3 open-twin contribution below 10<sup>_−_60</sup> _m_ . 

**4.** _Pillar III: Half-degree sampling, pruned decision trees, and ε-linearization (Section 8)._ On the remaining _T_ -leaf open-twin classes of size _t ∈{_ 1 _,_ 2 _}_ and degree 2 _≤ r <_ 100 log2(2∆ _k_ ), twinquotient reductions become vacuous when all twin classes are singletons. Instead, independent 2 _/_ 5-sampling of twin classes with Chebyshev hub pruning selects a twin-closed union _W_ 0 = ⨆︁ _i∈J_<sup>_Vi_ofatleastthree-eighthsofthetwinclassesintheslicewhilepreservingatleast</sup> half of every vertex’s degree in _K_ 0 = _G_ [ _V_ ( _G_ ) _\ W_ 0], paired with a one-per-class transversal _W_ tr _⊆ W_ 0 (alongside direct 1 _/_ 4-sampling at _t_ = 1 or deterministic halving at _t_ = 2 in Lemma 8.3(1)). Degree-strata locking under _D_ ( _G_ ) = _D_ ( _H_ ) stabilizes _V≥_ ∆ _k−_ 1( _G_ ) and all multi-vertex components of _G_ [ _V<_ ∆ _k−_ 1( _G_ )] across every induced embedding of _K_ 0 into _G_ while canceling twin and kernel stabilizers in the normalized vertex-deck polynomial on _W_ tr. Encoding hub restrictions via a breadth-first decision tree on the level-( _k −_ 1) pruned core tree and linearizing the logarithmic degree-excess factors at slope _ε_ = 2001 _r_<sup>againsttheexact</sup> edge-count identity that the uncovered degree excesses across _V≥_ ∆ _k−_ 1( _G_ ) sum to _r|W_ 0 _|_ cancels _r_ identically, bounding the size- _{_ 1 _,_ 2 _}_ leaf-class contribution below 10<sup>_−_61</sup> _m_ and yielding a contradiction in Section 9. 

_Remark_ 1.3 (Natural density limit of spanning-tree Lovász–Müller counting) _._ While sharpening the analytic constants in Sections 3–8 can reduce the numerical factor 1000 in Theorem 1.1, any argument driven by Lovász–Müller parity counting over edge subsets containing a spanning tree encounters an intrinsic barrier at small constant average degree. Specifically, for an asymmetric graph _G_ ( _|_ Aut( _G_ ) _|_ = 1) on _n_ vertices with _m_ edges and average degree _d_<sup>¯</sup> = 2 _m/n_ containing a spanning tree _T_ 0, the _m − n_ + 1 edges outside _T_ 0 supply 2<sup>_m−n_</sup> subsets of fixed missing-edge _<u>d</u>_ ¯ parity, or ( 2<sup>_−_1)</sup><sup>_n_bitsoflowerboundonthenumberofbijectionsof</sup><sup>_V_(</sup><sup>_G_)mapping</sup><sup>_E_(</sup><sup>_T_0)into</sup> _E_ ( _G_ ). Conversely, even in the favorable case where _G_ is _d_<sup>¯</sup> -regular and _T_ 0 is a Hamiltonian path rooted at one endpoint, mapping each internal vertex of _T_ 0 along an unused neighbor of its parent allows ( _d_<sup>¯</sup> _−_ 1) forward choices per step (or _d_<sup>¯</sup> unconditionally), giving (1 _− o_ (1)) _n_ log2( _d_<sup>¯</sup> _−_ 1) bits _<u>d</u>_ ¯ in the degree-product upper bound. On (2 _, ∞_ ), the equation 2<sup>_−_1 = log2(</sup><sup>_d_¯</sup><sup>_−_1)hasuniqueroot</sup> _d_ ¯<sup>_∗_</sup> _≈_ 7 _._ 32 (alongside the root _d_ ¯ = 2), corresponding to _m_ =<sup><u>1</u></sup> 2<sup>_d_¯</sup><sup>_∗n≈_3</sup><sup>_._66</sup><sup>_n_,whileon(1</sup><sup>_, ∞_)the</sup> _<u>d</u>_ ¯ equation 2<sup>_−_1=log2</sup><sup>_d_¯hasuniqueroot</sup><sup>_d_¯=8(</sup><sup>_m_=4</sup><sup>_n_).Foreveryfixed</sup><sup>_d_¯</sup><sup>_∈_(2</sup><sup>_,d_¯</sup><sup>_∗_)—including</sup> subcubic graphs of average degree _d_<sup>¯</sup> _∈_ (2 _,_ 3)—the parity lower bound 2<sup>_m−n_</sup> is exponentially smaller than ( _d_<sup>¯</sup> _−_ 1)<sup>_n−_2</sup> , and on sparse graphs with _m_ = (1 + _o_ (1)) _n_ ( _d_<sup>¯</sup> = 2 + _o_ (1)) the parity lower bound 2<sup>_m−n_</sup> = 2<sup>_o_(</sup><sup>_n_)</sup> is subexponential (equaling 1 when _m_ = _n_ ), falling exponentially below the unconditional degree product _d_<sup>¯</sup><sup>_n−_1</sup> = 2<sup>(1+</sup><sup>_o_(1))</sup><sup>_n_</sup> . Settling Harary’s conjecture across 4 _≤ m <_ 1000 _n_ therefore requires genuinely non-counting deck invariants. 

5 

## **2 Preliminaries, Deck Reductions, and Elementary Estimates** 

### **2.1 Conventions, Graph Strata, Embeddings, and Polynomial Operators** 

Throughout, log2 denotes the base-2 logarithm and ln denotes the natural logarithm. For an integer _M ≥_ 1, write [ _M_ ] := _{_ 1 _, . . . , M }_ (and [0] := _∅_ ). For any set _A_ and integer _k ≥_ 0, write 2<sup>_A_</sup> := _{B_ : _B ⊆ A}_ for the power set of _A_ , (︁ _Ak_ )︁ := _{B ⊆ A_ : _|B|_ = _k}_ for the set of _k_ -element subsets of _A_ , and _|A|_ = # _A_ for the cardinality of a finite set _A_ . For a logical assertion _P_ , write **1** _{P} ∈{_ 0 _,_ 1 _}_ (or **1** _P_ ) for the indicator equal to 1 when _P_ holds and 0 otherwise. For _x ∈_ C and an integer _b ≥_ 0, define the falling factorial ( _x_ ) _b_ :=<sup>∏︁</sup><sup>_b_</sup> _j_<sup>_−_</sup> =0<sup>1(</sup><sup>_x −j_)(with(</sup><sup>_x_)0:= 1)andthebinomial</sup> coefficient (︁ _xb_ )︁ := <u>(</u> _xb_ <u>)!</u> _<u>b</u>_<sup>;inparticular,forintegers0</sup><sup>_≤a < b_,(</sup><sup>_a_)</sup><sup>_b_= 0and</sup> (︁ _ab_ )︁ = 0. For a prime _p_ and a positive integer _N_ , write ord _p_ ( _N_ ) := max _{j ∈_ Z _≥_ 0 : _p_<sup>_j_</sup> _| N }_ for the _p_ -adic valuation of _N_ . Let _G_ be a simple graph. When _V_ ( _G_ ) _̸_ = _∅_ , write _δ_ ( _G_ ) := min _v∈V_ ( _G_ ) _dG_ ( _v_ ) (with _δ_ ( _∅_ ) := 0). Complementing _V≥t_ ( _G_ ) and _V<t_ ( _G_ ) from Section 1, for _t ∈_ R define the degree-stratum vertex subsets 



<!-- Start of picture text -->
V>t ( G ) :=  {v ∈ V  ( G ) :  dG ( v )  > t}, V = t ( G ) :=  {v ∈ V  ( G ) :  dG ( v ) =  t},<br>V≤t ( G ) :=  {v ∈ V  ( G ) :  dG ( v )  ≤ t},<br><!-- End of picture text -->

and let _I_ ( _G_ ) := _|V_ =0( _G_ ) _|_ denote the number of isolated vertices of _G_ . For _A ⊆ V_ ( _G_ ), write _G − A_ := _G_ [ _V_ ( _G_ ) _\ A_ ] and _NG_ ( _A_ ) := (<sup>⋃︁</sup> _a∈A_<sup>_NG_(</sup><sup>_a_))</sup><sup>_\ A_;foranysubgraph</sup><sup>_C_of</sup><sup>_G_,write</sup><sup>_NG_(</sup><sup>_C_) :=</sup><sup>_NG_(</sup><sup>_V_(</sup><sup>_C_)).</sup> For _E_ 0 _⊆ E_ ( _G_ ), write _G − E_ 0 := ( _V_ ( _G_ ) _, E_ ( _G_ ) _\ E_ 0), and for disjoint subsets _A, B ⊆ V_ ( _G_ ), write _EG_ ( _A, B_ ) := _{{a, b} ∈ E_ ( _G_ ) : _a ∈ A, b ∈ B}_ . Denote by Comp( _F_ ) the set of connected components of a simple graph _F_ , put _c_ ( _F_ ) := _|_ Comp( _F_ ) _|_ , and for a connected simple graph _C_ 0 write _c_ ( _F, C_ 0) := _|{C ∈_ Comp( _F_ ) : _C_<sup>_∼_</sup> = _C_ 0 _}|_ . When _u_ and _v_ lie in the same connected component of _F_ , write dist _F_ ( _u, v_ ) for the minimum number of edges in a path between _u_ and _v_ in _F_ (with dist _F_ ( _u, u_ ) := 0). Write _Kr_ for the edgeless graph on _r ≥_ 0 vertices. For a finite set _A_ , write Sym( _A_ ) for the symmetric group of bijections _A → A_ ; for _σ ∈_ Sym( _A_ ) and _E_<sup>_′_</sup> _⊆_ (︁ _A_ 2 )︁, write _σ_ ( _E′_ ) := _{{σ_ ( _u_ ) _, σ_ ( _v_ ) _}_ : _{u, v} ∈ E′}_ , so Aut( _F_ ) = _{σ ∈_ Sym( _V_ ( _F_ )) : _σ_ ( _E_ ( _F_ )) = _E_ ( _F_ ) _}_ for any simple graph _F_ . Whenever _H_ is a set of maps defined on a domain containing _W_ , write _H|W_ := _{g|W_ : _g ∈H}_ for the set of restrictions to _W_ . For _U ⊆ V_ ( _K_ ), define the pointwise stabilizer Aut _U_ ( _K_ ) := _{ψ ∈_ Aut( _K_ ) : _ψ|U_ = id _U }_ , and for _V_ 0 _⊆ V_ ( _G_ ), define the setwise stabilizer Aut _{V_ 0 _}_ ( _G_ ) := _{σ ∈_ Aut( _G_ ) : _σ_ ( _V_ 0) = _V_ 0 _}_ . 

For simple graphs _K_ and _X_ , define the induced-subgraph count 



<!-- Start of picture text -->
ind( K, X ) := {W ⊆ V  ( X ) :  X [ W ] ∼ =  K} ⃓⃓ ,<br><!-- End of picture text -->

and when _|V_ ( _K_ ) _|_ = _|V_ ( _X_ ) _|_ , define the spanning-subgraph count 



<!-- Start of picture text -->
s ( K, X ) := {E 0 ⊆ E ( X ) : ( V  ( X ) , E 0) ∼ =  K} ⃓⃓ .<br><!-- End of picture text -->

Define the set of induced embeddings of _K_ into _F_ by 

Φind( _K, F_ ) := {︁ _ϕ_ : _V_ ( _K_ ) _↪→ V_ ( _F_ ) : _{u, v} ∈ E_ ( _K_ ) _⇐⇒{ϕ_ ( _u_ ) _, ϕ_ ( _v_ ) _} ∈ E_ ( _F_ ) _∀ u̸_ = _v ∈ V_ ( _K_ )}︁ _._ For _U ⊆ V_ ( _K_ ), the group Aut _U_ ( _K_ ) acts on Φind( _K, F_ ) on the right by composition ( _ϕ, ψ_ ) _↦→ ϕ ◦ ψ_ , with orbit set Φind( _K, F_ ) _/_ Aut _U_ ( _K_ ). For any injection _ϕ_ : _V_ ( _K_ ) _↪→ V_ ( _F_ ) and _U ⊆ V_ ( _K_ ), write _Rϕ_ := _V_ ( _F_ ) _\ ϕ_ ( _V_ ( _K_ )) for the uncovered remainder and define _vF,U_ ( _ϕ_ ) _∈_ Z<sup>2</sup> _≥_<sup>_U_</sup> 0<sup>by</sup> 



<!-- Start of picture text -->
vF,U ( ϕ ) X := {w ∈ Rϕ :  ϕ − 1 ( NF  ( w ))  ∩ U =  X} ( X ⊆ U ) .<br><!-- End of picture text -->

6 

Let _I_ be a finite non-empty index set. For _u ∈_ Z<sup>_I_</sup> _≥_ 0<sup>(writing</sup><sup>_ui_or</sup><sup>_u_(</sup><sup>_i_)forits</sup><sup>_i_-thcoordinate),</sup> set _|u|_ :=<sup>∑︁</sup> _i∈I_<sup>_ui_,</sup><sup>_u_!:=∏︁</sup> _i∈I_<sup>_ui_!,and</sup><sup>_yu_:=∏︁</sup> _i∈I_<sup>_y_</sup> _i_<sup>_ui_</sup> _∈_ C[ _yi_ : _i ∈ I_ ]; for _J ⊆ I_ and _z ∈_ Z<sup>_I_</sup> , write _z|J_ := ( _zi_ ) _i∈J ∈_ Z<sup>_J_</sup> and _yJ_ := ( _yi_ ) _i∈J_ (with the empty monomial on _J_ = _∅_ equal to 1). Write **e** _i ∈_ Z<sup>_I_</sup> _≥_ 0<sup>forthe</sup><sup>_i_-thstandardbasisvectorand</sup><sup>**1**</sup><sup>_,_</sup><sup>**0**</sup><sup>_∈_Z</sup> _≥_<sup>_I_</sup> 0<sup>fortheall-onesandall-zeros</sup> vectors. Two vectors _u, v ∈_ Z<sup>_I_</sup> _≥_ 0<sup>aresaidtohavethe</sup><sup>_samemultiplicitypartition_on</sup><sup>_J⊆I_if</sup> _|{i ∈ J_ : _ui_ = _t}|_ = _|{i ∈ J_ : _vi_ = _t}|_ for every integer _t ≥_ 0 (equivalently, _u|J_ is a permutation of _v|J_ ). When a group Γ0 acts on the left on _I_ , it acts on the left on Z<sup>_I_</sup> via ( _π · z_ ) _i_ := _zπ−_ 1( _i_ ) ( _π ∈_ Γ0 _, i ∈ I_ ). For a polynomial _P_ ( _y_ ) =<sup>∑︁</sup> _u∈_ Z<sup>_I_</sup> _≥_ 0<sup>_cuyu∈_C[</sup><sup>_yi_:</sup><sup>_i∈I_],write[</sup><sup>_yu_]</sup><sup>_P_:=</sup><sup>_cu_,supp(</sup><sup>_P_):=</sup><sup>_{u∈_</sup> Z<sup>_I_</sup> _≥_ 0<sup>:</sup><sup>_cu̸_=0</sup><sup>_}_,and</sup><sup>_∥P∥_1:=∑︁</sup> _u∈_ Z<sup>_I_</sup> _≥_ 0<sup>_|cu|_.When</sup><sup>_P∈_R[</sup><sup>_yi_:</sup><sup>_i∈I_],write</sup><sup>_P_+:=∑︁</sup> _u_ : _cu>_ 0<sup>_cuyu_</sup> and _P_<sup>_−_</sup> :=<sup>∑︁</sup> _u_ : _cu<_ 0<sup>(</sup><sup>_−cu_)</sup><sup>_yu_,so</sup><sup>_P_=</sup><sup>_P_+</sup><sup>_−P −_with</sup><sup>_P_+</sup><sup>_, P −_havingnon-negativecoefficients</sup> and _∥P ∥_ 1 = _P_<sup>+</sup> ( **1** ) + _P_<sup>_−_</sup> ( **1** ). For _w ∈_ Z<sup>_I_</sup> _≥_ 0<sup>,define</sup><sup>_∂w_:=∏︁</sup> _i∈I_<sup>(</sup> _∂y_<sup>_<u>∂</u>_</sup> _i_<sup>)</sup><sup>_wi_andtheHassederivative</sup> _Hw_ ( _P_ ) := _w_ <u>1!</u><sup>_∂wP_; note</sup><sup>_Hw_(</sup><sup>_yu_) = (∏︁</sup> _i∈I_ (︁ _wuii_ )︁) _yu−w_ if _ui ≥ wi_ for all _i ∈ I_ , and _Hw_ ( _yu_ ) = 0 otherwise. For _J ⊆ I_ , define the directional shift operator _DJ_ :=<sup>∑︁</sup> _i∈J ∂y∂ i_<sup>(abbreviating</sup><sup>_D_:=</sup><sup>_DI_).By Taylor’s</sup> formula _P_ ( _y_ + _τ_ **1** ) =<sup>∑︁deg</sup> _k_ =0<sup>_P_</sup> _<u>τk</u>_<sup>_k_</sup> !<sup>_Dk_(</sup><sup>_P_)(</sup><sup>_y_), we say</sup><sup>_P_is</sup><sup>_shift-invariant_on</sup><sup>_I_if</sup><sup>_DI_(</sup><sup>_P_)</sup><sup>_≡_0, or equivalently</sup> _P_ ( _y_ + _τ_ **1** ) = _P_ ( _y_ ) for all _τ ∈_ C. When _I_ = _I_ 1 _⊔ I_ 2 and _z_ 2 _∈_ Z<sup>_I_</sup> _≥_<sup>2</sup> 0<sup>,write[</sup><sup>_y_</sup> _I_<sup>_z_</sup> 2<sup>2]</sup><sup>_P∈_C[</sup><sup>_yi_:</sup><sup>_i∈I_1]for</sup> the polynomial obtained by extracting the coefficient of _yI_<sup>_z_</sup> 2<sup>2.</sup> 

Finally, for a finite set _A_ , let C( _A_ ) denote the set of isomorphism classes _T_ = [( _C, λ_ )] of pairs ( _C, λ_ ) consisting of a finite connected simple graph _C_ ( _|V_ ( _C_ ) _| ≥_ 1) and a vertex labeling _λ_ : _V_ ( _C_ ) _→_ 2<sup>_A_</sup> , where ( _C, λ_ ) =<sup>_∼_</sup> ( _C_<sup>_′_</sup> _, λ_<sup>_′_</sup> ) if there exists a graph isomorphism _ψ_ : _C −→∼ C_<sup>_′_</sup> satisfying _λ_<sup>_′_</sup> _◦ ψ_ = _λ_ . For a finite connected simple graph _C_ 0, set C _C_ 0( _A_ ) := _{_ [( _C, λ_ )] _∈_ C( _A_ ) : _C_<sup>_∼_</sup> = _C_ 0 _}_ (a finite set of size at most (2<sup>_|A|_</sup> )<sup>_|V_(</sup><sup>_C_0)</sup><sup>_|_</sup> ), write C _≥_ 2( _A_ ) := _{_ [( _C, λ_ )] _∈_ C( _A_ ) : _|E_ ( _C_ ) _| ≥_ 1 _}_ , and for an integer _N ≥_ 0 set C _≥_ 2 _,≤N_ ( _A_ ) := _{_ [( _C, λ_ )] _∈_ C _≥_ 2( _A_ ) : _|V_ ( _C_ ) _| ≤ N }_ (also finite). The group Sym( _A_ ) acts on the left on C( _A_ ) (preserving each C _C_ 0( _A_ ) and C _≥_ 2 _,≤N_ ( _A_ )) by _π ·_ [( _C, λ_ )] := [( _C, π ◦ λ_ )]. Given a finite simple graph _F_ and _λ_ : _V_ ( _F_ ) _→_ 2<sup>_A_</sup> , define the finitely supported component-multiplicity vector _µ_ ( _F, λ_ ) _∈_ Z<sup>C</sup> _≥_<sup>(</sup> 0<sup>_A_)</sup> by 



<!-- Start of picture text -->
µ ( F, λ ) T := {C ∈ Comp( F ) : [( C, λ|V  ( C ))] =  T } ( T ∈ C( A )) ,<br><!-- End of picture text -->

and for each connected simple graph _C_ 0 write _DC_ 0 :=<sup>∑︁</sup> _T ∈_ C _C_ 0 ( _A_ ) _∂x∂T_<sup>.</sup> 

### **2.2 Kelly’s Lemma, Lovász–Müller Counting, and Isolate-Free Reduction** 

We begin by recording Kelly’s subgraph-counting identity, connectedness recognition, and vertexreconstructibility of disconnected graphs on at least three vertices. 

- **Proposition 2.1** (Kelly [11]) **.** _Let X and Y be simple graphs on n ≥_ 3 _vertices with D_ ( _X_ ) = _D_ ( _Y_ ) _._ 

- _(1) For every simple graph K with |V_ ( _K_ ) _| < n, we have_ ind( _K, X_ ) = ind( _K, Y_ ) _. In particular, |E_ ( _X_ ) _|_ = _|E_ ( _Y_ ) _|, the deleted-vertex degree dX_ ( _v_ ) = _|E_ ( _X_ ) _| −|E_ ( _X − v_ ) _| is determined on each card_ [ _X − v_ ] _, and |V_ = _d_ ( _X_ ) _|_ = _|V_ = _d_ ( _Y_ ) _| for every integer d ≥_ 0 _._ 

- _(2) X is connected if and only if D_ ( _X_ ) _contains at least two connected cards; hence X is connected if and only if Y is connected._ 

- _(3) If X is disconnected, then X_<sup>_∼_</sup> = _Y ._ 

7 

_Proof._ (1) For any simple graph _K_ with _k_ := _|V_ ( _K_ ) _| < n_ and _Z ∈{X, Y }_ , each _k_ -element subset _W ⊆ V_ ( _Z_ ) with _Z_ [ _W_ ] =<sup>_∼_</sup> _K_ is contained in _V_ ( _Z_ ) _\ {v}_ for precisely the _n − k ≥_ 1 vertices _v ∈ V_ ( _Z_ ) _\ W_ . Summing over _v ∈ V_ ( _Z_ ) gives 



<!-- Start of picture text -->
1<br>ind( K, Z ) = ∑︂ ind( K, Z − v ) ,<br>n − k<br>v∈V  ( Z )<br><!-- End of picture text -->

so _D_ ( _X_ ) = _D_ ( _Y_ ) implies ind( _K, X_ ) = ind( _K, Y_ ). Taking _K_ = _K_ 2 ( _k_ = 2 _< n_ ) yields _|E_ ( _X_ ) _|_ = _|E_ ( _Y_ ) _|_ =: _m_<sup>_′_</sup> . For every _v ∈ V_ ( _X_ ), _|E_ ( _X − v_ ) _|_ = _m_<sup>_′_</sup> _− dX_ ( _v_ ), so the multiset of vertex degrees of _X_ coincides with that of _Y_ . 

(2) If _X_ is connected, pick _u, v ∈ V_ ( _X_ ) maximizing dist _X_ ( _u, v_ ); since _n ≥_ 3, dist _X_ ( _u, v_ ) _≥_ 1 and _u̸_ = _v_ . For any _w ∈ V_ ( _X_ ) _\ {u}_ , a shortest path _P_ from _v_ to _w_ in _X_ cannot pass through _u_ , or else dist _X_ ( _v, w_ ) = dist _X_ ( _v, u_ ) + dist _X_ ( _u, w_ ) _>_ dist _X_ ( _v, u_ ), contradicting maximality. Thus _X − u_ is connected, and symmetrically _X − v_ is connected, yielding at least two connected cards in _D_ ( _X_ ). Conversely, suppose _X_ is disconnected with components _C_ 1 _, . . . , Cr_ ( _r ≥_ 2). If _r ≥_ 3, or if _r_ = 2 and _|V_ ( _C_ 1) _|, |V_ ( _C_ 2) _| ≥_ 2, then _X − v_ has at least two non-empty components for every _v ∈ V_ ( _X_ ) (zero connected cards). If _r_ = 2 and _C_ 1 = _{w}_ has size 1, then _|V_ ( _C_ 2) _|_ = _n −_ 1 _≥_ 2, so for every _v ∈ V_ ( _C_ 2) the card _X − v_ separates _w_ from _V_ ( _C_ 2) _\ {v}̸_ = _∅_ , leaving _X − w_ = _C_ 2 as the unique connected card in _D_ ( _X_ ). 

(3) Suppose _X_ is disconnected; by (2), _Y_ is also disconnected, so every component of _X_ or _Y_ has at most _n −_ 1 vertices. For any connected simple graph _C_ with 1 _≤|V_ ( _C_ ) _| ≤ n −_ 1 and _Z ∈{X, Y }_ , every connected induced subgraph of _Z_ isomorphic to _C_ lies inside a single component _C_<sup>_′_</sup> _∈_ Comp( _Z_ ); if _|V_ ( _C_<sup>_′_</sup> ) _| < |V_ ( _C_ ) _|_ then ind( _C, C_<sup>_′_</sup> ) = 0, and if _|V_ ( _C_<sup>_′_</sup> ) _|_ = _|V_ ( _C_ ) _|_ then ind( _C, C_<sup>_′_</sup> ) = **1** _{C_<sup>_′∼_</sup> = _C}_ . Hence 



<!-- Start of picture text -->
ind( C, Z ) = c ( Z, C ) + ∑︂ c ( Z, C ′ ) ind( C, C ′ ) .<br>[ C ′ ] connected<br>|V  ( C ) |<|V  ( C ′ ) |≤n− 1<br><!-- End of picture text -->

Since ind( _C, X_ ) = ind( _C, Y_ ) by (1), downward induction on _|V_ ( _C_ ) _|_ = _n −_ 1 _, n −_ 2 _, . . . ,_ 1 yields _c_ ( _X, C_ ) = _c_ ( _Y, C_ ) for every connected graph _C_ , whence _X_<sup>_∼_</sup> = _Y_ . 

Next we establish Edge-Kelly subgraph counting, the Lovász–Müller parity lower bound and spanning-tree inequality, Müller’s _n_ log2 _n_ bound, and an elementary degree-truncation estimate for rooted spanning trees. 

**Lemma 2.2.** _Let G be a simple graph on n vertices with m_ = _|E_ ( _G_ ) _| ≥_ 1 _edges._ 

- _(1)_ (Edge-Kelly and Möbius parity lower bound.) _Suppose H is a simple graph with |V_ ( _H_ ) _|_ = _n, DE_ ( _G_ ) = _DE_ ( _H_ ) _, and G̸_<sup>_∼_</sup> = _H. Then |E_ ( _H_ ) _|_ = _m, s_ ( _K, G_ ) = _s_ ( _K, H_ ) _for every n-vertex simple graph K with |E_ ( _K_ ) _| < m, and for every subset E_ 0 _⊆ E_ ( _G_ ) _, the set_ Σ _G_ ( _E_ 0) := _{σ ∈_ Sym( _V_ ( _G_ )) : _E_ 0 _⊆ σ_<sup>_−_1</sup> ( _E_ ( _G_ )) _} satisfies_ 



<!-- Start of picture text -->
Σ G ( E 0) ≥ 2 |E ( G ) \E 0 |− 1 |  Aut( G ) |.<br><!-- End of picture text -->

   - _In particular, taking E_ 0 = _∅ gives_ 2<sup>_m−_1</sup> _|_ Aut( _G_ ) _| ≤ n_ ! _; if n ≥_ 4 _, then n_ ! _<_<sup><u>1</u></sup> 2<sup>_nnandhence_</sup> _m < n_ log2 _n._ 

- _(2)_ (Spanning-tree degree-product bound.) _Suppose G is connected on n ≥_ 3 _vertices with average degree d_<sup>¯</sup> := 2 _m/n, and let T_ 0 _⊆ G be a spanning tree rooted at r_ 0 _∈ V_ ( _G_ ) _with child counts c_ ( _u_ ) _(u ∈ V_ ( _G_ ) _). Then_ 



<!-- Start of picture text -->
Σ G ( E ( T 0)) ≤ n · max ∏︂ (︁ dG ( τ ( u )))︁ c ( u ) .<br>τ ∈ Sym( V  ( G ))<br>u∈V  ( G )<br>c ( u ) ≤dG ( τ ( u )) ∀u<br><!-- End of picture text -->

8 

_Consequently, if G is not edge-reconstructible, there exists τ ∈_ Sym( _V_ ( _G_ )) _with c_ ( _u_ ) _≤ dG_ ( _τ_ ( _u_ )) _for all u ∈ V_ ( _G_ ) _such that_ 



<!-- Start of picture text -->
m − n  + log2  |  Aut( G ) | ≤ log2  n  + ∑︂ log2(︁( dG ( τ ( u ))) c ( u ))︁ ,<br>u∈V  ( G )<br><!-- End of picture text -->

_and in particular d_<sup>¯</sup> _≤_ 2 + 2 log2 ∆( _G_ ) +<sup>2 lo</sup> _n_<sup><u>g2</u></sup><sup>_n_</sup> _._ 

- _(3)_ (Degree-truncated child sum.) _Let G be a simple graph on n ≥_ 2 _vertices with m_ = _|E_ ( _G_ ) _|, let T_ 0 _⊆ G be a rooted spanning tree with child counts c_ ( _u_ ) _(u ∈ V_ ( _G_ ) _), let D_ 1 _≥_ 1 _and D_ 2 _≥ e be real numbers, and let U_<sup>_′_</sup> _⊆{u ∈ V_ ( _G_ ) : _c_ ( _u_ ) _≤ D_ 1 _} be any subset. Then for every τ ∈_ Sym( _V_ ( _G_ )) _,_ 



<!-- Start of picture text -->
∑︂ c ( u ) log2  dG ( τ ( u )) ≤ ⎛ c ( u )⎞ .<br>D 2<br>u∈U ′ ⎝ u ∑︂ ∈U ′ ⎠ log2  D 2 + D 1  · 2 m  log2 D 2<br><!-- End of picture text -->

_Proof._ (1) Relabeling _V_ ( _H_ ) if necessary, assume _V_ ( _H_ ) = _V_ ( _G_ ) =: _V_ ; clearly _|E_ ( _H_ ) _|_ = _|DE_ ( _H_ ) _|_ = _|DE_ ( _G_ ) _|_ = _m_ . For any _n_ -vertex simple graph _K_ with _|E_ ( _K_ ) _| < m_ and _Z ∈{G, H}_ , each edge subset _E_ 1 _⊆ E_ ( _Z_ ) with ( _V, E_ 1)<sup>_∼_</sup> = _K_ satisfies _E_ 1 _⊆ E_ ( _Z − e_ ) for precisely the _m −|E_ ( _K_ ) _| ≥_ 1 edges _e ∈ E_ ( _Z_ ) _\ E_ 1, so 



<!-- Start of picture text -->
1<br>s ( K, Z ) = ∑︂ s ( K, Z − e ) ,<br>m −|E ( K ) |<br>e∈E ( Z )<br><!-- End of picture text -->

giving _s_ ( _K, G_ ) = _s_ ( _K, H_ ). For any _T_<sup>_′_</sup> _⊆ E_ ( _G_ ), put _KT ′_ := ( _V, T_<sup>_′_</sup> ) and _α_ ( _T_<sup>_′_</sup> _, Z_ ) := _|{σ ∈_ 2<sup>)</sup> Sym( _V_ ) : _T_<sup>_′_</sup> _⊆ σ_<sup>_−_1</sup> ( _E_ ( _Z_ )) _}|_ . Double-counting pairs ( _E_ 1 _, σ_ ) _∈_ (︁(<sup>_V_</sup> )︁ _×_ Sym( _V_ ) with ( _V, E_ 1) _∼_ = _|T_<sup>_′_</sup> _| KT ′_ and _E_ 1 _⊆ σ_<sup>_−_1</sup> ( _E_ ( _Z_ ))—there are _n_ ! _/|_ Aut( _KT ′_ ) _|_ subgraphs ( _V, E_ 1)<sup>_∼_</sup> = _KT ′_ , each satisfied by _α_ ( _T_<sup>_′_</sup> _, Z_ ) permutations _σ_ , while each of the _n_ ! permutations _σ_ contains _s_ ( _KT ′, Z_ ) copies— gives _α_ ( _T_<sup>_′_</sup> _, Z_ ) = _|_ Aut( _KT ′_ ) _| s_ ( _KT ′, Z_ ). Hence _α_ ( _T_<sup>_′_</sup> _, G_ ) = _α_ ( _T_<sup>_′_</sup> _, H_ ) for all _T_<sup>_′_</sup> ⊊ _E_ ( _G_ ), whereas _α_ ( _E_ ( _G_ ) _, G_ ) = _|_ Aut( _G_ ) _|_ and _α_ ( _E_ ( _G_ ) _, H_ ) = 0 (since _|E_ ( _H_ ) _|_ = _m_ and _G̸_<sup>_∼_</sup> = _H_ ). 

For _S ⊆ E_ ( _G_ ) and _Z ∈{G, H}_ , set _aZ_ ( _S_ ) := _|{σ ∈_ Sym( _V_ ) : _E_ ( _G_ ) _∩ σ_<sup>_−_1</sup> ( _E_ ( _Z_ )) = _S}|_ . Because _α_ ( _T_<sup>_′_</sup> _, Z_ ) =<sup>∑︁</sup> _T_<sup>_′_</sup> _⊆S⊆E_ ( _G_ )<sup>_aZ_(</sup><sup>_S_),Möbiusinversionon2</sup><sup>_E_(</sup><sup>_G_)gives,forevery</sup><sup>_S⊆E_(</sup><sup>_G_),</sup> 



<!-- Start of picture text -->
aG ( S )  − aH ( S ) = ∑︂ ( − 1) |T ′|−|S| (︁ α ( T ′ , G )  − α ( T ′ , H ))︁<br>S⊆T ′ ⊆E ( G )<br>= ( − 1) m−|S| (︁ α ( E ( G ) , G )  − α ( E ( G ) , H ))︁ = ( − 1) m−|S||  Aut( G ) |,<br><!-- End of picture text -->

since<sup>∑︁</sup> _S⊆F ⊆T_<sup>_′_(</sup><sup>_−_1)</sup><sup>_|F|−|S|_=(1</sup><sup>_−_1)</sup><sup>_|T ′|−|S|_=</sup><sup>**1**</sup><sup>_{T ′_=</sup><sup>_S}_.As</sup><sup>_aH_(</sup><sup>_S_)</sup><sup>_≥_0,every</sup><sup>_S⊆E_(</sup><sup>_G_)with</sup> _m −|S|_ even satisfies _aG_ ( _S_ ) _≥|_ Aut( _G_ ) _|_ . For any _E_ 0 _⊆ E_ ( _G_ ), Σ _G_ ( _E_ 0) =<sup>⨆︁</sup> _E_ 0 _⊆S⊆E_ ( _G_ )<sup>_{σ∈_Sym(</sup><sup>_V_) :</sup> _E_ ( _G_ ) _∩ σ_<sup>_−_1</sup> ( _E_ ( _G_ )) = _S}_ contains at least 2<sup>_|E_(</sup><sup>_G_)</sup><sup>_\E_0</sup><sup>_|−_1</sup> subsets _S_ with _m −|S|_ even (1 _≥_ 2<sup>_−_1</sup> if _E_ 0 = _E_ ( _G_ ), and<sup><u>1</u></sup> 2<sup>_·_2</sup><sup>_|E_(</sup><sup>_G_)</sup><sup>_\E_0</sup><sup>_|_if</sup><sup>_E_0⊊</sup><sup>_E_(</sup><sup>_G_)),proving</sup><sup>_|_Σ</sup><sup>_G_(</sup><sup>_E_0)</sup><sup>_| ≥_2</sup><sup>_|E_(</sup><sup>_G_)</sup><sup>_\E_0</sup><sup>_|−_1</sup><sup>_|_Aut(</sup><sup>_G_)</sup><sup>_|_.At</sup><sup>_E_0=</sup><sup>_∅_,</sup> this gives 2<sup>_m−_1</sup> _|_ Aut( _G_ ) _| ≤|_ Sym( _V_ ) _|_ = _n_ !. For _n ≥_ 4, induction on _n_ shows _n_ ! _<_<sup><u>1</u></sup> 2<sup>_nn_(at</sup><sup>_n_=4,</sup> 24 _<_ 128; for _n ≥_ 4, ( _n_ + 1)! _<_<sup><u>1</u></sup> 2<sup>(</sup><sup>_n_+ 1)</sup><sup>_nn<_</sup><sup><u>1</u></sup> 2<sup>(</sup><sup>_n_+ 1)</sup><sup>_n_+1),so2</sup><sup>_m≤_2</sup><sup>_n_!</sup><sup>_< nn_and</sup><sup>_m < n_log2</sup><sup>_n_.</sup> 

(2) Note id _V_ ( _G_ ) _∈_ Σ _G_ ( _E_ ( _T_ 0)), and let _Lt_ := _{v ∈ V_ ( _G_ ) : dist _T_ 0( _r_ 0 _, v_ ) = _t}_ (0 _≤ t ≤ h_ , with _h ≥_ 1 as _n ≥_ 3 and _L_ 0 = _{r_ 0 _}_ ). For every _τ ∈_ Σ _G_ ( _E_ ( _T_ 0)) and _u ∈ V_ ( _G_ ), the _c_ ( _u_ ) children of _u_ in _T_ 0 map injectively into _NG_ ( _τ_ ( _u_ )), so _c_ ( _u_ ) _≤ dG_ ( _τ_ ( _u_ )) and ( _dG_ ( _τ_ ( _u_ ))) _c_ ( _u_ ) _≥_ 1. For each 1 _≤ t ≤ h_ , any fixed restriction _τ |L_ 0 _∪···∪Lt−_ 1 has at most<sup>∏︁</sup> _u∈Lt−_ 1<sup>(</sup><sup>_dG_(</sup><sup>_τ_(</sup><sup>_u_)))</sup> _c_ ( _u_ )<sup>extensionsto</sup><sup>_Lt_.Backward</sup> induction from _t_ = _h_ down to _t_ = 1 (using ( _d_ )0 = 1 on _Lh_ ) yields 



<!-- Start of picture text -->
1<br>∑︂ ∏︂ ≤ ∑︂ 1 = n,<br>(︁ dG ( τ ( u )))<br>τ ∈ Σ G ( E ( T 0)) u∈V  ( G ) c ( u ) τ ( r 0) ∈V  ( G )<br><!-- End of picture text -->

9 

giving _|_ Σ _G_ ( _E_ ( _T_ 0)) _| ≤ n ·_ max _τ ∈_ Σ _G_ ( _E_ ( _T_ 0)) ∏︁ _u∈V_ ( _G_ )<sup>(</sup><sup>_dG_(</sup><sup>_τ_(</sup><sup>_u_)))</sup> _c_ ( _u_ )<sup>.If</sup><sup>_G_isnotedge-reconstructible,</sup> combining this upper bound with Part (1) at _E_ 0 = _E_ ( _T_ 0) (where _|E_ ( _G_ ) _\ E_ ( _T_ 0) _| −_ 1 = _m − n_ ) and taking log2 yields the displayed inequality. Since _G_ is connected on _n ≥_ 3 vertices, ∆( _G_ ) _≥_ 2 and<sup>∑︁</sup> _u∈V_ ( _G_ )<sup>_c_(</sup><sup>_u_)=</sup><sup>_n −_1,so∑︁</sup> _u_<sup>log</sup> 2<sup>((</sup><sup>_dG_(</sup><sup>_τ_(</sup><sup>_u_)))</sup> _c_ ( _u_ )<sup>)</sup><sup>_≤_(</sup><sup>_n −_1) log</sup> 2<sup>∆(</sup><sup>_G_)</sup><sup>_<n_log</sup> 2<sup>∆(</sup><sup>_G_),giving</sup> _m − n <_ log2 _n_ + _n_ log2 ∆( _G_ ) and hence _d_<sup>¯</sup> _≤_ 2 + 2 log2 ∆( _G_ ) +<sup>2 lo</sup> _n_<sup><u>g2</u></sup><sup>_n_</sup> . (3) Because _T_ 0 is a spanning tree on _n ≥_ 2 vertices, every _w ∈ V_ ( _G_ ) satisfies _dG_ ( _w_ ) _≥_ 1, so log2 _dG_ ( _τ_ ( _u_ )) _≥_ 0. Terms in _U_<sup>_′_</sup> with _dG_ ( _τ_ ( _u_ )) _≤ D_ 2 contribute at most (<sup>∑︁</sup> _u∈U_<sup>_′ c_(</sup><sup>_u_)) log</sup> 2<sup>_D_2.On</sup> [ _e, ∞_ ), _dxd_<sup>(log</sup> _x_<sup><u>2</u></sup><sup>_x_</sup> ) =<sup><u>1</u></sup> _x_<sup>_−_</sup><sup><u>2ln</u></sup> ln 2<sup>_<u>x</u>≤_0,so</sup><sup>_x↦→_log</sup> _x_<sup><u>2</u></sup><sup>_x_</sup> is non-increasing on [ _e, ∞_ ). Since _τ_ is bijective and _c_ ( _u_ ) _≤ D_ 1 on _U_<sup>_′_</sup> , terms in _U_<sup>_′_</sup> with _dG_ ( _τ_ ( _u_ )) _> D_ 2 contribute at most 



<!-- Start of picture text -->
D 1 ∑︂ dG ( w ) log2 dG ( w ) ≤ D 1  · log2 D 2 ∑︂ dG ( w ) = D 1  · 2 m  log2 D 2 .<br>dG ( w ) D 2 D 2<br>w : dG ( w ) >D 2 w∈V  ( G )<br><!-- End of picture text -->

We now prove from Proposition 2.1 and Lemma 2.2 alone that edge-hypomorphic graphs with _m ≥_ 4 edges share the same degree sequence and, after deleting isolated vertices, share the same vertex-deck and reduce to connected graphs. 

**Lemma 2.3** (cf. Greenwell–Hemminger [8] and Greenwell [7]) **.** _Let G be a simple graph on n vertices with m_ = _|E_ ( _G_ ) _| ≥_ 4 _edges, and let G_<sup>_′_</sup> := _G − V_ =0( _G_ ) _be obtained by deleting its I_ ( _G_ ) _isolated vertices, with n_<sup>_′_</sup> := _|V_ ( _G_<sup>_′_</sup> ) _|_ = _n − I_ ( _G_ ) _and d_<sup>¯</sup><sup>_′_</sup> := 2 _m/n_<sup>_′_</sup> _≥ d_<sup>¯</sup> := 2 _m/n. If H is any simple graph with |V_ ( _H_ ) _|_ = _n and DE_ ( _G_ ) = _DE_ ( _H_ ) _(with H_<sup>_′_</sup> := _H − V_ =0( _H_ ) _), then |V_ = _d_ ( _G_ ) _|_ = _|V_ = _d_ ( _H_ ) _| for all d ≥_ 0 _(in particular I_ ( _G_ ) = _I_ ( _H_ ) _), DE_ ( _G_<sup>_′_</sup> ) = _DE_ ( _H_<sup>_′_</sup> ) _, and D_ ( _G_<sup>_′_</sup> ) = _D_ ( _H_<sup>_′_</sup> ) _. Consequently, if G is not edge-reconstructible, then G_<sup>_′_</sup> _is connected with n_<sup>_′_</sup> _≥_ 4 _and is neither edge-reconstructible nor vertex-reconstructible, and_ ∆( _G_ ) _≥_ 2 _d_ ¯<sup>_′_</sup> _/_ 2 _−_ 1 _−_<sup>log</sup> _n_ <u>2</u><sup>_<u>′</u>n′_</sup> _(in particular, if d_<sup>¯</sup> _≥_ 10 _, then_ ∆( _G_ ) _>_ 2<sup>_d/_¯2</sup><sup>_−_2</sup> _)._ 

_Proof._ If _G_ =<sup>_∼_</sup> _H_ , then _|V_ = _d_ ( _G_ ) _|_ = _|V_ = _d_ ( _H_ ) _|_ , _G_<sup>_′∼_</sup> = _H_<sup>_′_</sup> , _DE_ ( _G_<sup>_′_</sup> ) = _DE_ ( _H_<sup>_′_</sup> ), and _D_ ( _G_<sup>_′_</sup> ) = _D_ ( _H_<sup>_′_</sup> ) hold immediately. Assume _G̸_<sup>_∼_</sup> = _H_ . By Lemma 2.2(1), _|E_ ( _H_ ) _|_ = _m ≥_ 4 and _s_ ( _K, G_ ) = _s_ ( _K, H_ ) for every _n_ -vertex simple graph _K_ with _|E_ ( _K_ ) _| < m_ . 

We first rule out ∆( _G_ ) = _m_ and ∆( _H_ ) = _m_ . Any _n_ -vertex simple graph _Z_ with _|E_ ( _Z_ ) _|_ = _m_ has ∆( _Z_ ) _≤_ min( _n −_ 1 _, m_ ), with ∆( _Z_ ) = _m_ if and only if _n ≥ m_ + 1 and _Z_<sup>_∼_</sup> = _K_ 1 _,m ⊔_ ( _n − m −_ 1) _K_ 1. If _G_<sup>_∼_</sup> = _K_ 1 _,m ⊔_ ( _n − m −_ 1) _K_ 1, then every card of _DE_ ( _G_ ) = _DE_ ( _H_ ) is isomorphic to _K_ 1 _,m−_ 1 _⊔_ ( _n − m_ ) _K_ 1. Pick any _e_<sup>_′_</sup> _∈ E_ ( _H_ ); then _H −e_<sup>_′∼_</sup> = _K_ 1 _,m−_ 1 _⊔_ ( _n−m_ ) _K_ 1 has a unique vertex _x_ of degree _m−_ 1 _≥_ 3 (as _m ≥_ 4), _m −_ 1 degree-1 neighbors of _x_ , and _n − m_ isolated vertices. If _x ∈/ e_<sup>_′_</sup> , then deleting one of the _m −_ 1 edges incident to _x_ in _H_ leaves _x_ of degree _m −_ 2 while all other vertices have degree at most 2 _< m −_ 1 in _H_ , contradicting _H − e_<sup>_′′_</sup> =<sup>_∼_</sup> _K_ 1 _,m−_ 1 _⊔_ ( _n − m_ ) _K_ 1. Hence _x ∈ e_<sup>_′_</sup> , and since _H_ is simple, the other endpoint of _e_<sup>_′_</sup> must be an isolated vertex of _H − e_<sup>_′_</sup> , forcing _H_<sup>_∼_</sup> = _K_ 1 _,m ⊔_ ( _n − m −_ 1) _K_ 1<sup>_∼_</sup> = _G_ , a contradiction. By symmetry, ∆( _G_ ) _≤ R_ and ∆( _H_ ) _≤ R_ , where _R_ := min( _n −_ 1 _, m −_ 1) _≥_ 1. For _r_ = 1,<sup>∑︁</sup> _v∈V_ ( _G_ ) (︁ _dG_ 1( _v_ ))︁ = 2 _m_ = ∑︁ _v∈V_ ( _H_ ) (︁ _dH_ 1( _v_ ))︁. For each _r ∈{_ 2 _, . . . , R}_ , we have _r_ + 1 _≤ n_ and _r < m_ , so _Fr_ := _K_ 1 _,r ⊔_ ( _n − r −_ 1) _K_ 1 is an _n_ -vertex simple graph with _r_ edges; because _r ≥_ 2, a spanning copy of _Fr_ in _Z ∈{G, H}_ has a unique vertex of degree _r_ and thus corresponds bijectively to a vertex _v ∈ V_ ( _Z_ ) and an _r_ -subset of _NZ_ ( _v_ ), giving<sup>∑︁</sup> _v∈V_ ( _G_ ) (︁ _dGr_ ( _v_ ))︁ = _s_ ( _Fr, G_ ) = _s_ ( _Fr, H_ ) = ∑︁ _v∈V_ ( _H_ ) (︁ _dHr_ ( _v_ ))︁. Rewriting ∑︁ _v∈V_ ( _Z_ ) (︁ _dZr_ ( _v_ ))︁ = ∑︁ _dR_ = _r_ (︁ _dr_ )︁ _|V_ = _d_ ( _Z_ ) _|_ and inducting downward on _r_ = _R, R −_ 1 _, . . . ,_ 1 yields _|V_ = _d_ ( _G_ ) _|_ = _|V_ = _d_ ( _H_ ) _|_ for all _d ≥_ 1, and subtracting from _n_ gives _I_ ( _G_ ) = _I_ ( _H_ ). For every _e ∈ E_ ( _G_ ) = _E_ ( _G_<sup>_′_</sup> ), the card _G−e_ has at least _I_ ( _G_ ) isolated vertices, all interchangeable under Aut( _G − e_ ), and deleting any _I_ ( _G_ ) isolated vertices from _G − e_ produces a graph isomorphic to _G_<sup>_′_</sup> _− e_ (and identically in _H_ ). Hence _DE_ ( _G_<sup>_′_</sup> ) = _DE_ ( _H_<sup>_′_</sup> ), with _|V_ ( _G_<sup>_′_</sup> ) _|_ = _|V_ ( _H_<sup>_′_</sup> ) _|_ = _n_<sup>_′_</sup> , _δ_ ( _G_<sup>_′_</sup> ) _≥_ 1, _δ_ ( _H_<sup>_′_</sup> ) _≥_ 1, and _|E_ ( _G_<sup>_′_</sup> ) _|_ = _|E_ ( _H_<sup>_′_</sup> ) _|_ = _m ≥_ 4 (forcing (︁ _n_ 2 _′_ )︁ _≥_ 4, so _n′ ≥_ 4), while _G̸ ∼_ = _H_ and _I_ ( _G_ ) = _I_ ( _H_ ) force _G_<sup>_′̸_</sup> =<sup>_∼_</sup> _H_<sup>_′_</sup> . 

10 

To show _D_ ( _G_<sup>_′_</sup> ) = _D_ ( _H_<sup>_′_</sup> ), let _J_ be any ( _n_<sup>_′_</sup> _−_ 1)-vertex simple graph and put _i_ ( _J_ ) := _I_ ( _J_ ) _≥_ 0. For _Z_<sup>_′_</sup> _∈{G_<sup>_′_</sup> _, H_<sup>_′_</sup> _}_ , consider the set _P_ of pairs ( _v, E_ 0) with _v ∈ V_ ( _Z_<sup>_′_</sup> ) and _E_ 0 _⊆ E_ ( _Z_<sup>_′_</sup> _− v_ ) such that ( _V_ ( _Z_<sup>_′_</sup> ) _\ {v}, E_ 0)<sup>_∼_</sup> = _J_ . Grouping by _v_ gives _|P|_ =<sup>∑︁</sup> _v∈V_ ( _Z_<sup>_′_</sup> )<sup>_s_(</sup><sup>_J, Z′ −v_),whichequals</sup> ∑︁[ _J_<sup>_′_</sup> ]: _|V_ ( _J_<sup>_′_</sup> ) _|_ = _n_<sup>_′_</sup> _−_ 1<sup>ind(</sup><sup>_J′, Z′_)</sup><sup>_s_(</sup><sup>_J, J′_).Grouping by</sup><sup>_E_0</sup><sup>_⊆E_(</sup><sup>_Z′_), (</sup><sup>_V_(</sup><sup>_Z′_)</sup><sup>_, E_0)</sup><sup>_∼_=</sup><sup>_J ⊔K_1holds whenever</sup> ( _v, E_ 0) _∈P_ , and each spanning subgraph ( _V_ ( _Z_<sup>_′_</sup> ) _, E_ 0)<sup>_∼_</sup> = _J ⊔ K_ 1 has exactly _i_ ( _J_ ) + 1 isolated vertices _v_ , every one of which satisfies _E_ 0 _⊆ E_ ( _Z_<sup>_′_</sup> _− v_ ) and ( _V_ ( _Z_<sup>_′_</sup> ) _\ {v}, E_ 0)<sup>_∼_</sup> = _J_ . Thus 



<!-- Start of picture text -->
(︁ i ( J ) + 1)︁ s ( J ⊔ K 1 , Z′ ) = ∑︂ ind( J ′ , Z ′ )  s ( J, J ′ ) .<br>[ J ′ ]: |V  ( J ′ ) | = n ′ − 1<br><!-- End of picture text -->

Because _δ_ ( _G_<sup>_′_</sup> ) _≥_ 1 and _δ_ ( _H_<sup>_′_</sup> ) _≥_ 1, every vertex-deleted card of _G_<sup>_′_</sup> or _H_<sup>_′_</sup> has at most _m −_ 1 edges, so ind( _J_<sup>_′_</sup> _, G_<sup>_′_</sup> ) = ind( _J_<sup>_′_</sup> _, H_<sup>_′_</sup> ) = 0 whenever _|E_ ( _J_<sup>_′_</sup> ) _| ≥ m_ . For _|E_ ( _J_ ) _|_ = _m −_ 1 _, m −_ 2 _, . . . ,_ 0, we have _|E_ ( _J ⊔ K_ 1) _|_ = _|E_ ( _J_ ) _| < m_ , so _s_ ( _J ⊔ K_ 1 _, G_<sup>_′_</sup> ) = _s_ ( _J ⊔ K_ 1 _, H_<sup>_′_</sup> ) by Lemma 2.2(1); since _s_ ( _J, J_<sup>_′_</sup> ) = 0 for _|E_ ( _J_<sup>_′_</sup> ) _| < |E_ ( _J_ ) _|_ and _s_ ( _J, J_<sup>_′_</sup> ) = **1** _{_ [ _J_<sup>_′_</sup> ] = [ _J_ ] _}_ for _|E_ ( _J_<sup>_′_</sup> ) _|_ = _|E_ ( _J_ ) _|_ , downward induction on _|E_ ( _J_ ) _|_ yields ind( _J, G_<sup>_′_</sup> ) = ind( _J, H_<sup>_′_</sup> ) for all ( _n_<sup>_′_</sup> _−_ 1)-vertex graphs _J_ , i.e., _D_ ( _G_<sup>_′_</sup> ) = _D_ ( _H_<sup>_′_</sup> ). Since _G_<sup>_′̸∼_</sup> = _H_<sup>_′_</sup> on _n_<sup>_′_</sup> _≥_ 4 vertices satisfy _DE_ ( _G_<sup>_′_</sup> ) = _DE_ ( _H_<sup>_′_</sup> ) and _D_ ( _G_<sup>_′_</sup> ) = _D_ ( _H_<sup>_′_</sup> ), _G_<sup>_′_</sup> is neither edgereconstructible nor vertex-reconstructible, and Proposition 2.1(3) forces _G_<sup>_′_</sup> to be connected. Applying Lemma 2.2(2) to _G_<sup>_′_</sup> gives _d_<sup>¯</sup><sup>_′_</sup> _≤_ 2 + 2 log2 ∆( _G_<sup>_′_</sup> ) +<sup>2 lo</sup> _n_<sup><u>g</u></sup><sup>_<u>′</u>_</sup><sup><u>2</u></sup><sup>_n′_</sup> , i.e., ∆( _G_ ) = ∆( _G_<sup>_′_</sup> ) _≥_ 2 _d_ ¯<sup>_′_</sup> _/_ 2 _−_ 1 _−_<sup>log</sup> _n_ <u>2</u><sup>_<u>′</u>n′_</sup> . Finally, if _d_<sup>¯</sup> _≥_ 10, then<sup>log</sup> _n_<sup><u>2</u></sup><sup>_<u>′</u>n′_</sup> _≤_<sup>log</sup> 4<sup><u>2</u>4</sup> =<sup><u>1</u></sup> 2<sup>_<_1(as</sup><sup>_x ↦→_(log2</sup><sup>_x_)</sup><sup>_/x_decreaseson[</sup><sup>_e, ∞_)and</sup><sup>_n′≥_4)</sup> and _d_<sup>¯</sup><sup>_′_</sup> _≥ d_<sup>¯</sup> , so ∆( _G_ ) _≥_ 2<sup>_d_¯</sup><sup>_′/_2</sup><sup>_−_3</sup><sup>_/_2</sup> _>_ 2<sup>_d/_¯2</sup><sup>_−_2</sup> . 

### **2.3 Elementary Analytic, Decision-Tree, and Dyadic Summation Bounds** 

We conclude this section with the numerical constants and real-analytic, decision-tree, and dyadicseries inequalities used repeatedly below. 

**Lemma 2.4.** _The following bounds hold:_ 

- _(1)_ (Numerical constants.) 2 _._ 71 _< e <_ 2 _._ 72 _,_ 0 _._ 693 _<_ ln 2 _<_ 0 _._ 694 _,_ 2 _._ 30 _<_ ln 10 _<_ 2 _._ 31 _, and_ 3 _._ 11 _< π <_ 3 _._ 15 _. Moreover, for every integer w ≥_ 1 _, w_ ! _>_ ( _w/e_ )<sup>_w_</sup> _._ 

- _(2)_ (Log-linearization.) _For every ε ∈_ (0 _,_ 1] _and every real x ≥_ 0 _,_ 



<!-- Start of picture text -->
ε<br>log2(1 +  x ) ≤ ln 2 x + log2 (︃ 1 ε )︃ .<br><!-- End of picture text -->

- _(3)_ (Decision-tree leaf-weight bound.) _Let T_ dec _be a finite rooted tree with child-count function b_ ( _·_ ) _, where a node x is internal if b_ ( _x_ ) _≥_ 1 _and a leaf if b_ ( _x_ ) = 0 _. For each leaf ℓ of T_ dec _, let P_ ( _ℓ_ ) _be the set of internal nodes on the unique path from the root to ℓ and set W_ ( _ℓ_ ) :=<sup>∏︁</sup> _x∈P_ ( _ℓ_ )<sup>_b_(</sup><sup>_x_)</sup><sup>_(withemptyproductequalto_1</sup><sup>_).Then_∑︁</sup> _ℓ_<sup>_W_(</sup><sup>_ℓ_)</sup><sup>_−_1= 1</sup><sup>_,andinparticular_</sup> # _{leaves of T_ dec _} ≤_ max _ℓ W_ ( _ℓ_ ) _._ 

- _(4)_ (Dyadic scalar sums.) 

<u>2</u><sup>_x_0+</sup><sup>_k_</sup> _(a) For every real x_ 0 _≥_ 4 _and integer r ≥_ 0 _,_<sup>∑︁</sup><sup>_r_</sup> _k_ =0 _x_ 0+ _k_<sup>_≤_</sup><sup><u>6</u></sup><sup>_·_</sup> _x_<sup><u>2</u></sup> 0<sup>_x_</sup> +<sup>0+</sup> _r_<sup>_r._</sup> 

- _(b) For every real A ≥_ 40 _and integer J satisfying_ 4 _≤ J < A −_ 2 _,_ 



<!-- Start of picture text -->
J 2 j<br>S ( J, A ) := ∑︂ j − 1 ( A − j ) ≤ 6  · 2 J J ( A − J + 1) .<br>j =4<br><!-- End of picture text -->

11 

_Proof._ (1) From _e_ =<sup>∑︁</sup><sup>_∞_</sup> _k_ =0 _k_ <u>1!</u><sup>,∑︁</sup> _k_<sup>5</sup> =0 _k_ <u>1!</u><sup>=</sup><sup><u>163</u></sup> 60<sup>_>_2</sup><sup>_._71,while∑︁</sup> _k_<sup>_∞_</sup> =6 _k_ <u>1!</u><sup>_≤_</sup> 7201 ∑︁ _∞j_ =0<sup>6</sup><sup>_−j_=</sup> 6001<sup>gives</sup> _e ≤_<sup><u>1631</u></sup> 600<sup>_<_2</sup><sup>_._72.Foranyinteger</sup><sup>_w≥_1,</sup><sup>_ew_=∑︁</sup> _k_<sup>_∞_</sup> =0 _<u>wk</u>_<sup>_k_</sup> !<sup>_>_</sup><sup>_<u>w</u>_</sup> _w_<sup>_w_</sup> !<sup>,so</sup><sup>_w_!</sup><sup>_>_(</sup><sup>_w/e_)</sup><sup>_w_.Using</sup> 2<sup><u>1</u>ln</sup><sup><u>1+</u></sup> 1 _−_<sup>_<u>z</u>_</sup> _z_<sup>=</sup> _<u>z</u>_<sup>2</sup><sup>_k_+1</sup> <u>1</u> ∑︁ _∞k_ =0 2 _k_ +1<sup>(</sup><sup>_|z|<_1):at</sup><sup>_z_=</sup> 3<sup><u>1</u>(</sup> 1<sup><u>1+</u></sup> _−z_<sup>_<u>z</u>_=2),thefirstthreetermsgiveln 2</sup><sup>_>_2(</sup><sup><u>1</u></sup> 3<sup>+</sup> 81<sup><u>1</u>+</sup> 1215<sup>)=</sup> 1215842<sup>_>_0</sup><sup>_._693,andboundingthetailby</sup> 7 _·_ 3<sup><u>7</u></sup> (12 _−_ 1 _/_ 9)<sup>_<_0</sup><sup>_._0002givesln 2</sup><sup>_<_0</sup><sup>_._694;at</sup><sup>_z_=</sup> 9<sup><u>1</u>(</sup> 1<sup><u>1+</u></sup> _−z_<sup>_<u>z</u>_=</sup> 4<sup><u>5</u>),</sup> 2(<sup><u>1</u></sup> 9<sup>)</sup><sup>_<_ln(5</sup><sup>_/_4)</sup><sup>_<_2(</sup><sup><u>1</u></sup> 9<sup>+</sup> 3 _·_ 9<sup><u>3</u></sup> (1 _−_ <u>1</u> 1 _/_ 81)<sup>)</sup><sup>_<_0</sup><sup>_._224,soln 10=3 ln 2 + ln(5</sup><sup>_/_4)</sup><sup>_∈_(2</sup><sup>_._079 + 0</sup><sup>_._222</sup><sup>_,_2</sup><sup>_._082 +</sup> 0 _._ 224) _⊂_ (2 _._ 30 _,_ 2 _._ 31). From tan(arctan<sup><u>1</u></sup> 2<sup>+arctan</sup><sup><u>1</u></sup> 3<sup>) =1</sup><sup>_<u>/</u>_</sup> 1<sup>2</sup> _−_<sup><u>+</u></sup> 1<sup>1</sup> _/_<sup>_<u>/</u>_</sup> 6<sup>3= 1, we have</sup><sup>_<u>π</u>_</sup> 4<sup>= arctan</sup><sup><u>1</u></sup> 2<sup>+arctan</sup><sup><u>1</u></sup> 3<sup>;</sup> <u>(</u> _−_ 1)<sup>_k_</sup> _z_<sup>2</sup><sup>_k_+1</sup> applying the alternating series arctan _z_ =<sup>∑︁</sup><sup>_∞_</sup> _k_ =0 2 _k_ +1 gives 4(︁( <u>12</u><sup>_−_</sup> 24<sup><u>1</u>) + (</sup><sup><u>1</u></sup> 3<sup>_−_</sup> 81<sup><u>1</u>)</sup> )︁ = <u>2020648</u><sup>_>_3</sup><sup>_._11</sup> as a lower bound and 4(︁( <u>12</u><sup>_−_</sup> 24<sup><u>1</u>+</sup> 1601<sup>) + (</sup><sup><u>1</u></sup> 3<sup>_−_</sup> 81<sup><u>1</u>+</sup> 12151<sup>)</sup> )︁ _<_ 3 _._ 15 as an upper bound. (2) On [0 _, ∞_ ), _f_ ( _x_ ) := ln 2 _<u>ε</u>_<sup>_x_+ log2(1</sup><sup>_/ε_)</sup><sup>_−_log2(1 +</sup><sup>_x_)hasderivative</sup><sup>_f′_(</sup><sup>_x_) =</sup> ln 21<sup>(</sup><sup>_ε −_</sup> 1+1 _x_<sup>),so</sup><sup>_f_</sup> attains its global minimum on [0 _, ∞_ ) at _x_<sup>_∗_</sup> :=<sup><u>1</u></sup> _ε_<sup>_−_1</sup><sup>_≥_0,where</sup><sup>_f_(</sup><sup>_x∗_) =</sup><sup><u>1</u></sup> ln 2<sup>_−ε≥_0.</sup> (3) Induct on the height _h_ of _T_ dec. If _h_ = 0, _T_ dec is a single leaf with _W_ ( _ℓ_ ) = 1. If _h ≥_ 1, the root _r_ has _b_ ( _r_ ) child subtrees _T_ 1 _, . . . , Tb_ ( _r_ ) of height _< h_ , and every leaf _ℓ_ in _Ti_ has _WT_ dec( _ℓ_ ) = _b_ ( _r_ ) _WTi_ ( _ℓ_ ), giving<sup>∑︁</sup> _ℓ_<sup>_WT_</sup> dec<sup>(</sup><sup>_ℓ_)</sup><sup>_−_1=∑︁</sup><sup>_b_</sup> _i_ =1<sup>(</sup><sup>_r_)</sup> _b_ (1 _r_ ) ∑︁ _ℓ∈Ti_<sup>_WT_</sup> _i_<sup>(</sup><sup>_ℓ_)</sup><sup>_−_1=1.</sup> Hence 1 =<sup>∑︁</sup> _ℓ_<sup>_W_(</sup><sup>_ℓ_)</sup><sup>_−_1</sup><sup>_≥_</sup> # _{_ leaves _}/_ max _ℓ W_ ( _ℓ_ ). (4a) Put _X_ := _x_ 0 + _r ≥_ 4. Indices _k_ with _x_ 0 + _k ≤ X/_ 2 have denominator _≥ x_ 0 _≥_ 4 and numerator sum _<_ 2 _·_ 2<sup>_X/_2</sup> , contributing _<_<sup><u>1</u></sup> 2<sup>2</sup><sup>_X/_2;since2</sup><sup>_t/_2</sup><sup>_≥t_forall</sup><sup>_t≥_4(equalityat</sup><sup>_t_=4,</sup> derivative<sup><u>ln 2</u></sup> 2<sup>2</sup><sup>_t/_2</sup><sup>_−_1</sup><sup>_>_0),thisis</sup><sup>_≤_</sup> 2<sup><u>2</u></sup> _X_<sup>_X_.Indices</sup><sup>_k_with</sup><sup>_x_0 +</sup><sup>_k>X/_2havedenominator</sup><sup>_>X/_2</sup> and numerator sum _<_ 2 _·_ 2<sup>_X_</sup> , contributing _<_<sup><u>4</u></sup><sup>_·_</sup> _X_<sup><u>2</u></sup><sup>_X_.Addinggives</sup><sup>_<_</sup><sup><u>4</u></sup><sup>_<u>.</u>_</sup><sup><u>5</u></sup> _X_<sup>_·_</sup><sup><u>2</u></sup><sup>_X_</sup> _<_<sup><u>6</u></sup><sup>_·_</sup> _X_<sup><u>2</u></sup><sup>_X_.</sup> (4b) Put _J_ 0 := _⌊J/_ 2 _⌋_ . For the lower half 4 _≤ j ≤ J_ 0 (empty when _J ≤_ 7, so _J ≥_ 8 when nonempty), _j −_ 1 _≥_ 3 and _A−j < A_ give sum _<_<sup><u>2</u></sup> 3<sup>_A·_2</sup><sup>_J_0</sup><sup>_≤_</sup><sup><u>2</u></sup> 3<sup>_A·_2</sup><sup>_J/_2.We check</sup><sup>_AJ≤_2</sup><sup>_·_2</sup><sup>_J/_2(</sup><sup>_A−J_+1) for</sup> _J ≥_ 8: if _J ≤ A/_ 2, then 2( _A − J_ +1) _> A_ and 2<sup>_J/_2</sup> _≥ J_ , giving 2 _·_ 2<sup>_J/_2</sup> ( _A − J_ +1) _> AJ_ ; if _J > A/_ 2, then _J < A −_ 2 gives _A − J_ + 1 _>_ 3 and 2<sup>_J/_2</sup> _>_ 2<sup>_A/_4</sup> , so 2 _·_ 2<sup>_J/_2</sup> ( _A − J_ + 1) _>_ 6 _·_ 2<sup>_A/_4</sup> _> A_<sup>2</sup> _> AJ_ (at _A_ = 40, 6 _·_ 2<sup>10</sup> = 6144 _>_ 1600 = 40<sup>2</sup> , and for _A ≥_ 40, _dAd_<sup>(</sup><sup><u>ln 2</u></sup> 4<sup>_A_+ln 6</sup><sup>_−_2 ln</sup><sup>_A_) =</sup><sup><u>ln 2</u></sup> 4<sup>_−_</sup> _A_<sup><u>2</u></sup><sup>_>_0</sup><sup>_._12</sup><sup>_>_0).</sup> Thus the lower half is _<_<sup><u>4</u></sup> <u>2</u><sup>_J_</sup> 3 _J_<sup>(</sup><sup>_A −J_+ 1).</sup> For the upper half max(4 _, J_ 0 + 1) _≤ j ≤ J_ , every such _j_ satisfies _j −_ 1 _≥_<sup><u>3</u></sup> 7<sup>_J_(for4</sup><sup>_≤J≤_7,</sup> _j −_ 1 _≥_ 3 _≥_<sup><u>3</u></sup> 7<sup>_J_;for</sup><sup>_J≥_8,</sup><sup>_j −_1</sup><sup>_≥⌊J/_2</sup><sup>_⌋≥_</sup><sup>_<u>J−</u>_</sup> 2<sup><u>1</u></sup> _≥_ 167<sup>_J>_</sup><sup><u>3</u></sup> 7<sup>_J_).Setting</sup><sup>_t_:=</sup><sup>_J−j≥_0andusing</sup> ∑︁ _∞t_ =0<sup>2</sup><sup>_−t_=∑︁</sup> _t_<sup>_∞_</sup> =0<sup>_t_2</sup><sup>_−t_= 2,theupperhalfisatmost</sup> 



<!-- Start of picture text -->
37 J 2 J ∑︂ ∞ 2 −t ( A − J +  t ) = 14 3 2 J J ( A − J + 1) .<br>t =0<br><!-- End of picture text -->

Adding the two halves yields _S_ ( _J, A_ ) _≤_ (<sup><u>4</u></sup> 3<sup>+</sup><sup><u>14</u></sup> 3<sup>)</sup><sup><u>2</u></sup> _J_<sup>_J_(</sup><sup>_A −J_+ 1) = 6</sup><sup>_·_</sup><sup><u>2</u></sup> _J_<sup>_J_(</sup><sup>_A −J_+ 1).</sup> 

## **3 Multi-Scale Kruskal Spanning Trees and the Dyadic Entropy Obstruction** 

### **3.1 Degree-Ordered Kruskal Spanning Trees and Non-Bridge Rigidity** 

Let _G_ be a connected finite simple graph on _n ≥_ 4 vertices with _m_ = _|E_ ( _G_ ) _|_ edges and average degree _d_<sup>¯</sup> := 2 _m/n_ . Fix any strict total order _≺V_ on _V_ ( _G_ ) compatible with vertex degrees in the sense that _dG_ ( _x_ ) _< dG_ ( _y_ ) = _⇒ x ≺V y_ , and let _r_ 0 := max _≺V V_ ( _G_ ) (so _dG_ ( _r_ 0) = ∆( _G_ )). Write each edge _e ∈ E_ ( _G_ ) as _e_ = _{x, y}_ with _y ≺V x_ , set its weight to _w_ ( _e_ ) := max( _dG_ ( _x_ ) _, dG_ ( _y_ )) = _dG_ ( _x_ ), and order _E_ ( _G_ ) by the strict lexicographic order _<_ lex on pairs ( _x, y_ ): ( _x, y_ ) _<_ lex ( _x_<sup>_′_</sup> _, y_<sup>_′_</sup> ) if either _x ≺V x_<sup>_′_</sup> , or _x_ = _x_<sup>_′_</sup> and _y ≺V y_<sup>_′_</sup> . Listing _E_ ( _G_ ) as _e_ 1 _<_ lex _e_ 2 _<_ lex _· · · <_ lex _em_ and scanning _j_ = 1 _, . . . , m_ in order, include _ej_ whenever its endpoints are not yet connected by previously selected edges. Because 

12 

_G_ is connected, this greedy procedure produces a spanning tree _T_ of _G_ , rooted at _r_ 0, called a _degree-ordered Kruskal minimum spanning tree_ ( _T, ≺V_ ). By construction, for every non-tree edge _e_ = _ej ∈ E_ ( _G_ ) _\ E_ ( _T_ ), the endpoints of _e_ are already connected in _T ∩{e_ 1 _, . . . , ej−_ 1 _}_ , so every edge _f_ on the unique path in _T_ between the endpoints of _e_ satisfies _f <_ lex _e_ and hence _w_ ( _f_ ) _≤ w_ ( _e_ ). 

For any integer ∆and any component _C ∈_ Comp( _G_ [ _V<_ ∆( _G_ )]), write deg _T_ ( _C_ ) for the number of edges of _T_ with one endpoint in _V_ ( _C_ ) and the other in _V_ ( _G_ ) _\ V_ ( _C_ ), define the _bridge components_ 



<!-- Start of picture text -->
B ∆ := {︁ C ∈ Comp( G [ V< ∆( G )]) : deg T  ( C )  ≥ 2}︁ , B ∆ ≥ 2 := {︁ C ∈B ∆ :  |V  ( C ) | ≥ 2}︁ ,<br><!-- End of picture text -->

and whenever _NG_ ( _C_ ) _∩ V≥_ ∆( _G_ ) _̸_ = _∅_ , set _u_ ( _C_ ) := min _≺V_ ( _NG_ ( _C_ ) _∩ V≥_ ∆( _G_ )) _∈ V≥_ ∆( _G_ ). Given strictly increasing integers 1 _≤_ ∆0 _<_ ∆1 _< · · · <_ ∆ _L_ ( _L ≥_ 1) with ∆ _L >_ ∆( _G_ ), define for 0 _≤ k ≤ L_ : 

_Hk_ := _V≥_ ∆ _k_ ( _G_ ) (so _HL_ = _∅_ ) _, Bk_ := _V<_ ∆ _k_ ( _G_ ) _, Uk_ := _Hk \ Hk_ +1 (0 _≤ k ≤ L −_ 1) _._ For each 0 _≤ k ≤ L −_ 1, define the level- _k_ non-bridge component collection and 2<sup>_Hk_</sup> -labeling _λk_ : _Bk →_ 2<sup>_Hk_</sup> by 



<!-- Start of picture text -->
Pk := {︁ C ∈ Comp( G [ Bk ]) : deg T  ( C ) = 1 and u ( C )  ∈ Uk }︁ , λk ( v ) := NG ( v )  ∩ Hk ( v ∈ Bk ) ,<br>Fk := {︁[( C, λk|V  ( C ))] :  C ∈Pk }︁ ⊆ C( Hk ) ,<br>Pk ( T  ) := {︁ C ∈Pk : [( C, λk|V  ( C ))] =  T }︁ , w ˜ T := |Pk ( T  ) | ≥ 1 ( T ∈Fk ) .<br><!-- End of picture text -->

For 0 _≤ p < q ≤ L −_ 1, set 

_Pq_<sup>(</sup><sup>_p_)</sup> := {︁ _C ∈Pq_ : _V_ ( _C_ ) _∩ Hp̸_ = _∅_ }︁ _, Fq_<sup>(</sup><sup>_p_)</sup> := {︁[( _C, λq|V_ ( _C_ ))] : _C ∈Pq_ ( _p_ )}︁ _⊆Fq._ Note that for any _C ∈_ Comp( _G_ [ _Bq_ ]) and _v ∈ V_ ( _C_ ), _NG_ ( _v_ ) = _NC_ ( _v_ ) _⊔ λq_ ( _v_ ) gives _dG_ ( _v_ ) = _dC_ ( _v_ ) + _|λq_ ( _v_ ) _|_ ; hence all representatives of a class _T ∈Fq_ have the same multiset of _G_ -degrees, so _C ∈Pq_<sup>(</sup><sup>_p_)</sup> _⇐⇒_ [( _C, λq|V_ ( _C_ ))] _∈Fq_<sup>(</sup><sup>_p_)</sup> (in particular, _Pq_ ( _T_ ) _⊆Pq_<sup>(</sup><sup>_p_)</sup> whenever _T ∈Fq_<sup>(</sup><sup>_p_)).On</sup> _Pk, Fk, Pq_<sup>(</sup><sup>_p_)</sup><sup>_,_and</sup><sup>_F_</sup> _q_<sup>(</sup><sup>_p_)</sup> , superscripts _≥_ 2 and iso denote the partition into components with _|V_ ( _C_ ) _| ≥_ 2 versus _|V_ ( _C_ ) _|_ = 1 (for instance, _Pk_ = _Pk_<sup>_≥_2</sup> _⊔Pk_<sup>iso</sup> and _Fk_ = _Fk_<sup>_≥_2</sup> _⊔Fk_<sup>iso).</sup> 

We now prove that a single Kruskal tree ( _T, ≺V_ ) simultaneously controls low-degree forests and bridge counts across every threshold, generates a multi-scale symmetric-group product inside Aut( _G_ ), and forces a linear component-entropy lower bound in any non-edge-reconstructible graph with _d_<sup>¯</sup> _≥_ 300. 

**Lemma 3.1.** _Let G be a connected finite simple graph on n ≥_ 4 _vertices with m_ = _|E_ ( _G_ ) _|, average degree d_<sup>¯</sup> := 2 _m/n, and degree-ordered Kruskal minimum spanning tree_ ( _T, ≺V_ ) _rooted at r_ 0 _._ 

- _(1)_ (Simultaneous non-bridge rigidity.) _For every integer_ ∆ _≤_ ∆( _G_ ) _, set H_ [∆] := _V≥_ ∆( _G_ ) _and B_ [∆] := _V<_ ∆( _G_ ) _. Then:_ 

   - _(a) The edges of T of weight <_ ∆ _form a spanning forest of G_ [ _B_ [∆]] _._ 

   - _(b) Contracting each C ∈_ Comp( _G_ [ _B_ [∆]]) _to a single vertex xC transforms T into a tree T_ [∆] _on H_ [∆] _⊔{xC_ : _C ∈_ Comp( _G_ [ _B_ [∆]]) _}. We have |B_ ∆ _| ≤|H_ [∆] _| −_ 1 _, and at most_ 2 _|H_ [∆] _| −_ 2 _edges of T incident to H_ [∆] _have their other endpoint in H_ [∆] _or in_<sup>⋃︁</sup> _C∈B_ ∆<sup>_V_(</sup><sup>_C_)</sup><sup>_._</sup> 

   - _(c) Every non-bridge component C ∈_ Comp( _G_ [ _B_ [∆]]) _(_ deg _T_ ( _C_ ) = 1 _) hangs in T as a childsubtree off the unique parent u_ ( _C_ ) = min _≺V_ ( _NG_ ( _C_ ) _∩ H_ [∆]) _∈ H_ [∆] _. Consequently, all non-bridge components in the same class T ∈_ C( _H_ [∆]) _(under v ↦→ NG_ ( _v_ ) _∩ H_ [∆] _) share the same T -parent u_ ( _T_ ) _∈ H_ [∆] _._ 

13 

- _(2)_ (Multi-scale component-twin automorphism factorization.) _For any strictly increasing integers_ 1 _≤_ ∆0 _<_ ∆1 _< · · · <_ ∆ _L (L ≥_ 1 _) with_ ∆ _L >_ ∆( _G_ ) _,_ 



<!-- Start of picture text -->
L− 1<br>|  Aut( G ) | ≥ ∏︂ ∏︂ w ˜ T  ! .<br>k =0 T ∈Fk<br><!-- End of picture text -->

- _(3)_ (Scale-free dyadic component-entropy obstruction.) _Suppose in addition that G is not edgereconstructible and d_<sup>¯</sup> _≥_ 300 _. Set_ ∆0 := _⌈_ 2<sup>_d/_¯16</sup> _⌉,_ ∆ _k_ := 2<sup>_k_</sup> ∆0 _(k ≥_ 0 _), and L_ := min _{k ≥_ 1 : ∆ _k >_ ∆( _G_ ) _}, and let Fk_<sup>iso</sup><sup>_,_2</sup><sup>_≤r<_100 log2(2∆</sup><sup>_k_)</sup> _denote those classes T ∈Fk_<sup>iso</sup> _whose singleton components {w} ∈Pk_ ( _T_ ) _have degree r_ = _dG_ ( _w_ ) _satisfying_ 2 _≤ r <_ 100 log2(2∆ _k_ ) _(necessarily NG_ ( _w_ ) _⊆ Hk ⊆ V≥r_ +1( _G_ ) _). Then_ 



<!-- Start of picture text -->
L− 1<br>∑︂ ∑︂ w ˜ T log2 > 0 . 15  m.<br>k =0 T ∈Fk ≥ 2 ∪Fk iso ,  2 ≤r< 100 log2(2∆ k ) (︃ 2∆ w ˜ Tk )︃<br>w ˜ T < 2∆ k/ 2 d/ ¯ 8<br><!-- End of picture text -->

_Proof._ (1) Notice _r_ 0 _∈ H_ [∆] since _dG_ ( _r_ 0) = ∆( _G_ ) _≥_ ∆. Let _F_ [∆] _⊆ E_ ( _G_ [ _B_ [∆]]) be the set of edges of _T_ of weight _<_ ∆. If an edge _e ∈ E_ ( _G_ [ _B_ [∆]]) joined two distinct components of ( _B_ [∆] _, F_ [∆]), then the unique path in _T_ between the endpoints of _e_ would contain an edge _f ∈/ F_ [∆], so _w_ ( _f_ ) _≥_ ∆ _> w_ ( _e_ ), contradicting _w_ ( _f_ ) _≤ w_ ( _e_ ). Thus ( _B_ [∆] _, F_ [∆]) is a spanning forest of _G_ [ _B_ [∆]], proving (a). 

For each _C ∈_ Comp( _G_ [ _B_ [∆]]), _T_ [ _V_ ( _C_ )] is a connected spanning tree of _C_ . Because _T_ is acyclic, contracting each subtree _T_ [ _V_ ( _C_ )] to a single vertex _xC_ produces a simple tree _T_ [∆] on _H_ [∆] _⊔{xC_ : _C ∈_ Comp( _G_ [ _B_ [∆]]) _}_ with _dT_ [∆]( _xC_ ) = deg _T_ ( _C_ ). No edge of _G_ joins distinct components of _G_ [ _B_ [∆]], so _{xC_ : _C ∈_ Comp( _G_ [ _B_ [∆]]) _}_ is an independent set in _T_ [∆] and every neighbor of _xC_ in _T_ [∆] lies in _H_ [∆]. Deleting all vertices _xC_ with deg _T_ ( _C_ ) = 1 therefore leaves a connected tree _T_ core[∆] on _H_ [∆] _⊔{xC_ : _C ∈B_ ∆ _}_ in which every _xC_ ( _C ∈B_ ∆) retains all its neighbors in _H_ [∆] and hence satisfies _dT_ core[∆]( _xC_ ) = deg _T_ ( _C_ ) _≥_ 2. Consequently, 



<!-- Start of picture text -->
2 |B ∆ | ≤ ∑︂ dT core[∆]( xC ) ≤ E ( T core[∆]) = |H [∆] |  +  |B ∆ | − 1 ,<br>C∈B ∆<br><!-- End of picture text -->

giving _|B_ ∆ _| ≤|H_ [∆] _| −_ 1 and _|E_ ( _T_ core[∆]) _| ≤_ 2 _|H_ [∆] _| −_ 2. Since the edges of _T_ core[∆] correspond bijectively to the edges of _T_ incident to _H_ [∆] whose other endpoint lies in _H_ [∆] or in<sup>⋃︁</sup> _C∈B_ ∆<sup>_V_(</sup><sup>_C_),</sup> (b) follows. 

For (c), let _C ∈_ Comp( _G_ [ _B_ [∆]]) satisfy deg _T_ ( _C_ ) = 1, and let _{u_ 1 _, v_ ( _C_ ) _}_ be the unique edge of _T_ exiting _C_ , with _v_ ( _C_ ) _∈ V_ ( _C_ ) and _u_ 1 _∈ H_ [∆]. Since _r_ 0 _∈ H_ [∆] _\ V_ ( _C_ ), the unique _T_ -path from any vertex of _C_ to _r_ 0 exits _C_ via _{u_ 1 _, v_ ( _C_ ) _}_ , so _C_ hangs in _T_ as a child-subtree off _u_ 1 rooted at _v_ ( _C_ ). Put _u_ 0 := min _≺V_ ( _NG_ ( _C_ ) _∩ H_ [∆]) = _u_ ( _C_ ) and pick _v ∈ V_ ( _C_ ) with _{u_ 0 _, v} ∈ E_ ( _G_ ). Because _v, v_ ( _C_ ) _∈ B_ [∆] and _u_ 0 _, u_ 1 _∈ H_ [∆], we have _v ≺V u_ 0 and _v_ ( _C_ ) _≺V u_ 1. If _u_ 0 _≺V u_ 1, then _{u_ 0 _, v} ∈/ E_ ( _T_ ) and the unique _T_ -path between _u_ 0 and _v_ must traverse the cut-edge _{u_ 1 _, v_ ( _C_ ) _}_ , contradicting _{u_ 1 _, v_ ( _C_ ) _} <_ lex _{u_ 0 _, v}_ . Hence _u_ 1 = _u_ 0 = _u_ ( _C_ ), which depends only on _NG_ ( _C_ ) _∩ H_ [∆] and is therefore constant across any class _T ∈_ C( _H_ [∆]). 

(2) For each 0 _≤ k ≤ L −_ 1, put _Gk_ := _{σ ∈_ Aut( _G_ ) : _σ|Hk_ = id _Hk }_ . If _Fk_ = _∅_ , set _Ak_ := _{_ id _V_ ( _G_ ) _}_ . Otherwise ∆ _k ≤_ ∆( _G_ ); for each _T ∈Fk_ , list its copies in _Pk_ ( _T_ ) as _CT ,_ 1 _, . . . , CT ,_ ˜ _wT_ and fix _λk_ -preserving graph isomorphisms _ψT ,j_ : _CT ,_ 1 _−→∼ CT ,j_ with _ψT ,_ 1 = id _V_ ( _CT ,_ 1). Distinct components in _Pk_ are pairwise non-adjacent in _G_ and have all external neighbors in _Hk_ . Defining, for each tuple ( _πT_ ) _T ∈Fk ∈_<sup>∏︁</sup> _T ∈Fk_<sup>Sym([ ˜</sup><sup>_wT_]),themap</sup><sup>_g∈_Sym(</sup><sup>_V_(</sup><sup>_G_))equalto</sup><sup>_ψ_</sup> _T ,πT_ ( _j_ )<sup>_◦ψ_</sup> _T_<sup>_−_</sup> _,j_<sup>1on</sup> 

14 

each _V_ ( _CT ,j_ ) and fixing _V_ ( _G_ ) _\_<sup>⋃︁</sup> _C∈Pk_<sup>_V_(</sup><sup>_C_)pointwiseyieldsasubgroup</sup><sup>_Ak≤Gk_isomorphicto</sup> ∏︁ _T ∈Fk_<sup>Sym([ ˜</sup><sup>_wT_]),oforder∏︁</sup> _T ∈Fk_<sup>_w_˜</sup><sup>_T_!,suchthatonlyid</sup> _V_ ( _G_ )<sup>_∈Ak_fixesevery</sup><sup>_C∈Pk_setwise.</sup> We verify _Ak ∩⟨A_ 0 _, . . . , Ak−_ 1 _⟩_ = _{_ id _V_ ( _G_ ) _}_ for every 0 _≤ k ≤ L −_ 1. Put _U−_ 1 := _B_ 0. Fix _i ∈{_ 0 _, . . . , k −_ 1 _}_ , _g ∈ Ai_ , and _C ∈Pk_ . Since _V_ ( _C_ ) _⊆ Bk_ =<sup>⨆︁</sup><sup>_k_</sup> _j_ =<sup>_−_</sup> _−_<sup>1</sup> 1<sup>_Uj_isnon-empty,let</sup> _j_<sup>_∗_</sup> _∈{−_ 1 _,_ 0 _, . . . , k −_ 1 _}_ be the largest index with _V_ ( _C_ ) _∩ Uj_<sup>_∗_</sup> _̸_ = _∅_ . If _i > j_<sup>_∗_</sup> , then _V_ ( _C_ ) _⊆ Bi_ and _NG_ ( _C_ ) _⊆ Hk ⊆ Hi_ , so _C ∈_ Comp( _G_ [ _Bi_ ]) with deg _T_ ( _C_ ) = 1 and _u_ ( _C_ ) _∈ Uk_ ; because _Uk ∩ Ui_ = _∅_ , _C ∈P/ i_ , so _g ∈ Ai_ fixes _V_ ( _C_ ) pointwise. If _i ≤ j_<sup>_∗_</sup> , then _j_<sup>_∗_</sup> _≥_ 0 and _Uj_<sup>_∗_</sup> _⊆ Hi_ , so some _w ∈ V_ ( _C_ ) _∩ Hi_ satisfies _g_ ( _w_ ) = _w_ (as _Ai ≤ Gi_ ); since _g ∈_ Aut( _G_ ) stabilizes _Bk_ setwise, _g_ maps the component _C ∈_ Comp( _G_ [ _Bk_ ]) containing _w_ onto itself. Hence every element of _⟨A_ 0 _, . . . , Ak−_ 1 _⟩_ fixes every _C ∈Pk_ setwise, forcing _Ak ∩⟨A_ 0 _, . . . , Ak−_ 1 _⟩_ = _{_ id _V_ ( _G_ ) _}_ . Consequently, the product map ( _aL−_ 1 _, . . . , a_ 0) _↦→ aL−_ 1 _◦· · · ◦ a_ 0 from _AL−_ 1 _× · · · × A_ 0 to Aut( _G_ ) is injective, proving _|_ Aut( _G_ ) _| ≥_<sup>∏︁</sup><sup>_L_</sup> _k_ =0<sup>_−_1</sup><sup>_|Ak|_.</sup> 

(3) Since _G_ is connected on _n ≥_ 4 vertices with _d_<sup>¯</sup> _≥_ 300, we have _m ≥_ 150 _n ≥_ 600 _≥_ 4 and _I_ ( _G_ ) = 0. Note (1 _._ 68)<sup>4</sup> = 7 _._ 96594176 _<_ 8 = 2<sup>3</sup> , so 2<sup>3</sup><sup>_/_4</sup> _>_ 1 _._ 68 and 2<sup>_d/_¯16</sup> _≥_ 2<sup>18</sup><sup>_._75</sup> = 2<sup>18</sup> _·_ 2<sup>3</sup><sup>_/_4</sup> _>_ 4 _._ 4 _×_ 10<sup>5</sup> ; thus ∆0 = _⌈_ 2<sup>_d/_¯16</sup> _⌉ >_ 4 _._ 4 _×_ 10<sup>5</sup> . Because _G_ is not edge-reconstructible, Lemma 2.3 gives ∆( _G_ ) _>_ 2<sup>_d/_¯2</sup><sup>_−_2</sup> _>_ ∆0, so _L ≥_ 1 and _Hk̸_ = _∅_ for all 0 _≤ k ≤ L −_ 1. Applying Lemma 2.2(2) to _T_ 0 = _T_ produces _τ ∈_ Sym( _V_ ( _G_ )) with _c_ ( _u_ ) _≤ dG_ ( _τ_ ( _u_ )) for all _u ∈ V_ ( _G_ ) such that 



<!-- Start of picture text -->
m − n  + log2  |  Aut( G ) | ≤ log2  n  + ∑︂ log2(︁( dG ( τ ( u ))) c ( u ))︁ .<br>u∈V  ( G )<br><!-- End of picture text -->

Partition _V_ ( _G_ ) = _U−_ 1 _⊔_<sup>⨆︁</sup><sup>_L_</sup> _k_ =0<sup>_−_1</sup><sup>_Uk_,where</sup><sup>_U−_1:=</sup><sup>_B_0.</sup> 

- _Vertices in U−_ 1 _._ Every _u ∈ U−_ 1 has _c_ ( _u_ ) _≤ dG_ ( _u_ ) _<_ ∆0 _≤_ 2<sup>_d/_¯16</sup> + 1. Applying Lemma 2.2(3) to _U_<sup>_′_</sup> := _U−_ 1 with _D_ 1 := ∆0 and _D_ 2 := 2<sup>_d/_¯8</sup> _> e_ (using<sup>∑︁</sup> _u∈U−_ 1<sup>_c_(</sup><sup>_u_)</sup><sup>_≤_∑︁</sup> _u∈V_ ( _G_ )<sup>_c_(</sup><sup>_u_) =</sup><sup>_n −_1</sup><sup>_< n_,</sup> _<u>d</u>_ ¯ _<u>d</u>_ ¯ <u>2</u> _d/_<sup>¯</sup> 16+1 

- _n ·_ 8<sup>= 0</sup><sup>_._25</sup><sup>_m_,and</sup> 4 2 _d/_<sup><u>¯</u></sup> 8 _<_<sup>5</sup> 2<sup><u>( ¯</u></sup><sup>_d_</sup> _d/_<sup><u>¯</u></sup><sup>_<u>/</u>_</sup> 16<sup>16)</sup> _≤_ 4<sup><u>5</u></sup> _._<sup>_·_</sup> 4<sup><u>18</u></sup> _×_<sup>_<u>.</u>_</sup> 10<sup><u>755</u></sup><sup>_<_0</sup><sup>_._002)gives</sup> 



<!-- Start of picture text -->
∑︂ log2(︁( dG ( τ ( u ))) c ( u ))︁ ≤ 0 . 25  m  + 0 . 002  m = 0 . 252  m.<br>u∈U− 1<br><!-- End of picture text -->

- _Vertices in Uk (_ 0 _≤ k ≤ L −_ 1 _)._ Set _Fk_<sup>_∗_:=</sup><sup>_F_</sup> _k_<sup>_≥_2</sup> _⊔{T ∈Fk_<sup>iso</sup> : _|λk_ ( _w_ ) _| ≥_ 2 for _{w} ∈Pk_ ( _T_ ) _}_ . By Part (1), for each _u ∈ Uk_ , the _c_ ( _u_ ) children of _u_ in _T_ partition into: (i) _c_ leaf ( _u_ ) degree-1 leaves of _G_ adjacent to _u_ (forming a single isolated-vertex class of multiplicity _c_ leaf ( _u_ ) in _Fk_<sup>iso</sup> _\ Fk_<sup>_∗_</sup> when _c_ leaf ( _u_ ) _≥_ 1, since ∆ _k ≥_ ∆0 _>_ 1); (ii) _c_<sup>_∗_</sup> nb<sup>(</sup><sup>_u_):=∑︁</sup> _T ∈Fk_<sup>_∗, u_(</sup><sup>_T_)=</sup><sup>_uw_˜</sup><sup>_T_childroots</sup><sup>_v_(</sup><sup>_C_)of</sup> non-bridge components _C ∈Pk_ whose class belongs to _Fk_<sup>_∗_;and(iii)</sup><sup>_c_br(</sup><sup>_u_)childrenlyingin</sup><sup>_Hk_</sup> or in<sup>⋃︁</sup> _C∈B_ ∆ _k_<sup>_V_(</sup><sup>_C_).Using(</sup><sup>_D_)</sup><sup>_a_+</sup><sup>_b_+</sup><sup>_c≤DaDbDc_,weboundthethreepartsseparately:</sup> 

   - (i) By Part (1b),<sup>∑︁</sup> _u∈Uk_<sup>_c_br(</sup><sup>_u_)</sup><sup>_<_2</sup><sup>_|Hk|≤_</sup><sup><u>4</u></sup> ∆<sup>_<u>m</u>_</sup> _k_<sup>,whileevery</sup><sup>_u∈Uk_has</sup><sup>_c_br(</sup><sup>_u_)</sup><sup>_≤dG_(</sup><sup>_u_)</sup><sup>_<_</sup> 2∆ _k_ . Splitting at _dG_ ( _τ_ ( _u_ )) _≤_ 4∆<sup>2</sup> _k_<sup>versus</sup><sup>_dG_(</sup><sup>_τ_(</sup><sup>_u_))</sup><sup>_>_4∆2</sup> _k_<sup>asinLemma2.2(3)(using</sup> ∑︁ _u∈Uk_<sup>_dG_(</sup><sup>_τ_(</sup><sup>_u_))</sup><sup>_≤_2</sup><sup>_m_)boundsthetotaloverall0</sup><sup>_≤k≤L −_1by</sup> 



<!-- Start of picture text -->
L− 1 4 m k ) ∞ 2 + 2 log2 ∆0 + 2 k<br>∑︂ log2(4∆ 2 k ) + 2∆ k · 2 m  log2(4∆2 ≤ 5 m ∑︂<br>k =0 (︄ ∆ k 4∆ 2 k )︄ k =0 2 k ∆0<br>= 5 m 8 + 4 log2 ∆0 < 0 . 01  m,<br>∆0<br><!-- End of picture text -->

since _x ↦→_<sup>8+4 lo</sup> _x_<sup><u>g2</u></sup><sup>_x_</sup> decreases on [ _e, ∞_ ) and at _x_ = 2<sup>18</sup> _<_ ∆0 equals 26214480<sup>_<_0</sup><sup>_._002.</sup> 

15 

- (ii) Let _v_ 1 _, . . . , vp ∈ H_ 0 be the vertices with _c_ leaf ( _vj_ ) _≥_ 1. Write _M_ leaf :=<sup>∑︁</sup><sup>_p_</sup> _j_ =1<sup>_c_leaf(</sup><sup>_vj_)</sup><sup>_≤n_,</sup> _qj_ := _c_ leaf ( _vj_ ) _/n_ , _S_ leaf :=<sup>∑︁</sup><sup>_p_</sup> _j_ =1<sup>_qj∈_(0</sup><sup>_,_1],and</sup><sup>_ϕj_:=</sup><sup>_dG_(</sup><sup>_τ_(</sup><sup>_vj_))</sup><sup>_/_(</sup><sup>_dn_¯)</sup><sup>_>_0(with∑︁</sup><sup>_p_</sup> _j_ =1<sup>_ϕj≤_</sup> 21 _m_ ∑︁ _w∈V_ ( _G_ )<sup>_dG_(</sup><sup>_w_) = 1).Using</sup><sup>_c_leaf(</sup><sup>_vj_)!</sup><sup>_>_(</sup><sup>_c_leaf(</sup><sup>_vj_)</sup><sup>_/e_)</sup><sup>_c_leaf(</sup><sup>_vj_)(Lemma2.4(1))andconcav-</sup> ity of log2 on (0 _, ∞_ ), 



<!-- Start of picture text -->
p dG ( τ ( vj )) c leaf ( vj ) p qj ϕj<br>∑︂ log2 ≤ M leaf log2( ed ¯ ) +  nS leaf ∑︂ log2<br>j =1 c leaf ( vj )! j =1 S leaf (︄ qj )︄<br>1<br>≤ n  log2( ed ¯ ) +  nS leaf log2 ≤ n  log2( ed ¯ ) +  n,<br>(︃ S leaf )︃<br><!-- End of picture text -->

- since _x_ log2(1 _/x_ ) _≤ e_ ln 21<sup>_<_1on(0</sup><sup>_,_1](andtheboundholdstriviallywhen</sup><sup>_p_= 0).</sup> 

- (iii) Every component _C ∈_<sup>⨆︁</sup><sup>_L_</sup> _k_ =0<sup>_−_1</sup><sup>_Pk_mapsinjectivelytoitschildroot</sup><sup>_v_(</sup><sup>_C_)</sup><sup>_∈V_(</sup><sup>_G_)</sup><sup>_\ {r_0</sup><sup>_}_(its</sup> unique _T_ -parent _u_ ( _C_ ) _∈ Uk_ determines _k_ , and distinct components in _Pk_ are disjoint), so ∑︁ _Lk_ =0 _−_ 1 ∑︁ _T ∈Fk_<sup>_w_˜</sup><sup>_T≤n −_1</sup><sup>_< n_.Let</sup><sup>_u_1</sup><sup>_, . . . , uq∈H_0betheverticeswith</sup><sup>_c_</sup> nb<sup>_∗_(</sup><sup>_uj_)</sup><sup>_≥_1,with</sup> _uj ∈ Uk_ ( _j_ ). Using _w_ ˜ _T_ ! _>_ ( _w_ ˜ _T /e_ )<sup>_w_˜</sup><sup>_T_</sup> , the exact identity<sup>_edG_</sup> _w_<sup><u>(</u></sup> ˜<sup>_τ_</sup> _T_<sup><u>(</u></sup><sup>_uj_</sup><sup><u>))</u></sup> =<sup>_ed_</sup> _c_<sup>_G∗_</sup> nb<sup><u>(</u></sup><sup>_τ_(</sup><sup>_u_</sup><sup><u>(</u></sup><sup>_ujj_)))</sup> _·_<sup>_c_</sup> <u>nb</u><sup>_∗_</sup> _w_ ˜<sup><u>(</u></sup> _T_<sup>_uj_</sup><sup><u>)</u></sup> , the same concavity bound on the first sum, and _c_<sup>_∗_</sup> nb<sup>(</sup><sup>_uj_)</sup><sup>_≤dG_(</sup><sup>_uj_)</sup><sup>_<_2∆</sup><sup>_k_(</sup><sup>_j_)onthesecondsum,</sup> we obtain 



<!-- Start of picture text -->
q dG ( τ ( uj )) c nb ∗ ( uj ) q edG ( τ ( uj ))<br>∑︂ log2 ∑︂ c ∗ nb ( uj ) log 2<br>j =1 ∏ T ∈Fk ∗ ( j ) , u ( T  )= uj w ˜ T  ! ≤ j =1 (︄ c ∗ nb ( uj ) )<br>q nb ( uj )<br>+ ∑︂ ∑︂ w ˜ T log2<br>(︃ c∗w ˜ T )︃<br>j =1 T ∈F ∗<br>k ( j )<br>u ( T  )= uj<br>L− 1<br>≤ n  log2( ed ¯ ) +  n  + ∑︂ ∑︂ w ˜ T log2 .<br>k =0 T ∈Fk ∗ (︃ 2∆ w ˜ Tk )︃<br><!-- End of picture text -->

By Part (2), log2 _|_ Aut( _G_ ) _| ≥_<sup>∑︁</sup><sup>_p_</sup> _j_ =1<sup>log</sup> 2<sup>(</sup><sup>_c_leaf(</sup><sup>_vj_)!)+∑︁</sup> _k_<sup>_L_</sup> =0<sup>_−_1</sup> ∑︁ _T ∈Fk_<sup>_∗_log2(</sup><sup>_w_˜</sup><sup>_T_!).For</sup><sup>_n ≥_4 and</sup><sup>_d_¯</sup><sup>_≥_300,</sup> we have<sup>log</sup> _n_<sup><u>2</u></sup><sup>_n_</sup> _≤_<sup><u>1</u></sup> 2<sup>,and</sup><sup>_x↦→_3</sup><sup>_._5+2 lo</sup> _x_<sup><u>g2(</u></sup><sup>_ex_</sup><sup><u>)</u></sup> decreases on [300 _, ∞_ ); at _x_ = 300, 300 _e <_ 300 _·_ 2 _._ 72 = 816 _<_ 1024 = 2<sup>10</sup> , giving 



<!-- Start of picture text -->
n  + log2 n  + 2 n  log2( ed ¯ ) + 2 n = 2 3 + log2 n + 2 log2( ed ¯ ) < 2 47<br>m d ¯ (︃ n )︃ 300 (3 . 5 + 20) = 300 < 0 . 16 .<br><!-- End of picture text -->

Combining all estimates yields<sup>∑︁</sup><sup>_L_</sup> _k_ =0<sup>_−_1</sup> ∑︁ _T ∈Fk_<sup>_∗w_˜</sup><sup>_T_log2(2∆</sup> _w_ ˜ _T_<sup>_<u>k</u>_)</sup><sup>_>_(1</sup><sup>_−_0</sup><sup>_._252</sup><sup>_−_0</sup><sup>_._01</sup><sup>_−_0</sup><sup>_._16)</sup><sup>_m_= 0</sup><sup>_._578</sup><sup>_m_.</sup> Finally, terms with _w_ ˜ _T ≥_ 2∆ _k/_ 2<sup>_d/_¯8</sup> satisfy log2(2∆ _k/_ ˜ _wT_ ) _≤ d/_<sup>¯</sup> 8 and<sup>∑︁</sup> _w_ ˜ _T < n_ , contributing _<u>d</u>_ ¯ _<_ 8<sup>_n_= 0</sup><sup>_._25</sup><sup>_m_; for each isolated-vertex class</sup><sup>_T∈F_</sup> _k_<sup>iso</sup><sup>_∩F_</sup> _k_<sup>_∗_whose singleton components</sup><sup>_{w} ∈Pk_(</sup><sup>_T_)</sup> satisfy _r_ = _dG_ ( _w_ ) _≥_ 100 log2(2∆ _k_ ), every _{w} ∈Pk_ ( _T_ ) satisfies log2(2∆ _k/_ ˜ _wT_ ) _≤_ 1001<sup>_dG_(</sup><sup>_w_),andthe</sup> member vertices _w_ across all such pairs ( _k, T_ ) are pairwise distinct in _V_ ( _G_ ) (since _u_ ( _{w}_ ) _∈ Uk_ is the unique _T_ -neighbor of _w_ ), so their total contribution is<sup>∑︁</sup> _k,T_ ∑︁ _{w}∈Pk_ ( _T_ )<sup>log</sup> 2<sup>(2∆</sup><sup>_k/_˜</sup><sup>_wT_)</sup><sup>_≤_</sup> _dG_ <u>(</u> _w_ <u>)</u> ∑︁ _w∈V_ ( _G_ ) 100 = 0 _._ 02 _m_ . Every remaining isolated-vertex class _T ∈Fk_<sup>iso</sup> _∩Fk_<sup>_∗_has2</sup><sup>_≤r<_</sup> 100 log2(2∆ _k_ ) _<_ ∆ _k_ (since 100 log2(2 _x_ ) _< x_ for _x >_ 4 _._ 4 _×_ 10<sup>5</sup> ) and _NG_ ( _w_ ) _⊆ Hk ⊆ V≥r_ +1( _G_ ) for _{w} ∈Pk_ ( _T_ ). Subtracting 0 _._ 25 _m_ + 0 _._ 02 _m_ from 0 _._ 578 _m_ leaves _>_ 0 _._ 308 _m >_ 0 _._ 15 _m_ . 

16 

### **3.2 Open-Twin Classes and Decomposition of the Isolated-Vertex Sum** 

For any simple graph _G_ , the relation _u ∼ v ⇐⇒ NG_ ( _u_ ) = _NG_ ( _v_ ) partitions _V_ ( _G_ ) into _openneighborhood twin classes V_ 1 _, . . . , Vs_ , where _s_ = _s_ ( _G_ ) _≥_ 1. Because _G_ is loop-free, _u ∈/ NG_ ( _u_ ), so each twin class _Vi_ is an independent set, and _NG_ ( _Vi_ ) = _NG_ ( _u_ ) is the common neighborhood of all _u ∈ Vi_ . Write _νG_ := ( _|V_ 1 _|, . . . , |Vs|_ ) _∈_ Z<sup>_s_</sup> _≥_ 1<sup>(with</sup><sup>_νG_(</sup><sup>_i_) :=</sup><sup>_|Vi|_)and</sup><sup>_t_max(</sup><sup>_G_) := max1</sup><sup>_≤i≤s νG_(</sup><sup>_i_).The</sup> _twin-quotient G_<sup>˜︁</sup> is the simple graph on [ _s_ ] in which _{i, j} ∈ E_ ( _G_<sup>˜︁</sup> ) if and only if some (equivalently, every) vertex of _Vi_ is adjacent in _G_ to some (equivalently, every) vertex of _Vj_ . **Lemma 3.2.** _Let G be a connected finite simple graph on n ≥_ 4 _vertices with m_ = _|E_ ( _G_ ) _| and d_ ¯ := 2 _m/n ≥_ 300 _, equipped with_ ( _T, ≺V_ ) _and dyadic thresholds_ ∆0 := _⌈_ 2<sup>_d/_¯16</sup> _⌉,_ ∆ _k_ := 2<sup>_k_</sup> ∆0 _(k ≥_ 0 _), and L_ := min _{k ≥_ 1 : ∆ _k >_ ∆( _G_ ) _}. Set k_ min := min _{k ≥_ 0 : 2∆ _k >_ 2<sup>_d/_¯8</sup> _} (so k_ min _≥_ 1 _). With open-twin classes V_ 1 _, . . . , Vs (s_ := _s_ ( _G_ ) _), put ri_ := _|NG_ ( _Vi_ ) _| and (when ri ≥_ 1 _) d_ min( _i_ ) := min _a∈NG_ ( _Vi_ ) _dG_ ( _a_ ) _. For each k ∈{k_ min _, . . . , L −_ 1 _} and T ∈Fk_<sup>iso</sup><sup>_,writeXT⊆Hkforthe_</sup> _common G-neighborhood of the vertices w with {w} ∈Pk of class T , and define_ 



<!-- Start of picture text -->
Ik := i ∈ [ s ] : 2  ≤ ri <  100 log2(2∆ k ) , ∆ k ≤ d min( i )  <  2∆ k,<br>{︃<br>∃Ti ∈Fk iso with NG ( Vi ) =  XTi and w ˜ Ti ≤ νG ( i )  <  2 ˜ wTi < 4∆ k ,<br>2 d/ ¯ 8 }︃<br>Ek (2) ,≥ 3 := ∑︂ νG ( i ) log2 , Wk := ⨆︂ Vi.<br>(︃ ν 2∆ G ( ik ) )︃<br>i∈Ik i∈Ik<br>νG ( i ) ≥ 3 νG ( i ) ∈{ 1 , 2 }<br><!-- End of picture text -->

_Then:_ 

- _(1) The sets Ik (k_ min _≤ k ≤ L −_ 1 _) are pairwise disjoint; every i ∈Ik satisfies ri <_ ∆ _k−_ 1 _−_ 1 _and NG_ ( _Vi_ ) _⊆ Hk; and every vertex w ∈ Wk is a leaf of T ._ 

_(2) We have_ 



<!-- Start of picture text -->
L− 1<br>∑︂ ∑︂ w ˜ T log2<br>k =0 iso ,  2 ≤r< 100 log2(2∆ k ) (︃ 2∆ w ˜ Tk )︃<br>T ∈Fk<br>w ˜ T < 2∆ k/ 2 d/ ¯ 8<br>L− 1 L− 1<br>≤ 4(log2(2∆0) + 1) m + ∑︂ Ek (2) ,≥ 3 + ∑︂ |Wk|  log2(2∆ k ) .<br>∆0<br>k = k min k = k min<br><!-- End of picture text -->

_Proof._ Since _d_<sup>¯</sup> _≥_ 300, we have ∆0 = _⌈_ 2<sup>_d/_¯16</sup> _⌉ >_ 4 _._ 4 _×_ 10<sup>5</sup> _>_ 2000 and 2∆0 _≤_ 2(2<sup>_d/_¯16</sup> + 1) _<_ 2<sup>_d/_¯8</sup> , so _k_ min _≥_ 1. Every summand on the left-hand side of (2) has _w_ ˜ _T ≥_ 1 and _w_ ˜ _T <_ 2∆ _k/_ 2<sup>_d/_¯8</sup> , forcing 2∆ _k >_ 2<sup>_d/_¯8</sup> and hence _k ≥ k_ min. If _k_ min _> L −_ 1, all sums over _k ∈{k_ min _, . . . , L −_ 1 _}_ are empty and both parts hold vacuously. 

Assume _k_ min _≤ L−_ 1, so ∆ _k ≤_ ∆( _G_ ) and Lemma 3.1(1) applies at ∆ _k_ for all _k_ min _≤ k ≤ L−_ 1. On [2000 _, ∞_ ), _x−_ 1 _−_ 100 log2(4 _x_ ) is positive at _x_ = 2000 (1999 _>_ 1300 _>_ 100 log2(8000)) with derivative 1 _− x_ <u>100 ln 2</u><sup>_>_0;since∆</sup><sup>_k−_1</sup><sup>_≥_∆0</sup><sup>_>_2000,wehave100 log2(2∆</sup><sup>_k_) = 100 log2(4∆</sup><sup>_k−_1)</sup><sup>_<_∆</sup><sup>_k−_1</sup><sup>_−_1</sup><sup>_<_∆</sup><sup>_k_.</sup> Fix _k ∈{k_ min _, . . . , L −_ 1 _}_ and _T ∈Fk_<sup>iso</sup><sup>_,_2</sup><sup>_≤r<_100 log2(2∆</sup><sup>_k_)</sup> with _w_ ˜ _T <_ 2∆ _k/_ 2<sup>_d/_¯8</sup> . Every _{w} ∈Pk_ of class _T_ is isolated in _G_ [ _Bk_ ], so _NG_ ( _w_ ) = _XT ⊆ Hk_ with _|XT |_ = _r <_ ∆ _k−_ 1 _−_ 1 and _u_ ( _T_ ) = min _≺V_ ( _XT_ ) _∈ Uk_ . Let _Vi_ := _{z ∈ V_ ( _G_ ) : _NG_ ( _z_ ) = _XT }_ . Because _≺V_ is degree-compatible, 

17 

_d_ min( _i_ ) = _dG_ ( _u_ ( _T_ )) _∈_ [∆ _k,_ 2∆ _k_ ). Disjointness of [∆ _k,_ 2∆ _k_ ) across _k_ makes the sets _Ik_ pairwise disjoint and ensures that distinct pairs ( _k, T_ ) map to distinct twin classes _i ∈_ [ _s_ ] (in particular _Ti_ in the definition of _Ik_ is unique). Moreover, every _z ∈ Vi_ has _dG_ ( _z_ ) = _r <_ ∆ _k_ and _NG_ ( _z_ ) = _XT ⊆ Hk_ , so _{z} ∈_ Comp( _G_ [ _Bk_ ]); by Lemma 3.1(1c), _{z}_ belongs to _Pk_ (with class _T_ ) whenever deg _T_ ( _{z}_ ) = 1, and belongs to _B_ ∆ _k_ whenever deg _T_ ( _{z}_ ) _≥_ 2. Putting _bi_ := _νG_ ( _i_ ) _− w_ ˜ _T ≥_ 0, Lemma 3.1(1b) gives ∑︁ _T_<sup>_bi≤|B_∆</sup> _k_<sup>_| < |Hk| ≤_</sup><sup><u>2</u></sup> ∆<sup>_<u>m</u>_</sup> _k_<sup>.</sup> 

Classes with _νG_ ( _i_ ) _≥_ 2 _w_ ˜ _T_ satisfy _w_ ˜ _T ≤ bi_ , so their total contribution across all _k_ min _≤ k ≤ L −_ 1 is at most 



<!-- Start of picture text -->
L ∑︂ − 1 2 m log2(2∆ k ) ≤ 2 m ∑︂ ∞ log2(2∆0) +  t = 4(log2(2∆0) + 1) m.<br>k = k min ∆ k ∆0 t =0 2 t ∆0<br><!-- End of picture text -->

Every remaining class maps to _i ∈Ik_ with _w_ ˜ _Ti ≤ νG_ ( _i_ ) _<_ 2 _w_ ˜ _Ti <_ 2<sup>4∆</sup> _d/_<sup><u>¯</u></sup><sup>_<u>k</u>_</sup> 8<sup>_<_2∆</sup> _e_<sup>_<u>k</u>_</sup> (as 2<sup>_d/_¯8</sup> _≥_ 2<sup>37</sup><sup>_._5</sup> _>_ 2 _e_ ). Since _x ↦→ x_ log2(2∆ _k/x_ ) increases on (0 _,_ 2∆ _k/e_ ] (derivative log2(2∆ _k/_ ( _ex_ )) _≥_ 0), _w_ ˜ _Ti_ log2(<sup>2∆</sup> _w_ ˜ _Ti_<sup>_<u>k</u>_)</sup><sup>_≤_</sup> _νG_ ( _i_ ) log2( _ν_<sup>2∆</sup> _G_ (<sup>_<u>k</u>_</sup> _i_ )<sup>).Termswith</sup><sup>_νG_(</sup><sup>_i_)</sup><sup>_≥_3sumto</sup><sup>_E_</sup> _k_<sup>(2)</sup><sup>_,≥_3</sup> ; terms with _νG_ ( _i_ ) _∈{_ 1 _,_ 2 _}_ force _w_ ˜ _Ti_ = _νG_ ( _i_ ) and _bi_ = 0, so every _w ∈ Vi_ satisfies _{w} ∈Pk_ and _dT_ ( _w_ ) = deg _T_ ( _{w}_ ) = 1 (a leaf of _T_ ), contributing at most _νG_ ( _i_ ) log2(2∆ _k_ ). Summing over _k_ proves (1) and (2). 

### **3.3 Counterexample Setup, Dyadic Estimates, and Pruned Core Trees** 

We now specialize Lemmas 2.3, 3.1, and 3.2 to a hypothetical counterexample to Theorem 1.1 and establish the structure of the pruned core trees _Tp_<sup>_∗_.</sup> 

**Lemma 3.3.** _Suppose there exist non-isomorphic simple graphs G_ 0 _and F_ 0 _on n_ 0 _≥_ 4 _vertices with m_ = _|E_ ( _G_ 0) _|_ = _|E_ ( _F_ 0) _| ≥_ 1000 _n_ 0 _and DE_ ( _G_ 0) = _DE_ ( _F_ 0) _. Let G_ := _G_ 0 _− V_ =0( _G_ 0) _and H_ := _F_ 0 _− V_ =0( _F_ 0) _. Then G and H are connected non-isomorphic simple graphs on n_ := _n_ 0 _− I_ ( _G_ 0) _≥_ 4 _vertices with |E_ ( _G_ ) _|_ = _|E_ ( _H_ ) _|_ = _m ≥_ 4000 _, DE_ ( _G_ ) = _DE_ ( _H_ ) _, D_ ( _G_ ) = _D_ ( _H_ ) _, and |V_ = _d_ ( _G_ ) _|_ = _|V_ = _d_ ( _H_ ) _| for all d ≥_ 0 _. Set d_<sup>¯</sup> := 2 _m/n, fix a degree-ordered Kruskal minimum spanning tree_ ( _T, ≺V_ ) _of G rooted at r_ 0 _, define_ ∆0 := _⌈_ 2<sup>_d/_¯16</sup> _⌉,_ ∆ _k_ := 2<sup>_k_</sup> ∆0 _, L_ := min _{k ≥_ 1 : ∆ _k >_ ∆( _G_ ) _}, k_ min := min _{k ≥_ 0 : 2∆ _k >_ 2<sup>_d/_¯8</sup> _}, and Lk_ := log2(4∆ _k_ ) _(_ 0 _≤ k ≤ L −_ 1 _), and let Q_ := _G_<sup>˜︁</sup> _on_ [ _s_ ] _(s_ := _s_ ( _G_ ) _), Ik, Ek_<sup>(2)</sup><sup>_,≥_3</sup> _, and Wk be as in Lemma 3.2. Then:_ 

_(1) d_<sup>¯</sup> _≥_ 2000 _,_ log2 _n >_ 1000 _,_ ∆0 _≥_ 2<sup>125</sup> _, L_ 0 _≥_ 127 _, Hk̸_ = _∅ for all_ 0 _≤ k ≤ L −_ 1 _,_ ∆ _L−_ 1 _≤_ ∆( _G_ ) _< n,_ 124 _≤ k_ min _≤ L −_ 1 _,_ 



<!-- Start of picture text -->
1 1<br>d/ ¯ 8 < ∆ k min − 1 ≤ 1 d/ ¯ 8 , and d/ ¯ 8 < ∆ k min ≤ 2 d/ ¯ 8 .<br>4 2 2 2 2 2<br><!-- End of picture text -->

_(2) Defining_ 



<!-- Start of picture text -->
L− 1<br>Sum 1 := ∑︂ ∑︂ w ˜ T log2 ,<br>(︃ 2∆ w ˜ Tk )︃<br>k = k min T ∈Fk ≥ 2<br>w ˜ T < 2∆ k/ 2 d/ ¯ 8<br>L− 1<br>Sum 2 := ∑︂ ∑︂ w ˜ T log2 ,<br>(︃ 2∆ w ˜ Tk )︃<br>k = k min iso ,  2 ≤r< 100 log2(2∆ k )<br>T ∈Fk<br>w ˜ T < 2∆ k/ 2 d/ ¯ 8<br><!-- End of picture text -->

18 

_we have_ Sum 1 + Sum 2 _>_ 0 _._ 15 _m and_ 



<!-- Start of picture text -->
L− 1 L− 1<br>Sum 2 ≤ 10 − 34 m + ∑︂ Ek (2) ,≥ 3 + ∑︂ |Wk|  log2(2∆ k ) .<br>k = k min k = k min<br><!-- End of picture text -->



<!-- Start of picture text -->
(3) ∑︁ L k =0 − 1 ∆ k|Hk| ≤ 4 m, ∑︁ k r =0 ∆ Lkk ≤ 6∆ Lr r for every 0  ≤ r ≤ L − 1 , and ∑︁ k L =0 − 1 ∆ Lkk < log62 n (4 n ) .<br><!-- End of picture text -->

_Proof._ By Lemma 2.3, _I_ ( _G_ 0) = _I_ ( _F_ 0), and _G, H_ are connected non-isomorphic simple graphs on _n_ = _n_ 0 _− I_ ( _G_ 0) _≥_ 4 vertices with _|E_ ( _G_ ) _|_ = _|E_ ( _H_ ) _|_ = _m ≥_ 4000, _DE_ ( _G_ ) = _DE_ ( _H_ ), _D_ ( _G_ ) = _D_ ( _H_ ), and identical degree sequences. Since _n ≤ n_ 0, _d_<sup>¯</sup> = 2 _m/n ≥_ 2 _m/n_ 0 _≥_ 2000. By Lemma 2.2(1), non-edge-reconstructibility of _G_ gives _m < n_ log2 _n_ , so log2 _n > m/n_ = _d/_<sup>¯</sup> 2 _≥_ 1000. By Lemma 2.3, ∆( _G_ ) _>_ 2<sup>_d/_¯2</sup><sup>_−_2</sup> _> ⌈_ 2<sup>_d/_¯16</sup> _⌉_ = ∆0, giving _L ≥_ 1, ∆ _L−_ 1 _≤_ ∆( _G_ ) _< n_ , and _r_ 0 _∈ Hk̸_ = _∅_ for all 0 _≤ k ≤ L −_ 1. 

From _d/_<sup>¯</sup> 16 _≥_ 125, we get ∆0 _≥_ 2<sup>125</sup> , _L_ 0 _≥_ 127, and 2∆0 _≤_ 2(2<sup>_d/_¯16</sup> + 1) _<_ 2<sup>_d/_¯8</sup> , so _k_ min _≥_ 1. Minimality of _k_ min gives 2∆ _k_ min _−_ 1 _≤_ 2<sup>_d/_¯8</sup> _<_ 2∆ _k_ min = 4∆ _k_ min _−_ 1, proving the two-sided bounds on ∆ _k_ min _−_ 1 and ∆ _k_ min. Also ∆0 _<_ 2<sup>_d/_¯16+1</sup> implies 2<sup>_k_min</sup> = ∆ _k_ min _/_ ∆0 _>_ 2<sup>_d/_¯16</sup><sup>_−_2</sup> , so _k_ min _> d/_<sup>¯</sup> 16 _−_ 2 _≥_ 123, i.e., _k_ min _≥_ 124. 

By Lemma 3.1(3) (as _d_<sup>¯</sup> _≥_ 2000 _≥_ 300), the sum over 0 _≤ k ≤ L −_ 1 exceeds 0 _._ 15 _m_ ; since _w_ ˜ _T ≥_ 1 and _w_ ˜ _T <_ 2∆ _k/_ 2<sup>_d/_¯8</sup> force _k ≥ k_ min, this sum equals Sum 1 + Sum 2 _>_ 0 _._ 15 _m >_ 0, whence _k_ min _≤ L −_ 1. By Lemma 3.2(2) and the monotonicity of _u ↦→_<sup>log2</sup> _u_<sup><u>(4</u></sup><sup>_u_</sup><sup><u>)</u></sup> on [ _e, ∞_ ), 



<!-- Start of picture text -->
4(log2(2∆0) + 1) = 4 log2(4∆0) ≤ 4  ·  127 < 512<br>∆0 ∆0 2 125 2 125 = 2 − 116 < 10 − 34 ,<br><!-- End of picture text -->

since 2<sup>10</sup> = 1024 _>_ 10<sup>3</sup> implies 2<sup>116</sup> = 2<sup>6</sup> _·_ (2<sup>10</sup> )<sup>11</sup> _>_ 64 _·_ 10<sup>33</sup> _>_ 10<sup>34</sup> , completing (1) and (2). For (3), each _v ∈ H_ 0 has _k_ ( _v_ ) := max _{k ≥_ 0 : ∆ _k ≤ dG_ ( _v_ ) _}_ satisfying<sup>∑︁</sup> _k_ : _v∈Hk_<sup>∆</sup><sup>_k_= ∆0(2</sup><sup>_k_(</sup><sup>_v_)+1</sup><sup>_−_</sup> 1) _<_ 2∆ _k_ ( _v_ ) _≤_ 2 _dG_ ( _v_ ); summing over _v ∈ V_ ( _G_ ) gives<sup>∑︁</sup> _k_<sup>_L_</sup> =0<sup>_−_1∆</sup><sup>_k|Hk|≤_2 ∑︁</sup> _v∈V_ ( _G_ )<sup>_dG_(</sup><sup>_v_)=4</sup><sup>_m_.</sup> Applying Lemma 2.4(4a) at _x_ 0 = log2(4∆0) _≥_ 127 _≥_ 4 and dividing by 4 gives<sup>∑︁</sup><sup>_r_</sup> _k_ =0 ∆ _Lkk_<sup>_≤_</sup><sup><u>6∆</u></sup> _Lr_<sup>_<u>r</u>_.</sup> Since _u ↦→_ _<u>u</u> >_ 0) and ∆ _L−_ 1 _< n_ , we log2(4 _u_ )<sup>isstrictlyincreasingon[1</sup><sup>_, ∞_)(derivativelog</sup> (log<sup><u>2(4</u></sup><sup>_u_</sup> 2<sup><u>)</u></sup> (4<sup>_−_</sup> _u_<sup>1</sup> ))<sup>_<u>/</u>_ln 22</sup> obtain<sup>∑︁</sup><sup>_L_</sup> _k_ =0<sup>_−_1</sup> ∆ _Lkk_<sup>_≤_6∆</sup> _LL_<sup>_<u>L</u>_</sup> _−_<sup>_−_</sup> 1<sup><u>1</u></sup><sup>_<_</sup> log62 _<u>n</u>_ (4 _n_ )<sup>.</sup> 

**Lemma 3.4.** _Under the hypotheses and notation of Lemma 3.3, fix p ∈{_ 0 _, . . . , L −_ 1 _}. Let T_ [∆ _p_ ] _be the tree of Lemma 3.1(1b) at threshold_ ∆ _p (identifying each contracted vertex xC with C ∈_ Comp( _G_ [ _Bp_ ]) _), and let T_ core<sup>(</sup><sup>_p_):=</sup><sup>_T_</sup> core<sup>[∆</sup> _p_<sup>]</sup><sup>_beobtainedfromT_[∆</sup> _p_<sup>]</sup><sup>_bydeletingallnon-bridge_</sup> _leaves C ∈_ Comp( _G_ [ _Bp_ ]) _with_ deg _T_ ( _C_ ) = 1 _, so V_ ( _T_ core<sup>(</sup><sup>_p_)) =</sup><sup>_H_</sup> _p_<sup>_⊔B_</sup> ∆ _p_<sup>_.Define_</sup> 



<!-- Start of picture text -->
L iso p := {︁ v ∈ Hp :  ∃ q ∈{p  + 1 , . . . , L − 1 } with {v} ∈Pq iso}︁ , Tp ∗ := T core  ( p ) − L iso p .<br><!-- End of picture text -->

_Then:_ 

- _(1) L_<sup>iso</sup> _p is an independent set of G with NG_ ( _L_<sup>iso</sup> _p_<sup>)</sup><sup>_⊆Hp\ L_iso</sup> _p_<sup>_;everyv∈L_iso</sup> _p is a leaf of T_ core<sup>(</sup><sup>_p_)</sup> _distinct from the root r_ 0 _∈ UL−_ 1 _. Hence Tp_<sup>_∗isaconnectedtreerootedatr_0</sup><sup>_onvertexset_</sup> ( _Hp \ L_<sup>iso</sup> _p_<sup>)</sup><sup>_⊔B_</sup> ∆ _p_<sup>_,with|E_(</sup><sup>_T_</sup> _p_<sup>_∗_)</sup><sup>_| ≤_2</sup><sup>_|Hp| −_2</sup><sup>_._</sup> 

- _(2) Every child edge e_ = _{u, z} of Tp_<sup>_∗leavingu ∈Uq\ L_iso</sup> _p (p ≤ q ≤ L −_ 1 _) corresponds to a unique T -child edge eT_ = _{u, x} of one of two disjoint types:_ 

   - Type (b): _x ∈ Hq or x ∈ V_ ( _C_ ) _for some C ∈B_ ∆ _q . For each q ∈{p, . . . , L −_ 1 _}, at most_ 2 _|Hq| −_ 2 _Type (b) child edges leave Uq \ L_<sup>iso</sup> _p_<sup>_._</sup> 

19 

- Type (a): _x ∈ V_ ( _C_ ) _for some C ∈_ Comp( _G_ [ _Bq_ ]) _with_ deg _T_ ( _C_ ) = 1 _. This occurs only for q ≥ p_ + 1 _, and the map e ↦→ C is a bijection from the Type (a) child edges leaving Uq \ L_<sup>iso</sup> _p onto Pq_<sup>(</sup><sup>_p_)</sup><sup>_,≥_2</sup> _._ 

_Consequently,_<sup>∑︁</sup><sup>_L_</sup> _q_ =<sup>_−_</sup> _p_<sup>1</sup> +1 ∑︁ _T ∈Fq_<sup>(</sup><sup>_p_)</sup><sup>_,≥_2</sup> _w_ ˜ _T_ =<sup>∑︁</sup><sup>_L_</sup> _q_ =<sup>_−_</sup> _p_<sup>1</sup> +1<sup>_|P_</sup> _q_<sup>(</sup><sup>_p_)</sup><sup>_,≥_2</sup> _| ≤|E_ ( _Tp_<sup>_∗_)</sup><sup>_| ≤_2</sup><sup>_|Hp| −_2</sup><sup>_._</sup> 

- _(3) For each q ∈{p_ + 1 _, . . . , L −_ 1 _} and each T ∈Fq_<sup>(</sup><sup>_p_)</sup> _, fix one base component C_ 0 _,T ∈Pq_ ( _T_ ) _and, for every C ∈Pq_ ( _T_ ) _, one λq-preserving isomorphism ιC_ : _C_ 0 _,T −→∼ C with ιC_ 0 _,T_ = id _V_ ( _C_ 0 _,T_ ) _, and define the canonical isomorphism C_ 1 _→ C_ 2 _(C_ 1 _, C_ 2 _∈Pq_ ( _T_ ) _) by ιC_ 2 _◦ ι_<sup>_−_</sup> _C_ 1<sup>1</sup><sup>_.LetA_</sup> _q_<sup>(</sup><sup>_p_)</sup> _≤_ Aut( _G_ ) _be the subgroup of automorphisms acting on each Pq_ ( _T_ ) _(T ∈Fq_<sup>(</sup><sup>_p_)</sup><sup>_)bypermutingits_</sup> _components via these canonical isomorphisms while fixing V_ ( _G_ ) _\_<sup>⋃︁</sup> _C∈Pq_<sup>(</sup><sup>_p_)</sup> _V_ ( _C_ ) _pointwise (so A_<sup>(</sup> _q_<sup>_p_)</sup> _∼_ = ∏︁ _T ∈Fq_<sup>(</sup><sup>_p_)</sup> Sym( _Pq_ ( _T_ )) _has order_<sup>∏︁</sup> _T ∈Fq_<sup>(</sup><sup>_p_)</sup> _w_ ˜ _T_ ! _). Then the product-restriction map_ 



<!-- Start of picture text -->
Ψ :  A ( L p − ) 1 × A ( L p − ) 2 ×· · ·× A ( p p +1 ) −→ Aut( G ) |H p , ( gL− 1 , . . . , gp +1) ↦−→ ( gL− 1 ◦· · ·◦ gp +1) |Hp<br><!-- End of picture text -->

_is injective, and therefore_ 



<!-- Start of picture text -->
L− 1<br>Aut( G ) |Hp ≥ ∏︂ ∏︂ w ˜ T  ! .<br>q = p +1 T ∈Fq ( p )<br><!-- End of picture text -->

_Proof._ (1) For _v ∈ L_<sup>iso</sup> _p_ with _{v} ∈Pq_<sup>iso</sup> ( _q ≥ p_ + 1), _{v}_ is isolated in _G_ [ _Bq_ ] with deg _T_ ( _{v}_ ) = 1 and _u_ ( _{v}_ ) _∈ Uq_ . Thus _NG_ ( _v_ ) _⊆ Hq ⊆ Hp_ , so _v_ has no neighbors in _Bp_ and _dT_ ( _v_ ) = 1; since _r_ 0 _∈ UL−_ 1 while _v ∈ Bq ⊆ V_ ( _G_ ) _\UL−_ 1, _v_ is a non-root leaf of _T_ core<sup>(</sup><sup>_p_).If</sup><sup>_v, v′∈L_iso</sup> _p_ satisfy _{v} ∈Pq_<sup>iso</sup><sup>_, {v′} ∈P_</sup> _q_<sup>iso</sup><sup>_′_</sup> with _q ≤ q_<sup>_′_</sup> , then _v ∈ Bq ⊆ Bq′_ whereas _NG_ ( _v_<sup>_′_</sup> ) _⊆ Hq′_ , so _{v, v_<sup>_′_</sup> _} ∈/ E_ ( _G_ ). Hence _L_<sup>iso</sup> _p_ is independent and _NG_ ( _L_<sup>iso</sup> _p_<sup>)</sup><sup>_⊆Hp\ L_iso</sup> _p_<sup>.Deletingnon-rootleavesfrom</sup><sup>_T_(</sup> core<sup>_p_)leavesaconnectedtree</sup><sup>_T ∗_</sup> _p_<sup>rootedat</sup> _r_ 0, with _|E_ ( _Tp_<sup>_∗_)</sup><sup>_| ≤|E_(</sup><sup>_T_</sup> core<sup>(</sup><sup>_p_))</sup><sup>_| ≤_2</sup><sup>_|H_</sup> _p_<sup>_| −_2byLemma3.1(1b).</sup> (2) Because _T_ [ _V_ ( _D_ )] is connected for each _D ∈_ Comp( _G_ [ _Bp_ ]) and _T_ is acyclic, contracting each _T_ [ _V_ ( _D_ )] preserves the rooted parent-child orientation relative to _r_ 0 _∈ Hp \ L_<sup>iso</sup> _p_ and pairs each child edge _e_ = _{u, z}_ of _u ∈ Uq \ L_<sup>iso</sup> _p_ in _Tp_<sup>_∗_withaunique</sup><sup>_T_-childedge</sup><sup>_eT_=</sup><sup>_{u, x}_(</sup><sup>_x_=</sup><sup>_z_if</sup><sup>_z∈Hp\ L_iso</sup> _p_<sup>,</sup> or _x ∈ V_ ( _D_ ) if _z_ = _D ∈B_ ∆ _p_ ). By Lemma 3.1(1b) at threshold ∆ _q_ , at most 2 _|Hq| −_ 2 Type (b) edges leave _Uq \ L_<sup>iso</sup> _p ⊆ Hq_ . 

For a Type (a) child edge _e_ = _{u, z}_ leaving _u ∈ Uq \ L_<sup>iso</sup> _p_<sup>,</sup><sup>_eT_=</sup><sup>_{u, x}_istheunique</sup><sup>_T_-edge</sup> exiting _C ∈_ Comp( _G_ [ _Bq_ ]) ( _x ∈ V_ ( _C_ ), deg _T_ ( _C_ ) = 1), so _u_ = _u_ ( _C_ ) _∈ Uq_ and _C ∈Pq_ . Since non-bridges of _G_ [ _Bp_ ] are deleted in _T_ core<sup>(</sup><sup>_p_),</sup><sup>_q≥p_+1.If</sup><sup>_x ∈H_</sup> _p_<sup>,then</sup><sup>_x ∈V_(</sup><sup>_C_)</sup><sup>_∩H_</sup> _p̸_<sup>=</sup><sup>_∅_;if</sup><sup>_x ∈V_(</sup><sup>_D_)</sup> for _D ∈B_ ∆ _p_ , then _V_ ( _D_ ) _⊆ V_ ( _C_ ) (as _Bp ⊆ Bq_ ) and a second _T_ -edge exiting _D_ cannot exit _C_ (as deg _T_ ( _C_ ) = 1), so its _Hp_ -endpoint lies in _V_ ( _C_ ) _∩ Hp̸_ = _∅_ . Moreover, _|V_ ( _C_ ) _| ≥_ 2, or else _C_ = _{x}_ would force _x ∈ Hp_ and _{x} ∈Pq_<sup>iso,contradicting</sup><sup>_z_=</sup><sup>_x∈/L_iso</sup> _p_<sup>.Thus</sup><sup>_C∈P_</sup> _q_<sup>(</sup><sup>_p_)</sup><sup>_,≥_2</sup> , and _e ↦→ C_ is injective since _eT_ is the unique _T_ -edge exiting _C_ . 

Conversely, let _C ∈Pq_<sup>(</sup><sup>_p_)</sup><sup>_,≥_2</sup> ( _q ≥ p_ + 1), and let _eT_ = _{u, x}_ ( _u_ = _u_ ( _C_ ) _∈ Uq, x ∈ V_ ( _C_ )) be the unique _T_ -edge exiting _C_ (a _T_ -child edge of _u_ by Lemma 3.1(1c)). Here _u ∈/ L_<sup>iso</sup> _p_ because any _v ∈ Uq ∩ L_<sup>iso</sup> _p_ satisfies _{v} ∈Pq_<sup>iso</sup><sup>_′_</sup> for some _q_<sup>_′_</sup> _> q_ and is a leaf of _T_ whose sole _T_ -neighbor lies in _Uq′ ⊆ Hq_ +1, not in _Bq_ . If _x ∈ Hp_ , then _x ∈/ L_<sup>iso</sup> _p_ (if _{x} ∈Pq_<sup>iso</sup><sup>_′_,then</sup><sup>_x_isa</sup><sup>_T_-leafwithsole</sup> _T_ -neighbor _u_ ( _{x}_ ) _∈ Uq′_ , forcing _u_ ( _{x}_ ) = _u_ , _q_<sup>_′_</sup> = _q_ , _NG_ ( _x_ ) _⊆ Hq_ , and _C_ = _{x}_ , contradicting _|V_ ( _C_ ) _| ≥_ 2), so _e_ = _{u, x} ∈ E_ ( _Tp_<sup>_∗_)mapsto</sup><sup>_C_.If</sup><sup>_x∈Bp_,let</sup><sup>_D∈_Comp(</sup><sup>_G_[</sup><sup>_Bp_])contain</sup><sup>_x_,so</sup> _V_ ( _D_ ) _⊆ V_ ( _C_ ); since _T_ [ _V_ ( _C_ )] spans _C_ and _V_ ( _C_ ) _∩ Hp̸_ = _∅_ , the first edge along the _T_ [ _V_ ( _C_ )]-path 

20 

from _x_ to _V_ ( _C_ ) _∩ Hp_ leaving _V_ ( _D_ ) is a _T_ -edge exiting _D_ distinct from _eT_ (as _u ∈/ V_ ( _C_ )), giving deg _T_ ( _D_ ) _≥_ 2, _D ∈B_ ∆ _p_ , and _e_ = _{u, D} ∈ E_ ( _Tp_<sup>_∗_)mappingto</sup><sup>_C_.</sup> 

(3) Note first that each canonical swap between _C_ 1 _, C_ 2 _∈Pq_ ( _T_ ) ( _T ∈Fq_<sup>(</sup><sup>_p_))liesinAut(</sup><sup>_G_)</sup> (components of _G_ [ _Bq_ ] are pairwise non-adjacent in _G_ and all external edges go to _Hq_ , which is fixed pointwise), and coherence ( _ιC_ 3 _◦ ι_<sup>_−_</sup> _C_ 2<sup>1)</sup><sup>_◦_(</sup><sup>_ιC_</sup> 2<sup>_◦ι−_</sup> _C_ 1<sup>1) =</sup><sup>_ιC_</sup> 3<sup>_◦ι−_</sup> _C_ 1<sup>1with</sup><sup>_ιC◦ι_</sup> _C_<sup>_−_1= id</sup><sup>_V_(</sup><sup>_C_)ensures</sup> _A_<sup>(</sup> _q_<sup>_p_)</sup> _∼_ = ∏︁ _T ∈Fq_<sup>(</sup><sup>_p_)</sup> Sym( _Pq_ ( _T_ )) and that every _τ ∈ Aq_<sup>(</sup><sup>_p_)</sup> _\ {_ id _V_ ( _G_ ) _}_ moves some _C ∈Pq_<sup>(</sup><sup>_p_)</sup> to a distinct component _τ_ ( _C_ ) _̸_ = _C_ . Suppose ( _gL−_ 1 _, . . . , gp_ +1) _̸_ = ( _hL−_ 1 _, . . . , hp_ +1) in _A_<sup>(</sup> _L_<sup>_p_</sup> _−_<sup>)</sup> 1<sup>_×· · ·×A_(</sup> _p_<sup>_p_</sup> +1<sup>)satisfy (</sup><sup>_gL−_1</sup><sup>_◦· · ·◦gp_+1)</sup><sup>_|H_</sup> _p_<sup>=</sup> ( _hL−_ 1 _◦· · · ◦ hp_ +1) _|Hp_ , and let _r_<sup>_∗_</sup> _∈{p_ + 1 _, . . . , L −_ 1 _}_ be the largest index with _gr_<sup>_∗_</sup> _̸_ = _hr_<sup>_∗_</sup> . Every element of Aut( _G_ ) stabilizes _Hp_ setwise, so canceling _gL−_ 1 _◦· · · ◦ gr_<sup>_∗_</sup> +1 = _hL−_ 1 _◦· · · ◦ hr_<sup>_∗_</sup> +1 and left-multiplying by _h_<sup>_−_</sup> _r_<sup>_∗_1on</sup><sup>_Hp_gives</sup> 



<!-- Start of picture text -->
(︁ τ ◦ gr∗− 1  ◦· · · ◦ gp +1)︁⃓⃓ Hp = (︁ hr∗− 1  ◦· · · ◦ hp +1)︁⃓⃓ Hp , τ :=  h − r ∗ 1 gr∗ ∈ A ( r p∗ ) \ { id V  ( G ) }.<br><!-- End of picture text -->

Pick _C ∈Pr_<sup>(</sup><sup>_∗p_)</sup> with _τ_ ( _C_ ) _̸_ = _C_ (so _V_ ( _τ_ ( _C_ )) _∩ V_ ( _C_ ) = _∅_ ) and pick _x ∈ V_ ( _C_ ) _∩ Hp_ . For any _i ∈{p_ + 1 _, . . . , r_<sup>_∗_</sup> _−_ 1 _}_ and _f ∈ A_<sup>(</sup> _i_<sup>_p_),everyvertexmovedby</sup><sup>_f_belongstosome</sup><sup>_D∈P_</sup> _i_<sup>(</sup><sup>_p_)</sup> and is mapped into _f_ ( _D_ ) _∈Pi_<sup>(</sup><sup>_p_)</sup> sharing the same _T_ -parent _u_ ( _D_ ) _∈ Ui ⊆ Br_<sup>_∗_</sup> (Lemma 3.1(1c)); since _V_ ( _D_ ) _∪{u_ ( _D_ ) _} ∪ V_ ( _f_ ( _D_ )) induces a connected subgraph of _G_ [ _Br_<sup>_∗_</sup> ], either _V_ ( _D_ ) _∪ V_ ( _f_ ( _D_ )) _⊆ V_ ( _C_ ) or ( _V_ ( _D_ ) _∪ V_ ( _f_ ( _D_ ))) _∩ V_ ( _C_ ) = _∅_ , whence _f_ ( _V_ ( _C_ )) = _V_ ( _C_ ). Evaluating the displayed identity at _x ∈ V_ ( _C_ ) _∩ Hp_ places the left-hand side in _V_ ( _τ_ ( _C_ )) and the right-hand side in _V_ ( _C_ ), a contradiction. 

## **4 Analytical Bounds for Shift-Invariant Polynomials** 

### **4.1 Charlier Integrals, Oscillatory Estimates, and Scale-Invariant Decay** 

For integers _d ≥_ 1 and _k ≥_ 0 and real parameters _λ >_ 0 and _r >_ 0, define the monic degree- _d_ Charlier polynomial _qd_ ( _x_ ) _∈_ R[ _x_ ] and scaled coefficient _Id,k_ ( _r_ ; _λ_ ) by 



<!-- Start of picture text -->
d<br>qd ( k ) ( −λ ) d−j k<br>:= ∑︂ , Id,k ( r ;  λ ) := qd ( k ) r d−k .<br>d ! j =0 ( d − j )! (︄ j )︄ d !<br><!-- End of picture text -->

Note that _qd_ ( _x_ ) = ( _x_ ) _d_ +<sup>∑︁</sup><sup>_d_</sup> _j_ =0<sup>_−_1</sup> ( _d−d_ <u>!</u> _j_ )!<sup>(</sup><sup>_−λ_)</sup><sup>_d−j_(︁</sup><sup>_x_</sup> _j_ )︁ is indeed monic of degree _d_ . For any _ρ_ ˜ _>_ 0, expanding the entire function _z ↦→ e_<sup>_−λz_</sup> (1 + _z_ )<sup>_k_</sup> =<sup>∑︁</sup><sup>_∞_</sup> _n_ =0<sup>_cnzn_(where</sup><sup>_cd_=</sup><sup>_qd_(</sup><sup>_k_)</sup><sup>_/d_!)uniformlyon</sup> the circle _z_ = _rρe_ ˜<sup>_iθ_</sup> ( _θ ∈_ [ _−π, π_ ]) and integrating against 21 _π_<sup>_z−d dθ_termbytermyieldstheexact</sup> integral representation 



<!-- Start of picture text -->
1<br>Id,k ( r ;  λ ) = ρ ˜ k−d e −λrρe ˜ iθ 1 + e−iθ e i ( k−d ) θ dθ ( ∀ ρ > ˜  0) . (4.1)<br>2 π ∫︂ −ππ (︄ ρr ˜ )︄ k<br><!-- End of picture text -->

**Lemma 4.1.** _The following analytical estimates hold: (1)_ (Small- _d_ Charlier bound.) _Let r ≥_ 4 _and let d be an integer with_ 1 _≤ d ≤_ 2<sup>_<u>r</u>−_1</sup><sup>_.Forλ_:=</sup> 2<sup><u>1</u></sup> _r_<sup>_,_</sup> 



<!-- Start of picture text -->
Id,k ( r ;  λ ) ≤ 1  − 11 24 d r ≤ exp (︃ − 11 24 d r )︃ for all k ∈ Z ≥ 0 .<br><!-- End of picture text -->

_(2)_ (Second-derivative van der Corput lemma and Bessel bound.) 

21 



<!-- Start of picture text -->
(a) Let a ≤ b, let ϕ ∈ C 2 ([ a, b ] ,  R) satisfy |ϕ ′′ ( θ ) | ≥ µ >  0 on [ a, b ] , and let a 0 ∈ C 1 ([ a, b ] ,  C) .<br>Then<br>8 1<br>∫︂ ab a 0( θ ) e iϕ ( θ ) dθ ⃓ ≤ √ µ sup [ a,b ] |a 0 | + √ µ ∫︂ ab |a ′ 0 ( θ ) | dθ.<br><!-- End of picture text -->

   - _(b) For Ju_ ( _x_ ) := 21 _π_ ∫︁ _−ππ_<sup>_e−ix_sin</sup><sup>_θ_+</sup><sup>_iuθ dθ(u ∈_Z</sup><sup>_, x ∈_R</sup><sup>_), we have |Ju_(</sup><sup>_x_)</sup><sup>_| ≤_</sup> _~~√~~_ <u>12</u><sup>_for all u ∈_Z</sup><sup>_\{_0</sup><sup>_}_</sup> _and x ∈_ R _, and |J_ 0( _x_ ) _| <_ 0 _._ 889 _for all x ≥_ 0 _._ 99 _._ 

- _(3)_ (Uniform Charlier bounds for _λ_ = _d/r_<sup>2</sup> _≤_ 0 _._ 01.) _Let r ≥_ 40 _and d ≥_ 1 _satisfy λ_ := _r_<sup>_<u>d</u>_</sup><sup><u>2</u></sup><sup>_≤_0</sup><sup>_._01</sup><sup>_,_</sup> _and put M_ :=<sup>_<u>d</u>_</sup> _r_<sup>=</sup><sup>_λr.Then:_</sup> 



<!-- Start of picture text -->
(a) Whenever |k − d| >  3 M , |Id,k ( r ;  λ ) | ≤ e 0 . 02+1 . 5 M − 0 . 64 |k−d| < e 0 . 02 − 0 . 42 M .<br>(b) Whenever M ≥ 1 , |Id,k ( r ;  λ ) | ≤ 3 . 5  M − 1 / 3 for all k ∈ Z ≥ 0 .<br>(c) Whenever r ≥ 10 5 and 2 r − 1  < d <  350 r, |Id,k ( r ;  λ ) | ≤ 0 . 903  < e− 0 . 097 for all k ∈ Z ≥ 0 .<br>Proof. (1) Here λr = 1 2 , d +1 r ≤ 1 2 , dλ  = 2 d r < 1 4 , and 1  − 11 24 d r >  1  − 11 48 = 37 48 >  0 . 77. Notice also that<br>e 1 / 4 <  1 . 3 (since ∑︁ ∞ m =0 4 m −m ! ≤ 1 + 4 1 + 32 1 ∑︁ ∞j =0 4 −j = 1 + 1 4 + 24 1 = 31 24 <  1 . 3).<br>• Case k =  d. Writing s  :=  d − j ∈{ 0 , . . . , d} , (︁ ds )︁ ≤ dss ! , and ( s !)2 ≥ 4  ·  9 s− 2 for s ≥ 2,<br><!-- End of picture text -->



<!-- Start of picture text -->
∑︂ d ( dλ ) s ≤ ( dλ )2 ∑︂ ∞ ≤ ( dλ ) 2 9 9 1<br>s =2 ( s !) 2 4 m =0 (︃ dλ 9 )︃ m 4(1  − 1 / 36) = 35 ( dλ )2 < 140 dλ < 12 dλ,<br>so 0  <  1  − 13 12 dλ < Id,d ( r ;  λ )  ≤ 1  − 11 12 dλ  = 1  − 11 24 d r ≤ exp( − 11 24 d r ).<br>• Case 0  ≤ k ≤ d − 1 . Put u  :=  d − k ≥ 1 and s  :=  k − j ∈{ 0 , . . . , k} . Using ( u  +  s )!  ≥ u ! s ! and<br>(︁ ks )︁ ≤ dss ! ,<br>Id,k ( r ;  λ ) ≤ ( λr ) u ∑︂ k ( dλ ) s ≤ 2 −u<br>u ! s =0 ( s !) 2 u ! edλ ≤ 1 2 e 1 / 4 < 0 . 65 < 37 48 .<br><!-- End of picture text -->

- _Case k_ = _d_ + _u (u ≥_ 1 _)._ For 0 _≤ j ≤ d_ , (︁ _d_ + _j u_ )︁ = (︁ _dj_ )︁∏︁ _uℓ_ =0 _−_ 1 _d_ + _<u>d</u>_ <u>+</u> _u−u−ℓ−ℓ j_<sup>_≤_</sup> (︁ _dj_ )︁∏︁ _uℓ_ =0 _−_ 1 _<u>d</u>_ <u>+</u> _u−u−ℓ_ _<u>ℓ</u> ≤_ (︁ _dj_ )︁( _d_ +1) _u_ . Putting _s_ := _d − j_ , 



<!-- Start of picture text -->
d ( dλ ) s<br>Id,d + u ( r ;  λ ) ≤ ∑︂ ≤ 1<br>(︃ d  + 1 r )︃ u s =0 ( s !) 2 2 e 1 / 4 < 0 . 65 < 37 48 .<br><!-- End of picture text -->

(2a) If _a_ = _b_ , the integral vanishes and the right-hand side is non-negative; assume _a < b_ . Since _ϕ_<sup>_′′_</sup> is continuous with _|ϕ_<sup>_′′_</sup> _| ≥ µ >_ 0, _ϕ_<sup>_′_</sup> is strictly monotone on [ _a, b_ ], so _|ϕ_<sup>_′_</sup> _|_ achieves its minimum on [ _a, b_ ] at a unique point _c ∈_ [ _a, b_ ]. Moreover, either _ϕ_<sup>_′_</sup> ( _c_ ) = 0 or _ϕ_<sup>_′_</sup> ( _c_ ) and _ϕ_<sup>_′_</sup> ( _θ_ ) _− ϕ_<sup>_′_</sup> ( _c_ ) have the same sign for all _θ ∈_ [ _a, b_ ] _\ {c}_ , whence _|ϕ_<sup>_′_</sup> ( _θ_ ) _|_ = _|ϕ_<sup>_′_</sup> ( _c_ ) _|_ + _|ϕ_<sup>_′_</sup> ( _θ_ ) _− ϕ_<sup>_′_</sup> ( _c_ ) _| ≥|ϕ_<sup>_′_</sup> ( _θ_ ) _− ϕ_<sup>_′_</sup> ( _c_ ) _| ≥ µ|θ − c|_ . Set _δ_ := _µ_<sup>_−_1</sup><sup>_/_2</sup> and split [ _a, b_ ] into _I_ 0 := [ _a, b_ ] _∩_ [ _c − δ, c_ + _δ_ ], _I−_ := [ _a, c − δ_ ], and _I_ + := [ _c_ + _δ, b_ ] (empty intervals contributing 0). Clearly _|_ ∫︁ _I_ 0<sup>_a_0</sup><sup>_eiϕ|≤_2</sup><sup>_δ_sup</sup> [ _a,b_ ]<sup>_|a_0</sup><sup>_|_=</sup> _~~√~~_ <u>2</u> _<u>µ</u>_<sup>sup[</sup><sup>_a,b_]</sup><sup>_|a_0</sup><sup>_|_.</sup> When _c_ + _δ ≤ b_ , on _I_ + we have _|ϕ_<sup>_′_</sup> _| ≥ µ_ ( _θ − c_ ) _≥_<sup>_~~√~~_</sup> _<u>µ</u>_ and 1 _/ϕ_<sup>_′_</sup> is monotone of constant sign (so ∫︁ _I_ +<sup>_|_</sup> _dθ_<sup>_<u>d</u>_(</sup> _ϕ_<sup>_<u>′</u>_</sup> <u>1(</u> _θ_ )<sup>)</sup><sup>_| dθ_=</sup><sup>_|_</sup> _ϕ_<sup>_<u>′</u>_</sup> <u>1(</u> _b_ )<sup>_−_</sup> _ϕ_<sup>_<u>′</u>_</sup> ( _c_ <u>1+</u> _δ_ )<sup>_| ≤_</sup> _~~√~~_ <u>1</u> _<u>µ</u>_<sup>),andintegratingbypartsvia</sup><sup>_eiϕ_=</sup> _iϕ_ <u>1</u><sup>_<u>′</u>_</sup> _dθ_<sup>_<u>d</u>_(</sup><sup>_eiϕ_)gives</sup> 



<!-- Start of picture text -->
|a ′ 0 ( θ ) | d 1<br>∫︂ I + a 0( θ ) e iϕ ( θ ) dθ ⃓ ≤ | | a ϕ 0 ′ ( ( b b ) ) | | + | | a ϕ 0 ′ ( ( c c  +  +  δ  δ ) ) | | + ∫︂ I + |ϕ ′ ( θ ) | dθ  + sup [ a,b ] |a 0 | ∫︂ I + dθ (︃ ϕ ′ ( θ ) )︃⃓⃓⃓⃓ dθ<br><!-- End of picture text -->

22 



<!-- Start of picture text -->
3<br>≤ |a 0 |  + 1 |a ′ 0 ( θ ) | dθ,<br>√ µ sup [ a,b ] √ µ ∫︂ I +<br><!-- End of picture text -->

and identically on _I−_ when _c − δ ≥ a_ . Summing over _I_ 0 _, I−, I_ + yields the bound. (2b) For _u ∈_ Z _\ {_ 0 _}_ and _f_ ( _θ_ ) := _e_<sup>_−ix_sin</sup><sup>_θ_</sup> , we have 21 _π_ ∫︁ _−ππ_<sup>_f_(</sup><sup>_θ_)</sup> _e_<sup>_−iuθ_</sup> _dθ_ = _Ju_ ( _x_ ) and likewise 21 _π_ ∫︁ _−ππ_<sup>_f_(</sup><sup>_θ_)</sup> _e_<sup>_iuθ_</sup> _dθ_ = _J−u_ ( _x_ ), so orthogonality of _e_<sup>_−iuθ_</sup> and _e_<sup>_iuθ_</sup> ( _−u̸_ = _u_ ) on [ _−π, π_ ] gives 



<!-- Start of picture text -->
1<br>0 ≤ f ( θ )  − Ju ( x ) e −iuθ − J−u ( x ) e iuθ ⃓⃓ 2 dθ = 1  −|Ju ( x ) | 2 −|J−u ( x ) | 2 .<br>2 π ∫︂ −ππ<br><!-- End of picture text -->

Substituting _θ ↦→ π − θ_ and using 2 _π_ -periodicity gives _J−u_ ( _x_ ) = ( _−_ 1)<sup>_u_</sup> _Ju_ ( _x_ ), so 2 _|Ju_ ( _x_ ) _|_<sup>2</sup> _≤_ 1, i.e., _|Ju_ ( _x_ ) _| ≤_ 1 _/_ _~~√~~_ 2. For _u_ = 0, expanding _e_<sup>_−ix_sin</sup><sup>_θ_</sup> uniformly gives _J_ 0( _x_ ) =<sup>∑︁</sup><sup>_∞_</sup> _k_ =0 <u>(</u> _−_ 1)<sup>_k_</sup> ( _k_ !)<sup><u>2</u>(</sup><sup>_x/_2)2</sup><sup>_k_,</sup> which satisfies _xJ_ 0<sup>_′′_(</sup><sup>_x_) +</sup><sup>_J_</sup> 0<sup>_′_(</sup><sup>_x_) +</sup><sup>_xJ_0(</sup><sup>_x_)=0.Hence</sup><sup>_E_(</sup><sup>_x_):=</sup><sup>_J_0(</sup><sup>_x_)2+</sup><sup>_J_</sup> 0<sup>_′_(</sup><sup>_x_)2satisfies</sup><sup>_E′_(</sup><sup>_x_)=</sup> 2 _J_ 0<sup>_′_(</sup><sup>_x_)(</sup><sup>_J_0(</sup><sup>_x_) +</sup><sup>_J_</sup> 0<sup>_′′_(</sup><sup>_x_)) =</sup><sup>_−_</sup> _x_<sup><u>2</u></sup><sup>_J_</sup> 0<sup>_′_(</sup><sup>_x_)2</sup><sup>_≤_0forall</sup><sup>_x >_0.At</sup><sup>_x_= 0</sup><sup>_._99,put</sup><sup>_y_:= (0</sup><sup>_._99</sup><sup>_/_2)2= 0</sup><sup>_._245025;</sup> <u>(</u> _−_ 1)<sup>_k_</sup> the alternating series for _J_ 0(0 _._ 99) and _−J_ 0<sup>_′_(0</sup><sup>_._99)=0</sup><sup>_._495 ∑︁</sup> _k_<sup>_∞_</sup> =0 _k_ !( _k_ +1)!<sup>_yk_havedecreasingterm</sup> magnitudes, so truncating at _k_ = 2 gives 0 _< J_ 0(0 _._ 99) _≤_ 1 _− y_ +<sup>_<u>y</u>_</sup> 4<sup>2</sup><sup>_<_0</sup><sup>_._77and0</sup><sup>_<−J_</sup> 0<sup>_′_(0</sup><sup>_._99)</sup><sup>_≤_</sup> 0 _._ 495(1 _−_<sup>_<u>y</u>_</sup> 2<sup>+</sup><sup>_<u>y</u>_</sup> 12<sup>2)</sup><sup>_<_0</sup><sup>_._437.Thusforall</sup><sup>_x≥_0</sup><sup>_._99,</sup><sup>_J_0(</sup><sup>_x_)2</sup><sup>_≤E_(</sup><sup>_x_)</sup><sup>_≤E_(0</sup><sup>_._99)</sup><sup>_<_0</sup><sup>_._772 + 0</sup><sup>_._4372=</sup> 0 _._ 783869 _<_ 0 _._ 790321 = 0 _._ 889<sup>2</sup> . 

(3a) Applying (4.1) with _ρ_ ˜ _∈{_ 1 _/_ 2 _,_ 2 _}_ (so _ρr_ ˜1<sup>_≤_</sup> 20<sup><u>1</u>)andln(1 +</sup><sup>_ξ_)</sup><sup>_≤ξ_(</sup><sup>_ξ> −_1),</sup> 



<!-- Start of picture text -->
k<br>ln⃓⃓ Id,k ( r ;  λ ) ≤ sup ( k − d ) ln ˜ ρ  +  M cos  θ  + k − d cos  θ  + .<br>θ∈ [ −π,π ] { (︃ ρ 1˜ − ρ ˜ )︃ ρr ˜ 2˜ ρ 2 r 2 }︃<br><!-- End of picture text -->

If _u_ := _k − d >_ 3 _M_ , take _ρ_ ˜ =<sup><u>1</u></sup> 2<sup>:</sup> 2˜ _ρd_<sup><u>2</u></sup> _r_<sup><u>2</u>= 2</sup><sup>_λ ≤_0</sup><sup>_._02andln 2</sup><sup>_−_</sup> 40<sup><u>2</u></sup><sup>_−_</sup> 16002<sup>_>_0</sup><sup>_._693</sup><sup>_−_0</sup><sup>_._05125</sup><sup>_>_0</sup><sup>_._64</sup> (Lemma 2.4(1)), giving ln _|Id,k| ≤_ 0 _._ 02 + 1 _._ 5 _M −_ 0 _._ 64 _u <_ 0 _._ 02 _−_ 0 _._ 42 _M_ . If _s_ := _d − k >_ 3 _M_ ( _k < d_ ), take _ρ_ ˜ = 2: 2˜ _ρk_<sup><u>2</u></sup> _r_<sup><u>2</u></sup><sup>_<_</sup><sup>_<u>λ</u>_</sup> 8<sup>_<_0</sup><sup>_._02andln 2</sup><sup>_−_</sup> 80<sup><u>1</u></sup><sup>_>_0</sup><sup>_._64,givingln</sup><sup>_|Id,k| ≤_0</sup><sup>_._02 + 1</sup><sup>_._5</sup><sup>_M−_0</sup><sup>_._64</sup><sup>_s <_</sup> 0 _._ 02 _−_ 0 _._ 42 _M_ . (3b) Assume _M ≥_ 1. If _|k − d| >_ 3 _M_ , (3a) gives _|Id,k| < e_<sup>0</sup><sup>_._02</sup><sup>_−_0</sup><sup>_._42</sup><sup>_M_</sup> _≤_ 3 _._ 5 _M_<sup>_−_1</sup><sup>_/_3</sup> (as _M_<sup>1</sup><sup>_/_3</sup> _e_<sup>0</sup><sup>_._02</sup><sup>_−_0</sup><sup>_._42</sup><sup>_M_</sup> decreases on [1 _, ∞_ ) and is _<_ 1 _<_ 3 _._ 5 at _M_ = 1). Assume _|u| ≤_ 3 _M_ , where _u_ := _k − d_ ; then _k ≤ d_ (1 +<sup><u>3</u></sup> _r_<sup>)</sup><sup>_≤_1</sup><sup>_._075</sup><sup>_d_.Take</sup><sup>_ρ_˜=1in(4.1);since1</sup><sup>_/r≤_1</sup><sup>_/_40</sup><sup>_<_1,expanding</sup> ln(1 +<sup>_<u>e−</u>_</sup> _r_<sup>_iθ_) =∑︁</sup> _m_<sup>_∞_</sup> =1 <u>(</u> _−mr_ 1)<sup>_mm−_1</sup> _e_<sup>_−imθ_</sup> writes the integrand as _a_ 0( _θ_ ) _e_<sup>_iϕ_(</sup><sup>_θ_)</sup> with _a_ 0( _θ_ ) _>_ 0, 



<!-- Start of picture text -->
∞ ( − 1) m− 1<br>ln  a 0( θ ) = u r cos  θ  +  k ∑︂ mr m cos( mθ ) ,<br>m =2<br>∞ ( − 1) m<br>ϕ ( θ ) = uθ − 2 M  sin  θ − u r sin  θ  +  k ∑︂ mr m sin( mθ ) .<br>m =2<br><!-- End of picture text -->

Using _|u|/r ≤_ 3 _λ_ , _k/r_<sup>2</sup> _≤_ 1 _._ 075 _λ_ ,<sup>∑︁</sup><sup>_∞_</sup> _m_ =2 _mr_<sup>_<u>m</u>_</sup> <u>1</u><sup>_<u>−</u>_</sup><sup><u>2</u></sup><sup>_≤_</sup> 2(1 _−_ <u>11</u> _/_ 40)<sup>_<_0</sup><sup>_._52,and∑︁</sup> _m_<sup>_∞_</sup> =2<sup>_r−_(</sup><sup>_m−_2)</sup><sup>_≤_</sup><sup><u>40</u></sup> 39<sup>_<_</sup> 1 _._ 03, we get _|_ ln _a_ 0( _θ_ ) _| <_ 3 _._ 6 _λ ≤_ 0 _._ 036, so _a_ 0( _θ_ ) _< e_<sup>0</sup><sup>_._036</sup> _<_ 1 _._ 04 (as _e_<sup>_x_</sup> _<_ 1 + 1 _._ 1 _x_ on (0 _,_ 0 _._ 05]), and _|a_<sup>_′_</sup> 0<sup>(</sup><sup>_θ_)</sup><sup>_/a_0(</sup><sup>_θ_)</sup><sup>_|<_4</sup><sup>_._2</sup><sup>_λ≤_0</sup><sup>_._042,so</sup><sup>_|a′_</sup> 0<sup>(</sup><sup>_θ_)</sup><sup>_|<_1</sup><sup>_._04</sup><sup>_·_0</sup><sup>_._042</sup><sup>_<_0</sup><sup>_._044.Byinductionon</sup><sup>_m≥_1,</sup> _|_ sin( _mθ_ ) _| ≤ m|_ sin _θ|_ ; since<sup>∑︁</sup><sup>_∞_</sup> _m_ =2 _r_<sup>_<u>m</u>_</sup> _<u>m</u>_<sup>_<u>−</u>_2</sup><sup><u>2</u></sup><sup>_≤_</sup> 1 _−_ 94 _/_ 160<sup>=</sup> 151<sup><u>640</u></sup><sup>_<_4</sup><sup>_._24(using</sup><sup>_m_2</sup><sup>_≤_4(9</sup><sup>_/_4)</sup><sup>_m−_2forall</sup> _m ≥_ 2), we have _|ϕ_<sup>_′′_</sup> ( _θ_ ) _−_ 2 _M_ sin _θ| ≤_ (3 + 1 _._ 075 _·_ 4 _._ 24) _λ|_ sin _θ| <_ 7 _._ 6 _λ|_ sin _θ| ≤_ 0 _._ 19 _M |_ sin _θ|_ , whence _|ϕ_<sup>_′′_</sup> ( _θ_ ) _| ≥_<sup><u>3</u></sup> 2<sup>_M|_sin</sup><sup>_θ|_.</sup> 

Put _ε_ := _M_<sup>_−_1</sup><sup>_/_3</sup> _∈_ (0 _,_ 1] _⊂_ (0 _, π/_ 2) and split [ _−π, π_ ] into _J_ + := [ _ε, π − ε_ ], _J−_ := [ _−π_ + _ε, −ε_ ], and their complement of measure 4 _ε_ . By Lemma 2.4(1) ( _π >_ 3 _._ 11 and _π <_ 3 _._ 15, so 3 _π >_ 9 _._ 33 _>_ 3 _._ 05<sup>2</sup> ), 

23 

the complement contributes _≤_ 2<sup><u>4</u></sup> _π_<sup>_<u>ε</u>·_1</sup><sup>_._04</sup><sup>_<_</sup><sup><u>2</u></sup> 3<sup>_<u>.</u>_</sup> _._<sup><u>08</u></sup> 11<sup>_M−_1</sup><sup>_/_3</sup><sup>_<_0</sup><sup>_._67</sup><sup>_M−_1</sup><sup>_/_3.On</sup><sup>_J_+</sup><sup>_∪J−_,concavityofsinon</sup> [0 _, π/_ 2] gives _|_ sin _θ| ≥_ sin _ε ≥ π_<sup><u>2</u></sup><sup>_ε_,so</sup><sup>_|ϕ′′_(</sup><sup>_θ_)</sup><sup>_| ≥_</sup> _π_<sup><u>3</u></sup><sup>_M_2</sup><sup>_/_3=:</sup><sup>_µ_.ApplyingPart(2a)to</sup><sup>_J_+and</sup><sup>_J−_gives</sup> 



<!-- Start of picture text -->
1<br>≤ 16  ·  1 . 04 + 2 π ·  0 . 044 M − 1 / 3<br>2 π ∫︂ J + ∪J− a 0( θ ) e iϕ ( θ ) dθ ⃓ 2 √ 3 π<br>< 16 . 64 + 0 . 088  ·  3 . 15 M − 1 / 3 < 2 . 78  M − 1 / 3 ,<br>2  ·  3 . 05<br><!-- End of picture text -->

and (0 _._ 67 + 2 _._ 78) _M_<sup>_−_1</sup><sup>_/_3</sup> = 3 _._ 45 _M_<sup>_−_1</sup><sup>_/_3</sup> _<_ 3 _._ 5 _M_<sup>_−_1</sup><sup>_/_3</sup> . (3c) Assume _r ≥_ 10<sup>5</sup> and 2<sup>_<u>r</u>−_1</sup><sup>_< d <_350</sup><sup>_r_,so</sup><sup>_M∈_(0</sup><sup>_._499</sup><sup>_,_350)and</sup><sup>_λ <_3</sup><sup>_._5</sup><sup>_×_10</sup><sup>_−_3</sup><sup>_<_0</sup><sup>_._01.If</sup> _|u| >_ 1100 ( _u_ := _k − d_ ), then _|u| >_ 3 _M_ and (3a) gives _|Id,k| ≤ e_<sup>0</sup><sup>_._02+525</sup><sup>_−_704</sup> = _e_<sup>_−_178</sup><sup>_._98</sup> _<_ 0 _._ 903. If _|u| ≤_ 1100, then _k <_ 350 _r_ + 1100 _<_ 350 _._ 02 _r_ ; at _ρ_ ˜ = 1, the integrand of (4.1) is _e_<sup>_−i_(2</sup><sup>_M_) sin</sup><sup>_θ_+</sup><sup>_iuθ_</sup> _e_<sup>_E_(</sup><sup>_θ_)</sup> <u>(</u> _−_ 1)<sup>_m−_1</sup> <u>350</u> _<u>.</u>_ <u>02</u> with _E_ ( _θ_ ) :=<sup>_<u>u</u>_</sup> _r_<sup>_e−iθ_+</sup><sup>_k_∑︁</sup> _m_<sup>_∞_</sup> =2 _mr_<sup>_<u>m</u>_</sup> _e_<sup>_−imθ_</sup> satisfying _|E_ ( _θ_ ) _| ≤_<sup><u>1100</u></sup> _r_ + 2 _r_ (1 _−_ 10<sup>_<u>−</u>_</sup><sup><u>5</u></sup> )<sup>_<_</sup><sup><u>1276</u></sup> _r <_ 0 _._ 013. Since _|e_<sup>_z_</sup> _−_ 1 _| ≤|z|e_<sup>_|z|_</sup> gives _|e_<sup>_E_(</sup><sup>_θ_)</sup> _−_ 1 _| <_ 0 _._ 013 _·_ 1 _._ 02 _<_ 0 _._ 014 and 2 _M >_ 0 _._ 998 _>_ 0 _._ 99, Part (2b) yields _|Id,k_ ( _r_ ; _λ_ ) _| ≤|Ju_ (2 _M_ ) _|_ + 0 _._ 014 _<_ 0 _._ 889 + 0 _._ 014 = 0 _._ 903 = 1 _−_ 0 _._ 097 _< e_<sup>_−_0</sup><sup>_._097</sup> . 

**Theorem 4.2.** _Let M ≥_ 1 _, N_ 0 _≥_ 1 _, and t ≥_ 1 _be integers, let_ 



<!-- Start of picture text -->
P ( y 1 , . . . , yM ) = ∑︂ cuy u ∈ C[ y 1 , . . . , yM ]<br>u∈ Z M<br>≥ 0<br>|u| = N 0<br><!-- End of picture text -->

_be a homogeneous shift-invariant polynomial of degree N_ 0 _, and let v_ 0 = ( _d_ 1 _, . . . , dM_ ) _∈_ Z<sup>_M_</sup> _≥_ 0<sup>_satisfy_</sup> _|v_ 0 _|_ = _N_ 0 _and_ max1 _≤i≤M di ≤ t. Put S_ 0 := _{i ∈_ [ _M_ ] : _di ≥_ 1 _}._ 

_(1)_ (Duality and Lagrangian criterion.) _For every polynomial R ∈_ C[ _x_ 1 _, . . . , xM_ ] _of total degree < N_ 0 _,_<sup>∑︁</sup> _|u|_ = _N_ 0<sup>_cuR_(</sup><sup>_u_) = 0</sup><sup>_.Consequently,foreveryfamilyofmonicpolynomialsq_(</sup><sup>_i_)</sup><sup>_∈_C[</sup><sup>_x_]</sup><sup>_of_</sup> _<u>q</u>_<sup>(</sup><sup>_i_)</sup> <u>(</u> _ui_ <u>)</u> _degree di (i ∈ S_ 0 _), cv_ 0 =<sup>∑︁</sup> _|u|_ = _N_ 0<sup>_cu_</sup> ∏︁ _i∈S_ 0 _di_ ! _; if r ≥_ 1 _and γdi >_ 0 _satisfy_<sup>_<u>|q</u>_(</sup><sup>_i_</sup> _d_<sup>)</sup> _i_<sup><u>(</u></sup> !<sup>_k_</sup><sup><u>)</u></sup><sup>_<u>|</u>_</sup> _r_<sup>_di−k_</sup> _≤ γdi for all k ∈_ Z _≥_ 0 _and i ∈ S_ 0 _, then |cv_ 0 _| ≤_ (<sup>∏︁</sup> _i∈S_ 0<sup>_γd_</sup> _i_<sup>)</sup><sup>_∥P∥_1</sup><sup>_._</sup> 

_(2)_ (Scale-invariant _ℓ_ 1-decay.) _Unconditionally over_ C _,_ 



<!-- Start of picture text -->
|cv 0 | ≤ ( t  + 1) − 200 N 0  t ∥P ∥ 1 ,<br><!-- End of picture text -->

_and hence whenever cv_ 0 _̸_ = 0 _, N_ 0 _≤_ log2002( _t_ +1) _<u>t</u>_<sup>log2(</sup><sup>_<u>∥</u>_</sup> _|c_<sup>_P_</sup> _v_<sup>_<u>∥</u>_</sup> 0<sup><u>1</u></sup> _|_<sup>)</sup><sup>_.Whent_= 1</sup><sup>_,thisstrengthensto_</sup> 



<!-- Start of picture text -->
3<br>|cv 0 | ≤ ∥P ∥ 1 .<br>2<br>(︄ √ )︄ N 0<br><!-- End of picture text -->

_Proof._ (1) For every multi-index _r ∈_ Z<sup>_M_</sup> _≥_ 0<sup>with</sup><sup>_|r| < N_0,</sup><sup>_∂rP_ishomogeneousofdegree</sup><sup>_N_0</sup><sup>_−|r| ≥_1</sup> and shift-invariant, so<sup>∑︁</sup> _|u|_ = _N_ 0<sup>_cu_</sup> ∏︁ _Mi_ =1<sup>(</sup><sup>_ui_)</sup><sup>_r_</sup> _i_<sup>=(</sup><sup>_∂rP_)(</sup><sup>**1**)=(</sup><sup>_∂rP_)(</sup><sup>**0**)=0.Since</sup><sup>_{_∏︁</sup><sup>_M_</sup> _i_ =1<sup>(</sup><sup>_xi_)</sup><sup>_r_</sup> _i_<sup>:</sup> _|r| < N_ 0 _}_ spans all polynomials of total degree _< N_ 0, we obtain<sup>∑︁</sup> _|u|_ = _N_ 0<sup>_cuR_(</sup><sup>_u_)=0whenever</sup> _<u>q</u>_<sup>(</sup><sup>_i_)</sup> <u>(</u> _xi_ <u>)</u> deg _R < N_ 0. Setting _Q_ ( _x_ ) :=<sup>∏︁</sup> _i∈S_ 0 _di_ ! and _Bv_ 0( _x_ ) :=<sup>∏︁</sup> _i∈S_ 0 (︁ _xdii_ )︁, both have total degree _N_ 0 and identical degree- _N_ 0 homogeneous part<sup>∏︁</sup> _i∈S_ 0 _xd_<sup>_di_</sup> _<u>ii</u>_ !<sup>,sodeg(</sup><sup>_Q −Bv_0)</sup><sup>_<N_0.For</sup><sup>_u∈_Z</sup> _≥_<sup>_M_</sup> 0<sup>with</sup> _|u|_ = _N_ 0, _Bv_ 0( _u_ ) = **1** _{u_ = _v_ 0 _}_ (since _ui ≥ di_ on _S_ 0 and<sup>∑︁</sup> _i_<sup>_M_</sup> =1<sup>_ui_=</sup><sup>_N_0=∑︁</sup> _i∈S_ 0<sup>_di_force</sup><sup>_u_=</sup><sup>_v_0),</sup> whence _cv_ 0 =<sup>∑︁</sup> _|u|_ = _N_ 0<sup>_cuBv_</sup> 0<sup>(</sup><sup>_u_) =∑︁</sup> _|u|_ = _N_ 0<sup>_cuQ_(</sup><sup>_u_).UndertheLagrangianboundwith</sup><sup>_r≥_1,every</sup> 

24 

- _|u|_ = _N_ 0 has<sup>∑︁</sup> _i∈S_ 0<sup>(</sup><sup>_ui −di_)</sup><sup>_≤_0,so</sup><sup>_|Q_(</sup><sup>_u_)</sup><sup>_|_=</sup><sup>_r_</sup> ∑︁ _i∈S_ 0<sup>(</sup><sup>_ui−di_) ∏︁</sup> _i∈S_ 0<sup>(</sup><sup>_<u>|q</u>_(</sup><sup>_i_</sup> _d_<sup>)(</sup> _i_<sup>_u_</sup> !<sup>_<u>i</u>_</sup><sup><u>)</u></sup><sup>_<u>|</u>_</sup> _r_<sup>_di−ui_</sup> ) _≤_<sup>∏︁</sup> _i∈S_ 0<sup>_γd_</sup> _i_<sup>and</sup> _|cv_ 0 _| ≤_ (<sup>∏︁</sup> _i∈S_ 0<sup>_γd_</sup> _i_<sup>)</sup><sup>_∥P∥_1.</sup> (2) For _t_ = 1, every _i ∈ S_ 0 has _di_ = 1; take _q_<sup>(</sup><sup>_i_)</sup> ( _x_ ) = _x−_<sup><u>1</u></sup> 2<sup>and</sup><sup>_r_=</sup> _~~√~~_ 3. For _f_ ( _k_ ) := _|k−_<sup><u>1</u></sup> 2<sup>_|_(</sup> _~~√~~_ 3)<sup>1</sup><sup>_−k_</sup> _~~<u>√</u>~~_ <u>3</u> = <u>2</u> _<u>k</u>_ <u>+1 5</u> 

- ( _k ∈_ Z _≥_ 0), we have _f_ (0) = _f_ (2) = 2<sup>,</sup><sup>_f_(1)=</sup><sup><u>1</u></sup> 2<sup>,and</sup><sup>_<u>f</u>_</sup><sup><u>(</u></sup> _f_<sup>_k_</sup> (<sup><u>+</u></sup> _k_ )<sup>1)</sup> (2 _k−_ 1) _~~√~~_ 3<sup>_≤_</sup> 3 _~~√~~_ 3<sup>_<_1for</sup><sup>_k≥_2(as</sup> _~~<u>√</u>~~_ <u>3</u> _~~<u>√</u>~~_ <u>3</u> 

- 25 _<_ 27), so _γ_ 1 = 2<sup>and</sup><sup>_|cv_0</sup><sup>_| ≤_(</sup> 2<sup>)</sup><sup>_N_0</sup><sup>_∥P∥_1.</sup> For general _t ≥_ 1, by Part (1) with Charlier polynomials _q_<sup>(</sup><sup>_i_)</sup> = _qdi_ (parameter _λdi >_ 0), it suffices _<u>d</u>_ 

- 200 _t_ 

- to exhibit _r ≥_ 4 (depending only on _t_ ) and _λd >_ 0 (1 _≤ d ≤ t_ ) such that _|Id,k_ ( _r_ ; _λd_ ) _| ≤_ ( _t_ + 1)<sup>_−_</sup> for all _k ∈_ Z _≥_ 0. 

- _Case A (_ 1 _≤ t <_ 10<sup>8</sup> _)._ Set _r_ := 2( _t_ + 1) _≥_ 4 and _λd_ := 21 _r_<sup>.ByLemma4.1(1),</sup><sup>_|Id,k_(</sup><sup>_r_;</sup><sup>_λd_)</sup><sup>_|≤_</sup> exp( _−_ 48(11 _t_ +1) _<u>d</u>_<sup>).</sup> Since _t_ +1 _<u>t</u>_<sup>_≥_</sup> <u>12</u><sup>andln(</sup><sup>_t_+1)</sup><sup>_≤_8 ln 10</sup><sup>_<_8</sup><sup>_·_2</sup><sup>_._31=18</sup><sup>_._48</sup><sup>_<_</sup> <u>27512</u><sup>=</sup> <u>1196</u> _·_ <u>200</u> (Lemma 2.4(1)), we have 48(11 _t_ +1)<sup>_≥_ln</sup> 200<sup><u>(</u></sup><sup>_t_</sup><sup><u>+</u></sup> _t_<sup>1).</sup> 

- _Case B (t ≥_ 10<sup>8</sup> _)._ Set _r_ := 10 _~~√~~ t ≥_ 10<sup>5</sup> . 

   - If 1 _≤ d ≤_ 2<sup>_<u>r</u>−_1,Lemma4.1(1)with</sup><sup>_λd_:=</sup> 2<sup><u>1</u></sup> _r_<sup>gives</sup><sup>_|Id,k| ≤_exp(</sup><sup>_−_</sup> 240<sup><u>11</u></sup> _~~√~~_<sup>_<u>d</u>_</sup> _t_<sup>);since2</sup><sup>_~~√~~_</sup> _<u>x</u> −_ ln(1 + _<u>x</u>_ <u>1 11</u> 

   - _x_ ) _>_ 0 at _x_ = 1 with derivative<sup>1</sup> _~~√~~_<sup><u>+</u></sup> _<u>x</u>_<sup>_x_</sup> <u>(1+</u><sup>_−_</sup><sup>_~~<u>√</u>~~_</sup> _x_ )<sup>_>_0,ln</sup> 200<sup><u>(</u></sup><sup>_t_</sup><sup><u>+</u></sup> _t_<sup>1)</sup> _<_ 100 _~~√~~ t_<sup>_<_</sup> 240 _~~√~~ t_<sup>.</sup> 

   - **–** If 2<sup>_<u>r</u>−_1</sup><sup>_<d<_350</sup><sup>_r_,Lemma4.1(3c)with</sup><sup>_λd_:=</sup> _rd_<sup><u>2</u></sup><sup>_<_0</sup><sup>_._01gives</sup><sup>_|Id,k|<e−_0</sup><sup>_._097,while</sup> _d <_ 3500 _~~√~~ t_ and monotonicity of _x ↦→_<sup>ln(</sup> _~~√~~_<sup>_x_</sup><sup><u>+</u></sup> _<u>x</u>_<sup>1)</sup> on [10<sup>8</sup> _, ∞_ ) give<sup>_d_ln</sup> 200<sup><u>(</u></sup><sup>_t_</sup><sup><u>+</u></sup> _t_<sup>1)</sup> _<_<sup>17</sup><sup>_._5 ln</sup> 10<sup><u>(104</u>8+1)</sup> _<_ 17 _._ 5(8 _·_ 2 _._ 31+10<sup>_−_8</sup> <u>)</u> _<_ 0 _._ 033 _<_ 0 _._ 097. 

   - 10<sup><u>4</u></sup> 

   - If 350 _r ≤ d ≤ t_ , Lemma 4.1(3b) with _λd_ := _rd_<sup><u>2</u></sup><sup>_≤_0</sup><sup>_._01gives</sup><sup>_|Id,k|≤_3</sup><sup>_._5</sup><sup>_M−_1</sup><sup>_/_3where</sup> _~~<u>√</u>~~_ _<u>t</u>_ 

   - _M_ := _d/r ∈_ [350 _,_ 10<sup>].On(0</sup><sup>_, ∞_),</sup><sup>_h_(</sup><sup>_M_):=</sup><sup><u>1</u></sup> 3<sup>ln</sup><sup>_M−_ln(3</sup><sup>_._5)</sup><sup>_−_ln</sup> 20<sup><u>(</u></sup><sup>_t_</sup> _~~√~~_<sup><u>+1</u></sup> _t_<sup><u>)</u></sup><sup>_M_isconcave;at</sup> _M_ = 350,<sup><u>1</u></sup> 3<sup>ln(</sup> 3<sup><u>350</u></sup> _._ 5<sup><u>3</u>) =</sup> 3<sup><u>1</u>ln(</sup><sup><u>400</u></sup> 49<sup>)</sup><sup>_>_</sup><sup><u>1</u></sup> 3<sup>ln 8 = ln 2</sup><sup>_>_0</sup><sup>_._693</sup><sup>_>_0</sup><sup>_._033</sup><sup>_>_350 ln</sup> 20 _~~√~~_<sup><u>(</u></sup><sup>_t_</sup> _t_<sup><u>+1)</u></sup> , and at _M_ = _~~<u>√</u>~~_ 10 _<u>t</u>_ (using ln( _t_ + 1) _≤_ ln _t_ + 10<sup>_−_8</sup> , ln _t ≥_ 8 ln 10 _>_ 18 _._ 40, and<sup><u>1</u></sup> 3<sup>ln 10 + ln(3</sup><sup>_._5)</sup><sup>_<_</sup><sup><u>2</u></sup><sup>_<u>.</u>_</sup> 3<sup><u>31</u></sup> + ln 4 = _~~<u>√</u>~~_ _<u>t</u>_ <u>1</u> 

   - 0 _._ 77 + 2 ln 2 _<_ 2 _._ 16), _h_ ( 10<sup><u>)</u></sup><sup>_≥_(</sup><sup><u>1</u></sup> 6<sup>_−_</sup> 200<sup>) ln</sup><sup>_t −_2</sup><sup>_._16</sup><sup>_−_10</sup><sup>_−_10</sup><sup>_>_0</sup><sup>_._161</sup><sup>_·_18</sup><sup>_._40</sup><sup>_−_2</sup><sup>_._17</sup><sup>_>_0</sup><sup>_._79</sup><sup>_>_0.</sup> _~~<u>√</u>~~_ _<u>t d</u>_ 

   - Thus _h_ ( _M_ ) _>_ 0 on [350 _,_ 10<sup>],giving3</sup><sup>_._5</sup><sup>_M−_1</sup><sup>_/_3</sup><sup>_≤_(</sup><sup>_t_+ 1)</sup><sup>_−_</sup> 200 _t_ . 

### **4.2 Band Localization of Same-Partition Shift-Invariant Polynomials** 

**Lemma 4.3.** _Let I be a finite non-empty index set, and let R_ ( _yI_ ) =<sup>∑︁</sup> _u∈_ Z<sup>_I_</sup> _I_<sup>_∈_C[</sup><sup>_yi_:</sup><sup>_i ∈I_]</sup><sup>_be_</sup> _≥_ 0<sup>_cuyu_</sup> _a non-zero, homogeneous, shift-invariant polynomial (DI_ ( _R_ ) _≡_ 0 _) such that every u ∈_ supp( _R_ ) _has the same multiplicity partition on I as a fixed vector v ∈_ Z<sup>_I_</sup> _≥_ 0<sup>_.Fixintegers_0</sup><sup>_≤t_0</sup><sup>_< t_1</sup><sup>_,partition_</sup> _I_ = _I_ lo _⊔ I_ mid _⊔ I_ hi _via_ 



<!-- Start of picture text -->
I lo :=  {i ∈ I :  vi < t 0 }, I mid :=  {i ∈ I :  t 0 ≤ vi ≤ t 1 }, I hi :=  {i ∈ I :  vi > t 1 },<br>define w ∈ Z I ≥ 0 by wi :=  vi (i ∈ I lo ) and wi :=  t 0 (i ∈ I mid  ∪ I hi ), set C const := ∏︁ i∈I mid ∪I hi (︁ vt 0 i )︁ ≥ 1<br>and γ hi := ( vi − t 0) i∈I hi , and form<br><!-- End of picture text -->



<!-- Start of picture text -->
1<br>F mid( yI mid) := C const [︁ yIγ hihi]︁(︁ Hw ( R ))︁ .<br><!-- End of picture text -->

_Then:_ 

- _(1) Hw_ ( _R_ ) _does not depend on yI_ lo _, and every u ∈_ supp( _R_ ) _contributing a non-zero term to F_ mid _satisfies ui_ = _vi for all i ∈ I_ lo _∪ I_ hi _(with weight_<sup>∏︁</sup> _i∈I_ (︁ _wuii_ )︁ = _C_ const _, so F_ mid _preserves exact coefficients cu on surviving monomials)._ 

25 

- _(2) When I_ mid _̸_ = _∅, F_ mid _∈_ C[ _yi_ : _i ∈ I_ mid] _is homogeneous of degree_<sup>∑︁</sup> _i∈I_ mid<sup>(</sup><sup>_vi−t_0)</sup><sup>_,every_</sup> _z ∈_ supp( _F_ mid) _has the same multiplicity partition on I_ mid _as_ ( _v − t_ 0 **1** ) _|I_ mid _, ∥F_ mid _∥_ 1 _≤∥R∥_ 1 _,_ ( _v−t_ 0 **1** ) _|I_ mid 

- [ _yI_ mid ] _F_ mid = _cv, and DI_ mid( _F_ mid) _≡_ 0 _._ 

_Proof._ Since _DI_ commutes with _∂_<sup>_w_</sup> , _DI_ ( _Hw_ ( _R_ )) = _Hw_ ( _DI_ ( _R_ )) _≡_ 0. A monomial _yI_<sup>_u_(</sup><sup>_u ∈_supp(</sup><sup>_R_))</sup> survives in _Hw_ ( _R_ ) if and only if _ui ≥ wi_ for all _i ∈ I_ . In that case, _ui ≥ t_ 0 on _I_ mid _∪ I_ hi; since _u_ is a permutation of _v_ , _u_ has exactly _|I_ lo _|_ coordinates _< t_ 0, all of which must lie in _I_ lo, making _u|I_ lo a permutation of _v|I_ lo. Hence<sup>∑︁</sup> _i∈I_ lo<sup>_ui_=∑︁</sup> _i∈I_ lo<sup>_vi_=∑︁</sup> _i∈I_ lo<sup>_wi_,whichcombinedwith</sup><sup>_ui≥wi_</sup> forces _ui_ = _wi_ = _vi_ on _I_ lo, so _Hw_ ( _R_ ) does not depend on _yI_ lo. Moreover, _u|I_ mid _∪I_ hi is a permutation of _v|I_ mid _∪I_ hi, so<sup>∏︁</sup> _i∈I_ (︁ _wuii_ )︁ = ∏︁ _i∈I_ mid _∪I_ hi (︁ _ut_ 0 _i_ )︁ = _C_ const is constant across all surviving _u_ . Putting _F_ := _C_ const1<sup>_Hw_(</sup><sup>_R_),wehave(</sup><sup>_DI_mid+</sup><sup>_DI_hi)(</sup><sup>_F_)</sup><sup>_≡_0.</sup> 

For any ( _z_ mid _, z_ hi) _∈_ supp( _F_ ) coming from _u ≥ w_ , ( _u − t_ 0 **1** ) _|I_ mid _∪I_ hi is a permutation of ( _v − t_ 0 **1** ) _|I_ mid _∪I_ hi, whose _|I_ hi _|_ strictly largest entries ( _> t_ 1 _− t_ 0, versus _≤ t_ 1 _− t_ 0 on _I_ mid) are precisely the entries of _γ_ hi. Thus<sup>∑︁</sup> _i∈I_ hi<sup>(</sup><sup>_z_hi)</sup><sup>_i≤|γ_hi</sup><sup>_|_,withequalityifandonlyif</sup><sup>_z_hiisapermutationof</sup><sup>_γ_hi;</sup> extracting [ _yI_<sup>_γ_</sup> hi<sup>hi]</sup><sup>_F_thereforeforces</sup><sup>_z_hi=</sup><sup>_γ_hi,i.e.,</sup><sup>_ui_=</sup><sup>_vi_on</sup><sup>_I_hiaswell,proving(1)andthedegree,</sup> partition, norm, and coefficient assertions of (2). Finally, for every _j ∈ I_ hi, _|γ_ hi + **e** _j|_ = _|γ_ hi _|_ +1 _> |γ_ hi _|_ implies [ _yI_<sup>_γ_</sup> hi<sup>hi+</sup><sup>**e**</sup><sup>_j_</sup> ] _F_ = 0, so extracting [ _yI_<sup>_γ_</sup> hi<sup>hi]from(</sup><sup>_DI_</sup> mid<sup>+</sup><sup>_DI_</sup> hi<sup>)(</sup><sup>_F_)</sup><sup>_≡_0yields</sup><sup>_DI_</sup> mid<sup>(</sup><sup>_F_mid)</sup><sup>_≡_0.</sup> 

## **5 Bounded-Degree Stabilizers and Bridge Automorphism Rigidity** 

- **Lemma 5.1.** _(1)_ (Bounded-degree vertex-stabilizer restriction.) _Let M be a connected finite simple graph with_ ∆( _M_ ) _≤_ ∆ _for an integer_ ∆ _≥_ 1 _, let u_ 0 _∈ V_ ( _M_ ) _and W ⊆ V_ ( _M_ ) _, and let_ Γ0 _≤_ Aut( _M_ ) _satisfy g_ ( _u_ 0) = _u_ 0 _and g_ ( _W_ ) = _W for all g ∈_ Γ0 _. Put P_ := Γ0 _|W ≤_ Sym( _W_ ) _and R_ := _|W \ {u_ 0 _}|. Then every prime p dividing |P | satisfies p ≤_ ∆ _, and |P | ≤_ (16∆)<sup>_R_</sup> _._ 

- _(2)_ (Single-bridge automorphism rigidity.) _Let G be a finite simple graph, let_ ∆ _≥_ 1 _be an integer, let D ∈_ Comp( _G_ [ _V<_ ∆( _G_ )]) _, put WD_ := _NG_ ( _D_ ) _∩ V≥_ ∆( _G_ ) _, pick v_ 0 _∈ V_ ( _D_ ) _, and let S ⊆ V≥_ ∆( _G_ ) _be any subset. Define the group_ 

   - _Gv_ 0 _,S∩WD_ ( _D, WD_ ) := {︁( _θ, ψ_ ) _∈_ Sym( _WD_ ) _×_ Aut( _D_ ) : _ψ_ ( _v_ 0) = _v_ 0 _, θ|S∩WD_ = id _S∩WD , and ∀ a ∈ WD, v ∈ V_ ( _D_ ) _, {a, v} ∈ E_ ( _G_ ) _⇐⇒{θ_ ( _a_ ) _, ψ_ ( _v_ ) _} ∈ E_ ( _G_ )}︁ 

   - _and its restriction QD_ := _{θ|WD\S_ : ( _θ, ψ_ ) _∈ Gv_ 0 _,S∩WD_ ( _D, WD_ ) _} ≤_ Sym( _WD \ S_ ) _. Then every prime p dividing |QD| satisfies p <_ ∆ _, and |QD| ≤_ (16∆)<sup>_|WD\S|_</sup> _._ 

_Proof._ We first verify two elementary facts: 

- _p-element lifting._ Whenever _φ_ : _G →H_ is a surjective homomorphism of finite groups and a prime _p_ divides _|H|_ , the cyclic group Z _/p_ Z acts by cyclic shift on _{_ ( _h_ 1 _, . . . , hp_ ) _∈H_<sup>_p_</sup> : _h_ 1 _· · · hp_ = 1 _}_ of cardinality _|H|_<sup>_p−_1</sup> _≡_ 0 (mod _p_ ); since (1 _, . . . ,_ 1) is fixed and non-fixed orbits have size _p_ , another fixed point ( _h, . . . , h_ ) ( _h̸_ = 1 _, h_<sup>_p_</sup> = 1) exists (Cauchy’s theorem). Choosing _h_<sup>˜</sup> _∈G_ with _φ_ ( _h_<sup>˜</sup> ) = _h_ and writing the order of _h_<sup>˜</sup> as _p_<sup>_a_</sup> _b_ ( _a ≥_ 1 _,_ gcd( _p, b_ ) = 1), the element _g_ := _h_<sup>˜</sup><sup>_b_</sup> _∈G_ has order _p_<sup>_a_</sup> (so every _⟨g⟩_ -orbit has size a power of _p_ ) and satisfies _φ_ ( _g_ ) = _h_<sup>_b̸_</sup> = 1. 

- _Prime-sum bound_<sup>∑︁</sup> _p≤_ ∆ _p_ ln _−p_ 1<sup>_≤_ln(16∆)</sup><sup>_(_∆</sup><sup>_≥_1</sup><sup>_)._Byinductiononintegers</sup><sup>_x ≥_1,∏︁</sup> _p≤x_<sup>_p ≤_4</sup><sup>_x_:</sup> this holds for _x ∈{_ 1 _,_ 2 _}_ ; for odd _x_ = 2 _k_ + 1 _≥_ 3, every prime _p ∈_ ( _k_ + 1 _,_ 2 _k_ + 1] divides (︁2 _kk_ +1)︁ _≤_ <u>12</u><sup>_·_22</sup><sup>_k_+1= 4</sup><sup>_k_,giving∏︁</sup> _p≤_ 2 _k_ +1<sup>_p ≤_4</sup><sup>_k_+1</sup><sup>_·_4</sup><sup>_k_= 42</sup><sup>_k_+1;foreven</sup><sup>_x_= 2</sup><sup>_k≥_4,∏︁</sup> _p≤_ 2 _k_<sup>_p_=</sup> ∏︁ _p≤_ 2 _k−_ 1<sup>_p <_42</sup><sup>_k_.ByLegendre’sformulaord</sup><sup>_p_(∆!) =∑︁</sup><sup>_∞_</sup> _j_ =1<sup>_⌊_∆</sup><sup>_/pj⌋≥⌊_∆</sup><sup>_/p⌋>_</sup><sup><u>∆</u></sup> _p_<sup>_−_1,</sup> 



<!-- Start of picture text -->
∆ ∑︂ ln p − ∑︂ ln  p ≤ ∑︂ ln  p ≤ ln(∆!) ≤ ∆ln ∆ ,<br>p ⌊︃ ∆ p ⌋︃<br>p≤ ∆ p≤ ∆ p≤ ∆<br><!-- End of picture text -->

26 

so<sup>∑︁</sup> _p≤_ ∆<sup>ln</sup><sup>_p≤_∆ln 4gives∑︁</sup> _p≤_ ∆ ln _pp ≤_ ln ∆+ ln 4. Next, using 0 _._ 693 _<_ ln 2 _<_ 0 _._ 70 (Lemma 2.4(1)) and ln(1+ _t_ ) _≤ t_ : ln 2 _<_ 0 _._ 70, ln 3 = ln 2+ ln 2<sup><u>3</u></sup><sup>_<_1</sup><sup>_._20, ln 5 = 2 ln 2+ln</sup><sup><u>5</u></sup> 4<sup>_<_1</sup><sup>_._65,</sup> ln 7 _<_ ln 8 _<_ 2 _._ 10, and ln 11 _<_ ln 16 _<_ 2 _._ 80, so<sup>∑︁</sup> _p≤_ 11 _p_ (ln _p−p_ 1)<sup>_<_</sup><sup><u>0</u></sup><sup>_<u>.</u>_</sup> 2<sup><u>70</u></sup> +<sup><u>1</u></sup><sup>_<u>.</u>_</sup> 6<sup><u>20</u></sup> +<sup><u>1</u></sup> 20<sup>_<u>.</u>_</sup><sup><u>65</u>+</sup><sup><u>2</u></sup> 42<sup>_<u>.</u>_</sup><sup><u>10</u>+</sup><sup><u>2</u></sup> 110<sup>_<u>.</u>_</sup><sup><u>80</u></sup><sup>_<_</sup> 0 _._ 709. For _p ≥_ 13, _e_<sup>_t_</sup> _≥ et >_ 2 _t_ at _t_ = <u>14</u><sup>ln</sup><sup>_x_givesln</sup><sup>_x<_2</sup><sup>_x_1</sup><sup>_/_4,</sup> _n_ ( _n_ <u>1</u> _−_ 1)<sup>_≤_</sup> <u>1312</u><sup>_n−_2,and</sup> 12<sup>3</sup> = 1728 _>_ 1296 = 6<sup>4</sup> gives 12<sup>3</sup><sup>_/_4</sup> _>_ 6, whence 



<!-- Start of picture text -->
ln p ∞ 26<br>∑︂ ∑︂ n − 7 / 4 ≤ 13 x − 7 / 4 dx =<br>p≥ 13 p ( p − 1) ≤ 13 6 n =13 6 ∫︂12 ∞ 9  ·  12 3 / 4 < 27 13 < 0 . 482 .<br><!-- End of picture text -->

Hence<sup>∑︁</sup> _p≤_ ∆ _p_ (ln _p−p_ 1)<sup>_<_0</sup><sup>_._709 + 0</sup><sup>_._482 = 1</sup><sup>_._191</sup><sup>_<_2</sup><sup>_·_0</sup><sup>_._693</sup><sup>_<_ln 4,andaddingyields∑︁</sup> _p≤_ ∆ _p_ ln _−p_ 1<sup>_≤_</sup> ln(16∆). 

(1) If _R_ = 0, _|P |_ = 1. If _R ≥_ 1 and a prime _p_ divides _|P |_ , lift to _g ∈_ Γ0 of _p_ -power order with _g|W̸_ = id _W_ . Pick _v ∈ V_ ( _M_ ) moved by _g_ minimizing dist _M_ ( _u_ 0 _, v_ ) _≥_ 1, and pick _w ∈ NM_ ( _v_ ) with dist _M_ ( _u_ 0 _, w_ ) = dist _M_ ( _u_ 0 _, v_ ) _−_ 1. Minimality gives _g_ ( _w_ ) = _w_ , so the _⟨g⟩_ -orbit of _v_ lies in _NM_ ( _w_ ) and has size a _p_ -power _>_ 1, forcing _p ≤ dM_ ( _w_ ) _≤_ ∆. Since _P_ embeds into Sym( _W \ {u_ 0 _}_ ), Lagrange’s theorem gives ord _p_ ( _|P |_ ) _≤_ ord _p_ ( _R_ !) =<sup>∑︁</sup><sup>_∞_</sup> _j_ =1<sup>_⌊R/pj⌋≤_</sup> _p−R_ 1<sup>for</sup><sup>_p ≤_∆and0for</sup><sup>_p >_∆,so</sup> 

ln _|P | ≤ R_<sup>∑︁</sup> _p≤_ ∆ _p_ ln _−p_ 1<sup>_≤R_ln(16∆).</sup> (2) Note that _Gv_ 0 _,S∩WD_ ( _D, WD_ ) is a subgroup under ( _θ_ 1 _, ψ_ 1)( _θ_ 2 _, ψ_ 2) = ( _θ_ 1 _◦ θ_ 2 _, ψ_ 1 _◦ ψ_ 2). If _WD \ S_ = _∅_ , _|QD|_ = 1. Otherwise, for any prime _p_ dividing _|QD|_ , lift to ( _θ, ψ_ ) _∈ Gv_ 0 _,S∩WD_ ( _D, WD_ ) of _p_ -power order with _θ|WD\S̸_ = id _WD\S_ . If _ψ_ = id _V_ ( _D_ ), pick _a ∈ WD \ S_ moved by _θ_ and _v ∈ NG_ ( _a_ ) _∩ V_ ( _D_ ); since _ψ_ ( _v_ ) = _v_ , the _⟨θ⟩_ -orbit of _a_ lies in _NG_ ( _v_ ) and has size a _p_ -power _>_ 1, giving _p ≤ dG_ ( _v_ ) _<_ ∆. If _ψ̸_ = id _V_ ( _D_ ), pick _w ∈ V_ ( _D_ ) moved by _ψ_ minimizing dist _D_ ( _v_ 0 _, w_ ) _≥_ 1 in the connected graph _D_ , and pick _v ∈ ND_ ( _w_ ) with dist _D_ ( _v_ 0 _, v_ ) = dist _D_ ( _v_ 0 _, w_ ) _−_ 1; then _ψ_ ( _v_ ) = _v_ , so the _⟨ψ⟩_ -orbit of _w_ lies in _ND_ ( _v_ ) _⊆ NG_ ( _v_ ), giving _p ≤ dG_ ( _v_ ) _<_ ∆. As _QD ≤_ Sym( _WD \ S_ ), Legendre’s formula and the prime-sum bound yield _|QD| ≤_ (16∆)<sup>_|WD\S|_</sup> . 

## **6 Pillar I: Gap-Free Internal-Edge Component Polynomials and Top-Down Contraction** 

From this point through Section 9, we work under the hypotheses and notation of Lemma 3.3: _G_ and _H_ are connected non-isomorphic simple graphs on _n ≥_ 4 vertices with _|E_ ( _G_ ) _|_ = _|E_ ( _H_ ) _|_ = _m ≥_ 4000, _d_ ¯ = 2 _m/n ≥_ 2000, _DE_ ( _G_ ) = _DE_ ( _H_ ), _D_ ( _G_ ) = _D_ ( _H_ ), and identical degree sequences. 

### **6.1 Gap-Free Internal-Edge Component Polynomials and Band Bounds** 

**Lemma 6.1.** _Let_ ∆ _≥_ 1 _be an integer, and put A_ := _V≥_ ∆( _G_ ) _, B_ := _V<_ ∆( _G_ ) _, AH_ := _V≥_ ∆( _H_ ) _, and BH_ := _V<_ ∆( _H_ ) _. Suppose |E_ ( _G_ [ _B_ ]) _| ≥_ 4 _and G_ [ _B_ ] _has at least two connected components of size ≥_ 2 _._ 

- _(1) We have G_ [ _A_ ]<sup>_∼_</sup> = _H_ [ _AH_ ] _, G_ [ _B_ ]<sup>_∼_</sup> = _H_ [ _BH_ ] _, and {{_ [ _G − e_ ] : _e ∈ E_ ( _G_ [ _B_ ]) _}}_ = _{{_ [ _H − e_<sup>_′_</sup> ] : _e_<sup>_′_</sup> _∈ E_ ( _H_ [ _BH_ ]) _}}. Moreover, every matched card isomorphism φ_ : _G − e −→_<sup>_∼_</sup> _H − e_<sup>_′_</sup> _(e ∈ E_ ( _G_ [ _B_ ]) _, e_<sup>_′_</sup> _∈ E_ ( _H_ [ _BH_ ]) _) maps A → AH and B → BH , and restricts simultaneously to isomorphisms G_ [ _A_ ] _−→_<sup>_∼_</sup> _H_ [ _AH_ ] _and G − E_ ( _G_ [ _B_ ]) _−→_<sup>_∼_</sup> _H − E_ ( _H_ [ _BH_ ]) _._ 

- _(2) Using one matched card isomorphism from (1) to identify V_ ( _G_ ) = _V_ ( _H_ ) _so that A_ = _AH , B_ = _BH , G_ [ _A_ ] = _H_ [ _A_ ] _, and G − E_ ( _G_ [ _B_ ]) = _H − E_ ( _H_ [ _B_ ]) _, define χ_ : _B →_ 2<sup>_A_</sup> _by χ_ ( _b_ ) := 

27 

_NG_ ( _b_ ) _∩ A_ = _NH_ ( _b_ ) _∩ A, set_ 



<!-- Start of picture text -->
Γ A := {︁ π ∈ Aut( G [ A ]) :  |χ− 1( π ( X )) |  =  |χ− 1( X ) | ∀ X ⊆ A }︁ ,<br><!-- End of picture text -->

_abbreviate_ C<sup>_∗_</sup> _≥_ 2<sup>:=C</sup> _≥_ 2 _,≤|B|_<sup>(</sup><sup>_A_)</sup><sup>_,andputµ_</sup> _G_<sup>_≥_2</sup> := _µ_ ( _G_ [ _B_ ] _, χ_ ) _|_ C<sup>_∗_</sup> _≥_ 2<sup>_andµ_</sup> _H_<sup>_≥_2</sup> := _µ_ ( _H_ [ _B_ ] _, χ_ ) _|_ C<sup>_∗_</sup> _≥_ 2<sup>_._</sup> _Then every π ∈_ Γ _A satisfies dG_ ( _π_ ( _a_ )) = _dG_ ( _a_ ) _for all a ∈ A, and the polynomial_ 



<!-- Start of picture text -->
P 1( x≥ 2) := ∑︂ (︁ xπ·µG≥ 2 − x π·µ≥ H 2)︁ ∈ Z[︁ xT :  T ∈ C ∗≥ 2]︁<br>π∈ Γ A<br><!-- End of picture text -->

_satisfies_ [ _x_<sup>_µ≥_</sup> _G_<sup>2</sup> ] _P_ 1 = _|_ StabΓ _A_ ( _µ_<sup>_≥_</sup> _G_<sup>2)</sup><sup>_| ≥_1</sup><sup>_,∥P_1</sup><sup>_∥_1</sup><sup>_≤_2</sup><sup>_|_Γ</sup><sup>_A|,ismultihomogeneousofdegreenC_</sup> 0<sup>:=</sup> _c_ ( _G_ [ _B_ ] _, C_ 0) _in_ ( _xT_ ) _T ∈_ C _C_ 0 ( _A_ ) _for each connected simple graph C_ 0 _with |E_ ( _C_ 0) _| ≥_ 1 _and |V_ ( _C_ 0) _| ≤ |B|, and satisfies DC_ 0( _P_ 1) _≡_ 0 _for every such C_ 0 _._ 

_Proof._ (1) For any simple graph _F_ , define Φ∆( _F_ ) :=<sup>∑︁</sup> _x∈V_ ( _F_ )<sup>max(0</sup><sup>_, dF_(</sup><sup>_x_)</sup><sup>_−_∆+ 1).Since</sup><sup>_G_and</sup> _H_ share the same degree sequence, Φ∆( _G_ ) = Φ∆( _H_ ). Because max(0 _, d −_ ∆+ 1) _−_ max(0 _, d −_ ∆) = **1** _{d ≥_ ∆ _}_ for every integer _d_ , deleting an edge _e ∈ E_ ( _G_ ) decreases Φ∆ by _|e ∩ A| ∈{_ 0 _,_ 1 _,_ 2 _}_ ; thus _e ∈ E_ ( _G_ [ _B_ ]) _⇐⇒_ Φ∆( _G − e_ ) = Φ∆( _G_ ), and identically in _H_ . From _DE_ ( _G_ ) = _DE_ ( _H_ ), we obtain _{{_ [ _G − e_ ] : _e ∈ E_ ( _G_ [ _B_ ]) _}}_ = _{{_ [ _H − e_<sup>_′_</sup> ] : _e_<sup>_′_</sup> _∈ E_ ( _H_ [ _BH_ ]) _}}_ . 

For any matched isomorphism _φ_ : _G − e −→∼ H − e_<sup>_′_</sup> ( _e ∈ E_ ( _G_ [ _B_ ]), _e_<sup>_′_</sup> _∈ E_ ( _H_ [ _BH_ ])), we have _V≥_ ∆( _G − e_ ) = _A_ and _V≥_ ∆( _H − e_<sup>_′_</sup> ) = _AH_ , so _φ_ ( _A_ ) = _AH_ and _φ_ ( _B_ ) = _BH_ . Since _e ⊆ B_ and _e_<sup>_′_</sup> _⊆ BH_ , _φ_ restricts to isomorphisms _G_ [ _A_ ] _−→∼ H_ [ _AH_ ], _G − E_ ( _G_ [ _B_ ]) _−→∼ H − E_ ( _H_ [ _BH_ ]), and _G_ [ _B_ ] _− e −→∼ H_ [ _BH_ ] _− e_<sup>_′_</sup> . Hence _DE_ ( _G_ [ _B_ ]) = _DE_ ( _H_ [ _BH_ ]) with _|V_ ( _G_ [ _B_ ]) _|_ = _|V_ ( _H_ [ _BH_ ]) _|_ and _|E_ ( _G_ [ _B_ ]) _| ≥_ 4. Because _G_ [ _B_ ] has at least two connected components of size _≥_ 2, _G_ [ _B_ ] _− V_ =0( _G_ [ _B_ ]) is disconnected, so Lemma 2.3 implies _G_ [ _B_ ]<sup>_∼_</sup> = _H_ [ _BH_ ]. 

(2) Identify _V_ ( _G_ ) = _V_ ( _H_ ) as stated. For _π ∈_ Γ _A_ and _a ∈ A_ , _dG_ ( _π_ ( _a_ )) = _dG_ [ _A_ ]( _π_ ( _a_ )) + ∑︁ _X∋π_ ( _a_ )<sup>_|χ−_1(</sup><sup>_X_)</sup><sup>_|_=</sup><sup>_d_</sup> _G_ [ _A_ ]<sup>(</sup><sup>_a_) + ∑︁</sup> _Y ∋a_<sup>_|χ−_1(</sup><sup>_Y_)</sup><sup>_|_=</sup><sup>_dG_(</sup><sup>_a_).Everycomponentof</sup><sup>_G_[</sup><sup>_B_]or</sup><sup>_H_[</sup><sup>_B_]with</sup> _≥_ 1 edge has at most _|B|_ vertices, so its class lies in C<sup>_∗_</sup> _≥_ 2<sup>.For</sup><sup>_F∈{G, H}_and</sup><sup>_X⊆A_,setting</sup> _mX_ ( _T_ ) := _|{v ∈ V_ ( _C_ ) : _λ_ ( _v_ ) = _X}|_ ( _T_ = [( _C, λ_ )]), the number of isolated vertices _b_ of _F_ [ _B_ ] with _χ_ ( _b_ ) = _X_ equals _|χ_<sup>_−_1</sup> ( _X_ ) _| −_<sup>∑︁</sup> _T ∈_ C<sup>_∗_</sup> _≥_ 2<sup>_µ_</sup> _F_<sup>_≥_2(</sup><sup>_T_)</sup><sup>_mX_(</sup><sup>_T_).Hence</sup><sup>_µ≥_</sup> _G_<sup>2and</sup><sup>_µ_</sup> _H_<sup>_≥_2lieindisjointΓ</sup><sup>_A_-orbits:</sup> if _π · µ_<sup>_≥_</sup> _G_<sup>2</sup> = _µ_<sup>_≥_</sup> _H_<sup>2(</sup><sup>_π∈_Γ</sup><sup>_A_),then</sup><sup>_π· µ_(</sup><sup>_G_[</sup><sup>_B_]</sup><sup>_, χ_)=</sup><sup>_µ_(</sup><sup>_H_[</sup><sup>_B_]</sup><sup>_, χ_),somatchingcomponentsextends</sup> _π_ to an isomorphism _G −→∼ H_ , contradicting _G̸_<sup>_∼_</sup> = _H_ . Thus [ _x_<sup>_µ≥_</sup> _G_<sup>2</sup> ] _P_ 1 = _|_ StabΓ _A_ ( _µ_<sup>_≥_</sup> _G_<sup>2)</sup><sup>_|≥_1and</sup> _∥P_ 1 _∥_ 1 _≤_ 2 _|_ Γ _A|_ , while _G_ [ _B_ ]<sup>_∼_</sup> = _H_ [ _B_ ] gives multihomogeneity of degree _nC_ 0. 

For each _T ∈_ C<sup>_∗_</sup> _≥_ 2<sup>,fixarepresentative(</sup><sup>_CT , λT_)</sup><sup>_∈T_,andfor</sup><sup>_e∈E_(</sup><sup>_CT_)set</sup><sup>_δ_(</sup><sup>_T , e_):=</sup> _µ_ ( _CT − e, λT_ ) _|_ C<sup>_∗_</sup> _≥_ 2<sup>(equalto</sup><sup>**0**when</sup><sup>_CT∼_=</sup><sup>_K_2;themultiset</sup><sup>_{{δ_(</sup><sup>_T , e_) :</sup><sup>_e ∈E_(</sup><sup>_CT_)</sup><sup>_}}_isindependent</sup> of the choice of representative). Because C _C_ 0( _A_ ), _DC_ 0, and _LC_ 0 below depend only on the unlabelled isomorphism class [ _C_ 0], define for each connected _C_ 0 (1 _≤|E_ ( _C_ 0) _|, |V_ ( _C_ 0) _| ≤|B|_ ) 



<!-- Start of picture text -->
LC 0 := ∑︂ ∑︂ x δ ( T ,e ) ∂ , L all := ∑︂ LC 0 .<br>∂xT<br>T ∈ C C 0 ( A ) e∈E ( CT  ) [ C 0] connected<br>1 ≤|E ( C 0) |, |V  ( C 0) |≤|B|<br><!-- End of picture text -->

By (1), there is a bijection _e ↦→ e_<sup>_′_</sup> ( _E_ ( _G_ [ _B_ ]) _→ E_ ( _H_ [ _B_ ])) with isomorphisms _φe_ : _G − e −→_<sup>_∼_</sup> _H − e_<sup>_′_</sup> ; each _σe_ := _φe|A_ belongs to Γ _A_ and satisfies _σe · µ_ ( _G_ [ _B_ ] _− e, χ_ ) _|_ C<sup>_∗_</sup> _≥_ 2<sup>=</sup><sup>_µ_(</sup><sup>_H_[</sup><sup>_B_]</sup><sup>_−e′, χ_)</sup><sup>_|_C</sup><sup>_∗_</sup> _≥_ 2<sup>.Summing</sup> over _π ∈_ Γ _A_ and reindexing _π ↦→ πσe_<sup>_−_1</sup> gives 



<!-- Start of picture text -->
π·µ ( G [ B ] −e,χ ) | C ∗ π·µ ( H [ B ] −e ′ ,χ ) | C ∗<br>L all( P 1) = ∑︂ ∑︂ x ≥ 2 − ∑︂ ∑︂ x ≥ 2 ≡ 0 .<br>π∈ Γ A e∈E ( G [ B ]) π∈ Γ A e ′ ∈E ( H [ B ])<br><!-- End of picture text -->

28 

For each connected class [ _C_ 0] ( _|E_ ( _C_ 0) _| ≥_ 1 _, |V_ ( _C_ 0) _| ≤|B|_ ), every monomial of _LC_ 0( _P_ 1) has C _C_ 0( _A_ )- degree _nC_ 0 _−_ 1 and C _C′_ ( _A_ )-degree _≥ nC′_ for all [ _C_<sup>_′_</sup> ] _̸_ = [ _C_ 0]. Thus the polynomials _{LC_ 0( _P_ 1) _}_ across connected classes [ _C_ 0] have pairwise disjoint monomial supports, forcing _LC_ 0( _P_ 1) _≡_ 0 for every such _C_ 0. 

We prove _DC_ 0( _P_ 1) _≡_ 0 by upward induction on _q_ := _|E_ ( _C_ 0) _| ≥_ 1. For _q_ = 1, _C_ 0<sup>_∼_</sup> = _K_ 2 and _LK_ 2 = _DK_ 2, so _DK_ 2( _P_ 1) _≡_ 0. For _q ≥_ 2, put _D<q_ :=<sup>∑︁</sup> [ _C_<sup>_′_</sup> ] connected: 1 _≤|E_ ( _C_<sup>_′_</sup> ) _|<q, |V_ ( _C_<sup>_′_</sup> ) _|≤|B|_<sup>_DC′_,so</sup> _D<q_ ( _P_ 1) _≡_ 0 by induction. Deleting an edge from _C_ 0 leaves _q −_ 1 _≥_ 1 edges, hence either 1 or 2 components with _≥_ 1 edge; let _a_ 1 _, a_ 2 _≥_ 0 be the numbers of edges of _C_ 0 of each type ( _a_ 1 + _a_ 2 = _q ≥_ 2). Splitting _LC_ 0 = _L_<sup>(1)</sup> _C_ 0<sup>+</sup><sup>_L_(2)</sup> _C_ 0<sup>,</sup><sup>_L_(1)</sup> _C_ 0<sup>(</sup><sup>_P_1) preserves total degree while</sup><sup>_L_(2)</sup> _C_ 0<sup>(</sup><sup>_P_1) increases total degree by 1;</sup> homogeneity of _P_ 1 gives _L_<sup>(1)</sup> _C_ 0<sup>(</sup><sup>_P_1)</sup><sup>_≡_0and</sup><sup>_L_(2)</sup> _C_ 0<sup>(</sup><sup>_P_1)</sup><sup>_≡_0.OnC</sup> _<q_<sup>_∗_:=</sup><sup>_{_[(</sup><sup>_C′, λ_)]</sup><sup>_∈_C</sup><sup>_∗_</sup> _≥_ 2<sup>:</sup><sup>_|E_(</sup><sup>_C′_)</sup><sup>_| < q}_,</sup> the Lie-bracket identities [ _D<q, xT ′ ∂x∂T_<sup>]=</sup> _∂x∂T_<sup>(</sup><sup>_T′∈_C</sup> _<q_<sup>_∗_)and[</sup><sup>_D<q,_[</sup><sup>_D<q, xT_</sup> 1<sup>_xT_</sup> 2 _∂x∂T_<sup>]]=2</sup> _∂x∂T_ ( _T_ 1 _, T_ 2 _∈_ C<sup>_∗_</sup> _<q_<sup>,equalordistinct)yield</sup> 



<!-- Start of picture text -->
a 1 DC 0( P 1) = [ D<q, L (1) C 0 ]( P 1) ≡ 0 , 2 a 2 DC 0( P 1) = [︁ D<q,  [ D<q, L (2) C 0 ] ]︁( P 1) ≡ 0 .<br><!-- End of picture text -->

Since _a_ 1 + _a_ 2 = _q ≥_ 2, at least one of _a_ 1 _, a_ 2 is positive, so _DC_ 0( _P_ 1) _≡_ 0. 

**Lemma 6.2.** _Under the hypotheses and notation of Lemma 6.1 (noting nC_ 0 _and_ C _C_ 0( _A_ ) _depend only on_ [ _C_ 0] _), set µ_ := _µ_<sup>_≥_</sup> _G_<sup>2</sup><sup>_,SG_:= StabΓ</sup> _A_<sup>(</sup><sup>_µ_)</sup><sup>_,C≤_2:=⨆︁</sup> [ _C_ 0] _connected_ : _|E_ ( _C_ 0) _|≥_ 1 _,_ 1 _≤nC_ 0 _≤_ 2<sup>C</sup><sup>_C_</sup> 0<sup>(</sup><sup>_A_)</sup><sup>_,and_</sup> _C≥_ 3 :=<sup>⨆︁</sup> [ _C_ 0] _connected_ : _|E_ ( _C_ 0) _|≥_ 1 _, nC_ 0 _≥_ 3<sup>C</sup><sup>_C_</sup> 0<sup>(</sup><sup>_A_)</sup><sup>_._</sup> 

_(1) For every connected C_ 0 _with |E_ ( _C_ 0) _| ≥_ 1 _and nC_ 0 _≥_ 3 _, µ_<sup>_≥_</sup> _G_<sup>2</sup><sup>_|_C</sup> _C_ 0<sup>(</sup><sup>_A_)</sup><sup>_andµ≥_</sup> _H_<sup>2</sup><sup>_|_C</sup> _C_ 0<sup>(</sup><sup>_A_)</sup><sup>_havethe_</sup> _same multiplicity partition._ 

- _(2) Since every monomial of P_ 1 _has degree_ 0 _outside C≤_ 2 _⊔C≥_ 3 _, define_ 



<!-- Start of picture text -->
µ|C≥ 3 µ|C≤ 2<br>P≤ 2( xC≤ 2) := [︁ xC≥ 3 ]︁ P 1( x≥ 2) , P≥ 3( xC≥ 3) := [︁ xC≤ 2 ]︁ P 1( x≥ 2) .<br><!-- End of picture text -->

_Then P≤_ 2 _(respectively P≥_ 3 _) is homogeneous, has coefficient |SG| at µ|C≤_ 2 _(respectively µ|C≥_ 3 _), and is annihilated by DC_ 0 _for every C_ 0 _with_ 1 _≤ nC_ 0 _≤_ 2 _(respectively nC_ 0 _≥_ 3 _); moreover, every monomial in_ supp( _P≥_ 3) _has the same multiplicity partition on C≥_ 3 _as µ|C≥_ 3 _._ 

- _(3) Let η_ 1 _∈{_ 0 _,_ 1 _}_<sup>_C≥_3</sup> _be any {_ 0 _,_ 1 _}-vector supported on {T ∈C≥_ 3 : _µ_ ( _T_ ) = 1 _}, and set_ 

Γband(2<sup>_j_</sup> ) := {︁ _π ∈_ Γ _A_ : ( _π · µ_ )( _T_ ) = _µ_ ( _T_ ) _∀T ∈C≤_ 2 _∪{T ′ ∈C≥_ 3 : _µ_ ( _T ′_ ) _∈/_ [2 _j−_ 2 _,_ 2 _j_ ] _}_ }︁ _,_ Γband(1 _,_ 8) := {︁ _π ∈_ Γ _A_ : ( _π · µ_ )( _T_ ) = _µ_ ( _T_ ) _∀T ∈C≤_ 2 _∪{T ′ ∈C≥_ 3 : _µ_ ( _T ′_ ) _∈/_ [1 _,_ 8] _}_ }︁ _,_ Γsurv _,_ 1 := {︁ _π ∈_ Γ _A_ : ( _π · µ_ )( _T_ ) = _µ_ ( _T_ ) _∀T ∈C≤_ 2 _∪{T ′ ∈C≥_ 3 : _µ_ ( _T ′_ ) _≥_ 2 _} ∪_ supp( _η_ 1)}︁ _._ 

_Then for every integer j ≥_ 4 _:_ 



<!-- Start of picture text -->
2 | Γband(2 j ) |<br>T ∈C ∑︂ ≥ 3 µ ( T  ) ≤ 300 j −  ·  2 1 j log2 (︄ |SG| )︄ ,<br>2 j− 1 <µ ( T  ) ≤ 2 j<br>∑︂ µ ( T  ) ≤ 934 log2 ,<br>(︃ 2 | Γband |SG ( | 1 ,  8) | )︃<br>T ∈C≥ 3<br>2 ≤µ ( T  ) ≤ 8<br>.<br>{T ∈C≥ 3 :  µ ( T  ) = 1 } ⃓⃓ −|η 1 | ≤ 5 log2<br>(︃ 2 | Γ |S surv G|, 1 | )︃<br><!-- End of picture text -->

29 

_Proof._ (1) Fix _C_ 0 with _q_ 0 := _|E_ ( _C_ 0) _| ≥_ 1 and _nC_ 0 _≥_ 3. For _F ∈{G, H}_ and _e ∈ E_ ( _F_ [ _B_ ]), let _C_<sup>_′_</sup> be the component of _F_ [ _B_ ] containing _e_ . If _C_<sup>_′∼_</sup> = _C_ 0, then _|E_ ( _C_<sup>_′_</sup> _− e_ ) _|_ = _q_ 0 _−_ 1 _< q_ 0, so no component of _C_<sup>_′_</sup> _− e_ is isomorphic to _C_ 0 and _c_ ( _F_ [ _B_ ] _− e, C_ 0) = _nC_ 0 _−_ 1; if _C_<sup>_′̸∼_</sup> = _C_ 0, all _nC_ 0 copies of _C_ 0 in _F_ [ _B_ ] survive intact, giving _c_ ( _F_ [ _B_ ] _− e, C_ 0) _≥ nC_ 0. Thus _c_ ( _F_ [ _B_ ] _− e, C_ 0) = _nC_ 0 _−_ 1 if and only if _e_ lies in a _C_ 0-component of _F_ [ _B_ ]. For 1 _≤ r ≤ nC_ 0, put _Sr_ ( _F_ ) :=<sup>∑︁</sup> _T ∈_ C _C_ 0 ( _A_ ) (︁ _µF≥_ 2 _r_<sup>(</sup><sup>_T_)</sup> )︁. For each 1 _≤ r ≤ nC_ 0 _−_ 1, summing<sup>∑︁</sup> _T ∈_ C _C_ 0 ( _A_ ) (︁ _µ_ ( _F_ [ _B_ ] _r−e,χ_ ) _T_ )︁ over all _e ∈ E_ ( _F_ [ _B_ ]) with _c_ ( _F_ [ _B_ ] _− e, C_ 0) = _nC_ 0 _−_ 1 (equal in _G_ and _H_ by Lemma 6.1(1)) yields 



<!-- Start of picture text -->
µ ≥ F 2( T  )  − 1 µ ≥ F 2( T  )<br>∑︂ q 0 µ ≥ F 2( T  ) + (︁ nC 0 − µ≥F 2 ( T  ) )︁ = q 0( nC 0 − r )  Sr ( F ) ,<br>r r<br>(︄ (︄ )︄ (︄ )︄)︄<br>T ∈ C C 0 ( A )<br><!-- End of picture text -->

using _m_<sup>_′_(︁</sup><sup>_m′_</sup> _r_<sup>_−_1</sup> )︁ = ( _m′ − r_ )(︁ _mr ′_ )︁. Hence _Sr_ ( _G_ ) = _Sr_ ( _H_ ) for 1 _≤ r ≤ nC_ 0 _−_ 1. Since _nC_ 0 _≥_ 3, 2( _nC_ 0 _−_ 1) _> nC_ 0, so any partition of _nC_ 0 with parts _≤ nC_ 0 _−_ 1 has _SnC_ 0 _−_ 1( _F_ ) _≤_ 1 _< nC_ 0; thus _SnC_ 0 ( _F_ ) = **1** _{SnC_ 0 _−_ 1( _F_ ) = _nC_ 0 _}_ also matches between _G_ and _H_ , and downward inversion on _Sr_ ( _F_ ) =<sup>∑︁</sup><sup>_n_</sup> _t_ =<sup>_C_</sup> _r_<sup>0</sup> (︁ _rt_ )︁ _|{T ∈_ C _C_ 0( _A_ ) : _µ≥F_ 2<sup>(</sup><sup>_T_) =</sup><sup>_t}|_proves(1).</sup> (2) Coefficient extraction in disjoint variables commutes with _DC_ 0, [ _x_<sup>_µ_</sup> ] _P_ 1 = _|SG|_ by Lemma 6.1(2), and same-partition equality on _C≥_ 3 follows from (1) and Γ _A_ -invariance. (3) If _C≥_ 3 = _∅_ , then _|η_ 1 _|_ = 0 and all three left-hand sides equal 0, while _|_ Γ<sup>_′_</sup> _| ≥|SG| ≥_ 1 makes all right-hand sides positive. Assume _C≥_ 3 _̸_ = _∅_ (a finite non-empty set); then _R_ := _P≥_ 3 is non-zero (since _µ|C≥_ 3 [ _xC≥_ 3<sup>]</sup><sup>_P≥_3=</sup><sup>_|SG|≥_1),homogeneous,same-partitionon</sup><sup>_C≥_3,andannihilatedby</sup><sup>_DC_</sup> _≥_ 3<sup>.Apply</sup> Lemma 4.3 to _R_ (with _v_ = _µ|C≥_ 3) at three bands ( _t_ 0 _, t_ 1): 

- _Band_ (2<sup>_j−_2</sup> _,_ 2<sup>_j_</sup> ) _(j ≥_ 4 _)._ Put _N_ mid :=<sup>∑︁</sup> _T ∈I_ mid<sup>(</sup><sup>_µ_(</sup><sup>_T_)</sup><sup>_−_2</sup><sup>_j−_2).If</sup><sup>_N_mid=0,thedesiredsum</sup> is 0. If _N_ mid _≥_ 1 (so _I_ mid _̸_ = _∅_ ), _F_ mid is homogeneous of degree _N_ mid, shift-invariant on _I_ mid, with maximum exponent _≤_ 3 _·_ 2<sup>_j−_2</sup> and leading coefficient _|SG|_ . By Lemma 4.3(1), the contributing +-terms are precisely Γband(2<sup>_j_</sup> ) with weight 1, so _F_ mid<sup>+(</sup><sup>**1**)=</sup><sup>_|_Γband(2</sup><sup>_j_)</sup><sup>_|_;since</sup> _F_ mid( **1** ) = _F_ mid( **0** ) = 0, _∥F_ mid _∥_ 1 = 2 _|_ Γband(2<sup>_j_</sup> ) _|_ . Applying Theorem 4.2(2) at _t_ := 3 _·_ 2<sup>_j−_2</sup> (log2( _t_ + 1) _> j −_ 1) gives _N_ mid _≤_ <u>150</u> _j−·_ 12<sup>_j_log2(2</sup><sup>_<u>|</u>_Γband</sup> _|SG_<sup><u>(</u></sup> _|_<sup>2</sup><sup>_j_</sup><sup><u>)</u></sup><sup>_<u>|</u>_</sup> ), and _µ_ ( _T_ ) _≤_ 2( _µ_ ( _T_ ) _−_ 2<sup>_j−_2</sup> ) on 2<sup>_j−_1</sup> _< µ_ ( _T_ ) _≤_ 2<sup>_j_</sup> yields the first inequality. 

- _Band_ (1 _,_ 8) _._ Put _N_ mid :=<sup>∑︁</sup> 1 _≤µ_ ( _T_ ) _≤_ 8<sup>(</sup><sup>_µ_(</sup><sup>_T_)</sup><sup>_−_1)=∑︁</sup> 2 _≤µ_ ( _T_ ) _≤_ 8<sup>(</sup><sup>_µ_(</sup><sup>_T_)</sup><sup>_−_1).If</sup><sup>_N_mid=0,the</sup> left-hand sum is 0 and the bound holds trivially since _|_ Γband(1 _,_ 8) _| ≥|SG|_ . If _N_ mid _≥_ 1, then _I_ mid _̸_ = _∅_ , _∥F_ mid _∥_ 1 = 2 _|_ Γband(1 _,_ 8) _|_ , and<sup>∑︁</sup> 2 _≤µ_ ( _T_ ) _≤_ 8<sup>_µ_(</sup><sup>_T_)</sup><sup>_≤_2</sup><sup>_N_mid;Theorem4.2(2)at</sup><sup>_t_:=7</sup> gives 2 _N_ mid _≤_<sup><u>2</u></sup> log<sup>_·_</sup><sup><u>200</u></sup> 2 8<sup>_·_</sup><sup><u>7</u>log2(2</sup><sup>_<u>|</u>_Γband</sup> _|SG_<sup><u>(</u></sup> _|_<sup>1</sup><sup>_<u>,</u>_8)</sup><sup>_<u>|</u>_</sup> ) =<sup><u>2800</u></sup> 3 log2(<sup>2</sup><sup>_<u>|</u>_Γband</sup> _|SG_<sup><u>(</u></sup> _|_<sup>1</sup><sup>_<u>,</u>_8)</sup><sup>_<u>|</u>_</sup> ) _<_ 934 log2(<sup>2</sup><sup>_<u>|</u>_Γband</sup> _|SG_<sup><u>(</u></sup> _|_<sup>1</sup><sup>_<u>,</u>_8)</sup><sup>_<u>|</u>_</sup> ). 

- _Band_ (0 _,_ 1) _differentiated by ∂_<sup>_η_1</sup> _._ Put _c_ 1 := _|{T ∈C≥_ 3 : _µ_ ( _T_ ) = 1 _}|_ . If _c_ 1 = _|η_ 1 _|_ , the left-hand side is 0 and the bound holds trivially. If _c_ 1 _> |η_ 1 _|_ , then _I_ mid _̸_ = _∅_ and Lemma 4.3 at (0 _,_ 1) yields a multilinear shift-invariant polynomial _F_ 1 of degree _c_ 1; setting _Q_ 1 := _∂_<sup>_η_1</sup> _F_ 1 (supported on _I_ mid), _Q_ 1 is multilinear, shift-invariant on _I_ mid, of degree _c_ 1 _−|η_ 1 _<u>| ≥</u>_ 1, with leading coefficient _|SG|_ and _∥Q_ 1 _∥_ 1 = 2 _|_ Γsurv _,_ 1 _|_ . Theorem 4.2(2) at _t_ = 1 (with (2 _/_ _~~√~~_ 3)<sup>5</sup> = 932 _~~√~~_ 3<sup>_>_2as1024</sup><sup>_>_972)</sup> gives _c_ 1 _−|η_ 1 _| ≤_ <u>1</u> ) _<_ 5 log2(<sup>2</sup><sup>_<u>|</u>_Γsurv</sup><sup>_<u>,</u>_1</sup><sup>_<u>|</u>_</sup> ). log2(2 _/_ _~~√~~_ 3)<sup>log2(2</sup><sup>_<u>|</u>_Γ</sup> _|S_<sup>surv</sup> _G|_<sup>_<u>,</u>_1</sup><sup>_<u>|</u>_</sup> _|SG|_ 

### **6.2 Bridge-Controlled Complexity and Scale-Free Top-Down Contraction** 

Call a level _k ∈{_ 0 _, . . . , L −_ 1 _} non-degenerate_ if _|E_ ( _G_ [ _Bk_ ]) _| ≥_ 4 and _G_ [ _Bk_ ] has at least two connected components of size _≥_ 2, and _degenerate_ otherwise. At every non-degenerate level _k_ , 

30 

apply Lemmas 6.1 and 6.2 with ∆= ∆ _k_ ( _A_ = _Hk, B_ = _Bk_ ), writing _χk,_ Γ _k, µk_ := _µ_<sup>_≥_</sup> _G_<sup>2</sup><sup>_, Sk_:=</sup> StabΓ _k_ ( _µk_ ) _, P_ 1<sup>(</sup><sup>_k_)</sup> _, P≤_<sup>(</sup><sup>_k_</sup> 2<sup>)</sup><sup>_, P_</sup> _≥_<sup>(</sup><sup>_k_</sup> 3<sup>),anddefine</sup> 



<!-- Start of picture text -->
Γ br k := {︁ π ∈ Γ k :  ∀ D ∈B ∆ ≥ 2 k , ( π · µk ) (︁[( D, χk|V  ( D ))])︁ ≥ 1}︁ ,<br>⎧⎪⎪1 + log2 | Γ br k | if k is non-degenerate ,<br>Λ k := (︄ ⃓⃓Aut( G ) |Hk )︄<br>⎨⎪⎪⎩1 if k is degenerate .<br><!-- End of picture text -->

**Lemma 6.3.** _At every non-degenerate level k ∈{_ 0 _, . . . , L −_ 1 _}:_ 

_(1) Sk_ = Aut( _G_ ) _|Hk (so |_ Γ<sup>br</sup> _k_<sup>_| ≥|Sk|_=</sup><sup>_|_Aut(</sup><sup>_G_)</sup><sup>_|H_</sup> _k_<sup>_|and_Λ</sup><sup>_k≥_1</sup><sup>_)._</sup> 

- _(2) Let η≤_ 2 _∈{_ 0 _,_ 1 _}_<sup>_C≤_2</sup> _be the indicator vector of those classes T ∈C≤_ 2 _containing at least one bridge D ∈B_ ∆<sup>_≥_2</sup> _k_<sup>_,andput_</sup> 



<!-- Start of picture text -->
Γsurv ,≤ 2 := {︁ π ∈ Γ k : ( π · µk ) |C≥ 3 =  µk|C≥ 3 and ( π · µk )( T  )  ≥ 1 ∀T ∈ supp( η≤ 2)}︁ .<br>Then Γsurv ,≤ 2 ⊆ Γ br k , and N≤ 2 := ∑︁ [ C 0] connected :  |E ( C 0) |≥ 1 ,  1 ≤nC 0 ≤ 2 nC 0 satisfies<br><!-- End of picture text -->



<!-- Start of picture text -->
N≤ 2 ≤|Hk| + 253 log2 .<br>(︃ 2 | Γ | surv Sk|,≤ 2 | )︃<br><!-- End of picture text -->

_Proof._ (1) Every _g ∈_ Aut( _G_ ) stabilizes _Hk_ and _Bk_ setwise, so _g|Hk ∈_ Γ _k_ fixes _µk_ . Conversely, any _π ∈ Sk_ fixes _µk_ and _|χ_<sup>_−_</sup> _k_<sup>1(</sup><sup>_X_)</sup><sup>_|_forall</sup><sup>_X⊆Hk_,hencefixesallisolated-vertexcounts</sup><sup>_|χ−_</sup> _k_<sup>1(</sup><sup>_X_)</sup><sup>_| −_</sup> ∑︁ _T_<sup>_µk_(</sup><sup>_T_)</sup><sup>_mX_(</sup><sup>_T_)and</sup><sup>_µ_(</sup><sup>_G_[</sup><sup>_Bk_]</sup><sup>_, χk_),andthereforeextendstoanautomorphismof</sup><sup>_G_.</sup> (2) Every bridge _D ∈B_ ∆<sup>_≥_2</sup> _k_<sup>satisfies[(</sup><sup>_D, χk|V_(</sup><sup>_D_))]</sup><sup>_∈C≥_3</sup><sup>_∪_supp(</sup><sup>_η≤_2),andhenceΓsurv</sup><sup>_,≤_2</sup><sup>_⊆_Γ</sup> _k_<sup>br.</sup> By Lemma 3.1(1b), _|η≤_ 2 _| ≤|B_ ∆ _k | < |Hk|_ . If _N≤_ 2 _≤|η≤_ 2 _|_ (including _C≤_ 2 = _∅_ ), the inequality is immediate. Suppose _N≤_ 2 _> |η≤_ 2 _|_ (so _C≤_ 2 _̸_ = _∅_ ), and form _Q≤_ 2 := _∂_<sup>_η≤_2</sup> _P≤_<sup>(</sup><sup>_k_</sup> 2<sup>),whichishomogeneousof</sup> degree _N≤_ 2 _−|η≤_ 2 _| ≥_ 1, shift-invariant on _C≤_ 2, with maximum exponent _≤_ 2. For every _π ∈_ Γsurv _,≤_ 2 and _T ∈_ supp( _η≤_ 2) _∩_ C _C_ 0( _Hk_ ) ( _nC_ 0 _∈{_ 1 _,_ 2 _}_ ), ( _π · µk_ ) _|_ C _C_ 0 ( _Hk_ ) has total sum _nC_ 0 _∈{_ 1 _,_ 2 _}_ and the same multiplicity partition as _µk|_ C _C_ 0 ( _Hk_ ) (which is (1), (2), or (1 _,_ 1)), so ( _π · µk_ )( _T_ ) _≥_ 1 forces ( _π · µk_ )( _T_ ) = _µk_ ( _T_ ). Hence _∂_<sup>_η≤_2</sup> multiplies every surviving +-monomial by the same constant 2<sup>_a_2</sup> , where _a_ 2 := _|{T ∈_ supp( _η≤_ 2) : _µk_ ( _T_ ) = 2 _}|_ . Disjointness of the Γ _k_ -orbits of _µ_<sup>_≥_</sup> _G_<sup>2</sup> and _µ_<sup>_≥_</sup> _H_<sup>2</sup> (Lemma 6.1(2)) ensures that no _−_ -monomial of _Q≤_ 2 has exponent _µk|C≤_ 2 _− η≤_ 2, so [ _x_<sup>_µk|C≤_2</sup><sup>_−η≤_2</sup> ] _Q≤_ 2 = 2<sup>_a_2</sup> _|Sk|_ and _∥Q≤_ 2 _∥_ 1 = 2 _·_ 2<sup>_a_2</sup> _|_ Γsurv _,≤_ 2 _|_ . Theorem 4.2(2) at _t_ = 2 cancels 2<sup>_a_2</sup> and gives 



<!-- Start of picture text -->
400<br>N≤ 2  −|η≤ 2 | ≤ < 253 log2 ,<br>log2 3 log2 (︃ 2 | Γ | surv Sk|,≤ 2 | ) (︃ 2 | Γ | surv Sk|,≤ 2 | )︃<br>since 3 12 = 531441  >  524288 = 2 19 implies log4002 3 < 4800 19 <  253.<br><!-- End of picture text -->

**Proposition 6.4.** _For every k ∈{_ 0 _, . . . , L −_ 1 _}:_ 

- _(1) If k is non-degenerate, taking η_ 1 _in Lemma 6.2(3) to be the indicator of all T ∈C≥_ 3 _with µk_ ( _T_ ) = 1 _containing a bridge in B_ ∆<sup>_≥_2</sup> _k_<sup>_,thesets_Γsurv</sup><sup>_,≤_2</sup><sup>_,_Γsurv</sup><sup>_,_1</sup><sup>_,_Γband(1</sup><sup>_,_8)</sup><sup>_,and_Γband(2</sup><sup>_j_)</sup> _(j ≥_ 4 _) all lie in_ Γ<sup>br</sup> _k_<sup>_;hence_log</sup> 2<sup>(2</sup><sup>_|_Γ</sup><sup>_′|/|Sk|_)</sup><sup>_≤_Λ</sup><sup>_kforeachsuch_Γ</sup><sup>_′._</sup> 

31 

_(2) Unconditionally (whether k is non-degenerate or degenerate),_ 



<!-- Start of picture text -->
L− 1 L− 1<br>Λ k ≤ 1+log2  n + |Hk|  log2(16∆ k ) + ∑︂ 2 |Hr|  log2(2∆ r ) + ∑︂ ∑︂ w ˜ T log2 .<br>r = k r = k +1 T ∈Fr ( k ) ,≥ 2 (︃ 2 we ˜∆ T r )︃<br><!-- End of picture text -->

_Proof._ (1) Γsurv _,≤_ 2 _⊆_ Γ<sup>br</sup> _k_<sup>is Lemma 6.3(2).In Γband(2</sup><sup>_j_) (</sup><sup>_j≥_4) and Γband(1</sup><sup>_,_8), every</sup><sup>_π_preserves</sup><sup>_µk_</sup> on _C≤_ 2 and outside [ _t_ 0 _, t_ 1] ( _t_ 0 _≥_ 1), hence stabilizes the middle band setwise so ( _π · µk_ )( _T_ ) _≥ t_ 0 _≥_ 1 inside it. In Γsurv _,_ 1, _π_ preserves _µk_ on _C≤_ 2, on _{T ∈C≥_ 3 : _µk_ ( _T_ ) _≥_ 2 _}_ , and on supp( _η_ 1), covering all bridges in _B_ ∆<sup>_≥_2</sup> _k_<sup>.Lemma6.3(1)giveslog2(2</sup><sup>_|_Γ</sup><sup>_′|/|Sk|_)</sup><sup>_≤_Λ</sup><sup>_k_.</sup> 

(2) If _k_ is degenerate, Λ _k_ = 1 and the bound is immediate. Assume _k_ is non-degenerate, and put Σ<sup>br</sup> _k_ := _{π_<sup>_−_1</sup> : _π ∈_ Γ<sup>br</sup> _k_<sup>_}⊆_Γ</sup><sup>_k_(</sup><sup>_|_Σbr</sup> _k_<sup>_|_=</sup><sup>_|_Γbr</sup> _k_<sup>_|_).Every</sup><sup>_σ∈_Σbr</sup> _k_ satisfies _dG_ ( _σ_ ( _a_ )) = _dG_ ( _a_ ) ( _a ∈ Hk_ ), _|χ_<sup>_−_</sup> _k_<sup>1(</sup><sup>_σ_(</sup><sup>_X_))</sup><sup>_|_=</sup><sup>_|χ−_</sup> _k_<sup>1(</sup><sup>_X_)</sup><sup>_|_(</sup><sup>_X⊆Hk_),and</sup><sup>_µk_(</sup><sup>_σ ·_[(</sup><sup>_D, χk|V_(</sup><sup>_D_))])</sup><sup>_≥_1forevery</sup><sup>_D∈B_</sup> ∆<sup>_≥_2</sup> _k_<sup>.</sup> For each _σ ∈_ Σ<sup>br</sup> _k_ and _D ∈B_ ∆ _k_ : if _|V_ ( _D_ ) _| ≥_ 2, fix a component _D_<sup>_′_</sup> ( _σ_ ) _∈_ Comp( _G_ [ _Bk_ ]) and an isomorphism _ψD,σ_ : _D −→∼ D_<sup>_′_</sup> ( _σ_ ) with _χk_ ( _ψD,σ_ ( _v_ )) = _σ_ ( _χk_ ( _v_ )) ( _v ∈ V_ ( _D_ )); if _D_ = _{vD}_ , fix _zD_ ( _σ_ ) _∈ χ_<sup>_−_</sup> _k_<sup>1(</sup><sup>_σ_(</sup><sup>_χk_(</sup><sup>_vD_)))</sup><sup>_⊆Bk_.</sup> 

Traverse the pruned tree _Tk_<sup>_∗_=</sup><sup>_T_(</sup> core<sup>_k_)</sup><sup>_−L_iso</sup> _k_ of Lemma 3.4 in a fixed breadth-first search order from _r_ 0 _∈ UL−_ 1 _\ L_<sup>iso</sup> _k_<sup>.</sup> 

- _Phase 1 (encoding σ_ 1 := _σ|Hk\L_ iso _k_<sup>_)._</sup> 

   - (i) Record _σ_ ( _r_ 0) _∈ Hk_ ( _≤|Hk| ≤ n_ choices) and initialize the recorded hub set _P_ := _{r_ 0 _}_ . 

   - (ii) When expanding _u ∈ Ur \ L_<sup>iso</sup> _k_ ( _k ≤ r ≤ L −_ 1), _σ_ ( _u_ ) is already in _P_ , with _dG_ ( _σ_ ( _u_ )) = _dG_ ( _u_ ) _<_ 2∆ _r_ . For each _Tk_<sup>_∗_-childof</sup><sup>_u_:ifitisavertex</sup><sup>_v∈Hk \ L_iso</sup> _k_<sup>,record</sup><sup>_σ_(</sup><sup>_v_)</sup><sup>_∈NG_(</sup><sup>_σ_(</sup><sup>_u_))</sup> and add _v_ to _P_ ; if it is a bridge _D ∈B_ ∆ _k_ entered via _{u, vD}_ ( _vD ∈ V_ ( _D_ )), record _ψD,σ_ ( _vD_ ) _∈ NG_ ( _σ_ ( _u_ )) (when _|V_ ( _D_ ) _| ≥_ 2) or _zD_ ( _σ_ ) _∈ NG_ ( _σ_ ( _u_ )) (when _D_ = _{vD}_ ). Each _Tk_<sup>_∗_-childof</sup><sup>_u_incurs</sup><sup>_<_2∆</sup><sup>_r_choices.</sup> 

   - (iii) When expanding _D ∈B_ ∆ _k_ entered from its _Tk_<sup>_∗_-parent</sup><sup>_u_via</sup><sup>_{u, vD}_,put</sup><sup>_WD_:=</sup><sup>_NG_(</sup><sup>_D_)</sup><sup>_∩_</sup> _Hk ⊆ Hk \ L_<sup>iso</sup> _k_ (Lemma 3.4(1)). Notice _P ⊆ Hk \ L_<sup>iso</sup> _k_ depends only on _G, Tk_<sup>_∗_,andthestep</sup> index (never on _σ_ ). Record _σ|WD\P_ and add _WD \ P_ to _P_ (which contains all _Tk_<sup>_∗_-children</sup> of _D_ since _B_ ∆ _k_ is independent in _Tk_<sup>_∗_):</sup> 

      - If _D_ = _{vD}_ , _z_ 0 := _zD_ ( _σ_ ) _∈ Bk_ is already recorded and _σ_ ( _WD_ ) = _χk_ ( _z_ 0) has size _≤ dG_ ( _z_ 0) _<_ ∆ _k_ , giving _≤_ ∆<sup>_|_</sup> _k_<sup>_WD\P|_</sup> _≤_ (16∆ _k_ )<sup>_|WD\P|_</sup> choices. 

      - If _|V_ ( _D_ ) _| ≥_ 2, _y_ 0 := _ψD,σ_ ( _vD_ ) _∈ Bk_ is already recorded, fixing _D_<sup>_′_</sup> ( _σ_ ) = _D_<sup>_′_</sup> (the component of _G_ [ _Bk_ ] containing _y_ 0) and _σ_ ( _WD_ ) = _NG_ ( _D_<sup>_′_</sup> ) _∩ Hk_ . Fix a reference _σ_ 0 _∈_ Σ<sup>br</sup> _k_ agreeing with all prior choices; for any consistent _σ ∈_ Σ<sup>br</sup> _k_<sup>, setting</sup><sup>_θ_:= (</sup><sup>_σ_0</sup><sup>_|W_</sup> _D_<sup>)</sup><sup>_−_1</sup><sup>_◦_(</sup><sup>_σ|W_</sup> _D_<sup>)</sup> and _ψ_ := _ψD,σ_<sup>_−_1</sup> 0<sup>_◦ψD,σ∈_Aut(</sup><sup>_D_)gives(</sup><sup>_θ, ψ_)</sup><sup>_∈Gv_</sup> _D_<sup>_,P∩W_</sup> _D_<sup>(</sup><sup>_D, WD_),soLemma5.1(2)</sup> (∆= ∆ _k, S_ = _P_ ) bounds the choices for _σ|WD\P_ by (16∆ _k_ )<sup>_|WD\P|_</sup> . 

Disjointness of the sets _WD \ P ⊆ Hk_ bounds the product of bridge steps by (16∆ _k_ )<sup>_|Hk|_</sup> , and Lemma 3.4(1)–(2) bounds the number of distinct restrictions _σ_ 1 by 



<!-- Start of picture text -->
L− 1<br>⎛ ⎞<br>n ·  (16∆ k ) |Hk| · ∏︂ (2∆ r ) 2 |Hr| · ⎜ ∏︂ ∏︂ (2∆ r ) w ˜ T ⎟<br>(︄ Lr = −k 1 )︄ ⎝ r = k +1 T ∈Fr ( k ) ,≥ 2 ⎠ .<br><!-- End of picture text -->

- _Phase 2 (extending σ_ 1 _to L_<sup>iso</sup> _k_<sup>_)._Fixing</sup><sup>_σ_0</sup><sup>_∈_Σbr</sup> _k_<sup>with</sup><sup>_σ_0</sup><sup>_|_</sup> _Hk\L_<sup>iso</sup> _k_ = _σ_ 1, any _σ ∈_ Σ<sup>br</sup> _k_<sup>extending</sup><sup>_σ_1</sup> has _τ_ := _σ_ 0<sup>_−_1</sup> _◦ σ ∈_ Aut( _G_ [ _Hk_ ]) fixing _Hk \ L_<sup>iso</sup> _k_ pointwise and hence stabilizing _L_<sup>iso</sup> _k_ setwise; by 

32 

Lemma 3.4(1), for every _v ∈ L_<sup>iso</sup> _k_ both _v_ and _τ_ ( _v_ ) lie in _L_<sup>iso</sup> _k_ and have _NG ⊆ Hk \ L_<sup>iso</sup> _k ⊆ Hk_ , so _NG_ ( _τ_ ( _v_ )) = _NG_ [ _Hk_ ]( _τ_ ( _v_ )) = _τ_ ( _NG_ [ _Hk_ ]( _v_ )) = _τ_ ( _NG_ ( _v_ )) = _NG_ ( _v_ ). Thus _τ_ stabilizes each fiber _I_ nb( _X_ ) := _{v ∈ L_<sup>iso</sup> _k_ : _NG_ ( _v_ ) = _X}_ , which correspond bijectively via min _≺V_ ( _X_ ) _∈ Ur_ to ⨆︁ _Lr_ = _−k_ 1+1<sup>_F_</sup> _r_<sup>(</sup><sup>_k_)</sup><sup>_,_iso</sup> with _|I_ nb( _X_ ) _|_ = _w_ ˜ _T_ , giving at most<sup>∏︁</sup><sup>_L_</sup> _r_ =<sup>_−_</sup> _k_<sup>1</sup> +1 ∏︁ _T ∈Fr_<sup>(</sup><sup>_k_)</sup><sup>_,_iso</sup> _w_ ˜ _T_ ! extensions. 

Dividing the product of Phases 1 and 2 by _|_ Aut( _G_ ) _|Hk | ≥_<sup>∏︁</sup><sup>_L_</sup> _r_ =<sup>_−_</sup> _k_<sup>1</sup> +1 ∏︁ _T ∈Fr_<sup>(</sup><sup>_k_)</sup> _w_ ˜ _T_ ! (Lemma 3.4(3)), canceling all _Fr_<sup>(</sup><sup>_k_)</sup><sup>_,_iso</sup> factorials, applying _w_ ˜ _T_ ! _>_ ( _w_ ˜ _T /e_ )<sup>_w_˜</sup><sup>_T_</sup> (Lemma 2.4(1)), and taking 1 + log2( _·_ ) proves (2). 

**Proposition 6.5.** _Set βk_ :=<sup>∆</sup> _Lk_<sup>_<u>k</u>_Λ</sup><sup>_k(_0</sup><sup>_≤k≤L −_1</sup><sup>_),andforr∈{_0</sup><sup>_, . . . , L −_1</sup><sup>_}andreal_Θ</sup><sup>_∈_[1</sup><sup>_,_∆</sup><sup>_r_)</sup> _define_ 



<!-- Start of picture text -->
Er ≥ 2(Θ) := ∑︂ w ˜ T log2 .<br>(︃ 2 we ˜∆ T r )︃<br>T ∈Fr ≥ 2<br>w ˜ T ≤ Θ<br><!-- End of picture text -->

_Put C_ 1 := 10<sup>6</sup> _, and for_ 0 _≤ p < q ≤ L −_ 1 _with d_ := _q − p ≥_ 1 _set F_ ( _p, q_ ) := _C_ 1∆ _pLp_ min( _d_<sup>2</sup> _,_ ∆ _p_ ) _,_ ∆ _<u>q</u>_ Θ _q,p_ := _F_ ( _p,q_ )<sup>_,and(when_Θ</sup><sup>_q,p≥_1</sup><sup>_)c_(</sup><sup>_p, q_) :=</sup><sup>_c_1(</sup><sup>_p, q_) +</sup><sup>_c_2(</sup><sup>_p, q_)</sup><sup>_,where_</sup> 



<!-- Start of picture text -->
c 1( p, q ) := ∆ p · Lq ·  1200 log2(2 e ∆ q ) ,<br>Lp ∆ q<br>· Lq ·  7200 Θ q,p 8 e ∆ q .<br>c 2( p, q ) := 1 Θ q,p> 4  · ∆ p<br>Lp ∆ q log2(2Θ q,p ) log2 (︄ Θ q,p )︄<br><!-- End of picture text -->

_Then:_ 

_(1) For every r ∈{_ 0 _, . . . , L −_ 1 _} and_ Θ _∈_ [1 _,_ ∆ _r_ ) _,_ 



<!-- Start of picture text -->
Θ<br>Er ≥ 2(Θ) ≤ 3 |Hr|  log 2 (2 e ∆ r ) + 1200 Λ r log 2 (2 e ∆ r ) + 1 Θ > 4 ·  7200 Λ r .<br>log2(2Θ) log2 (︃ 8 e Θ∆ r )︃<br><!-- End of picture text -->

_(2) For every p ∈{_ 0 _, . . . , L −_ 1 _},_ 



<!-- Start of picture text -->
∆ p L− 1<br>∑︂ ∑︂ w ˜ T log2<br>Lp q = p +1 T ∈Fq ( p ) ,≥ 2 (︃ 2 we ˜∆ T q )︃<br>≤ 4 . 6 ∆ p|Hp| + ∆ p L ∑︂ − 1 3 |Hq|  log2(2 e ∆ q ) + L ∑︂ − 1 c ( p, q )  βq,<br>Lp q = p +1 q = p +1<br>Θ q,p≥ 1<br><!-- End of picture text -->

_with_<sup>∑︁</sup><sup>_q_</sup> _p_<sup>_−_</sup> =0<sup>1</sup> _,_ Θ _q,p≥_ 1<sup>_c_(</sup><sup>_p, q_)</sup><sup>_<_0</sup><sup>_._01</sup><sup>_foreveryq∈{_1</sup><sup>_, . . . , L −_1</sup><sup>_},and_∑︁</sup> _k_<sup>_L_</sup> =0<sup>_−_1</sup><sup>_βk<_180</sup><sup>_m._</sup> _(3) Consequently,_ Sum 1 _<_<sup><u>5</u></sup><sup>_<u>×</u>_</sup> 2<sup><u>10</u></sup> _d/_<sup><u>¯</u>4</sup> 8<sup>_<u>d</u>_¯2</sup> _m <_ 10<sup>_−_60</sup> _m <_ 10<sup>_−_50</sup> _m._ 

_Proof._ (1) If _r_ is degenerate, _G_ [ _Br_ ] has at most 3 components of size _≥_ 2, so<sup>∑︁</sup> _T ∈Fr_<sup>_≥_2</sup> _w_ ˜ _T ≤_ 3 _≤_ 3 _|Hr|_ and _Er_<sup>_≥_2(Θ)</sup><sup>_≤_3</sup><sup>_|Hr|_log</sup> 2<sup>(2</sup><sup>_e_∆</sup><sup>_r_).Suppose</sup><sup>_r_isnon-degenerate.Each</sup><sup>_T∈F_</sup> _r_<sup>_≥_2</sup> satisfies _µr_ ( _T_ ) = _w_ ˜ _T_ + _bT_ , where _bT_ := _|{D ∈B_ ∆<sup>_≥_2</sup> _r_<sup>: [(</sup><sup>_D, χr|V_(</sup><sup>_D_))] =</sup><sup>_T }|_.Classeswith</sup><sup>_µr_(</sup><sup>_T_)</sup><sup>_≥_2</sup><sup>_w_˜</sup><sup>_T_have</sup> _w_ ˜ _T ≤ bT_ and sum to _≤|B_ ∆ _r | < |Hr|_ (Lemma 3.1(1b)), contributing _< |Hr|_ log2(2 _e_ ∆ _r_ ). Remaining classes satisfy _w_ ˜ _T ≤ µr_ ( _T_ ) _<_ 2Θ _<_ 2∆ _r_ , so monotonicity of _x ↦→ x_ log2(<sup><u>2</u></sup><sup>_<u>e</u>_</sup> _x_<sup><u>∆</u></sup><sup>_<u>r</u>_)on(0</sup><sup>_,_2∆</sup><sup>_r_]gives</sup> _w_ ˜ _T_ log2(<sup><u>2</u></sup> _w_<sup>_<u>e</u>_</sup> ˜<sup><u>∆</u></sup> _T_<sup>_<u>r</u>_)</sup><sup>_≤µr_(</sup><sup>_T_) log2(</sup> _µ_<sup><u>2</u></sup> _r_<sup>_<u>e</u>_</sup> (<sup><u>∆</u></sup> _T_<sup>_<u>r</u>_</sup> )<sup>).ByLemmas6.2(3),6.3(2),andProposition6.4(1):</sup> 

33 

- on _C≤_ 2,<sup>∑︁</sup> _µr_ ( _T_ ) _≤ N≤_ 2 _≤|Hr|_ + 253 Λ _r_ ; 

- on _{T ∈C≥_ 3 : _µr_ ( _T_ ) = 1 _}_ , _|η_ 1 _| < |Hr|_ gives count _≤|Hr|_ + 5 Λ _r_ ; 

- on _{T ∈C≥_ 3 : 2 _≤ µr_ ( _T_ ) _≤_ 8 _}_ ,<sup>∑︁</sup> _µr_ ( _T_ ) _≤_ 934 Λ _r_ ; 

- when Θ _>_ 4, on _{T ∈C≥_ 3 : 9 _≤ µr_ ( _T_ ) _<_ 2Θ _}_ , set _J_ := _⌈_ log2(2Θ) _⌉≥_ 4 and _A_ := log2(8 _e_ ∆ _r_ ) _>_ 129 _≥_ 40; since Θ _<_ ∆ _r_ , _J <_ log2(4∆ _r_ ) _<_ log2(2 _e_ ∆ _r_ ) = _A −_ 2, and on 2<sup>_j−_1</sup> _< µr_ ( _T_ ) _≤_ 2<sup>_j_</sup> (4 _≤ j ≤ J_ ) we have log2( _µ_<sup><u>2</u></sup> _r_<sup>_<u>e</u>_</sup> (<sup><u>∆</u></sup> _T_<sup>_<u>r</u>_</sup> )<sup>)</sup><sup>_< A −j_.Lemma2.4(4b)boundsthisrangeby300 Λ</sup><sup>_rS_(</sup><sup>_J, A_)</sup><sup>_≤_</sup> 1800 Λ _r_<sup><u>2</u></sup> _J_<sup>_J_(</sup><sup>_A −J_+ 1)</sup><sup>_<_7200 Λ</sup><sup>_r_</sup> log2Θ(2Θ)<sup>log2(</sup><sup><u>8</u></sup><sup>_<u>e</u>_</sup> Θ<sup><u>∆</u></sup><sup>_<u>r</u>_)(sincelog2(2Θ)</sup><sup>_≤J<_log2(4Θ)).</sup> 

Since 253 + 5 + 934 = 1192 _<_ 1200, summing proves (1). 

- (2) Fix 0 _≤ p ≤ L −_ 1. For _p < q ≤ L −_ 1, Θ _q,p <_ ∆ _q_ . Terms with _w_ ˜ _T >_ Θ _q,p_ satisfy 

- 2 _we_ ˜∆ _T_ _<u>q</u> <_ 2 _eF_ ( _p, q_ ) _≤_ 2 _eC_ 1∆<sup>2</sup> _p_<sup>_Lp_;since8</sup><sup>_eC_1</sup><sup>_<_2</sup><sup>_._2</sup><sup>_×_107</sup><sup>_<_225,∆</sup><sup>_p_=2</sup><sup>_Lp−_2,andlog</sup> 2<sup>_x<_0</sup><sup>_._06</sup><sup>_x_on</sup> [127 _, ∞_ ), log2(8 _eF_ ( _p, q_ )) _<_ 25 + 2( _Lp −_ 2) + 0 _._ 06 _Lp_ = 21 + 2 _._ 06 _Lp <_ 2 _._ 3 _Lp_ (as 0 _._ 24 _·_ 127 _>_ 30 _>_ 21). By Lemma 3.4(2),<sup>∑︁</sup><sup>_L_</sup> _q_ =<sup>_−_</sup> _p_<sup>1</sup> +1 ∑︁ _T ∈Fq_<sup>(</sup><sup>_p_)</sup><sup>_,≥_2</sup> _w_ ˜ _T <_ 2 _|Hp|_ , so high- _w_ ˜ terms contribute _<_ 4 _._ 6 ∆ _p|Hp|_ , while low- ˜ _w_ terms ( _w_ ˜ _T ≤_ Θ _q,p_ , non-empty only when Θ _q,p ≥_ 1) are bounded by (1), giving the displayed level- _p_ inequality. 

   - Fix 1 _≤ q ≤ L −_ 1; note _Lq_ = _Lp_ + _d_ ( _d_ := _q − p_ ) and log2(2 _e_ ∆ _q_ ) = _Lq_ + log2( _e/_ 2) _<_ 1 _._ 01 _Lq_ . 

- _Subcase 2A (d_<sup>2</sup> _≤_ ∆ _p,_ Θ _q,p ≥_ 1 _)._ Here 2<sup>_d_</sup> _/d_<sup>2</sup> _≥ C_ 1 _Lp ≥_ 1 _._ 27 _×_ 10<sup>8</sup> ; since max1 _≤d≤_ 35 2<sup>_d_</sup> _/d_<sup>2</sup> = 2<sup>35</sup> _/_ 35<sup>2</sup> _<_ 2 _._ 81 _×_ 10<sup>7</sup> , we have _d ≥_ 36. From _Lp ≤ C_ <u>21</u><sup>_d_</sup> _d_<sup><u>2</u>,</sup> _LLp_<sup>2</sup> _<u>q</u>_<sup>=</sup><sup>_Lp_+ 2</sup><sup>_d_+</sup> _L_<sup>_<u>d</u>_2</sup> _p_<sup>_<_</sup> _C_ <u>21</u><sup>_d_</sup> _d_<sup><u>2</u>+ 2</sup><sup>_d_2,</sup> so _c_ 1( _p, q_ ) _< C_<sup><u>1212</u></sup> 1 _d_<sup><u>2</u>+</sup><sup><u>2424</u></sup> 2<sup>_dd_2</sup> _<_<sup><u>0</u></sup><sup>_<u>.</u>_</sup> _d_<sup><u>0622</u></sup> (as _d_<sup>4</sup> _/_ 2<sup>_d_</sup> decreases for _d ≥_ 6 and 2424 _·_ 36<sup>4</sup> _/_ 2<sup>36</sup> _<_ 0 _._ 06). When Θ _q,p >_ 4, log2(8 _eF_ ( _p, q_ )) _<_ 2 _._ 3 _Lp_ gives _c_ 2( _p, q_ ) _<_ <u>0</u> _<u>.</u>_ <u>01656</u> _d_<sup><u>2</u></sup> _Lp_ log _Lp_ 2(2Θ+ _d q,p_ )<sup>.</sup> If _d ≤_ 4 _Lp_ , log2(2Θ _q,p_ ) _>_ 3 gives factor _<_<sup><u>5</u></sup> 3<sup>;if</sup><sup>_d>_4</sup><sup>_Lp_,2 log2</sup><sup>_d≤Lp−_2andlog2(</sup><sup>_C_1</sup><sup>_Lp_)</sup><sup>_<Lp_give</sup> log2(2Θ _q,p_ ) _> d −_ 2 _Lp > d/_ 2, giving factor _<_ 127(1 _<u>.</u>_ <u>25</u> _d/d_ 2)<sup>_<_0</sup><sup>_._02</sup><sup>_<_</sup> 3<sup><u>5</u>.Hence</sup><sup>_c_2(</sup><sup>_p, q_)</sup><sup>_<_</sup><sup><u>0</u></sup> _d_<sup>_<u>.</u>_</sup><sup><u>032</u>,and</sup> summing over _d ≥_ 36 gives _<_ 0 _._ 092<sup>∑︁</sup><sup>_∞_</sup> _d_ =36 _d_ ( _d_ <u>1</u> _−_ 1)<sup>=</sup><sup><u>0</u></sup><sup>_<u>.</u>_</sup> 35<sup><u>092</u></sup> _<_ 0 _._ 003. 

- _Subcase 2B (d_<sup>2</sup> _>_ ∆ _p,_ Θ _q,p ≥_ 1 _)._ Here _d >_ ~~√~~ ∆ _p ≥_ 2<sup>62</sup><sup>_._5</sup> ; since 2<sup>_t−_2</sup> _>_ 100 _t_<sup>2</sup> for _t ≥_ 127, _d >_ 10 _Lp_ and _Lq <_ 1 _._ 1 _d_ . Using 2<sup>_u_</sup> _> u_<sup>5</sup> for _u ≥_ 23, 2<sup>_d_</sup> _> d_<sup>5</sup> _>_ 12 _d_<sup>4</sup> , so _c_ 1( _p, q_ ) _<_<sup><u>1212</u></sup> 127<sup>_·_</sup><sup><u>1</u></sup> _·_<sup>_<u>.</u>_</sup> 2<sup><u>21</u></sup><sup>_d_</sup><sup>_<u>d</u>_2</sup> _< d_<sup><u>12</u>.</sup> When Θ _q,p >_ 4, _F_ ( _p, q_ ) = _C_ 1∆<sup>2</sup> _p_<sup>_Lp_,log</sup> 2<sup>(</sup><sup>_C_1∆</sup><sup>_pLp_)</sup><sup>_<_2</sup><sup>_Lp<_0</sup><sup>_._2</sup><sup>_d_,andlog</sup> 2<sup>(2Θ</sup><sup>_q,p_)</sup><sup>_>_0</sup><sup>_._8</sup><sup>_d_,giving</sup> <u>7200</u> _·_ <u>2</u> _<u>.</u>_ <u>3</u> _·_ <u>1</u> _<u>.</u>_ <u>1 1 1</u> 

- _c_ 2( _p, q_ ) _< C_ 1∆ _p_ 127 _·_ 0 _._ 8<sup>_<_</sup> ∆ _p_<sup>.</sup> Summing Subcase 2B gives _<_<sup>∑︁</sup> _d>_ 2<sup>62</sup><sup>_._5</sup> _d_<sup><u>12</u>+∑︁</sup><sup>_q_</sup> _p_<sup>_−_</sup> =0<sup>1</sup> ∆ _p_<sup>_<_</sup> 2<sup>_−_62</sup> + 2<sup>_−_124</sup> . 

- Thus<sup>∑︁</sup><sup>_q_</sup> _p_<sup>_−_</sup> =0<sup>1</sup> _,_ Θ _q,p≥_ 1<sup>_c_(</sup><sup>_p, q_)</sup><sup>_<_0</sup><sup>_._003 + 2</sup><sup>_−_62 + 2</sup><sup>_−_124</sup><sup>_<_0</sup><sup>_._01.MultiplyingProposition6.4(2)(at</sup><sup>_k_=</sup><sup>_p_)</sup> by<sup>∆</sup> _Lp_<sup>_<u>p</u>_,substitutingthelevel-</sup><sup>_p_inequality,andsummingover0</sup><sup>_≤p ≤L −_1viaLemma3.3(1),(3)—</sup> specifically<sup>∑︁</sup> _p_ ∆ _Lpp_<sup>(1 + log2</sup><sup>_n_)</sup><sup>_<_</sup> log62 _<u>n</u>_ (4 _n_ )<sup>_·_1</sup><sup>_._001 log2</sup><sup>_n<_6</sup><sup>_._01</sup><sup>_n<_0</sup><sup>_._01</sup><sup>_m_,∑︁</sup> _p_ ∆ _Lpp_<sup>_|Hp|_log2(16∆</sup><sup>_p_)</sup><sup>_<_</sup> ∆ _<u>p</u>_ 

- 2<sup>∑︁</sup> _p_<sup>∆</sup><sup>_p|Hp|≤_8</sup><sup>_m_,∑︁</sup> _p Lp_ ∑︁ _r≥p_<sup>2</sup><sup>_|Hr|_log</sup> 2<sup>(2∆</sup><sup>_r_)</sup><sup>_≤_12 ∑︁</sup> _r_<sup>∆</sup><sup>_r|Hr|≤_48</sup><sup>_m_,∑︁</sup> _p_<sup>4</sup><sup>_._6∆</sup><sup>_p|Hp|≤_18</sup><sup>_._4</sup><sup>_m_,</sup> ∆ _<u>p</u>_ 

- and<sup>∑︁</sup> _p Lp_ ∑︁ _q>p_<sup>3</sup><sup>_|Hq|_log</sup> 2<sup>(2</sup><sup>_e_∆</sup><sup>_q_)</sup><sup>_≤_18</sup><sup>_._18 ∑︁</sup> _q_<sup>∆</sup><sup>_q|Hq|<_73</sup><sup>_m_—yields0</sup><sup>_._99 ∑︁</sup> _k_<sup>_L_</sup> =0<sup>_−_1</sup><sup>_βk<_(0</sup><sup>_._01 + 8 +</sup> 48 + 18 _._ 4 + 73) _m_ = 147 _._ 41 _m <_ 150 _m_ , so<sup>∑︁</sup><sup>_L_</sup> _k_ =0<sup>_−_1</sup><sup>_βk<_180</sup><sup>_m_.</sup> (3) Put Θ<sup>S1</sup> _k_ := 2∆ _k/_ 2<sup>_d/_¯8</sup> _∈_ (1 _,_ ∆ _k_ ) ( _k_ min _≤ k ≤ L −_ 1, Lemma 3.3(1)). Applying (1) at 

- Θ = Θ<sup>S1</sup> _<u>Lk</u> d_ ¯ _<u>/</u>_ 8+1 _<u>d</u>_ ¯ _k_<sup>:</sup> ∆ _k_<sup>_<_</sup> 2 _d/_<sup><u>¯</u></sup> 8 _−_ 1<sup>_<_</sup> 2 _d/_<sup><u>¯</u></sup> 8<sup>gives∑︁</sup> _k_<sup>_L_</sup> =<sup>_−_</sup> _k_<sup>1</sup> min<sup>3</sup><sup>_|Hk|_log</sup> 2<sup>(2</sup><sup>_e_∆</sup><sup>_k_)</sup><sup>_<_</sup> 2<sup><u>13</u></sup> _d/_<sup><u>¯</u></sup><sup>_<u>d</u>_</sup> 8<sup>¯</sup><sup>_m_;monotonicityof</sup><sup><u>(log2</u></sup> _u_<sup><u>(4</u></sup><sup>_u_</sup><sup><u>))2</u></sup> 

- on [2<sup>125</sup> _, ∞_ ) gives ∆<sup>_L_</sup> _<u>k</u>_<sup>2</sup> _k_<sup>_<_</sup><sup><u>( ¯</u></sup><sup>_d_</sup> 2<sup>_<u>/</u>_</sup> _d/_<sup><u>¯8+</u></sup> 8 _−_<sup>1</sup> 1<sup><u>)2</u></sup> _<_ 30 _·d_ ¯2<sup>2</sup> _d/_<sup><u>¯</u></sup> 8<sup>,bounding∑︁</sup> _k_<sup>_L_</sup> =<sup>_−_</sup> _k_<sup>1</sup> min<sup>1200 Λ</sup><sup>_k_log</sup> 2<sup>(2</sup><sup>_e_∆</sup><sup>_k_)</sup><sup>_<_</sup><sup><u>7300</u></sup> 2 _d/_<sup><u>¯</u></sup> 8<sup>_<u>d</u>_¯2</sup> _m_ ; and when Θ<sup>S1</sup> _k_<sup>_>_4,Λ</sup><sup>_k_ΘS1</sup> _k_<sup>=</sup> 2<sup>2</sup> _d/_<sup>_<u>L</u>_</sup><sup><u>¯</u></sup><sup>_<u>k</u>_</sup> 8<sup>_βk_,log</sup> 2<sup>(</sup><sup><u>8</u></sup> Θ<sup>_<u>e</u>_∆S1</sup> _k_<sup>_<u>k</u>_) =</sup> _<u>d</u>_ 8¯<sup>+ log2(4</sup><sup>_e_)</sup><sup>_<_</sup> _<u>d</u>_ 7¯<sup>,and</sup> log2(2Θ _<u>Lk</u>_<sup>S1</sup> _k_<sup>)</sup><sup>_<_</sup> 12 _<u>d</u>_ ¯<sup>(</sup><sup>_≤_</sup> 12 _<u>d</u>_ ¯<sup>if</sup><sup>_Lk≤_</sup> _<u>d</u>_ 4¯ since log2(2Θ<sup>S1</sup> _k_<sup>)</sup><sup>_>_3,and</sup><sup>_<_2if</sup><sup>_Lk>_</sup> _<u>d</u>_ 4¯<sup>sincelog2(2Θ</sup> _k_<sup>S1)=</sup><sup>_Lk−_</sup> _<u>d</u>_ 8¯<sup>_>_</sup> 2<sup><u>1</u></sup><sup>_Lk_),boundingthethird</sup> 

34 

sum by<sup><u>1200</u></sup> 7 _·_ 2 _d/_<sup><u>¯</u></sup><sup>_<u>d</u>_¯</sup> 8<sup>2</sup><sup>_·_180</sup><sup>_m <_</sup><sup><u>31000</u></sup> 2 _d/_<sup><u>¯</u></sup> 8<sup>_<u>d</u>_¯2</sup> _m_ . Thus Sum 1 _<_<sup><u>5</u></sup><sup>_<u>×</u>_</sup> 2<sup><u>10</u></sup> _d/_<sup><u>¯</u>4</sup> 8<sup>_<u>d</u>_¯2</sup> _m ≤_<sup><u>2</u></sup><sup>_<u>×</u>_</sup> 2<sup><u>2501011</u></sup> _m <_ 10<sup>_−_60</sup> _m <_ 10<sup>_−_50</sup> _m_ (as 2<sup>250</sup> = 1024<sup>25</sup> _>_ 10<sup>75</sup> ). 

## **7 Pillar II: Twin-Quotient Orbit-Freezing and Cumulative-Base Subgroup Chain** 

### **7.1 Universal Twin-Quotient Shift-Invariance** 

**Lemma 7.1.** _Suppose t_ max( _G_ ) _≥_ 3 _. Then s_ ( _G_ ) = _s_ ( _H_ ) =: _s ≤ n −_ 3 _and G_<sup>˜︁</sup><sup>_∼_</sup> = _H_<sup>˜︁</sup> _. Identifying G_ ˜︁ = _H_ ˜︁ =: _Q on_ [ _s_ ] _and setting_ Γ := Aut( _Q_ ) _, wG_ := _νG −_ **1** _∈_ Z _s≥_ 0<sup>_,andwH_:=</sup><sup>_νH−_</sup><sup>**1**</sup><sup>_∈_Z</sup><sup>_s_</sup> _≥_ 0<sup>_(so_</sup> _|wG|_ = _|wH |_ = _n − s ≥_ 3 _), the polynomial_ 



<!-- Start of picture text -->
P ˜︁( y 1 , . . . , ys ) := ∑︂(︁ yπ·wG − yπ·wH )︁ ∈ Z[ y 1 , . . . , ys ]<br>π∈ Γ<br><!-- End of picture text -->

_is non-zero, homogeneous of degree n − s, same-partition on every_ Γ _-orbit O ⊆_ [ _s_ ] _(hence globally same-partition on_ [ _s_ ] _), and satisfies DO_ ( _P_<sup>˜︁</sup> ) _≡_ 0 _for every_ Γ _-orbit O ⊆_ [ _s_ ] _(in particular D_ ( _P_<sup>˜︁</sup> ) _≡_ 0 _)._ 

_Proof._ We first establish the _No-Merging Claim_ : for any simple graph _F_ and _x ∈ Vi_ ( _V_ 1 _, . . . , Vs_ ( _F_ ) the open-twin classes of _F_ ), if _|Vi| ≥_ 2 then _s_ ( _F − x_ ) = _s_ ( _F_ ), _F_<sup>˜︂</sup> _− x_<sup>_∼_</sup> = _F_<sup>˜︁</sup> , and the twin classes of _F − x_ are _V_ 1 _, . . . , Vi \ {x}, . . . , Vs_ ( _F_ ), whereas if _|Vi|_ = 1 then _s_ ( _F − x_ ) _≤ s_ ( _F_ ) _−_ 1. Indeed, when _|Vi| ≥_ 2, pick _x_<sup>_′_</sup> _∈ Vi \ {x}_ ; for any _u, u_<sup>_′_</sup> _∈ V_ ( _F_ ) _\ {x}_ with _NF −x_ ( _u_ ) = _NF −x_ ( _u_<sup>_′_</sup> ), we have _x_<sup>_′_</sup> _∈ NF_ ( _u_ ) _⇐⇒ x_<sup>_′_</sup> _∈ NF_ ( _u_<sup>_′_</sup> ), and since _NF_ ( _x_ ) = _NF_ ( _x_<sup>_′_</sup> ) is disjoint from _{x, x_<sup>_′_</sup> _}_ , _x ∈ NF_ ( _u_ ) _⇐⇒ x ∈ NF_ ( _u_<sup>_′_</sup> ), forcing _NF_ ( _u_ ) = _NF_ ( _u_<sup>_′_</sup> ); when _|Vi|_ = 1, each _Vj_ ( _j̸_ = _i_ ) remains inside a single twin class of _F − x_ , giving _s_ ( _F − x_ ) _≤ s_ ( _F_ ) _−_ 1. 

Because _G_ is connected on _n ≥_ 4 vertices, _s_ ( _G_ ) _≥_ 2. Pick a twin class _V_ 1 of _G_ of size _≥_ 3 and _v ∈ V_ ( _G_ ) _\ V_ 1; then _t_ max( _G − v_ ) _≥_ 3. From _D_ ( _G_ ) = _D_ ( _H_ ), some _z ∈ V_ ( _H_ ) satisfies _H − z_<sup>_∼_</sup> = _G − v_ , so 3 _≤ t_ max( _H − z_ ) _≤_ 2 _t_ max( _H_ ) (each twin class of _H − z_ splits into at most two in _H_ ), giving _t_ max( _H_ ) _≥_ 2. By the No-Merging Claim, _s_ ( _G_ ) = max _v∈V_ ( _G_ ) _s_ ( _G − v_ ) = max _z∈V_ ( _H_ ) _s_ ( _H − z_ ) = _s_ ( _H_ ) =: _s_ , and the matched sub-decks _D_ twin( _F_ ) := _{{_ [ _F − x_ ] : _s_ ( _F − x_ ) = _s}}_ ( _F ∈{G, H}_ ) consist of deletions from classes of size _≥_ 2, giving _G_<sup>˜︁</sup><sup>_∼_</sup> = _H_<sup>˜︁</sup> . 

Identify _G_<sup>˜︁</sup> = _H_<sup>˜︁</sup> =: _Q_ on [ _s_ ] and put _N_<sup>_′_</sup> := _n − s ≥_ 2. Notice _Q_ is open-twin-free ( _NQ_ ( _i_ ) = _NQ_ ( _j_ ) = _⇒ NG_ ( _Vi_ ) = _NG_ ( _Vj_ ) = _⇒ i_ = _j_ ), so _G̸_<sup>_∼_</sup> = _H ⇐⇒ wG ∈/_ Γ _· wH_ , whence [ _y_<sup>_wG_</sup> ] _P_<sup>˜︁</sup> = _|_ StabΓ( _wG_ ) _| ≥_ 1 and _P_<sup>˜︁</sup> _̸ ≡_ 0. Deleting a vertex from _Vi_ ( _wG_ ( _i_ ) _≥_ 1) produces the _Q_ -blow-up of vector _wG −_ **e** _i_ with multiplicity _wG_ ( _i_ ) + 1 in _D_ twin( _G_ ); hence _D_ twin( _G_ ) = _D_ twin( _H_ ) is equivalent to _D_ +( _P_<sup>˜︁</sup> ) _≡_ 0, where _D_ +( _y_<sup>_u_</sup> ) :=<sup>∑︁</sup> _i_ : _ui≥_ 1<sup>(</sup><sup>_ui_+ 1)</sup><sup>_yu−_</sup><sup>**e**</sup><sup>_i_.SettingΛ(</sup><sup>_yu_):=(∏︁</sup><sup>_s_</sup> _j_ =1<sup>(</sup><sup>_uj_+ 1))</sup><sup>_yu_,every</sup> monomial _y_<sup>_u_</sup> ( _u ∈_ Z<sup>_s_</sup> _≥_ 0<sup>)satisfies</sup> 



<!-- Start of picture text -->
s<br>(Λ  ◦D +)( y u ) = ∑︂ ( ui  + 1)(︂ ui ∏︂( uj + 1))︂ y u− e i = (︂∏︂ s ( uj + 1))︂ ∑︂ uiy u− e i = ( D ◦ Λ)( y u ) .<br>i : ui≥ 1 j̸ = i j =1 i =1<br>Hence<br>P ˆ︁ := Λ( P  ˜︁) = (︂∏︂ s νG ( i ))︂∑︂ y π·wG − (︂∏︂ s νH ( i ))︂∑︂ y π·wH<br>i =1 π∈ Γ i =1 π∈ Γ<br><!-- End of picture text -->

Hence 

satisfies _D_ ( _P_<sup>ˆ︁</sup> ) = Λ( _D_ +( _P_<sup>˜︁</sup> )) _≡_ 0. Since _N_<sup>_′_</sup> _≥_ 2, _P_<sup>ˆ︁</sup> ( **1** ) = _P_<sup>ˆ︁</sup> ( **0** ) = 0 gives<sup>∏︁</sup><sup>_s_</sup> _i_ =1<sup>_νG_(</sup><sup>_i_) =∏︁</sup><sup>_s_</sup> _i_ =1<sup>_νH_(</sup><sup>_i_)</sup><sup>_≥_1,</sup> so _D_ ( _P_<sup>˜︁</sup> ) _≡_ 0. If _N_<sup>_′_</sup> = 2, then _t_ max( _G_ ) _≥_ 3 forces _wG_ = 2 **e** _i_ 0, so<sup>∏︁</sup> _νH_ ( _i_ ) = 3 forces _wH_ = 2 **e** _j_ 0, and _D_ ( _P_<sup>˜︁</sup> ) = 2<sup>∑︁</sup> _π∈_ Γ<sup>(</sup><sup>_y_</sup> _π_ ( _i_ 0)<sup>_−y_</sup> _π_ ( _j_ 0)<sup>)</sup><sup>_≡_0forces</sup><sup>_i_0</sup><sup>_∈_Γ</sup><sup>_· j_0,contradicting</sup><sup>_wG∈/_Γ</sup><sup>_· wH_.Thus</sup><sup>_N′≥_3(so</sup> _s ≤ n −_ 3). 

35 

Write _PG_ :=<sup>∑︁</sup> _π∈_ Γ<sup>_yπ·wG_and</sup><sup>_PH_:=∑︁</sup> _π∈_ Γ<sup>_yπ·wH_.ForanyΓ-orbit</sup><sup>_O⊆_[</sup><sup>_s_],put</sup><sup>_SG_(</sup><sup>_O_):=</sup> ∑︁ _i∈O_<sup>_wG_(</sup><sup>_i_)and</sup><sup>_SH_(</sup><sup>_O_) :=∑︁</sup> _i∈O_<sup>_wH_(</sup><sup>_i_).If</sup><sup>_SG_(</sup><sup>_O_)</sup><sup>_̸_=</sup><sup>_SH_(</sup><sup>_O_),assumebysymmetry</sup><sup>_SG_(</sup><sup>_O_)</sup><sup>_> SH_(</sup><sup>_O_).</sup> In 0 _≡ D_ ( _P_<sup>˜︁</sup> ) = _DO_ ( _PG_ ) + _D_ [ _s_ ] _\O_ ( _PG_ ) _− DO_ ( _PH_ ) _− D_ [ _s_ ] _\O_ ( _PH_ ), the unique term of _O_ -degree _SG_ ( _O_ ) is _D_ [ _s_ ] _\O_ ( _PG_ ), forcing _SG_ ( _O_ ) = _N_<sup>_′_</sup> ; then at _O_ -degree _N_<sup>_′_</sup> _−_ 1, _DO_ ( _PG_ ) (coefficient sum _|_ Γ _|N_<sup>_′_</sup> ) would have to cancel _D_ [ _s_ ] _\O_ ( _PH_ ) when _SH_ ( _O_ ) = _N_<sup>_′_</sup> _−_ 1 (coefficient sum _|_ Γ _|·_ 1), contradicting _N_<sup>_′_</sup> _≥_ 3. Thus _SG_ ( _O_ ) = _SH_ ( _O_ ) =: _dO_ for every Γ-orbit _O_ , splitting _D_ ( _P_<sup>˜︁</sup> ) _≡_ 0 and _D_ +( _P_<sup>˜︁</sup> ) _≡_ 0 into _DO_ ( _P_<sup>˜︁</sup> ) _≡_ 0 and _D_ + _,O_ ( _P_<sup>˜︁</sup> ) _≡_ 0 ( _D_ + _,O_ ( _y_<sup>_u_</sup> ) :=<sup>∑︁</sup> _i∈O_ : _ui≥_ 1<sup>(</sup><sup>_ui_+ 1)</sup><sup>_yu−_</sup><sup>**e**</sup><sup>_i_).</sup> 

If _dO_ = 0, _wG|O_ = _wH |O_ = **0** . If _dO ≥_ 1, pick _i ∈O_ with _wG_ ( _i_ ) _≥_ 1; since _DO_ ( _P_<sup>˜︁</sup> ) _≡_ 0, some _π_ 0 _∈_ Γ and _j ∈O_ satisfy _π_ 0 _· wH −_ **e** _j_ = _wG −_ **e** _i_ , so ( _π_ 0 _· wH_ ) _|_ [ _s_ ] _\O_ = _wG|_ [ _s_ ] _\O_ . Replacing _wH_ by _π_ 0 _· wH_ and putting Γ0 := StabΓ( _wG|_ [ _s_ ] _\O_ ), the extracted polynomial _PO_ ( _yO_ ) := [ _y_ [ _ws_ ] _G\O|_ [ _s_ ] _\O_ ] _P_<sup>˜︁</sup> = ∑︁ _π∈_ Γ0<sup>(</sup><sup>_y_</sup> _O_<sup>_π·_(</sup><sup>_wG|O_)</sup> _− yO_<sup>_π·_(</sup><sup>_wH|O_)</sup> ) satisfies _DO_ ( _PO_ ) _≡_ 0 and _D_ + _,O_ ( _PO_ ) _≡_ 0. Evaluating ( _D_ + _,O − DO_ )( _PO_ ) _≡_ 0 at **1** gives _|_ supp( _wG|O_ ) _|_ = _|_ supp( _wH |O_ ) _|_ . For 1 _≤ k ≤ dO −_ 1, applying the linear functional _Lk_ ( _yO_<sup>_u_) :=∑︁</sup> _i∈O_ (︁ _uki_ )︁ ( _|u|_ = _dO_ ) via _Lk_ ( _DO_ ( _yOu_<sup>)) = (</sup><sup>_dO −k_)</sup><sup>_Lk_(</sup><sup>_y_</sup> _O_<sup>_u_)to</sup><sup>_DO_(</sup><sup>_PO_)</sup><sup>_≡_0gives</sup> ∑︁ _i∈O_ (︁ _wGk_ ( _i_ ))︁ = ∑︁ _i∈O_ (︁ _wHk_ ( _i_ ))︁, while at _k_ = _dO_ both equal **1** _{|_ supp( _wF |O_ ) _|_ = 1 _}_ ; triangular inversion yields same-partition equality on _O_ . 

### **7.2 High-Ratio Orbit-Freezing on the Twin Quotient** 

Whenever _t_ max( _G_ ) _≥_ 3, use the notation _Q_ = _G_<sup>˜︁</sup> = _H_<sup>˜︁</sup> on [ _s_ ], Γ = Aut( _Q_ ), _wG, wH_ , and _P_<sup>˜︁</sup> of Lemma 7.1, put _S_ := StabΓ( _wG_ ) = StabΓ( _νG_ ), and write _d_<sup>˜</sup> _G_ ( _u_ ) :=<sup>∑︁</sup> _i∈NQ_ ( _u_ )<sup>_νG_(</sup><sup>_i_)forthecommon</sup> _G_ -degree of vertices in _Vu_ ( _u ∈ V_ ( _Q_ )). For _k ∈{k_ min _, . . . , L −_ 1 _}_ and _j ≥_ 3, define 



<!-- Start of picture text -->
I mid(2 j ) := {︁ i ∈ V  ( Q ) : 2 j− 2 ≤ νG ( i )  ≤ 2 j }︁ ,<br>Γ˜︁band(2 j ) := {︁ π ∈ Γ :  νG ( π− 1( i )) =  νG ( i ) ∀ i ∈/ I mid(2 j )}︁ ,<br>d inv( u ) := ∑︂ νG ( i ) + 2 j− 2⃓⃓ NQ ( u )  ∩ I mid(2 j ) ( u ∈ V  ( Q )) ,<br>i∈NQ ( u ) \I mid(2 j )<br>I ∗ = I hi-ratio( k, j ) := {︁ i ∈ I mid(2 j ) :  d inv( u )  ≥ 14 ∆ k ∀ u ∈ NQ ( i ) }︁ ,<br>Γ ∗ = Γhi-ratio( k, j ) := {︁ π ∈ Γ :  νG ( π− 1( i )) =  νG ( i ) ∀ i ∈/ I ∗ }︁ .<br><!-- End of picture text -->

- **Lemma 7.2.** _Assume t_ max( _G_ ) _≥_ 3 _. For every k ∈{k_ min _, . . . , L −_ 1 _} and every integer j ≥_ 3 _: (1)_ Γ<sup>˜︁</sup> band(2<sup>_j_</sup> ) _≤_ Γ _stabilizes I_ mid(2<sup>_j_</sup> ) _setwise, satisfies_<sup><u>1</u></sup> 4<sup>_d_˜</sup><sup>_G_(</sup><sup>_u_)</sup><sup>_≤d_inv(</sup><sup>_u_)</sup><sup>_≤d_˜</sup><sup>_G_(</sup><sup>_u_)</sup><sup>_andd_inv(</sup><sup>_π_(</sup><sup>_u_)) =</sup> _d_ inv( _u_ ) _for all u ∈ V_ ( _Q_ ) _and π ∈_ Γ<sup>˜︁</sup> band(2<sup>_j_</sup> ) _, and stabilizes I_<sup>_∗_</sup> _setwise. Moreover, Ik ∩I_ mid(2<sup>_j_</sup> ) _⊆ I_<sup>_∗_</sup> _and S ≤_ Γ<sup>_∗_</sup> _≤_ Γ<sup>˜︁</sup> band(2<sup>_j_</sup> ) _≤_ Γ _._ 

_(2) We have_ 



<!-- Start of picture text -->
∑︂ νG ( i ) ≤ 8 + 1300 log2(︁2[︁Γ ∗ :  S ]︁)︁ ( j = 3) ,<br>i∈Ik<br>3 ≤νG ( i ) ≤ 8<br>∑︂ νG ( i ) ≤ 2 j + 300 j −  ·  2 1 j log2 (︁2[︁Γ ∗ :  S ]︁)︁ ( j ≥ 4) .<br>i∈Ik<br>2 j− 1 <νG ( i ) ≤ 2 j<br><!-- End of picture text -->

_Proof._ (1) Every _π ∈_ Γ<sup>˜︁</sup> band(2<sup>_j_</sup> ) maps _V_ ( _Q_ ) _\ I_ mid(2<sup>_j_</sup> ) bijectively onto itself and hence stabilizes _I_ mid(2<sup>_j_</sup> ) setwise, making Γ<sup>˜︁</sup> band(2<sup>_j_</sup> ) _≤_ Γ. On _I_ mid(2<sup>_j_</sup> ), 2<sup>_j−_2</sup> _≤ νG_ ( _i_ ) _≤_ 4 _·_ 2<sup>_j−_2</sup> , giving<sup><u>1</u></sup> 4<sup>_d_˜</sup><sup>_G_(</sup><sup>_u_)</sup><sup>_≤_</sup> _d_ inv( _u_ ) _≤ d_<sup>˜</sup> _G_ ( _u_ ), _d_ inv( _π_ ( _u_ )) = _d_ inv( _u_ ), and _π_ ( _I_<sup>_∗_</sup> ) = _I_<sup>_∗_</sup> for all _π ∈_ Γ<sup>˜︁</sup> band(2<sup>_j_</sup> ). By Lemma 3.2(1), every 

36 

_i ∈Ik ∩ I_ mid(2<sup>_j_</sup> ) has _NG_ ( _Vi_ ) _⊆ Hk_ , so every _u ∈ NQ_ ( _i_ ) satisfies _d_ inv( _u_ ) _≥_<sup><u>1</u></sup> 4<sup>_d_˜</sup><sup>_G_(</sup><sup>_u_)</sup><sup>_≥_</sup><sup><u>1</u></sup> 4<sup>∆</sup><sup>_k_,placing</sup> _i ∈ I_<sup>_∗_</sup> . Since _I_<sup>_∗_</sup> _⊆ I_ mid(2<sup>_j_</sup> ) is Γ<sup>˜︁</sup> band(2<sup>_j_</sup> )-invariant, _S ≤_ Γ<sup>_∗_</sup> _≤_ Γ<sup>˜︁</sup> band(2<sup>_j_</sup> ). (2) Put _N_ mid :=<sup>∑︁</sup> _i∈I_ mid(2<sup>_j_</sup> )<sup>(</sup><sup>_νG_(</sup><sup>_i_)</sup><sup>_−_2</sup><sup>_j−_2).If</sup><sup>_N_mid</sup><sup>_≤_1(including</sup><sup>_I_mid(2</sup><sup>_j_)=</sup><sup>_∅_),atmostone</sup> _i ∈ I_ mid(2<sup>_j_</sup> ) has _νG_ ( _i_ ) _>_ 2<sup>_j−_2</sup> , so the left-hand sum is _≤_ 2<sup>_j_</sup> ( _≤_ 8 when _j_ = 3) and (2) holds trivially. Assume _N_ mid _≥_ 2 (so _I_ mid(2<sup>_j_</sup> ) _̸_ = _∅_ ). Apply Lemma 4.3 to _R_ := _P_<sup>˜︁</sup> (with _v_ = _wG_ ) at ( _t_ 0 _, t_ 1) = (2<sup>_j−_2</sup> _−_ 1 _,_ 2<sup>_j_</sup> _−_ 1), noting _t_ 0 _≤ wG_ ( _i_ ) _≤ t_ 1 _⇐⇒ i ∈ I_ mid(2<sup>_j_</sup> ). This yields a homogeneous _DI_ mid(2 _j_ )-invariant polynomial _F_ mid = _F_<sup>+</sup> _− F_<sup>_−_</sup> of degree _N_ mid _≥_ 2 with leading coefficient _|S|_ at ( _νG −_ 2<sup>_j−_2</sup> **1** ) _|I_ mid(2 _j_ ), where 



<!-- Start of picture text -->
(︁( π·νG ) − 2 j− 2 1 )︁⃓⃓ (︁( π·νH ) − 2 j− 2 1 )︁⃓⃓<br>F + := ∑︂ y I mid(2 j ) , F − := ∑︂ y I mid(2 j ) ,<br>π∈ ˜︁ Γband(2 j ) π∈ Π H<br><!-- End of picture text -->

and Π _H_ := _{π ∈_ Γ : _νH_ ( _π_<sup>_−_1</sup> ( _i_ )) = _νG_ ( _i_ ) _∀ i ∈/ I_ mid(2<sup>_j_</sup> ) _}_ . Since _F_ mid( **1** ) = 0, Π _H̸_ = _∅_ ; fixing _π_ 0 _∈_ Π _H_ , we have Π _H_ = Γ<sup>˜︁</sup> band(2<sup>_j_</sup> ) _π_ 0, and for _π_ = _σπ_ 0 ( _σ ∈_ Γ<sup>˜︁</sup> band(2<sup>_j_</sup> )), (( _σπ_ 0 _· νH_ ) _−_ 2<sup>_j−_2</sup> **1** ) _|I_ mid(2 _j_ ) = _σ ·_ (︁(( _π_ 0 _· νH_ ) _−_ 2 _j−_ 2 **1** ) _|I_ mid(2 _j_ ))︁. Let _O_ 1 _, . . . , Oq_ be the Γ˜︁band(2 _j_ )-orbits on _I_ mid(2 _j_ ). Every monomial in _F_<sup>+</sup> (respectively _F_<sup>_−_</sup> ) has the same orbit-degree tuple **a** _G_ = ( _aG_ ( _O_ 1) _, . . . , aG_ ( _Oq_ )) (respectively **a** _H_ ), with<sup>∑︁</sup> _t_<sup>_aG_(</sup><sup>_Ot_) =∑︁</sup> _t_<sup>_aH_(</sup><sup>_Ot_) =</sup><sup>_N_mid</sup><sup>_≥_2.</sup> 

We claim **a** _G_ = **a** _H_ . If not, pick distinct orbits _O_ 1 _, O_ 2 with _aG_ ( _O_ 1) _> aH_ ( _O_ 1) _≥_ 0 and _aH_ ( _O_ 2) _> aG_ ( _O_ 2) _≥_ 0, and expand<sup>∑︁</sup> _t_<sup>_DO_</sup> _t_<sup>(</sup><sup>_F_+) =∑︁</sup> _t_<sup>_DO_</sup> _t_<sup>(</sup><sup>_F −_):</sup> 

- if **a** _G̸_ = _N_ mid **e** _O_ 1, some _O_ 3 _̸_ = _O_ 1 has _aG_ ( _O_ 3) _≥_ 1, giving _DO_ 3( _F_<sup>+</sup> ) _̸ ≡_ 0 (positive coefficients) of _O_ 1-degree _aG_ ( _O_ 1) _> aH_ ( _O_ 1), impossible; 

- if **a** _H̸_ = _N_ mid **e** _O_ 2, some _O_ 4 _̸_ = _O_ 2 has _aH_ ( _O_ 4) _≥_ 1, giving _DO_ 4( _F_<sup>_−_</sup> ) _̸ ≡_ 0 of _O_ 2-degree _aH_ ( _O_ 2) _> aG_ ( _O_ 2), impossible; 

- otherwise **a** _G_ = _N_ mid **e** _O_ 1 and **a** _H_ = _N_ mid **e** _O_ 2, so _DO_ 1( _F_<sup>+</sup> ) _̸ ≡_ 0 has _O_ 1-degree _N_ mid _−_ 1 _≥_ 1 while _D_ ( _F_<sup>_−_</sup> ) has _O_ 1-degree 0, impossible. 

Thus **a** _G_ = **a** _H_ ; pairwise distinctness of **a** _G −_ **e** _Ot_ separates _DI_ mid(2 _j_ )( _F_ mid) _≡_ 0 into _DOt_ ( _F_ mid) _≡_ 0 for every _Ot_ , whence _DI ∗_ ( _F_ mid) _≡_ 0 by (1). Set _N_<sup>_∗_</sup> :=<sup>∑︁</sup> _i∈I_<sup>_∗_(</sup><sup>_νG_(</sup><sup>_i_)</sup><sup>_−_2</sup><sup>_j−_2).If</sup><sup>_N∗_=0(including</sup><sup>_I∗_=</sup><sup>_∅_),theleft-handsumof(2)is0</sup> ( _νG−_ 2<sup>_j−_2</sup> **1** ) _|I_ mid(2 _j_ ) _\I∗_ (by _Ik ∩ I_ mid(2<sup>_j_</sup> ) _⊆ I_<sup>_∗_</sup> ). If _N_<sup>_∗_</sup> _≥_ 1, extracting [ _y_ ] _F_ mid yields a homogeneous _I_ mid(2<sup>_j_</sup> ) _\I_<sup>_∗_</sup> _DI ∗_ -invariant polynomial _F_<sup>_∗_</sup> ( _yI ∗_ ) of degree _N_<sup>_∗_</sup> with leading coefficient _|S|_ and _∥F_<sup>_∗_</sup> _∥_ 1 = 2 _|_ Γ<sup>_∗_</sup> _|_ . For _j_ = 3, maximum exponent is _≤_ 6 and _νG_ ( _i_ ) _≤_ 3( _νG_ ( _i_ ) _−_ 2) on 3 _≤ νG_ ( _i_ ) _≤_ 8, so Theorem 4.2(2) at _t_ = 6 gives 3 _N_<sup>_∗_</sup> _≤_ log<sup><u>3600</u></sup> 2 7<sup>log2(2[Γ</sup><sup>_∗_:</sup><sup>_S_])</sup><sup>_<_1300 log2(2[Γ</sup><sup>_∗_:</sup><sup>_S_])(since75= 16807</sup><sup>_>_16384 = 214=</sup><sup>_⇒_</sup> log36002 7<sup>_<_</sup><sup><u>18000</u></sup> 14 _<_ 1300). For _j ≥_ 4, Theorem 4.2(2) at _t_ = 3 _·_ 2<sup>_j−_2</sup> and _νG_ ( _i_ ) _≤_ 2( _νG_ ( _i_ ) _−_ 2<sup>_j−_2</sup> ) on 2<sup>_j−_1</sup> _< νG_ ( _i_ ) _≤_ 2<sup>_j_</sup> give 2 _N_<sup>_∗_</sup> _≤_<sup><u>300</u></sup> _j−_<sup>_·_</sup> 1<sup><u>2</u></sup><sup>_j_log2(2[Γ</sup><sup>_∗_:</sup><sup>_S_]).</sup> 

**7.3 Cumulative-Base Subgroup Chain and Collapse of**<sup>∑︁</sup> _Ek_<sup>(2)</sup><sup>_,≥_3</sup> **Proposition 7.3.** _For every p ∈{_ 0 _, . . . , L −_ 1 _}, define_ 



<!-- Start of picture text -->
L− 1 L− 1<br>Up +2 := 1 + log2  n + 5 ∑︂ |Hq|  log2(2∆ q ) + 3 ∑︂ ∑︂ w ˜ T log2 .<br>(︃ 2 ew ˜∆ T s′ )︃<br>q = p s ′ = p +1 T ∈F ( p ) ,≥ 2<br>s ′<br><!-- End of picture text -->

_Then:_ 

37 

- _(1) Assuming t_ max( _G_ ) _≥_ 3 _, for every k ∈{k_ min _, . . . , L −_ 1 _} (p_ := _k −_ 2 _≥_ 122 _) and every integer j ≥_ 3 _, uniformly in j,_ log2(︁2[︁Γhi _-_ ratio( _k, j_ ) : _S_ ]︁)︁ _≤Uk._ 



<!-- Start of picture text -->
∆ k =<br>(2) We have ∑︁ L k = − k 1 min Lk Uk <  2000  m, and unconditionally (including t max( G )  ≤ 2 , where E k (2) ,≥ 3<br>0 ),<br>L− 1<br>E (2) ,≥ 3 < 5  ×  105 d ¯2 m < 10 − 60 m < 10 − 50 m.<br>∑︂ k<br>2 d/ ¯ 8<br>k = k min<br><!-- End of picture text -->

_Proof._ (1) Fix _k ∈{k_ min _, . . . , L −_ 1 _}_ , _p_ := _k −_ 2 _≥_ 122, and _j ≥_ 3; put _I_<sup>_∗_</sup> := _I_ hi-ratio( _k, j_ ) and Γ<sup>_∗_</sup> := Γhi-ratio( _k, j_ ). For _r ∈{k, . . . , L_ + 2 _}_ , set _H_ ˜︁ _r_ inv := _{u ∈ V_ ( _Q_ ) : _d_ inv( _u_ ) _≥_ <u>14</u><sup>∆</sup><sup>_r}_,</sup> _U_ ˜︁ _r_ inv := _H_<sup>˜︁</sup> _r_<sup>inv</sup> _\ H_<sup>˜︁</sup> _r_<sup>inv</sup> +1<sup>(</sup><sup>_k≤r≤L_+ 1),and</sup><sup>_H_˜︁</sup><sup>_t_:=</sup><sup>_{u∈V_(</sup><sup>_Q_):</sup><sup>_d_˜</sup><sup>_G_(</sup><sup>_u_)</sup><sup>_≥_∆</sup><sup>_t}_(</sup><sup>_|H_˜︁</sup><sup>_t|≤|Ht|_,</sup><sup>_H_˜︁</sup><sup>_t_=</sup><sup>_∅_</sup> for _t ≥ L_ ). Lemma 7.2(1) gives _H_<sup>˜︁</sup> _r ⊆ H_<sup>˜︁</sup> _r_<sup>inv</sup> _⊆ H_<sup>˜︁</sup> _r−_ 2 (so _H_<sup>˜︁</sup> _L_<sup>inv</sup> +2<sup>=</sup><sup>_∅_and</sup><sup>_H_˜︁</sup> _k_<sup>inv</sup> = _∅_ ), and Γ<sup>_∗_</sup> stabilizes every _H_<sup>˜︁</sup> _r_<sup>inv</sup> and _U_<sup>˜︁</sup> _r_<sup>inv</sup> _H_<sup>inv</sup> _H_<sup>inv</sup> setwise. Moreover, _K_<sup>_∗_</sup> := _{π ∈_ Γ<sup>_∗_</sup> : _π|_ ˜︁ _k_ = id ˜︁ _k_<sup>_}_satisfies</sup><sup>_K∗≤S_because</sup> every _i ∈ I_<sup>_∗_</sup> has _NQ_ ( _i_ ) _⊆ H_<sup>˜︁</sup> _k_<sup>inv</sup> and _Q_ is open-twin-free. For _r ∈{k, . . . , L_ +2 _}_ , put _Cr_<sup>inv</sup> := Comp( _Q−H_<sup>˜︁</sup> _r_<sup>inv</sup> ) and _Cr_<sup>inv</sup><sup>_,_(</sup><sup>_k_)</sup> := _{M ∈Cr_<sup>inv</sup> : _V_ ( _M_ ) _∩H_<sup>˜︁</sup> _k_<sup>inv</sup> = _∅}_ . Construct cumulative base sets _B≥_<sup>base</sup> _L_ +2<sup>_⊆B_</sup> _≥_<sup>base</sup> _L_ +1<sup>_⊆· · · ⊆B_</sup> _≥_<sup>base</sup> _k ⊆ V_ ( _Q_ ) downward so that at each _r_ : (J1) _|V_ ( _M_ ) _∩ B≥_<sup>base</sup> _r_<sup>_|_= 1forall</sup><sup>_M∈C_</sup> _r_<sup>inv</sup><sup>_,_(</sup><sup>_k_)</sup> ; and (J2) _|V_ ( _M_ ) _∩ B≥_<sup>base</sup> _r_<sup>_| ≤_1forall</sup><sup>_M∈C_</sup> _r_<sup>inv.At</sup> _r_ = _L_ +2, _Q_ is connected and _CL_<sup>inv</sup> +2<sup>=</sup><sup>_{Q}_;pick</sup><sup>_uQ∈V_(</sup><sup>_Q_) and set</sup><sup>_B_</sup> _L_<sup>base</sup> +2<sup>=</sup><sup>_B_</sup> _≥_<sup>base</sup> _L_ +2<sup>:=</sup><sup>_{uQ}_.Given</sup> _B≥_<sup>base</sup> _r_ +1<sup>(</sup><sup>_k≤r≤L_+ 1),define</sup> 

New _r_ := {︁ _M ′ ∈Cr_ inv : _V_ ( _M_<sup>_′_</sup> ) _∩ B≥_<sup>base</sup> _r_ +1<sup>=</sup><sup>_∅_and</sup><sup>_V_(</sup><sup>_M′_)</sup><sup>_∩H_˜︁</sup> _k_<sup>inv</sup> = _∅_ }︁ 

(so New _k_ = _∅_ ). Each _M_<sup>_′_</sup> _∈_ New _r_ ( _k_ + 1 _≤ r ≤ L_ + 1) lies in a unique _M ∈Cr_<sup>inv</sup> +1<sup>_,_(</sup><sup>_k_)</sup> ; since _|V_ ( _M_ ) _∩ B≥_<sup>base</sup> _r_ +1<sup>_|_=1while</sup><sup>_V_(</sup><sup>_M′_)</sup><sup>_∩B_</sup> _≥_<sup>base</sup> _r_ +1<sup>=</sup><sup>_∅_,</sup><sup>_M′_isapropersubgraphof</sup><sup>_M_andthushasa</sup> neighbor _hM ′ ∈ U_<sup>˜︁</sup> _r_<sup>inv</sup> . Choosing _uM ′ ∈ V_ ( _M_<sup>_′_</sup> ) _∩ NQ_ ( _hM ′_ ) (canonically below for Type 4) and setting _Br_<sup>base</sup> := _{uM ′_ : _M_<sup>_′_</sup> _∈_ New _r}_ and _B≥_<sup>base</sup> _r_ := _B≥_<sup>base</sup> _r_ +1<sup>_⊔B_</sup> _r_<sup>base</sup> preserves (J1)–(J2). Form the subgroup chain Γ<sup>_∗_</sup> _≥_ Γ<sup>(</sup><sup>_L_+2)</sup> _≥_ Γ<sup>˜︁(</sup><sup>_L_+1)</sup> _≥_ Γ<sup>(</sup><sup>_L_+1)</sup> _≥· · · ≥_ Γ<sup>˜︁(</sup><sup>_k_)</sup> = Γ<sup>(</sup><sup>_k_)</sup> _≤ K_<sup>_∗_</sup> _≤ S_ , Note where Γ<sup>(</sup><sup>_r_)</sup> := _{π ∈_ Γ<sup>_∗_</sup> : _π|H_ ˜︁ _r_<sup>inv</sup> _∪B≥_<sup>base</sup> _r_ = id _}_ and Γ<sup>˜︁(</sup><sup>_r_)</sup> := _{π ∈_ Γ<sup>_∗_</sup> : _π|H_ ˜︁ _r_<sup>inv</sup> _∪B≥_<sup>base</sup> _r_ +1<sup>=id</sup><sup>_}_.</sup> [Γ<sup>_∗_</sup> : Γ<sup>(</sup><sup>_L_+2)</sup> ] _≤|V_ ( _Q_ ) _| ≤ n_ . 

- _Step A (_ [Γ<sup>(</sup><sup>_r_+1)</sup> : Γ<sup>˜︁(</sup><sup>_r_)</sup> ] _, k ≤ r ≤ L_ + 1 _)._ Every _u ∈ V_ ( _M_ ) ( _M ∈Cr_<sup>inv</sup> +1<sup>)has</sup><sup>_dQ_(</sup><sup>_u_)</sup><sup>_≤d_˜</sup><sup>_G_(</sup><sup>_u_)</sup><sup>_≤_</sup> 4 _d_ inv( _u_ ) _<_ 2∆ _r_ , so ∆( _M_ ) _≤_ 2∆ _r_ . For _M ∈Cr_<sup>inv</sup> +1<sup>_,_(</sup><sup>_k_)</sup> with _{uM }_ = _V_ ( _M_ ) _∩ B≥_<sup>base</sup> _r_ +1<sup>and</sup><sup>_WM_:=</sup> _V_ ( _M_ ) _∩ U_<sup>˜︁</sup> _r_<sup>inv</sup> , Γ<sup>(</sup><sup>_r_+1)</sup> fixes _uM_ and stabilizes _M_ and _WM_ , so Lemma 5.1(1) (∆= 2∆ _r_ ) gives _|_ Γ<sup>(</sup><sup>_r_+1)</sup> _|WM | ≤_ (32∆ _r_ )<sup>_|WM|_</sup> . Since _U_<sup>˜︁</sup> _r_<sup>inv</sup> =<sup>⨆︁</sup> _M ∈C_<sup>inv</sup><sup>_,_(</sup><sup>_k_)</sup> _WM_ and _|U_<sup>˜︁</sup> _r_<sup>inv</sup> _| ≤|H_<sup>˜︁</sup> _r−_ 2 _| ≤|Hr−_ 2 _|_ , we _r_ +1 

- obtain [Γ<sup>(</sup><sup>_r_+1)</sup> : Γ<sup>˜︁(</sup><sup>_r_)</sup> ] _≤_ (32∆ _r_ )<sup>_|Hr−_2</sup><sup>_|_</sup> . 

- _Step B (_ [Γ<sup>˜︁(</sup><sup>_r_)</sup> : Γ<sup>(</sup><sup>_r_)</sup> ] _, k_ + 1 _≤ r ≤ L_ + 1 _)._ Partition New _r_ into four disjoint types: 

   - _Type 1: V_ ( _M_<sup>_′_</sup> ) _∩ H_<sup>˜︁</sup> _r−_ 2 _̸_ = _∅_ (at most _|H_<sup>˜︁</sup> _r−_ 2 _| ≤|Hr−_ 2 _|_ components). 

   - _Type 2: V_ ( _M_<sup>_′_</sup> ) _∩ H_<sup>˜︁</sup> _r−_ 2 = _∅_ and _|V_ ( _M_<sup>_′_</sup> ) _|_ = 1 ( _NQ_ ( _uM ′_ ) _⊆ H_<sup>˜︁</sup> _r_<sup>inv</sup> is fixed pointwise by Γ<sup>˜︁(</sup><sup>_r_)</sup> , so open-twin-freeness of _Q_ forces _π_ ( _uM ′_ ) = _uM ′_ , 1 choice). 

   - _Types 3 & 4: V_ ( _M_<sup>_′_</sup> ) _∩ H_<sup>˜︁</sup> _r−_ 2 = _∅_ and _|V_ ( _M_<sup>_′_</sup> ) _| ≥_ 2. Here _M_<sup>ˆ︃</sup><sup>_′_</sup> :=<sup>⨆︁</sup> _i∈V_ ( _M_<sup>_′_</sup> )<sup>_Vi⊆Br−_2</sup> induces a connected component _G_ [ _M_<sup>ˆ︃</sup><sup>_′_</sup> ] _∈_ Comp( _G_ [ _Br−_ 2]) with _M_<sup>ˆ︃</sup><sup>_′_</sup> _∩ Hp̸_ = _∅_ . _Type 3_ has _G_ [ _M_<sup>ˆ︃</sup><sup>_′_</sup> ] _∈B_ ∆ _r−_ 2 ( _< |Hr−_ 2 _|_ components by Lemma 3.1(1b)). _Type 4_ has deg _T_ ( _G_ [ _M_<sup>ˆ︃</sup><sup>_′_</sup> ]) = 1: 

38 

then _u_ := _u_ ( _G_ [ _M_<sup>ˆ︃</sup><sup>_′_</sup> ]) _∈ Us′_ satisfies ∆ _r−_ 2 _≤ d_ inv( _hM ′_ ) _≤ d_<sup>˜</sup> _G_ ( _hM ′_ ) = _dG_ ( _w_ ) _<_ ∆ _r_ +1 ( _w ∈ VhM ′_ ), forcing ∆ _r−_ 2 _≤ dG_ ( _u_ ) _<_ ∆ _r_ +1, i.e., _s_<sup>_′_</sup> _∈{r −_ 2 _, r −_ 1 _, r} ∩{p_ + 1 _, . . . , L −_ 1 _}_ , and _NG_ ( _M_<sup>ˆ︃</sup><sup>_′_</sup> ) _⊆ Hs′_ , so _G_ [ _M_<sup>ˆ︃</sup><sup>_′_</sup> ] _∈Ps_<sup>(</sup><sup>_′p_)</sup><sup>_,≥_2</sup> . 

Let _Tr_<sup>new</sup> _⊆_<sup>⋃︁</sup> _s_<sup>_′_</sup> _∈{r−_ 2 _,r−_ 1 _,r}∩{p_ +1 _,...,L−_ 1 _}_<sup>_F_</sup> _s_<sup>(</sup><sup>_′p_)</sup><sup>_,≥_2</sup> be the classes containing at least one Type-4 lift _G_ [ _M_<sup>ˆ︃</sup><sup>_′_</sup> ]. For _T ∈Tr_<sup>new</sup> (lying in _Fs_<sup>(</sup><sup>_′p_)</sup><sup>_,≥_2</sup> ), fix one _M_ 0<sup>_′∈_New</sup> _r_<sup>Type4</sup> with _C_ 0 := _G_ [ _M_<sup>ˆ︃</sup> 0<sup>_′_]</sup><sup>_∈_</sup> _Ps′_ ( _T_ ). For any _C ∈Ps′_ ( _T_ ), every _x ∈ V_ ( _C_ ) has an internal neighbor _z ∈ V_ ( _C_ ), so any open twin _y_ of _x_ in _G_ has _dG_ ( _y_ ) _<_ ∆ _s′_ ( _y ∈ Bs′_ ) and _{y, z} ∈ E_ ( _G_ ) ( _y ∈ V_ ( _C_ )); thus _V_ ( _C_ ) =<sup>⨆︁</sup> _i∈V_ ( _MC_ )<sup>_Vi_foraconnectedinducedsubgraph</sup><sup>_MC⊆Q_(</sup><sup>_|V_(</sup><sup>_MC_)</sup><sup>_|≥_2).Fixinga</sup> canonical _λs′_ -preserving isomorphism _ψM_ 0 _′_<sup>_,MC_:</sup><sup>_C_0</sup> _−→∼ C_ (with _ψM_ 0 _′_<sup>_,M_</sup> 0<sup>_′_:= id</sup><sup>_V_(</sup><sup>_C_0)) and extending</sup> by swapping _C_ 0 _↔ C_ in Aut( _G_ ) induces an element of _S ≤_ Γ<sup>˜︁</sup> band(2<sup>_j_</sup> ) mapping _M_ 0<sup>_′_</sup> _−→∼ MC_ while fixing _H_<sup>˜︁</sup> _r_<sup>inv</sup> _⊆ H_<sup>˜︁</sup> _r−_ 2 pointwise. Hence _MC ∈Cr_<sup>inv</sup><sup>_,_(</sup><sup>_k_)</sup> with _NQ_ ( _MC_ ) = _NQ_ ( _M_ 0<sup>_′_)</sup><sup>_⊆H_˜︁</sup><sup>_s′_,so</sup> _r_ = min _{t_ : _NQ_ ( _MC_ ) _∩ U_<sup>˜︁</sup> _t_<sup>inv</sup> = _∅}_ is determined by _T_ (making _{Tr_<sup>new</sup> _}_<sup>_L_</sup> _r_ =<sup>+1</sup> _k_ +1<sup>pairwisedisjoint),</sup> and all _MC_ ( _C ∈Ps′_ ( _T_ )) share _hT_ := _hM_ 0 _′_<sup>_∈U_˜︁</sup> _r_<sup>inv</sup> inside a single _M ∈Cr_<sup>inv</sup> +1<sup>_,_(</sup><sup>_k_)</sup> , which by (J1) meets _B≥_<sup>base</sup> _r_ +1<sup>in1vertex;setting</sup><sup>_P_</sup> _T_<sup>new</sup> := _{C ∈Ps′_ ( _T_ ) : _MC ∈_ New _r}_ , we therefore have _C_ 0 _∈PT_<sup>new</sup> and _wT_<sup>_′_:=</sup><sup>_|P_</sup> _T_<sup>new</sup> _| ∈{_ ˜ _wT −_ 1 _, w_ ˜ _T }_ ( _wT_<sup>_′≥_1).Pick</sup><sup>_u_</sup> _M_ 0<sup>_′∈V_(</sup><sup>_M_</sup> 0<sup>_′_)</sup><sup>_∩NQ_(</sup><sup>_hT_)and</sup> set _uMC_ := _ψ_<sup>¯</sup> _M_ 0 _′_<sup>_,MC_(</sup><sup>_uM_</sup> 0<sup>_′_)foreach</sup><sup>_C∈P_</sup> _T_<sup>new</sup> , where _ψ_<sup>¯</sup> _M_ 0 _′_<sup>_,MC_:</sup><sup>_M_</sup> 0<sup>_′_</sup> _−→∼ MC_ is the _νG_ -preserving isomorphism induced by _ψM_ 0 _′_<sup>_,MC_.Defining,foreach(</sup><sup>_πT_)</sup><sup>_T ∈T_</sup> _r_<sup>new</sup> _∈_<sup>∏︁</sup> _T ∈Tr_<sup>new</sup> Sym( _PT_<sup>new</sup> ), the map _σ_ ¯( _πT_ ) _∈_ Sym( _V_ ( _Q_ )) acting on each _V_ ( _MC_ ) ( _C ∈PT_<sup>new</sup> , _T ∈Tr_<sup>new</sup> ) as _ψ_<sup>¯</sup> _M_ 0 _′_<sup>_,Mπ_</sup> _T_<sup>(</sup><sup>_C_)</sup><sup>_◦ψ_¯</sup> _M_<sup>_−_1</sup> 0<sup>_′,MC_</sup> and fixing _V_ ( _Q_ ) _\_<sup>⨆︁</sup> _T ∈Tr_<sup>new</sup> ⨆︁ _C∈PT_<sup>new</sup> _V_ ( _MC_ ) pointwise yields a subgroup _N_<sup>¯</sup> _r ≤_ Γ<sup>˜︁(</sup><sup>_r_)</sup> _∩ S_ of order ∏︁ _T ∈Tr_<sup>new</sup> _wT_<sup>_′_!(sincethesets</sup><sup>_V_(</sup><sup>_MC_)for</sup><sup>_C∈P_</sup> _T_<sup>new</sup> are pairwise disjoint, have all external _Q_ -neighbors in _H_<sup>˜︁</sup> _s′_ , and are disjoint from _H_<sup>˜︁</sup> _r_<sup>inv</sup> _∪ B≥_<sup>base</sup> _r_ +1<sup>).Since</sup><sup>_dQ_(</sup><sup>_hM′_)</sup><sup>_≤d_˜</sup><sup>_G_(</sup><sup>_hM′_)</sup><sup>_<_2∆</sup><sup>_r_,</sup> [Γ<sup>˜︁(</sup><sup>_r_)</sup> : Γ<sup>(</sup><sup>_r_)</sup> ] _≤_ (2∆ _r_ )2 _|Hr−_ 2 _|_ +<sup>∑︁</sup> _T ∈Tr_<sup>new</sup> _wT_<sup>_′_</sup> . 

• _Step C (injectivity of_ Φ<sup>_′_</sup> : _N_<sup>¯</sup> _L_ +1 _× · · · × N_<sup>¯</sup> _k_ +1 _→ S/_ Γ<sup>(</sup><sup>_k_)</sup> _)._ If ( _τL_ +1 _◦· · · ◦ τk_ +1)Γ<sup>(</sup><sup>_k_)</sup> = ( _σL_ +1 _◦ · · · ◦ σk_ +1)Γ<sup>(</sup><sup>_k_)</sup> for distinct tuples and _r_<sup>_∗_</sup> is the largest index with _τr_<sup>_∗_</sup> _̸_ = _σr_<sup>_∗_</sup> , then _τr_<sup>_∗_</sup> _◦· · · ◦ τk_ +1 = _σr_<sup>_∗_</sup> _◦· · · ◦ σk_ +1 _◦ γ_ ( _γ ∈_ Γ<sup>(</sup><sup>_k_)</sup> ). Pick _M_<sup>_′_</sup> _∈_ New<sup>Type</sup> _r_<sup>_∗_4</sup> with _τr_<sup>_∗_</sup> ( _M_<sup>_′_</sup> ) _̸_ = _σr_<sup>_∗_</sup> ( _M_<sup>_′_</sup> ), so _τr_<sup>_∗_</sup> ( _uM ′_ ) _̸_ = _σr_<sup>_∗_</sup> ( _uM ′_ ). Evaluating at _uM ′ ∈ Br_<sup>base</sup><sup>_∗_</sup> —fixed by _γ ∈_ Γ<sup>(</sup><sup>_k_)</sup> and by all _N_<sup>¯</sup> _t ≤_ Γ<sup>˜︁(</sup><sup>_t_)</sup> for _t < r_<sup>_∗_</sup> (as _B≥_<sup>base</sup> _k_<sup>_, B_</sup> _≥_<sup>base</sup> _t_ +1<sup>_⊇B_</sup> _r_<sup>base</sup><sup>_∗_</sup> )—yields _τr_<sup>_∗_</sup> ( _uM ′_ ) = _σr_<sup>_∗_</sup> ( _uM ′_ ), a contradiction. Hence [ _S_ : Γ<sup>(</sup><sup>_k_)</sup> ] _≥_<sup>∏︁</sup><sup>_L_</sup> _r_ =<sup>+1</sup> _k_ +1 ∏︁ _T ∈Tr_<sup>new</sup> _wT_<sup>_′_!.</sup> Combining Steps A–C with _q_ := _r−_ 2 _∈{p, . . . , L−_ 1 _}_ , log2(32∆ _r_ )+2 log2(2∆ _r_ ) = 3 log2(2∆ _q_ )+10 _<_ 5 log2(2∆ _q_ ) (as log2(2∆ _q_ ) _≥_ 126), and for _wT_<sup>_′≥_1(</sup><sup>_w_˜</sup><sup>_T≤dG_(</sup><sup>_u_(</sup><sup>_T_))</sup><sup>_<_2∆</sup><sup>_s′<_8∆</sup><sup>_s′_,2∆</sup><sup>_r≤_8∆</sup><sup>_s′_),</sup> _T_ log2(<sup><u>(2∆</u></sup> _w_<sup>_r_</sup> _T_<sup>_<u>′</u>_</sup><sup><u>)</u></sup><sup>_w_!</sup><sup>_′_</sup> ) _≤ wT_<sup>_′_log</sup> 2<sup>(8</sup><sup>_e_</sup> _w_<sup>∆</sup> _T_<sup>_<u>′s′</u>_)</sup><sup>_≤w_˜</sup><sup>_T_log2(8</sup><sup>_e_</sup> _w_ ˜<sup>∆</sup> _T_<sup>_<u>s′</u>_)</sup><sup>_<_3</sup><sup>_w_˜</sup><sup>_T_log2(2</sup><sup>_e_</sup> _w_ ˜<sup>∆</sup> _T_<sup>_<u>s′</u>_),yieldslog2(2[Γ</sup><sup>_∗_:</sup><sup>_S_])</sup><sup>_≤_</sup> _Up_ +2 = _Uk_ . (2) Summing<sup>∆</sup> _Lp_<sup>_<u>p</u>Up_+2over0</sup><sup>_≤p≤L −_1viaLemma3.3(3)andProposition6.5(2)gives</sup> _<_ (0 _._ 01 + 120 + 3(18 _._ 4 + 73 + 0 _._ 01 _·_ 180)) _m_ = 399 _._ 61 _m <_ 500 _m_ ; since ∆ _k_ = 4∆ _k−_ 2 and _Lk > Lk−_ 2, ∑︁ _Lk_ = _−k_ 1min ∆ _Lkk_<sup>_Uk<_2000</sup><sup>_m_.For</sup><sup>_t_max(</sup><sup>_G_)</sup><sup>_≥_3and</sup><sup>_k_min</sup><sup>_≤k≤L −_1,set</sup><sup>_Jk_:=</sup><sup>_⌈_log2(</sup> 2<sup>4∆</sup> _d/_<sup><u>¯</u></sup><sup>_<u>k</u>_</sup> 8<sup>)</sup><sup>_⌉∈_[2</sup><sup>_, Lk −_3]</sup> _<u>d</u>_ ¯ _<u>d</u>_ ¯ ( _Lk − Jk_ + 1 _≤_ 8<sup>+ 1</sup><sup>_<_</sup> 7<sup>).Lemma7.2(2)and(1)give</sup> 



<!-- Start of picture text -->
Ek (2) ,≥ 3 ≤ (8 + 1300  Uk ) Lk + 1 Jk≥ 4⎛∑︂ Jk 2 j ( Lk − j ) + 300  Uk S ( Jk, Lk )⎞<br>⎝ j =4 ⎠ .<br><!-- End of picture text -->

Using ∆ _L_<sup>2</sup> _<u>kk</u>_<sup>_<_</sup> 30 _·d_ ¯2<sup>2</sup> _d/_<sup><u>¯</u></sup> 8<sup>,∑︁</sup><sup>_J_</sup> _j_ =4<sup>_k_2</sup><sup>_j_(</sup><sup>_Lk−j_)=2</sup><sup>_Jk_∑︁</sup> _t_<sup>_J_</sup> =0<sup>_k−_42</sup><sup>_−t_(</sup><sup>_Lk−Jk_+</sup><sup>_t_)</sup><sup>_<_</sup> 28 _d/_ ∆<sup><u>¯</u></sup> _<u>k</u>_ 8<sup>(2(</sup><sup>_Lk−Jk_)+2)</sup><sup>_≤_</sup> 28 _d/_ ∆<sup><u>¯</u></sup> _<u>k</u>_ 8<sup>(</sup> _<u>d</u>_ 4¯<sup>+ 2)</sup><sup>_<_</sup><sup><u>2</u></sup> 2<sup>_<u>.</u>_</sup><sup><u>01</u></sup> _d/_<sup><u>¯</u></sup> 8<sup>_<u>d</u>_¯∆</sup><sup>_k_,∑︁</sup> _k_<sup>_L_</sup> =0<sup>_−_1∆</sup><sup>_k<_2∆</sup><sup>_L−_1</sup><sup>_<_2</sup><sup>_n_=</sup><sup><u>4</u></sup> _d_<sup>_<u>m</u>_</sup> <u>¯</u><sup>,Lemma2.4(4b),and</sup><sup>_<u>L</u>_</sup> _Jk_<sup>_<u>k</u>≤_</sup> 16 _<u>d</u>_ ¯<sup>(</sup><sup>_Jk≥_4),</sup> 

39 

<u>10</u> the three sums over _k_ min _≤ k ≤ L −_ 1 are bounded by<sup><u>87200</u></sup> 2 _d/_<sup><u>¯</u></sup> 8<sup>_<u>d</u>_¯2</sup> _m_ , 2 _d/_<sup><u>¯</u></sup> 8<sup>_m_,and</sup><sup><u>2</u></sup><sup>_<u>.</u>_</sup><sup><u>6</u></sup><sup>_<u>×</u>_</sup> 2 _d/_<sup><u>10¯</u></sup> 8<sup>5</sup><sup>_<u>d</u>_¯2</sup> _m_ , totaling _<_<sup><u>5</u></sup><sup>_<u>×</u>_</sup> 2<sup><u>10</u></sup> _d/_<sup><u>¯</u>5</sup> 8<sup>_<u>d</u>_¯2</sup> _m ≤_<sup><u>2</u></sup><sup>_<u>×</u>_</sup> 2<sup><u>2501012</u></sup> _m <_ 10<sup>_−_60</sup> _m <_ 10<sup>_−_50</sup> _m_ . 

## **8 Pillar III: Vertex-Deck Degree Locking, Half-Degree Sampling, and Elimination of** _Wk_ 

### **8.1 Induced Vertex-Deck Polynomials and Pure Degree-Strata Locking** 

**Lemma 8.1.** _Let X and Y be non-isomorphic simple graphs on n ≥_ 3 _vertices satisfying D_ ( _X_ ) = _D_ ( _Y_ ) _. Let W_ 0 _⊆ V_ ( _X_ ) _be a non-empty independent set of X, set V_ 0 := _V_ ( _X_ ) _\ W_ 0 _and K_ 0 := _X_ [ _V_ 0] _, let U ⊆ V_ 0 _satisfy NX_ ( _W_ 0) _⊆ U , set_ Γ0 := Aut _U_ ( _K_ 0) _, let m_ 1 _, . . . , mq ≥_ 1 _be the cardinalities of the non-empty neighborhood twin classes W_ 0 _,Z_ := _{w ∈ W_ 0 : _NX_ ( _w_ ) = _Z} (Z ⊆ U ), so_<sup>∑︁</sup> _i_<sup>_q_</sup> =1<sup>_mi_=</sup><sup>_|W_0</sup><sup>_|,_</sup> _and put t_ max( _W_ 0) := max1 _≤i≤q mi._ 

#### _(1) Define_ 



<!-- Start of picture text -->
P ind ,U ( x ) := ∑︂ x vX,U ( ϕ ) − ∑︂ x vY,U ( ϕ ) ∈ Z[ xZ :  Z ⊆ U ] ,<br>ϕ∈ Φind( K 0 ,X ) ϕ∈ Φind( K 0 ,Y  )<br>1<br>P ˜︁ind ,U ( x ) := | Γ0 | P ind ,U ( x ) .<br><!-- End of picture text -->

_Then P_<sup>˜︁</sup> ind _,U ∈_ Z[ _xZ_ : _Z ⊆ U_ ] _is homogeneous of degree |W_ 0 _|, shift-invariant on_ 2<sup>_U_</sup> _, and satisfies |_ Φind( _K_ 0 _, X_ ) _|_ = _|_ Φind( _K_ 0 _, Y_ ) _|_ = _|_ Aut( _K_ 0) _| ·_ ind( _K_ 0 _, X_ ) _and ∥P_<sup>˜︁</sup> ind _,U ∥_ 1 _≤ |_ Γ20 _|_<sup>_|_Φind(</sup><sup>_K_0</sup><sup>_, X_)</sup><sup>_|._</sup> 

- _(2) Putting_ Aut _U,W_ 0( _X_ ) := _{σ ∈_ Aut( _X_ ) : _σ|U_ = id _U and σ_ ( _W_ 0) = _W_ 0 _}, we have_ Aut _U,W_ 0( _X_ )<sup>_∼_</sup> = Γ0 _×_<sup>∏︁</sup> _Z⊆U_<sup>Sym(</sup><sup>_W_0</sup><sup>_,Z_)</sup><sup>_oforder|_Γ0</sup><sup>_|_∏︁</sup> _i_<sup>_q_</sup> =1<sup>_mi_!</sup><sup>_,and_</sup> 



<!-- Start of picture text -->
|  Aut( X ) |<br>[︁ xvX,U (id V 0 )]︁˜︁ P ind ,U =<br>| Γ0 | · ∏ q i ︁ =1 mi ! .<br><!-- End of picture text -->

_(3) Consequently,_ 



<!-- Start of picture text -->
(︁ t max( W 0) + 1)︁ 200  t max( |W 0 | W 0) ≤ 2 | Φind( K 0 , X ) | · ∏ i q ︁ =1 mi ! ,<br>|  Aut( X ) |<br><!-- End of picture text -->

_and when t_ max( _W_ 0) = 1 _, this strengthens to_ 



<!-- Start of picture text -->
≤ 2 | Φind( K 0 , X ) | .<br>(︃ √ 23 )︃ |W 0 | |  Aut( X ) |<br><!-- End of picture text -->

_Proof._ (1) Because every _ϕ ∈_ Φind( _K_ 0 _, F_ ) ( _F ∈{X, Y }_ ) is injective, right composition ( _ϕ, ψ_ ) _↦→ ϕ◦ψ_ is a free right action of Γ0 on Φind( _K_ 0 _, F_ ) satisfying _Rϕ◦ψ_ = _Rϕ_ and _vF,U_ ( _ϕ ◦ ψ_ ) = _vF,U_ ( _ϕ_ ) (since _ψ|U_ = id _U_ and _ψ_ ( _V_ 0 _\ U_ ) = _V_ 0 _\ U_ ). Hence _P_<sup>˜︁</sup> ind _,U ∈_ Z[ _xZ_ : _Z ⊆ U_ ] is homogeneous of degree _|Rϕ|_ = _|W_ 0 _|_ . Since _|V_ 0 _|_ = _n −|W_ 0 _| < n_ , Proposition 2.1(1) gives ind( _K_ 0 _, X_ ) = ind( _K_ 0 _, Y_ ), so _|_ Φind( _K_ 0 _, X_ ) _|_ = _|_ Aut( _K_ 0) _|·_ ind( _K_ 0 _, X_ ) = _|_ Φind( _K_ 0 _, Y_ ) _|_ and _∥P_<sup>˜︁</sup> ind _,U ∥_ 1 _≤ |_ Γ20 _|_<sup>_|_Φind(</sup><sup>_K_0</sup><sup>_, X_)</sup><sup>_|_.Applying</sup> _D_ :=<sup>∑︁</sup> _Z⊆U ∂x∂Z_<sup>to</sup><sup>_P_ind</sup><sup>_,U_andusing</sup><sup>_w∈Rϕ⇐⇒ϕ ∈_Φind(</sup><sup>_K_0</sup><sup>_, F−w_)gives</sup> 



<!-- Start of picture text -->
D ( P ind ,U )( x ) = ∑︂ ∑︂ x vX−w,U ( ϕ ) − ∑︂ ∑︂ x vY −w′,U ( ϕ′ ) ≡ 0 ,<br>w∈V  ( X ) ϕ∈ Φind( K 0 ,X−w ) w ′ ∈V  ( Y  ) ϕ ′ ∈ Φind( K 0 ,Y −w ′ )<br><!-- End of picture text -->

40 

since any card isomorphism _η_ : _X − w −→_<sup>_∼_</sup> _Y − w_<sup>_′_</sup> induces a bijection _ϕ ↦→ η ◦ ϕ_ preserving _v·,U_ , and _D_ ( _X_ ) = _D_ ( _Y_ ). Thus _D_ ( _P_<sup>˜︁</sup> ind _,U_ ) _≡_ 0. 

(2) Because _W_ 0 is independent with _NX_ ( _W_ 0) _⊆ U_ , _σ ↦→_ ( _σ|V_ 0 _,_ ( _σ|W_ 0 _,Z_ ) _Z⊆U_ ) is a group isomorphism Aut _U,W_ 0( _X_ ) _−→_<sup>_∼_</sup> Γ0 _×_<sup>∏︁</sup> _Z⊆U_<sup>Sym(</sup><sup>_W_0</sup><sup>_,Z_).Put</sup><sup>_v_0:=</sup><sup>_vX,U_(id</sup><sup>_V_</sup> 0<sup>).ByProposition2.1(1),</sup> _|E_ ( _X_ ) _|_ = _|E_ ( _Y_ ) _|_ . For _F ∈{X, Y }_ and _ϕ ∈_ Φind( _K_ 0 _, F_ ) with _vF,U_ ( _ϕ_ ) = _v_ 0, _|E_ ( _F_ [ _ϕ_ ( _V_ 0)]) _|_ = _|E_ ( _K_ 0) _|_ and _|EF_ ( _ϕ_ ( _U_ ) _, Rϕ_ ) _|_ =<sup>∑︁</sup> _Z⊆U_<sup>_|Z|_(</sup><sup>_v_0)</sup><sup>_Z_=</sup><sup>_|EX_(</sup><sup>_V_0</sup><sup>_, W_0)</sup><sup>_|_=</sup><sup>_|E_(</sup><sup>_X_)</sup><sup>_|−|E_(</sup><sup>_K_0)</sup><sup>_|_;subtractingfrom</sup> _|E_ ( _F_ ) _|_ = _|E_ ( _X_ ) _|_ forces _EF_ ( _ϕ_ ( _V_ 0 _\ U_ ) _, Rϕ_ ) = _E_ ( _F_ [ _Rϕ_ ]) = _∅_ , so matching _{w ∈ Rϕ_ : _ϕ_<sup>_−_1</sup> ( _NF_ ( _w_ )) = _Z}_ with _W_ 0 _,Z_ extends _ϕ_ to an isomorphism _X −→∼ F_ . Since _X̸_<sup>_∼_</sup> = _Y_ , no such _ϕ_ exists for _F_ = _Y_ ; for _F_ = _X_ , each such _ϕ_ has exactly<sup>∏︁</sup><sup>_q_</sup> _i_ =1<sup>_mi_! extensions in Aut(</sup><sup>_X_), so [</sup><sup>_xv_0]</sup><sup>_P_ind</sup><sup>_,U_=</sup><sup>_|_Aut(</sup><sup>_X_)</sup><sup>_|/_∏︁</sup> _i_<sup>_q_</sup> =1<sup>_mi_!,</sup> proving (2). (3) Combine (1) and (2) with Theorem 4.2(2) at _v_ 0 = _vX,U_ (id _V_ 0) (max _Z_ ( _v_ 0) _Z_ = _t_ max( _W_ 0)), noting that _|_ Γ0 _|_ cancels identically (and<sup>∏︁</sup><sup>_q_</sup> _i_ =1<sup>_mi_! = 1when</sup><sup>_t_max(</sup><sup>_W_0) = 1).</sup> 

**Lemma 8.2.** _Let X and Y be simple graphs on n ≥_ 3 _vertices with D_ ( _X_ ) = _D_ ( _Y_ ) _, fix an integer r ≥_ 1 _, and define_ 



<!-- Start of picture text -->
V = pure r ( F ) := {︁ w ∈ V = r ( F ) :  NF  ( w )  ⊆ V>r ( F )}︁ ,<br>V = impure r ( F ) := V = r ( F )  \ V = pure r ( F ) ( F ∈{X, Y } ) .<br><!-- End of picture text -->

_Then |V_ =<sup>pure</sup> _r_ ( _X_ ) _|_ = _|V_ =<sup>pure</sup> _r_ ( _Y_ ) _| and |V_ =<sup>impure</sup> _r_ ( _X_ ) _|_ = _|V_ =<sup>impure</sup> _r_ ( _Y_ ) _|. Moreover, if W_ 0 _⊆ V_ =<sup>pure</sup> _r_ ( _X_ ) _is non-empty (hence an independent set of X), V_ 0 := _V_ ( _X_ ) _\ W_ 0 _, K_ 0 := _X_ [ _V_ 0] _, and dK_ 0( _a_ ) _≥ r_ + 1 _for every a ∈ NX_ ( _W_ 0) _⊆ V>r_ ( _X_ ) _, then every ϕ ∈_ Φind( _K_ 0 _, Y_ ) _(and in particular every ϕ ∈_ Φind( _K_ 0 _, X_ ) _, taking Y_ = _X) satisfies ϕ_ (︁ _V>r_ ( _X_ ))︁ = _V>r_ ( _Y_ ) _, ϕ_ (︁ _V_ =impure _r_ ( _X_ ))︁ = _V_ =impure _r_ ( _Y_ ) _, ϕ_ (︁ _V<r_ ( _X_ ))︁ = _V<r_ ( _Y_ ) _, ϕ_ (︁ _V_ =pure _r_ ( _X_ ) _\ W_ 0)︁ _⊆ V_ =pure _r_ ( _Y_ ) _, Rϕ_ = _V_ =<sup>pure</sup> _r_ ( _Y_ ) _\ ϕ_ (︁ _V_ =pure _r_ ( _X_ ) _\ W_ 0)︁ _⊆ V_ =pure _r_ ( _Y_ ) _. Proof._ For _F ∈{X, Y }_ , _w ∈ V_ = _r_ ( _F_ ), and _k ≥ r_ + 1, _|V≥k_ ( _F_ ) _| −|V≥k_ ( _F − w_ ) _|_ = _|NF_ ( _w_ ) _∩ V_ = _k_ ( _F_ ) _|_ , so summing over _k ≥ r_ + 1 gives _|NF_ ( _w_ ) _∩ V>r_ ( _F_ ) _|_ =<sup>∑︁</sup> _k≥r_ +1<sup>(</sup><sup>_|V≥k_(</sup><sup>_F_)</sup><sup>_| −|V≥k_(</sup><sup>_F−w_)</sup><sup>_|_).By</sup> Proposition 2.1(1), counting cards with _dF_ ( _w_ ) = _r_ and _|NF_ ( _w_ ) _∩ V>r_ ( _F_ ) _|_ = _r_ yields _|V_ =<sup>pure</sup> _r_ ( _X_ ) _|_ = _|V_ =<sup>pure</sup> _r_ ( _Y_ ) _|_ and _|V_ =<sup>impure</sup> _r_ ( _X_ ) _|_ = _|V_ =<sup>impure</sup> _r_ ( _Y_ ) _|_ . Now assume _dK_ 0( _a_ ) _≥ r_ + 1 on _NX_ ( _W_ 0), so _V>r_ ( _K_ 0) = _V>r_ ( _X_ ), _V_ = _r_ ( _K_ 0) = _V_ = _r_ ( _X_ ) _\ W_ 0, and _V<r_ ( _K_ 0) = _V<r_ ( _X_ ). Let _ϕ ∈_ Φind( _K_ 0 _, Y_ ). 

- (i) Every _v ∈ V>r_ ( _X_ ) has _dY_ ( _ϕ_ ( _v_ )) _≥ dK_ 0( _v_ ) _≥ r_ + 1, so _ϕ_ ( _V>r_ ( _X_ )) _⊆ V>r_ ( _Y_ ), and equal sizes force _ϕ_ ( _V>r_ ( _X_ )) = _V>r_ ( _Y_ ). 

- (ii) Every _v ∈ V_ = _r_ ( _X_ ) _\ W_ 0 has _dY_ ( _ϕ_ ( _v_ )) _≥ dK_ 0( _v_ ) = _r_ and _ϕ_ ( _v_ ) _∈/ V>r_ ( _Y_ ), forcing _dY_ ( _ϕ_ ( _v_ )) = _r_ = _dK_ 0( _v_ ) and _NY_ ( _ϕ_ ( _v_ )) = _ϕ_ ( _NX_ ( _v_ )); hence _ϕ_ ( _V_ =<sup>impure</sup> _r_ ( _X_ )) = _V_ =<sup>impure</sup> _r_ ( _Y_ ) (by equal sizes) and _ϕ_ ( _V_ =<sup>pure</sup> _r_ ( _X_ ) _\ W_ 0) _⊆ V_ =<sup>pure</sup> _r_ ( _Y_ ). 

- (iii) Every _u ∈ V<r_ ( _X_ ) has _ϕ_ ( _u_ ) _∈/ V>r_ ( _Y_ ) _∪ V_ =<sup>impure</sup> _r_ ( _Y_ ); if _ϕ_ ( _u_ ) _∈ V_ =<sup>pure</sup> _r_ ( _Y_ ), then _NY_ ( _ϕ_ ( _u_ )) _⊆ V>r_ ( _Y_ ) = _ϕ_ ( _V>r_ ( _X_ )) _⊆ ϕ_ ( _V_ 0) and inducedness of _ϕ_ would give _dK_ 0( _u_ ) = _dY_ ( _ϕ_ ( _u_ )) = _r_ , contradicting _u ∈ V<r_ ( _K_ 0). Thus _ϕ_ ( _V<r_ ( _X_ )) = _V<r_ ( _Y_ ) and _Rϕ ⊆ V_ =<sup>pure</sup> _r_ ( _Y_ ). 

### **8.2 Half-Degree Sampling,** _Tk_<sup>_∗_</sup> _−_ 1<sup>**DecisionTrees,and**</sup><sup>_ε_</sup><sup>**-Linearization**</sup> 

For _k ∈{k_ min _, . . . , L −_ 1 _}_ , integer _r_ with 2 _≤ r <_ 100 log2(2∆ _k_ ), and _t ∈{_ 1 _,_ 2 _}_ , define 



<!-- Start of picture text -->
Wk,r ( t ) := ⨆︂ Vi ⊆ Wk,<br>i∈Ik<br>ri = r, νG ( i )= t<br><!-- End of picture text -->

41 

so _Wk_ =<sup>⨆︁</sup> _t∈{_ 1 _,_ 2 _}_ ⨆︁2 _≤r<_ 100 log2(2∆ _k_ )<sup>_W_(</sup> _k,r_<sup>_t_).PutΩ</sup><sup>_r_:=</sup><sup>_V_(</sup><sup>_G_)</sup><sup>_\ V_</sup> =<sup>pure</sup> _r_ ( _G_ ), and for _X ∈_ (︁ _V>rr_ ( _G_ ))︁ set _VX_ := _{w ∈ V_ =<sup>pure</sup> _r_ ( _G_ ) : _NG_ ( _w_ ) = _X}_ and _ν_ pure( _X_ ) := _|VX |_ . By Lemma 3.2(1), every _i ∈Ik_ satisfies _ri <_ ∆ _k−_ 1 _−_ 1 and _NG_ ( _Vi_ ) _⊆ Hk ⊆ Hk−_ 1 _⊆ V>r_ ( _G_ ), so _Wk,r_<sup>(</sup><sup>_t_)</sup><sup>_⊆V_</sup> =<sup>pure</sup> _r_ ( _G_ ) and every _w ∈ Wk_ is a leaf of _T_ . 

**Lemma 8.3.** _Fix k ∈{k_ min _, . . . , L −_ 1 _},_ 2 _≤ r <_ 100 log2(2∆ _k_ ) _, and t ∈{_ 1 _,_ 2 _}, and put W_<sup>_∗_</sup> := _Wk,r_<sup>(</sup><sup>_t_)</sup><sup>_._</sup> _For any subset W_ 0 _⊆ W_<sup>_∗_</sup> _, set V_ 0 := _V_ ( _G_ ) _\ W_ 0 _, K_ 0 := _G_ [ _V_ 0] _, νK_ 0( _X_ ) := _|VX \ W_ 0 _|,_ 



<!-- Start of picture text -->
A ( W 0) := α ∈ Aut( G [Ω r ]) :  α ( V>r ( G )) =  V>r ( G )<br>{︃<br><!-- End of picture text -->



<!-- Start of picture text -->
V>r ( G )<br>and ν pure( α ( X ))  ≥ νK 0( X ) ∀ X ∈ ,<br>r<br>(︄ )︄}︃<br><!-- End of picture text -->

_and R_ ( _W_ 0) := _{α|Hk−_ 1 : _α ∈A_ ( _W_ 0) _}. Then:_ 

- _(1) If W_<sup>_∗̸_</sup> = _∅, there exists a non-empty subset W_ 0 _⊆ W_<sup>_∗_</sup> _with |W_ 0 _| ≥_<sup><u>1</u></sup> 5<sup>_|W ∗| such that |W_0</sup><sup>_∩VX| ≤_1</sup> _for every X ∈_ (︁ _V>rr_ ( _G_ ))︁ _(so t_ max( _W_ 0) = 1 _), dK_ 0( _a_ ) _≥_ <u>12</u><sup>_dG_(</sup><sup>_a_)</sup><sup>_foreverya ∈V_0</sup><sup>_,anddK_0(</sup><sup>_u_) =</sup> _dG_ ( _u_ ) _for every u ∈ V_ 0 _\ NG_ ( _W_<sup>_∗_</sup> ) _._ 

- _(2) For every non-empty subset W_ 0 _⊆ W_<sup>_∗_</sup> _satisfying dK_ 0( _a_ ) _≥_<sup><u>1</u></sup> 2<sup>_dG_(</sup><sup>_a_)</sup><sup>_foralla∈V_0</sup><sup>_,wehave_</sup> _A_ ( _W_ 0) = _{ϕ|_ Ω _r_ : _ϕ ∈_ Φind( _K_ 0 _, G_ ) _} and R_ ( _W_ 0) _⊆_ Aut( _G_ [ _Hk−_ 1]) _. Every α ∈A_ ( _W_ 0) _satisfies dG_ ( _α_ ( _a_ )) _≥ dK_ 0( _a_ ) _(a ∈_ Ω _r), α_ ( _Hk−_ 1) = _Hk−_ 1 _, and ν_ pure( _α_ ( _X_ )) = _ν_ pure( _X_ ) _for all X ∈ X_ out := _{X ∈_ (︁ _V>rr_ ( _G_ ))︁ : _X̸ ⊆ Hk−_ 1 _}. Writing G_ [ _Bk−_ 1] _≥_ 2 _for the union of all connected components of G_ [ _Bk−_ 1] _of size ≥_ 2 _, every ϕ ∈_ Φind( _K_ 0 _, G_ ) _satisfies NG_ ( _Rϕ_ ) _⊆ Hk−_ 1 _, maps G_ [ _Bk−_ 1]<sup>_≥_2</sup> _isomorphically onto G_ [ _Bk−_ 1]<sup>_≥_2</sup> _preserving all Hk−_ 1 _-adjacencies, and maps every isolated vertex b ∈ Bk−_ 1 _\ W_ 0 _of G_ [ _Bk−_ 1] _to an isolated vertex b_<sup>_′_</sup> _∈ Bk−_ 1 _\ Rϕ of G_ [ _Bk−_ 1] _with NG_ ( _b_<sup>_′_</sup> ) = _ϕ_ ( _NG_ ( _b_ )) _. Moreover, V_ ( _D_ ) _⊆ V_ 0 _for every D ∈B_ ∆ _k−_ 1 _._ 



<!-- Start of picture text -->
(3) For every non-empty subset W 0 ⊆ W ∗ satisfying |W 0 ∩ VX | ≤ 1 for all X ∈ (︁ V>rr ( G ))︁ and<br>|NG ( u )  ∩ W 0 | ≤ 1 2 dG ( u ) for all u ∈ Hk, we have<br>2 |R ( W 0) | 2 |R ( W 0) |<br>≤ , and hence |W 0 | < 5 log2 .<br>(︃ √ 23 )︃ |W 0 | ⃓⃓Aut( G ) |Hk− 1 (︄ ⃓⃓Aut( G ) |Hk− 1 )︄<br><!-- End of picture text -->

_Proof._ (1) If _t_ = 2, select one vertex from each twin pair _Vi ⊆ W_<sup>_∗_</sup> : then _|W_ 0 _|_ =<sup><u>1</u></sup> 2<sup>_|W ∗|≥_</sup><sup><u>1</u></sup> 5<sup>_|W ∗|_,</sup> _|W_ 0 _∩ VX | ≤_ 1, and _dK_ 0( _a_ ) _≥_<sup><u>1</u></sup> 2<sup>_dG_(</sup><sup>_a_)(</sup><sup>_dK_0(</sup><sup>_u_) =</sup><sup>_dG_(</sup><sup>_u_)outside</sup><sup>_NG_(</sup><sup>_W ∗_)).If</sup><sup>_t_= 1,every</sup><sup>_Vi⊆W ∗_</sup> is a singleton, so _|W_ 0 _∩ VX | ≤_ 1 for any _W_ 0 _⊆ W_<sup>_∗_</sup> . Form _W_ raw _⊆ W_<sup>_∗_</sup> by including each _w ∈ W_<sup>_∗_</sup> independently with probability 1 _/_ 4. For _a ∈ NG_ ( _W_<sup>_∗_</sup> ) _⊆ Hk_ , set _d_<sup>_∗_</sup> ( _a_ ) := _|NG_ ( _a_ ) _∩ W_<sup>_∗_</sup> _|_ and _Za_ := _|NG_ ( _a_ ) _∩ W_ raw _| ∼_ Bin( _d_<sup>_∗_</sup> ( _a_ ) _,_ 1 _/_ 4), call _a bad_ if _Za >_<sup><u>1</u></sup> 2<sup>_dG_(</sup><sup>_a_),andput</sup><sup>_W_0:=</sup><sup>_W_raw</sup><sup>_\_⋃︁</sup> _a_ bad<sup>_NG_(</sup><sup>_a_).</sup> If _d_<sup>_∗_</sup> ( _a_ ) _≤_ <u>12</u><sup>_dG_(</sup><sup>_a_),Pr(</sup><sup>_a_bad)=0.</sup> If _d_<sup>_∗_</sup> ( _a_ ) _>_ <u>12</u><sup>_dG_(</sup><sup>_a_),then</sup><sup>_d∗_(</sup><sup>_a_)</sup><sup>_>_</sup> <u>12</u><sup>∆</sup><sup>_k_=∆</sup><sup>_k−_1</sup><sup>_>_2248</sup> (Lemma 3.3(1)), and Markov’s inequality on 3<sup>_Za_</sup> (with E[3<sup>_Za_</sup> ] = (<sup><u>3</u></sup> 4<sup>_·_1 +</sup><sup><u>1</u></sup> 4<sup>_·_3)</sup><sup>_d∗_(</sup><sup>_a_)=(3</sup><sup>_/_2)</sup><sup>_d∗_(</sup><sup>_a_),</sup> (4 _/_ 3)<sup>3</sup> = 64 _/_ 27 _>_ 2, and 2<sup>_u_</sup> _> u_<sup>2</sup> for _u_ := ∆ _k−_ 1 _/_ 6 _>_ 5) gives 



<!-- Start of picture text -->
36<br>Pr( a bad) ≤ Pr(︂ Za > 2 1 d∗ ( a ) )︂ ≤ (︃ 43 )︃ d∗ ( a ) / 2 < 2 − ∆ k− 1 / 6 < ∆ 2 k− 1 .<br>Since r < 100 log2(2∆ k ) < 100∆ k− 1, every w ∈ W ∗ has Pr( w ∈ W 0) ≥ 1 4 − ∆ 3600 k− 1 > 5 1 , so some<br>outcome satisfies |W 0 | ≥ 1 5 |W ∗| >  0.<br><!-- End of picture text -->

42 

(2) Because _W_ 0 _⊆ W_<sup>_∗_</sup> _⊆ V_ =<sup>pure</sup> _r_ ( _G_ ) ( _r <_ ∆ _k−_ 1) and _NG_ ( _W_<sup>_∗_</sup> ) _⊆ Hk_ , every _u ∈ V_ 0 _\ NG_ ( _W_<sup>_∗_</sup> ) has _NG_ ( _u_ ) _∩ W_ 0 = _∅_ and hence _dK_ 0( _u_ ) = _dG_ ( _u_ ); in particular _Uk−_ 1 = _Hk−_ 1 _\ Hk ⊆ V_ 0 _\ NG_ ( _W_<sup>_∗_</sup> ). Every _a ∈ NG_ ( _W_ 0) _⊆ Hk_ has _dK_ 0( _a_ ) _≥_ 2<sup><u>1</u></sup><sup>_dG_(</sup><sup>_a_)</sup><sup>_≥_∆</sup><sup>_k−_1</sup><sup>_>r_+ 1,soLemma8.2(at</sup><sup>_X_=</sup><sup>_Y_=</sup><sup>_G_)</sup> shows that _ϕ ∈_ Φind( _K_ 0 _, G_ ) stabilizes _V>r_ ( _G_ ) _, V_ =<sup>impure</sup> _r_ ( _G_ ) _, V<r_ ( _G_ ) (hence Ω _r_ ) and maps _VX \ W_ 0 injectively into _Vϕ_ ( _X_ ); conversely any _α ∈A_ ( _W_ 0) extends to Φind( _K_ 0 _, G_ ) by choosing injections _VX \ W_ 0 _↪→ Vα_ ( _X_ ), giving _A_ ( _W_ 0) = _{ϕ|_ Ω _r_ : _ϕ ∈_ Φind( _K_ 0 _, G_ ) _}_ . For _α ∈A_ ( _W_ 0), every _a ∈ Hk_ has _dG_ ( _α_ ( _a_ )) _≥ dK_ 0( _a_ ) _≥_ ∆ _k−_ 1 and every _a ∈ Uk−_ 1 has _dG_ ( _α_ ( _a_ )) _≥ dK_ 0( _a_ ) = _dG_ ( _a_ ) _≥_ ∆ _k−_ 1, so _α_ ( _Hk−_ 1) = _Hk−_ 1 and _R_ ( _W_ 0) _⊆_ Aut( _G_ [ _Hk−_ 1]). Thus _α_ ( _X_ out) = _X_ out; since _νK_ 0( _X_ ) = _ν_ pure( _X_ ) on _X_ out, summing _ν_ pure( _α_ ( _X_ )) _≥ ν_ pure( _X_ ) over finite _X_ out forces equality on _X_ out, leaving _Rϕ ∩ VY_ = _∅_ for _Y ∈X_ out and hence _NG_ ( _Rϕ_ ) _⊆ Hk−_ 1. Because _W_ 0 _∪ Rϕ_ consists of isolated vertices of _G_ [ _Bk−_ 1] and _ϕ_ ( _Hk−_ 1) = _Hk−_ 1, _ϕ_ restricts to an _Hk−_ 1-preserving automorphism of _G_ [ _Bk−_ 1]<sup>_≥_2</sup> and maps isolated vertices of _G_ [ _Bk−_ 1] outside _W_ 0 to isolated vertices outside _Rϕ_ with _NG_ ( _ϕ_ ( _b_ )) = _ϕ_ ( _NG_ ( _b_ )). Since every _w ∈ W_ 0 is a leaf of _T_ and isolated in _G_ [ _Bk−_ 1], _{w} ∈B/_ ∆ _k−_ 1, so _V_ ( _D_ ) _⊆ V_ 0 for all _D ∈B_ ∆ _k−_ 1. 

(3) Since _NG_ ( _W_ 0) _⊆ Hk_ , _|NG_ ( _u_ ) _∩ W_ 0 _| ≤_<sup><u>1</u></sup> 2<sup>_dG_(</sup><sup>_u_)on</sup><sup>_Hk_implies</sup><sup>_dK_0(</sup><sup>_a_)</sup><sup>_≥_</sup><sup><u>1</u></sup> 2<sup>_dG_(</sup><sup>_a_)forall</sup><sup>_a ∈V_0,</sup> so (2) applies. Moreover _|W_ 0 _∩ VX | ≤_ 1 for all _X ∈_ (︁ _V>rr_ ( _G_ ))︁ gives _t_ max( _W_ 0) = 1 with respect to _U_ := _V>r_ ( _G_ ) _⊆ V_ 0 (as _W_ 0 _̸_ = _∅_ and every _w ∈ W_ 0 has _NG_ ( _w_ ) _∈_ (︁ _V>rr_ ( _G_ ))︁). Applying Lemma 8.1(3) to ( _G, H_ ) with _U_ = _V>r_ ( _G_ ) gives (2 _/_ _~~√~~_ 3)<sup>_|W_0</sup><sup>_|_</sup> _≤_<sup>2</sup><sup>_<u>|</u>_Φind(</sup><sup>_K_</sup><sup><u>0</u></sup><sup>_<u>,G</u>_</sup><sup><u>)</u></sup><sup>_<u>|</u>_</sup> . Put _G_ twin :=<sup>∏︁</sup> _|_ Aut( _G_ ) _| Y ∈_ (<sup>_V>r_</sup> _r_<sup>(</sup><sup>_G_)</sup> )<sup>Sym(</sup><sup>_VY_)</sup> (kernel of Aut( _G_ ) _→_ Aut( _G_ ) _|_ Ω _r_ ) and _K_ ker := _{γ ∈_ Aut( _G_ ) _|_ Ω _r_ : _γ|Hk−_ 1 = id _Hk−_ 1 _}_ (kernel of Aut( _G_ ) _|_ Ω _r →_ Aut( _G_ ) _|Hk−_ 1), so _|_ Aut( _G_ ) _|_ = _|_ Aut( _G_ ) _|Hk−_ 1 _| · |K_ ker _| · |G_ twin _|_ . Each _α ∈A_ ( _W_ 0) has ∏︁ _X_<sup>(</sup><sup>_ν_pure(</sup><sup>_α_(</sup><sup>_X_)))</sup> _νK_ 0 ( _X_ )<sup>_≤|G_twin</sup><sup>_|_extensionsinΦind(</sup><sup>_K_0</sup><sup>_, G_),andforany</sup><sup>_α_0</sup><sup>_, α∈A_(</sup><sup>_W_0)with</sup> _α_ 0 _|Hk−_ 1 = _α|Hk−_ 1 = _ρ_ , _γ_ := _α_ 0<sup>_−_1</sup> _◦ α_ fixes _Hk−_ 1 pointwise and preserves _ν_ pure on both (︁ _Hkr−_ 1)︁ and _X_ out, placing _γ ∈ K_ ker; thus _|_ Φind( _K_ 0 _, G_ ) _| ≤|R_ ( _W_ 0) _| · |K_ ker _| · |G_ twin _|_ . Canceling _|G_ twin _|_ and _|K_ ker _|_ and using (2 _/_ _~~√~~_ 3)<sup>5</sup> _>_ 2 yields (3). 

**Proposition 8.4.** _For every p ∈{_ 0 _, . . . , L −_ 1 _}, define_ 



<!-- Start of picture text -->
L− 1 L− 1<br>Vp := 1 + log2  n + 4 |Hp|  log2(2∆ p ) + 2 ∑︂ |Hq|  log2(2∆ q ) + ∑︂ ∑︂ w ˜ T log2 .<br>(︃ 2 we ˜∆ T q )︃<br>q = p q = p +1 T ∈Fq ( p ) ,≥ 2<br><!-- End of picture text -->

_Then:_ 

- _(1) For every k ∈{k_ min _, . . . , L −_ 1 _},_ 2 _≤ r <_ 100 log2(2∆ _k_ ) _, t ∈{_ 1 _,_ 2 _}, and every non-empty twin-closed subset W_ 0 _⊆ W_<sup>(</sup><sup>_t_)</sup> _k,r_<sup>_(i.e.,u∈W_0</sup><sup>_andNG_(</sup><sup>_v_)=</sup><sup>_NG_(</sup><sup>_u_)=</sup><sup>_⇒v∈W_0</sup><sup>_)satisfying_</sup> 

- _|NG_ ( _u_ ) _∩ W_ 0 _| ≤⌊dG_ ( _u_ ) _/_ 2 _⌋ for all u ∈ Hk, with R_ ( _W_ 0) _as in Lemma 8.3 and c_ ( _u_ ) _denoting the child count of u ∈ Hk−_ 1 _\ L_<sup>iso</sup> _k−_ 1<sup>_inT ∗_</sup> _k−_ 1<sup>_:_</sup> 



<!-- Start of picture text -->
L− 1<br>⎛ ⎞<br>|R ( W 0) | ≤ n ·  (16∆ k− 1) |Hk− 1 | · ⎜ ∏︂ ∏︂ w ˜ T  !⎟ max ∏︂ (︁ dG ( ρ ( u )))︁ c ( u ) .<br>ρ∈R ( W 0)<br>⎝ q = k T ∈Fq ( k− 1) , iso ⎠ · u∈Hk− 1 \L iso k− 1<br><!-- End of picture text -->

- _(2) Unconditionally, |Wk,r_<sup>(</sup><sup>_t_)</sup><sup>_|≤_30</sup><sup>_Vk−_1</sup><sup>_forallk∈{k_min</sup><sup>_, . . . , L −_1</sup><sup>_},_2</sup><sup>_≤r<_100 log</sup> 2<sup>(2∆</sup><sup>_k_)</sup><sup>_,and_</sup> _t ∈{_ 1 _,_ 2 _}._ 



<!-- Start of picture text -->
(3) We have ∑︁ L p =0 − 1 ∆ Lpp Vp <  200  m, and<br><!-- End of picture text -->



<!-- Start of picture text -->
L ∑︂ − 1 |Wk|  log2(2∆ k ) < 10 2 d/ 4¯ d 8¯3 m < 10 − 61  m < 10 − 50  m.<br>k = k min<br><!-- End of picture text -->

43 

_Proof._ (1) Put _V_ 0 := _V_ ( _G_ ) _\W_ 0 and _K_ 0 := _G_ [ _V_ 0]. Since _NG_ ( _W_ 0) _⊆ Hk_ and _|NG_ ( _u_ ) _∩W_ 0 _| ≤⌊dG_ ( _u_ ) _/_ 2 _⌋_ on _Hk_ , every _a ∈ V_ 0 satisfies _dK_ 0( _a_ ) _≥_ 2<sup><u>1</u></sup><sup>_dG_(</sup><sup>_a_),soLemma8.3(2)applies(notethattwin-closedness</sup> of _W_ 0 is not needed in this step); in particular id _Hk−_ 1 _∈R_ ( _W_ 0) via the inclusion _V_ 0 _↪→ V_ ( _G_ ), so _R_ ( _W_ 0) is non-empty, and for each _ρ ∈R_ ( _W_ 0) we may fix one witness _ϕρ ∈_ Φind( _K_ 0 _, G_ ) with _ϕρ|Hk−_ 1 = _ρ_ . Build a pruned rooted decision tree _T_ dec with leaf set bijectively indexed by _R_ ( _W_ 0) along a fixed breadth-first search traversal of _Tk_<sup>_∗_</sup> _−_ 1<sup>from</sup><sup>_r_0</sup><sup>_∈UL−_1</sup><sup>_\ L_iso</sup> _k−_ 1<sup>:</sup> 

- _Root:_ Record _ρ_ ( _r_ 0) _∈ Hk−_ 1 ( _≤ n_ branches) and set _P_ := _{r_ 0 _}_ . 

- _Vertex expansion of u ∈ Hk−_ 1 _\L_<sup>iso</sup> _k−_ 1<sup>_:_Here</sup><sup>_ρ_(</sup><sup>_u_) is fixed; for each of the</sup><sup>_c_(</sup><sup>_u_) children of</sup><sup>_u_in</sup><sup>_T ∗_</sup> _k−_ 1<sup>,</sup> record _ϕρ_ ( _w_ ) _∈ NG_ ( _ρ_ ( _u_ )) ( _w_ = _v_ for a vertex child _v_ , adding _v_ to _P_ ; or _w_ = _vD ∈ V_ ( _D_ ) _⊆ V_ 0 by Lemma 8.3(2) for a bridge child _D ∈B_ ∆ _k−_ 1 entered via _{u, vD}_ ), giving branching degree _≤_ ( _dG_ ( _ρ_ ( _u_ )))<sup>_c_(</sup><sup>_u_)</sup> . 

- _Bridge expansion of D ∈B_ ∆ _k−_ 1 _entered via {u, vD}:_ Put _WD_ := _NG_ ( _D_ ) _∩ Hk−_ 1 _⊆ Hk−_ 1 _\ Lk_<sup>iso</sup> _−_ 1<sup>.</sup> Both _zD_ := _ϕρ_ ( _vD_ ) _∈ Bk−_ 1 and _ρ|P_ on the deterministic set _P_ are fixed; record _ρ|WD\P_ and add _WD \ P_ to _P_ . If _D_ = _{vD}_ , Lemma 8.3(2) gives _ρ_ ( _WD_ ) = _NG_ ( _zD_ ) of size _<_ ∆ _k−_ 1, yielding _≤_ (16∆ _k−_ 1)<sup>_|WD\P|_</sup> branches. If _|V_ ( _D_ ) _| ≥_ 2, Lemma 8.3(2) maps _D_ isomorphically onto the component _D_<sup>_′_</sup> of _G_ [ _Bk−_ 1] containing _zD_ preserving _Hk−_ 1-adjacencies; comparing against a reference _ρ_ 0 at this node via _θ_ := ( _ρ_ 0 _|WD_ )<sup>_−_1</sup> _◦_ ( _ρ|WD_ ) and _ψ_ := ( _ϕρ_ 0 _|V_ ( _D_ ))<sup>_−_1</sup> _◦_ ( _ϕρ|V_ ( _D_ )) places ( _θ, ψ_ ) _∈ GvD,P ∩WD_ ( _D, WD_ ), so Lemma 5.1(2) gives _≤_ (16∆ _k−_ 1)<sup>_|WD\P|_</sup> branches. Disjointness of _WD \ P ⊆ Hk−_ 1 bounds the product of all bridge branches along any path by (16∆ _k−_ 1)<sup>_|Hk−_1</sup><sup>_|_</sup> . 

- _Final Phase-2 step:_ Once _ρ_ 1 := _ρ|Hk−_ 1 _\L_ iso _k−_ 1<sup>isfixed,everyextension</sup><sup>_ρ∈R_(</sup><sup>_W_0)differsfrom</sup> a reference _ρ_ 0 by _τ_ := _ρ_<sup>_−_</sup> 0<sup>1</sup> _◦ ρ ∈_ Aut( _G_ [ _Hk−_ 1]) fixing _Hk−_ 1 _\ L_<sup>iso</sup> _k−_ 1<sup>pointwiseandhence</sup> stabilizing _L_<sup>iso</sup> _k−_ 1<sup>setwise;sinceboth</sup><sup>_v_and</sup><sup>_τ_(</sup><sup>_v_)liein</sup><sup>_L_iso</sup> _k−_ 1<sup>andhave</sup><sup>_NG⊆Hk−_1</sup><sup>_\ L_iso</sup> _k−_ 1<sup>_⊆Hk−_1</sup> (Lemma 3.4(1)), _NG_ ( _τ_ ( _v_ )) = _NG_ [ _Hk−_ 1]( _τ_ ( _v_ )) = _τ_ ( _NG_ [ _Hk−_ 1]( _v_ )) = _τ_ ( _NG_ ( _v_ )) = _NG_ ( _v_ ) for every _v ∈ L_<sup>iso</sup> _k−_ 1<sup>,soasinPhase2ofProposition6.4(2)thisfinalstephasbranchingdegreeatmost</sup> ∏︁ _Lq_ = _−k_ 1 ∏︁ _T ∈Fq_<sup>(</sup><sup>_k−_1)</sup><sup>_,_iso</sup> _w_ ˜ _T_ !. 

Applying Lemma 2.4(3) to _T_ dec yields (1). 

(2) Since _Vk−_ 1 _≥_ 1 + log2 _n >_ 0, the bound is trivial when _W_<sup>_∗_</sup> := _Wk,r_<sup>(</sup><sup>_t_)=</sup><sup>_∅_;assume</sup><sup>_W ∗̸_=</sup><sup>_∅_,and</sup> set _I_<sup>_∗_</sup> := _{i ∈Ik_ : _ri_ = _r, νG_ ( _i_ ) = _t}̸_ = _∅_ , so _W_<sup>_∗_</sup> =<sup>⨆︁</sup> _i∈I_<sup>_∗Vi_hassize</sup><sup>_|W ∗|_=</sup><sup>_t|I∗|_.Put</sup><sup>_x_:= ∆</sup><sup>_k−_1</sup><sup>_≥_</sup> ∆0 _≥_ 2<sup>125</sup> (Lemma 3.3(1)) and _s_ := (4 _x_ )<sup>1</sup><sup>_/_8</sup> _≥_ 2<sup>127</sup><sup>_/_8</sup> _>_ 2<sup>15</sup> = 32768. By Lemma 2.4(1)–(2) (at _ε_ = 1, using ln 2 _>_ 0 _._ 693 _>_ 1 _/_ 2), log2 _s_ = log2(1 + ( _s −_ 1)) _≤_<sup>_<u>s</u>_</sup> ln 2<sup>_−_</sup><sup><u>1</u></sup><sup>_<_2</sup><sup>_s_,solog2(4</sup><sup>_x_) = 8 log2</sup><sup>_s <_16</sup><sup>_s_;since</sup> _<u>s</u>_ 4<sup>7</sup><sup>_>_2103</sup><sup>_>_3</sup><sup>_._2</sup><sup>_×_107,weobtain2</sup><sup>_×_106 log2(2∆</sup><sup>_k_) = 2</sup><sup>_×_106 log2(4</sup><sup>_x_)</sup><sup>_<_3</sup><sup>_._2</sup><sup>_×_107</sup><sup>_s<_</sup><sup>_<u>s</u>_</sup> 4<sup>8= ∆</sup><sup>_k−_1,</sup> whence 20000 _r <_ 2 _×_ 10<sup>6</sup> log2(2∆ _k_ ) _<_ ∆ _k−_ 1 and therefore 40000 _r <_ ∆ _k_ and 200 _r <_ 2∆ _k−_ 1. We first select a subset _J ⊆ I_<sup>_∗_</sup> with _|J| ≥_<sup><u>3</u></sup> 8<sup>_|I∗|_such that</sup><sup>_W_0:=⨆︁</sup> _i∈J_<sup>_Vi_satisfies</sup><sup>_|NG_(</sup><sup>_u_)</sup><sup>_∩W_0</sup><sup>_| ≤_</sup> _⌊dG_ ( _u_ ) _/_ 2 _⌋_ for all _u ∈ Hk_ . For each _u ∈ Hk_ , set _Su_ := _{i ∈ I_<sup>_∗_</sup> : _u ∈ NG_ ( _Vi_ ) _}_ , _mu_ := _|Su|_ , and _Ku_ := _⌊dG_ ( _u_ ) _/_ (2 _t_ ) _⌋_ , so _tmu_ = _|NG_ ( _u_ ) _∩ W_<sup>_∗_</sup> _| ≤ dG_ ( _u_ ) _<_ 2 _t_ ( _Ku_ + 1) and _tKu ≤⌊dG_ ( _u_ ) _/_ 2 _⌋_ . Put _B_ := _{u ∈ Hk_ : _mu > Ku}_ . Every _u ∈ B_ satisfies _mu ≥ Ku_ + 1, so 4 _mu ≥_ 2 _t_ ( _Ku_ + 1) _> dG_ ( _u_ ) _≥_ ∆ _k ≥_ 2<sup>125</sup> (giving _mu >_ 4<sup><u>1</u>∆</sup><sup>_k_and</sup><sup>_mu≥_20)and</sup><sup>_tmu<_2</sup><sup>_t_(</sup><sup>_Ku_+ 1)(giving</sup><sup>_Ku>_</sup><sup><u>1</u></sup> 2<sup>_mu −_1).Double-</sup> counting incidences between _B_ and _I_<sup>_∗_</sup> gives<sup>∆</sup> 4<sup>_<u>k</u>|B|≤_∑︁</sup> _u∈B_<sup>_mu_=∑︁</sup> _i∈I_<sup>_∗|B ∩NG_(</sup><sup>_Vi_)</sup><sup>_|≤r|I∗|_,so</sup> 96 _|B| ≤_<sup><u>384</u></sup> ∆ _k_<sup>_<u>r</u>|I∗|<_</sup> 40000384<sup>_|I∗|<_</sup> 401<sup>_|I∗|_.Formarandomsubset</sup><sup>_J_0</sup><sup>_⊆I∗_byincludingeach</sup><sup>_i∈I∗_</sup> independently with probability 2 _/_ 5, set _Xu_ := _|J_ 0 _∩Su|_ ( _u ∈ B_ ), put _B_ bad := _{u ∈ B_ : _Xu > Ku}_ , and set _J_ := _J_ 0 _\_<sup>⋃︁</sup> _u∈B_ bad<sup>_Su_;then</sup><sup>_|J ∩Su| ≤Ku_forevery</sup><sup>_u ∈Hk_.Foreach</sup><sup>_u ∈B_,whenever</sup><sup>_Xu> Ku_</sup> we have _Xu ≥ Ku_ + 1 _>_<sup><u>1</u></sup> 2<sup>_mu_andhence</sup><sup>_Xu −_</sup><sup><u>2</u></sup> 5<sup>_mu>_</sup> 101<sup>_mu>_</sup> 201<sup>_mu>_0;sinceE[</sup><sup>_Xu_] =</sup><sup><u>2</u></sup> 5<sup>_mu_and</sup> Var( _Xu_ ) = 256<sup>_mu_,Chebyshev’sinequalitygives</sup><sup>_mu_Pr(</sup><sup>_Xu>Ku_)</sup><sup>_≤mu ·_</sup><sup><u>(</u></sup> (<sup>6</sup> _m_<sup>_<u>/</u>_</sup> _u_<sup>25</sup> _/_ 20)<sup><u>)</u></sup><sup>_mu_</sup><sup><u>2</u>=96.Because</sup> 

44 

_|J| ≥|J_ 0 _|−_<sup>∑︁</sup> _u∈B_<sup>_mu_</sup><sup>**1**</sup><sup>_X_</sup> _u_<sup>_>K_</sup> _u_<sup>, taking expectations yields E[</sup><sup>_|J|_]</sup><sup>_≥_</sup><sup><u>2</u></sup> 5<sup>_|I∗|−_96</sup><sup>_|B| ≥_(</sup><sup><u>2</u></sup> 5<sup>_−_</sup> 40<sup><u>1</u>)</sup><sup>_|I∗|_=</sup><sup><u>3</u></sup> 8<sup>_|I∗|_,</sup> so we may fix an outcome _J ⊆ I_<sup>_∗_</sup> with _|J| ≥_<sup><u>3</u></sup> 8<sup>_|I∗| >_0(hence</sup><sup>_|J| ≥_1)and</sup><sup>_|J∩Su| ≤Ku_on</sup><sup>_Hk_.</sup> Put _W_ 0 :=<sup>⨆︁</sup> _i∈J_<sup>_Vi⊆W ∗_,</sup><sup>_V_0:=</sup><sup>_V_(</sup><sup>_G_)</sup><sup>_\ W_0,and</sup><sup>_K_0:=</sup><sup>_G_[</sup><sup>_V_0];then</sup><sup>_W_0isnon-empty,twin-</sup> closed (as _W_<sup>_∗_</sup> _⊆ V_ =<sup>pure</sup> _r_ ( _G_ ) is a union of open-twin classes _Vi_ ), of size _|W_ 0 _|_ = _t|J| ≤_ 2 _|J|_ , and satisfies _|NG_ ( _u_ ) _∩ W_ 0 _|_ = _t|J ∩ Su| ≤ tKu ≤⌊dG_ ( _u_ ) _/_ 2 _⌋_ for all _u ∈ Hk_ . Let _W_ tr _⊆ W_ 0 select one vertex from each twin class _Vi_ ( _i ∈ J_ ), so _|W_ tr _|_ = _|J| ≥_ 1, _|W_ tr _∩ VX | ≤_ 1 for all _X ∈_ (︁ _V>rr_ ( _G_ ))︁, and _|NG_ ( _u_ ) _∩ W_ tr _| ≤|NG_ ( _u_ ) _∩ W_ 0 _| ≤_<sup><u>1</u></sup> 2<sup>_dG_(</sup><sup>_u_)on</sup><sup>_Hk_.Since</sup><sup>_W_tr</sup><sup>_⊆W_0,every</sup><sup>_X∈_</sup> (︁ _V>rr_ ( _G_ ))︁ has _|VX \ W_ 0 _| ≤|VX \ W_ tr _|_ , so _A_ ( _W_ tr) _⊆A_ ( _W_ 0) and _|R_ ( _W_ tr) _| ≤|R_ ( _W_ 0) _|_ . 

Applying (1) and Lemma 8.3(2) to _W_ 0, pick _ρ ∈R_ ( _W_ 0) attaining the maximum in (1), with witness _ϕ_ := _ϕρ ∈_ Φind( _K_ 0 _, G_ ). For every _u ∈ Hk−_ 1 _⊆ V_ 0, inducedness of _ϕ_ gives _dG_ ( _ρ_ ( _u_ )) = _dK_ 0( _u_ ) + _δ_ ( _u_ ), where _δ_ ( _u_ ) := _|NG_ ( _ρ_ ( _u_ )) _∩ Rϕ| ≥_ 0. Because _ρ_ : _Hk−_ 1 _→ Hk−_ 1 is a bijection, _Rϕ ⊆ V_ =<sup>pure</sup> _r_ ( _G_ ) has size _|W_ 0 _|_ (Lemma 8.2), and _NG_ ( _Rϕ_ ) _⊆ Hk−_ 1 (Lemma 8.3(2)), we have the exact conservation identity 



<!-- Start of picture text -->
=<br>∑︂ δ ( u ) = EG ( Hk− 1 , Rϕ ) ∑︂ dG ( w ) = r|W 0 |.<br>u∈Hk− 1 w∈Rϕ<br><!-- End of picture text -->

For _u ∈ Hk−_ 1 _\ L_<sup>iso</sup> _k−_ 1<sup>with</sup><sup>_u∈Uq_(</sup><sup>_u_)(</sup><sup>_k−_1</sup><sup>_≤q_(</sup><sup>_u_)</sup><sup>_≤L −_1),</sup><sup>_dK_</sup> 0<sup>(</sup><sup>_u_)</sup><sup>_≤dG_(</sup><sup>_u_)</sup><sup>_<_2∆</sup><sup>_q_(</sup><sup>_u_)and</sup> _δ_ <u>(</u> _u_ <u>)</u> _c_ ( _u_ ) _≤ dT_ ( _u_ ) _≤ dG_ ( _u_ ) _<_ 2∆ _q_ ( _u_ ) (Lemma 3.4(2)), so _dG_ ( _ρ_ ( _u_ )) _≤_ 2∆ _q_ ( _u_ )(1 + 2∆ _q_ ( _u_ )<sup>).Applying</sup> <u>1</u> _c_ <u>(</u> _u_ <u>)</u> Lemma 2.4(2) at _ε_ := 200 _r_<sup>_∈_(0</sup><sup>_,_1]andmultiplyingby</sup><sup>_c_(</sup><sup>_u_)</sup><sup>_≥_0(using</sup> 2∆ _q_ ( _u_ )<sup>_<_1;equality0 =0</sup> occurs when _c_ ( _u_ ) = _δ_ ( _u_ ) = 0) gives 



<!-- Start of picture text -->
δ ( u )<br>c ( u ) log2  dG ( ρ ( u )) ≤ c ( u ) log2(2∆ q ( u )) + c ( u ) log2(200 r ) +<br>200 r  ln 2 .<br><!-- End of picture text -->

Summing over _u ∈ Hk−_ 1 _\ L_<sup>iso</sup> _k−_ 1<sup>:∑︁</sup><sup>_c_(</sup><sup>_u_)</sup><sup>_≤_2</sup><sup>_|Hk−_1</sup><sup>_| −_2</sup><sup>_<_2</sup><sup>_|Hk−_1</sup><sup>_|_(Lemma3.4(1))and1</sup><sup>_<_200</sup><sup>_r<_</sup> _δ_ <u>(</u> _u_ <u>)</u> _<u>|W</u>_ <u>0</u> _<u>|</u>_ 2∆ _k−_ 1 give<sup>∑︁</sup> _c_ ( _u_ ) log2(200 _r_ ) _<_ 2 _|Hk−_ 1 _|_ log2(2∆ _k−_ 1), while<sup>∑︁</sup> 200 _r_ ln 2<sup>_≤_</sup> 200 ln 2<sup>,andLemma3.4(2)</sup> gives 



<!-- Start of picture text -->
L− 1 L− 1<br>∑︂ c ( u ) log2(2∆ q ( u )) ≤ ∑︂ 2 |Hq|  log2(2∆ q ) + ∑︂ ∑︂ w ˜ T log2(2∆ q ) .<br>u∈Hk− 1 \L iso k− 1 q = k− 1 q = k T ∈Fq ( k− 1) ,≥ 2<br><!-- End of picture text -->

Dividing (1) by _|_ Aut( _G_ ) _|Hk−_ 1 _|_ via Lemma 3.4(3), canceling _Fq_<sup>(</sup><sup>_k−_1)</sup><sup>_,_iso</sup> factorials, applying _w_ ˜ _T_ ! _>_ ( _w_ ˜ _T /e_ )<sup>_w_˜</sup><sup>_T_</sup> (Lemma 2.4(1)), and using _|Hk−_ 1 _|_ log2(16∆ _k−_ 1) _≤_ 2 _|Hk−_ 1 _|_ log2(2∆ _k−_ 1) (as ∆ _k−_ 1 _≥_ 4) together with _|R_ ( _W_ tr) _| ≤|R_ ( _W_ 0) _|_ yields 



<!-- Start of picture text -->
2 |R ( W tr) | 2 |R ( W 0) | |W 0 |<br>log2 ≤ log2 < Vk− 1 +<br>(︄ ⃓⃓Aut( G ) |Hk− 1 )︄ (︄ ⃓⃓Aut( G ) |Hk− 1 )︄ 200 ln 2 .<br><!-- End of picture text -->

Applying Lemma 8.3(3) to _W_ tr ( _|W_ tr _|_ = _|J|_ ) and using _|W_ 0 _| ≤_ 2 _|J|_ and ln 2 _>_ 0 _._ 693 (so 200 ln 25 _·_ <u>2</u><sup>=</sup> 20 ln 21<sup>_<_0</sup><sup>_._08)gives</sup><sup>_|J|<_5</sup><sup>_Vk−_1 + 0</sup><sup>_._08</sup><sup>_|J|_,i.e.,0</sup><sup>_._92</sup><sup>_|J|<_5</sup><sup>_Vk−_1.Since</sup><sup>_|J|≥_</sup><sup><u>3</u></sup> 8<sup>_|I∗|_and0</sup><sup>_._92</sup><sup>_·_</sup><sup><u>3</u></sup> 8<sup>=</sup> 0 _._ 345 _>_ 3<sup><u>1</u>,weobtain</sup><sup>_|I∗| <_15</sup><sup>_Vk−_1andhence</sup><sup>_|W ∗|_=</sup><sup>_t|I∗| ≤_2</sup><sup>_|I∗| <_30</sup><sup>_Vk−_1.</sup> (3) Summing<sup>∆</sup> _Lp_<sup>_<u>p</u>Vp_over0</sup><sup>_≤p≤L −_1viaLemma3.3(3)andProposition6.5(2)gives</sup><sup>_<_</sup> (0 _._ 01+16+48+18 _._ 4+73+0 _._ 01 _·_ 180) _m_ = 157 _._ 21 _m <_ 200 _m_ . For each _k_ min _≤ k ≤ L−_ 1, _Wk_ splits into _L_<sup>3</sup> _<u>k−</u>_ <u>1</u> _<_ 200 log2(2∆ _k_ ) = 200 _Lk−_ 1 sets _Wk,r_<sup>(</sup><sup>_t_),so(2)gives</sup><sup>_|Wk|_log</sup> 2<sup>(2∆</sup><sup>_k_)</sup><sup>_≤_6000</sup> ∆ _k−_ 1<sup>(∆</sup> _Lk_<sup>_<u>k</u>_</sup> _−_<sup>_−_</sup> 1<sup><u>1</u></sup><sup>_Vk−_1).Since</sup> _L_<sup>3</sup> _<u>k−</u>_ <u>1</u> _<u>d</u>_ ¯<sup>3</sup> _x ↦→_<sup><u>(log2</u></sup> _x_<sup><u>(4</u></sup><sup>_x_</sup><sup><u>))3</u></sup> decreases on [2<sup>125</sup> _, ∞_ ) and ∆ _k−_ 1 _>_ 2<sup>_d/_¯8</sup><sup>_−_2</sup> (Lemma 3.3(1)), ∆ _k−_ 1<sup>_<_</sup> 2<sup><u>(</u></sup> _d/_<sup>¯</sup><sup>_d_</sup><sup><u>¯</u></sup><sup>_<u>/</u>_</sup> 8<sup>8</sup> _−_<sup><u>)3</u></sup> 2<sup>=</sup> 128 _·_ 2 _d/_<sup><u>¯</u></sup> 8<sup>,</sup> whence<sup>∑︁</sup><sup>_L_</sup> _k_ =<sup>_−_</sup> _k_<sup>1</sup> min<sup>_|Wk|_log</sup> 2<sup>(2∆</sup><sup>_k_)</sup><sup>_<_</sup><sup><u>6000</u></sup> 128<sup>_·_</sup><sup><u>200</u></sup> 2 _<u>dd/</u>_ ¯<sup><u>¯3</u></sup> 8<sup>_m <_</sup><sup><u>10</u></sup> 2 _d/_<sup>4¯</sup><sup>_<u>d</u>_</sup> 8<sup>¯3</sup><sup>_m ≤_</sup><sup><u>8</u></sup><sup>_<u>×</u>_</sup> 2<sup><u>2501013</u></sup> _m <_ 10<sup>_−_61</sup> _m <_ 10<sup>_−_50</sup> _m_ . 

45 

## **9 Completion of the Proof of Theorem 1.1** 

_Proof of Theorem 1.1._ Suppose for the sake of contradiction that there exist non-isomorphic finite simple undirected graphs _G_ 0 and _F_ 0 on _n_ 0 _≥_ 4 vertices with _m_ = _|E_ ( _G_ 0) _|_ = _|E_ ( _F_ 0) _| ≥_ 1000 _n_ 0 and _DE_ ( _G_ 0) = _DE_ ( _F_ 0). Let _G, H_ and the associated dyadic Kruskal parameters be as in Lemma 3.3. Combining Lemma 3.3(2) with Propositions 6.5(3), 7.3(2), and 8.4(3) yields 



<!-- Start of picture text -->
0 . 15  m < Sum 1 + Sum 2<br><!-- End of picture text -->



<!-- Start of picture text -->
L− 1 L− 1<br>≤ Sum 1 + 10 − 34 m + ∑︂ Ek (2) ,≥ 3 + ∑︂ |Wk|  log2(2∆ k )<br>k = k min k = k min<br>< (︁10 − 34 + 3  ×  10 − 50)︁ m < 10 − 30  m,<br><!-- End of picture text -->

contradicting _m ≥_ 4000 _>_ 0. Therefore _G_ 0<sup>_∼_</sup> = _F_ 0, and every finite simple undirected graph on _n_ 0 _≥_ 4 vertices with _m ≥_ 1000 _n_ 0 edges is edge-reconstructible. 

## **References** 

- [1] N. Alon, Y. Caro, I. Krasikov, and Y. Roditty, _Combinatorial reconstruction problems_ , J. Combin. Theory Ser. B **47** (1989), no. 2, 153–161. 

- [2] J. A. Bondy, _A graph reconstructor’s manual_ , in _Surveys in Combinatorics, 1991_ (A. D. Keedwell, ed.), London Math. Soc. Lecture Note Ser., vol. 166, Cambridge Univ. Press, Cambridge, 1991, pp. 221–252. 

- [3] J. A. Bondy and R. L. Hemminger, _Graph reconstruction—a survey_ , J. Graph Theory **1** (1977), no. 3, 227–268. 

- [4] Y. Cai, V. Gupta, Y. Jiang, C. Liaw, A. Mehta, G. Velegkas, and D. Wang, _Cogentic: Multiagent orchestration for automated proof discovery_ , arXiv preprint arXiv:2609.40324 (2026). 

- [5] Y. Caro, I. Krasikov, and Y. Roditty, _Spanning trees and some edge-reconstructible graphs_ , Ars Combin. **20A** (1985), 109–118. 

- [6] M. N. Ellingham, L. Pyber, and X. Yu, _Claw-free graphs are edge reconstructible_ , J. Graph Theory **12** (1988), no. 3, 445–451. 

- [7] D. L. Greenwell, _Reconstructing graphs_ , Proc. Amer. Math. Soc. **30** (1971), 431–433. 

- [8] D. L. Greenwell and R. L. Hemminger, _Reconstructing graphs_ , in _The Many Facets of Graph Theory_ (Proc. Conf. Western Michigan Univ., Kalamazoo, Mich., 1968), Lecture Notes in Math., vol. 110, Springer, Berlin, 1969, pp. 91–114. 

- [9] F. Harary, _On the reconstruction of a graph from a collection of subgraphs_ , in _Theory of Graphs and its Applications_ (Proc. Sympos. Smolenice, 1963), Publ. House Czechoslovak Acad. Sci., Prague, 1964, pp. 47–52. 

- [10] R. L. Hemminger, _On reconstructing a graph_ , Proc. Amer. Math. Soc. **20** (1969), 185–187. 

- [11] P. J. Kelly, _A congruence theorem for trees_ , Pacific J. Math. **7** (1957), 961–968. 

46 

- [12] J. Lauri and R. Scapellato, _Topics in Graph Automorphisms and Reconstruction_ , 2nd ed., London Math. Soc. Lecture Note Ser., vol. 432, Cambridge Univ. Press, Cambridge, 2016. 

- [13] L. Lovász, _A note on the line reconstruction problem_ , J. Combin. Theory Ser. B **13** (1972), 309–310. 

- [14] V. Müller, _The edge reconstruction hypothesis is true for graphs with more than n_ log2 _n edges_ , J. Combin. Theory Ser. B **22** (1977), no. 3, 281–283. 

- [15] W. J. Myrvold, M. N. Ellingham, and D. G. Hoffman, _Bidegreed graphs are edge reconstructible_ , J. Graph Theory **11** (1987), no. 3, 281–302. 

- [16] C. St. J. A. Nash-Williams, _The reconstruction problem_ , in _Selected Topics in Graph Theory_ (L. W. Beineke and R. J. Wilson, eds.), Academic Press, London, 1978, pp. 205–236. 

- [17] L. Pyber, _The edge-reconstruction of hamiltonian graphs_ , J. Graph Theory **14** (1990), no. 2, 173–179. 

- [18] S. M. Ulam, _A Collection of Mathematical Problems_ , Interscience Tracts in Pure and Applied Mathematics, no. 8, Interscience Publishers, New York, 1960. 

- [19] H. Whitney, _Congruent graphs and the connectivity of graphs_ , Amer. J. Math. **54** (1932), no. 1, 150–168. 

47 

