# **Near-Quadratic Sample Compression for All VC Classes**<sup>∗</sup> 

Yang Cai<sup>†</sup> Vineet Gupta Yanchen Jiang Christopher Liaw Aranyak Mehta Shay Moran<sup>‡</sup> Grigoris Velegkas Di Wang Manfred K. Warmuth 

Google 

#### **Abstract** 

The sample compression conjecture is a longstanding open problem in learning theory, originating in the work of Littlestone and Warmuth in the 1980s. At its heart is a connection between simplification and generalization: if a predictor consistent with a training sample is defined using only a small part of that sample, then it is likely to generalize. Sample compression schemes formalize this idea, and many natural learning algorithms can be analyzed this way. 

The sample compression conjecture of Floyd and Warmuth (1995) asserts that every binary concept class of VC dimension _d_ admits a sample compression scheme of size _O_ ( _d_ ); a weaker conjecture asks only for size polynomial in _d_ . Both have remained open: the first bound depending only on _d_ , due to Moran and Yehudayoff (2016), is exponential in _d_ . We prove the weaker conjecture by constructing a sample compression scheme of size _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ). 

## **1 Introduction** 

Learning has two complementary aspects: generalization and simplification. A scientist who observes the outcomes of many experiments may seek to predict the outcome of a new one; this is generalization. The same scientist may also seek to explain the observed outcomes in terms of a small number of informative experiments, from which the remaining observations can be recovered by reasoning; this is simplification. These perspectives are connected by a classical guiding principle: Occam’s razor suggests favoring simpler explanations among those consistent with the observations. In learning, this principle motivates the intuition that a concise explanation of observed data may also generalize well to new examples. Understanding when and how this intuition can be made precise is a fundamental question about learning. Simplification is also of particular interest in modern machine learning, where models that generalize well are often difficult to interpret. 

In learning theory, generalization is captured by Valiant’s PAC learning framework [58], with VC theory providing a fundamental characterization of learnability [59, 8]. Sample compression offers a complementary framework for studying simplification. 

Littlestone and Warmuth introduced sample compression in 1986 [40] as a way to derive generalization bounds that reflect the behavior of natural learning algorithms. In many geometric problems, the concept returned by a learning algorithm is determined by only a few examples. For instance, the smallest axis-aligned rectangle containing all positive examples in the plane is determined by at most four of them: one for each of its sides. Once these examples are known, the rectangle can be reconstructed without remembering the rest of the sample. This observation suggests a way to understand generalization through the amount of data needed to specify the 

> ∗This result was obtained autonomously by the Cogentic multi-agent orchestration [11] running on Gemini 4 Carbon; see the AI Disclosure at the end of the paper for a detailed discussion. 

> †Also affiliated with Yale University. 

> ‡Also affiliated with the Technion. 

1 

learner’s output. Indeed, and as discussed in more detail below, Littlestone and Warmuth showed that such algorithms generalize in Valiant’s PAC setting. A sample compression scheme formalizes 



<!-- Start of picture text -->
Solid dots: positive examples. Crosses: negative examples.<br>x 2<br>zT<br>zR<br>zL<br>zB<br>x 1<br><!-- End of picture text -->

Figure 1: Compression for axis-aligned rectangles. The compressor retains the circled positive examples _T_ , at most one for each side. The reconstructor outputs the smallest axis-aligned rectangle containing _T_ . For a sample realizable by an axis-aligned rectangle, this rectangle contains every positive example and excludes every negative example. 

the idea that a few examples can determine a prediction rule consistent with the entire sample. Such a scheme can be viewed as a protocol between two players: a compressor and a reconstructor. The compressor receives a labeled dataset and sends the reconstructor a small subset of its examples, possibly accompanied by a short string of side-information bits. From this message alone, the reconstructor must produce a concept consistent with every example in the original dataset, including those it never received. 

More formally, let _X_ be a domain of examples and let _C ⊆{_ 0 _,_ 1 _}_<sup>_X_</sup> be a concept class. A finite labeled sample _S_ = (( _x_ 1 _, y_ 1) _, . . . ,_ ( _xm, ym_ )) is _C_ -realizable if some _c ∈C_ satisfies _c_ ( _xi_ ) = _yi_ for every _i_ . A _sample compression scheme of size_ ( _k, b_ ) for _C_ consists of a compressor _κ_ and a reconstructor _ρ_ . Given any such sample, _κ_ ( _S_ ) = ( _T, σ_ ) selects an unordered subset _T ⊆{_ ( _x_ 1 _, y_ 1) _, . . . ,_ ( _xm, ym_ ) _}_ with _|T | ≤ k_ and a bit string _σ ∈{_ 0 _,_ 1 _}_<sup>_≤b_</sup> . Given only _T_ and _σ_ , the reconstructor outputs a concept _h_ = _ρ_ ( _T, σ_ ) : _X →{_ 0 _,_ 1 _}_ satisfying _h_ ( _xi_ ) = _yi_ for every _i_ , including examples outside _T_ . The two bounds _k_ and _b_ hold uniformly over all realizable samples, independently of their size. 



<!-- Start of picture text -->
T ⊆ S, |T | ≤ k<br>S =  { ( xi, yi ) } m i =1 Compressor Small labeled subset Reconstructor h  =  ρ ( T, σ )<br>Labeled sample κ σ ∈{ 0 ,  1 } ≤b ρ concept<br>Side information<br>h ( x ) =  y for every ( x, y )  ∈ S<br><!-- End of picture text -->

Only ( _T, σ_ ) is transmitted; _h_ also fits every example in _S \ T_ . 

Figure 2: A sample compression scheme. The reconstructed concept is consistent with the entire sample, not only the retained examples. 

**Compression implies generalization.** Littlestone and Warmuth [40] proved that bounded-size compression guarantees PAC learnability. For any fixed choice of compression indices and side 

2 

information, the reconstructed concept is independent of the remaining examples. A union bound over these choices yields the generalization guarantee. Quantitatively, a compression scheme of size ( _k, b_ ) yields, for target generalization error _ε_ , PAC sample complexity _O_<sup>˜︁</sup> (( _k_ + _b_ ) _/ε_ ) [40, 23, 26]; so-called _stable sample compression schemes_ admit sharper bounds of order _O_ ( _k/ε_ ) [62, 9, 28], with confidence dependence suppressed here. 

This is an algorithm-dependent expression of Occam’s razor [55]. This viewpoint extends classical minimum-description-length and bit-length Occam bounds [51, 7], which use a fixed binary encoding of concepts. In the compression framework, such descriptions correspond to retaining no examples and transmitting the entire description as side information. Allowing the description to be anchored in the sample itself is substantially more expressive: bounded-length binary descriptions specify only finitely many concepts, whereas a bounded number of examples can encode concepts from an infinite class, such as thresholds on R. Geometric compression and margin-based learners illustrate this advantage; for example, Perceptron-style learners under margin _γ_ on unit-norm instances retain _O_ (1 _/γ_<sup>2</sup> ) examples even in an infinite-dimensional Hilbert space [26, 28]. 

The reach of compression-based generalization goes beyond realizable binary classification. It extends to agnostic learning [19] and real-valued regression [29, 3], and—allowing compression size to grow polylogarithmically with the sample size where needed—to settings where uniform convergence can fail, including partial concept classes [1], multiclass classification over infinite label spaces [19, 10], adversarially robust classification [44], and density estimation for mixtures of Gaussians [2]. 

**From learnability to compression.** Having established that compressibility implies PAC learnability, Littlestone and Warmuth [40] posed the converse question for binary classification: does every PAC-learnable class, equivalently every concept class of finite VC dimension _d_ , admit a sample compression scheme whose size depends only on _d_ ? Floyd and Warmuth [23] further conjectured that _O_ ( _d_ ) examples suffice, a question now known as the _sample compression conjecture_ . 

Conceptually, this asks how far Occam’s principle can be reversed: if a class can be learned from data, can every realizable sample also be simplified into a bounded number of its examples, from which all its labels can be recovered? 

Allowing dependence on the sample size _m_ , Freund [24] and Helmbold and Warmuth [33] used boosting to obtain schemes retaining _O_ ( _d_ log _m_ ) examples (plus side information, as noted by Floyd and Warmuth [23, Section 9.1]), while schemes of exact size _d_ were constructed for structured families such as maximum and extremal classes [23, 46]. For general VC classes, the existence of any sample-independent bound _f_ ( _d_ ) remained open for thirty years, until Moran and Yehudayoff [47] constructed a scheme of size 2<sup>_O_(</sup><sup>_d_)</sup> . 

This exponential bound leaves a substantial quantitative gap between learnability and compression: the optimal PAC sample complexity of VC- _d_ classes is of order _d/ε_ for constant confidence [8, 27], whereas the generalization guarantee obtained from the exponential compression scheme is exponentially larger in _d_ . Even the weaker question of whether every VC class admits a polynomial-size compression scheme has remained a central open problem [23, 61, 47]. 

In this work, we answer the polynomial sample compression question in the affirmative, obtaining the first asymptotic improvement over [47] for general VC classes and achieving near-quadratic compression size _O_<sup>˜︁</sup> ( _d_<sup>2</sup> ). Throughout, log _x_ in asymptotic bounds denotes log2 max _{x,_ 2 _}_ . 

**Theorem 1.1** (Main Theorem) **.** _Every concept class C ⊆{_ 0 _,_ 1 _}_<sup>_X_</sup> _of VC dimension d ≥_ 1 _admits a labeled sample compression scheme of size k_ = _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ) _examples and b_ = _O_ ( _d_ log<sup>2</sup> _d_ ) _sideinformation bits._ 

Our bounds concern the size of the compressed representation, not the computational complexity 

3 

of finding or reconstructing it. 

_Remark_ 1.2 _._ Our result and proof approach have several properties and implications; we list some of them below: 

- (a) **Weighted majority scheme:** The reconstructed concept _h_ = _ρ_ ( _T, σ_ ) is always a weighted majority vote of at most ( _k_ + 1)<sup>_d_</sup> concepts from _C_ (placing _>_ 1 _/_ 2 weight on the true label at every sample point; see Remark A.3 for infinite domains). 

- (b) **Unlabeled vs. labeled examples:** Our scheme requires only _O_ ( _d_ log _d_ ) labeled examples (and _O_ ( _d_ log<sup>2</sup> _d_ ) bits of side information), while the remaining _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ) examples are _unlabeled_ points (likewise preserved on infinite domains via Remark A.3). 

- (c) **Agnostic sample compression.** Our result also implies an agnostic sample compression scheme of the same size. Indeed, and as observed by David, Moran, and Yehudayoff [19], such a scheme can be obtained by applying a realizable sample compression scheme to the subsample on which an empirical risk minimizer _c_<sup>_∗_</sup> _∈C_ agrees with the labels. The resulting predictor is consistent with this subsample and therefore makes no more errors on the original sample than _c_<sup>_∗_</sup> . 

### **1.1 Proof Overview** 

Let us recall what we need to prove. Given a concept class _C_ of VC dimension _d_ , we seek a sample compression scheme with the bounds stated in the theorem. Given a realizable labeled sample _S_ , the compressor stores a small number of examples and a small amount of side information. From this encoding, the reconstructor must recover a concept consistent with the entire sample. Without loss of generality, we assume that _C_ is finite, by the compactness theorem for sample compression of Ben-David and Litman [6]. 

As in Moran and Yehudayoff’s scheme [47], our approach is to reconstruct a weighted majority vote of concepts from _C_ . We can view the normalized weights as a distribution over concepts. If, at each sample point, a concept drawn from this distribution predicts the correct label with probability greater than 1 _/_ 2, the weighted vote agrees with every label in the sample. 

Moran and Yehudayoff use the minimax theorem to obtain a distribution over concepts with low error at each sample point. They then sparsify this distribution by sampling a short list of concepts whose majority vote remains consistent with the sample. A similar sampling argument is used in [39, 38] to sparsify mixed strategies. In that setting, a union bound gives a logarithmic dependence on the number of the opponent’s pure strategies. Moran and Yehudayoff use uniform convergence for the dual class to replace this logarithmic dependence with a bound in terms of the dual VC dimension. _We avoid the dependence on the dual VC dimension, which can be exponential in d, by encoding the set of concepts used in the weighted majority vote with a small set of unlabeled examples._ 

**Encoding and Reconstruction.** Recall that our encoding contains _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ) unlabeled examples and _O_ ( _d_ log _d_ ) labeled examples. The unlabeled examples specify which concepts participate in the vote, and the labeled examples specify their weights. 

How do the unlabeled examples specify the concepts? Fix a linear order on _C_ . For every realizable labeling of the unlabeled examples, take the first concept in that order that realizes it. The crucial property is that the resulting set of representatives admits a distribution _q_ with low error at every sample point: 



<!-- Start of picture text -->
Pr 4 for every ( x, y )  ∈ S . (1)<br>h∼q [ h ( x ) ̸  =  y ]  ≤ 1<br><!-- End of picture text -->

4 



<!-- Start of picture text -->
c ( x 1) = 1 c 3 Add a c 3 (1 ,  1)<br>c 2 second c 2<br>unlabeled (1 ,  0)<br>c 1 c 4 example c 1 c 4<br>H x 1<br>c 8 c 8<br>c 5 c 5<br>c 7 c 7<br>c 6 c 6 (0 ,  1)<br>c ( x 1) = 0 (0 ,  0)<br>W =  {x 1 } W ′ =  {x 1 , x 2 }<br>Hx 2<br><!-- End of picture text -->

Figure 3: The black dots represent linear classifiers as points in the dual space. The blue dots mark the representatives of the occupied cells. On the left, the line corresponding to one unlabeled example separates classifiers that label it 0 from those that label it 1. On the right, a second unlabeled example adds a line that refines the partition. 

We note that the constant 1 _/_ 4 is chosen for concreteness; in fact, any constant bounded away from 1 _/_ 2 would work. For now, assume that we have a set of unlabeled examples whose representatives admit a distribution satisfying (1). We first explain how to use these representatives to reconstruct a weighted majority vote consistent with the sample. In the next part, we show how to choose the unlabeled examples so that their representatives have this property. 

The pointwise error bound in (1) is what makes the weighted majority step work: the compressor runs the multiplicative weights update (MWU) algorithm on the representatives. In each round it selects a point from the full sample on which the current weights assign the most mass to the wrong label. The standard analysis shows that after _O_ ( _d_ log _d_ ) rounds the vote formed from the average of the round-by-round weights agrees with every sample label. The compressor stores the labeled examples used in these updates (these are the additional _O_ ( _d_ log _d_ ) labeled examples used in our scheme). The reconstructor runs the algorithm on those examples and returns this weighted vote. 

**Choosing the unlabeled examples.** The most technical part of the proof is choosing the unlabeled examples so that their representatives admit a distribution satisfying (1). To visualize the construction, think of the concepts as linear classifiers (this is only for illustration; the argument applies to any finite concept class). Geometrically, each linear classifier can be represented as a point in the dual parameter space, and each unlabeled example defines a hyperplane, shown as a line in Figure 3. This hyperplane separates the classifiers that label the example 0 from those that label it 1. 

We start with a single cell and add a few hyperplanes in each round to refine the partition. The classifiers in each cell agree on all the examples chosen so far, and the first classifier in the fixed order is the cell’s representative. We continue until the set of representatives admits a distribution satisfying (1). 

We maintain a pair ( _Pt, µt_ ): the hyperplanes chosen so far determine the partition _Pt_ , and _µt_ is a distribution over the entire class _C_ . Initially, there are no hyperplanes, so _P_ 0 has a single cell, and _µ_ 0 puts all its mass on the target concept _c_<sup>_∗_</sup> . If _c_<sup>_∗_</sup> is first in the fixed order, it is the representative of this cell, and _µ_ 0 already satisfies (1), so we stop. Otherwise, we update the distribution and refine the partition by adding hyperplanes. We add _O_ ( _d_ log _d_ ) unlabeled examples per continuing round and show that _O_ ( _d_ log _d_ ) such rounds suffice; the final set contains _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ) unlabeled examples. 

5 

An important invariant of the process is that the entropy of the distribution induced by the cell masses increases in each continuing round by at least a universal constant (these masses indeed form a distribution since the cells partition the space). Note that the initial entropy of the cell masses is 0, since the only cell has mass 1 and that the entropy is always upper bounded by the logarithm of the number of occupied cells, and that the latter is upper bounded by the Sauer–Shelah–Perles lemma. 

As the construction proceeds, we keep the pointwise error at stage _t_ at most _tδ_ . We stop when the set _A_ of current representatives has mass _µ_ ( _A_ ) _≥_ 1 _/_ 4. Our choice of _δ_ ensures that the pointwise error under _µ_ is at most 1 _/_ 16 at termination. Thus _q_ = _µ_ ( _· | A_ ) satisfies (1), since for every ( _x, y_ ) _∈ S_ , 



<!-- Start of picture text -->
Pr ≤ 1 / 16<br>h∼q [ h ( x ) ̸  =  y ] = Pr h∼µ [ h ( x µ ) ( ̸  = A ) y, h ∈ A ] 1 / 4 = 4 1 .<br><!-- End of picture text -->

Let ( _Pt, µt_ ) be the current pair of a partition and distribution. To construct the next pair ( _Pt_ +1 _, µt_ +1), we first use a minimax argument to choose _µt_ +1 and then use _µt_ +1 to derive _Pt_ +1. The derivation of ( _Pt_ +1 _, µt_ +1) is the most involved step in the proof and we discuss it in further detail at the end of this overview. For now, we just describe the necessary properties of the construction and how they imply an upper bound on the number of unlabeled examples. The distribution _µt_ +1 satisfies 



<!-- Start of picture text -->
µt +1( C ) =  µt ( C ) for every C ∈Pt,<br><!-- End of picture text -->

and 



<!-- Start of picture text -->
h∼ Pr µt +1 [ h ( x ) ̸  =  y ]  ≤ ( t  + 1) δ for every ( x, y )  ∈ S.<br><!-- End of picture text -->

Thus, changing the distribution preserves the mass of every current cell and therefore preserves the entropy of the current partition. 

We now hold _µt_ +1 fixed and construct the refined partition _Pt_ +1; there are two possibilities: either a final batch of _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ) unlabeled examples produces a partition whose representatives carry mass at least 1 _/_ 4, in which case conditioning on them gives a distribution satisfying (1) and we stop; or a batch of _O_ ( _d_ log _d_ ) unlabeled examples increases the entropy of the cell masses by at least a universal constant _γ >_ 0. Geometrically, these examples add hyperplanes that split the current cells. In the continuing case, the refined partition and the fixed distribution form the next pair ( _Pt_ +1 _, µt_ +1). 

To bound the number of continuing rounds, let _R_ = Θ( _d_ log _d_ ) and set _δ_ = 1 _/_ (16 _R_ ). Let _B_ = _O_ (1 _/δ_ ) = _O_ ( _d_ log _d_ ) bound the number of examples added per continuing round, and let _Hr_ be the entropy after _r ≥_ 1 such rounds. The entropy increase and the Sauer–Shelah–Perles bound on the number of occupied cells give 



<!-- Start of picture text -->
γr ≤ Hr ≤ d  log2( eBr ) .<br><!-- End of picture text -->

For a sufficiently large constant in _R_ , these inequalities force termination within _R_ rounds. The continuing rounds use _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ) unlabeled examples in total. The possible final batch uses _O_ (( _d/δ_ ) log(1 _/δ_ )) = _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ) additional examples, so the same bound holds for the entire construction. 

**Choosing the next distribution and partition.** We now explain the ideas behind the two steps above. Let _Kt_ be the polytope of distributions over _C_ that preserve the current cell masses and have pointwise error at most ( _t_ + 1) _δ_ . Formally, 



<!-- Start of picture text -->
for every C ∈Pt,<br>Kt = ν ∈ ∆( C ) : ν ( C ) =  µt ( C ) ,<br>Pr h∼ν [ h ( x ) ̸  =  y ]  ≤ ( t  + 1) δ for every ( x, y )  ∈ S<br>{︄ }︄<br><!-- End of picture text -->

6 

where ∆( _C_ ) denotes the set of probability distributions over _C_ . 

We define a zero-sum game in order to choose _µt_ +1 within this polytope. In this game, both players’ strategies are the distributions in _Kt_ . The payoff is determined as follows. First, a common cell _C_ is chosen with probability _µt_ ( _C_ ). Each player then independently draws a concept from its chosen distribution conditioned on _C_ . The earlier concept in the fixed order wins, with ties broken uniformly. By symmetry and the minimax theorem, the game has value 1 _/_ 2 and admits a symmetric equilibrium. We choose _µt_ +1 to be an optimal distribution in this equilibrium. Thus, no feasible distribution in _Kt_ beats it with probability greater than 1 _/_ 2. 

We now fix the opponent’s strategy to _µt_ +1 and consider the problem of finding a best response within _Kt_ . This is a linear program, and the equilibrium property guarantees that _µt_ +1 itself is an optimal solution. If the representatives already carry at least 1 _/_ 4 of the mass of _µt_ +1, we are done. Otherwise, linear programming duality, together with the _δ_ -slack of _µt_ , yields a distribution _p_<sup>_∗_</sup> over sample points. The key property of _p_<sup>_∗_</sup> is that the hyperplane corresponding to a random point drawn from it separates concepts in the same cell with probability bounded below in terms of their distance in the fixed linear order. The distance here is measured by the conditional _µt_ +1-mass between them. This property allows us to choose a small set of hyperplanes that refines the partition in the desired way. 

This yields the two refinement cases described above. If at least half the cell mass lies in cells with a concept carrying more than half of that cell’s mass, a ( _δ/_ 2)-net under _p_<sup>_∗_</sup> separates these concepts from all their earlier predecessors. They become representatives of the refined cells and together carry mass greater than 1 _/_ 4. Otherwise, _O_ (1 _/δ_ ) examples drawn from _p_<sup>_∗_</sup> split the spread-out cells enough to increase their total cell-mass entropy by a universal constant. Deriving _p_<sup>_∗_</sup> from linear programming duality and analyzing these two cases are the main technical steps; the details appear in Section 4. 

### **1.2 Related Work** 

While our overall compression scheme is new, its individual components connect naturally to classical ideas across learning theory, algorithmic game theory, optimization, and combinatorics. Below, we survey some of these connections and related works. 

**Upper bounds for structured classes and general VC classes.** Following Littlestone and Warmuth [40], linear-size compression schemes were constructed for many structured families. Floyd and Warmuth [23] gave labeled schemes of size _d_ for _maximum_ classes. Maximum classes also admit unlabeled compression schemes of size _d_ [13], and Moran and Warmuth [46] established size- _d_ labeled schemes for all _extremal_ classes. Size- _O_ ( _d_ ) schemes are likewise known for intersection-closed classes [32, 23] and halfspaces in R<sup>_d_</sup> via stable compression [23, 62, 9, 28], while sample-independent schemes parameterized by auxiliary geometric or model-theoretic invariants were established for classes of bounded variability [6], Helly-type classes [9], and definable families in stable, o-minimal, and NIP structures [35, 42, 15, 16]. For arbitrary VC classes, early bounds depended on the sample size _m_ or the class cardinality _|C|_ , retaining _O_ ( _d_ log _m_ ) examples (plus side information) via boosting [24, 33] and _O_ ( _d_ 2<sup>_d_</sup> log log _|C|_ ) [45]. The first bound depending solely on _d_ was given by Moran and Yehudayoff [47], who devised sample compression schemes with exponential dependence on _d_ , subsequently extended and reduced to agnostic, multiclass, real-valued, and adversarially robust settings [19, 44, 29, 3, 4]. 

**Lower bounds and structural obstructions.** On the lower bound side, simple counting shows that worst-case classes of VC dimension _d_ (such as subsets of N of size at most _d_ ) require 

7 

_k ≥ d_ examples regardless of side-information bits, while every class of VC dimension _d_ requires _k ≥ d/_ 5 without side bits (or _k_ + _b_ = Ω( _d_ ) with side bits) even on a single shattered _d_ -tuple [23]. While no binary class is known to require strictly more than _d labeled_ examples, P´alv¨olgyi and Tardos [50] disproved Kuzmin and Warmuth’s analogous size- _d_ conjecture for _unlabeled_ compression, exhibiting VC classes whose smallest unlabeled scheme strictly exceeds _d_ (e.g., size 3 at _d_ = 2). On the methodological side, since maximum and extremal classes of VC dimension _k_ admit size- _k_ compression schemes [23, 46], Floyd and Warmuth [23] suggested compressing a general VC- _d_ class _C_ by embedding it into a maximum (or extremal) class _C_<sup>_′_</sup> of small VC dimension _k_ and applying the compression scheme of _C_<sup>_′_</sup> . Chase, Chornomaz, Hanneke, Moran, and Yehudayoff [14] proved an exponential barrier to this approach: embedding _C_ into _C_<sup>_′_</sup> preserves dual shattering ( _d_<sup>_∗_</sup> ( _C_ ) _≤ d_<sup>_∗_</sup> ( _C_<sup>_′_</sup> )), whereas every extremal class _C_<sup>_′_</sup> of VC dimension _k_ has dual VC dimension _d_<sup>_∗_</sup> ( _C_<sup>_′_</sup> ) _≤_ 2 _k_ + 1—forcing _k_ = Ω( _d_<sup>_∗_</sup> ( _C_ )) = 2<sup>Ω(</sup><sup>_d_)</sup> whenever _C_ has exponential dual VC dimension. 

**Compression beyond binary labels.** Beyond total binary concepts, the relationship between learnability, uniform convergence, and sample compression changes substantially. For multiclass concept classes _H ⊆Y_<sup>_X_</sup> , uniform convergence is characterized by finiteness of the _graph dimension d_ G [5, 17]; in particular, over a finite label space, every PAC-learnable class satisfies _d_ G = _O_ ( _d_ N log _|Y|_ ), where _d_ N denotes the Natarajan dimension [48, 5]. Whenever _d_ G is finite (even for infinite _Y_ ), reducing to the binary graph class yields sample-independent compression of size 2<sup>_O_(</sup><sup>_d_G)</sup> [19]; because our binary scheme outputs a weighted majority of concepts from _C_ (Remark 1.2(a)), plugging Theorem 1.1 into the reductions of [19, 4] improves this to _O_ ( _d_<sup>2</sup> G<sup>log2</sup><sup>_d_G)</sup> examples and _O_ ( _d_ G log<sup>2</sup> _d_ G) side-information bits (and similarly gives _O_<sup>˜︁</sup> ( _d_ P<sup>2)-size</sup><sup>_ε_-approximate</sup> compression, independent of _ε_ , for [0 _,_ 1]-valued classes of pseudo-dimension _d_ P [4]). Over infinite label spaces, however, uniform convergence is no longer necessary for learnability, and neither the graph dimension nor the Natarajan dimension characterizes PAC learnability [18, 17, 10]. Instead, Brukhim, Carmon, Dinur, Moran, and Yehudayoff [10] proved that multiclass PAC learnability is characterized by the Daniely–Shalev-Shwartz (DS) dimension _d_ DS [18], establishing learnability via compression schemes whose size grows polylogarithmically with the sample size _m_ . In sharp contrast to the binary case [47], Pabbaraju [49] proved that this dependence on _m_ cannot be eliminated: there exists a class over _Y_ = N with _d_ DS = 1 (hence PAC learnable) that admits no bounded-size compression scheme, as any scheme on samples of size _m_ requires size Ω((log _m_ )<sup>1</sup><sup>_−o_(1)</sup> ). Thus, multiclass PAC learnability does _not_ imply sample-independent compression. Analogous separations arise for _partial_ binary concept classes, where classes of VC dimension 1 are PAC learnable yet can fail to admit any bounded-size compression scheme [1], and for _list_ PAC learning, where Hanneke, Moran, and Waknine [30] showed that even over three labels (where uniform convergence holds), 2-list learnable classes need not admit any bounded-size 2-list compression scheme. 

**Boosting as compression and Multiplicative Weights.** Using ensemble updates to build sample-dependent compression schemes (retaining _O_ ( _d_ log _m_ ) examples, plus side information) goes back to Freund [24] and Helmbold and Warmuth [33], building on boosting [53], while Moran and Yehudayoff [47] combined von Neumann’s minimax theorem [60] with dual-VC uniform convergence to eliminate log _m_ at the price of _d_<sup>_∗_</sup> . Lemma 2.2 instead applies the regret bound of Multiplicative Weights [41, 25, 12] to the implicitly transmitted Pool( _W_ ), turning its ( _|W |_ + 1)<sup>_d_</sup> cardinality into a logarithmic _O_ ( _d_ log( _|W |_ + 2)) overhead of labeled examples. 

**Canonical cell representatives and recursive teaching.** Using a fixed sample-independent order to break ties deterministically is standard in sample compression [23, 47] (coupled with 

8 

Ben-David and Litman’s compactness reduction to finite domains [6]). Decoding a concept as min _≺ Cτ_ from a small defining set _W_ also echoes collusion-free teaching models such as the _recursive_ and _no-clash teaching dimensions_ (RTD, NCTD) [20, 36], with Hu, Wu, Li, and Wang [34] proving RTD( _C_ ) = _O_ ( _d_<sup>2</sup> ). Crucially, however, RTD tailors _≺_ carefully to _C_ and selects teaching points from the _entire domain X_ , which need not appear in a sample _X ⊆X_ . Here _≺_ is completely arbitrary, and Pool( _W_ ) is defined via min _≺_ ( _Cτ_ ) across all realizable labelings _τ_ of _W ⊆ X_ by _C_ . 

**Maximal lotteries.** Pushing a distribution downward along an ordinal ranking _≺_ via the constantsum head-to-head payoff _M_ ( _ν, η_ ) = Pr[ _η ≺ ν_ ]+<sup><u>1</u></sup> 2<sup>Pr[</sup><sup>_η_=</sup><sup>_ν_] originates in probabilistic social choice as</sup> _maximal lotteries_ (Kreweras [37]; Fishburn [22]) and appears in learning theory as the _von Neumann winner_ of dueling bandits [21]. In Sections 4.1 and 4.5 we define an appropriate polytope and run this game over it to obtain a symmetric saddle point ( _µ_<sup>_∗_</sup> _, µ_<sup>_∗_</sup> ) and, via its first-order optimality condition, the distribution _p_<sup>_∗_</sup> described above. 

**Slater’s condition and** _ε_ **-nets.** An important technical step towards deriving the distribution _p_<sup>_∗_</sup> is bounding the _ℓ_ 1-norm Λ =<sup>∑︁</sup> _x_<sup>_λx≤_</sup> 2<sup><u>1</u></sup> _δ_<sup>ofthedualmultipliersusingafeasiblepoint</sup><sup>_µr_with</sup> uniform slack _δ_ , via the classical Slater bound in convex optimization [57]. Increasing the error budget from _rδ_ to ( _r_ + 1) _δ_ ensures that each round’s iterate _µr_ satisfies Slater’s condition for the next round. Moreover, complementary slackness in Section 4.5 is asymmetric—requiring _µ_<sup>_∗_</sup> ( _mτ_ ) _>_ 0 only on a heavy concept _mτ_ and not on earlier concepts _b ≺ mτ_ (which may carry _µ_<sup>_∗_</sup> ( _b_ ) = 0)—and because separating _b ≺ mτ_ from _mτ_ only requires hitting a single disagreement point rather than approximating disagreement frequencies, we can terminate using a ( _δ/_ 2)-net [31] of size _O_<sup>˜︁</sup> ( _d/δ_ ) for _C ⊕C_ rather than a ( _δ/_ 2)-approximation of size _O_<sup>˜︁</sup> ( _d/δ_<sup>2</sup> ). 

**Cell-entropy potential.** Partitioning a bounded-VC family by restrictions _c|W_ to a small witness set _W_ so that the Sauer–Shelah–Perles lemma yields at most ( _|W |_ + 1)<sup>_d_</sup> cells rather than 2<sup>_|W|_</sup> is a standard technique in bounded-VC regularity [43]. Here we track progress across refinements via the Shannon entropy _HW_ ( _µ_ ) of the cell weights themselves: holding cell masses fixed during the minimax step keeps _HW_ invariant, while refining by just 2 _/δ_ random draws from _p_<sup>_∗_</sup> (rather than a _O_ ˜︁( _d/δ_ )-point VC _ε_ -net in every round, which would cost _O_ ˜︁( _d_<sup>3</sup> )) gains Ω(1) bits in expectation. 

## **2 Representative Cell Pool and Reconstruction via MWU** 

In this section, we introduce the representative cell pool and show via the Multiplicative Weights Update (MWU) algorithm that once the compressor finds a small subset _W_ of the sample whose representative cell pool captures constant mass of a low-error distribution, reconstruction of the full sample follows directly. This reduces proving Theorem 1.1 to constructing a small such set _W_ . 

By Ben-David and Litman’s compactness lemma [6] (see Lemma A.2 and Remark A.3), if every finite restriction _C|U_ ( _U ⊆X_ finite) admits a ( _k, b_ )-compression scheme with ( _k, b_ ) depending solely on _d_ , then _C_ admits a ( _k, b_ )-scheme on _X_ . Fixing _d ≥_ 1, we therefore assume throughout Sections 2–4 that _X_ is finite, so _C ⊆{_ 0 _,_ 1 _}_<sup>_X_</sup> is finite and non-empty with VC( _C_ ) _≤ d_ . 

Before observing any sample, _κ_ and _ρ_ fix an arbitrary (strict) total order _≺_ on _C_ (and an arbitrary total order on _X × {_ 0 _,_ 1 _}_ for sorting subsets of _X × {_ 0 _,_ 1 _}_ ).<sup>1</sup> 

Given any non-empty<sup>2</sup> _C_ -realizable sample _S_ = (( _x_ 1 _, y_ 1) _, . . . ,_ ( _xm, ym_ )), let _X_ := _{x_ 1 _, . . . , xm} ⊆ X_ be the set of sample points, and let the compressor fix any concept _c_<sup>_∗_</sup> _∈C_ consistent with _S_ 

> 1Because ( _κ, ρ_ ) is defined for a fixed class _C_ , fixing _≺_ inside _κ_ and _ρ_ costs zero bits; cf. [23, 47]. 

> 2If _S_ is empty, _κ_ ( _S_ ) := ( _∅,_ empty string) and _ρ_ ( _∅, σ_ ) := min _≺_ ( _C_ ) _∈C_ trivially suffice. 

9 

( _c_<sup>_∗_</sup> ( _xi_ ) = _yi_ for all _i_ ). For any _c ∈C_ , _µ ∈_ ∆( _C_ ), and _x ∈ X_ , we slightly overload the notation and define the pointwise error of _c_ and of _µ_ at _x_ by 



<!-- Start of picture text -->
err x ( c ) :=  1 [ c ( x ) ̸  =  c ∗ ( x )] and err x ( µ ) := c Pr ∼µ [ c ( x ) ̸  =  c∗ ( x )] = ∑︂ µ ( c ) err x ( c ) .<br>c∈C<br><!-- End of picture text -->

**Definition 2.1** (Cells Induced by _W_ and the Representative Cell Pool) **.** Any subset _W ⊆X_ partitions _C_ into equivalence classes, which we call the _cells induced by W_ , one for each realizable labeling _τ ∈C|W_ : 



<!-- Start of picture text -->
Cτ :=  {c ∈C :  c|W =  τ } ( τ ∈C|W  ) .<br><!-- End of picture text -->

Let min _≺_ ( _Cτ_ ) _∈ Cτ_ denote the _≺_ -smallest concept (the _representative_ ) of _Cτ_ . The _representative cell pool_ of _W_ is the set of all cell representatives: 



<!-- Start of picture text -->
Pool( W ) := min ≺ ( Cτ ) :  τ ∈C|W ⊆C.<br>{︃ }︃<br><!-- End of picture text -->

By the Sauer–Shelah–Perles lemma [59, 52, 56], _|_ Pool( _W_ ) _|_ = _|C|W | ≤_<sup>∑︁</sup><sup>_d_</sup> _i_ =0 (︁ _|Wi |_ )︁ _≤_ ( _|W |_ + 1)<sup>_d_</sup> . Crucially, _ρ_ reconstructs Pool( _W_ ) from the _unlabeled_ set _W_ alone, using only _C_ and _≺_ . 

The next result shows how to decode a distribution over Pool( _W_ ) from an unlabeled set _W_ whose representative cell pool supports a low-error mixture together with a short companion list of labeled points, yielding a weighted-majority voting rule that recovers the labels of the entire sample with zero error. 

**Lemma 2.2** (MWU Reconstruction) **.** _Let W ⊆ X satisfy |W | ≤ k_ 0 _(k_ 0 _≥_ 1 _), and suppose there exists a distribution q ∈_ ∆(Pool( _W_ )) _with_ err _x_ ( _q_ ) _≤_ 1 _/_ 4 _for all x ∈ X. Then, there exists a sequence of t < k_ 1 := 8 _d⌈_ log2( _k_ 0 +1) _⌉ labeled points_ ( _u_ 1 _, c_<sup>_∗_</sup> ( _u_ 1)) _, . . . ,_ ( _ut, c_<sup>_∗_</sup> ( _ut_ )) _from X (allowing repetitions) from which, together with W , the reconstructor recovers a hypothesis h_ : _X →{_ 0 _,_ 1 _} satisfying h_ ( _x_ ) = _c_<sup>_∗_</sup> ( _x_ ) _for all x ∈ X._ 

_Proof._ We run the Multiplicative Weights Update (MWU) algorithm [41, 25] on the expert set Pool( _W_ ) for _k_ 1 rounds, answering in every round with a sample point that is the worst for its current strategy, and we use nothing about MWU beyond its worst-case regret bound (Fact A.4 in Appendix A). Let _N_ := _|_ Pool( _W_ ) _|_ . In round _j_ = 1 _, . . . , k_ 1, MWU plays a distribution _pj ∈_ ∆(Pool( _W_ )) that depends only on the losses revealed in rounds 1 _, . . . , j −_ 1. We then pick a point 



<!-- Start of picture text -->
uj ∈ arg max x∈X err x ( pj )<br><!-- End of picture text -->

on which _pj_ errs most, record ( _uj, c_<sup>_∗_</sup> ( _uj_ )), and reveal to MWU the loss vector _ℓj_ ( _c_ ) := err _uj_ ( _c_ ) = **1** [ _c_ ( _uj_ ) _̸_ = _c_<sup>_∗_</sup> ( _uj_ )] _∈{_ 0 _,_ 1 _}_ (for all _c ∈_ Pool( _W_ )). The loss of MWU in round _j_ is therefore ∑︁ _c_<sup>_pj_(</sup><sup>_c_)</sup><sup>_ℓj_(</sup><sup>_c_) = err</sup><sup>_u_</sup> _j_<sup>(</sup><sup>_pj_) = max</sup><sup>_x∈X_err</sup><sup>_x_(</sup><sup>_pj_).</sup> 

_The average strategy is accurate at every point._ By Fact A.4, the total loss of MWU exceeds that of the best fixed concept in Pool( _W_ <u>),</u> and hence that of the mixture _q_ , whose loss in every round is err _uj_ ( _q_ ) _≤_ 1 _/_ 4, by at most ~~√~~ ( _k_ 1 _/_ 2) ln _N_ : 



<!-- Start of picture text -->
k 1 k 1 k 1<br>k 1 k 1 k 1<br>∑︂ err uj ( pj ) ≤ c∈ Pool(min W ) ∑︂ err uj ( c ) + √ 2 ln  N ≤ ∑︂ err uj ( q ) + √ 2 ln  N ≤ k 4 1 + √ 2 ln  N.<br>j =1 j =1 j =1<br><!-- End of picture text -->

Let _p_ ¯ := _k_ <u>11</u> ∑︁ _kj_ =11<sup>_pj∈_∆(Pool(</sup><sup>_W_))betheaveragestrategyofMWU.Since</sup><sup>_µ ↦→_err</sup><sup>_x_(</sup><sup>_µ_)islinear</sup> and _uj_ is a worst point for _pj_ , every _x ∈ X_ satisfies 



<!-- Start of picture text -->
k 1 k 1<br>err x (¯ p ) = k 1 1 ∑︂ err x ( pj ) ≤ k 1 1 ∑︂ err uj ( pj ) ≤ 1 4 + √ ln2 k N 1 < 1 4 + 1 4 = 1 2 ,<br>j =1 j =1<br><!-- End of picture text -->

10 

where the strict inequality uses _N ≤_ ( _k_ 0 + 1)<sup>_d_</sup> _≤_ 2<sup>_k_1</sup><sup>_/_8</sup> , so that ln _N ≤_<sup>_<u>k</u>_</sup> 8<sup><u>1</u>ln 2</sup><sup>_<_</sup><sup>_<u>k</u>_</sup> 8<sup><u>1</u>.Consequently,</sup> the weighted majority vote of _p_ ¯, 



<!-- Start of picture text -->
⎡ ⎤<br>h ( x ) :=  1 ∑︂ p ¯( c )  > 1 2<br>⎣ c∈ Pool( W ):  c ( x )=1 ⎦ ,<br><!-- End of picture text -->

agrees with _c_<sup>_∗_</sup> on all of _X_ : at every _x ∈ X_ , the _p_ ¯-mass of the concepts voting against _c_<sup>_∗_</sup> ( _x_ ) satisfies err _x_ (¯ _p_ ) _<_<sup><u>1</u></sup> 2<sup>.</sup> 

_Reconstruction._ Each loss vector _ℓi_ is determined by the labeled point ( _ui, c_<sup>_∗_</sup> ( _ui_ )), and _pj_ is determined by _ℓ_ 1 _, . . . , ℓj−_ 1. Hence, given _W_ (which determines Pool( _W_ ) and _N_ ) and the _t_ := _k_ 1 _−_ 1 labeled points ( _u_ 1 _, c_<sup>_∗_</sup> ( _u_ 1)) _, . . . ,_ ( _ut, c_<sup>_∗_</sup> ( _ut_ )), the reconstructor replays MWU (with horizon _n_ = _k_ 1 = _t_ + 1) to recompute _p_ 1 _, . . . , pk_ 1, and then _p_ ¯ and _h_ , without ever knowing _q_ or _X_ . (The last point _uk_ 1 is needed only in the analysis.) 

**Additional information for decoding.** How does _κ_ convey both an unordered set _W ⊆ X_ ( _|W | ≤ k_ 0) and the MWU sequence ( _u_ 1 _, c_<sup>_∗_</sup> ( _u_ 1)) _, . . . ,_ ( _ut, c_<sup>_∗_</sup> ( _ut_ )) (0 _≤ t < k_ 1) using a single unordered _set T ⊆_ set( _S_ ) := _{_ ( _x_ 1 _, y_ 1) _, . . . ,_ ( _xm, ym_ ) _}_ and few side-information bits? Let _κ_ output the (deduplicated) union 



<!-- Start of picture text -->
T := {︁( x, c ∗ ( x )) :  x ∈ W }︁ ∪ {︁( u 1 , c ∗ ( u 1)) , . . . ,  ( ut, c ∗ ( ut ))}︁ ⊆ set( S ) ,<br><!-- End of picture text -->

which has _|T | ≤ k_ := _k_ 0 + _k_ 1, and let both _κ_ and _ρ_ sort _T_ under the fixed order on _X × {_ 0 _,_ 1 _}_ as _z_ 1 _< z_ 2 _< · · · < z|T |_ . Because every element of _T_ that is _not_ one of the _t_ MWU points necessarily came from _W_ , _σ_ only needs to describe those _t_ MWU steps: for each _j_ = 1 _, . . . , t_ , write a fixed-width block of _B_ := _⌈_ log2 _k⌉_ + 1 bits storing the index _ij ∈{_ 1 _, . . . , |T |}_ where ( _uj, c_<sup>_∗_</sup> ( _uj_ )) = _zij_ together with one bit _βj_ := **1** [ _uj ∈ W_ ] _∈{_ 0 _,_ 1 _}_ indicating whether _uj_ also belongs to _W_ . This bitstring has total length _|σ|_ = _tB ≤ k_ 1( _⌈_ log2 _k⌉_ + 1) =: _b_ . Given ( _T, σ_ ), the reconstructor divides _|σ|_ by _B_ to read _t_ and the full MWU sequence ( _zi_ 1 _, . . . , zit_ ) (repeated indices _ij_ = _ij′_ preserve any repeated MWU queries while occupying just one slot in _T_ ), and recovers _W_ as the _x_ -coordinates of all unreferenced _zi_ ( _i ∈{/ i_ 1 _, . . . , it}_ ) together with those _zij_ having _βj_ = 1. 

**Reduction to constructing a small set** _W_ **.** Finally, to apply Lemma 2.2, we do not necessarily need to construct a distribution supported solely on Pool( _W_ ): if we find _any_ distribution _µ_ fin _∈_ ∆( _C_ ) and subset _W_ fin _⊆ X_ ( _|W_ fin _| ≤ k_ 0, with _k_ 0 _≥_ 1) satisfying 



<!-- Start of picture text -->
err x ( µ fin)  ≤ 1 ( ∀x ∈ X ) and µ fin(︁Pool( W fin))︁ ≥ 1 (2)<br>16 4 ,<br><!-- End of picture text -->

then conditioning _µ_ fin on Pool( _W_ fin) yields _q_ ( _c_ ) := _µ_ fin( _c_ ) _/µ_ fin(Pool( _W_ fin)) _∈_ ∆(Pool( _W_ fin)) with err _x_ ( _q_ ) _≤_ 4 err _x_ ( _µ_ fin) _≤_ 1 _/_ 4 for all _x ∈ X_ . Applying Lemma 2.2 and the decoding scheme above then immediately yields a sample compression scheme of size _k_ = _k_ 0 + _k_ 1 = _k_ 0 + _O_ ( _d_ log( _k_ 0 + 1)) examples and _b_ = _k_ 1( _⌈_ log2 _k⌉_ +1) = _O_ ( _d_ log( _k_ 0 +1) log( _k_ 0 + _d_ )) side-information bits. Consequently, the remainder of the paper (Sections 3–4) is devoted to constructing a terminating pair ( _W_ fin _, µ_ fin) satisfying (2) with _|W_ fin _| ≤ k_ 0 = _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ). 

## **3 Constructing a Small Set** _W_ **via Iterative Refinement** 

Suppose we have a subset _W ⊆ X_ and a low-error distribution _µ ∈_ ∆( _C_ ) (say err _x_ ( _µ_ ) _≤_ 1 _/_ 16 on all _x ∈ X_ ). Why can’t we satisfy (2) immediately by moving the entire mass _µ_ ( _Cτ_ ) of each cell 

11 

_Cτ_ induced by _W_ onto its representative min _≺_ ( _Cτ_ ) _∈_ Pool( _W_ )? Because concepts in _Cτ_ are only guaranteed to agree on _W_ and can behave arbitrarily on _X \ W_ : high-error concepts in _Cτ_ may precede the low-error ones under _≺_ , so moving the entire mass of _Cτ_ onto min _≺_ ( _Cτ_ ) could violate the pointwise error bound on _X_ . Whenever this stops us from placing enough mass on min _≺_ ( _Cτ_ ), we need to split _Cτ_ into finer subcells to separate those earlier high-error concepts from the low-error ones after them; the natural way to refine the cells is to add new points from _X_ to _W_ . 

Our plan is, therefore, to find a terminating pair ( _W_ fin _, µ_ fin) obeying (2) by iterating over rounds _r_ = 0 _,_ 1 _,_ 2 _, . . ._ , and maintaining a subset _Wr ⊆ X_ and a low-error distribution _µr ∈_ ∆( _C_ ). Fix a round limit _R_ = Θ( _d_ log _d_ ) (chosen concretely in the proof of Theorem 1.1 below) and error increment _δ_ := 1 _/Q_ with _Q_ := 16 _R_ , so that _Rδ_ = 1 _/_ 16. At round _r_ = 0, we initialize 



<!-- Start of picture text -->
W 0 :=  ∅ and µ 0 :=  1 c ∗ ,<br><!-- End of picture text -->

the point mass on the consistent concept _c_<sup>_∗_</sup> , which satisfies err _x_ ( _µ_ 0) = 0 on all _x ∈ X_ . In every non-terminating round _r_ , we update _µr_ to _µr_ +1 so as to shift mass inside the cells closer to their _≺_ -smallest representatives, at the cost of adding at most 2 _/δ_ points to _Wr_ and allowing at most _δ_ additional pointwise error on _X_ . Thus, entering any round _r < R_ , the pair ( _Wr, µr_ ) obeys the two invariants 



<!-- Start of picture text -->
|Wr| ≤ 2 r and err x ( µr )  ≤ rδ ( ∀x ∈ X )  .<br>δ<br><!-- End of picture text -->

Since we iterate for fewer than _R_ rounds, the pointwise error ( _r_ + 1) _δ ≤ Rδ_ = 1 _/_ 16 never exceeds our 1 _/_ 16 budget. 

**Tracking progress via cell entropy.** To guarantee termination in fewer than _R_ rounds, we track a potential function built from the cell masses. For any _W ⊆ X_ and _µ ∈_ ∆( _C_ ), let _w_ = ( _wτ_ ) _τ ∈C|W_ with _wτ_ := _µ_ ( _Cτ_ ) be the probability distribution that _µ_ induces over the cells of _W_ , and define its Shannon entropy 



<!-- Start of picture text -->
1<br>HW  ( µ ) := ∑︂ wτ  log2 ≤ log2  |C|W | ≤ d  log2( |W |  + 1) , (3)<br>wτ<br>τ ∈C|W  :  wτ > 0<br><!-- End of picture text -->

where the first inequality bounds the Shannon entropy of the discrete distribution _w_ by the logarithm of its support size, and the second follows from the Sauer–Shelah–Perles bound _|C|W | ≤_ ( _|W |_ + 1)<sup>_d_</sup> (Definition 2.1). 

At initialization, _W_ 0 = _∅_ induces only the single cell _C∅_ = _C_ of mass _w∅_ = 1, so _HW_ 0( _µ_ 0) = 0. We will show that in each round _r < R_ , either we terminate (after adding one final batch of points to _Wr_ whose size is controlled) with a pair ( _W_ fin _, µ_ fin) satisfying (2), or we obtain ( _Wr_ +1 _, µr_ +1) respecting our size and error invariants while increasing the potential _HWr_ ( _µr_ ) by an absolute constant ( _>_ 1 _/_ 128 bits). Because _|Wr| ≤_ 2 _r/δ_ grows at most linearly in _r_ , the upper bound _d_ log2( _|Wr|_ + 1) in (3) grows only logarithmically in _r_ whereas the entropy grows linearly in _r_ . This guarantees termination in _O_ ( _d_ log _d_ ) rounds. All remaining technical work is to establish this per-round invariant. 

Because _HW_ ( _µ_ ) depends on both _W_ and _µ_ , changing both at once would make it hard to track how _HW_ ( _µ_ ) evolves. In Section 4, we therefore describe a single-round update procedure that splits into two stages: first, we hold _Wr_ fixed and shift mass leftward within each cell while preserving the cell entropy (Sections 4.1 and 4.5); second, we hold the resulting distribution fixed and enlarge _Wr_ to either terminate via an _ε_ -net (Section 4.2) or gain more than 1 _/_ 128 bits of entropy via random draws (Section 4.3). The guarantee of this procedure is formalized in the following lemma. 

12 

**Lemma 3.1** (Single-Round Progress) **.** _Let θ ≥_ 0 _and δ >_ 0 _satisfy θ_ + _δ ≤_ 1 _/_ 16 _. Given any W ⊆ X and µ ∈_ ∆( _C_ ) _with_ err _x_ ( _µ_ ) _≤ θ for all x ∈ X, there exists W_<sup>_′_</sup> _⊆ X containing W and µ_<sup>_′_</sup> _∈_ ∆( _C_ ) _with_ err _x_ ( _µ_<sup>_′_</sup> ) _≤ θ_ + _δ for all x ∈ X such that at least one of the following holds:_ 



<!-- Start of picture text -->
(1) ( Termination ) |W ′ \ W |  =  O (︁ dδ log 1 δ )︁ and µ ′ (︁ Pool( W ′ ))︁ ≥ 4 1 .<br><!-- End of picture text -->



<!-- Start of picture text -->
(2) ( Entropy Gain ) |W ′ \ W | ≤⌈ 2 /δ⌉ and HW ′ ( µ ′ )  > HW  ( µ ) + 1281 .<br><!-- End of picture text -->

Combining Lemmas 2.2 and 3.1, we can now prove Theorem 1.1. 

_Proof of Theorem 1.1._ Let _L_ := _⌈_ log2( _d_ +2) _⌉≥_ 2, _R_ := 4096 _dL_ = 2<sup>12</sup> _dL_ , and _δ_ := 1 _/_ (16 _R_ ), so that _Rδ_ = 1 _/_ 16 and _⌈_ 2 _/δ⌉_ = 2 _/δ_ = 32 _R_ . Initialize _W_ 0 := _∅_ and _µ_ 0 := **1** _c_<sup>_∗_</sup> , which satisfy _HW_ 0( _µ_ 0) = 0 and err _x_ ( _µ_ 0) = 0 for all _x ∈ X_ . For _r_ = 0 _,_ 1 _, . . . , R −_ 1, we inductively maintain err _x_ ( _µr_ ) _≤ rδ_ for all _x ∈ X_ and apply Lemma 3.1 to ( _Wr, µr_ ) with _θ_ = _rδ_ , noting that _θ_ + _δ_ = ( _r_ + 1) _δ ≤ Rδ_ = 1 _/_ 16. If item (1) holds, we terminate and set ( _W_ fin _, µ_ fin) := ( _W_<sup>_′_</sup> _, µ_<sup>_′_</sup> ); otherwise item (2) holds, and we set ( _Wr_ +1 _, µr_ +1) := ( _W_<sup>_′_</sup> _, µ_<sup>_′_</sup> ) and proceed to round _r_ + 1. 

Suppose towards contradiction that item (2) of Lemma 3.1 (Entropy Gain) held in all _R_ rounds _r_ = 0 _, . . . , R −_ 1. By item (2) of Lemma 3.1, each round increases the entropy potential by _HWr_ +1( _µr_ +1) _− HWr_ ( _µr_ ) _>_ 1 _/_ 128; summing from _HW_ 0( _µ_ 0) = 0 over _R_ rounds gives 



<!-- Start of picture text -->
HWR ( µR )  > R<br>128 = 32  dL.<br><!-- End of picture text -->

Meanwhile, item (2) of Lemma 3.1 also ensures _|Wr_ +1 _| ≤|Wr|_ + _⌈_ 2 _/δ⌉_ = _|Wr|_ +32 _R_ , so starting from _|W_ 0 _|_ = 0 gives _|WR| ≤_ 32 _R_<sup>2</sup> = 2<sup>29</sup> _d_<sup>2</sup> _L_<sup>2</sup> . Since _d < d_ + 2 _≤_ 2<sup>_L_</sup> and _L <_ 2<sup>_L_</sup> (with _L ≥_ 2), we have _|WR|_ + 1 _<_ 2<sup>29+4</sup><sup>_L_</sup> _<_ 2<sup>32</sup><sup>_L_</sup> , and the entropy upper bound (3) implied by the Sauer–Shelah–Perles lemma yields 



<!-- Start of picture text -->
HWR ( µR )  ≤ d  log2( |WR|  + 1)  <  32  dL,<br><!-- End of picture text -->

contradicting _HWR_ ( _µR_ ) _>_ 32 _dL_ . 

Hence some round _r < R_ must satisfy item (1) of Lemma 3.1 (Terminate), after _r_ Entropy Gain rounds (so _|Wr| ≤_ 32 _rR <_ 32 _R_<sup>2</sup> ), producing a terminating pair ( _W_ fin _, µ_ fin) obeying (2) (since err _x_ ( _µ_ fin) _≤_ ( _r_ + 1) _δ ≤ Rδ_ = 1 _/_ 16) with 



<!-- Start of picture text -->
d 1<br>|W fin | ≤|Wr|  +  C 0 δ log2 δ ≤ ⌈︁32 R 2 + 16 C 0  dR  log2(16 R )⌉︁ =: k 0  ,<br><!-- End of picture text -->

where _C_ 0 _≥_ 1 is the universal constant implicit in item (1) of Lemma 3.1 (so _k_ 0 _≥_ 1 depends only on _d_ ). Conditioning _µ_ fin on Pool( _W_ fin) as in (2) and applying Lemma 2.2 adds _t < k_ 1 := 8 _d⌈_ log2( _k_ 0 + 1) _⌉_ examples. Since _R_ = Θ( _d_ log _d_ ) and _C_ 0 is an absolute constant, we obtain _k_ 0 = _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ), _k_ 1 = _O_ ( _d_ log _d_ ). Thus, the sample size is _k_ = _k_ 0 + _k_ 1 = _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ) and we need _b_ = _k_ 1( _⌈_ log2 _k⌉_ + 1) = _O_ ( _d_ log<sup>2</sup> _d_ ) side-information bits. 

## **4 The Single-Round Progress** 

Fix _W ⊆ X_ , _µ ∈_ ∆( _C_ ), _θ ≥_ 0, and _δ >_ 0 as in Lemma 3.1, and let _θ_<sup>_′_</sup> := _θ_ + _δ ≤_ 1 _/_ 16. For each realizable labeling _τ ∈C|W_ , let _wτ_ := _µ_ ( _Cτ_ ) be the mass of the cell _Cτ_ induced by _W_ , let _S_ := _{τ ∈C|W_ : _wτ >_ 0 _}_ index the active cells (so<sup>∑︁</sup> _τ ∈S_<sup>_wτ_= 1),anddefine</sup><sup>_C_act:= ⨆︁</sup> _τ ∈S_<sup>_Cτ_.Note</sup> that _S_ , _C_ act, and _X_ are all finite non-empty sets. For any error threshold _t ≥_ 0, define the feasible polytope 



<!-- Start of picture text -->
K ( t ) := {︁ ν ∈ ∆( C ) : ( ∀τ ∈S, ν ( Cτ ) =  wτ ) and ( ∀x ∈ X, err x ( ν )  ≤ t )}︁ .<br><!-- End of picture text -->

13 

Because any _ν ∈K_ ( _t_ ) satisfies _ν ≥_ 0 and<sup>∑︁</sup> _c∈C_ act<sup>_ν_(</sup><sup>_c_)=∑︁</sup> _τ ∈S_<sup>_wτ_=1=∑︁</sup> _c∈C_<sup>_ν_(</sup><sup>_c_),wehave</sup> _ν_ ( _c_ ) = 0 for all _c ∈C/_ act; thus every _ν ∈K_ ( _t_ ) is supported on _C_ act and induces the exact same cell masses _wτ_ as _µ_ , giving _HW_ ( _ν_ ) = _HW_ ( _µ_ ). For each _ν ∈K_ ( _t_ ) and _τ ∈S_ , write _ντ_ ( _c_ ) := _ν_ ( _c_ ) _/wτ_ for the conditional distribution of _ν_ on _Cτ_ . Viewed in [0 _,_ 1]<sup>_C_act</sup> , _K_ ( _θ_<sup>_′_</sup> ) is defined by finitely many closed linear constraints and contains _µ ∈K_ ( _θ_ ) _⊆K_ ( _θ_<sup>_′_</sup> ), so _K_ ( _θ_<sup>_′_</sup> ) is a non-empty and compact polytope. 

It is instructive to think about _r_ = 0; since _W_ 0 = _∅_ , there is only a _single_ cell _C∅_ = _C_ of mass _w∅_ = 1 (so _ν∅_ = _ν_ ), _µ_ = **1** _c_<sup>_∗_</sup> _∈K_ (0), and _K_ ( _δ_ ) is simply the set of all distributions on _C_ with pointwise error _≤ δ_ on _X_ . In a general round _r_ , the exact same calculation runs across all active cells _Cτ_ simultaneously, weighted by _wτ_ . We keep _W, µ, θ, θ_<sup>_′_</sup> _, wτ , S_ , and _K_ ( _t_ ) fixed throughout this section. Section 4.1 introduces the maximal lottery game over _K_ ( _θ_<sup>_′_</sup> ), states the resulting within-cell disagreement bound (Lemma 4.2), and uses it to partition the active cells into concentrated and spread cells; Sections 4.2 and 4.3 handle those two cases; Section 4.4 combines them to prove Lemma 3.1; and Section 4.5 proves Lemma 4.2 via linear programming duality. 

### **4.1 Maximal Lotteries** 

Choosing a redistribution _ν ∈K_ ( _θ_<sup>_′_</sup> ) that pushes mass leftward requires care: although mass moves separately within each cell _Cτ_ , the error constraint err _x_ ( _ν_ ) =<sup>∑︁</sup> _τ_ ∑︁ _c∈Cτ_<sup>_ν_(</sup><sup>_c_) err</sup><sup>_x_(</sup><sup>_c_)</sup><sup>_≤θ′_is</sup><sup>_global_,</sup> correlating all cells, so moving mass onto concepts that err at _x_ inside one cell uses up error budget at _x_ for all other cells. Natural greedy rules, such as pushing mass onto min _≺_ ( _Cτ_ ) cell by cell, lack a clear way to measure progress. 

Rather than scoring how far left a redistribution sits using some arbitrary numerical function of the positions under _≺_ , we compare two redistributions directly via the pairwise-comparison game of _maximal lotteries_ from probabilistic social choice [37, 22] (see also [21]). Given _ν, η ∈K_ ( _θ_<sup>_′_</sup> ), sample an active cell _τ ∼ w_ , draw _c_ 1 _∼ ντ_ and _c_ 2 _∼ ητ_ independently inside _Cτ_ , and declare the _≺_ -earlier of the two concepts the winner, breaking a tie _c_ 1 = _c_ 2 by a fair coin. Formally, for two concepts _c_ 1 _, c_ 2 in a common cell, let 



<!-- Start of picture text -->
K ( c 1 , c 2) :=  1 [ c 2 ≺ c 1] + 1 2 1 [ c 2 =  c 1]  ∈ {︁0 , 1 2 ,  1 }︁<br>c 1 loses to c 2,, and let M ( ν, η ) be the probability<br>M ( ν, η ) := ∑︂ wτ ∑︂ ντ ( c 1)  ητ ( c 2)  K ( c 1 , c 2)<br>τ ∈S c 1 ,c 2 ∈Cτ<br>1<br>=<br>∑︂ ∑︂ ν ( c 1)  η ( c 2)  K ( c 1 , c 2) ,<br>wτ<br>τ ∈S c 1 ,c 2 ∈Cτ<br><!-- End of picture text -->

denote the probability that _c_ 1 loses to _c_ 2,, and let _M_ ( _ν, η_ ) be the probability that _ν_ loses to _η_ : 

where the second equality uses _ντ_ ( _c_ ) = _ν_ ( _c_ ) _/wτ_ and _ητ_ ( _c_ ) = _η_ ( _c_ ) _/wτ_ on each active cell _Cτ_ (recalling that _wτ >_ 0 is fixed across _K_ ( _θ_<sup>_′_</sup> )). Moving mass to an earlier concept of the same cell never increases a player’s loss (if _c_<sup>_′_</sup> _≺ c_ , then _K_ ( _c_<sup>_′_</sup> _, c_ 2) _≤ K_ ( _c, c_ 2) for every _c_ 2). To find a redistribution that no feasible opponent beats head-to-head, we consider the constrained min–max problem 



<!-- Start of picture text -->
min max (4)<br>ν∈K ( θ ′ ) η∈K ( θ ′ ) M ( ν, η ) ,<br><!-- End of picture text -->

in which the _ν_ -player minimizes _M_ ( _ν, η_ ) over _K_ ( _θ_<sup>_′_</sup> ) and the _η_ -player maximizes it over the same polytope _K_ ( _θ_<sup>_′_</sup> ). Note that _M_ ( _ν, η_ ) is bilinear on _K_ ( _θ_<sup>_′_</sup> ) _× K_ ( _θ_<sup>_′_</sup> ), and since _≺_ is a strict total order, _K_ ( _c_ 1 _, c_ 2) + _K_ ( _c_ 2 _, c_ 1) = 1 for every _c_ 1 _, c_ 2 _∈ Cτ_ . Summing against _ν_ and _η_ gives the constant-sum identity 



<!-- Start of picture text -->
M ( ν, η ) +  M ( η, ν ) = ∑︂ wτ = 1 for all ν, η ∈K ( θ ′ ) , (5)<br>τ ∈S<br><!-- End of picture text -->

14 

and in particular _M_ ( _η, η_ ) =<sup><u>1</u></sup> 2<sup>forall</sup><sup>_η∈K_(</sup><sup>_θ′_).</sup> 

**Claim 4.1** (Existence of a Maximal Lottery) **.** _There exists µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ) _, called a_ maximal lottery _over K_ ( _θ_<sup>_′_</sup> ) _, such that_ ( _µ_<sup>_∗_</sup> _, µ_<sup>_∗_</sup> ) _is a symmetric saddle point of_ (4) _:_ 



<!-- Start of picture text -->
M ( µ ∗ , η ) ≤ 1 2 = M ( µ∗, µ∗ ) ≤ M ( ν, µ∗ ) for all ν, η ∈K ( θ ′ ) . (6)<br><!-- End of picture text -->

_Proof._ Since _M_ is bilinear and _K_ ( _θ_<sup>_′_</sup> ) is a non-empty compact convex polytope, von Neumann’s minimax theorem (Fact A.5(a)) provides a saddle point ( _ν,_ ˆ ˆ _η_ ) _∈K_ ( _θ_<sup>_′_</sup> ) _×K_ ( _θ_<sup>_′_</sup> ) of (4),<sup>3</sup> i.e., _M_ ( _ν, η_ ˆ ) _≤ M_ ( _ν,_ ˆ ˆ _η_ ) _≤ M_ ( _ν,_ ˆ _η_ ) for all _ν, η ∈K_ ( _θ_<sup>_′_</sup> ). Evaluating the left inequality at _η_ = _ν_ ˆ and the right inequality at _ν_ = _η_ ˆ traps the game value at<sup><u>1</u></sup> 2<sup>=</sup><sup>_M_(</sup><sup>_ν,_ˆˆ</sup><sup>_ν_)</sup><sup>_≤M_(</sup><sup>_ν,_ˆˆ</sup><sup>_η_)</sup><sup>_≤M_(</sup><sup>_η,_ˆˆ</sup><sup>_η_)=</sup><sup><u>1</u></sup> 2<sup>.Hence</sup> _µ_<sup>_∗_</sup> := _η_ ˆ _∈K_ ( _θ_<sup>_′_</sup> ) satisfies _M_ ( _ν, µ_<sup>_∗_</sup> ) _≥_<sup><u>1</u></sup> 2<sup>forall</sup><sup>_ν∈K_(</sup><sup>_θ′_),whichistherighthalfof(6),and(5)gives</sup> the left half: _M_ ( _µ_<sup>_∗_</sup> _, η_ ) = 1 _− M_ ( _η, µ_<sup>_∗_</sup> ) _≤_<sup><u>1</u></sup> 2<sup>forall</sup><sup>_η∈K_(</sup><sup>_θ′_).</sup> 

Fix a maximal lottery _µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ) given by Claim 4.1. By (5), the two halves of (6) are equivalent, so ( _µ_<sup>_∗_</sup> _, µ_<sup>_∗_</sup> ) being a saddle point is captured by the single optimality condition that _µ_<sup>_∗_</sup> is a best response to itself: 



<!-- Start of picture text -->
µ ∗ ∈ arg ν∈K min( θ ′ ) M ( ν, µ∗ ) . (7)<br><!-- End of picture text -->

For each active cell _τ ∈S_ and concept _c ∈ Cτ_ , define the _within-cell quantile_ of _c_ under _µ_<sup>_∗_</sup> as the probability that _c_ loses to a random draw from _µ_<sup>_∗_</sup> _τ_<sup>:</sup> 



<!-- Start of picture text -->
rτ ( c ) := ∑︂ µ ∗ τ ( c′ )  K ( c, c′ ) = µ∗ τ (︁ {c ′ ∈ Cτ :  c ′ ≺ c} )︁ + 2 1 µ τ ∗ ( c )  ∈ [0 ,  1] . (8)<br>c ′ ∈Cτ<br><!-- End of picture text -->

Note that for any distribution _µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ) and its within-cell quantiles (8), whenever _c_ 1 _, c_ 2 _∈ Cτ_ satisfy _c_ 1 _≺ c_ 2, every _c_<sup>_′_</sup> _⪯ c_ 1 strictly precedes _c_ 2, so _{c_<sup>_′_</sup> _∈ Cτ_ : _c_<sup>_′_</sup> _⪯ c_ 1 _} ⊆{c_<sup>_′_</sup> _∈ Cτ_ : _c_<sup>_′_</sup> _≺ c_ 2 _}_ and therefore 



<!-- Start of picture text -->
rτ ( c 1) ≤ µ ∗ τ (︁ {c ′ ∈ Cτ :  c ′ ⪯ c 1 } )︁ ≤ µ ∗ τ (︁ {c ′ ∈ Cτ :  c ′ ≺ c 2 } )︁ = rτ ( c 2)  − 1 2 µ τ ∗ ( c 2) . (9)<br><!-- End of picture text -->

Factoring _ν_ ( _c_ ) out of _M_ ( _ν, µ_<sup>_∗_</sup> ) expresses the objective in (7) as a linear functional of _ν_ with coefficients _rτ_ ( _c_ ): 



<!-- Start of picture text -->
M ( ν, µ ∗ ) = ∑︂ ∑︂ ν ( c ) ∑︂ µ ∗ τ ( c′ )  K ( c, c′ ) = ∑︂ ∑︂ ν ( c )  rτ ( c ) . (10)<br>τ ∈S c∈Cτ c ′ ∈Cτ τ ∈S c∈Cτ<br><!-- End of picture text -->

Shifting mass inside _Cτ_ from a positive-mass concept _c_ 2 to an earlier concept _c_ 1 _≺ c_ 2 preserves every cell mass _wτ_ while decreasing (10) by _rτ_ ( _c_ 2) _− rτ_ ( _c_ 1) _>_ 0 per unit of shifted mass, so _µ_<sup>_∗_</sup> can refrain from doing so only when blocked by tight error constraints err _x_ ( _µ_<sup>_∗_</sup> ) = _θ_<sup>_′_</sup> . Applying linear programming duality to (7) and exploiting the uniform _δ_ -slack of _µ ∈K_ ( _θ_ )<sup>4</sup> yields a single distribution _p_<sup>_∗_</sup> _∈_ ∆( _X_ ) satisfying the following disagreement lower bound. 

**Lemma 4.2** (Disagreement Bound for Maximal Lotteries) **.** _Let µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ) _be a maximal lottery (Claim 4.1), with within-cell quantiles_ ( _rτ_ ) _τ ∈S defined by_ (8) _. Then at least one of the following holds:_ 

> 3In the notation of Fact A.5: the variables are indexed by _C_ act; _K_ ( _θ′_ ) = _{ν ∈_ [0 _, ∞_ ) _C_ act : _Aν_ = _w, Eν ≤ θ′_ **1** _}_ with _Aτ,c_ := **1** [ _c ∈ Cτ_ ] and _Ex,c_ := err _x_ ( _c_ ); and _M_ ( _ν, η_ ) = _ν_<sup>_⊤_</sup> _Qη_ with _Qc_ 1 _,c_ 2 := _K_ ( _c_ 1 _, c_ 2) _/wτ_ if _c_ 1 _, c_ 2 lie in a common cell _Cτ_ and _Qc_ 1 _,c_ 2 := 0 otherwise. 

> 4Recall _µ_ is the distribution that the current round started with. 

15 

- (1) _µ_<sup>_∗_(︁</sup> Pool( _W_ ))︁ = 1 _; or_ 

- (2) _there exists a distribution p_<sup>_∗_</sup> _∈_ ∆( _X_ ) _such that, for every τ ∈S and every c_ 1 _, c_ 2 _∈ Cτ with c_ 1 _≺ c_ 2 _and µ_<sup>_∗_</sup> ( _c_ 2) _>_ 0 _,_ 



<!-- Start of picture text -->
dp ∗ ( c 1 , c 2) ≥ 2 δ (︁ rτ ( c 2)  − rτ ( c 1))︁ , (11)<br><!-- End of picture text -->

_where dp_<sup>_∗_</sup> ( _c_ 1 _, c_ 2) := Pr _x∼p_<sup>_∗_</sup> [ _c_ 1( _x_ ) _̸_ = _c_ 2( _x_ )] _. In particular, any c_ 1 _, c_ 2 _∈ Cτ with µ_<sup>_∗_</sup> ( _c_ 1) _>_ 0 _and µ_<sup>_∗_</sup> ( _c_ 2) _>_ 0 _satisfy dp_<sup>_∗_</sup> ( _c_ 1 _, c_ 2) _≥_ 2 _δ |rτ_ ( _c_ 1) _− rτ_ ( _c_ 2) _|._ 

We defer the proof of Lemma 4.2 to Section 4.5 and first show how it implies Lemma 3.1. Notice the useful asymmetry of (11): only the later concept _c_ 2 needs positive mass _µ_<sup>_∗_</sup> ( _c_ 2) _>_ 0, while the earlier concept _c_ 1 _≺ c_ 2 is allowed to carry zero mass, i.e., _µ_<sup>_∗_</sup> ( _c_ 1) = 0. 

**Concentrated cells and spread cells.** Assuming item (2) of Lemma 4.2 holds (otherwise item (1) already gives _µ_<sup>_∗_</sup> (Pool( _W_ )) = 1 and immediate termination), (11) turns positive quantile distance inside any active cell _Cτ_ into disagreement probability under _p_<sup>_∗_</sup> : whenever _c_ 1 _≺ c_ 2 in _Cτ_ satisfy _µ_<sup>_∗_</sup> ( _c_ 2) _>_ 0 and _rτ_ ( _c_ 2) _− rτ_ ( _c_ 1) _≥_<sup><u>1</u></sup> 4<sup>,theyobey</sup><sup>_dp∗_(</sup><sup>_c_1</sup><sup>_, c_2)</sup><sup>_≥_</sup> 2<sup>_<u>δ</u>_.Toseewheresuchquantile</sup> gaps arise, view _µ_<sup>_∗_</sup> _τ_<sup>aslayingouttheconceptsof</sup><sup>_Cτ_in</sup><sup>_≺_-orderalongtheunitinterval[0</sup><sup>_,_1],where</sup> each concept _c_ occupies a sub-interval of length _µ_<sup>_∗_</sup> _τ_<sup>(</sup><sup>_c_)whosemidpointis</sup><sup>_rτ_(</sup><sup>_c_).Thisgeometrysplits</sup> the active cells _S_ into two classes according to whether some single concept carries more than half of _µ_<sup>_∗_</sup> _τ_<sup>(Figure4):</sup> 



<!-- Start of picture text -->
S conc := τ ∈S : max τ ( c )  > 1 , S spread := τ ∈S : max τ ( c )  ≤ 1 .<br>{︂ c∈Cτ µ∗ 2 }︂ {︂ c∈Cτ µ∗ 2 }︂<br><!-- End of picture text -->

In a _concentrated_ cell _τ ∈S_ conc, a single concept _mτ_ occupies an interval of length _>_<sup><u>1</u></sup> 2<sup>;theatom</sup> at _mτ_ cannot itself be split by a refinement, but its own half-width places _rτ_ ( _mτ_ ) at distance _>_<sup><u>1</u></sup> 4 above _every_ earlier concept _b ≺ mτ_ , so the asymmetry of (11) gives _dp_<sup>_∗_</sup> ( _b, mτ_ ) _>_ 2<sup>_<u>δ</u>_forall</sup><sup>_b ≺mτ_</sup> simultaneously and a single ( _δ/_ 2)-net makes _mτ_ the representative of its refined cell. Conversely, in a _spread_ cell _τ ∈S_ spread, no single concept occupies more than half of [0 _,_ 1], so the mass must straddle both sides of the middle quantile band (<sup><u>3</u></sup> 8<sup>_,_</sup><sup><u>5</u></sup> 8<sup>),leavingmass</sup><sup>_>_</sup><sup><u>1</u></sup> 8<sup>on</sup><sup>_{rτ≤_</sup><sup><u>3</u></sup> 8<sup>_}_and</sup><sup>_>_</sup><sup><u>1</u></sup> 8<sup>on</sup><sup>_{rτ≥_</sup> 8<sup><u>5</u></sup><sup>_}_;</sup> every positive-mass pair across these two sides has quantile gap _≥_<sup><u>1</u></sup> 4<sup>,hence</sup><sup>_dp∗≥_</sup> 2<sup>_<u>δ</u>_,so</sup><sup>_⌈_2</sup><sup>_/δ⌉_</sup> random draws from _p_<sup>_∗_</sup> split those pairs and raise _HW_ ( _µ_<sup>_∗_</sup> ). Since<sup>∑︁</sup> _τ ∈S_ conc<sup>_wτ_+ ∑︁</sup> _τ ∈S_ spread<sup>_wτ_= 1,</sup> either<sup>∑︁</sup> _τ ∈S_ conc<sup>_wτ≥_</sup> 2<sup><u>1</u>(handledinSection4.2)or∑︁</sup> _τ ∈S_ spread<sup>_wτ>_</sup> 2<sup><u>1</u>(handledinSection4.3);we</sup> combine these cases to prove Lemma 3.1 in Section 4.4. 

### **4.2 Concentrated Cells: Termination via an** _ε_ **-Net** 

We first handle the case in which concentrated cells carry at least half the total cell weight. 

**Lemma 4.3** (Termination from Concentrated Cells) **.** _Let µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ) _and p_<sup>_∗_</sup> _∈_ ∆( _X_ ) _satisfy item_ (2) _of Lemma 4.2, with within-cell quantiles_ ( _rτ_ ) _τ ∈S as in_ (8) _(so_ (9) _and_ (11) _hold). Suppose_ ∑︁ _τ ∈S_ conc<sup>_wτ≥_</sup> 2<sup><u>1</u></sup><sup>_.Then,thereexistsZ⊆Xwith|Z|≤_25</sup><sup>_C_net</sup><sup>_<u>d</u>_</sup> _δ_<sup>log2</sup> <u>1</u> _δ_<sup>_(whereC_net</sup><sup>_≥_1</sup><sup>_isthe_</sup> _constant of Fact A.1) such that_ 



<!-- Start of picture text -->
µ ∗ (︁ Pool( W ∪ Z ))︁ > 1<br>4 .<br><!-- End of picture text -->

_Proof._ For each _τ ∈S_ conc, since<sup>∑︁</sup> _c∈Cτ_<sup>_µ_</sup> _τ_<sup>_∗_(</sup><sup>_c_)=1,thereisauniqueconcept</sup><sup>_mτ∈Cτ_satisfying</sup> _µ_<sup>_∗_</sup> _τ_<sup>(</sup><sup>_mτ_)</sup><sup>_>_</sup><sup><u>1</u></sup> 2<sup>(hence</sup><sup>_µ∗_(</sup><sup>_mτ_) =</sup><sup>_wτµ_</sup> _τ_<sup>_∗_(</sup><sup>_mτ_)</sup><sup>_>_</sup><sup><u>1</u></sup> 2<sup>_wτ>_0).Foreveryearlierconcept</sup><sup>_b ∈Cτ_with</sup><sup>_b ≺mτ_</sup> (if any exist; when _mτ_ = min _≺_ ( _Cτ_ ) there are none), combining (9) and (11) gives 



<!-- Start of picture text -->
dp ∗ ( b, mτ ) ≥ 2 δ (︁ rτ ( mτ )  − rτ ( b ))︁ ≥ δ µ ∗ τ ( mτ ) > δ<br>2 .<br><!-- End of picture text -->

16 

**(a) Concentrated cell** (︁ _µ_<sup>_∗_</sup> _τ_<sup>(</sup><sup>_mτ_)</sup><sup>_>_</sup><sup><u>1</u></sup> 2 )︁ **(b) Spread cell** (︁max _c µ_<sup>_∗_</sup> _τ_<sup>(</sup><sup>_c_)</sup><sup>_≤_</sup><sup><u>1</u></sup> 2 )︁ 



<!-- Start of picture text -->
dp∗ ( b, mτ )  > 2 δ dp∗ ( c 1 , c 2)  ≥ 2 δ<br>Lτ Rτ<br>b ≺ mτ mτ ( µ ∗ τ ( mτ )  > 1 2 )<br>µ ∗ τ ( L τ )  > 8 1 µ ∗ τ ( R τ )  > 8 1<br>( δ/ 2)-net Z separates all b ≺ mτ = ⇒ mτ ∈ Pool( W ∪ Z ) ⌈ 2 /δ⌉ draws from p ∗ split Lτ × Rτ pairs w.p. > 1 2<br><!-- End of picture text -->

Figure 4: The two types of active cells _Cτ_ under the disagreement bound (11). In (a), _rτ_ ( _mτ_ ) _−rτ_ ( _b_ ) _≥_ 21<sup>_µ_</sup> _τ_<sup>_∗_(</sup><sup>_mτ_)</sup><sup>_>_</sup><sup><u>1</u></sup> 4<sup>forces</sup><sup>_dp∗_(</sup><sup>_b, mτ_)</sup><sup>_>_</sup> 2<sup>_<u>δ</u>_for</sup><sup>_every_earlierconcept</sup><sup>_b≺mτ_.In(b),</sup><sup>_Lτ_=</sup><sup>_{rτ≤_</sup><sup><u>3</u></sup> 8<sup>_}_and</sup> _Rτ_ = _{rτ ≥_<sup><u>5</u></sup> 8<sup>_}_eachcarryconditionalmass</sup><sup>_>_</sup><sup><u>1</u></sup> 8<sup>andlieat</sup><sup>_dp∗_-distance</sup><sup>_≥_</sup> 2<sup>_<u>δ</u>_,so</sup><sup>_⌈_2</sup><sup>_/δ⌉_randomdraws</sup> from _p_<sup>_∗_</sup> split each fixed positive-mass pair with probability _>_<sup><u>1</u></sup> 2<sup>.</sup> 

To separate every _mτ_ from all such _b ≺ mτ_ simultaneously, define the symmetric difference class _C ⊕C_ := _{c_ 1 _⊕ c_ 2 : _c_ 1 _, c_ 2 _∈C}_ , where ( _c_ 1 _⊕ c_ 2)( _x_ ) := **1** [ _c_ 1( _x_ ) _̸_ = _c_ 2( _x_ )]. On any finite subset _A ⊆X_ of size _s ≥ d_ , Sauer’s lemma implies _|C|A| ≤_<sup>∑︁</sup><sup>_d_</sup> _i_ =0 (︁ _si_ )︁ _≤_ ( _es/d_ )<sup>_d_</sup> , so _|_ ( _C ⊕C_ ) _|A| ≤|C|A|_<sup>2</sup> _≤_ ( _es/d_ )<sup>2</sup><sup>_d_</sup> . Whenever _α_ := _s/d ≥_ 10, we have 2<sup>_α/_2</sup> _> eα_ (at _α_ = 10, 32 _>_ 10 _e_ , and the left side grows faster for _α ≥_ 10), hence ( _es/d_ )<sup>2</sup><sup>_d_</sup> _<_ 2<sup>_s_</sup> ; thus no subset of size _s ≥_ 10 _d_ is shattered, giving VC(︁( _C ⊕C_ ) _|X_ )︁ _≤_ VC( _C ⊕C_ ) _<_ 10 _d_ . Applying Fact A.1 (Appendix A) to _F_ = ( _C ⊕C_ ) _|X_ with _v_ = 10 _d_ , distribution _p_<sup>_∗_</sup> , and _ε_ = _δ/_ 2 _≤ θ_<sup>_′_</sup> _/_ 2 _≤_ 1 _/_ 32 produces a subset _Z ⊆ X_ of size 



<!-- Start of picture text -->
10 d 2 d 1 d 1<br>|Z| ≤ C net 1 + log2 ≤ 25 C net<br>δ/ 2 log2 δ = 20 C net δ (︂ δ )︂ δ log2 δ<br><!-- End of picture text -->

(using log2(1 _/δ_ ) _≥_ log2 16 = 4) such that _dp_<sup>_∗_</sup> ( _c_ 1 _, c_ 2) _≥ δ/_ 2 = _⇒ c_ 1 _|Z̸_ = _c_ 2 _|Z_ . 

Now take any _τ ∈S_ conc and any concept _c ∈C_ satisfying _c|W ∪Z_ = _mτ |W ∪Z_ . Restricting to _W_ shows _c|W_ = _mτ |W_ = _τ_ , so _c ∈ Cτ_ . Moreover, we cannot have _c ≺ mτ_ , because every _b ∈ Cτ_ with _b ≺ mτ_ satisfies _dp_<sup>_∗_</sup> ( _b, mτ_ ) _> δ/_ 2 and therefore _b|Z̸_ = _mτ |Z_ . Since _≺_ is a total order, _mτ ⪯ c_ holds for all _c_ in _mτ_ ’s refined cell, meaning _mτ_ = min _≺{c ∈C_ : _c|W ∪Z_ = _mτ |W ∪Z} ∈_ Pool( _W ∪ Z_ ) (including when _mτ_ = min _≺_ ( _Cτ_ )). Because the cells ( _Cτ_ ) _τ ∈S_ conc are pairwise disjoint, the concepts ( _mτ_ ) _τ ∈S_ conc are distinct elements of Pool( _W ∪ Z_ ), giving 



<!-- Start of picture text -->
1<br>µ ∗ (︁ Pool( W ∪ Z ))︁ ≥ ∑︂ µ ∗ ( mτ ) > ∑︂ 2 wτ ≥ 1 4 .<br>τ ∈S conc τ ∈S conc<br><!-- End of picture text -->

### **4.3 Spread Cells: Constant Entropy Gain via Random Draws** 

We first mention an elementary lower bound showing that refining _W_ to _W_<sup>_′_</sup> = _W ∪ S_ 0 increases the cell Shannon entropy of any fixed distribution _ν ∈K_ ( _θ_<sup>_′_</sup> ) by at least the within-cell non-collision probability. 

**Lemma 4.4** (Collision Lower Bound on Entropy Gain) **.** _For any subset S_ 0 _⊆ X, setting W_<sup>_′_</sup> := _W ∪ S_ 0 _, every distribution ν ∈K_ ( _θ_<sup>_′_</sup> ) _satisfies_ 



<!-- Start of picture text -->
HW ′ ( ν )  − HW  ( ν ) ≥ ∑︂ wτ ∑︂ ντ ( c 1)  ντ ( c 2)  1 [︁ c 1 |W ′̸ =  c 2 |W ′ ]︁ .<br>τ ∈S c 1 ,c 2 ∈Cτ<br><!-- End of picture text -->

_Proof._ Each active cell _Cτ_ ( _τ ∈S_ ) is partitioned into the finer cells _{Cτ ′_ : _τ_<sup>_′_</sup> _∈C|W ′, τ_<sup>_′_</sup> _|W_ = _τ }_ induced by _W_<sup>_′_</sup> . Let _qτ,τ ′_ := _ντ_ ( _Cτ ′_ ) =<sup>∑︁</sup> _c∈Cτ ′_<sup>_ντ_(</sup><sup>_c_)betheconditionalshareof</sup><sup>_Cτ_’smassfalling</sup> 

17 

into _Cτ ′_ , so _ν_ ( _Cτ ′_ ) = _wτ qτ,τ ′_ and<sup>∑︁</sup> _τ_<sup>_′ qτ,τ ′_=1.Expandinglog</sup> 2 _wτ q_ <u>1</u> _τ,τ ′_<sup>=log2</sup> _w_ <u>1</u> _τ_<sup>+ log2</sup> _qτ,τ_ <u>1</u> _′_<sup>in</sup> _HW ′_ ( _ν_ ), and using log2(1 _/q_ ) = ln 21<sup>ln(1</sup><sup>_/q_)</sup><sup>_≥_ln(1</sup><sup>_/q_)</sup><sup>_≥_1</sup><sup>_−q_forall</sup><sup>_q∈_(0</sup><sup>_,_1],gives</sup> 



<!-- Start of picture text -->
1 1 1<br>−<br>HW ′ ( ν )  − HW  ( ν ) = τ ∑︂ ∈S τ ′ :  q ∑︂ τ,τ ′ > 0 wτ qτ,τ ′ (︂log2 wτ + log2 qτ,τ ′ )︂ τ ∑︂ ∈S wτ  log2 wτ<br>1<br>= ∑︂ wτ ∑︂ qτ,τ ′  log2 ∑︂ wτ (︂1  − ∑︂ qτ,τ 2 ′ )︂<br>τ ∈S τ ′ :  qτ,τ ′ > 0 qτ,τ ′ ≥ τ ∈S τ ′<br>= ∑︂ wτ ∑︂ ντ ( c 1)  ντ ( c 2)  1 [︁ c 1 |W ′̸ =  c 2 |W ′ ]︁ ,<br>τ ∈S c 1 ,c 2 ∈Cτ<br><!-- End of picture text -->

since<sup>∑︁</sup> _τ_<sup>_′ q_</sup> _τ,τ_<sup>2</sup><sup>_′_=∑︁</sup> _τ_<sup>_′_</sup> (︁∑︁ _c∈Cτ ′_<sup>_ντ_(</sup><sup>_c_)</sup> )︁2 = ∑︁ _c_ 1 _,c_ 2 _∈Cτ_<sup>_ντ_(</sup><sup>_c_1)</sup><sup>_ντ_(</sup><sup>_c_2)</sup><sup>**1**[</sup><sup>_c_1</sup><sup>_|W ′_=</sup><sup>_c_2</sup><sup>_|W ′_]andtheproduct</sup> weights _ντ_ ( _c_ 1) _ντ_ ( _c_ 2) sum to 1 over _Cτ × Cτ_ . 

We now use the previous fact to prove the per-round entropy gaini from spread cells. 

**Lemma 4.5** (Entropy Gain from Spread Cells) **.** _Let µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ) _and p_<sup>_∗_</sup> _∈_ ∆( _X_ ) _satisfy item_ (2) _of Lemma 4.2, with within-cell quantiles_ ( _rτ_ ) _τ ∈S as in_ (8) _(so_ (9) _and_ (11) _hold). Suppose_ ∑︁ _τ ∈S_ spread<sup>_wτ>_</sup> 2<sup><u>1</u></sup><sup>_.Then,thereexistsS∗⊆Xwith|S∗| ≤⌈_2</sup><sup>_/δ⌉suchthat_</sup> 



<!-- Start of picture text -->
1<br>HW ∪S∗ ( µ ∗ )  − HW  ( µ ∗ ) ><br>128 .<br><!-- End of picture text -->

_Proof._ Fix any spread cell _τ ∈S_ spread (so _µτ_<sup>_∗_(</sup><sup>_c_)</sup><sup>_≤_</sup><sup><u>1</u></sup> 2<sup>forall</sup><sup>_c∈Cτ_),anddefineitsleftandright</sup> quantile blocks 



<!-- Start of picture text -->
Lτ := {︂ c ∈ Cτ :  rτ ( c )  ≤ 3 8 }︂ and Rτ := {︂ c ∈ Cτ :  rτ ( c )  ≥ 5 8 }︂ .<br>Clearly Lτ ∩ Rτ =  ∅ . Let us verify that µ ∗ τ ( Lτ )  > 1 8 and µ τ ∗ ( Rτ )  > 8 1 :<br><!-- End of picture text -->

- Let _c_ max := max _≺_ ( _Cτ_ ); then _rτ_ ( _c_ max) = (1 _− µ_<sup>_∗_</sup> _τ_<sup>(</sup><sup>_c_max)) +</sup><sup><u>1</u></sup> 2<sup>_µ_</sup> _τ_<sup>_∗_(</sup><sup>_c_max) = 1</sup><sup>_−_</sup><sup><u>1</u></sup> 2<sup>_µ_</sup> _τ_<sup>_∗_(</sup><sup>_c_max)</sup><sup>_≥_</sup><sup><u>3</u></sup> 4<sup>_>_</sup> 8<sup><u>3</u>,</sup> so _Cτ \ Lτ_ is non-empty. Let _c_<sup>_−_</sup> := min _≺_ ( _Cτ \ Lτ_ ). Every _c ∈ Cτ_ with _c ≺ c_<sup>_−_</sup> lies in _Lτ_ by _≺_ -minimality of _c_<sup>_−_</sup> , while every _c ∈ Cτ_ with _c_<sup>_−_</sup> _⪯ c_ obeys _rτ_ ( _c_ ) _≥ rτ_ ( _c_<sup>_−_</sup> ) _>_<sup><u>3</u></sup> 8<sup>by(9);hence</sup> _Lτ_ = _{c ∈ Cτ_ : _c ≺ c_<sup>_−_</sup> _}_ . Using _µ_<sup>_∗_</sup> _τ_<sup>(</sup><sup>_c−_)</sup><sup>_≤_</sup><sup><u>1</u></sup> 2<sup>thengives</sup> 



<!-- Start of picture text -->
3<br>τ ( Lτ ) + 1 τ ( c− )  ≤ µ∗ τ ( Lτ ) + 1 = ⇒ µ ∗ τ ( Lτ )  > 1<br>8 < rτ ( c− ) =  µ∗ 2 µ∗ 4 8 .<br><!-- End of picture text -->

- Symmetrically, let _c_ min := min _≺_ ( _Cτ_ ); then _rτ_ ( _c_ min) =<sup><u>1</u></sup> 2<sup>_µ_</sup> _τ_<sup>_∗_(</sup><sup>_c_min)</sup><sup>_≤_</sup><sup><u>1</u></sup> 4<sup>_<_</sup><sup><u>5</u></sup> 8<sup>,so</sup><sup>_Cτ\ Rτ_isnon-</sup> empty. Let _c_<sup>+</sup> := max _≺_ ( _Cτ \ Rτ_ ); by _≺_ -maximality of _c_<sup>+</sup> and monotonicity (9), we have _Rτ_ = _{c ∈ Cτ_ : _c_<sup>+</sup> _≺ c}_ , so _{c ∈ Cτ_ : _c ≺ c_<sup>+</sup> _}_ has conditional mass 1 _− µ_<sup>_∗_</sup> _τ_<sup>(</sup><sup>_Rτ_)</sup><sup>_−µ∗_</sup> _τ_<sup>(</sup><sup>_c_+).Using</sup> _µ_<sup>_∗_</sup> _τ_<sup>(</sup><sup>_c_+)</sup><sup>_≤_</sup><sup><u>1</u></sup> 2<sup>gives</sup> 



<!-- Start of picture text -->
5<br>τ ( Rτ )  − 1 τ ( c +)  ≥ 3 τ ( Rτ ) = ⇒ µ ∗ τ ( Rτ )  > 1<br>8 > rτ ( c +) = 1  − µ∗ 2 µ∗ 4 − µ∗ 8 .<br>Moreover, for any  c 1 ∈ Lτ and  c 2 ∈ Rτ with  µ ∗ ( c 1) , µ ∗ ( c 2)  >  0, we have  |rτ ( c 1) − rτ ( c 2) | ≥ 5 8 − 3 8 = 4 1 ,<br>so (11) yields dp ∗ ( c 1 , c 2)  ≥ 2 δ (and identically when c 1 ∈ Rτ , c 2 ∈ Lτ ).<br>Finally, we apply the probabilistic method to show that some subset of size ≤⌈ 2 /δ⌉ makes the<br>i . i . d .<br>lower bound of Lemma 4.4 exceed 1 / 128. Set ℓ :=  ⌈ 2 /δ⌉ , draw ℓ points z 1 , . . . , zℓ ∼ p ∗ , and form<br><!-- End of picture text -->

18 

the random subset _S_ new := _{z_ 1 _, . . . , zℓ} ⊆ X_ (note _|S_ new _| ≤ ℓ_ for every outcome). For any _fixed_ pair _c_ 1 _, c_ 2 _∈ Cτ_ with _dp_<sup>_∗_</sup> ( _c_ 1 _, c_ 2) _≥_ 2<sup>_<u>δ</u>_,wehave</sup><sup>_c_1</sup><sup>_|W∪S_new=</sup><sup>_c_2</sup><sup>_|W∪S_newonlywhenall</sup><sup>_ℓ_drawsmiss</sup> _{x ∈ X_ : _c_ 1( _x_ ) _̸_ = _c_ 2( _x_ ) _}_ ; using 1 _− u ≤ e_<sup>_−u_</sup> and _ℓ ≥_ 2 _/δ_ gives 

_S_ Prnew[︁ _c_ 1 _|W ∪S_ new _̸_ = _c_ 2 _|W ∪S_ new ]︁ _≥_ 1 _−_ (︁1 _− dp_<sup>_∗_</sup> ( _c_ 1 _, c_ 2))︁ _ℓ ≥_ 1 _−_ (1 _− δ/_ 2) _ℓ ≥_ 1 _− e−ℓδ/_ 2 _≥_ 1 _− e−_ 1 _>_ 12<sup>_._</sup> 

Applying Lemma 4.4 to _ν_ = _µ_<sup>_∗_</sup> and _S_ 0 = _S_ new and taking expectations over _S_ new via linearity of expectation over the finite sum gives 



<!-- Start of picture text -->
E S new [︁ HW ∪S new ( µ ∗ )  − HW  ( µ ∗ )]︁ ≥ ∑︂ wτ ∑︂ µ ∗ τ ( c 1)  µ τ ∗ ( c 2) Pr [︁ c 1 |W ∪S new ̸ =  c 2 |W ∪S new ]︁<br>S new<br>τ ∈S c 1 ,c 2 ∈Cτ<br>≥ ∑︂ wτ ∑︂ µ ∗ τ ( c 1)  µ τ ∗ ( c 2)  · 1 2<br>τ ∈S spread ( c 1 ,c 2) ∈ ( Lτ ×Rτ ) ⊔ ( Rτ ×Lτ )<br>1<br>=<br>∑︂ wτ ·  2  µ ∗ τ ( Lτ )  µ∗ τ ( Rτ )  · 1 2 > 1 2 · 1 8 · 1 8 = 128 ,<br>τ ∈S spread<br><!-- End of picture text -->

where the second inequality drops non-negative terms outside _S_ spread and outside ( _Lτ ×Rτ_ ) _⊔_ ( _Rτ ×Lτ_ ) (whenever _µ_<sup>_∗_</sup> _τ_<sup>(</sup><sup>_c_1)</sup><sup>_µ∗_</sup> _τ_<sup>(</sup><sup>_c_2)</sup><sup>_>_0 on those blocks,we verified</sup><sup>_dp∗_(</sup><sup>_c_1</sup><sup>_, c_2)</sup><sup>_≥δ/_2 and hence split probability</sup> _>_ 1 _/_ 2). Because the expectation strictly exceeds 1 _/_ 128, there exists a deterministic outcome _S_<sup>_∗_</sup> _⊆ X_ in the support of _S_ new (so _|S_<sup>_∗_</sup> _| ≤ ℓ_ = _⌈_ 2 _/δ⌉_ ) whose realized entropy satisfies _HW ∪S∗_ ( _µ_<sup>_∗_</sup> ) _− HW_ ( _µ_<sup>_∗_</sup> ) _>_ 1 _/_ 128. 

### **4.4 Proof of Lemma 3.1** 

Combining Claim 4.1 and Lemmas 4.2, 4.3, and 4.5 now proves Lemma 3.1. 

_Proof of Lemma 3.1._ Let _µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ) be a maximal lottery given by Claim 4.1, with within-cell quantiles ( _rτ_ ) _τ ∈S_ as in (8). In every case below we set _µ_<sup>_′_</sup> := _µ_<sup>_∗_</sup> , which satisfies err _x_ ( _µ_<sup>_′_</sup> ) _≤ θ_<sup>_′_</sup> = _θ_ + _δ_ for all _x ∈ X_ and _HW_ ( _µ_<sup>_′_</sup> ) = _HW_ ( _µ_ ) because _µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ). 

If item (1) of Lemma 4.2 holds, then _µ_<sup>_∗_</sup> (Pool( _W_ )) = 1 _≥_<sup><u>1</u></sup> 4<sup>,sosetting</sup><sup>_W ′_:=</sup><sup>_W_immediately</sup> gives item (1) ( **Termination** ) with _|W_<sup>_′_</sup> _\ W |_ = 0. 

Otherwise, item (2) of Lemma 4.2 provides a distribution _p_<sup>_∗_</sup> _∈_ ∆( _X_ ) satisfying (11). Since ∑︁ _τ ∈S_ conc<sup>_wτ_+ ∑︁</sup> _τ ∈S_ spread<sup>_wτ_= 1,oneoftwocasesholds:</sup> 



<!-- Start of picture text -->
• Concentrated cells dominate ( ∑︁ τ ∈S conc wτ ≥ 2 1 ). Lemma 4.3 yields Z ⊆ X with<br><!-- End of picture text -->



<!-- Start of picture text -->
d 1<br>|Z| ≤ 25 C net and µ ∗ (︁ Pool( W ∪ Z ))︁ > 1<br>δ log2 δ = O (︂ dδ log 1 δ )︂ 4 ,<br><!-- End of picture text -->

where the asymptotic bound uses _δ ≤ θ_<sup>_′_</sup> _≤_ 1 _/_ 16. Setting _W_<sup>_′_</sup> := _W ∪ Z_ gives item (1) ( **Termination** ), since _|W_<sup>_′_</sup> _\ W | ≤|Z|_ . 

• _Spread cells dominate (_<sup>∑︁</sup> _τ ∈S_ spread<sup>_wτ>_</sup><sup><u>1</u></sup> 2<sup>_)._Lemma4.5yields</sup><sup>_S∗⊆X_with</sup><sup>_|S∗| ≤⌈_2</sup><sup>_/δ⌉_and</sup> 



<!-- Start of picture text -->
1 1<br>HW ∪S∗ ( µ ∗ ) > HW  ( µ ∗ ) + 128 = HW  ( µ ) + 128 .<br><!-- End of picture text -->

Setting _W_<sup>_′_</sup> := _W ∪ S_<sup>_∗_</sup> gives item (2) ( **Entropy Gain** ), since _|W_<sup>_′_</sup> _\ W | ≤|S_<sup>_∗_</sup> _| ≤⌈_ 2 _/δ⌉_ . 

19 

### **4.5 Proof of Lemma 4.2 via LP Duality** 

Let _µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ) be a maximal lottery (Claim 4.1) with within-cell quantiles ( _rτ_ ) _τ ∈S_ as defined in (8). By (7) and (10), _µ_<sup>_∗_</sup> minimizes the linear functional _ν ↦→ M_ ( _ν, µ_<sup>_∗_</sup> ) =<sup>∑︁</sup> _τ ∈S_ ∑︁ _c∈Cτ_<sup>_ν_(</sup><sup>_c_)</sup><sup>_rτ_(</sup><sup>_c_)over</sup> _K_ ( _θ_<sup>_′_</sup> ), attaining minimum value _M_ ( _µ_<sup>_∗_</sup> _, µ_<sup>_∗_</sup> ) =<sup><u>1</u></sup> 2<sup>.Applyinglinearprogrammingdualityto(7),the</sup> next claim extracts non-negative dual multipliers _λx ≥_ 0 with _ℓ_ 1-norm Λ :=<sup>∑︁</sup> _x∈X_<sup>_λx≤_</sup> 2<sup><u>1</u></sup> _δ_<sup>;wethen</sup> normalize ( _λx_ ) _x∈X_ into _p_<sup>_∗_</sup> when Λ _>_ 0 (or conclude _µ_<sup>_∗_</sup> (Pool( _W_ )) = 1 when Λ = 0). 

**Claim 4.6** (Bounded Dual Multipliers) **.** _Let µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ) _be a maximal lottery (Claim 4.1) with within-cell quantiles_ ( _rτ_ ) _τ ∈S as in_ (8) _. There exist non-negative dual multipliers λx ≥_ 0 _(x ∈ X) satisfying_ 



<!-- Start of picture text -->
Λ := λx ≤ 1<br>∑︂ 2 δ<br>x∈X<br><!-- End of picture text -->

_such that, for every active cell τ ∈S and every c_ 1 _, c_ 2 _∈ Cτ with µ_<sup>_∗_</sup> ( _c_ 2) _>_ 0 _,_ 



<!-- Start of picture text -->
∑︂ λx (︁err x ( c 1)  − err x ( c 2))︁ ≥ rτ ( c 2)  − rτ ( c 1) . (12)<br>x∈X<br><!-- End of picture text -->

_Proof. Step 1: Dual multipliers via LP duality (normal cone)._ View _K_ ( _θ_<sup>_′_</sup> ) as a polytope in R<sup>_C_act</sup> , and let _r_ := ( _rτ_ ( _c_ )) _c∈C_ act be the gradient of the linear function _ν ↦→ M_ ( _ν, µ_<sup>_∗_</sup> ). Then (7) shows that _⟨r, ν − µ_<sup>_∗_</sup> _⟩≥_ 0 for every _ν ∈K_ ( _θ_<sup>_′_</sup> ); in other words, the negative gradient lies in the normal cone of _K_ ( _θ_<sup>_′_</sup> ) at _µ_<sup>_∗_</sup> : 



<!-- Start of picture text -->
−r ∈ N ( µ ∗ ) := {︁ v ∈ R C act :  ⟨v, ν − µ ∗ ⟩≤ 0 for all ν ∈K ( θ ′ )}︁ . (13)<br><!-- End of picture text -->

The polytope _K_ ( _θ_<sup>_′_</sup> ) is cut out by three families of linear constraints, and the normal cone of a polytope at one of its points is generated by the outward normals of the constraints that hold with equality at that point (Fact A.5(b)). At _µ_<sup>_∗_</sup> these are: 

- every cell-mass equation<sup>∑︁</sup> _c∈Cτ_<sup>_ν_(</sup><sup>_c_) =</sup><sup>_wτ_(</sup><sup>_τ∈S_);itsnormalistheindicatorvector</sup><sup>**1**</sup><sup>_C_</sup> _τ_<sup>ofthe</sup> cell, and since it is an equation it may enter with a coefficient of either sign; 

- the error constraint<sup>∑︁</sup> _c∈C_ act<sup>err</sup><sup>_x_(</sup><sup>_c_)</sup><sup>_ν_(</sup><sup>_c_)</sup><sup>_≤θ′_at each tight point, i.e., each</sup><sup>_x ∈X_with err</sup><sup>_x_(</sup><sup>_µ∗_) =</sup> _θ_<sup>_′_</sup> ; its outward normal is the vector err _x_ := (err _x_ ( _c_ )) _c∈C_ act; 

- the sign constraint _ν_ ( _c_ ) _≥_ 0 of each concept with _µ_<sup>_∗_</sup> ( _c_ ) = 0; its outward normal is _−ec_ , the negative of the _c_ -th coordinate vector. 

Hence 



<!-- Start of picture text -->
−<br>N ( µ ∗ ) = ∑︂ aτ 1 Cτ + ∑︂ λx err x − ∑︂ sc ec : aτ ∈ R , λx ≥ 0 , sc ≥ 0 ,<br>{︃ }︃<br>τ ∈S x : err x ( µ ∗ )= θ ′ c :  µ ∗ ( c )=0<br><!-- End of picture text -->

and (13) shows that _−r_ can be written in this form. Let _λx_ := 0 at the points that are not tight and _sc_ := 0 at the concepts with _µ_<sup>_∗_</sup> ( _c_ ) _>_ 0, and compare the coordinates of a concept _c ∈ Cτ_ on the two sides: 



<!-- Start of picture text -->
−rτ ( c ) = −aτ + ∑︂ λx err x ( c )  − sc.<br>x∈X<br><!-- End of picture text -->

Since _sc ≥_ 0, with _sc_ = 0 whenever _µ_<sup>_∗_</sup> ( _c_ ) _>_ 0, this is equivalent to 



<!-- Start of picture text -->
rτ ( c ) + ∑︂ λx err x ( c )  ≥ aτ ( ∀τ ∈S, ∀c ∈ Cτ ) , with equality whenever µ ∗ ( c )  >  0 , (14)<br>x∈X<br><!-- End of picture text -->

20 

where _λx ≥_ 0 for all _x ∈ X_ and _λx >_ 0 only if err _x_ ( _µ_<sup>_∗_</sup> ) = _θ_<sup>_′_</sup> . In the language of linear programming, _aτ_ , _λx_ , and _sc_ are the multipliers of the three families of constraints, and the fact that only the constraints active at _µ_<sup>_∗_</sup> contribute is complementary slackness. If _c_ 1 _, c_ 2 _∈ Cτ_ and _µ_<sup>_∗_</sup> ( _c_ 2) _>_ 0, then subtracting the equality for _c_ 2 from the inequality for _c_ 1 in (14) cancels _aτ_ and yields (12). Viewing ∑︁ _x∈X_<sup>_λx_err</sup><sup>_x_(</sup><sup>_c_)astheLagrangianpenaltyforerrorsatthetightpoints,(14)showsthatinsideeach</sup> cell _Cτ_ every concept has penalized quantile at least _aτ_ and _µ_<sup>_∗_</sup> places mass only on minimizers, while (12) shows that any quantile advantage _rτ_ ( _c_ 2) _− rτ_ ( _c_ 1) of _c_ 1 over a positive-mass concept _c_ 2 is offset by higher _λ_ -weighted error. 

_Step 2: Slater bound on_ Λ _._ Before normalizing ( _λx_ ) _x∈X_ into a distribution on _X_ , we upper-bound Λ :=<sup>∑︁</sup> _x∈X_<sup>_λx_sothatdividing(12)byΛpreservesaquantitativelowerbound.Multiply(14)by</sup> _ν_ ( _c_ ) _≥_ 0 and sum over _c ∈C_ act: since _ν_ ( _Cτ_ ) = _wτ_ and<sup>∑︁</sup> _τ ∈S_ ∑︁ _c∈Cτ_<sup>_ν_(</sup><sup>_c_)</sup><sup>_rτ_(</sup><sup>_c_)=</sup><sup>_M_(</sup><sup>_ν, µ∗_),every</sup> _ν ∈K_ ( _θ_<sup>_′_</sup> ) satisfies _M_ ( _ν, µ_<sup>_∗_</sup> ) +<sup>∑︁</sup> _x∈X_<sup>_λx_err</sup><sup>_x_(</sup><sup>_ν_)</sup><sup>_≥_∑︁</sup> _τ ∈S_<sup>_wτaτ_,withequalityat</sup><sup>_ν_=</sup><sup>_µ∗_.Subtracting</sup> _θ_<sup>_′_</sup> Λ from both sides, and noting that<sup>∑︁</sup> _x∈X_<sup>_λx_</sup> (︁err _x_ ( _µ_<sup>_∗_</sup> ) _− θ_<sup>_′_)︁</sup> = 0 because _λx >_ 0 only when err _x_ ( _µ_<sup>_∗_</sup> ) = _θ_<sup>_′_</sup> , we obtain the Lagrangian inequality 



<!-- Start of picture text -->
M ( ν, µ ∗ ) + ∑︂ λx (︁err x ( ν )  − θ ′ )︁ ≥ M ( µ ∗ , µ ∗ ) = 1 2 for every ν ∈K ( θ ′ ) . (15)<br>x∈X<br>(15)15)) at the incoming distribution µ ∈K ( θ ) ⊆K ( θ ′ ), which satisfies the stricter error<br>( µ )  ≤ θ =  θ ′ − δ at every x ∈ ∈ X (and using λxx ≥ 0 and M ( µ, µ ∗ )  ≤ 1), gives<br>1<br>and hence Λ ≤ 1<br>2 ≤ M ( µ, µ∗ )  − Λ δ ≤ 1  − Λ δ, 2 δ ,<br><!-- End of picture text -->

Evaluating (15)15)) at the incoming distribution _µ ∈K_ ( _θ_ ) _⊆K_ ( _θ_<sup>_′_</sup> ), which satisfies the stricter error bound err _x_ ( _µ_ ) _≤ θ_ = _θ_<sup>_′_</sup> _− δ_ at every _x ∈ ∈ X_ (and using _λxx ≥_ 0 and _M_ ( _µ, µ_<sup>_∗_</sup> ) _≤_ 1), gives 

which is the classical Slater bound on the dual multipliers noted in Section 1.2. 

**Example.** To see the game and its optimality condition at work, take a single cell (as in round _r_ = 0) that consists of just two concepts _b ≺ c_<sup>_∗_</sup> , where _b_ errs at a single sample point _x_ 0 _∈ X_ and _c_<sup>_∗_</sup> errs nowhere. A feasible _ν_ is determined by _ν_ ( _b_ ) _∈_ [0 _, θ_<sup>_′_</sup> ], and evaluating the definition gives _M_ ( _ν, η_ ) =<sup><u>1</u></sup> 2<sup>+</sup><sup><u>1</u></sup> 2 (︁ _η_ ( _b_ ) _− ν_ ( _b_ ))︁: each player simply wants as much mass on the earlier concept _b_ as the error constraint at _x_ 0 permits. The symmetric saddle point is therefore _µ_<sup>_∗_</sup> ( _b_ ) = _θ_<sup>_′_</sup> and _µ_<sup>_∗_</sup> ( _c_<sup>_∗_</sup> ) = 1 _−θ_<sup>_′_</sup> , with quantiles _r_ ( _b_ ) =<sup>_<u>θ</u>_</sup> 2<sup>_′_and</sup><sup>_r_(</sup><sup>_c∗_) =</sup><sup><u>1+</u></sup> 2<sup>_<u>θ′</u>_.Both concepts carry mass, so the optimality condition (14)</sup> from Step 1 of the proof of Claim 4.6 holds with equality at both,<sup>_<u>θ</u>_</sup> 2<sup>_′_+</sup><sup>_λx_0=</sup><sup>_a_=</sup><sup><u>1+</u></sup> 2<sup>_<u>θ′</u>_</sup> (where _a_ is the single-cell multiplier), while _λx_ = 0 at every other point because only _x_ 0 is tight. Hence _λx_ 0 =<sup><u>1</u></sup> 2<sup>=</sup><sup>_r_(</sup><sup>_c∗_)</sup><sup>_−r_(</sup><sup>_b_):themultiplier</sup><sup>_λx_0at</sup><sup>_x_0offsetsthequantileadvantageof</sup><sup>_b_over</sup><sup>_c∗_,whichis</sup> why _µ_<sup>_∗_</sup> keeps mass on both concepts. 

Claim 4.6 now yields Lemma 4.2. 

_Proof of Lemma 4.2._ Let ( _λx_ ) _x∈X_ and Λ :=<sup>∑︁</sup> _x∈X_<sup>_λx∈_[0</sup><sup>_,_</sup> 2<sup><u>1</u></sup> _δ_<sup>]bethedualmultipliersgivenby</sup> Claim 4.6 for the maximal lottery _µ_<sup>_∗_</sup> _∈K_ ( _θ_<sup>_′_</sup> ). _Degenerate case_ Λ = 0 _._ If Λ = 0, then _λx_ = 0 for all _x ∈ X_ (since _λx ≥_ 0). Fix any active cell _τ ∈S_ and let _c_ 1 := min _≺_ ( _Cτ_ ) _∈_ Pool( _W_ ). For every _c_ 2 _∈ Cτ_ with _µ_<sup>_∗_</sup> ( _c_ 2) _>_ 0, (12) gives _rτ_ ( _c_ 2) _≤ rτ_ ( _c_ 1), which forces _c_ 2 = _c_ 1 because _c_ 1 _≺ c_ 2 would yield _rτ_ ( _c_ 1) _≤ rτ_ ( _c_ 2) _−_<sup><u>1</u></sup> 2<sup>_µ_</sup> _τ_<sup>_∗_(</sup><sup>_c_2)</sup><sup>_< rτ_(</sup><sup>_c_2)</sup> by (9). Thus _µ_<sup>_∗_</sup> is supported entirely on Pool( _W_ ), so _µ_<sup>_∗_</sup> (Pool( _W_ )) =<sup>∑︁</sup> _τ ∈S_<sup>_wτ_= 1,establishing</sup> item (1). 

_Main case_ 0 _<_ Λ _≤_ 21 _δ_<sup>_._Normalize</sup><sup>_p∗_(</sup><sup>_x_):=</sup><sup>_λx/_Λ</sup><sup>_∈_∆(</sup><sup>_X_).Foreach</sup><sup>_x∈X_,thedifference</sup> err _x_ ( _c_ 1) _−_ err _x_ ( _c_ 2) _∈{−_ 1 _,_ 0 _,_ 1 _}_ equals 0 whenever _c_ 1( _x_ ) = _c_ 2( _x_ ) and is at most 1 whenever _c_ 1( _x_ ) _̸_ = _c_ 2( _x_ ), so err _x_ ( _c_ 1) _−_ err _x_ ( _c_ 2) _≤_ **1** [ _c_ 1( _x_ ) _̸_ = _c_ 2( _x_ )]. Dividing (12) by Λ _∈_ (0 _,_ 2<sup><u>1</u></sup> _δ_<sup>],andusing</sup> 

21 



<!-- Start of picture text -->
rτ ( c 2)  − rτ ( c 1)  ≥ 0 when c 1 ≺ c 2 (by (9)) so that Λ 1 ≥ 2 δ preserves the inequality direction, gives<br>dp ∗ ( c 1 , c 2) ≥ rτ ( c 2)  − rτ ( c 1) ≥ 2 δ (︁ rτ ( c 2)  − rτ ( c 1))︁ ,<br>Λ<br><!-- End of picture text -->

establishing (11) and hence item (2). The symmetric consequence for _µ_<sup>_∗_</sup> ( _c_ 1) _, µ_<sup>_∗_</sup> ( _c_ 2) _>_ 0 follows immediately from symmetry of _dp_<sup>_∗_</sup> and equality when _c_ 1 = _c_ 2. (In the Example above, Λ =<sup><u>1</u></sup> 2<sup>,</sup><sup>_p∗_</sup> is the point mass at _x_ 0, and the first inequality above holds with equality for _c_ 1 = _b_ and _c_ 2 = _c_<sup>_∗_</sup> : _dp_<sup>_∗_</sup> ( _b, c_<sup>_∗_</sup> ) = 1 = ( _r_ ( _c_<sup>_∗_</sup> ) _− r_ ( _b_ )) _/_ Λ.) 

## **5 Conclusion** 

In this work we have shown that every VC class admits a sample compression scheme of size _O_<sup>˜︁</sup> ( _d_<sup>2</sup> ), giving the first improvement over the exponential bound of Moran and Yehudayoff [47]. This resolves the weaker version of the sample compression conjecture, which asks for a bound that is polynomial in _d_ . Interestingly, the main overhead in our compression scheme comes from the _unlabeled_ points. We hope that the ideas presented here can pave the path towards a scheme of size _O_ ( _d_ ), which would resolve the sample compression conjecture affirmatively. 

## **AI Disclosure** 

The proof was obtained autonomously by the Cogentic multi-agent orchestration, whose description can be found in [11], using Gemini 4 Carbon. The agent was prompted to resolve the sample compression conjecture, without being given any hints or ideas of approaches that might work. To be more precise, it was instructed to obtain results that fall into three different tiers: (Tier 1) full resolution of the conjecture, perhaps up to polylogarithmic factors, (Tier 2) a polynomial bound on the sample compression size, and (Tier 3) a subexponential bound on the sample compression size. The total cost, based on the current Gemini API pricing, was approximately $344. The Cogentic agent initially came up with an _O_<sup>˜︁</sup> ( _d_<sup>16</sup> ) scheme, then improved it to _O_<sup>˜︁</sup> ( _d_<sup>6</sup> ) and _O_<sup>˜︁</sup> ( _d_<sup>3</sup> ), subsequently to _O_ ( _d_<sup>2</sup> log<sup>3</sup> _d_ ), and lastly it gave the bound _O_ ( _d_<sup>2</sup> log<sup>2</sup> _d_ ) that we present in this work. The authors have subsequently worked to simplify the proof and improve the exposition, as well as to point out connections of the techniques used in the proof to prior work. The authors take responsibility for the correctness of the results and the accuracy of the exposition. 

22 

## **References** 

- [1] Noga Alon, Steve Hanneke, Ron Holzman, and Shay Moran. A theory of PAC learnability of partial concept classes. In _Proceedings of the 62nd Annual IEEE Symposium on Foundations of Computer Science (FOCS)_ , pages 658–671, 2021. 

- [2] Hassan Ashtiani, Shai Ben-David, Nicholas J. A. Harvey, Christopher Liaw, Abbas Mehrabian, and Yaniv Plan. Near-optimal sample complexity bounds for robust learning of Gaussian mixtures via compression schemes. _Journal of the ACM_ , 67(6):32:1–32:42, 2020. 

- [3] Idan Attias, Steve Hanneke, Aryeh Kontorovich, and Menachem Sadigurschi. Agnostic sample compression schemes for regression. In _Proceedings of the 41st International Conference on Machine Learning (ICML)_ , volume 235 of _Proceedings of Machine Learning Research_ , pages 2069–2085, 2024. 

- [4] Idan Attias, Steve Hanneke, and Arvind Ramaswami. Sample compression scheme reductions. In _Proceedings of the 36th International Conference on Algorithmic Learning Theory (ALT)_ , volume 272 of _Proceedings of Machine Learning Research_ , pages 134–162, 2025. 

- [5] Shai Ben-David, Nicol`o Cesa-Bianchi, David Haussler, and Philip M. Long. Characterizations of learnability for classes of _{_ 0 _, . . . , n}_ -valued functions. _Journal of Computer and System Sciences_ , 50(1):74–86, 1995. 

- [6] Shai Ben-David and Ami Litman. Combinatorial variability of Vapnik–Chervonenkis classes with applications to sample compression schemes. _Discrete Applied Mathematics_ , 86(1):3–25, 1998. 

- [7] Anselm Blumer, Andrzej Ehrenfeucht, David Haussler, and Manfred K. Warmuth. Occam’s razor. _Information Processing Letters_ , 24(6):377–380, 1987. 

- [8] Anselm Blumer, Andrzej Ehrenfeucht, David Haussler, and Manfred K. Warmuth. Learnability and the Vapnik–Chervonenkis dimension. _Journal of the ACM_ , 36(4):929–965, 1989. 

- [9] Olivier Bousquet, Steve Hanneke, Shay Moran, and Nikita Zhivotovskiy. Proper learning, Helly number, and an optimal SVM bound. In _Proceedings of the 33rd Conference on Learning Theory (COLT)_ , volume 125 of _Proceedings of Machine Learning Research_ , pages 582–609, 2020. 

- [10] Nataly Brukhim, Daniel Carmon, Irit Dinur, Shay Moran, and Amir Yehudayoff. A characterization of multiclass learnability. In _Proceedings of the 63rd Annual IEEE Symposium on Foundations of Computer Science (FOCS)_ , pages 943–955, 2022. 

- [11] Yang Cai, Vineet Gupta, Yanchen Jiang, Christopher Liaw, Aranyak Mehta, Grigoris Velegkas, and Di Wang. Cogentic: Multi-agent orchestration for automated proof discovery. arXiv preprint arXiv:2609.40324, 2026. 

- [12] Nicol`o Cesa-Bianchi and G´abor Lugosi. _Prediction, Learning, and Games_ . Cambridge University Press, 2006. 

- [13] J´er´emie Chalopin, Victor Chepoi, Shay Moran, and Manfred K. Warmuth. Unlabeled sample compression schemes and corner peelings for ample and maximum classes. _Journal of Computer and System Sciences_ , 127:1–28, 2022. 

23 

- [14] Zachary Chase, Bogdan Chornomaz, Steve Hanneke, Shay Moran, and Amir Yehudayoff. Dual VC dimension obstructs sample compression by embeddings. In _Proceedings of the 37th Conference on Learning Theory (COLT)_ , volume 247 of _Proceedings of Machine Learning Research_ , pages 923–946, 2024. 

- [15] Artem Chernikov and Pierre Simon. Externally definable sets and dependent pairs. _Israel Journal of Mathematics_ , 194(1):409–425, 2013. 

- [16] Artem Chernikov and Pierre Simon. Externally definable sets and dependent pairs II. _Transactions of the American Mathematical Society_ , 367(7):5217–5235, 2015. 

- [17] Amit Daniely, Sivan Sabato, Shai Ben-David, and Shai Shalev-Shwartz. Multiclass learnability and the ERM principle. _Journal of Machine Learning Research_ , 16(72):2377–2404, 2015. 

- [18] Amit Daniely and Shai Shalev-Shwartz. Optimal learners for multiclass problems. In _Proceedings of the 27th Conference on Learning Theory (COLT)_ , volume 35 of _Proceedings of Machine Learning Research_ , pages 287–316, 2014. 

- [19] Ofir David, Shay Moran, and Amir Yehudayoff. Supervised learning through the lens of compression. In _Advances in Neural Information Processing Systems (NeurIPS)_ , volume 29, pages 2784–2792, 2016. 

- [20] Thorsten Doliwa, Gaojian Fan, Hans Ulrich Simon, and Sandra Zilles. Recursive teaching dimension, VC-dimension and sample compression. _Journal of Machine Learning Research_ , 15:3107–3131, 2014. 

- [21] Miroslav Dud´ık, Katja Hofmann, Robert E. Schapire, Aleksandrs Slivkins, and Masrour Zoghi. Contextual dueling bandits. In _Proceedings of the 28th Conference on Learning Theory (COLT)_ , volume 40 of _Proceedings of Machine Learning Research_ , pages 563–587, 2015. 

- [22] Peter C. Fishburn. Probabilistic social choice based on simple voting comparisons. _Review of Economic Studies_ , 51(4):683–692, 1984. 

- [23] Sally Floyd and Manfred Warmuth. Sample compression, learnability, and the Vapnik– Chervonenkis dimension. _Machine Learning_ , 21(3):269–304, 1995. 

- [24] Yoav Freund. Boosting a weak learning algorithm by majority. _Information and Computation_ , 121(2):256–285, 1995. 

- [25] Yoav Freund and Robert E. Schapire. A decision-theoretic generalization of on-line learning and an application to boosting. _Journal of Computer and System Sciences_ , 55(1):119–139, 1997. 

- [26] Thore Graepel, Ralf Herbrich, and John Shawe-Taylor. PAC-Bayesian compression bounds on the prediction error of learning algorithms for classification. _Machine Learning_ , 59(1–2):55–76, 2005. 

- [27] Steve Hanneke. The optimal sample complexity of PAC learning. _Journal of Machine Learning Research_ , 17(38):1–15, 2016. 

- [28] Steve Hanneke and Aryeh Kontorovich. Stable sample compression schemes: New applications and an optimal SVM margin bound. In _Proceedings of the 32nd International Conference on Algorithmic Learning Theory (ALT)_ , volume 132 of _Proceedings of Machine Learning Research_ , pages 697–721, 2021. 

24 

- [29] Steve Hanneke, Aryeh Kontorovich, and Menachem Sadigurschi. Sample compression for realvalued learners. In _Proceedings of the 30th International Conference on Algorithmic Learning Theory (ALT)_ , volume 98 of _Proceedings of Machine Learning Research_ , pages 466–488, 2019. 

- [30] Steve Hanneke, Shay Moran, and Tom Waknine. List sample compression and uniform convergence. In _Proceedings of the 37th Conference on Learning Theory (COLT)_ , volume 247 of _Proceedings of Machine Learning Research_ , pages 2360–2388, 2024. 

- [31] David Haussler and Emo Welzl. _ε_ -nets and simplex range queries. _Discrete & Computational Geometry_ , 2(2):127–151, 1987. 

- [32] David Helmbold, Robert Sloan, and Manfred K. Warmuth. Learning nested differences of intersection-closed concept classes. _Machine Learning_ , 5(2):165–196, 1990. 

- [33] David P. Helmbold and Manfred K. Warmuth. On weak learning. _Journal of Computer and System Sciences_ , 50(3):551–573, 1995. 

- [34] Lunjia Hu, Ruihan Wu, Tianhong Li, and Liwei Wang. Quadratic upper bound for recursive teaching dimension of finite VC classes. In _Proceedings of the 30th Conference on Learning Theory (COLT)_ , volume 65 of _Proceedings of Machine Learning Research_ , pages 1147–1156, 2017. 

- [35] Hunter Johnson and Michael C. Laskowski. Compression schemes, stable definable families, and o-minimal structures. _Discrete & Computational Geometry_ , 43(4):914–926, 2010. 

- [36] David Kirkpatrick, Hans U. Simon, and Sandra Zilles. Optimal collusion-free teaching. In _Proceedings of the 30th International Conference on Algorithmic Learning Theory (ALT)_ , volume 98 of _Proceedings of Machine Learning Research_ , pages 506–528, 2019. 

- [37] Germain Kreweras. Aggregation of preference orderings. In Saul Sternberg, Vittorio Capecchi, Teun Kloek, and C. T. Leenders, editors, _Mathematics and Social Sciences I_ , pages 73–79. Mouton, 1965. 

- [38] Richard J. Lipton, Evangelos Markakis, and Aranyak Mehta. Playing large games using simple strategies. In _Proceedings of the 4th ACM Conference on Electronic Commerce_ , EC ’03, pages 36–41, New York, NY, USA, 2003. Association for Computing Machinery. 

- [39] Richard J. Lipton and Neal E. Young. Simple strategies for large zero-sum games with applications to complexity theory. In _Proceedings of the Twenty-Sixth Annual ACM Symposium on Theory of Computing_ , STOC ’94, pages 734–740, New York, NY, USA, 1994. Association for Computing Machinery. 

- [40] Nick Littlestone and Manfred K. Warmuth. Relating data compression and learnability. Technical report, University of California, Santa Cruz, 1986. 

- [41] Nick Littlestone and Manfred K. Warmuth. The Weighted Majority algorithm. _Information and Computation_ , 108(2):212–261, 1994. 

- [42] Roi Livni and Pierre Simon. Honest compressions and their application to compression schemes. In _Proceedings of the 26th Annual Conference on Learning Theory (COLT)_ , volume 30 of _Proceedings of Machine Learning Research_ , pages 77–92, 2013. 

25 

- [43] L´aszl´o Lov´asz and Bal´azs Szegedy. Regularity partitions and the topology of graphons. In _An Irregular Mind (Szemer´edi is 70)_ , volume 21 of _Bolyai Society Mathematical Studies_ , pages 415–446. Springer, 2010. 

- [44] Omar Montasser, Steve Hanneke, and Nathan Srebro. VC classes are adversarially robustly learnable, but only improperly. In _Proceedings of the 32nd Conference on Learning Theory (COLT)_ , volume 99 of _Proceedings of Machine Learning Research_ , pages 2512–2530, 2019. 

- [45] Shay Moran, Amir Shpilka, Avi Wigderson, and Amir Yehudayoff. Compressing and teaching for low VC-dimension. In _Proceedings of the 56th Annual IEEE Symposium on Foundations of Computer Science (FOCS)_ , pages 40–51, 2015. 

- [46] Shay Moran and Manfred K. Warmuth. Labeled compression schemes for extremal classes. In _Proceedings of the 27th International Conference on Algorithmic Learning Theory (ALT)_ , volume 9925 of _Lecture Notes in Computer Science_ , pages 34–49. Springer, 2016. 

- [47] Shay Moran and Amir Yehudayoff. Sample compression schemes for VC classes. _Journal of the ACM_ , 63(3):21:1–21:10, 2016. 

- [48] B. K. Natarajan. On learning sets and functions. _Machine Learning_ , 4(1):67–97, 1989. 

- [49] Chirag Pabbaraju. Multiclass learnability does not imply sample compression. In _Proceedings of the 35th International Conference on Algorithmic Learning Theory (ALT)_ , volume 237 of _Proceedings of Machine Learning Research_ , pages 930–944, 2024. 

- [50] D¨om¨ot¨or P´alv¨olgyi and G´abor Tardos. Unlabeled compression schemes exceeding the VCdimension. _Discrete Applied Mathematics_ , 276:102–107, 2020. 

- [51] Jorma Rissanen. Modeling by shortest data description. _Automatica_ , 14(5):465–471, 1978. 

- [52] Norbert Sauer. On the density of families of sets. _Journal of Combinatorial Theory, Series A_ , 13(1):145–147, 1972. 

- [53] Robert E. Schapire. The strength of weak learnability. _Machine Learning_ , 5(2):197–227, 1990. 

- [54] Alexander Schrijver. _Theory of Linear and Integer Programming_ . John Wiley & Sons, 1986. 

- [55] Shai Shalev-Shwartz and Shai Ben-David. _Understanding Machine Learning: From Theory to Algorithms_ . Cambridge University Press, 2014. 

- [56] Saharon Shelah. A combinatorial problem; stability and order for models and theories in infinitary languages. _Pacific Journal of Mathematics_ , 41(1):247–261, 1972. 

- [57] Hirofumi Uzawa. The Kuhn–Tucker theorem in concave programming. In Kenneth J. Arrow, Leonid Hurwicz, and Hirofumi Uzawa, editors, _Studies in Linear and Non-Linear Programming_ , pages 32–37. Stanford University Press, 1958. 

- [58] Leslie G. Valiant. A theory of the learnable. _Communications of the ACM_ , 27(11):1134–1142, 1984. 

- [59] Vladimir N. Vapnik and Alexey Ya. Chervonenkis. On the uniform convergence of relative frequencies of events to their probabilities. _Theory of Probability & Its Applications_ , 16(2):264– 280, 1971. 

26 

- [60] John von Neumann. Zur Theorie der Gesellschaftsspiele. _Mathematische Annalen_ , 100(1):295– 320, 1928. 

- [61] Manfred K. Warmuth. Compressing to VC dimension many points. In _Proceedings of the 16th Annual Conference on Learning Theory (COLT)_ , volume 2777 of _Lecture Notes in Computer Science_ , pages 743–744. Springer, 2003. 

- [62] Nikita Zhivotovskiy. Optimal learning via local entropies and sample compression. In _Proceedings of the 30th Conference on Learning Theory (COLT)_ , volume 65 of _Proceedings of Machine Learning Research_ , pages 2023–2065, 2017. 

27 

## **A Technical Lemmas** 

For completeness, we state the VC _ε_ -net theorem invoked once in Section 4.2, include the short Tychonoff compactness argument reducing infinite domains to finite ones in Section 2 (together with a direct well-ordering alternative), and record the two classical facts from online learning and optimization used as black boxes in Lemma 2.2 and Sections 4.1 and 4.5. 

**Fact A.1** (VC _ε_ -Net Theorem [31]) **.** _There exists an absolute constant C_ net _≥_ 1 _such that for every non-empty finite set X, every family F ⊆{_ 0 _,_ 1 _}_<sup>_X_</sup> _with_ VC( _F_ ) _≤ v (v ≥_ 1 _), every distribution p ∈_ ∆( _X_ ) _, and every ε ∈_ (0 _,_ 1 _/_ 2] _, there exists a subset Z ⊆ X of size |Z| ≤ C_ net<sup>_<u>v</u>_</sup> _ε_<sup>log2</sup> <u>1</u> _ε_<sup>_(anε_-net</sup><sup>_)_</sup> _such that every f ∈F with_ Pr _x∼p_ [ _f_ ( _x_ ) = 1] _≥ ε satisfies f_ ( _z_ ) = 1 _for some z ∈ Z._ 

**Lemma A.2** (Compactness Lift to Infinite Domains [6]) **.** _Let k, b ∈_ Z _≥_ 0 _and C ⊆{_ 0 _,_ 1 _}_<sup>_X_</sup> _. If for every finite subset U ⊆X the restricted class C|U ⊆{_ 0 _,_ 1 _}_<sup>_U_</sup> _admits a labeled sample compression scheme of size_ ( _k, b_ ) _, then C admits a labeled sample compression scheme of size_ ( _k, b_ ) _on X . Proof._ Let Σ := _{_ 0 _,_ 1 _}_<sup>_≤b_</sup> (which is finite) and let _M_ := _{T ⊆X × {_ 0 _,_ 1 _}_ : _|T | ≤ k}_ . Endow _{_ 0 _,_ 1 _}_ with the discrete topology; by Tychonoff’s theorem, the product space Ω:= _{_ 0 _,_ 1 _}_<sup>_M×_Σ</sup><sup>_×X_</sup> of all candidate reconstructors _ρ_ : _M ×_ Σ _→{_ 0 _,_ 1 _}_<sup>_X_</sup> is compact. For each finite _C_ -realizable sample _S_ = (( _x_ 1 _, y_ 1) _, . . . ,_ ( _xm, ym_ )), define 



<!-- Start of picture text -->
FS := ρ ∈ Ω:  ∃ T ⊆ set( S ) with |T | ≤ k, ∃ σ ∈ Σ s.t. ∀i ∈ [ m ] , ρ ( T, σ )( xi ) =  yi .<br>{︂ }︂<br><!-- End of picture text -->

Since set( _S_ ) and Σ are finite, membership in _FS_ depends on only finitely many coordinates ( _T, σ, xi_ ) _∈M ×_ Σ _× X_ , so each _FS_ is closed in Ω. Moreover, for any finite collection of finite _C_ -realizable samples _S_<sup>(1)</sup> _, . . . , S_<sup>(</sup><sup>_n_)</sup> , let _U ⊆X_ be the finite set of all points appearing in them; extending a ( _k, b_ )-reconstructor _ρU_ for _C|U_ arbitrarily outside _U_ yields an element of<sup>⋂︁</sup><sup>_n_</sup> _ℓ_ =1<sup>_F_</sup> _S_<sup>(</sup><sup>_ℓ_)</sup><sup>_̸_=</sup><sup>_∅_.</sup> By compactness of Ω, the full intersection<sup>⋂︁</sup> _S_<sup>_FS_isnon-empty;fixany</sup><sup>_ρ∈_⋂︁</sup> _S_<sup>_FS_,andforeach</sup> finite _C_ -realizable sample _S_ let _κ_ ( _S_ ) := ( _T, σ_ ) be any pair witnessing _ρ ∈ FS_ . 

_Remark_ A.3 (Infinite Domains via Well-Ordering) _._ Under the Axiom of Choice one can avoid Tychonoff compactness altogether and retain an explicit weighted-majority vote over proper concepts in _C_ on infinite domains _X_ : fix a global well-ordering _≺_ of _C_ (and a linear order on _X × {_ 0 _,_ 1 _}_ ). For any finite _W ⊆X_ , Pool( _W_ ) = _{_ min _≺_ ( _Cτ_ ) : _τ ∈C|W } ⊆C_ is finite of size _≤_ ( _|W |_ + 1)<sup>_d_</sup> . On any finite sample domain _X ⊆X_ , restricting to the finite class Pool( _X_ ) _⊆C_ (which is in bijection with _C|X_ ) runs the finite-domain proof of Sections 2–4 verbatim because Pool( _W_ ) _⊆_ Pool( _X_ ) holds for every _W ⊆ X_ : indeed, for any _cτ_ = min _≺_ ( _Cτ_ ) _∈_ Pool( _W_ ), the representative _c_<sup>_′_</sup> _∈_ Pool( _X_ ) matching _cτ_ on _X_ also matches _cτ_ on _W ⊆ X_ , so _≺_ -minimality in both cells gives _c_<sup>_′_</sup> _⪯ cτ ⪯ c_<sup>_′_</sup> , i.e., _cτ_ = _c_<sup>_′_</sup> _∈_ Pool( _X_ ). 

**Fact A.4** (Regret Bound of Multiplicative Weights [12, Theorem 2.2 and Corollary 2.2]; see also [41, 25]) **.** _Let P be a non-empty finite set of N experts, let n ≥_ 1 _be a number of rounds, and set η_ := ~~√~~ 8 ln _N/n. In each round j_ = 1 _, . . . , n, the Multiplicative Weights Update (MWU) algorithm plays the distribution pj ∈_ ∆( _P_ ) _given by pj_ ( _c_ ) _∝_ exp(︁ _−η_<sup>∑︁</sup> _i<j_<sup>_ℓi_(</sup><sup>_c_)</sup> )︁ _and then observes a loss vector ℓj ∈_ [0 _,_ 1]<sup>_P_</sup> _; in particular, pj is a function of ℓ_ 1 _, . . . , ℓj−_ 1 _only. For every sequence of loss vectors, even one in which each ℓj is chosen adaptively after seeing p_ 1 _, . . . , pj, it holds that_ 



<!-- Start of picture text -->
n n<br>n<br>∑︂ ∑︂ pj ( c )  ℓj ( c ) ≤ min c∈P ∑︂ ℓj ( c ) + √ 2 ln  N.<br>j =1 c∈P j =1<br><!-- End of picture text -->

28 

**Fact A.5** (Minimax Theorem and Normal Cones of Polytopes [60, 54]) **.** _Let K_ = _{ν ∈_ [0 _, ∞_ )<sup>_n_</sup> : _Aν_ = _w, Eν ≤ g} be non-empty and bounded, where A ∈_ R<sup>_m_1</sup><sup>_×n_</sup> _, w ∈_ R<sup>_m_1</sup> _, E ∈_ R<sup>_m_2</sup><sup>_×n_</sup> _, and g ∈_ R<sup>_m_2</sup> _._ 

- (a) (von Neumann’s minimax theorem.) _For every Q ∈_ R<sup>_n×n_</sup> _, the bilinear function M_ ( _ν, η_ ) := _ν_<sup>_⊤_</sup> _Qη has a saddle point on K × K: there exist ν,_ ˆ ˆ _η ∈K with M_ ( _ν, η_ ˆ ) _≤ M_ ( _ν,_ ˆ ˆ _η_ ) _≤ M_ ( _ν,_ ˆ _η_ ) _for all ν, η ∈K._ 

- (b) (Normal cone of a polytope.) _For ν_<sup>_∗_</sup> _∈K, the normal cone NK_ ( _ν_<sup>_∗_</sup> ) := _{v ∈_ R<sup>_n_</sup> : _⟨v, ν − ν_<sup>_∗_</sup> _⟩≤_ 0 _for all ν ∈K} is generated by the outward normals of the constraints of K that hold with equality at ν_<sup>_∗_</sup> _: it consists of the vectors A_<sup>_⊤_</sup> _α_ + _E_<sup>_⊤_</sup> _λ − s with α ∈_ R<sup>_m_1</sup> _, with λ ∈_ [0 _, ∞_ )<sup>_m_2</sup> _such that λx_ = 0 _for every row x with_ ( _Eν_<sup>_∗_</sup> ) _x < gx, and with s ∈_ [0 _, ∞_ )<sup>_n_</sup> _such that sc_ = 0 _for every coordinate c with νc_<sup>_∗>_0</sup><sup>_._</sup> 

Both parts of Fact A.5 are textbook consequences of linear-programming duality. Part (a) is von Neumann’s minimax theorem [60] for the matrix game whose pure strategies are the finitely many vertices of _K_ : every point of _K_ is a convex combination of vertices and _M_ is bilinear, so a pair of optimal mixed strategies over the vertices yields a saddle point in _K × K_ . Part (b) is Farkas’ lemma [54, Corollary 7.1d]: every vector of the stated form lies in _NK_ ( _ν_<sup>_∗_</sup> ), because for _ν ∈K_ we have _⟨A_<sup>_⊤_</sup> _α_ + _E_<sup>_⊤_</sup> _λ − s, ν − ν_<sup>_∗_</sup> _⟩_ = _λ_<sup>_⊤_</sup> ( _Eν − g_ ) _− s_<sup>_⊤_</sup> _ν ≤_ 0; conversely, if _v_ is not of this form, Farkas’ lemma provides a direction _d_ with _Ad_ = 0, with ( _Ed_ ) _x ≤_ 0 at the rows where ( _Eν_<sup>_∗_</sup> ) _x_ = _gx_ , with _dc ≥_ 0 at the coordinates where _νc_<sup>_∗_= 0,andwith</sup><sup>_⟨v, d⟩>_0,whence</sup><sup>_ν∗_+</sup><sup>_εd ∈K_forallsufficiently</sup> small _ε >_ 0 while _⟨v,_ ( _ν_<sup>_∗_</sup> + _εd_ ) _− ν_<sup>_∗_</sup> _⟩ >_ 0, so _v ∈/ NK_ ( _ν_<sup>_∗_</sup> ). 

## **B Well-Spread Low-Error Distributions Need Not Admit a Small Split** 

In Section 1.1, at round _t_ , we seek a small set of unlabeled examples from the sample that refines the current partition _Pt_ so that either the cell representatives capture mass at least 1 _/_ 4 or the cell-mass entropy increases by Ω(1). Here we give an explicit example of VC dimension _d_ = 1 (at _t_ = 0, where _P_ 0 = _{C}_ consists of a single cell of mass 1) showing that a well-spread arbitrary distribution _µ_ in the feasible polytope, even one that is uniform over arbitrarily many concepts, need not admit any bounded-size split achieving either goal, whereas choosing _µ_ as a maximal lottery circumvents this obstruction. 

Recall from Definition 2.1 and (3) that for a finite class _C ⊆{_ 0 _,_ 1 _}_<sup>_X_</sup> , a strict linear order _≺_ on _C_ , and a subset _W ⊆X_ , writing _c|W_ : _W →{_ 0 _,_ 1 _}_ for the restriction of _c_ to _W_ and _C|W_ := _{c|W_ : _c ∈C}_ , the cells induced by _W_ are _Cτ_ := _{c ∈C_ : _c|W_ = _τ }_ ( _τ ∈C|W_ ), the set of cell representatives is Pool( _W_ ) := _{_ min _≺_ ( _Cτ_ ) : _τ ∈C|W }_ , and for any distribution _µ ∈_ ∆( _C_ ) (with ∆( _C_ ) the set of probability distributions on _C_ and _µ_ ( _A_ ) :=<sup>∑︁</sup> _c∈A_<sup>_µ_(</sup><sup>_c_)for</sup><sup>_A ⊆C_),thecell-massentropyis</sup> _HW_ ( _µ_ ) :=<sup>∑︁</sup> _τ ∈C|W_ : _µ_ ( _Cτ_ ) _>_ 0<sup>_µ_(</sup><sup>_Cτ_) log</sup> 2 _µ_ ( _C_ <u>1</u> _τ_ )<sup>.</sup> 

**The singleton class and the uniform low-error distribution.** Fix an error parameter _δ ∈_ (0 _,_ 1 _/_ 4] and an integer _m >_ 1 _/δ_ . Let _X_ := _{x_ 1 _, . . . , xm}_ be a set of _m_ distinct points, and let _C_ := _{c_ 0 _, c_ 1 _, . . . , cm} ⊆{_ 0 _,_ 1 _}_<sup>_X_</sup> consist of the all-zero concept and the _m_ singleton indicators (where **1** [ _P_ ] is 1 if _P_ holds and 0 otherwise): 



<!-- Start of picture text -->
c 0( x ) := 0 for all x ∈X , ci ( x ) :=  1 [ x  =  xi ] for i ∈{ 1 , . . . , m}.<br><!-- End of picture text -->

29 

The singleton _{x_ 1 _}_ is shattered by _{c_ 0 _, c_ 1 _}_ , whereas no two-element set _{xi, xj}_ ( _i̸_ = _j_ ) is shattered because every _c ∈C_ assigns label 1 to at most one point of _X_ ; hence _C_ has VC dimension VC( _C_ ) = 1. Consider the _C_ -realizable sample _S_ := (( _x_ 1 _,_ 0) _, . . . ,_ ( _xm,_ 0)), realized by _c_<sup>_∗_</sup> = _c_ 0. Since _ci_ is the unique concept in _C_ with _c_ ( _xi_ ) = 1, we have Pr _c∼ν_ [ _c_ ( _xi_ ) _̸_ = 0] = _ν_ ( _ci_ ) for every _ν ∈_ ∆( _C_ ) and _i ∈{_ 1 _, . . . , m}_ . Thus at _t_ = 0 (where _W_ = _∅_ and _P_ 0 = _{C}_ , so _ν_ ( _C_ ) = _µ_ 0( _C_ ) = 1 holds automatically for every _ν ∈_ ∆( _C_ ) and ( _t_ + 1) _δ_ = _δ_ ), the feasible polytope is 



<!-- Start of picture text -->
K ( δ ) := {︁ ν ∈ ∆( C ) :  ∀i ∈{ 1 , . . . , m}, ν ( ci )  ≤ δ }︁ .<br><!-- End of picture text -->

Let _µ ∈_ ∆( _C_ ) be the uniform distribution on _{c_ 1 _, . . . , cm}_ , so _µ_ ( _c_ 0) = 0 and _µ_ ( _ci_ ) = 1 _/m_ for each _i ∈{_ 1 _, . . . , m}_ . Because _m >_ 1 _/δ_ , we have _µ_ ( _ci_ ) = 1 _/m < δ_ for all _i_ , so _µ ∈K_ ( _δ_ ) while being uniformly spread across _m_ distinct concepts (of Shannon entropy<sup>∑︁</sup> _c∈C_ : _µ_ ( _c_ ) _>_ 0<sup>_µ_(</sup><sup>_c_) log</sup> 2 _µ_ (1 _c_ )<sup>= log2</sup><sup>_m_,</sup> even though _H∅_ ( _µ_ ) = 0). Yet for _every_ strict linear order _≺_ on _C_ and _every_ subset _W ⊆X_ of size _k_ := _|W | < m_ : 

- Each _xi ∈ W_ separates _ci_ into its own singleton cell _{ci}_ of mass _µ_ ( _{ci}_ ) = 1 _/m_ , while all remaining concepts in _C_ 0 := _C \ {ci_ : _xi ∈ W }_ satisfy _c_ ( _x_ ) = 0 for all _x ∈ W_ and stay together in a single cell of mass _µ_ ( _C_ 0) = 1 _− k/m >_ 0. 

- The representative min _≺_ ( _C_ 0) of _C_ 0 has mass at most 1 _/m_ , so the total representative mass satisfies 

   - _µ_ (Pool( _W_ )) = _m_<sup>_k_+</sup><sup>_µ_</sup> (︁min _≺_<sup>(</sup><sup>_C_0)</sup> )︁ _≤_<sup>_k_+ 1</sup> _m ._ 

- <u>1 1</u> _k/m_ 

- • Applying ln _u ≤ u −_ 1 at _u_ = 1 _−k/m_<sup>_>_0 gives ln</sup> 1 _−k/m_<sup>_≤_</sup> 1 _−k/m_<sup>,so multiplying by 1</sup><sup>_−k/m >_0</sup> and dividing by ln 2 _>_ 1 _/_ 2 yields (︁1 _− m_<sup>_<u>k</u>_</sup> )︁ log2 1 _−k/m_ <u>1</u><sup>_≤_</sup> _m_ ln 2 _<u>k</u>_<sup>_≤_</sup><sup><u>2</u></sup> _m_<sup>_<u>k</u>_.Hencethecell-massentropy</sup> satisfies _HW_ ( _µ_ ) = _k · m_<sup>1log2</sup><sup>_m_+</sup> (︂1 _− m_<sup>_k_</sup> )︂ log2 1 _−_ 1 _k/m_<sup>_≤k_</sup><sup><u>(log2</u></sup> _m_<sup>_m_+ 2)</sup> _._ 

For any size bound _k_ 0 independent of the sample size _m_ (for instance, any function of _d_ and _δ_ alone), once _m > k_ 0 every subset _W ⊆X_ with _|W | ≤ k_ 0 satisfies _µ_ (Pool( _W_ )) _≤_ ( _k_ 0 + 1) _/m_ and _HW_ ( _µ_ ) _≤ k_ 0(log2 _m_ + 2) _/m_ , both of which tend to 0 as _m →∞_ . 

**How the maximal lottery circumvents the obstruction.** Suppose the order is _c_ 1 _≺ c_ 2 _≺· · · ≺ cm ≺ c_ 0, placing the zero-error concept _c_ 0 last. Under the maximal lottery game (Section 4.1), the uniform distribution on _{c_ 1 _, . . . , cm}_ cannot be an equilibrium: moving mass from _cm_ to _c_ 1 strictly wins head-to-head and does not violate _x_ 1’s error cap until _µ_ ( _c_ 1) hits _δ_ . In equilibrium, _µ_<sup>_∗_</sup> is forced to pack mass greedily up to the _δ_ error cap on the earliest singletons: _µ_<sup>_∗_</sup> ( _c_ 1) = _· · ·_ = _µ_<sup>_∗_</sup> ( _c_ 1 _/δ_ ) = _δ_ (ignoring rounding), putting 0 mass on the remaining singletons and on _c_ 0. Now each of _c_ 1 _, . . . , c_ 1 _/δ_ carries mass _δ_ instead of 1 _/m_ , so taking _W_ = _{x_ 1 _, . . . , x_ 1 _/_ (2 _δ_ ) _}_ ( _O_ (1 _/δ_ ) points) splits off half of the total mass into singleton cells of mass _δ_ and leaves the remaining cell with mass 1 _/_ 2; every cell then has mass at most 1 _/_ 2, giving _HW_ ( _µ_<sup>_∗_</sup> ) _≥_ 1 bit of cell-mass entropy independent of _m_ . 

30 

