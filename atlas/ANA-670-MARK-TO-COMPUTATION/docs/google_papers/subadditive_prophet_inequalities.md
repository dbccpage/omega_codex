# **Nearly Tight** _O_ (log log log _m_ ) **Prophet Inequalities for Subadditive Combinatorial Auctions**<sup>∗</sup> 

Yang Cai<sup>1,2</sup> , Vineet Gupta<sup>3</sup> , Yanchen Jiang<sup>1</sup> , Christopher Liaw<sup>1</sup> , Aranyak Mehta<sup>1</sup> , Grigoris Velegkas<sup>1</sup> , Di Wang<sup>1</sup> , Mingfei Zhao<sup>1</sup> 

> 1Google Research 

> 2Yale University 

> 3Google DeepMind 

```
{caiy, vineet, yanchenjiang, cvliaw, aranyak, gvelegkas, wadi, mingfei}@google.com
```

#### **Abstract** 

We study the prophet inequality problem for combinatorial auctions in which _n_ buyers with independent, monotone subadditive valuations over _m_ indivisible items arrive one at a time. We focus on static anonymous item prices: the seller posts a single price for each item before any buyer arrives, and each arriving buyer purchases a utility-maximizing bundle of the remaining items. Feldman, Gravin, and Lucier (2015) showed that such prices achieve a 2-approximation to the expected optimal social welfare for fractionally subadditive (XOS) valuations and an _O_ (log _m_ )-approximation for subadditive valuations, and Dütting, Kesselheim, and Lucier (2020) later improved the subadditive guarantee to _O_ (log log _m_ ). The optimal approximation ratio of static anonymous item prices for subadditive buyers has remained open, including whether a constant factor is achievable. 

We determine this ratio up to a log log log log _m_ factor by improving both the upper and the lower bound. On the upper-bound side, we show that static anonymous item prices always achieve an _O_ (log log log _m_ )-approximation. On the lower-bound side, we construct an instance with only two buyers, on which no static anonymous item prices, even randomized ones, achieve better than an Ω(log log log _m/_ log log log log _m_ )-approximation. In particular, unlike for XOS valuations, static anonymous item prices cannot achieve a constant-factor approximation for subadditive valuations. 

## **1 Introduction** 

Maximizing social welfare in combinatorial auctions is a central problem in economics and computer science, with applications ranging from spectrum auctions [32] to the allocation of airport landing slots [35]; see [13] for an overview. We study it in the Bayesian setting. A seller has _m_ indivisible items to allocate among _n_ buyers, and each buyer _i_ has a private valuation _vi_ : 2<sup>[</sup><sup>_m_]</sup> _→_ R _≥_ 0 over bundles of items, drawn independently from a distribution _Di_ known to the seller. The goal is to allocate pairwise disjoint bundles _A_ 1 _, . . . , An_ so as to maximize the expected social welfare E[<sup>∑︁</sup><sup>_n_</sup> _i_ =1<sup>_vi_(</sup><sup>_Ai_)].Wedenotetheexpectedoptimalwelfareas E</sup><sup>_v∼D_[OPT(</sup><sup>_v_)],where</sup><sup>_D_=∏︁</sup><sup>_n_</sup> _i_ =1<sup>_Di_and</sup> OPT( _v_ ) is the maximum welfare achievable for the realized valuations _v_ = ( _v_ 1 _, . . . , vn_ ). 

Since valuations are private, the allocation must be implemented by an incentive-compatible mechanism. The Vickrey–Clarke–Groves (VCG) mechanism [38, 11, 20] is incentive compatible 

> ∗The main results were obtained by Cogentic [8], an agentic framework for mathematical discovery, using a version of Gemini 4 as the base model. 

1 

and maximizes social welfare for every realization of the valuations, so it attains E[OPT( _v_ )]. It is, however, highly complex: it must compute a welfare-maximizing allocation, which is NP-hard already for single-minded buyers [30] and for submodular buyers [26]. Moreover, finding such an allocation requires exponential communication even when all valuations are submodular [34]. 

These obstacles have motivated a large body of work on simple mechanisms that are approximately optimal [24, 10, 18, 15]. We study arguably the most basic form: _static anonymous item prices_ . Before any buyer arrives, the seller posts a price _pj ≥_ 0 for each item _j_ ; the buyers then arrive one at a time, and each purchases a utility-maximizing bundle among the items that remain. Such posted prices have many advantages in practice. They are obviously strategy-proof in the sense of [31], since each buyer simply buys her favorite bundle at the given prices; they require each buyer to communicate only her purchase; they treat all buyers identically; and they serve buyers who arrive at different times without any coordination. Unsurprisingly, posted prices are how most goods are sold, from retail stores and ticket sales to online marketplaces, where they have largely displaced auctions [16]. 

We measure the quality of static anonymous item prices against the benchmark E[OPT( _v_ )]. In particular, this can be viewed as a natural generalization of the classical prophet inequality [28, 37] to combinatorial auctions. **Definition 1.1** (Prophet inequality for combinatorial auctions) **.** Let _V_ be a class of valuations over _m_ items and let _ρ ≥_ 1. Static anonymous item prices achieve a _ρ-competitive prophet inequality_ for _V_ if for every number of buyers _n ≥_ 1, every product distribution _D_ =<sup>∏︁</sup><sup>_n_</sup> _i_ =1<sup>_Di_witheach</sup><sup>_Di_</sup> supported on _V_ , and every arrival order of the buyers, there exist prices **p** _∈_ R<sup>_m_</sup> _≥_ 0<sup>suchthat</sup> 



<!-- Start of picture text -->
E v∼D [︂∑︂ n vi ( Bi )]︂ ≥ 1 [︁OPT( v )]︁ ,<br>i =1 ρ E v∼D<br><!-- End of picture text -->

where _Bi ∈_ arg max _B⊆Ri_ (︁ _vi_ ( _B_ ) _−_ ∑︁ _j∈B_<sup>_pj_</sup> )︁ is the bundle that buyer _i_ purchases from the set _Ri_ of items still available when she arrives, with ties broken by any fixed rule. 

For a single item, the classical prophet inequality implies that a single posted price achieves _ρ_ = 2, a connection made explicit in [22, 10]. The central question is how small _ρ_ can be for richer valuation classes _V_ , as a function of the number of items _m_ . 

Across the hierarchy of complement-free valuations [29]—additive, unit-demand, submodular, fractionally subadditive or XOS, and subadditive—Feldman, Gravin, and Lucier [18] proved that static anonymous item prices achieve a 2-competitive prophet inequality for XOS buyers, extending earlier single-item and matroid prophet inequalities [10, 27]. Their proof relies on additive supporting prices that cover half of an XOS valuation on its optimal bundle. For general subadditive valuations, deterministic supporting prices can be off by an Ω(log _m_ ) factor [5], so this approach yields only an _O_ (log _m_ )-competitive prophet inequality [18]. 

Dütting, Kesselheim, and Lucier [15], hereafter DKL, broke the _O_ (log _m_ ) barrier and showed that static anonymous item prices achieve an _O_ (log log _m_ )-competitive prophet inequality for subadditive buyers. Constant-competitive prophet inequalities for subadditive buyers are known only for richer mechanisms, namely general online allocation algorithms [12] and dynamic personalized bundle prices [4]. For static anonymous item prices, whether a constant factor is achievable has remained open, with the best known upper and lower bounds standing at _O_ (log log _m_ ) and Ω(1), respectively. 

In this paper, we improve both the upper and the lower bound and pin down the optimal competitive ratio up to a log log log log _m_ factor. First, we show that static anonymous item prices achieve an _O_ (log log log _m_ )-competitive prophet inequality for subadditive buyers, improving DKL’s _O_ (log log _m_ ). Second, we prove a nearly matching lower bound: no static anonymous item prices 

2 

achieve a competitive ratio better than Ω(log log log _m/_ log log log log _m_ ), already with _n_ = 2 buyers under a fixed arrival order. In particular, unlike for XOS buyers, static anonymous item prices cannot achieve a constant factor for subadditive buyers. We also extend the lower bound to adaptively chosen arrival orders and obtain nearly matching bounds for revenue maximization with the simple mechanisms of Cai and Zhao [9]. 

**Concurrent work.** Independently and concurrently, Fotakis, Kritharidis, Platanos, and Tolias [19] obtained the same _O_ (log log log _m_ ) upper bound and Ω(log log log _m/_ log log log log _m_ ) lower bound for static anonymous item prices with subadditive buyers. To the best of our knowledge, the two papers use fairly disjoint sets of techniques for both the upper and the lower bound. Our paper additionally extends the lower bound to adaptively chosen arrival orders, and both bounds to revenue maximization with the simple mechanisms of Cai and Zhao [9]. 

### **1.1 Model and Notation** 

Write [ _k_ ] := _{_ 1 _, . . . , k}_ for integers _k ≥_ 1 with [0] := _∅_ , _x_ + := max( _x,_ 0) for _x ∈_ R, and **1** [ _P_ ] _∈{_ 0 _,_ 1 _}_ for the indicator of a statement _P_ . Write log2 and ln for base-2 and natural logarithms, and define iterated base-2 logarithms by log<sup>(1)</sup> _x_ := log2 _x_ and log<sup>(</sup><sup>_k_+1)</sup> _x_ := log2(log<sup>(</sup><sup>_k_)</sup> _x_ ). For a finite set _U_ , a valuation _v_ : 2<sup>_U_</sup> _→_ R _≥_ 0 is _normalized_ if _v_ ( _∅_ ) = 0, _monotone_ if _v_ ( _S_ ) _≤ v_ ( _T_ ) whenever _S ⊆ T ⊆ U_ , and _subadditive_ if _v_ ( _S ∪ T_ ) _≤ v_ ( _S_ ) + _v_ ( _T_ ) for all _S, T ⊆ U_ ; write _C_ sub( _U_ ) for the cone of such valuations. For **x** = ( _xj_ ) _j∈U ∈_ R<sup>_U_</sup> and _A ⊆ U_ , write _∥_ **x** _∥_ 1 :=<sup>∑︁</sup> _j∈U_<sup>_|xj|_and</sup> **x** _|A_ := ( _xj_ ) _j∈A_ ; for **p** = ( _pj_ ) _j∈U ∈_ R<sup>_U_</sup> _≥_ 0<sup>and</sup><sup>_S⊆U_, write</sup><sup>_p_(</sup><sup>_S_) :=∑︁</sup> _j∈S_<sup>_pj_with</sup><sup>_p_(</sup><sup>_∅_) := 0.For a finite</sup> set Ω, write ∆(Ω) for the simplex of probability distributions on Ω, _ν_ ( _x_ ) or _νx_ for Pr _X∼ν_ [ _X_ = _x_ ], _δx ∈_ ∆(Ω) for the point mass at _x ∈_ Ω, and Unif(Ω) for the uniform distribution on nonempty Ω. Write Bern( _q_ ) for _q ∈_ [0 _,_ 1] and Bin( _n, q_ ) for the Bernoulli and binomial laws. 

**Combinatorial prophet inequalities with static anonymous item prices.** Let _M_ = [ _m_ ] with _m ≥_ 1 be a set of indivisible items and [ _n_ ] with _n ≥_ 1 be a set of buyers. Buyers draw independent valuations _v_ = ( _v_ 1 _, . . . , vn_ ) _∼ D_ =<sup>∏︁</sup><sup>_n_</sup> _i_ =1<sup>_Di_,whereeach</sup><sup>_Di_isafinitelysupported</sup> distribution on _C_ sub( _M_ ). Write OPT( _v_ ) := max<sup>∑︁</sup><sup>_n_</sup> _i_ =1<sup>_vi_(</sup><sup>_Ai_)overtuples(</sup><sup>_A_1</sup><sup>_, . . . , An_)ofpairwise</sup> disjoint subsets of _M_ . Under static anonymous item prices **p** _∈_ R<sup>_M_</sup> _≥_ 0<sup>andanarrivalorder1</sup><sup>_, . . . , n_,</sup> arriving buyer _i_ facing remaining items _Ri_ := _M \_<sup>⋃︁</sup> _k<i_<sup>_Bk_selectsautility-maximizingbundle</sup> _Bi ∈_ arg max _B⊆Ri_ ( _vi_ ( _B_ ) _− p_ ( _B_ )) under a fixed tie-breaking rule, yielding social welfare<sup>∑︁</sup> _i_<sup>_n_</sup> =1<sup>_vi_(</sup><sup>_Bi_).</sup> Allowing **p** to be random but drawn independently of _v_ does not help: the expected welfare is then an average of the expected welfare of fixed price vectors, so our lower bounds also hold for such randomized prices. 

### **1.2 Main Results** 

For every integer _m ≥_ 1, define 



<!-- Start of picture text -->
⎧⎪⎪4 m if 1  ≤ m ≤ 4 ,<br>α ( m ) := ⎨⎪⎪ 3 ⌈︁log2 ⌈ log2(2 log2 m ) ⌉ ⌉ if m ≥ 5 , (1.1)<br>⎩ 1  − 1 /m<br><!-- End of picture text -->

so _α_ ( _m_ ) _≥_ 4 for all _m ≥_ 1 and _α_ ( _m_ ) = (3 + _o_ (1)) log2 log2 log2 _m_ as _m →∞_ . 

**Theorem 1.2** (Upper bound for subadditive prophet inequalities) **.** _For any n, m ≥_ 1 _and any finitely supported product distribution D_ =<sup>∏︁</sup><sup>_n_</sup> _i_ =1<sup>_DionC_sub([</sup><sup>_m_])</sup><sup>_,undereveryfixedbuyerarrival_</sup> 

3 

_order and tie-breaking rule, there exist static anonymous item prices_ **p** _∈_ R<sup>_m_</sup> _≥_ 0<sup>_achievingexpected_</sup> _social welfare at least_ 



<!-- Start of picture text -->
1 1<br>[︁OPT( v )]︁ = Ω E v∼D [︁OPT( v )]︁ .<br>α ( m ) E v∼D (︃ log log log  m )︃<br><!-- End of picture text -->

Our second main result shows that Theorem 1.2 is nearly tight, up to a log log log log _m_ factor: no static anonymous item prices achieve a competitive ratio better than Ω(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ), even with _n_ = 2 buyers. 

**Theorem 1.3** (Nearly matching lower bound for static anonymous item prices) **.** _For all sufficiently large m, there exists a finitely supported product distribution D_ = _D_ 1 _× D_ 2 _on C_ sub([ _m_ ]) _, with D_ 2 _deterministic and_ E[OPT( _v_ )] _>_ 0 _, such that under the fixed arrival order_ 1 _,_ 2 _and even under favorable tie-breaking, every static anonymous item price vector_ **p** _∈_ R<sup>_m_</sup> _≥_ 0<sup>_yieldsexpectedsocial_</sup> _welfare at most O_ (log<sup>(4)</sup> _m/_ log<sup>(3)</sup> _m_ ) E[OPT( _v_ )] _._ 

_Remark_ 1.4 (Adaptive arrival orders) _._ The instance in Theorem 1.3 relies on the fixed arrival order: a mechanism that could choose the order would post zero prices and let Buyer 2 arrive first. A symmetrized construction with _n_ = Θ(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ) buyers, in which each buyer values her own block of items highly and acts as a blocker on every other block, extends the lower bound to this setting. Namely, every static anonymous item price vector yields expected social welfare at most _O_ (log<sup>(4)</sup> _m/_ log<sup>(3)</sup> _m_ ) E[OPT( _v_ )], even if the mechanism chooses the arrival order adaptively and at random, allows buyers to opt out, and breaks ties favorably (Theorem A.2 in Appendix A). 

**Revenue maximization.** Our results also yield nearly tight bounds for Bayesian revenue maximization with simple mechanisms. In the independent-items model of Rubinstein and Weinberg [36] and Cai and Zhao [9], each buyer has a subadditive valuation that depends on a private type drawn independently across buyers and items, and Rev( _D_ ) denotes the optimal revenue of a Bayesian incentive-compatible, interim individually rational mechanism. Cai and Zhao showed that the better of two simple dominant-strategy incentive-compatible mechanisms obtains an Ω(1 _/_ log _m_ ) fraction of Rev( _D_ ): a _rationed sequential posted-price mechanism_ , which sells at most one item to each buyer at personalized item prices, and an _anonymous sequential posted-price mechanism with entry fees_ , which combines static anonymous item prices with personalized entry fees. DKL improved this fraction to Ω(1 _/_ log log _m_ ). Let PostRev( _D_ ) and APostEnRev( _D_ ) denote the optimal revenue of these two families; Appendix A.2 gives the precise definitions. 

**Theorem 1.5** (Revenue of simple mechanisms; informal version of Theorems A.3 and A.4) **.** _For buyers with subadditive valuations over m independent items, the following hold._ 

_(1) For every number of buyers and every prior D,_ 



<!-- Start of picture text -->
Rev( D )  ≤ O (log log log  m )  ·  max(︁PostRev( D ) ,  APostEnRev( D ))︁ .<br><!-- End of picture text -->



<!-- Start of picture text -->
(2) For all sufficiently large m, there is an instance with n  = Θ(log (3) m/  log (4) m ) buyers on which<br><!-- End of picture text -->



<!-- Start of picture text -->
log (4) m<br>max(︁PostRev( D ) ,  APostEnRev( D ))︁ ≤ O Rev( D ) ,<br>(︄ log (3) m )︄<br><!-- End of picture text -->

_even if both mechanisms may be randomized and adaptive._ 

Appendix A.2 formally defines the randomized and adaptive versions of both mechanisms. The number of buyers in part (2) is necessary up to a constant factor (Remark A.5). In contrast, simultaneous auctions with entry fees, which are not dominant-strategy incentive compatible, obtain a constant fraction of Rev( _D_ ) in Bayes–Nash equilibrium [6]. 

4 

### **1.3 Technical Overview** 

We sketch the proofs of Theorems 1.2 and 1.3, which are given in full in Sections 2 and 3, respectively. We do not sketch the extensions in Remark 1.4 and Theorem 1.5; their proofs, deferred to Appendix A, build on the same two constructions. 

**Reduction to a zero-sum game.** Following DKL, our upper bound analyzes a completeinformation zero-sum game played on a single subadditive valuation _v_ over a set _U_ of _m_ items. For a vector **q** _∈_ [0 _,_ 1]<sup>_U_</sup> of marginal caps, let ∆( **q** ) be the set of distributions over bundles _S ⊆ U_ with Pr[ _j ∈ S_ ] _≤ qj_ for every item _j_ , and for _c >_ 0 write **q**<sup>_c_</sup> for the coordinatewise power. In DKL’s zero-sum game, a maximizer chooses _λ ∈_ ∆( **q** ), a minimizer chooses _µ ∈_ ∆( **q** ), and the payoff is the expected value of the maximizer’s bundle outside the minimizer’s: 



<!-- Start of picture text -->
gv ( q ) := λ max ∈ ∆( q ) µ∈ min ∆( q ) E S∼λ, T ∼µ [︁ v ( S \ T )]︁ , G ( v ) := q ∈ max[0 , 1] U gv ( q ) .<br><!-- End of picture text -->

By LP duality and a ghost-sample argument [18, 15], a bound _G_ ( _v_ ) _≥ v_ ( _U_ ) _/ρ_ for every subadditive _v_ on _m_ items yields a _ρ_ -competitive prophet inequality with static anonymous item prices (Proposition 2.2). DKL conjectured that _G_ ( _v_ ) = Ω( _v_ ( _U_ )), which would give a constant factor. 

**DKL’s argument: doubling the exponent.** For a cap vector **a** _∈_ [0 _,_ 1]<sup>_U_</sup> , let _fv_ ( **a** ) := max _λ∈_ ∆( **a** ) E _S∼λ_ [ _v_ ( _S_ )] be the largest expected value of a random bundle whose item marginals are capped by **a** . DKL’s bound rests on a single step: for _S ∼ λ ∈_ ∆( **a** ) and an independent best response _T ∼ µ ∈_ ∆( **a** ), we have E[ _v_ ( _S \ T_ )] _≤ gv_ ( **a** ) _≤ G_ ( _v_ ), while _S ∩ T_ has marginals at most **a**<sup>2</sup> , so subadditivity gives _fv_ ( **a** ) _≤ fv_ ( **a**<sup>2</sup> ) + _G_ ( _v_ ). We say that going from **a** to **a**<sup>_B_</sup> costs _C G_ ( _v_ ) if _fv_ ( **a** ) _≤ fv_ ( **a**<sup>_B_</sup> ) + _C G_ ( _v_ ), and write H( _B, C_ ) for the statement that this holds for every **a** _∈_ [0 _,_ 1]<sup>_U_</sup> . The single step gives H(2 _,_ 1), and applying a transition twice gives H( _B, C_ ) = _⇒_ H( _B_<sup>2</sup> _,_ 2 _C_ ): squaring the exponent doubles the cost. Starting from caps<sup><u>1</u></sup> 2<sup>,where</sup><sup>_fv_(</sup><sup><u>1</u></sup> 2<sup>)</sup><sup>_≥v_(</sup><sup>_U_)</sup><sup>_−_2</sup><sup>_G_(</sup><sup>_v_),and</sup> stopping at caps of at most _m_ <u>1</u><sup><u>2</u>,whereaunionboundgives</sup><sup>_fv≤_</sup> _m_<sup><u>1</u></sup><sup>_v_(</sup><sup>_U_),requiresanexponentof</sup> 2 log2 _m_ and hence costs Θ(log log _m_ ) _G_ ( _v_ ), so _G_ ( _v_ ) = Ω( _v_ ( _U_ ) _/_ log log _m_ ). 

**The equal-marginals barrier.** Starting from the equal vector (<sup><u>1</u></sup> 2<sup>_, . . . ,_</sup><sup><u>1</u></sup> 2<sup>),squaringkeepsthe</sup> caps equal, so DKL’s argument only ever plays the game at equal caps. It therefore remains valid if _G_ ( _v_ ) is replaced by the smaller quantity _G_ eq( _v_ ) := max _q∈_ [0 _,_ 1] _gv_ ( _q, . . . , q_ ), and for this quantity log log _m_ is unavoidable: DKL showed that some subadditive _v_ have _G_ eq( _v_ ) = _O_ ( _v_ ( _U_ ) _/_ log log _m_ ). Any argument that remains valid with _G_ eq in place of _G_ , in particular any argument that only plays the game at equal caps, is thus stuck at _O_ (log log _m_ ); to do better, one must truly use that _G_ ( _v_ ) maximizes _gv_ over unequal caps as well. 

**Squaring the exponent with unequal marginals.** Our main technical step improves DKL’s doubling to H( _B, C_ ) = _⇒_ H( _B_<sup>2</sup> _, C_ + 3) (Lemma 2.3): if going from **a** to **a**<sup>_B_</sup> costs _C G_ ( _v_ ) for _every_ **a** _∈_ [0 _,_ 1]<sup>_U_</sup> , then going from **a** to **a**<sup>_B_2</sup> costs only ( _C_ + 3) _G_ ( _v_ ). The cost now grows by an additive constant, rather than doubling, each time the exponent squares, so reaching an exponent of 2 log2 _m_ costs only _O_ (log log log _m_ ) _G_ ( _v_ ) (Theorem 2.4). 

The idea is to perform the transitions **a** _→_ **a**<sup>_B_</sup> and **a**<sup>_B_</sup> _→_ **a**<sup>_B_2</sup> simultaneously on two complementary groups of items, rather than one after the other (Figure 1). We draw _T_ from a minimax-optimal minimizing distribution _µ ∈_ ∆( **a**<sup>_B_</sup> ) and, at cost _G_ ( _v_ ), thin the items in _T_ with an independent copy _T_ 1 _∼ µ_ , so that items in _T_ have conditional cap _a_<sup>_B_</sup> _j_<sup>+1</sup> while items outside _T_ keep cap _aj_ . A single application of the induction hypothesis at this two-regime vector **b** ( _T_ ), conditioned on _T_ , 

5 

costs _C G_ ( _v_ ) and lowers the caps to _a_<sup>_B_</sup> _j_<sup>outside</sup><sup>_T_and</sup><sup>_aB_</sup> _j_<sup>2+</sup><sup>_B_</sup> inside _T_ . Items outside _T_ now have cap _a_<sup>_B_</sup> _j_<sup>,whichisexactlytheregimeinwhichminimaxoptimalityof</sup><sup>_µ_letsusdiscardthematcost</sup> 2 _G_ ( _v_ ), and the surviving items in _T_ have unconditional cap at most Pr[ _j ∈ T_ ] _· a_<sup>_B_</sup> _j_<sup>2+</sup><sup>_B_</sup> _≤ a_<sup>_B_</sup> _j_<sup>2+2</sup><sup>_B_</sup> . Since **b** ( _T_ ) is unequal even when **a** is equal, the argument charges the game at unequal caps, as the barrier above requires. 

**Lower bound: a two-buyer blocking pair.** For the lower bound in Section 3, with _t_ = Θ(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ), we construct a two-buyer blocking pair ( _v_ 1 _, v_ 2) on [ _m_ ] in which a low-value random Buyer 1 with _v_ 1 _∈_ [1 _,_ 4<sup><u>5</u>]buysabundlethatspoilseveryaffordableleftoverforahigh-value</sup> deterministic Buyer 2 with _v_ 2([ _m_ ]) = _t_ + 1. Buyer 2’s valuation is the truncated set-cover number over valid leftovers. 

**Ruling out small covers.** To rule out _t_ -covers across 2<sup>Θ(</sup><sup>_t_log</sup><sup>_t_)</sup> squaring price scales, we attach random multi-scale chains to vertices of a finite directed graph of girth _> t_ in which every small vertex set shares a common out-neighbor; any candidate _t_ -cover induces a DAG whose topological ordering forces a forbidden backward edge from a jumping chain. 

**Blocking without seeing the prices.** To let a blind, utility-maximizing Buyer 1 execute this blocking without seeing the prices in advance, we pair a fresh random signal chain, whose purchased slices empirically detect active vertices, with vertex pools of random payoff chains whose surpluses concentrate around a vertex-independent mean. 

**Consequences for the game.** Theorem 2.4 shows that _G_ ( _v_ ) _≥ v_ ( _U_ ) _/α_ ( _m_ ) for every subadditive _v_ , which yields Theorem 1.2 via Proposition 2.2. Conversely, combining Theorem 1.3 with Proposition 2.2 shows that some subadditive _v_ has _v_ ( _U_ ) _/G_ ( _v_ ) = Ω(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ) (Corollary 2.5). This refutes DKL’s conjecture and determines the worst-case ratio _v_ ( _U_ ) _/G_ ( _v_ ) up to a log<sup>(4)</sup> _m_ factor. 

## **2 The** _O_ (log log log _m_ ) **Bound for the Unequal-Marginals Game** 

In this section we prove Theorem 1.2. We first define DKL’s unequal-marginals game formally and recall how lower bounds on its value yield static anonymous item prices (Section 2.1). We then present DKL’s _O_ (log log _m_ ) argument, which doubles the exponent of the marginals at each step (Section 2.2), and explain why log log _m_ is unavoidable for any argument that remains valid when the game is restricted to equal marginals (Section 2.3). Finally, we show that once the argument plays the game at unequal marginal vectors, the induction can be made significantly more efficient (Section 2.4), yielding the _O_ (log log log _m_ ) bound (Section 2.5). 

### **2.1 The Unequal-Marginals Game and LP Duality** 

For a finite ground set _U_ of size _|U |_ = _m ≥_ 1, a distribution _ν ∈_ ∆(2<sup>_U_</sup> ), and an item _j ∈ U_ , write _qj_ ( _ν_ ) := Pr _S∼ν_ [ _j ∈ S_ ] =<sup>∑︁</sup> _S∋j_<sup>_νS_.Givenamarginalcapvector</sup><sup>**q**=(</sup><sup>_qj_)</sup><sup>_j∈U∈_[0</sup><sup>_,_1]</sup><sup>_U_,definethe</sup> nonempty, compact marginal-constrained polytope 



<!-- Start of picture text -->
∆ U ( q ) = ∆( q ) := {︁ ν ∈ ∆(2 U ) :  qj ( ν )  ≤ qj for all j ∈ U }︁ ,<br><!-- End of picture text -->

with ∆ _∅_ ( **q** _|∅_ ) := _{δ∅}_ . For any _v ∈C_ sub( _U_ ), define DKL’s zero-sum _unequal-marginals game_ [15]: 



<!-- Start of picture text -->
gv ( q ) := λ max ∈ ∆( q ) µ∈ min ∆( q ) E S∼λ, T ∼µ [︁ v ( S \ T )]︁ , G ( v ) := q ∈ max[0 , 1] U gv ( q ) .<br><!-- End of picture text -->

6 

Write ∆( _q_ ) and _gv_ ( _q_ ) at the uniform vector ( _q, . . . , q_ ) _∈_ [0 _,_ 1]<sup>_U_</sup> , and for _c >_ 0 write **q**<sup>_c_</sup> := ( _qj_<sup>_c_)</sup><sup>_j∈U_with</sup> 0<sup>_c_</sup> := 0. By von Neumann’s minimax theorem, _gv_ ( **q** ) equals min _µ∈_ ∆( **q** ) max _λ∈_ ∆( **q** ) E _S∼λ, T ∼µ_ [ _v_ ( _S\T_ )], so there exists a _minimax-optimal minimizing distribution µ ∈_ ∆( **q** ) satisfying E _S∼λ, T ∼µ_ [ _v_ ( _S \ T_ )] _≤ gv_ ( **q** ) for every independent _S ∼ λ ∈_ ∆( **q** ). Moreover, independent Bernoulli thinning between **q** and **q**<sup>_′_</sup> gives _|gv_ ( **q** ) _− gv_ ( **q**<sup>_′_</sup> ) _| ≤ v_ ( _U_ ) _∥_ **q** _−_ **q**<sup>_′_</sup> _∥_ 1: picking an optimal maximizer _λ ∈_ ∆( **q** ) for _gv_ ( **q** ) and an optimal minimizer _µ_<sup>_′_</sup> _∈_ ∆( **q**<sup>_′_</sup> ) for _gv_ ( **q**<sup>_′_</sup> ), independently retaining each _j ∈ S ∼ λ_ with probability min(1 _, qj_<sup>_′/qj_),or1if</sup><sup>_qj_= 0,yields</sup><sup>_S_˜withlawin∆(</sup><sup>**q**</sup><sup>_′_)andPr[ ˜</sup><sup>_S̸_=</sup><sup>_S_]</sup><sup>_≤_∑︁</sup> _j_<sup>(</sup><sup>_qj−q_</sup> _j_<sup>_′_)+,</sup> while independently retaining each _j ∈ T_<sup>_′_</sup> _∼ µ_<sup>_′_</sup> with probability min(1 _, qj/qj_<sup>_′_),or1if</sup><sup>_q_</sup> _j_<sup>_′_= 0,yields</sup> _T_ ˜ with law in ∆( **q** ) and Pr[ ˜ _T̸_ = _T_<sup>_′_</sup> ] _≤_<sup>∑︁</sup> _j_<sup>(</sup><sup>_q_</sup> _j_<sup>_′−qj_)+.Thus</sup><sup>_gv_(</sup><sup>**q**)</sup><sup>_−gv_(</sup><sup>**q**</sup><sup>_′_)</sup><sup>_≤_E[</sup><sup>_v_(</sup><sup>_S \T_˜)</sup><sup>_−v_(</sup><sup>_S_˜</sup><sup>_\T ′_)]</sup><sup>_≤_</sup> _v_ ( _U_ ) Pr[ _S_<sup>˜</sup> _̸_ = _S_ or _T_<sup>˜</sup> _̸_ = _T_<sup>_′_</sup> ] _≤ v_ ( _U_ ) _∥_ **q** _−_ **q**<sup>_′_</sup> _∥_ 1, so _G_ ( _v_ ) is attained on [0 _,_ 1]<sup>_U_</sup> . 

Strong LP duality turns lower bounds on _G_ ( _v_ ) into static item prices. 

**Lemma 2.1** (LP duality between _G_ ( _v_ ) and static item prices [15]) **.** _For every v ∈C_ sub( _U_ ) _and_ **q** _∈_ [0 _,_ 1]<sup>_U_</sup> _, there exist item prices_ **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>_andλ ∈_∆(</sup><sup>**q**)</sup><sup>_suchthat_</sup> 



<!-- Start of picture text -->
p ( T ) + ∑︂ λS (︁ v ( S \ T )  − p ( S ))︁ ≥ gv ( q ) for all T ⊆ U. (2.1)<br>S⊆U<br><!-- End of picture text -->

Inequality (2.1) follows by taking the LP dual of the adversary’s minimization over _µ ∈_ ∆( **q** ) as in [15]. Applying Lemma 2.1 to the expected offline-optimal valuation _V_<sup>¯</sup> ( _A_ ) := E _v∼D_ [︁∑︁ _in_ =1<sup>_vi_(</sup><sup>_Oi_(</sup><sup>_v_)</sup><sup>_∩_</sup> _A_ )]︁ _∈C_ sub( _M_ ), where ( _O_ 1( _v_ ) _, . . . , On_ ( _v_ )) is a fixed offline-optimal allocation, and combining it with the ghost-sample decoupling of [18, 15] turns any uniform lower bound on _G_ ( _·_ ) directly into static anonymous item prices for combinatorial prophet inequalities. **Proposition 2.2** (From _G_ ( _·_ ) to prophet welfare [18, 15]) **.** _If m ≥_ 1 _and ρ ≥_ 1 _satisfy G_ ( _v_ ) _≥ v_ ([ _m_ ]) _/ρ for every v ∈C_ sub([ _m_ ]) _, then for every n ≥_ 1 _, every finitely supported product distribution D_ =<sup>∏︁</sup><sup>_n_</sup> _i_ =1<sup>_DionC_sub([</sup><sup>_m_])</sup><sup>_,everyfixedbuyerarrivalorder,andeverytie-breakingrule,thereexist_</sup> _static anonymous item prices_ **p** _∈_ R<sup>_m_</sup> _≥_ 0<sup>_achievingexpectedwelfareatleast_</sup> _ρ_<sup><u>1</u>E</sup><sup>_v∼D_[OPT(</sup><sup>_v_)]</sup><sup>_._</sup> 

In particular, Theorem 1.2 follows from Theorem 2.4 below via Proposition 2.2. 

### **2.2 DKL’s Argument: Doubling the Exponent** 

Let _U_ be a finite set of _|U |_ = _m ≥_ 1 items and fix _v ∈C_ sub( _U_ ). Since _v_ is fixed for the rest of this section, we drop it from the notation and write _g_ ( **q** ) := _gv_ ( **q** ) and _G_ := _G_ ( _v_ ) = max **q** _∈_ [0 _,_ 1] _U g_ ( **q** ), and, for a marginal vector **a** _∈_ [0 _,_ 1]<sup>_U_</sup> , 



<!-- Start of picture text -->
f ( a ) := λ max ∈ ∆( a ) E S∼λ [︁ v ( S )]︁<br><!-- End of picture text -->

for the largest expected value of a random bundle whose item marginals are capped by **a** . The maximum is attained because ∆( **a** ) is a nonempty compact polytope and the objective is linear in _λ_ , and _f_ is monotone because ∆( **a** ) _⊆_ ∆( **a**<sup>_′_</sup> ) whenever **a** _≤_ **a**<sup>_′_</sup> coordinatewise. As for _g_ , we write _f_ ( _a_ ) at the uniform vector ( _a, . . . , a_ ). 

Our goal is to prove _G ≥ v_ ( _U_ ) _/α_ ( _m_ ) = Ω( _v_ ( _U_ ) _/_ log log log _m_ ). 

DKL’s _O_ (log log _m_ ) bound [15] rests on a single step that is valid for every marginal vector **a** _∈_ [0 _,_ 1]<sup>_U_</sup> . Given any random bundle _S ∼ λ ∈_ ∆( **a** ), pick a best-response _µ ∈_ ∆( **a** ) minimizing E _S∼λ, T ∼µ′_ [ _v_ ( _S \T_ )] over _µ_<sup>_′_</sup> _∈_ ∆( **a** ) and draw _T ∼ µ_ independently of _S_ . Feasibility of _λ_ in _g_ ( **a** ) gives E[ _v_ ( _S \T_ )] _≤ g_ ( **a** ), while independence gives Pr[ _j ∈ S ∩T_ ] = Pr[ _j ∈ S_ ] Pr[ _j ∈ T_ ] _≤ a_<sup>2</sup> _j_<sup>, so</sup><sup>_S′_:=</sup><sup>_S∩T_</sup> 

7 

has law in ∆( **a**<sup>2</sup> ) and subadditivity _v_ ( _S_ ) _≤ v_ ( _S \ T_ ) + _v_ ( _S ∩ T_ ) yields E[ _v_ ( _S_ )] _≤_ E[ _v_ ( _S_<sup>_′_</sup> )] + _g_ ( **a** ). Choosing _λ_ to attain _f_ ( **a** ) gives 



<!-- Start of picture text -->
f ( a )  ≤ f ( a 2 ) +  g ( a )  ≤ f ( a 2 ) +  G for every a ∈ [0 ,  1] U . (2.2)<br><!-- End of picture text -->

When _m ≥_ 5 and _v_ ( _U_ ) = 1, which we may assume since scaling _v_ by _c >_ 0 scales _f_ , _g_ , and _G_ by _c_ , two boundary inequalities complete the argument. At the top, playing _λ_ 0 :=<sup><u>1</u></sup> 2<sup>_δU_+</sup><sup><u>1</u></sup> 2<sup>_δ∅∈_∆(</sup><sup><u>1</u></sup> 2<sup>)</sup> against a best-response _µ_ 0 _∈_ ∆(<sup><u>1</u></sup> 2<sup>)gives</sup><sup><u>1</u></sup> 2<sup>E</sup><sup>_T_0</sup><sup>_∼µ_0[</sup><sup>_v_(</sup><sup>_U\T_0)]</sup><sup>_≤g_(</sup><sup><u>1</u></sup> 2<sup>)since</sup><sup>_v_(</sup><sup>_∅_)=0.</sup> Setting _S_ 0 := _T_ 0 _∼ µ_ 0 _∈_ ∆(<sup><u>1</u></sup> 2<sup>)andusing1 =</sup><sup>_v_(</sup><sup>_U_)</sup><sup>_≤v_(</sup><sup>_U\ T_0) +</sup><sup>_v_(</sup><sup>_T_0)thereforeyields</sup> 



<!-- Start of picture text -->
1  ≤ E[︁ v ( S 0)]︁ + 2  g ( 12 )  ≤ f ( 1 2 ) + 2  g ( 1 2 ) . (2.3)<br><!-- End of picture text -->

At the bottom, setting _qk_ := (<sup><u>1</u></sup> 2<sup>)2</sup><sup>_k_for</sup><sup>_k≥_0and</sup><sup>_L_:=</sup><sup>_⌈_log2(2 log2</sup><sup>_m_)</sup><sup>_⌉_gives2</sup><sup>_L≥_2 log2</sup><sup>_m_and</sup> hence _qL ≤ m_ <u>1</u><sup><u>2</u>.Normalization</sup><sup>_v_(</sup><sup>_∅_)=0,monotonicity</sup><sup>_v≤_1,andaunionboundthengive</sup> E[ _v_ ( _S_<sup>_′_</sup> )] _≤_ Pr[ _S_<sup>_′̸_</sup> = _∅_ ] _≤_<sup>∑︁</sup> _j∈U_<sup>Pr[</sup><sup>_j∈S′_]</sup><sup>_≤m ·_</sup> _m_ <u>1</u><sup><u>2</u>forevery</sup><sup>_S′∼ν∈_∆(</sup><sup>_qL_),thatis,</sup> 



<!-- Start of picture text -->
f ( qL )  ≤ 1 (2.4)<br>m .<br><!-- End of picture text -->

**The induction.** For an integer _B ≥_ 1 and a real _C ≥_ 0, we say that going from marginal **a** to **a**<sup>_B_</sup> costs _C G_ if 



<!-- Start of picture text -->
f ( a )  ≤ f ( a B ) +  C G, (2.5)<br><!-- End of picture text -->

that is, every random bundle with marginals capped by **a** can be traded for one with marginals capped by **a**<sup>_B_</sup> while losing at most _C G_ in expected value. Let H( _B, C_ ) be the statement that (2.5) holds for every marginal vector **a** _∈_ [0 _,_ 1]<sup>_U_</sup> . By (2.2), H(2 _,_ 1) holds. DKL’s argument rests on the fact that costs add up under composition: if H( _B, C_ ) holds, then applying (2.5) at **a** and then at **a**<sup>_B_</sup> gives _f_ ( **a** ) _≤ f_ ( **a**<sup>_B_</sup> ) + _C G ≤ f_ ( **a**<sup>_B_2</sup> ) + 2 _C G_ for every **a** _∈_ [0 _,_ 1]<sup>_U_</sup> , that is, 



<!-- Start of picture text -->
H( B, C ) = ⇒ H( B 2 ,  2 C ) . (2.6)<br><!-- End of picture text -->

**Why this gives** _O_ (log log _m_ ) **.** Squaring the exponent in (2.6) doubles the cost, so the ratio _C/_ log2 _B_ never improves. Starting from H(2 _,_ 1), we obtain H(2<sup>2</sup><sup>_r_</sup> _,_ 2<sup>_r_</sup> ) for every _r ≥_ 0, and composing (2.2) with itself gives more generally H(2<sup>_k_</sup> _, k_ ) for every _k ≥_ 0: the cost of a transition is the logarithm of its exponent. Connecting the two boundary inequalities requires lowering the caps from<sup><u>1</u></sup> 2<sup>toatmost</sup> _m_ <u>1</u><sup><u>2</u>,thatis,anexponentofatleast2 log2</sup><sup>_m_,andthereforecostsabout</sup> log2(2 log2 _m_ ) = Θ(log log _m_ ) multiples of _G_ . Concretely, telescoping (2.2) over the equal vectors _q_ 0 =<sup><u>1</u></sup> 2<sup>_, q_1</sup><sup>_, . . . , qL−_1,forwhich</sup><sup>_qk_+1=</sup><sup>_q_</sup> _k_<sup>2,andcombiningwith(2.3)and(2.4)gives</sup> 



<!-- Start of picture text -->
L− 1<br>1  ≤ f ( 2 1 ) + 2  g ( 1 2 )  ≤ f ( qL ) + 2  g ( q 0) + ∑︂ g ( qk )  ≤ m 1 + ( L  + 2)  G, (2.7)<br>k =0<br><!-- End of picture text -->

hence _G ≥_ (1 _− m_<sup><u>1</u>)</sup><sup>_/_(</sup><sup>_L_+ 2),i.e.,</sup><sup>_G_= Ω(</sup><sup>_v_(</sup><sup>_U_)</sup><sup>_/_log log</sup><sup>_m_)afterundoingthenormalization.Upto</sup> notation, (2.7) is DKL’s telescoping argument [15]. 

### **2.3 The Equal-Marginals Barrier** 

Although (2.2) and (2.6) hold for all marginal vectors, DKL’s proof only uses them at equal ones: starting from the uniform vector (<sup><u>1</u></sup> 2<sup>_, . . . ,_</sup><sup><u>1</u></sup> 2<sup>),squaringkeepsthemarginalsequal,andeverygame</sup> 

8 

value in (2.7) is taken at an equal vector ( _qk, . . . , qk_ ). Consequently, the argument remains valid if _G_ is replaced by the smaller quantity 



<!-- Start of picture text -->
G eq := q max ∈ [0 , 1] g ( q )  ≤ G,<br><!-- End of picture text -->

the value of the game when the caps are restricted to be equal. More precisely, if (2.5) holds for all equal marginal vectors with _G_ eq in place of _G_ , then the same composition shows that it holds with exponent _B_<sup>2</sup> and cost 2 _C G_ eq, and (2.7) gives (1 _− m_<sup><u>1</u>)</sup><sup>_v_(</sup><sup>_U_)</sup><sup>_≤_(</sup><sup>_L_+ 2)</sup><sup>_G_eqfor</sup><sup>_m ≥_5.</sup> For _G_ eq, the factor log log _m_ is unavoidable: DKL [15] showed that there are valuations _v ∈ C_ sub( _U_ ) with _v_ ( _U_ ) _>_ 0 for which _G_ eq = _O_ ( _v_ ( _U_ ) _/_ log log _m_ ). In terms of the telescoping sum (2.7), on such a valuation, normalized to _v_ ( _U_ ) = 1, each drop _f_ ( _qk_ ) _− f_ ( _qk_ +1) _≤ g_ ( _qk_ ) is only _O_ (1 _/_ log log _m_ ), while the total drop _f_ (<sup><u>1</u></sup> 2<sup>)</sup><sup>_−f_(</sup><sup>_qL_)isatleast</sup><sup><u>1</u></sup> 2<sup>_−_</sup> _m_<sup><u>1</u>because</sup><sup>_λ_0</sup><sup>_∈_∆(</sup> 2<sup><u>1</u>)gives</sup><sup>_f_(</sup><sup><u>1</u></sup> 2<sup>)</sup><sup>_≥_</sup><sup><u>1</u></sup> 2<sup>.Thevalueof</sup> the best capped bundle thus decays gradually across all _L_ = Θ(log log _m_ ) doubly exponential scales, and paying for this decay with game values at equal marginals requires Ω(log log _m_ ) of them. Hence any argument that remains valid with _G_ replaced by _G_ eq, in particular any argument that only plays the game at equal marginal vectors, is stuck at _O_ (log log _m_ ). To go beyond log log _m_ , an argument must truly use that _G_ is the maximum of the max-min value _g_ ( **q** ) over all marginal vectors **q** , including unequal ones: it has to charge the game at unequal vectors, where _g_ ( **q** ) can exceed _G_ eq. 

### **2.4 Exponent Squaring via Unequal Marginals** 

Our main technical step improves DKL’s doubling (2.6) to 



<!-- Start of picture text -->
H( B, C ) = ⇒ H( B 2 , C  + 3) for every integer B ≥ 2 and real C ≥ 0<br><!-- End of picture text -->

(Lemma 2.3): if going from **a** to **a**<sup>_B_</sup> costs _C G_ for every **a** _∈_ [0 _,_ 1]<sup>_U_</sup> , then going from **a** to **a**<sup>_B_2</sup> costs only an additional 3 _G_ , rather than another _C G_ . The cost now grows by an additive constant, rather than doubling, each time the exponent squares, so reaching an exponent of 2 log2 _m_ costs only _O_ (log log log _m_ ) _G_ (Theorem 2.4). **Idea: two transitions in parallel.** The doubling (2.6) performs the transitions **a** _→_ **a**<sup>_B_</sup> and **a**<sup>_B_</sup> _→_ **a**<sup>_B_2</sup> one after the other on all items, paying _C G_ twice. Lemma 2.3 performs them simultaneously on two complementary groups of items, determined by a draw _T_ from a minimaxoptimal minimizing distribution _µ ∈_ ∆( **a**<sup>_B_</sup> ). After a thinning step that costs _G_ , the items in _T_ have conditional cap _a_<sup>_B_</sup> _j_<sup>+1</sup> _≤ a_<sup>_B_</sup> _j_<sup>andundergothesecondtransition,whiletheitemsoutside</sup><sup>_T_keepcap</sup> _aj_ and undergo the first. A single application of the induction hypothesis, conditioned on _T_ , moves both groups at once at cost _C G_ . Afterwards the items outside _T_ have cap _a_<sup>_B_</sup> _j_<sup>,whichisexactlythe</sup> regime in which minimax optimality of _µ_ lets us discard them at cost 2 _G_ , and the surviving items in _T_ have unconditional cap at most Pr[ _j ∈ T_ ] _· a_<sup>_B_</sup> _j_<sup>2+</sup><sup>_B_</sup> _≤ a_<sup>_B_</sup> _j_<sup>2+2</sup><sup>_B_</sup> . 

**Why this escapes DKL’s lower bound.** Even when **a** is equal, the induction hypothesis is applied at the unequal vector **b** ( _T_ ), so the unrolled recursion charges the game at unequal vectors. Unlike DKL’s argument, ours therefore does not remain valid with _G_ eq in place of _G_ , and by Section 2.3 it could not: on DKL’s tight instances, Theorem 2.4 gives _G ≥ v_ ( _U_ ) _/α_ ( _m_ ) while _G_ eq = _O_ ( _v_ ( _U_ ) _/_ log log _m_ ). 

9 

**Lemma 2.3** (Exponent-squaring induction step) **.** _Let B ≥_ 2 _be an integer and C ≥_ 0 _, and suppose that_ H( _B, C_ ) _holds, that is, f_ ( **b** ) _≤ f_ ( **b**<sup>_B_</sup> ) + _C G for every_ **b** _∈_ [0 _,_ 1]<sup>_U_</sup> _. Then for every_ **a** _∈_ [0 _,_ 1]<sup>_U_</sup> _,_ 

_f_ ( **a** ) _≤ f_ ( **a**<sup>_B_2+2</sup><sup>_B_</sup> ) + ( _C_ + 3) _G ≤ f_ ( **a**<sup>_B_2</sup> ) + ( _C_ + 3) _G._ 

_In particular,_ H( _B_<sup>2</sup> _, C_ + 3) _holds._ 

_Proof._ Fix **a** _∈_ [0 _,_ 1]<sup>_U_</sup> , let _λ ∈_ ∆( **a** ) attain _f_ ( **a** ), and let _µ ∈_ ∆( **a**<sup>_B_</sup> ) be a _minimax-optimal_ minimizing distribution for _g_ ( **a**<sup>_B_</sup> ) _≤ G_ , so Pr _T ∼µ_ [ _j ∈ T_ ] _≤ a_<sup>_B_</sup> _j_<sup>andE[</sup><sup>_v_(</sup><sup>_X\ T_)]</sup><sup>_≤g_(</sup><sup>**a**</sup><sup>_B_)</sup><sup>_≤G_foreveryrandom</sup> bundle _X_ with law in ∆( **a**<sup>_B_</sup> ) independent of _T ∼ µ_ . We construct _S_<sup>_′_</sup> with law _ν_<sup>_′_</sup> _∈_ ∆( **a**<sup>_B_2+2</sup><sup>_B_</sup> ) in three steps, summarized in Figure 1. Each step is accompanied by a Venn diagram of _U_ on its right: the solid circle is _T_ , which stays fixed, dashed circles are fresh independent copies _T_ 1 _, T_<sup>_′_</sup> _∼ µ_ , blue regions form the current bundle, hatched regions are discarded, and labels such as _aj_ inside regions are caps given _T_ . 

**Step 1: Thinning** _S_ **inside** _T_ **at cost** +1 _G_ **.** Draw _S ∼ λ_ and i.i.d. _T, T_ 1 _∼ µ_ mutually independently, and set _S_ kept := ( _S \ T_ ) _∪_ ( _S ∩ T ∩ T_ 1) _⊆ S_ . Since _S_ = _S_ kept _∪_ (( _S ∩ T_ ) _\ T_ 1), subadditivity gives 



<!-- Start of picture text -->
E[︁ v ( S )]︁ ≤ E[︁ v ( S kept)]︁ + E[︁ v (︁( S ∩ T )  \ T 1)︁]︁ .<br><!-- End of picture text -->

Unconditionally, _S ∩ T_ is independent of _T_ 1 _∼ µ_ with marginals Pr[ _j ∈ S ∩ T_ ] = Pr[ _j ∈ S_ ] Pr[ _j ∈ T_ ] _≤ aj · a_<sup>_B_</sup> _j_<sup>=</sup><sup>_aB_</sup> _j_<sup>+1</sup> _≤ a_<sup>_B_</sup> _j_<sup>.</sup> Thus the law of _S ∩ T_ lies in ∆( **a**<sup>_B_</sup> ), and minimax optimality of _µ_ gives E[ _v_ (( _S ∩ T_ ) _\ T_ 1)] _≤ g_ ( **a**<sup>_B_</sup> ) _≤ G_ . 



<!-- Start of picture text -->
S T<br>aj<br>a B +1<br>j<br>T 1<br><!-- End of picture text -->

For any fixed subset _T ⊆ U_ , let _λ_<sup>_T_</sup> be the law of ( _S \ T_ ) _∪_ ( _S ∩ T ∩ T_ 1) under independent _S ∼ λ_ and _T_ 1 _∼ µ_ ; this is the conditional law of _S_ kept given _T_ whenever _µ_ ( _T_ ) _>_ 0. Each _j ∈/ T_ has Pr _X∼λT_ [ _j ∈ X_ ] = Pr[ _j ∈ S_ ] _≤ aj_ , whereas each _j ∈ T_ has Pr _X∼λT_ [ _j ∈ X_ ] = Pr[ _j ∈ S_ ] Pr[ _j ∈ T_ 1] _≤ a_<sup>_B_</sup> _j_<sup>+1</sup> . Defining the two-regime vector **b** ( _T_ ) _∈_ [0 _,_ 1]<sup>_U_</sup> by 



<!-- Start of picture text -->
aj if j ∈/ T, a B j if j ∈/ T,<br>so<br>bj ( T ) := bj ( T ) B =<br>{︄ a B j +1 if j ∈ T, {︄ a B j 2+ B if j ∈ T,<br><!-- End of picture text -->

we have _λ_<sup>_T_</sup> _∈_ ∆( **b** ( _T_ )) for every _T ⊆ U_ . 

**Step 2: Applying the induction hypothesis conditioned on** _T_ **at cost** + _C G_ **.** For each _T ⊆ U_ , let _ν_<sup>_T_</sup> _∈_ ∆( **b** ( _T_ )<sup>_B_</sup> ) attain _f_ ( **b** ( _T_ )<sup>_B_</sup> ). Since _λ_<sup>_T_</sup> _∈_ ∆( **b** ( _T_ )), applying (2.5) at the unequal vector **b** ( _T_ ), as H( _B, C_ ) allows, gives 



<!-- Start of picture text -->
S kept T R T<br>H( B, C )<br><!-- End of picture text -->



<!-- Start of picture text -->
E X∼λT [︁ v ( X )]︁ ≤ f (︁ b ( T ))︁ ≤ f (︁ b ( T ) B )︁ +  C G  = E R∼νT [︁ v ( R )]︁ +  C G.<br><!-- End of picture text -->

Sampling _T ∼ µ_ and then _R ∼ ν_<sup>_T_</sup> conditionally on _T_ gives E[ _v_ ( _S_ kept)] _≤_ E[ _v_ ( _R_ )] + _C G_ . 

10 



<!-- Start of picture text -->
Splitting R into R ∩ T and R \ T at cost +2  G . Set<br>T<br>, so subadditivity gives  v ( R )  ≤ v ( S ′ ) +  v ( R \ T \ T T ). For R<br>S ′ =  R ∩ ∩ T , whenever j ∈ T we have Pr R′∼νT′∼νT∼νTνTT  [ j ∈<br>S ′<br>B =  a B j 2++ B , so<br>Pr[ j ∈ S ′ ] = ∑︂ µ ( T ) Pr R′∼νT  [ j ∈ R ′ ] T ′<br>T ∋j<br>≤ Pr[ j ∈ T ]  a B j 2+ B ≤ a B j 2+2 B .<br><!-- End of picture text -->

**Step 3: Splitting** _R_ **into** _R ∩ T_ **and** _R \ T_ **at cost** +2 _G_ **.** Set _S_<sup>_′_</sup> := _R ∩ T_ , so subadditivity gives _v_ ( _R_ ) _≤ v_ ( _S_<sup>_′_</sup> ) + _v_ ( _R \ T \ T T_ ). For the kept part _S_<sup>_′_</sup> = _R ∩ ∩ T_ , whenever _j ∈ T_ we have Pr _R′∼νT′∼νT∼νTνTT_ [ _j ∈ R_<sup>_′_</sup> ] _≤ bj_ ( _T_ )<sup>_B_</sup> = _a_<sup>_B_</sup> _j_<sup>2++</sup><sup>_B_</sup> , so 

Hence the unconditional law _ν_<sup>_′_</sup> of _S_<sup>_′_</sup> lies in ∆( **a**<sup>_B_2+2</sup><sup>_B_</sup> ) _⊆_ ∆( **a**<sup>_B_2</sup> ). 

For the discarded remainder _R \ T_ , because _R ∼ ν_<sup>_T_</sup> depends on _T_ , draw a fresh _T_<sup>_′_</sup> _∼ µ_ independent of ( _T, R_ ). Since _R \ T_ is disjoint from _T_ , we have ( _R \ T_ ) _∩ T_<sup>_′_</sup> _⊆ T_<sup>_′_</sup> _\ T_ , so subadditivity and monotonicity give 



<!-- Start of picture text -->
v ( R \ T )  ≤ v (︁( R \ T )  \ T ′ )︁ +  v (︁( R \ T )  ∩ T ′ )︁ ≤ v (︁( R \ T )  \ T ′ )︁ +  v ( T ′ \ T ) .<br><!-- End of picture text -->

Unconditionally, Pr[ _j ∈ R \T_ ] =<sup>∑︁</sup> _T̸∋j_<sup>_µ_(</sup><sup>_T_) Pr</sup> _R_<sup>_′_</sup> _∼ν_<sup>_T_[</sup><sup>_j∈R′_]</sup><sup>_≤_∑︁</sup> _T̸∋j_<sup>_µ_(</sup><sup>_T_)</sup><sup>_aB_</sup> _j_<sup>_≤aB_</sup> _j_<sup>, so</sup><sup>_R\T_has law</sup> in ∆( **a**<sup>_B_</sup> ) independently of _T_<sup>_′_</sup> _∼ µ_ , giving E[ _v_ (( _R \ T_ ) _\ T_<sup>_′_</sup> )] _≤ g_ ( **a**<sup>_B_</sup> ) _≤ G_ . Likewise _T_<sup>_′_</sup> _∼ µ ∈_ ∆( **a**<sup>_B_</sup> ) is independent of _T ∼ µ_ , giving E[ _v_ ( _T_<sup>_′_</sup> _\ T_ )] _≤ g_ ( **a**<sup>_B_</sup> ) _≤ G_ and hence E[ _v_ ( _R \ T_ )] _≤_ 2 _G_ . Combining Steps 1–3 yields _f_ ( **a** ) = E[ _v_ ( _S_ )] _≤_ E[ _v_ ( _S_<sup>_′_</sup> )] + ( _C_ + 3) _G ≤ f_ ( **a**<sup>_B_2+2</sup><sup>_B_</sup> ) + ( _C_ + 3) _G_ , since _S_<sup>_′_</sup> has law _ν_<sup>_′_</sup> _∈_ ∆( **a**<sup>_B_2+2</sup><sup>_B_</sup> ). The remaining inequality follows from monotonicity of _f_ , as **a**<sup>_B_2+2</sup><sup>_B_</sup> _≤_ **a**<sup>_B_2</sup> coordinatewise. 

11 



<!-- Start of picture text -->
Start: draw S ∼ λ ∈ ∆( a ) and, independently, T, T 1 ∼ µ ∈ ∆( a B ).<br>Step 1<br>The minimizer’s draw T splits the items into those outside and<br>inside T and stays fixed.<br>after Step 1: S kept ∼ λ T ∈ ∆( b ( T ))<br>Outside T : S \ T , kept as is Inside T : S ∩ T ∩ T 1, kept ( S ∩ T )  \ T 1 discarded<br>cap aj cap aj · a B j =  aB j +1 cost ≤ g ( a B )  ≤ G<br>Step 2: apply H( B, C ) to λ T ∈ ∆( b ( T )), cost C G ;<br>it replaces S kept by R , which need not be contained in S kept<br>after Step 2: R ∼ ν T ∈ ∆( b ( T ) B ), a new bundle<br>Outside T : R \ T Inside T : R ∩ T<br>cap a B j cap a B j 2+ B<br>Step 3<br>R \ T discarded Output S ′ :=  R ∩ T<br>(via a fresh T ′ ∼ µ ) unconditional cap total cost (1 +  C + 2)  G<br>cost ≤ 2  g ( a B )  ≤ 2  G Pr[ j ∈ T ]  a B j 2+ B ≤ a B j 2+2 B<br><!-- End of picture text -->

Figure 1: Workflow of the exponent-squaring step of Lemma 2.3. The minimizer’s draw _T ∼ µ ∈_ ∆( **a**<sup>_B_</sup> ) splits the items and stays fixed; caps are conditional on _T_ , except in the output box. Blue boxes are kept parts of the current bundle, grouped by dashed frames into the bundles _S_ kept and _R_ , and red boxes are discarded parts with their costs. Gray arrows carry kept items, red dashed arrows lead to discarded parts, and the thick arrow is the induction hypothesis H( _B, C_ ), which replaces _S_ kept by a new bundle _R_ . Altogether E[ _v_ ( _S_ )] _≤_ E[ _v_ ( _S_<sup>_′_</sup> )] + ( _C_ + 3) _G_ with _S_<sup>_′_</sup> _∼ ν_<sup>_′_</sup> _∈_ ∆( **a**<sup>_B_2+2</sup><sup>_B_</sup> ). 

### **2.5 Closing the Double-Exponent Recursion** 

**Theorem 2.4** (Unequal-marginals game bound) **.** _For every finite set U with |U |_ = _m ≥_ 1 _and every v ∈C_ sub( _U_ ) _, we have G_ ( _v_ ) _≥ v_ ( _U_ ) _/α_ ( _m_ ) _, with α_ ( _m_ ) _defined in_ (1.1) _._ 

_Proof._ Fix _U_ and _v_ , and write _g_ , _G_ , and _f_ as above. For 1 _≤ m ≤_ 4, testing _λ_ =<sup><u>1</u></sup> 2<sup>_δ∅_+</sup> 2<sup><u>1</u></sup> _m_ ∑︁ _j∈U_<sup>_δ_</sup> _{j}_<sup>_∈_</sup> ∆( 2<sup><u>1</u></sup> _m_<sup>)againstany</sup><sup>_µ∈_∆(</sup> 2<sup><u>1</u></sup> _m_<sup>)givesPr</sup><sup>_T∼µ_[</sup><sup>_j∈/T_]</sup><sup>_≥_1</sup><sup>_−_</sup> 21 _m_<sup>_≥_</sup> 2<sup><u>1</u>forall</sup><sup>_j∈U_,sosubadditivity</sup> yields _G ≥_ 41 _m_ ∑︁ _j∈U_<sup>_v_(</sup><sup>_{j}_)</sup><sup>_≥v_(</sup><sup>_U_)</sup><sup>_/_(4</sup><sup>_m_) =</sup><sup>_v_(</sup><sup>_U_)</sup><sup>_/α_(</sup><sup>_m_).</sup> For _m ≥_ 5, if _v_ ( _U_ ) = 0 the bound is trivial; otherwise normalize _v_ ( _U_ ) = 1. We prove H(2<sup>2</sup><sup>_r_</sup> _,_ 3 _r −_ 2) for every _r ≥_ 2 by induction on _r_ . For the base case _r_ = 2, applying (2.2) four times gives _f_ ( **a** ) _≤ f_ ( **a**<sup>24</sup> ) + 4 _G_ for every **a** _∈_ [0 _,_ 1]<sup>_U_</sup> , which is H(2<sup>22</sup> _,_ 3 _·_ 2 _−_ 2). For the inductive step from _r_ to _r_ + 1, Lemma 2.3 with _B_ = 2<sup>2</sup><sup>_r_</sup> and _C_ = 3 _r −_ 2 gives H( _B_<sup>2</sup> _, C_ + 3) = H(2<sup>2</sup><sup>_r_+1</sup> _,_ 3( _r_ + 1) _−_ 2). Since _L_ = _⌈_ log2(2 log2 _m_ ) _⌉≥_ 3 for _m ≥_ 5, setting _r_ := _⌈_ log2 _L⌉≥_ 2 gives 2<sup>_r_</sup> _≥ L_ and (<sup><u>1</u></sup> 2<sup>)22</sup><sup>_r_</sup> _≤ qL ≤ m_ <u>1</u><sup><u>2</u>.Combining(2.3),H(22</sup><sup>_r,_3</sup><sup>_r −_2)attheuniformvector(</sup> 2<sup><u>1</u></sup><sup>_, . . . ,_</sup><sup><u>1</u></sup> 2<sup>),monotonicityof</sup> _f_ , and (2.4) gives 



<!-- Start of picture text -->
1  ≤ f ( 1 2 ) + 2  G ≤ f (︁( 12 )22 r  )︁ + (3 r − 2)  G  + 2  G ≤ f ( qL ) + 3 r G ≤ 1<br>m + 3 r G,<br><!-- End of picture text -->

whence _G ≥_ (1 _−_ 1 _/m_ ) _/_ (3 _r_ ) = 1 _/α_ ( _m_ ). 

**Corollary 2.5** (DKL’s conjecture fails) **.** _For all sufficiently large m, there exists v ∈C_ sub([ _m_ ]) _with v_ ([ _m_ ]) _>_ 0 _and v_ ([ _m_ ]) _/G_ ( _v_ ) = Ω(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ) _._ 

12 

_Proof._ Let _C >_ 0 be the implicit constant in Theorem 1.3, so no static anonymous item price vector yields expected welfare more than _C_ (log<sup>(4)</sup> _m/_ log<sup>(3)</sup> _m_ ) E[OPT( _v_ )], and set _ρ_ := 21 _C_ lologg<sup>(3)(4)</sup> _mm_<sup>,</sup> which satisfies _ρ ≥_ 1 for sufficiently large _m_ . If every _v ∈C_ sub([ _m_ ]) satisfied _G_ ( _v_ ) _≥ v_ ([ _m_ ]) _/ρ_ , then Proposition 2.2 would yield static anonymous item prices achieving expected welfare at least _ρ_ <u>1</u><sup>E[OPT(</sup><sup>_v_)] = 2</sup><sup>_C_(log(4)</sup><sup>_m/_log(3)</sup><sup>_m_) E[OPT(</sup><sup>_v_)],contradictingTheorem1.3becauseE[OPT(</sup><sup>_v_)]</sup><sup>_>_</sup> 0. Thus some _v ∈C_ sub([ _m_ ]) satisfies 0 _≤ G_ ( _v_ ) _< v_ ([ _m_ ]) _/ρ_ , forcing _v_ ([ _m_ ]) _>_ 0 and hence _G_ ( _v_ ) _>_ 0 by Theorem 2.4, which directly gives _v_ ([ _m_ ]) _/G_ ( _v_ ) _> ρ_ = Ω(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ). 

## **3 Lower Bound via a Two-Buyer Blocking Pair** 

Our lower bound reduces to a two-buyer blocking pair ( _v_ 1 _, v_ 2) on _u_ items. Buyer 1 has a low-value random subadditive valuation _v_ 1 _∼ D_ 1, while Buyer 2 has a high-value deterministic subadditive valuation _v_ 2. Under any static item prices **p** , after Buyer 1 buys a utility-maximizing bundle, every remaining bundle that Buyer 2 can afford has small value to Buyer 2. Theorem 3.1 makes this precise. 

**Theorem 3.1** (Two-buyer blocking pair) **.** _For every sufficiently large integer u, let U_ := [ _u_ ] _. There exist an integer t_ = Θ(log<sup>(3)</sup> _u/_ log<sup>(4)</sup> _u_ ) _, a finitely supported distribution D_ 1 _on C_ sub( _U_ ) _, and a deterministic valuation v_ 2 _∈C_ sub( _U_ ) _such that:_ 

- _(1) v_ 1( _S_ ) _∈_ [1 _,_<sup><u>5</u></sup> 4<sup>]</sup><sup>_foreveryv_1</sup><sup>_inthesupportofD_1</sup><sup>_andeverynonemptyS⊆U,whilev_2(</sup><sup>_U_) =</sup><sup>_t_+1</sup><sup>_._</sup> _(2) For every price vector_ **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>_,withprobabilitystrictlygreaterthan_1</sup><sup>_−_</sup> _u_<sup><u>1</u></sup><sup>_overv_1</sup><sup>_∼D_1</sup><sup>_,every_</sup> _utility-maximizing bundle S_ 1 _∈_ arg max _S⊆U_ ( _v_ 1( _S_ ) _− p_ ( _S_ )) _satisfies v_ 2( _A_ ) _≤_ 1 _for all A ⊆ U \ S_ 1 _with p_ ( _A_ ) _≤ t_ + 1 _._ 

Applying Theorem 3.1 on _U_ = [ _m_ ] immediately yields Theorem 1.3. 

_Proof of Theorem 1.3._ Apply Theorem 3.1 on _U_ = [ _m_ ] for sufficiently large _m_ , obtaining an integer _t_ = Θ(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ) with _t ≥_ 2 and _m >_ 12( _t_ + 1), a finitely supported distribution _D_ 1 on _C_ sub([ _m_ ]), and a deterministic valuation _v_ 2 _∈C_ sub([ _m_ ]) with _v_ 2([ _m_ ]) = _t_ + 1. 

Let Buyer 1 draw _v_ 1 _∼ D_ 1 and Buyer 2 hold _v_ 2, with Buyer 1 arriving first, so E[OPT( _v_ )] _≥ v_ 2([ _m_ ]) = _t_ + 1. Fix any static anonymous item price vector **p** _∈_ R<sup>[</sup> _≥_<sup>_m_</sup> 0<sup>].</sup> Buyer 1 faces [ _m_ ] and purchases _S_ 1 _∈_ arg max _S⊆_ [ _m_ ]( _v_ 1( _S_ ) _− p_ ( _S_ )), and Buyer 2 faces [ _m_ ] _\ S_ 1 and purchases _S_ 2 _∈_ arg max _S⊆_ [ _m_ ] _\S_ 1( _v_ 2( _S_ ) _− p_ ( _S_ )). Since Buyer 2 can choose the empty bundle _∅_ for utility 0, optimality of _S_ 2 gives _v_ 2( _S_ 2) _− p_ ( _S_ 2) _≥_ 0, so _p_ ( _S_ 2) _≤ v_ 2( _S_ 2) _≤ v_ 2([ _m_ ]) = _t_ + 1. On the event of Theorem 3.1(2), we obtain _v_ 2( _S_ 2) _≤_ 1 and total welfare _v_ 1( _S_ 1) + _v_ 2( _S_ 2) _≤_<sup><u>5</u></sup> 4<sup>+ 1=</sup><sup><u>9</u></sup> 4<sup>.Offthatevent(probability</sup> strictly less than _m_ <u>1</u><sup>_<_</sup> 12( _t_ <u>1+1)</u><sup>),totalwelfareisatmost</sup> 4<sup><u>5</u>+ (</sup><sup>_t_+ 1)</sup><sup>_<_2(</sup><sup>_t_+ 1).Takingexpectations</sup> gives 1 E[︁ _v_ 1( _S_ 1) + _v_ 2( _S_ 2)]︁ _<_ 9 4<sup>+ 2(</sup><sup>_t_+ 1)</sup><sup>_·_</sup> 12( _t_ + 1)<sup>=</sup> 12<sup>29</sup><sup>_<_5</sup> 2<sup>_,_</sup> 

so every static anonymous item price vector yields expected welfare strictly less than <u>52</u><sup>_≤_</sup> 2( _t_ <u>5+1)</u><sup>E[OPT(</sup><sup>_v_)] =</sup><sup>_O_(log(4)</sup><sup>_m/_log(3)</sup><sup>_m_) E[OPT(</sup><sup>_v_)].</sup> 

Throughout this section, fix an integer _t ≥_ 2, a ground set _U_ := [ _u_ ] of _u ≥_ 1 items (taking _u_ sufficiently large as a function of _t_ from Section 3.2 onward), and write _κ_ := _t_ +1 for the affordability cap in Theorem 3.1(2). 

13 

### **3.1 Set-Cover Reduction and the Multi-Scale No-Cover Criterion** 

**Plausible affordable bundles and set-cover** _v_ 2 **.** For a candidate distribution _D_ 1 of Buyer 1, think of _F ⊆_ 2<sup>_U_</sup> as the collection of _plausible affordable remaining bundles_ : the subsets _F ⊆ U_ with _p_ ( _F_ ) _≤ κ_ that can be left unbought by a typical draw _v_ 1 _∼ D_ 1 under some price vector **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>.</sup> For Theorem 3.1(2) to hold, Buyer 2’s valuation _v_ 2 must satisfy _v_ 2( _F_ ) _≤_ 1 for every _F ∈F_ , so monotonicity and subadditivity force _v_ 2( _A_ ) _≤ k_ whenever _k_ sets in _F_ cover _A_ . Given any family _F ⊆_ 2<sup>_U_</sup> , defining 



<!-- Start of picture text -->
v 2( A ) := min{︃ t  + 1 , min{︂ |G|  :  G ⊆F, A ⊆ ⋃︂ F }︂ }︃ for A ⊆ U (3.1)<br>F ∈G<br><!-- End of picture text -->

(with min _∅_ := + _∞_ ) produces a valuation _v_ 2 _∈C_ sub( _U_ ) that satisfies _v_ 2( _F_ ) _≤_ 1 on _F_ and is pointwise largest (up to _t_ + 1) with this property. Theorem 3.1 therefore reduces to constructing _D_ 1 (finitely supported on _C_ sub( _U_ ) with _v_ 1( _S_ ) _∈_ [1 _,_<sup><u>5</u></sup> 4<sup>]onnonempty</sup><sup>_S_)and</sup><sup>_F⊆_2</sup><sup>_U_suchthat:</sup> 

- _Requirement 1:_ For every **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>,withprobability</sup><sup>_>_1</sup><sup>_−_</sup> _u_<sup><u>1</u>over</sup><sup>_v_1</sup><sup>_∼D_1,everyutility-</sup> maximizing bundle _S_ 1 of Buyer 1 satisfies _A ∈F_ for all _A ⊆ U \ S_ 1 with _p_ ( _A_ ) _≤ κ_ . 

- _Requirement 2:_ No collection of at most _t_ sets in _F_ covers _U_ , so _v_ 2( _U_ ) = _t_ + 1. 

Enlarging _F_ helps Requirement 1 and hurts Requirement 2 (at _F_ = 2<sup>_U_</sup> , Requirement 1 is automatic while _v_ 2( _U_ ) = 1), so each candidate for _D_ 1 must keep _F_ small enough that _t_ sets from _F_ cannot cover _U_ . 

**Why a single weight scale stops at** _v_ 2( _U_ ) _≤_ 2 **.** A natural candidate for _v_ 1 _∼ D_ 1 sets _v_ 1( _S_ ) = 1 + min(<sup><u>1</u></sup> 4<sup>_,_∑︁</sup> _j∈S_<sup>_wj_)onnonempty</sup><sup>_S⊆U_,forarandomnonnegativeweightvector</sup><sup>_w_</sup> whose total weight is typically well below<sup><u>1</u></sup> 4<sup>.Onanytypicaldraw,everyitem</sup><sup>_j_thatBuyer1leaves</sup> unbought must satisfy _pj ≥ wj_ , while any affordable remaining bundle _H_ satisfies _p_ ( _H_ ) _≤ κ_ . Suppose we put weight _τ ∝ qu_ <u>1</u><sup>onasinglerandomsubset</sup><sup>_T⊆U_ofsmalldensity</sup><sup>_q_(andweight</sup> 0 outside _T_ ), so expected total weight is a small constant. Under any fixed price vector **p** chosen before _T_ is drawn, Markov’s inequality ( _p_ ( _H_ ) _≤ κ_ ) allows only a small fraction of items in _H_ to cost at least _τ_ , so _T_ hits cheaper items that Buyer 1 purchases and no single set _H ∈F_ covers _U_ . Yet two sets in _F_ already cover _U_ : for two typical draws _T_ 1 _, T_ 2, zero prices leave _H_ 1 = _U \ T_ 1 unbought at price 0, while flat prices equal to _τ_ let Buyer 1 attain maximum utility 1 on a single item of _T_ 2 _\ T_ 1 and leave _H_ 2 = _T_ 1 unbought at total price _|T_ 1 _|τ_ = _O_ (1) _≤ κ_ . Thus _H_ 1 _∪ H_ 2 = _U_ , which caps _v_ 2( _U_ ) at 2 (giving at best a factor-2 lower bound, even after rescaling _v_ 1 to be negligible, no better than for a single item) instead of _t_ + 1. 

**Multi-scale weight vectors and the target no-cover criterion.** To go beyond two sets, we replace the single subset _T_ by nested subsets across _K_ + 1 scales. Fix an integer scale count _K ≥_ 1, decreasing probabilities 1 _> q_ 0 _> q_ 1 _> · · · > qK >_ 0 (with _qK_ +1 := 0 and _ρs_ := _qs − qs_ +1 for _s ∈{_ 0 _, . . . , K}_ ), and strictly increasing weights 0 _< τ_ 0 _< τ_ 1 _< · · · < τK_ . Let Ωch := _{_ 0 _, τ_ 0 _, . . . , τK}_<sup>_U_</sup> , and for each _multi-scale weight vector ω ∈_ Ωch write _wj_ ( _ω_ ) _∈{_ 0 _, τ_ 0 _, . . . , τK}_ for its _j_ -th coordinate ( _j ∈ U_ ). For each _s ∈{_ 0 _, . . . , K}_ , define its _s_ -th threshold set and slice by 



<!-- Start of picture text -->
Ts ( ω ) :=  {j ∈ U :  wj ( ω )  ≥ τs} and Ws ( ω ) :=  {j ∈ U :  wj ( ω ) =  τs}  =  Ts ( ω )  \ Ts +1( ω ) ,<br><!-- End of picture text -->

where _TK_ +1( _ω_ ) := _∅_ , so _U ⊇ T_ 0( _ω_ ) _⊇· · · ⊇ TK_ ( _ω_ ) and _T_ 0( _ω_ ) = _{j ∈ U_ : _wj_ ( _ω_ ) _>_ 0 _}_ . Under the product distribution _ν_ Bern on Ωch, the coordinates ( _wj_ ( _ω_ )) _j∈U_ are mutually independent with 

14 

Pr[ _wj_ ( _ω_ ) = 0] = 1 _− q_ 0 and Pr[ _wj_ ( _ω_ ) = _τs_ ] = _ρs_ for _s ∈{_ 0 _, . . . , K}_ , giving Pr[ _j ∈ Ts_ ( _ω_ )] = _qs_ and Pr[ _j ∈ Ws_ ( _ω_ )] = _ρs_ . For any subset _A ⊆ U_ and nonempty _Y ⊆ U_ , write _d_ ( _A | Y_ ) := _|A ∩ Y |/|Y |_ for the density of _A_ in _Y_ , and for any price vector **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>,definethepricethresholdsetsandprice</sup> intervals 



<!-- Start of picture text -->
Q≤s ( p ) :=  {j ∈ U :  pj < τs} for s ∈{ 0 , . . . , K},<br>UL,R ( p ) :=  Q≤R ( p )  \ Q≤L− 1( p ) =  {j ∈ U :  τL− 1 ≤ pj < τR} for 1  ≤ L ≤ R ≤ K.<br><!-- End of picture text -->

To see how multiple scales rule out covering _U_ , consider first a single set _H_ 1 with _p_<sup>(1)</sup> ( _H_ 1) _≤ κ_ and _p_<sup>(1)</sup> _j ≥ wj_ ( _ω_ 1) on _H_ 1. Partitioning _{_ 1 _, . . . , K}_ into many disjoint scale intervals, by averaging some interval _{L_ 1 _, . . . , R_ 1 _}_ has small _UL_ 1 _,R_ 1( **p**<sup>(1)</sup> )-density on _U_ . Restricting to _TL_ 1( _ω_ 1), no item of _H_ 1 has price below _τL_ 1 (since _p_<sup>(1)</sup> _j ≥ wj_ ( _ω_ 1) _≥ τL_ 1), few items have prices in [ _τL_ 1 _, τR_ 1), and at most _κ/τR_ 1 items have price at least _τR_ 1 by Markov’s inequality. Repeating this choice recursively inside _{L_ 1 _, . . . , R_ 1 _}_ across _r ≤ t_ rounds selects nested intervals _{L_ 1 _, . . . , R_ 1 _} ⊃· · · ⊃{Lr, . . . , Rr}_ and scales _s_ 1 _< · · · < sr < Rr ≤· · · ≤ R_ 1, evaluating coverage of _k ≤ t_ sets _H_ 1 _, . . . , Hk_ on _Yr_ :=<sup>⋂︁</sup><sup>_r_</sup> _b_ =1<sup>_Ts_</sup> _b_<sup>(</sup><sup>_ωb_),whichhasexpectedsize</sup><sup>_u_∏︁</sup><sup>_r_</sup> _b_ =1<sup>_qs_</sup> _b_<sup>.</sup> 

For the Markov bound _κ/τRr−_ 2 (leaving a two-scale endpoint margin, with _Rr −_ 2 _≥ sr_ + 2) to stay much smaller than _u_<sup>∏︁</sup><sup>_r_</sup> _b_ =1<sup>_qs_</sup> _b_<sup>whileexpectedtotalweightstaysbounded,wetake</sup><sup>_τs_inversely</sup> proportional to _qsu_ up to a decaying geometric factor and square the probabilities across scales ( _qs_ +1 = _qs_<sup>2):geometricdecay(</sup><sup>_qs_+1=</sup><sup><u>1</u></sup> 2<sup>_qs_)failsbecause∏︁</sup><sup>_r_</sup> _q_ =1<sup>_qs_</sup> _q_<sup>canbemuchsmallerthan</sup><sup>_qs_</sup> _r_<sup>+2,</sup> whereas squaring ensures<sup>∏︁</sup><sup>_r_</sup> _q_ =1<sup>_qs_</sup> _q_<sup>_> q_</sup> _s_<sup>2</sup> _r_<sup>_≫q_</sup> _s_<sup>4</sup> _r_<sup>=</sup><sup>_qs_</sup> _r_<sup>+2.Appendix B (Lemma B.2(1)) fixes an explicit</sup> schedule ( _K,_ ( _qs, τs_ )<sup>_K_</sup> _s_ =0<sup>)with</sup><sup>_K_=2Θ(</sup><sup>_t_log</sup><sup>_t_),</sup><sup>_qs_+1=</sup><sup>_q_</sup> _s_<sup>2(0</sup><sup>_≤s<K_),E</sup><sup>_ω∼ν_</sup> Bern<sup>[∑︁</sup> _j∈U_<sup>_wj_(</sup><sup>_ω_)]</sup><sup>_<_</sup> 121<sup>,</sup> and 



<!-- Start of picture text -->
r<br>κ < 1 ∏︂ qsq for all 1  ≤ r ≤ t and 1  ≤ s 1 < · · · < sr ≤ K − 2; (3.2)<br>τsr +2 8 t u<br>q =1<br><!-- End of picture text -->

we fix this schedule for the remainder of the section. 

Given weight vectors _ω_ 1 _, . . . , ωr ∈_ Ωch and scales 1 _≤ s_ 1 _< · · · < sr < K_ , write _Y_ 0 := _U_ and _Yb_ :=<sup>⋂︁</sup><sup>_b_</sup> _q_ =1<sup>_Ts_</sup> _q_<sup>(</sup><sup>_ωq_) for</sup><sup>_b ∈_[</sup><sup>_r_] (so</sup><sup>_Yb_depends only on</sup><sup>_s_1</sup><sup>_, . . . , sb_).Lemma 3.2 states our deterministic</sup> no-cover criterion and serves as the combinatorial target for the rest of the section. 

**Lemma 3.2** (Deterministic no-cover criterion) **.** _Let_ 1 _≤ r ≤ k ≤ t. Suppose H_ 1 _, . . . , Hk ⊆ U ,_ **p**<sup>(1)</sup> _, . . . ,_ **p**<sup>(</sup><sup>_k_)</sup> _∈_ R<sup>_U_</sup> _≥_ 0<sup>_,ω_1</sup><sup>_, . . . , ωr∈_Ωch</sup><sup>_,andϕ_: [</sup><sup>_k_]</sup><sup>_→_[</sup><sup>_r_]</sup><sup>_satisfy,foreverya∈_[</sup><sup>_k_]</sup><sup>_(withi_:=</sup><sup>_ϕ_(</sup><sup>_a_)</sup><sup>_)_</sup> _and all scales_ 1 _≤ s_ 1 _< · · · < sr < K:_ 



<!-- Start of picture text -->
(a) p ( a ) ( Ha )  ≤ κ, and p ( j a ) ≥ wj ( ωi ) for all j ∈ Ha;<br>(b) |Yr| ≥ 1 2 u  ∏︁ r q =1 qs q ;<br><!-- End of picture text -->

_(c) d_ (︁ _UL_ +2 _,R−_ 2( **p** ( _a_ )) _| Yr_ )︁ _≤ d_ (︁ _UL,R_ ( **p** ( _a_ )) _| Yi−_ 1)︁ + 41 _t_<sup>_whenever_1</sup><sup>_≤LandL_+ 4</sup><sup>_≤R ≤K._</sup> _Then there exist scales_ 1 _≤ s_ 1 _< · · · < sr < K such that d_ (︁⋃︁ _ak_ =1<sup>_Ha|Yr_</sup> )︁ _≤_ 43<sup>_;since|Yr|>_0</sup><sup>_,_</sup> _H_ 1 _, . . . , Hk do not cover U ._ 

_Proof._ We construct _s_ 1 _< · · · < sr_ and nested scale intervals _{L_ 1 _, . . . , R_ 1 _} ⊃· · · ⊃{Lr, . . . , Rr}_ round by round in Step 1, and bound _d_ ( _Ha | Yr_ ) for each _a ∈_ [ _k_ ] in Step 2. 

**Step 1: Selecting nested sparse price intervals.** Set _I_ 0 := _{_ 1 _, . . . , K}_ ; under the schedule of Appendix B, _|I_ 0 _|_ = _K_ = 4(6 _t_ )<sup>_t_</sup> _≥_ 4(6 _t_ )<sup>_r_</sup> . For _b_ = 1 _, . . . , r_ , we choose an interval _{Lb, . . . , Rb} ⊆ Ib−_ 1 and set _sb_ := _Lb_ + 1 and _Ib_ := _{Lb_ + 2 _, . . . , Rb −_ 2 _}_ , maintaining _|Ib−_ 1 _| ≥_ 4(6 _t_ )<sup>_r−b_+1</sup> , together with 1 _< s_ 1 _< · · · < sb−_ 1 and _Ib−_ 1 _⊆{sb−_ 1 + 1 _, . . . , K −_ 2 _}_ for _b ≥_ 2. 

15 

At round _b ∈_ [ _r_ ], we first check that _Yb−_ 1 is nonempty. For _b_ = 1, _Y_ 0 = _U̸_ = _∅_ . For _b ≥_ 2, the interval _Ib−_ 1 _⊆{sb−_ 1 + 1 _, . . . , K −_ 2 _}_ has length _|Ib−_ 1 _| ≥_ 24 _t > r − b_ + 1, so extending 1 _< s_ 1 _< · · · < sb−_ 1 by any _r − b_ + 1 strictly increasing scales _s_<sup>_′_</sup> _b_<sup>_< · · · < s_</sup> _r_<sup>_′_inside</sup><sup>_Ib−_1producesan</sup> _r_ -fold intersection _Yr_<sup>_′⊆Yb−_1with</sup><sup>_|Y_</sup> _r_<sup>_′| >_0by(b),so</sup><sup>_Yb−_1</sup> _̸_<sup>=</sup><sup>_∅_.</sup> 

Let _kb_ := _|{a ∈_ [ _k_ ] : _ϕ_ ( _a_ ) = _b}|_ , and pick 4 _t_ disjoint contiguous subintervals _J_ 1 _, . . . , J_ 4 _t ⊆ Ib−_ 1, each of length _ℓb_ := _⌊|Ib−_ 1 _|/_ (4 _t_ ) _⌋≥_ 6(6 _t_ )<sup>_r−b_</sup> . Writing _UJ_ := _UL,R_ for _J_ = _{L, . . . , R}_ , disjoint subintervals _J_ 1 _, . . . , J_ 4 _t_ induce disjoint item sets _UJ_ 1( **p**<sup>(</sup><sup>_a_)</sup> ) _, . . . , UJ_ 4 _t_ ( **p**<sup>(</sup><sup>_a_)</sup> ) for each _a ∈_ [ _k_ ]. Summing over all 4 _t_ subintervals gives 



<!-- Start of picture text -->
4 t 4 t<br>∑︂ ∑︂ d (︁ UJh ( p ( a ))  | Yb− 1)︁ = ∑︂ ∑︂ d (︁ UJh ( p ( a ))  | Yb− 1)︁ ≤ kb.<br>h =1 a :  ϕ ( a )= b a :  ϕ ( a )= b h =1<br><!-- End of picture text -->

By averaging over _h ∈_ [4 _t_ ], some subinterval _{Lb, . . . , Rb} ∈{J_ 1 _, . . . , J_ 4 _t}_ satisfies 



<!-- Start of picture text -->
∑︂ d (︁ ULb,Rb ( p ( a ))  | Yb− 1)︁ ≤ kb (3.3)<br>4 t .<br>a :  ϕ ( a )= b<br><!-- End of picture text -->

Set _sb_ := _Lb_ + 1 and _Ib_ := _{Lb_ + 2 _, . . . , Rb −_ 2 _}_ . Since _L_ 1 _≥_ 1 gives _s_ 1 _≥_ 2, and for _b ≥_ 2 we have _Lb ∈ Ib−_ 1 _⊆{sb−_ 1 + 1 _, . . . , K −_ 2 _}_ (so _sb_ = _Lb_ + 1 _≥ sb−_ 1 + 2 and _Rb ≤ K_ ), we preserve 1 _< s_ 1 _< · · · < sb_ and _Ib ⊆{sb_ + 1 _, . . . , K −_ 2 _}_ . For _b ≤ r −_ 1, 2(6 _t_ )<sup>_r−b_</sup> _≥_ 24 _>_ 4 gives _|Ib|_ = _ℓb −_ 4 _>_ 4(6 _t_ )<sup>_r−b_</sup> , preserving the length invariant. At _b_ = _r_ , _ℓr ≥_ 6 gives _|Ir|_ = _ℓr −_ 4 _≥_ 2, so _Rr −_ 2 _≥ Lr_ + 3 = _sr_ + 2. Because _Ir ⊆ Ib_ for all _b ∈_ [ _r_ ], every _b ∈_ [ _r_ ] satisfies 2 _≤ s_ 1 _< · · · < sr ≤ K −_ 4, _Rb −_ 2 _≥ sr_ + 2, and _Lb_ + 4 _< sb_ + 4 _≤ Rb ≤ K_ . 



<!-- Start of picture text -->
Step 2: Direct upper bound on d ( Ha | Yr ) and union bound. Fix any a ∈ [ k ] and<br>write i := ϕ ( a ) ∈ [ r ]. Partition Ha ∩ Yr by p ( a ) -price into items with p ( j a ) < τLi +1, items with<br>p ( j a ) ∈ [ τLi +1 , τRi− 2) (that is, j ∈ ULi +2 ,Ri− 2( p ( a ) )), and items with p ( j a ) ≥ τRi− 2.<br>(1) For p ( j a ) < τLi +1: every j ∈ Ha ∩ Yr lies in Tsi ( ωi ) = TLi +1( ωi ), so wj ( ωi ) ≥ τLi +1. By (a),<br>p ( j a ) ≥ wj ( ωi )  ≥ τLi +1, so zero items of Ha ∩ Yr have p ( j a ) < τLi +1.<br>(2) For p ( j a ) ∈ [ τLi +1 , τRi− 2): since 1 ≤ Li and Li  + 4 ≤ Ri ≤ K , hypothesis (c) applies directly<br>and gives<br>d (︁ ULi +2 ,Ri− 2( p ( a ))  | Yr )︁ ≤ d (︁ ULi,Ri ( p ( a ))  | Yi− 1)︁ + 1<br>4 t .<br><!-- End of picture text -->



<!-- Start of picture text -->
(3) For p ( j a ) ≥ τRi− 2: by (a) and Markov’s inequality, at most κ/τRi− 2 items of Ha satisfy<br>p ( j a ) ≥ τRi− 2. Since Ri − 2  ≥ sr  + 2 and sr ≤ K − 4, monotonicity of ( τs ), (3.2), and (b) give<br>r<br>{j ∈ Ha :  p ( j a ) ≥ τRi− 2 } ⃓⃓ ≤ τRκi− 2 ≤ τsrκ +2 < 8 1 t u ∏︂ qsq ≤ 4 1 t |Yr|.<br>q =1<br><!-- End of picture text -->

Combining (1)–(3) and dividing by _|Yr|_ gives 



<!-- Start of picture text -->
d ( Ha | Yr )  < d (︁ ULi,Ri ( p ( a ))  | Yi− 1)︁ + 41 t + 4 1 t =  d (︁ ULi,Ri ( p ( a ))  | Yi− 1)︁ + 21 t .<br>Summing over all a ∈ [ k ], applying (3.3) for each b ∈ [ r ], and using ∑︁ r b =1 kb =  k ≤ t yields<br>k r r kb<br>d Ha Yr ≤ ∑︂ d ( Ha | Yr )  < ∑︂ ∑︂ d (︁ ULb,Rb ( p ( a ))  | Yb− 1)︁ + k ∑︂<br>(︃ a ⋃︂=1 k )︃ a =1 b =1 a :  ϕ ( a )= b 2 t ≤ b =1 4 t + 2 k t = 3 4 k t ≤ 4 3 .<br><!-- End of picture text -->

16 

**Roadmap: constructing** ( _D_ 1 _, F_ ) **to satisfy Lemma 3.2.** With Lemma 3.2 in place, the rest of the section constructs ( _D_ 1 _, F_ ) so that Requirement 1 holds and any _k ≤ t_ sets in _F_ (after removing a tiny set of test items from each) satisfy hypotheses (a)–(c) of Lemma 3.2: 

- _Section 3.2 (High-girth digraph and weight pools):_ Unrestricted random weight vectors violate (c) via cyclic correlations between prices and weights. We attach deterministic pools of weight vectors to the vertices of a finite directed graph _G_ of girth greater than _t_ with common out-neighbors, supplying (b) and bounding the set of vertices that correlate with any price vector **p** . 

- _Section 3.3 (Buyer 1’s valuation v_ 1 _∼ D_ 1 _):_ Because _v_ 1( _S_ ) cannot observe **p** , it draws one fresh random _test_ weight vector _σ ∼ ν_ Bern, estimates price-threshold densities empirically on _S_ sig _⊆ S ∩ T_ 0( _σ_ ), and restricts the vertex used on _S \ T_ 0( _σ_ ) to common out-neighbors of the empirically correlated vertices. 

- _Section 3.4 (Definition of F and Requirement 1):_ Concentration across each vertex’s pool prevents Buyer 1 from distorting _S_ sig to gain surplus on _U \ T_ 0( _σ_ ), keeping _S_ sig nearly optimal on _T_ 0( _σ_ ) and placing every affordable remaining bundle in _F_ . 

- _Section 3.5 (Empirical accuracy and Requirement 2):_ Near-optimality on _T_ 0( _σ_ ) makes the empirical density estimates accurate up to a one-scale shift, which verifies (c) under topological ordering in _G_ and completes Theorem 3.1. 

### **3.2 Eliminating Cyclic Correlations via a High-Girth Digraph** 

Sampling weight vectors _ω ∼ ν_ Bern freely violates hypothesis (c) of Lemma 3.2 already at _k_ = 2 sets, even if ( **p** _, ω_ ) is admitted to _F_ only when _ω_ is independent of **p** . Take two independent typical draws _ω_ 1 _, ω_ 2 _∼ ν_ Bern (with total weights _<_<sup><u>1</u></sup> 4<sup>andincomparablesupports</sup><sup>_T_0(</sup><sup>_ω_1)</sup><sup>_, T_0(</sup><sup>_ω_2))andset</sup> _p_<sup>(1)</sup> _j_ := _wj_ ( _ω_ 2) and _p_<sup>(2)</sup> _j_ := _wj_ ( _ω_ 1) for all _j ∈ U_ . Then _ω_ 1 is independent of **p**<sup>(1)</sup> and leaves _H_ 1 := _{j_ : _wj_ ( _ω_ 2) _≥ wj_ ( _ω_ 1) _}_ affordable, while _ω_ 2 is independent of **p**<sup>(2)</sup> and leaves _H_ 2 := _{j_ : _wj_ ( _ω_ 1) _≥ wj_ ( _ω_ 2) _}_ affordable, so _H_ 1 _∪ H_ 2 = _U_ : under either ordering of ( _ω_ 1 _, ω_ 2), intersecting with the second vector’s threshold set concentrates on items where the first price vector is high, violating (c). 

To rule out such cycles of length at most _t_ , we index weight vectors by the vertices of a directed graph _G_ = ([ _V_ 0] _, EG_ ) of girth greater than _t_ in which every small vertex set has a common out-neighbor. For any vertex subset _A ⊆_ [ _V_ 0], write 



<!-- Start of picture text -->
Out G ( A ) := {︁ z ∈ [ V 0] : ( x, z )  ∈ EG for all x ∈ A }︁<br><!-- End of picture text -->

for its set of common out-neighbors. 

**Lemma 3.3** (High-girth digraph with common out-neighbors) **.** _For every pair of integers k ≥_ 2 _and g ≥_ 3 _, there exist an integer V_ 0 _with_ 2 _≤ V_ 0 _<_ 2<sup>16</sup><sup>_k_2</sup><sup>_g−_5</sup> _and a directed graph G_ = ([ _V_ 0] _, EG_ ) _satisfying:_ 

- _(i)_ Girth _≥ g_ : _G contains no closed directed walk_ ( _w_ 0 _, w_ 1 _, . . . , wρ_ ) _with wρ_ = _w_ 0 _,_ ( _ws−_ 1 _, ws_ ) _∈ EG for all s ∈_ [ _ρ_ ] _, and length ρ ∈_ [ _g −_ 1] _. In particular, every nonempty X ⊆_ [ _V_ 0] _of size |X| ≤ g −_ 1 _induces a DAG and admits a topological bijection_ pos : _X →_ [ _|X|_ ] _such that_ ( _x, y_ ) _∈ EG ∩_ ( _X × X_ ) _implies_ pos( _x_ ) _<_ pos( _y_ ) _(for g_ := _t_ + 1 _, this applies whenever |X| ≤ t)._ 

- _(ii)_ Common out-neighbors: _Every nonempty subset A ⊆_ [ _V_ 0] _with |A| ≤ k satisfies_ Out _G_ ( _A_ ) _̸_ = _∅._ 

17 

Property (i) alone holds for any finite DAG, whereas Property (ii) alone fails for every finite DAG because a sink has no outgoing edges. Reversing all arcs turns Property (ii) into Schütte’s property _Sk_ , introduced for tournaments by Erdős [17] (see [1, Theorem 1.2.1]); Anbalagan et al. [2], using difference covers of Haight [21], showed that finite digraphs of arbitrarily large girth satisfying property _Sk_ exist, and Appendix B gives a short predecessor-history lift of Erdős’s tournament with the explicit bound _V_ 0 _<_ 2<sup>16</sup><sup>_k_2</sup><sup>_g−_5</sup> . 

Given _G_ = ([ _V_ 0] _, EG_ ) and a pool size _N_ 0 _≥_ 1, assign each vertex _i ∈_ [ _V_ 0] a pool _I_<sup>(</sup><sup>_i_)</sup> := _{i} ×_ [ _N_ 0] of _N_ 0 weight vectors. Write _I_ :=<sup>⨆︁</sup><sup>_V_</sup> _i_ =1<sup>0</sup><sup>_I_(</sup><sup>_i_),write</sup><sup>_x_(</sup><sup>_α_) :=</sup><sup>_i_forthevertexowning</sup><sup>_α_= (</sup><sup>_i, ℓ_)</sup><sup>_∈I_,and</sup> set _J_ := _I × {_ 1 _, . . . , K −_ 1 _}_ with ch( _α, s_ ) := _α_ . Call _S ⊆J index-distinct_ if _|_ ch( _S_ ) _|_ = _|S|_ . Given weight vectors ( _ωα_ ) _α∈I ∈_ Ω<sup>_I_</sup> ch<sup>,foranyindex-distinct</sup><sup>_S⊆J_define</sup> 



<!-- Start of picture text -->
Y  ( S ) := ⋂︂ Ts ( ωα ) with Y  ( ∅ ) :=  U, π ( S ) := ∏︂ qs with π ( ∅ ) := 1 .<br>( α,s ) ∈S ( α,s ) ∈S<br><!-- End of picture text -->

To control density shifts in hypothesis (c) of Lemma 3.2 across at most _t_ telescoping steps on the two endpoints of a price interval, set 



<!-- Start of picture text -->
1<br>γ :=<br>16 t 2 ,<br><!-- End of picture text -->

so 2 _tγ_ = 8<sup><u>1</u></sup> _t_<sup>_<_</sup> 4<sup><u>1</u></sup> _t_<sup>.Forasubset</sup><sup>_A ⊆U_andascale</sup><sup>_s ∈{_1</sup><sup>_, . . . , K −_1</sup><sup>_}_,let</sup><sup>_Js_(</sup><sup>_A_)</sup><sup>_⊆I_bethesetof</sup> indices _α ∈I_ for which there exists an index-distinct set _S ⊆J_ with _|S| ≤ t −_ 1 and _α ∈/_ ch( _S_ ) such that _Y_ ( _S ∪{_ ( _α, s_ ) _}_ ) _̸_ = _∅_ and 



<!-- Start of picture text -->
d (︁ A | Y  ( S ∪{ ( α, s ) } ))︁ − d (︁ A | Y  ( S ))︁⃓⃓ ≥ γ<br>2 .<br><!-- End of picture text -->

Under a price vector **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>,definethesetof</sup><sup>_active_verticeswhoseweightvectorsshiftthedensity</sup> of some price threshold set _Q≤r_ ( **p** ) by at least<sup>_<u>γ</u>_</sup> 2<sup>:</sup> 

Act( **p** ) := {︁ _x ∈_ [ _V_ 0] : there exist _α ∈I_ ( _x_ ) and _r, s ∈{_ 1 _, . . . , K −_ 1 _}_ with _α ∈Js_ ( _Q≤r_ ( **p** ))}︁ _._ For any _B ⊆ U_ , **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>,and</sup><sup>_ω∈_Ωch,alsodefinethesurplusanditsmeanunder</sup><sup>_ν_Bern:</sup> 



<!-- Start of picture text -->
Surp B ( ω,  p ) := ∑︂(︁ wj ( ω )  − pj )︁+ , µB ( p ) := E ω∼ν Bern[︁Surp B ( ω,  p )]︁ ,<br>j∈B<br><!-- End of picture text -->

so _µU_ ( **0** ) _<_ 12<sup><u>1</u>byLemmaB.2(1).</sup> 

We fix a single deterministic collection ( _ωα_ ) _α∈I_ that holds uniformly across all **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>:</sup> (C1) gives hypothesis (b) of Lemma 3.2; (C2) bounds _|_ Act( **p** ) _| ≤ N_ act( _t_ ) so Lemma 3.3(ii) guarantees Out _G_ (Act( **p** )) _̸_ = _∅_ ; and (C3) ensures that for every subset _B ⊆ U_ , in each vertex’s pool of size _N_ 0 = _V_ 0 _u_<sup>4</sup> , fewer than _u_ vectors have Surp _B_ ( _ωα,_ **p** ) deviating from the common mean _µB_ ( **p** ) by more than 3 _u_<sup>_−_1</sup><sup>_/_3</sup> . 

**Lemma 3.4** (Existence of deterministic weight pools) **.** _For every integer t ≥_ 2 _, let N_ act = _N_ act( _t_ ) _≥_ 2 _, V_ 0 = _V_ 0( _t_ ) _≥_ 2 _, and m_ 0( _t_ ) _<_ 2<sup>225</sup><sup>_t_log2</sup><sup>_t_</sup> _be the explicit parameters fixed in Appendix B, and let G_ = ([ _V_ 0] _, EG_ ) _be the digraph from Lemma 3.3 at_ ( _k, g_ ) = ( _N_ act _, t_ + 1) _. Then for every integer u ≥ m_ 0( _t_ ) _, setting U_ := [ _u_ ] _and N_ 0 := _V_ 0 _u_<sup>4</sup> _, there exists a fixed deterministic collection_ ( _ωα_ ) _α∈I ∈_ Ω<sup>_I_</sup> ch<sup>_satisfying:_</sup> _(C1) For every index-distinct S ⊆J with_ 0 _≤|S| ≤ t, |Y_ ( _S_ ) _| ≥_<sup><u>1</u></sup> 2<sup>_uπ_(</sup><sup>_S_)</sup><sup>_._</sup> 

18 

- _(C2) For every_ **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>_,|_Act(</sup><sup>**p**)</sup><sup>_| ≤N_act</sup><sup>_._</sup> 

- _(C3) For every_ **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>_,everyB⊆U,andeveryi∈_[</sup><sup>_V_0]</sup><sup>_,fewerthanuindicesα∈I_(</sup><sup>_i_)</sup><sup>_satisfy_</sup> _|_ Surp _B_ ( _ωα,_ **p** ) _− µB_ ( **p** ) _| >_ 3 _u_<sup>_−_1</sup><sup>_/_3</sup> _._ 

Lemmas 3.3 and 3.4 are proved in Appendix B. Fix _N_ act( _t_ ), _V_ 0( _t_ ), _G_ = ([ _V_ 0] _, EG_ ), an integer _u ≥ m_ 0( _t_ ), and deterministic weight pools ( _ωα_ ) _α∈I_ satisfying (C1)–(C3) for the remainder of this section. 

### **3.3 Buyer 1’s Valuation via Empirical Price Estimation** 

If Buyer 1’s valuation could observe **p** directly and restrict Buyer 1 to vertices in Out _G_ (Act( **p** )), then sorting any at most _t_ chosen vertices topologically in _G_ would already rule out backward density jumps. Because _v_ 1 _∼ D_ 1 is sampled independently of **p** and takes only a bundle _S ⊆ U_ as input, _v_ 1( _S_ ) instead draws a fresh random test vector _σ ∼ ν_ Bern as a price-estimation signal and estimates the price threshold sets _Q≤r_ ( **p** ) empirically from a subset _S_ sig _⊆ S ∩ T_ 0( _σ_ ). 

Set the slice-accuracy tolerance to 



<!-- Start of picture text -->
δ := γ 1<br>4 = 64 t 2 ,<br><!-- End of picture text -->

so _γ −_ 2 _δ_ =<sup>_<u>γ</u>_</sup> 2<sup>and2</sup><sup>_tγ_+ 8</sup><sup>_δ_=</sup> 8<sup><u>1</u></sup> _t_<sup>+</sup> 81 _t_<sup><u>2</u></sup><sup>_≤_</sup> 163 _t_<sup>_<_</sup> 4<sup><u>1</u></sup> _t_<sup>forall</sup><sup>_t ≥_2(andLemmaB.2(2)inAppendixB</sup> collects the resulting size bounds for _u ≥ m_ 0( _t_ )). For any weight vector _σ ∈_ Ωch, any subset _B ⊆ U_ , any slice _r ∈{_ 1 _, . . . , K −_ 1 _}_ , and any nonempty _Y ⊆ U_ , define the empirical slice density 



<!-- Start of picture text -->
d ˆ r ( σ, B | Y  ) := |B ∩ Wr ( σ )  ∩ Y | .<br>ρr|Y |<br><!-- End of picture text -->

Call _σ ∈_ Ωch _slice-accurate_ on a set _A ⊆ U_ if for every _s ∈{_ 0 _, . . . , K}_ and every index-distinct _S ⊆J_ with _|S| ≤ t_ (where _Y_ ( _S_ ) _̸_ = _∅_ by (C1)), 



<!-- Start of picture text -->
|Ws ( σ )  ∩ A ∩ Y ( S ) |<br>− d (︁ A | Y  ( S ))︁ ⃓ ⃓⃓ ≤ δ.<br>ρs|Y  ( S ) |<br><!-- End of picture text -->

Mirroring _Js_ ( _A_ ) and Act( **p** ) with threshold _γ_ in place of<sup>_<u>γ</u>_</sup> 2<sup>(leaving2</sup><sup>_δ_=</sup><sup>_<u>γ</u>_</sup> 2<sup>forsamplingerroracross</sup> two cells), for any _σ ∈_ Ωch, any _B ⊆ U_ , and any _r, s ∈{_ 1 _, . . . , K −_ 1 _}_ , let _J_<sup>ˆ︁</sup> _s_ ( _σ, B_ ; _r_ ) _⊆I_ be the set of indices _α ∈I_ for which some index-distinct _S ⊆J_ with _|S| ≤ t −_ 1 and _α ∈/_ ch( _S_ ) satisfies _d_ ˆ _r_ (︁ _σ, B | Y_ ( _S ∪{_ ( _α, s_ ) _}_ ))︁ _− d_ ˆ _r_ (︁ _σ, B | Y_ ( _S_ ))︁⃓⃓ _≥ γ,_ 

and define the empirically active vertices and allowed out-neighbors: 

Act(ˆ︃ _σ, B_ ) := {︁ _x ∈_ [ _V_ 0] : there exist _α ∈I_ ( _x_ ) and _r, s ∈{_ 1 _, . . . , K −_ 1 _}_ with _α ∈ J_ ˆ︁ _s_ ( _σ, B_ ; _r_ )}︁ _,_ Val( _σ, B_ ) := Out _G_ (︁ˆ︃Act( _σ, B_ ))︁ = {︁ _i ∈_ [ _V_ 0] : ( _x, i_ ) _∈ EG_ for all _x ∈_ Act(ˆ︃ _σ, B_ )}︁ _._ 

If Buyer 1 values items in _T_ 0( _σ_ ) by _wj_ ( _σ_ ), the unconstrained utility-maximizing subset of _T_ 0( _σ_ ) under **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>is</sup> 



<!-- Start of picture text -->
B 1( σ,  p ) :=  {j ∈ T 0( σ ) :  wj ( σ )  > pj}.<br><!-- End of picture text -->

Before defining _v_ 1, we check that whenever _σ_ is slice-accurate, Val( _σ, B_ 1( _σ,_ **p** )) always contains a common out-neighbor of Act( **p** ). 

19 

**Lemma 3.5** (Valid vertex at _B_ 1( _σ,_ **p** )) **.** _For every_ **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>_,thereexistsavertexi∗_(</sup><sup>**p**)</sup><sup>_∈_</sup> Out _G_ (Act( **p** )) _. Whenever σ ∈_ Ωch _is slice-accurate on Q≤r_ ( **p** ) _for all r ∈{_ 1 _, . . . , K −_ 1 _}, we have_ Act(<sup>ˆ︃</sup> _σ, B_ 1( _σ,_ **p** )) _⊆_ Act( **p** ) _and therefore i_<sup>_∗_</sup> ( **p** ) _∈_ Val( _σ, B_ 1( _σ,_ **p** )) _._ 

_Proof._ By (C2), _|_ Act( **p** ) _| ≤ N_ act, so Lemma 3.3(ii) gives a vertex _i_<sup>_∗_</sup> ( **p** ) _∈_ Out _G_ (Act( **p** )) (vacuously if Act( **p** ) = _∅_ ). 

For any _r ∈{_ 1 _, . . . , K −_ 1 _}_ , every item _j ∈ Wr_ ( _σ_ ) has _wj_ ( _σ_ ) = _τr_ , so _B_ 1( _σ,_ **p** ) _∩ Wr_ ( _σ_ ) = _Wr_ ( _σ_ ) _∩ Q≤r_ ( **p** ). Slice-accuracy of _σ_ on _Q≤r_ ( **p** ) gives 



<!-- Start of picture text -->
d ˆ r (︁ σ, B 1( σ,  p )  | Y  ( S ))︁ − d (︁ Q≤r ( p )  | Y  ( S ))︁⃓⃓ ≤ δ<br><!-- End of picture text -->

for every index-distinct _S ⊆J_ with _|S| ≤ t_ . By the triangle inequality, any pair ( _S, α_ ) with _|d_<sup>ˆ</sup> _r_ ( _σ, B_ 1( _σ,_ **p** ) _| Y_ ( _S ∪{_ ( _α, s_ ) _}_ )) _−d_<sup>ˆ</sup> _r_ ( _σ, B_ 1( _σ,_ **p** ) _| Y_ ( _S_ )) _| ≥ γ_ satisfies _|d_ ( _Q≤r_ ( **p** ) _| Y_ ( _S ∪{_ ( _α, s_ ) _}_ )) _− d_ ( _Q≤r_ ( **p** ) _| Y_ ( _S_ )) _| ≥ γ −_ 2 _δ_ =<sup>_<u>γ</u>_</sup> 2<sup>.Thus</sup> _J_<sup>ˆ︁</sup> _s_ ( _σ, B_ 1( _σ,_ **p** ); _r_ ) _⊆Js_ ( _Q≤r_ ( **p** )) for all _r, s_ , which implies Act(ˆ︃ _σ, B_ 1( _σ,_ **p** )) _⊆_ Act( **p** ) and _i_<sup>_∗_</sup> ( **p** ) _∈_ Val( _σ, B_ 1( _σ,_ **p** )). 

We now define Buyer 1’s random valuation _v_ 1 _∼ D_ 1. Draw _σ ∼ ν_ Bern and an independent uniform tuple _ℓ_ = ( _ℓ_ 1 _, . . . , ℓV_ 0) _∼_ Unif([ _N_ 0]<sup>_V_0</sup> ), and for each vertex _i ∈_ [ _V_ 0] write _αi_ ( _ℓ_ ) := ( _i, ℓi_ ) _∈I_<sup>(</sup><sup>_i_)</sup> and _ωi_ ( _ℓ_ ) := _ωαi_ ( _ℓ_ ) for the weight vector drawn from vertex _i_ ’s pool. On any nonempty bundle _S ⊆ U_ , _v_ 1<sup>_σ,ℓ_(</sup><sup>_S_)choosesasubset</sup><sup>_S_sig</sup><sup>_⊆S ∩T_0(</sup><sup>_σ_)(soenlarging</sup><sup>_S_nevershrinksthefeasiblechoices)andan</sup> allowed vertex _i ∈_ Val( _σ, S_ sig), sums _wj_ ( _σ_ ) on _S_ sig and _wj_ ( _ωi_ ( _ℓ_ )) on _S \ T_ 0( _σ_ ), and caps the sum at <u>14</u><sup>atopabasevalueof1:set</sup><sup>_v_</sup> 1<sup>_σ,ℓ_(</sup><sup>_∅_) := 0and,foreverynonempty</sup><sup>_S⊆U_,</sup> 



<!-- Start of picture text -->
v 1 σ,ℓ ( S ) := 1 + max min⎛ ∑︂ wj ( σ ) + ∑︂ wj (︁ ωi ( ℓ ))︁⎞ (3.4)<br>S sig ⊆S∩T 0( σ ) 4 ,<br>⎝ 1 j∈S sig j∈S\T 0( σ ) ⎠ .<br>i∈ Val( σ,S sig)<br>Lemma 3.6 (Validity of v 1) . For every ( σ, ℓ ) ∈ Ωch  ×  [ N 0] V 0 , v 1 σ,ℓ ∈C sub( U ) and v 1 σ,ℓ ( S ) ∈ [1 , 5 4 ]<br>for every nonempty S ⊆ U .<br><!-- End of picture text -->

_Proof._ At _S_ sig = _∅_ , _d_<sup>ˆ</sup> _r_ ( _σ, ∅| Y_ ) = 0 everywhere, so Act<sup>ˆ︃</sup> ( _σ, ∅_ ) = _∅_ and Val( _σ, ∅_ ) = [ _V_ 0]. Thus ( _∅,_ 1) is always feasible in (3.4), and _v_ 1<sup>_σ,ℓ_(</sup><sup>_S_)</sup><sup>_∈_[1</sup><sup>_,_</sup><sup><u>5</u></sup> 4<sup>]foreverynonempty</sup><sup>_S⊆U_.Enlarging</sup><sup>_S_enlargesboth</sup> the feasible pairs ( _S_ sig _, i_ ) and the nonnegative sum over _S \ T_ 0( _σ_ ), so _v_ 1<sup>_σ,ℓ_</sup> is monotone. For any nonempty _A, B ⊆ U_ , _v_ 1<sup>_σ,ℓ_(</sup><sup>_A ∪B_)</sup><sup>_≤_</sup><sup><u>5</u></sup> 4<sup>_<_1 + 1</sup><sup>_≤v_</sup> 1<sup>_σ,ℓ_(</sup><sup>_A_) +</sup><sup>_v_</sup> 1<sup>_σ,ℓ_(</sup><sup>_B_),so</sup><sup>_v_</sup> 1<sup>_σ,ℓ_</sup> is subadditive. 

### **3.4 The Bundle Family** _F_ **and Proof of Requirement 1** 

Under a fixed price vector **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>,whatdoesautility-maximizingbundle</sup><sup>_S_1of</sup><sup>_v_</sup> 1<sup>_σ,ℓ_</sup> force onto an affordable remaining bundle _F ⊆ U \ S_ 1 on a typical draw ( _σ, ℓ_ )? By (C3), every vertex _i ∈_ [ _V_ 0] yields surplus on _U \ T_ 0( _σ_ ) within _±_ 3 _u_<sup>_−_1</sup><sup>_/_3</sup> of the same mean _µU \T_ 0( _σ_ )( **p** ). Comparing Buyer 1’s chosen pair ( _S_ sig _, i_<sup>_′_</sup> ) in (3.4) against ( _B_ 1( _σ,_ **p** ) _, i_<sup>_∗_</sup> ( **p** )) therefore shows that _S_ sig can lose at most 6 _u_<sup>_−_1</sup><sup>_/_3</sup> of surplus on _T_ 0( _σ_ ) relative to _B_ 1( _σ,_ **p** ), while optimality of _S_ 1 forces _pj ≥ wj_ ( _ωi′_ ( _ℓ_ )) on every unbought item _j ∈/ T_ 0( _σ_ ). Formally, for any _σ ∈_ Ωch and **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>,writeSurp</sup> 1<sup>(</sup><sup>_σ,_</sup><sup>**p**):=∑︁</sup> _j∈B_ 1( _σ,_ **p** )<sup>(</sup><sup>_wj_(</sup><sup>_σ_)</sup><sup>_−pj_),andfor</sup> any _S_ sig _⊆ T_ 0( _σ_ ) define the nonnegative value gap 



<!-- Start of picture text -->
∆1( σ, S sig ,  p ) := Surp1( σ,  p )  − ∑︂ (︁ wj ( σ )  − pj )︁<br>j∈S sig<br>=<br>∑︂ (︁ wj ( σ )  − pj )︁ + ∑︂ (︁ pj − wj ( σ ))︁ ≥ 0 .<br>j∈B 1( σ, p ) \S sig j∈S sig \B 1( σ, p )<br><!-- End of picture text -->

20 

Define _F ⊆_ 2<sup>_U_</sup> to consist of all subsets _F ⊆ U_ for which there exists a witness ( **p** _, σ, S_ sig _, α_ ) with **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>,</sup><sup>_σ∈_Ωch,</sup><sup>_S_sig</sup><sup>_⊆T_0(</sup><sup>_σ_),and</sup><sup>_α ∈I_satisfying:</sup> 

(W1) _σ_ is slice-accurate on _U_ and on _Q≤r_ ( **p** ) for all _r ∈{_ 0 _, . . . , K}_ ; 

(W2) ∆1( _σ, S_ sig _,_ **p** ) _≤_ 6 _u_<sup>_−_1</sup><sup>_/_3</sup> ; (W3) _x_ ( _α_ ) _∈_ Val( _σ, S_ sig); 

together with 

(F1) _p_ ( _F_ ) _≤ κ_ ; 

(F2) _pj ≥ wj_ ( _ωα_ ) for every _j ∈ F \ T_ 0( _σ_ ). 

With this family _F_ , Buyer 2’s deterministic valuation _v_ 2 _∈C_ sub( _U_ ) is given by (3.1). Lemma 3.7 establishes Requirement 1. 

**Lemma 3.7** (Remaining affordable bundles lie in _F_ ) **.** _For every_ **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>_,withprobabilitystrictly_</sup> _greater than_ 1 _− u_<sup><u>1</u></sup><sup>_over_(</sup><sup>_σ, ℓ_)</sup><sup>_∼ν_Bern</sup><sup>_×_Unif([</sup><sup>_N_0]</sup><sup>_V_0)</sup><sup>_,everyS_1</sup><sup>_∈_arg max</sup><sup>_S⊆U_(</sup><sup>_v_</sup> 1<sup>_σ,ℓ_(</sup><sup>_S_)</sup><sup>_−p_(</sup><sup>_S_))</sup><sup>_and_</sup> _every A ⊆ U \ S_ 1 _with p_ ( _A_ ) _≤ κ satisfy A ∈F ._ 

_Proof._ Fix **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>.</sup> 

**Step 1: High-probability good draw and cap inactivity.** By Lemma B.3 in Appendix B, _σ ∼ ν_ Bern satisfies (W1) with probability _>_ 1 _− u_<sup>_−_3</sup> . When (W1) holds, slice-accuracy on _U_ at _S_ = _∅_ gives _|Ws_ ( _σ_ ) _| ≤_ (1 + _δ_ ) _ρsu_ for every _s ∈{_ 0 _, . . . , K}_ , so Lemma B.2(1) gives 



<!-- Start of picture text -->
K K<br>∑︂ wj ( σ ) = ∑︂ τs|Ws ( σ ) | ≤ (1 +  δ ) ∑︂ τsρsu  = (1 +  δ ) E ω∼ν Bern wj ( ω ) < 3<br>j∈U s =0 s =0 [︃∑︂ j∈U ]︃ 2 · 12 1 = 1 8 .<br><!-- End of picture text -->

Conditioned on any _σ_ satisfying (W1), set _Bσ_ := _U \ T_ 0( _σ_ ) and let _E_ ( _σ,_ **p** ) be the event that for every vertex _i ∈_ [ _V_ 0], 



<!-- Start of picture text -->
Surp U (︁ ωi ( ℓ ) ,  0 )︁ − µU ( 0 )⃓⃓ ≤ 3 u− 1 / 3 and Surp Bσ (︁ ωi ( ℓ ) ,  p )︁ − µBσ ( p )⃓⃓ ≤ 3 u− 1 / 3 . (3.5)<br><!-- End of picture text -->

Because _ℓ ∼_ Unif([ _N_ 0]<sup>_V_0</sup> ) is independent of _σ_ , applying (C3) at ( _U,_ **0** ) and at ( _Bσ,_ **p** ) and taking a union bound over all _V_ 0 vertices bounds Pr[ _¬E_ ( _σ,_ **p** ) _| σ_ ] _≤_ 2 _·_<sup>_<u>V</u>_</sup> _N_<sup><u>0</u></sup> 0<sup>_<u>u</u>_=2</sup><sup>_u−_3.Since</sup><sup>_u>_2105by</sup> Lemma B.2(2), both (W1) and _E_ ( _σ,_ **p** ) hold simultaneously with probability _>_ 1 _−_ 3 _u_<sup>_−_3</sup> _>_ 1 _− u_<sup><u>1</u>.</sup> On this event, the first inequality of (3.5) and _µU_ ( **0** ) _<_ 12<sup><u>1</u>give∑︁</sup> _j∈U_<sup>_wj_(</sup><sup>_ωi_(</sup><sup>_ℓ_)) = Surp</sup> _U_<sup>(</sup><sup>_ωi_(</sup><sup>_ℓ_)</sup><sup>_,_</sup><sup>**0**)</sup><sup>_<_</sup> 121<sup>+ 3</sup><sup>_u−_1</sup><sup>_/_3</sup><sup>_<_</sup><sup><u>1</u></sup> 8<sup>forall</sup><sup>_i∈_[</sup><sup>_V_0].Combinedwith∑︁</sup> _j∈U_<sup>_wj_(</sup><sup>_σ_)</sup><sup>_<_</sup><sup><u>1</u></sup> 8<sup>,themin(</sup> 4<sup><u>1</u></sup><sup>_, ·_)capin(3.4)is</sup> strictly inactive for every _S ⊆ U_ and every _i ∈_ [ _V_ 0]. 

**Step 2: Comparing** _S_ 1 **against a candidate bundle** _S_<sup>_∗_</sup> **.** Fix ( _σ, ℓ_ ) on this good event, an optimal bundle _S_ 1 _∈_ arg max _S⊆U_ ( _v_ 1<sup>_σ,ℓ_(</sup><sup>_S_)</sup><sup>_−p_(</sup><sup>_S_)),andasubset</sup><sup>_A⊆U\ S_1with</sup><sup>_p_(</sup><sup>_A_)</sup><sup>_≤κ_</sup> (giving (F1)). Let _i_<sup>_∗_</sup> := _i_<sup>_∗_</sup> ( **p** ) _∈_ Val( _σ, B_ 1( _σ,_ **p** )) from Lemma 3.5, and set 



<!-- Start of picture text -->
S ∗ :=  B 1( σ,  p )  ⊔ {︁ j ∈ Bσ :  wj (︁ ωi∗ ( ℓ ))︁ > pj }︁ .<br><!-- End of picture text -->

If _S_<sup>_∗_</sup> = _∅_ , then _B_ 1( _σ,_ **p** ) = _∅_ (so ∆1( _σ, ∅,_ **p** ) = 0 and _i_<sup>_∗_</sup> _∈_ [ _V_ 0] = Val( _σ, ∅_ )) and every _j ∈ Bσ ⊇ A \ T_ 0( _σ_ ) satisfies _pj ≥ wj_ ( _ωi_<sup>_∗_</sup> ( _ℓ_ )). Hence ( **p** _, σ, ∅, αi_<sup>_∗_</sup> ( _ℓ_ )) witnesses _A ∈F_ . 

21 

Assume now that _S_<sup>_∗̸_</sup> = _∅_ . Evaluating (3.4) on _S_<sup>_∗_</sup> at ( _B_ 1( _σ,_ **p** ) _, i_<sup>_∗_</sup> ) with the cap inactive and applying (3.5) yields 



<!-- Start of picture text -->
v 1 σ,ℓ ( S 1)  − p ( S 1)  ≥ v 1 σ,ℓ ( S∗ )  − p ( S∗ )<br>≥ 1 + Surp1( σ,  p ) + Surp Bσ (︁ ωi∗ ( ℓ ) ,  p )︁<br>≥ 1 + Surp1( σ,  p ) +  µBσ ( p )  − 3 u − 1 / 3 >  0 .<br><!-- End of picture text -->

In particular, _S_ 1 _̸_ = _∅_ because _v_ 1<sup>_σ,ℓ_(</sup><sup>_∅_)</sup><sup>_−p_(</sup><sup>_∅_) = 0.</sup> 

_̸_ Choose a pair ( _S_ sig _, i_<sup>_′_</sup> ) with _S_ sig _⊆ S_ 1 _∩ T_ 0( _σ_ ) and _i_<sup>_′_</sup> _∈_ Val( _σ, S_ sig) attaining _v_ 1<sup>_σ,ℓ_(</sup><sup>_S_1)in(3.4),</sup> which gives (W3) for _αi′_ ( _ℓ_ ). Since _S_ sig and _S_ 1 _\ T_ 0( _σ_ ) are disjoint subsets of _S_ 1 and **p** _≥_ **0** , we have _p_ ( _S_ 1) _≥ p_ ( _S_ sig) + _p_ ( _S_ 1 _\ T_ 0( _σ_ )) and<sup>∑︁</sup> _j∈S_ 1 _\T_ 0( _σ_ )<sup>(</sup><sup>_wj_(</sup><sup>_ωi′_(</sup><sup>_ℓ_))</sup><sup>_−pj_)</sup><sup>_≤_Surp</sup> _Bσ_<sup>(</sup><sup>_ωi′_(</sup><sup>_ℓ_)</sup><sup>_,_</sup><sup>**p**).Using</sup> the definition of ∆1 and (3.5) gives 



<!-- Start of picture text -->
v 1 σ,ℓ ( S 1)  − p ( S 1)  ≤ 1 + ∑︂ (︁ wj ( σ )  − pj )︁ + ∑︂ (︁ wj (︁ ωi′ ( ℓ ))︁ − pj )︁<br>j∈S sig j∈S 1 \T 0( σ )<br>≤ 1 + Surp1( σ,  p )  − ∆1( σ, S sig ,  p ) + Surp Bσ (︁ ωi′ ( ℓ ) ,  p )︁<br>≤ 1 + Surp1( σ,  p ) +  µBσ ( p ) + 3 u − 1 / 3 − ∆1( σ, S sig ,  p ) .<br><!-- End of picture text -->

Comparing the upper and lower bounds cancels 1 + Surp1( _σ,_ **p** ) + _µBσ_ ( **p** ) and gives ∆1( _σ, S_ sig _,_ **p** ) _≤_ 6 _u_<sup>_−_1</sup><sup>_/_3</sup> , proving (W2). 

**Step 3: Price lower bound on unbought items outside** _T_ 0( _σ_ ) **.** Take any item _j ∈ A \ T_ 0( _σ_ ), so _j ∈/ S_ 1 and _j ∈/ T_ 0( _σ_ ). The pair ( _S_ sig _, i_<sup>_′_</sup> ) remains feasible for _S_ 1 _∪{j}_ in (3.4). Because the min(<sup><u>1</u></sup> 4<sup>_, ·_)capisinactive,adding</sup><sup>_j_to</sup><sup>_S_1raises</sup><sup>_v_</sup> 1<sup>_σ,ℓ_</sup> by at least _wj_ ( _ωi′_ ( _ℓ_ )) and raises the price by _pj_ . Optimality of _S_ 1 forces _pj ≥ wj_ ( _ωi′_ ( _ℓ_ )), proving (F2). Hence ( **p** _, σ, S_ sig _, αi′_ ( _ℓ_ )) satisfies (W1)–(W3) and (F1)–(F2), so _A ∈F_ . 

### **3.5 Empirical Density Bounds and Proof of Requirement 2** 

To verify hypothesis (c) of Lemma 3.2 on any _k ≤ t_ sets in _F_ , we first convert the value gap (W2) and slice-accuracy (W1) into two-sided bounds between empirical slice densities and true price-interval densities; this one-scale shift on each endpoint is the reason hypothesis (c) trims two scales from each end of _{L, . . . , R}_ . 

**Lemma 3.8** (Two-sided empirical density bounds) **.** _For any witness_ ( **p** _, σ, S_ sig _, α_ ) _of a set in F, every slice r ∈{_ 1 _, . . . , K −_ 1 _}, and every index-distinct S ⊆J with |S| ≤ t, setting Y_ := _Y_ ( _S_ ) _,_ 



<!-- Start of picture text -->
d (︁ Q≤r− 1( p )  | Y )︁ − 2 δ ≤ d ˆ r ( σ, S sig | Y  ) ≤ d (︁ Q≤r +1( p )  | Y )︁ + 2 δ.<br><!-- End of picture text -->

_Therefore, for all integers_ 1 _≤ L and L_ + 4 _≤ R ≤ K,_ 

_d_ (︁ _UL_ +2 _,R−_ 2( **p** ) _| Y_ )︁ _−_ 4 _δ ≤ d_ ˆ _R−_ 1( _σ, S_ sig _| Y_ ) _− d_ ˆ _L_ ( _σ, S_ sig _| Y_ ) _≤ d_ (︁ _UL,R_ ( **p** ) _| Y_ )︁ + 4 _δ._ (3.6) 

_Proof._ Define the sets of strongly misclassified items on slice _Wr_ ( _σ_ ): 



<!-- Start of picture text -->
Er − := (︁ Wr ( σ )  ∩ Q≤r− 1( p ))︁ \ S sig , Er + := (︁ Wr ( σ )  ∩ S sig)︁ \ Q≤r +1( p ) .<br><!-- End of picture text -->

By Lemma B.2(1), 2 _τr−_ 1 _< τr <_ 2<sup><u>1</u></sup><sup>_τr_+1and</sup><sup>_τr>_</sup><sup><u>12</u></sup> _u_<sup>.Every</sup><sup>_j∈E_</sup> _r_<sup>_−_satisfies</sup><sup>_wj_(</sup><sup>_σ_)</sup><sup>_−pj> τr−τr−_1</sup><sup>_>_</sup> <u>12</u><sup>_τr>_</sup> _u_<sup><u>6</u>andliesin</sup><sup>_B_1(</sup><sup>_σ,_</sup><sup>**p**)</sup><sup>_\ S_sig.Every</sup><sup>_j∈E_</sup> _r_<sup>+satisfies</sup><sup>_pj−wj_(</sup><sup>_σ_)</sup><sup>_≥τr_+1</sup><sup>_−τr>τr>_</sup><sup><u>12</u></sup> _u_<sup>and</sup> 

22 

lies in _S_ sig _\ B_ 1( _σ,_ **p** ). By (W2), ∆1( _σ, S_ sig _,_ **p** ) _≤_ 6 _u_<sup>_−_1</sup><sup>_/_3</sup> , so max( _|Er_<sup>_−|, |E_</sup> _r_<sup>+</sup><sup>_|_)</sup><sup>_< u_2</sup><sup>_/_3.By(C1)and</sup> Lemma B.2(2), _ρr|Y | ≥_<sup><u>1</u></sup> 2<sup>_δ−_1</sup><sup>_u_11</sup><sup>_/_12,so</sup><sup>_|E_</sup> _r_<sup>_±|/_(</sup><sup>_ρr|Y |_)</sup><sup>_<_2</sup><sup>_u−_1</sup><sup>_/_4</sup><sup>_δ< δ_.</sup> 

Set inclusion on _Wr_ ( _σ_ ) _∩ Y_ gives 



<!-- Start of picture text -->
|Wr ( σ )  ∩ Q≤r− 1( p )  ∩ Y | − |Er −| r |<br>.<br>≤ d ˆ r ( σ, S sig | Y  ) ≤ |Wr ( σ )  ∩ Q≤r +1( p )  ∩ Y |  + |E +<br>ρr|Y | ρr|Y |<br><!-- End of picture text -->

Applying slice-accuracy (W1) of _σ_ on _Q≤r−_ 1( **p** ) and _Q≤r_ +1( **p** ) bounds the two main ratios within _±δ_ of _d_ ( _Q≤r−_ 1( **p** ) _| Y_ ) and _d_ ( _Q≤r_ +1( **p** ) _| Y_ ), which proves the single-slice inequality. Subtracting the inequality at _r_ = _L ∈{_ 1 _, . . . , K −_ 1 _}_ from the inequality at _r_ = _R −_ 1 _∈{_ 1 _, . . . , K −_ 1 _}_ gives (3.6). 

We now combine Lemmas 3.2–3.8 to prove Requirement 2 and complete Theorem 3.1. 

_Proof of Theorem 3.1._ For any integer _u_ with log<sup>(3)</sup> _u ≥_ 128, set _t_ := _⌊_<sup>log(3)</sup><sup>_u_</sup> 5 log<sup>(4)</sup> _u_<sup>_⌋_.On[128</sup><sup>_, ∞_),the</sup> map _y ↦→ y/_ (5 log2 _y_ ) is strictly increasing with 128 _/_ 35 _>_ 3, so _t ≥_ 3 and _t_ = Θ(log<sup>(3)</sup> _u/_ log<sup>(4)</sup> _u_ ). Also _t <_ log<sup>(3)</sup> _u_ gives log2 _t <_ log<sup>(4)</sup> _u_ and 5 _t_ log2 _t <_ log<sup>(3)</sup> _u_ , so Lemma 3.4 gives _m_ 0( _t_ ) _<_ 2<sup>225</sup><sup>_t_log2</sup><sup>_t_</sup> _< u_ . Instantiate the construction above at this _t_ and _u > m_ 0( _t_ ). 

By Lemma 3.6, _D_ 1 is finitely supported on _C_ sub( _U_ ) and satisfies _v_ 1( _S_ ) _∈_ [1 _,_ 4<sup><u>5</u>] on every nonempty</sup> _S ⊆ U_ . By construction, _v_ 2 _∈C_ sub( _U_ ) and _v_ 2( _A_ ) _≤_ 1 for every _A ∈F_ , so Lemma 3.7 establishes Property (2). 

It remains to prove _v_ 2( _U_ ) = _t_ + 1, i.e., that no _k ≤ t_ sets in _F_ cover _U_ . Fix any 1 _≤ k ≤ t_ and any _F_ 1 _, . . . , Fk ∈F_ . For each _a ∈_ [ _k_ ], let ( **p**<sup>(</sup><sup>_a_)</sup> _, σa, S_ sig<sup>(</sup><sup>_a_)</sup><sup>_, αa_)witness</sup><sup>_Fa∈F_,andwrite</sup> _za_ := _x_ ( _αa_ ) _∈_ Val( _σa, S_ sig<sup>(</sup><sup>_a_)).</sup> 

**Step 1: Topological ordering and stripping test items.** Let _X_ := _{z_ 1 _, . . . , zk} ⊆_ [ _V_ 0]. Since 1 _≤|X| ≤ t_ , Lemma 3.3(i) yields a topological bijection pos : _X →_ [ _|X|_ ] such that ( _x, y_ ) _∈ EG ∩_ ( _X × X_ ) implies pos( _x_ ) _<_ pos( _y_ ). List the distinct indices in _{α_ 1 _, . . . , αk}_ as _β_ 1 _, . . . , βr ∈I_ (1 _≤ r ≤ k ≤ t_ ), ordered so that pos( _x_ ( _β_ 1)) _≤· · · ≤_ pos( _x_ ( _βr_ )). Set _ωb_ := _ωβb_ for _b ∈_ [ _r_ ], let _ϕ_ : [ _k_ ] _→_ [ _r_ ] be the map with _αa_ = _βϕ_ ( _a_ ), and set _Ha_ := _Fa \ T_ 0( _σa_ ) for each _a ∈_ [ _k_ ]. 

**Step 2: Direct verification of hypotheses (a)–(c) of Lemma 3.2.** We check hypotheses (a)– (c) for ( _H_ 1 _, . . . , Hk_ ), ( **p**<sup>(1)</sup> _, . . . ,_ **p**<sup>(</sup><sup>_k_)</sup> ), ( _ω_ 1 _, . . . , ωr_ ), and _ϕ_ : [ _k_ ] _→_ [ _r_ ]. 

- (a) For each _a ∈_ [ _k_ ], _Ha ⊆ Fa_ and (F1) give _p_<sup>(</sup><sup>_a_)</sup> ( _Ha_ ) _≤ p_<sup>(</sup><sup>_a_)</sup> ( _Fa_ ) _≤ κ_ , and (F2) gives _p_<sup>(</sup> _j_<sup>_a_)</sup> _≥ wj_ ( _ωαa_ ) = _wj_ ( _ωϕ_ ( _a_ )) for every _j ∈ Ha_ = _Fa \ T_ 0( _σa_ ). 

- (b) For any 1 _≤ s_ 1 _< · · · < sr < K_ , let _S_ 0 := _∅_ , _Sb_ := _{_ ( _β_ 1 _, s_ 1) _, . . . ,_ ( _βb, sb_ ) _}_ for _b ∈_ [ _r_ ], so _Yb_ = _Y_ ( _Sb_ ) for _b ∈{_ 0 _, . . . , r}_ . Since _Sr_ is index-distinct of size _r ≤ t_ , property (C1) gives _|Yr| ≥_<sup><u>1</u></sup> 2<sup>_u_∏︁</sup><sup>_r_</sup> _q_ =1<sup>_qs_</sup> _q_<sup>.</sup> 

- (c) Fix any 1 _≤ s_ 1 _< · · · < sr < K_ , any _a ∈_ [ _k_ ] with _i_ := _ϕ_ ( _a_ ), and any integers 1 _≤ L_ and _L_ + 4 _≤ R ≤ K_ . For every _b ∈{i, . . . , r}_ , we have pos( _x_ ( _βb_ )) _≥_ pos( _x_ ( _βi_ )) = pos( _za_ ), so ( _x_ ( _βb_ ) _, za_ ) _∈/ EG_ (including when _x_ ( _βb_ ) = _za_ , since girth _> t ≥_ 2 rules out self-loops). Because (W3) gives _za ∈_ Val( _σa, S_ sig<sup>(</sup><sup>_a_)) = Out</sup><sup>_G_(</sup> Act<sup>ˆ︃</sup> ( _σa, S_ sig<sup>(</sup><sup>_a_))),itfollowsthat</sup><sup>_x_(</sup><sup>_βb_)</sup><sup>_∈/_</sup> Act<sup>ˆ︃</sup> ( _σa, S_ sig<sup>(</sup><sup>_a_))forevery</sup> _b ∈{i, . . . , r}_ . 

Write _d_<sup>ˆ</sup> _s_ ( _Y_ ) := _d_<sup>ˆ</sup> _s_ ( _σa, S_ sig<sup>(</sup><sup>_a_)</sup><sup>_| Y_) for</sup><sup>_s ∈{L, R −_1</sup><sup>_} ⊆{_1</sup><sup>_, . . . , K −_1</sup><sup>_}_.For each</sup><sup>_b ∈{i, . . . , r}_,we</sup> have _Yb_ = _Y_ ( _Sb−_ 1 _∪{_ ( _βb, sb_ ) _}_ ) with _Sb−_ 1 index-distinct of size _b −_ 1 _≤ t −_ 1 and _βb ∈/_ ch( _Sb−_ 1). 

23 

Since _x_ ( _βb_ ) _∈/_ Act<sup>ˆ︃</sup> ( _σa, S_ sig<sup>(</sup><sup>_a_)),both</sup><sup>_s ∈{L, R −_1</sup><sup>_}_satisfy</sup><sup>_|d_ˆ</sup><sup>_s_(</sup><sup>_Yb_)</sup><sup>_−d_ˆ</sup><sup>_s_(</sup><sup>_Yb−_1)</sup><sup>_| < γ_.Telescoping</sup> over _b_ = _i, . . . , r_ and applying the triangle inequality gives 



<!-- Start of picture text -->
r<br>(︁ d ˆ R− 1( Yr )  − d ˆ L ( Yr ))︁ − (︁ d ˆ R− 1( Yi− 1)  − d ˆ L ( Yi− 1))︁ ≤ ∑︂ ∑︂ d ˆ s ( Yb )  − d ˆ s ( Yb− 1)<br>b = i s∈{L, R− 1 }<br><  2( r − i  + 1) γ ≤ 2 tγ.<br><!-- End of picture text -->

Applying (3.6) of Lemma 3.8 on _Yr_ (lower bound) and on _Yi−_ 1 (upper bound) then yields 



<!-- Start of picture text -->
3<br>d (︁ UL +2 ,R− 2( p ( a ))  | Yr )︁ − d (︁ UL,R ( p ( a ))  | Yi− 1)︁ <  2 tγ  + 8 δ = 1<br>8 t + 8 1 t 2 ≤ 16 t < 4 1 t ,<br><!-- End of picture text -->

where the second-to-last inequality uses _t ≥_ 2. 

**Step 3: Applying Lemma 3.2 and adding back** _T_ 0( _σa_ ) **.** Lemma 3.2 produces scales 1 _≤ s_ 1 _< · · · < sr ≤ K −_ 1 such that _d_ (<sup>⋃︁</sup><sup>_k_</sup> _a_ =1<sup>_Ha|Yr_)</sup><sup>_≤_</sup> <u>34</u><sup>and</sup><sup>_|Yr|>_0.</sup> On this same cell _Yr_ , for each _a ∈_ [ _k_ ], slice-accuracy (W1) of _σa_ on _U_ gives _|Ws_ ( _σa_ ) _∩ Yr| ≤_ (1 + _δ_ ) _ρs|Yr|_ for every _s ∈{_ 0 _, . . . , K}_ . Summing over _s ∈{_ 0 _, . . . , K}_ and using 16 _tq_ 0 _<_ 1 from Lemma B.2(1) yields _|Yr ∩ T_ 0( _σa_ ) _| ≤_ (1 + _δ_ ) _q_ 0 _|Yr| <_ 8<sup><u>1</u></sup> _t_<sup>_|Yr|_.Because</sup><sup>_Fa⊆Ha ∪T_0(</sup><sup>_σa_)foreach</sup><sup>_a ∈_[</sup><sup>_k_],</sup> 



<!-- Start of picture text -->
k<br>d Fa Yr ≤ d Ha Yr + ∑︂ d (︁ T 0( σa )  | Yr )︁ < 3<br>(︃ a ⋃︂=1 k ) (︃ a ⋃︂=1 k )︃ a =1 4 +  k · 8 1 t ≤ 7 8 <  1 .<br><!-- End of picture text -->

Since _|Yr| >_ 0, at least<sup><u>1</u></sup> 8<sup>of</sup><sup>_Yr_liesoutside⋃︁</sup> _a_<sup>_k_</sup> =1<sup>_Fa_,so</sup><sup>_F_1</sup><sup>_, . . . , Fk_donotcover</sup><sup>_U_.Thus</sup><sup>_v_2(</sup><sup>_U_) =</sup> _t_ + 1. 

_Remark_ 3.9 (Origin of the log<sup>(4)</sup> _m_ factor) _._ The log<sup>(4)</sup> _m_ denominator in the Ω(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ) approximation lower bound of Theorem 1.3 comes from subdividing _{_ 1 _, . . . , K}_ into 4 _t_ disjoint subintervals across _r ≤ t_ nested rounds in Lemma 3.2, which requires _K_ = 2<sup>Θ(</sup><sup>_t_log</sup><sup>_t_)</sup> scales and hence _m_ 0( _t_ ) = 2<sup>22Θ(</sup><sup>_t_log</sup><sup>_t_)</sup> . 

## **A Adaptive Arrival Orders and Bayesian Revenue Maximization** 

This appendix proves the extensions announced in Section 1.2: the adaptive-order prophet lower bound (Theorem A.2, formalizing Remark 1.4) and the upper and lower bounds for multi-buyer Bayesian revenue maximization (Theorems A.3 and A.4, formalizing Theorem 1.5). Both lower bounds start by strengthening the affordability cap in Theorem 3.1(2) from _t_ + 1 to _t_ ( _t_ + 1) and recording the singleton bound _v_ 2( _{j}_ ) _≤_ 1. 

**Lemma A.1** (Blocking pair with affordability cap _t_ ( _t_ + 1) and bounded singletons) **.** _For every sufficiently large integer u, let U_ := [ _u_ ] _. Replacing κ_ := _t_ + 1 _in Section 3 by κ_ := _t_ ( _t_ + 1) _yields an integer t_ = Θ(log<sup>(3)</sup> _u/_ log<sup>(4)</sup> _u_ ) _, a finitely supported distribution D_ 1 _on C_ sub( _U_ ) _, and a deterministic valuation v_ 2 _∈C_ sub( _U_ ) _such that:_ 

- _(1) v_ 1( _S_ ) _∈_ [1 _,_<sup><u>5</u></sup> 4<sup>]</sup><sup>_foreveryv_1</sup><sup>_inthesupportofD_1</sup><sup>_andeverynonemptyS⊆U,whilev_2(</sup><sup>_U_) =</sup><sup>_t_+1</sup> _and v_ 2( _{j}_ ) _≤_ 1 _for every j ∈ U ._ 

- _(2) For every price vector_ **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>_,withprobabilitystrictlygreaterthan_1</sup><sup>_−_</sup> _u_<sup><u>1</u></sup><sup>_overv_1</sup><sup>_∼D_1</sup><sup>_,every_</sup> _utility-maximizing bundle S_ 1 _∈_ arg max _S⊆U_ ( _v_ 1( _S_ ) _− p_ ( _S_ )) _satisfies v_ 2( _A_ ) _≤_ 1 _for all A ⊆ U \ S_ 1 _with p_ ( _A_ ) _≤ t_ ( _t_ + 1) _._ 

24 

_Proof._ In Section 3 and Appendix B, the affordability cap _κ_ enters the parameter inequalities only through 8 _tκ < q_ 0<sup>_−_1</sup> = 2<sup>23</sup><sup>_t_</sup> in Lemma B.2(1) (used to establish (3.2)). For every integer _t ≥_ 2, setting _κ_ := _t_ ( _t_ + 1) satisfies _κ ≥_ 6 _>_ 2 and 8 _tκ_ = 8 _t_<sup>2</sup> ( _t_ + 1) _<_ 2<sup>3</sup><sup>_t_+4</sup> _<_ 2<sup>23</sup><sup>_t_</sup> = _q_ 0<sup>_−_1,soLemmas3.2–3.8,</sup> Appendix B, and the proof of Theorem 3.1 hold verbatim with _κ_ = _t_ ( _t_ +1). Finally, apply Lemma 3.7 at the constant price vector **p** = (2 _, . . . ,_ 2), where _v_ 1<sup>_σ,ℓ_(</sup><sup>_S_)</sup><sup>_≤_</sup><sup><u>5</u></sup> 4<sup>_<_2</sup><sup>_≤p_(</sup><sup>_S_)forallnonempty</sup><sup>_S⊆U_</sup> forces _S_ 1 = _∅_ and _p_ ( _{j}_ ) = 2 _< κ_ for every _j ∈ U_ . Since 1 _− u_<sup><u>1</u></sup><sup>_>_0,theeventofLemma3.7is</sup> nonempty, giving _{j} ∈F_ and hence _v_ 2( _{j}_ ) _≤_ 1 for all _j ∈ U_ . 

### **A.1 Adaptive-Order Prophet Lower Bound via the Symmetric** _t_ **-Block Lift** 

In the two-buyer instance of Theorem 1.3, an adaptive mechanism that chooses the buyer arrival order can defeat ( _v_ 1 _, v_ 2) by posting **p** = **0** and letting Buyer 2 arrive first. To rule out randomized, history-adaptive arrival orders and optional buyer opt-out, we symmetrize the construction across _n_ = _t_ buyers: buyer _i ∈_ [ _t_ ] has high value _v_ 2<sup>(</sup><sup>_i_)</sup> on her own block _Mi_ and acts as a scaled blocker <u>1</u> _t_<sup>_v_</sup> 1<sup>(</sup><sup>_i,k_)</sup> on every other block _Mk_ for _k̸_ = _i_ , so whichever buyer _i_<sup>_∗_</sup> buys first faces [ _m_ ] untouched and spoils all _t −_ 1 remaining blocks, as shown in Figure 2. **Theorem A.2** (Adaptive-order prophet lower bound) **.** _For all sufficiently large m, there exists a finitely supported product distribution D_ =<sup>∏︁</sup><sup>_n_</sup> _i_ =1<sup>_DionC_sub([</sup><sup>_m_])</sup><sup>_withn_=Θ(log(3)</sup><sup>_m/_log(4)</sup><sup>_m_)</sup> _buyers and_ E[OPT( _v_ )] _>_ 0 _such that every static anonymous item price vector yields expected social welfare at most O_ (log<sup>(4)</sup> _m/_ log<sup>(3)</sup> _m_ ) E[OPT( _v_ )] _, even if the mechanism chooses the buyer arrival order adaptively and at random, allows buyers to opt out, and breaks ties favorably._ 

_Proof._ For sufficiently large _m_ , set the block size _u_ := _⌊m/_ log<sup>(3)</sup> _m⌋_ and apply Lemma A.1 on a ground set of size _u_ to obtain _t_ = Θ(log<sup>(3)</sup> _u/_ log<sup>(4)</sup> _u_ ) _≥_ 2 together with _D_ 1 and _v_ 2. Since _u ≥_<sup>_~~√~~_</sup> _<u>m</u>_ for large _m_ , we have log<sup>(3)</sup> _u_ = log<sup>(3)</sup> _m − o_ (1), so _t_ = Θ(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ) = _o_ (log<sup>(3)</sup> _m_ ). In particular, for all sufficiently large _m_ we have _tu ≤ m_ and _u >_ 12 _t_<sup>2</sup> ( _t_ + 1). 

Set _n_ := _t_ and partition [ _tu_ ] = _M_ 1 _⊔· · · ⊔ Mt_ into _t_ disjoint blocks of size _u_ , with unused remainder _M_ 0 := [ _m_ ] _\_ [ _tu_ ]. On each block _Mk_ with _k ∈_ [ _t_ ], place a copy _v_ 2<sup>(</sup><sup>_k_)</sup> _∈C_ sub( _Mk_ ) of _v_ 2 and independent copies _v_ 1<sup>(</sup><sup>_i,k_)</sup> _∼ D_ 1 for _i ∈_ [ _t_ ] _\ {k}_ of _v_ 1 at block size _u_ , and define 



<!-- Start of picture text -->
Vi ( S ) :=  v 2 ( i )( S ∩ Mi ) + 1 ∑︂ v 1 ( i,k ) ( S ∩ Mk ) for S ⊆ [ m ] . (A.1)<br>t<br>k∈ [ t ] \{i}<br><!-- End of picture text -->

Each _Vi_ is drawn independently from a finitely supported distribution on _C_ sub([ _m_ ]). Allocating _Mi_ to buyer _i_ for all _i ∈_ [ _t_ ] shows E[OPT( _V_ )] _≥ t_ ( _t_ + 1). 

Fix any static anonymous item price vector **p** _∈_ R<sup>[</sup> _≥_<sup>_m_</sup> 0<sup>]andconsideranymechanismthatvisits</sup> buyers in any possibly randomized, history-adaptive order, and assigns each arriving buyer _i_ facing remaining items _Ri_ either _Si_ = _∅_ (opting out) or _Si ∈_ arg max _S⊆Ri_ ( _Vi_ ( _S_ ) _− p_ ( _S_ )). Condition on any internal randomness of the mechanism (independent of _V_ ), so that the adaptive arrival, opt-out, and tie-breaking rules are fixed. Set **p** ˜<sup>(</sup><sup>_k_)</sup> := _t_ **p** _|Mk_ for _k ∈_ [ _t_ ], and let _G_ ( **p** ) be the event that Lemma A.1(2) holds for all _t_ ( _t −_ 1) off-diagonal valuations _v_ 1<sup>(</sup><sup>_i,k_)</sup> against **p** ˜<sup>(</sup><sup>_k_)</sup> . Since _u >_ 12 _t_<sup>2</sup> ( _t_ + 1), <u>1</u> a union bound gives Pr[ _¬G_ ( **p** )] _≤_<sup>_t_</sup><sup><u>(</u></sup><sup>_t_</sup> _u_<sup>_−_1)</sup> _<_ 12( _t_ +1)<sup>.</sup> 

Notice that for every buyer _i ∈_ [ _t_ ] and every bundle _S ⊆_ [ _m_ ], the utility _Vi_ ( _S_ ) _− p_ ( _S_ ) decomposes additively across the disjoint blocks _M_ 0 _, M_ 1 _, . . . , Mt_ : 



<!-- Start of picture text -->
Vi ( S )  − p ( S ) =  −p ( S ∩ M 0) + (︁ v 2( i ) ( S ∩ Mi )  − p ( S ∩ Mi ) )︁ + ∑︂ (︃ 1 t v 1 ( i,k ) ( S ∩ Mk )  − p ( S ∩ Mk ))︃ .<br>k∈ [ t ] \{i}<br><!-- End of picture text -->

25 

Hence _S ∈_ arg max _B⊆R_ ( _Vi_ ( _B_ ) _− p_ ( _B_ )) on any available set _R ⊆_ [ _m_ ] implies that each block intersection _S ∩ Mk_ independently maximizes its corresponding block summand over subsets of _R ∩ Mk_ . 

Fix any realization _V ∈G_ ( **p** ). If every buyer opts out, realized welfare is 0; otherwise let _i_<sup>_∗_</sup> _∈_ [ _t_ ] be the _first_ buyer in the realized arrival order who does not opt out, selecting _Si_<sup>_∗_</sup> _∈_ arg max _S⊆Ri∗_ ( _Vi_<sup>_∗_</sup> ( _S_ ) _− p_ ( _S_ )). 

**First non-opting-out buyer** _i_<sup>_∗_</sup> **blocks every other block** _Mk_ **(** _k̸_ = _i_<sup>_∗_</sup> **).** Because all earlier buyers opted out and took _∅_ , buyer _i_<sup>_∗_</sup> faces _Ri_<sup>_∗_</sup> = [ _m_ ]. By the block decomposition above, on every block _Mk_ with _k̸_ = _i_<sup>_∗_</sup> buyer _i_<sup>_∗_</sup> selects 



<!-- Start of picture text -->
Si ∗ ∩ Mk ∈ arg max 1 ( S )  − p|Mk ( S ) = arg max v 1 ( i∗,k ) ( S )  − p ˜ ( k ) ( S ) .<br>S⊆Mk (︃ 1 t v ( i∗,k ) )︃ S⊆Mk (︂ )︂<br><!-- End of picture text -->

**Every later buyer** _k̸_ = _i_<sup>_∗_</sup> **gets at most** 1 **on** _Mk_ **.** Each later buyer _k̸_ = _i_<sup>_∗_</sup> who does not opt out faces _Rk ∩ Mk ⊆ Mk \_ ( _Si_<sup>_∗_</sup> _∩ Mk_ ) and, by the same block decomposition, selects _Sk ∩ Mk ∈_ arg max _S⊆Rk∩Mk_ ( _v_ 2<sup>(</sup><sup>_k_)(</sup><sup>_S_)</sup><sup>_−p|M_</sup> _k_<sup>(</sup><sup>_S_)).Since</sup><sup>_∅⊆Rk∩Mk_givesutility0,optimality</sup> gives _v_ 2<sup>(</sup><sup>_k_)(</sup><sup>_Sk∩Mk_)</sup><sup>_−p|M_</sup> _k_<sup>(</sup><sup>_Sk∩Mk_)</sup><sup>_≥_0,so</sup><sup>_p|M_</sup> _k_<sup>(</sup><sup>_Sk∩Mk_)</sup><sup>_≤v_</sup> 2<sup>(</sup><sup>_k_)(</sup><sup>_Sk∩Mk_)</sup><sup>_≤t_+ 1.Thus</sup> _p_ ˜<sup>(</sup><sup>_k_)</sup> ( _Sk ∩ Mk_ ) _≤ t_ ( _t_ + 1), and Lemma A.1(2) on _G_ ( **p** ) gives _v_ 2<sup>(</sup><sup>_k_)(</sup><sup>_Sk ∩Mk_)</sup><sup>_≤_1.</sup> Since off-diagonal blocks contribute at most<sup>_<u>t−</u>_</sup> _t_<sup><u>1</u></sup> _·_<sup><u>5</u></sup> 4<sup>_<_</sup> <u>54</u><sup>perbuyer,realizedwelfareis</sup><sup>_<_</sup> ( _t_ + 1 + 4<sup><u>5</u>) + (</sup><sup>_t −_1)(1 +</sup><sup><u>5</u></sup> 4<sup>) =</sup><sup><u>13</u></sup> 4<sup>_t_on</sup><sup>_G_(</sup><sup>**p**)and</sup><sup>_< t_(</sup><sup>_t_+ 1 +</sup><sup><u>5</u></sup> 4<sup>)</sup><sup>_<_2</sup><sup>_t_(</sup><sup>_t_+ 1)off</sup><sup>_G_(</sup><sup>**p**),giving</sup> 



<!-- Start of picture text -->
1<br>E [︄∑︂ i =1 t Vi ( Si )]︄ < 13 4 t  + 2 t ( t  + 1)  · 12( t  + 1) = 12 41 t < 2 7 t.<br><!-- End of picture text -->

Comparing with E[OPT( _V_ )] _≥ t_ ( _t_ +1) yields a welfare gap of at least<sup><u>2</u></sup> 7<sup>(</sup><sup>_t_+1) = Ω(log(3)</sup><sup>_m/_log(4)</sup><sup>_m_).</sup> 



<!-- Start of picture text -->
Block M 1 · · · Block Mi ∗ · · · Block Mt<br>Welfare separation:<br>Buyer 1 drops v 2 (1) to ≤ 1 1 t v 1 (1 ,i∗ ) 1 t v 1 (1 ,t ) Offline optimum OPT : allocate Mi<br>to buyer i along the diagonal<br>... (E[OPT]  ≥ t ( t  + 1)).<br>First buyer i ∗ 1 t v 1 ( i∗, 1) v 2 ( i∗ ) 1 t v 1 ( i∗,t ) First non-opting-out buyer i ∗ : faces<br>blocks M 1 value t +1 blocks Mt [ m ] untouched and spoils every other<br>block Mk ( k̸ =  i ∗ ).<br>...<br>Adaptive static prices: every later<br>Buyer t 1 t v 1 ( t, 1) 1 t v 1 ( t,i∗ ) v 2 ( t ) buyer gets ≤ 1 on Mk , giving total<br>drops to ≤ 1 welfare < 7 2 t .<br><!-- End of picture text -->

Figure 2: The symmetric _t_ -block cross-blocking lift (A.1), showing representative indices 1 _, i_<sup>_∗_</sup> _, t_ . Whichever buyer _i_<sup>_∗_</sup> acts first without opting out faces [ _m_ ] untouched and blocks every remaining block _Mk_ for _k̸_ = _i_<sup>_∗_</sup> for all subsequent buyers. 

### **A.2 Implications for Bayesian Revenue Maximization** 

Our bounds on DKL’s game and prophet inequalities also yield nearly tight bounds for multi-buyer Bayesian revenue maximization [23, 14, 3, 39, 36, 7, 9, 6]. 

26 

Let _M_ = [ _m_ ] with _m ≥_ 1 be a set of indivisible items and [ _n_ ] with _n ≥_ 1 be a set of buyers; for an _n_ -tuple _z_ = ( _z_ 1 _, . . . , zn_ ) and _i ∈_ [ _n_ ], write _z−i_ := ( _zk_ ) _k∈_ [ _n_ ] _\{i}_ . In the independent-items subadditive model of Rubinstein and Weinberg [36] and Cai and Zhao [9], each buyer _i ∈_ [ _n_ ] draws a private type _θi_ = ( _θi_ 1 _, . . . , θim_ ) _∼ Di_ :=<sup>∏︁</sup><sup>_m_</sup> _j_ =1<sup>_Dij_independentlyacrossbuyersanditems,whereeach</sup><sup>_Dij_</sup> is supported on a finite nonempty set Θ _ij_ , and her valuation _vi_ ( _θi, ·_ ) _∈C_ sub( _M_ ) on any bundle _S ⊆ M_ depends on _θi_ only through ( _θij_ ) _j∈S_ . Write Θ _i_ :=<sup>∏︁</sup><sup>_m_</sup> _j_ =1<sup>Θ</sup><sup>_ij_,</sup><sup>_D_:=∏︁</sup> _i_<sup>_n_</sup> =1<sup>_Di_,andOPT(</sup><sup>_v_(</sup><sup>_θ_))</sup> for the maximum welfare<sup>∑︁</sup><sup>_n_</sup> _i_ =1<sup>_vi_(</sup><sup>_θi, Ai_)overpairwisedisjointbundles</sup><sup>_A_1</sup><sup>_, . . . , An⊆M_.Caiand</sup> Zhao [9] compared optimal Bayesian incentive-compatible revenue against two dominant-strategy incentive-compatible sequential posted-price families: 

- **Optimal BIC revenue (** Rev( _D_ ) **):** An ex-post feasible direct mechanism _M_ maps each profile _θ ∈_<sup>∏︁</sup><sup>_n_</sup> _i_ =1<sup>Θ</sup><sup>_i_to a distribution over pairwise disjoint bundle tuples (</sup><sup>_S_1</sup><sup>_, . . . , Sn_) in</sup><sup>_M_and payments</sup> in R<sup>_n_</sup> , inducing interim bundle distributions _σ_<sup>_i_</sup> : Θ _i →_ ∆(2<sup>_M_</sup> ) and interim expected payments _ri_ : Θ _i →_ R. It is _Bayesian incentive-compatible_ (BIC) if<sup>∑︁</sup> _S⊆M_<sup>_σ_</sup> _S_<sup>_i_(</sup><sup>_θi_)</sup><sup>_vi_(</sup><sup>_θi, S_)</sup><sup>_−ri_(</sup><sup>_θi_)</sup><sup>_≥_</sup> ∑︁ _S⊆M_<sup>_σ_</sup> _S_<sup>_i_(</sup><sup>_θ_</sup> _i_<sup>_′_)</sup><sup>_vi_(</sup><sup>_θi, S_)</sup><sup>_−ri_(</sup><sup>_θ_</sup> _i_<sup>_′_)forall</sup><sup>_i∈_[</sup><sup>_n_]and</sup><sup>_θi, θ_</sup> _i_<sup>_′∈_Θ</sup><sup>_i_,and</sup><sup>_interimindividuallyrational_</sup> (IR) if<sup>∑︁</sup> _S⊆M_<sup>_σ_</sup> _S_<sup>_i_(</sup><sup>_θi_)</sup><sup>_vi_(</sup><sup>_θi, S_)</sup><sup>_−ri_(</sup><sup>_θi_)</sup><sup>_≥_0forall</sup><sup>_i, θi_(and</sup><sup>_dominant-strategyincentive-compatible_</sup> (DSIC) and _ex-post IR_ if truthfulness and nonnegativity of realized utility hold for every _θ−i_ and internal coin flip). Write Rev( _M_ ) :=<sup>∑︁</sup><sup>_n_</sup> _i_ =1<sup>E</sup><sup>_θ_</sup> _i_<sup>_∼D_</sup> _i_<sup>[</sup><sup>_ri_(</sup><sup>_θi_)]andRev(</sup><sup>_D_):=sup</sup> _M_<sup>Rev(</sup><sup>_M_)</sup> over all ex-post feasible, BIC, interim IR mechanisms. 

- **Rationed sequential posted-price mechanisms (** PostRev( _D_ ) **):** Under a fixed arrival order 1 _, . . . , n_ and deterministic per-buyer tie-breaking rules, a deterministic _RSPM_ posts personalized item prices _r_ ˆ _ij ∈_ [0 _, ∞_ ]; arriving buyer _i_ facing remaining items _R ⊆ M_ buys at most one item _j ∈ R_ maximizing _vi_ ( _θi, {j}_ ) _− r_ ˆ _ij ≥_ 0 and pays _r_ ˆ _ij_ , or takes _∅_ and pays 0. Write PostRev( _D_ ) for the supremum of expected revenue over deterministic RSPMs. More generally, a _randomized adaptive RSPM_ adaptively chooses the next unvisited buyer, personalized item prices, and tie-breaking from prior randomness and earlier purchases, selling at most one item per buyer. 

- **Anonymous sequential posted-price mechanisms with entry fees (** APostEnRev( _D_ ) **):** Under the same arrival order and tie-breaking rules, a deterministic _ASPE_ posts static anonymous item prices **p** _∈_ R<sup>_M_</sup> _≥_ 0<sup>andpersonalizedentry-feefunctions</sup><sup>_δi_: 2</sup><sup>_M→_R</sup><sup>_≥_0.Arrivingbuyer</sup><sup>_i_</sup> facing remaining items _R ⊆ M_ has post-entry utility _ui_ ( _θi, R_ ) := max _B⊆R_ ( _vi_ ( _θi, B_ ) _− p_ ( _B_ )) _≥_ 0; if she accepts entry (required when _ui > δi_ ( _R_ ), forbidden when _ui < δi_ ( _R_ ), and decided by her tie-breaking rule when _ui_ = _δi_ ( _R_ )), she buys _Bi ∈_ arg max _B⊆R_ ( _vi_ ( _θi, B_ ) _− p_ ( _B_ )) and pays _δi_ ( _R_ ) + _p_ ( _Bi_ ), and otherwise takes _∅_ and pays 0. Write APostEnRev( _D_ ) for the supremum of expected revenue over deterministic ASPEs. More generally, a _randomized adaptive ASPE_ draws static item prices **p** _∈_ R<sup>_M_</sup> _≥_ 0<sup>independentlyof</sup><sup>_θ_andadaptivelychoosesthenextunvisited</sup> buyer, nonnegative entry fee, and tie-breaking from prior randomness and earlier purchases. 

**Theorem A.3** (Bayesian revenue upper bound for the Cai–Zhao family) **.** _There is a universal constant C_ CZ _>_ 0 _such that for any n ≥_ 1 _buyers who are subadditive over m ≥_ 1 _independent items with product prior D, under every fixed arrival order and tie-breaking rule, deterministic RSPMs and ASPEs satisfy_ 



<!-- Start of picture text -->
Rev( D )  ≤ C CZ  α ( m ) max(︁PostRev( D ) , APostEnRev( D ))︁<br>=  O (log log log  m ) max(︁PostRev( D ) , APostEnRev( D ))︁ .<br><!-- End of picture text -->

_Proof._ In Cai and Zhao’s duality and core–tail framework [9] as refined by DKL [15, Section 5], the only non-constant factor enters through bounding the core contribution _V_<sup>¯</sup> rev( _M_ ) of truncated valuations _vi_<sup>_′_(</sup><sup>_θi, ·_)</sup><sup>_∈C_sub(</sup><sup>_M_)underafractionalallocation</sup><sup>_λ_¯</sup><sup>_∗_consistingofbundledistributions</sup> 

27 

_λ_ ¯<sup>_∗i,θ_</sup> _i ∈_ ∆(2<sup>_M_</sup> ) (after placing any unassigned mass on _∅_ , since _vi_<sup>_′_(</sup><sup>_θi, ∅_) = 0)whosetotalmarginal</sup> probability on each item _j ∈ M_ is at most 1 (<sup>∑︁</sup><sup>_n_</sup> _i_ =1<sup>E</sup><sup>_θ_</sup> _i_<sup>[∑︁</sup> _B∋j_<sup>_λ_¯</sup> _B_<sup>_∗i,θi_</sup> ] _≤_ 1), where 



<!-- Start of picture text -->
n<br>V ¯rev( A ) := ∑︂ E θi λ ¯ ∗ B i,θi vi ′ ( θi, B ∩ A ) ∈C sub( M ) for A ⊆ M.<br>i =1 [︄∑︂ B⊆M ]︄<br><!-- End of picture text -->

Applying Lemma 2.1 at a maximizer **q**<sup>_∗_</sup> _∈_ [0 _,_ 1]<sup>_M_</sup> of _G_ ( _V_<sup>¯</sup> rev) _≥ V_<sup>¯</sup> rev( _M_ ) _/α_ ( _m_ ) from Theorem 2.4 yields item prices **p** _∈_ R<sup>_M_</sup> _≥_ 0<sup>and</sup><sup>_λ ∈_∆(</sup><sup>**q**</sup><sup>_∗_)satisfying(2.1)for</sup><sup>_V_¯rev.Since</sup><sup>_λ_¯</sup> _B_<sup>_∗i,θi_</sup> _≥_ 0 and the item marginals of _λ_<sup>¯</sup><sup>_∗_</sup> sum to at most 1, every _S, T ⊆ M_ satisfy<sup>∑︁</sup><sup>_n_</sup> _i_ =1<sup>E</sup><sup>_θ_</sup> _i_ [︁∑︁ _B⊆M_<sup>_λ_¯</sup> _B_<sup>_∗i,θi_</sup> _p_ ( _B ∩_ ( _S \ T_ ))]︁ _≤_ ∑︁ _ni_ =1<sup>E</sup><sup>_θ_</sup> _i_ [︁∑︁ _B⊆M_<sup>_λ_¯</sup> _B_<sup>_∗i,θi_</sup> _p_ ( _B ∩ S_ )]︁ _≤ p_ ( _S_ ), so (2.1) gives 



<!-- Start of picture text -->
n V ¯rev( M )<br>p ( T ) + ∑︂ λS ∑︂ E θi λ ¯ ∗ B i,θi (︂ vi ′ (︁ θi, B ∩ ( S \ T ))︁ − p (︁ B ∩ ( S \ T ) ≥<br>S⊆M i =1 [︄∑︂ B⊆M )︁ )︂]︄ α ( m )<br><!-- End of picture text -->

for all _T ⊆ M_ . Sampling _B ∼ λ_<sup>¯</sup><sup>_∗i,θi_</sup> and an independent _S ∼ λ ∈_ ∆( **q**<sup>_∗_</sup> ) and outputting _B ∩ S_ defines per-buyer-type bundle distributions _λ_<sup>˜</sup><sup>_i,θi_</sup> _∈_ ∆(2<sup>_M_</sup> ) whose item- _j_ marginals are scaled by _qj_ ( _λ_ ) _≤ qj_<sup>_∗≤_1(preservingboththeper-buyermarginalboundsof</sup><sup>_λ_¯</sup><sup>_∗_andthetotalitem-marginal</sup> cap of 1), which establishes DKL’s Bayesian revenue item-pricing lemma [15, Section 5] with factor _α_ ( _m_ ) in place of _O_ (log log _m_ ). The remaining core–tail lemmas of [9, 15] apply verbatim. 

**Theorem A.4** (Bayesian revenue lower bound for the Cai–Zhao family) **.** _For all sufficiently large m, there exists an independent-items subadditive instance D of n_ = Θ(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ) _buyers over m items with_ Rev( _D_ ) _>_ 0 _on which every randomized adaptive RSPM and every randomized adaptive ASPE achieves expected revenue at most O_ (log<sup>(4)</sup> _m/_ log<sup>(3)</sup> _m_ ) Rev( _D_ ) _. In particular, under every fixed arrival order and tie-breaking rule,_ 



<!-- Start of picture text -->
log (4) m<br>max(︁PostRev( D ) , APostEnRev( D ))︁ ≤ O Rev( D ) ,<br>(︄ log (3) m )︄<br><!-- End of picture text -->

_even though a deterministic DSIC, ex-post IR bundle-pricing mechanism extracts expected revenue_ (1 _− o_ (1)) E[OPT( _v_ ( _θ_ ))] _._ 

_Proof._ We first make Buyer 1’s valuation item-independent in Step 1 and then lift the pair across _t_ blocks in Step 2. 

**Step 1: Making** _v_ 1 **item-independent.** Fix any integers _t ≥_ 2 and _u ≥ m_ 0( _t_ ), let _U_ := [ _u_ ], and start from the construction of Section 3 with affordability cap _κ_ = _t_ ( _t_ + 1) as in Lemma A.1. Define _F_<sup>_′_</sup> _⊆_ 2<sup>_U_</sup> identically to _F_ in Section 3.4 except with _κ_ = _t_ ( _t_ + 1) in (F1) and ∆1( _σ, S_ sig _,_ **p** ) _≤_ 7 _u_<sup>_−_1</sup><sup>_/_3</sup> in (W2), and define _v_ 2 _∈C_ sub( _U_ ) from _F_<sup>_′_</sup> via (3.1). Because _F ⊆F_<sup>_′_</sup> , Lemma A.1 gives _v_ 2( _{j}_ ) _≤_ 1 for all _j ∈ U_ , and in the proof of Lemma 3.8, replacing 6 _u_<sup>_−_1</sup><sup>_/_3</sup> by 7 _u_<sup>_−_1</sup><sup>_/_3</sup> changes max( _|Er_<sup>_−|, |E_</sup> _r_<sup>+</sup><sup>_|_)</sup><sup>_<_</sup> _u_<sup>2</sup><sup>_/_3</sup> to max( _|Er_<sup>_−|, |E_</sup> _r_<sup>+</sup><sup>_|_)</sup><sup>_<_</sup><sup><u>7</u></sup> 6<sup>_u_2</sup><sup>_/_3,whichstillsatisfies</sup><sup>_|E_</sup> _r_<sup>_±|/_(</sup><sup>_ρr|Y |_)</sup><sup>_<_</sup><sup><u>7</u></sup> 3<sup>_u−_1</sup><sup>_/_4</sup><sup>_δ< δ_since</sup><sup>_u >_2105by</sup> Lemma B.2(2). Hence Lemma 3.8 and the proof of _v_ 2( _U_ ) = _t_ + 1 in Theorem 3.1 hold unchanged for _F_<sup>_′_</sup> . 

In Section 3.1, _σ_ = ( _wj_ ( _σ_ )) _j∈U ∼ ν_ Bern already draws an independent coordinate _wj_ ( _σ_ ) _∈ {_ 0 _, τ_ 0 _, . . . , τK}_ for each item _j ∈ U_ . For any bundle _S ⊆ U_ , the sets _S ∩ T_ 0( _σ_ ) = _{j ∈ S_ : _wj_ ( _σ_ ) _>_ 0 _}_ and _S \ T_ 0( _σ_ ) = _{j ∈ S_ : _wj_ ( _σ_ ) = 0 _}_ , every slice _S_ sig _∩ Wr_ ( _σ_ ) = _{j ∈ S_ sig : _wj_ ( _σ_ ) = _τr}_ for _S_ sig _⊆ S ∩ T_ 0( _σ_ ) (and hence Val( _σ, S_ sig)), and<sup>∑︁</sup> _j∈S_ sig<sup>_wj_(</sup><sup>_σ_)alldependon</sup><sup>_σ_onlythrough</sup> ( _wj_ ( _σ_ )) _j∈S_ ; only the global tuple _ℓ ∈_ [ _N_ 0]<sup>_V_0</sup> in (3.4) coupled items. Give each item _j ∈ U_ its own 

28 

independent uniform tuple _ℓ_<sup>(</sup><sup>_j_)</sup> _∼_ Unif([ _N_ 0]<sup>_V_0</sup> ), set _θ_ 1 _,j_ := ( _wj_ ( _σ_ ) _, ℓ_<sup>(</sup><sup>_j_)</sup> ), and let Buyer 1 maximize over the tuples of items in _S_ : 



<!-- Start of picture text -->
v 1( θ 1 , ∅ ) := 0 , v 1( θ 1 , S ) := max 1 ( S ) for ∅̸  =  S ⊆ U.<br>j 0 ∈S vσ,ℓ ( j 0)<br><!-- End of picture text -->

Then _v_ 1( _θ_ 1 _, S_ ) depends only on ( _θ_ 1 _,j_ ) _j∈S_ , and maximizing over _j_ 0 _∈ S_ preserves monotonicity and the range [1 _,_<sup><u>5</u></sup> 4<sup>]onnonemptybundles,so</sup><sup>_v_1(</sup><sup>_θ_1</sup><sup>_, ·_)</sup><sup>_∈C_sub(</sup><sup>_U_).</sup> Fix any price vector **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>,let</sup><sup>_i∗_:=</sup><sup>_i∗_(</sup><sup>**p**)</sup><sup>_∈_Out</sup><sup>_G_(Act(</sup><sup>**p**))fromLemma3.5,andset</sup> _Bσ_ := _U \ T_ 0( _σ_ ). In the proof of Lemma 3.7, union-bounding (3.5) across all _u_ independent tuples _ℓ_<sup>(1)</sup> _, . . . , ℓ_<sup>(</sup><sup>_u_)</sup> replaces 2 _u_<sup>_−_3</sup> by 2 _u_<sup>_−_2</sup> since _N_ 0 = _V_ 0 _u_<sup>4</sup> , keeping total failure probability _< u_<sup>_−_3</sup> + 2 _u_<sup>_−_2</sup> _< u_<sup><u>1</u>andkeepingthemin(</sup> 4<sup><u>1</u></sup><sup>_, ·_)capin(3.4)strictlyinactiveforevery</sup><sup>_j_0</sup><sup>_∈U_and</sup> _i ∈_ [ _V_ 0]. 

On this good event, Lemma 3.5 gives _i_<sup>_∗_</sup> _∈_ Val( _σ, B_ 1( _σ,_ **p** )). Fix any optimal bundle _S_ 1 _∈_ arg max _S⊆U_ ( _v_ 1( _θ_ 1 _, S_ ) _− p_ ( _S_ )) and any _A ⊆ U \ S_ 1 with _p_ ( _A_ ) _≤ t_ ( _t_ + 1), and set _S_<sup>_∗_(</sup><sup>_j_0)</sup> := _B_ 1( _σ,_ **p** ) _⊔ {j ∈ Bσ_ : _wj_ ( _ωi_<sup>_∗_</sup> ( _ℓ_<sup>(</sup><sup>_j_0)</sup> )) _> pj}_ for each _j_ 0 _∈ U_ . If _S_<sup>_∗_(1)</sup> = _∅_ , then ( **p** _, σ, ∅, αi_<sup>_∗_</sup> ( _ℓ_<sup>(1)</sup> )) immediately witnesses _A ∈F_<sup>_′_</sup> . Otherwise pick any _j_ 1 _∈ S_<sup>_∗_(1)</sup> ; whether _j_ 1 _∈ B_ 1( _σ,_ **p** ) or _j_ 1 _∈ Bσ_ , it satisfies _pj_ 1 _< τK ≤ u_<sup>_−_11</sup><sup>_/_12</sup> _< u_<sup>_−_1</sup><sup>_/_3</sup> by Lemma B.2(2). Form the nonempty bundle _S_<sup>ˆ</sup><sup>_∗_</sup> := _S_<sup>_∗_(</sup><sup>_j_1)</sup> _∪{j_ 1 _}_ . Since _j_ 1 _∈ S_<sup>ˆ</sup><sup>_∗_</sup> , _B_ 1( _σ,_ **p** ) _⊆ S_<sup>ˆ</sup><sup>_∗_</sup> _∩ T_ 0( _σ_ ), and _S_<sup>_∗_(</sup><sup>_j_1)</sup> _\ T_ 0( _σ_ ) _⊆ S_<sup>ˆ</sup><sup>_∗_</sup> _\ T_ 0( _σ_ ), evaluating (3.4) on _S_<sup>ˆ</sup><sup>_∗_</sup> at ( _B_ 1( _σ,_ **p** ) _, i_<sup>_∗_</sup> ) with _p_ ( _S_<sup>ˆ</sup><sup>_∗_</sup> ) _≤ p_ ( _S_<sup>_∗_(</sup><sup>_j_1)</sup> ) + _pj_ 1 gives 



<!-- Start of picture text -->
v 1( θ 1 , S 1)  − p ( S 1)  ≥ v 1 σ,ℓ ( j 1) (  S ˆ ∗ )  − p (  S ˆ ∗ )  ≥ 1 + Surp1( σ,  p ) +  µBσ ( p )  − 3 u − 1 / 3 − pj 1 >  0 ,<br><!-- End of picture text -->

forcing _S_ 1 _̸_ = _∅_ . Hence some triple ( _j_ 0 _, S_ sig _, i_<sup>_′_</sup> ) with _j_ 0 _∈ S_ 1, _S_ sig _⊆ S_ 1 _∩ T_ 0( _σ_ ), and _i_<sup>_′_</sup> _∈_ Val( _σ, S_ sig) attains _v_ 1( _θ_ 1 _, S_ 1) = _v_ 1<sup>_σ,ℓ_(</sup><sup>_j_0)</sup> ( _S_ 1). Upper-bounding _v_ 1<sup>_σ,ℓ_(</sup><sup>_j_0)</sup> ( _S_ 1) _− p_ ( _S_ 1) as in Lemma 3.7 cancels 1 + Surp1( _σ,_ **p** ) + _µBσ_ ( **p** ) and yields ∆1( _σ, S_ sig _,_ **p** ) _≤_ 6 _u_<sup>_−_1</sup><sup>_/_3</sup> + _pj_ 1 _<_ 7 _u_<sup>_−_1</sup><sup>_/_3</sup> , and testing _S_ 1 _∪{j}_ with ( _j_ 0 _, S_ sig _, i_<sup>_′_</sup> ) forces _pj ≥ wj_ ( _ωi′_ ( _ℓ_<sup>(</sup><sup>_j_0)</sup> )) for all _j ∈ A \ T_ 0( _σ_ ). Thus ( **p** _, σ, S_ sig _, αi′_ ( _ℓ_<sup>(</sup><sup>_j_0)</sup> )) witnesses _A ∈F_<sup>_′_</sup> , so _v_ 2( _A_ ) _≤_ 1 and the item-independent pair ( _v_ 1( _θ_ 1 _, ·_ ) _, v_ 2) satisfies all conclusions of Lemma A.1. 

**Step 2: Symmetric** _t_ **-block revenue separation.** For all sufficiently large _m_ , set _u_ := _⌊m/_ log<sup>(3)</sup> _m⌋_ and _t_ := _⌊_ 5 log<sup>log(3)(4)</sup><sup>_u_</sup> _u_<sup>_⌋_=Θ(log(3)</sup><sup>_m/_log(4)</sup><sup>_m_),so</sup><sup>_t≥_3,</sup><sup>_u>m_0(</sup><sup>_t_),</sup><sup>_tu≤m_,and</sup> _u >_ 12 _t_<sup>2</sup> ( _t_ + 1), and partition [ _m_ ] = _M_ 0 _⊔ M_ 1 _⊔· · · ⊔ Mt_ with _|Mk|_ = _u_ for _k ∈_ [ _t_ ] as in the proof of Theorem A.2. Substituting the item-independent valuation _v_ 1 from Step 1 into (A.1), with singleton type sets on _Mi ∪ M_ 0, defines an independent-items instance _D_ of _n_ = _t_ buyers. Every realization satisfies OPT( _V_ ( _θ_ )) _≤_<sup>∑︁</sup><sup>_t_</sup> _i_ =1<sup>_Vi_(</sup><sup>_θi,_[</sup><sup>_m_])</sup><sup>_<t_(</sup><sup>_t_+</sup><sup><u>9</u></sup> 4<sup>)=(1 +</sup><sup>_O_(1</sup><sup>_/t_))</sup><sup>_t_(</sup><sup>_t_+ 1).</sup> Because _Vi_ ( _θi, Mi_ ) = _v_ 2<sup>(</sup><sup>_i_)(</sup><sup>_Mi_)=</sup><sup>_t_+ 1forevery</sup><sup>_θi_,thedeterministicreport-independentdirect</sup> mechanism allocating _Mi_ to buyer _i_ for payment _t_ +1 is ex-post feasible and satisfies both DSIC and ex-post IR, giving Rev( _D_ ) _≥ t_ ( _t_ + 1), while offering each buyer _i_ a take-it-or-leave-it bundle price of _t_ +1 _−_<sup><u>1</u></sup> _t_<sup>for</sup><sup>_Mi_gives strict utility</sup><sup><u>1</u></sup> _t_<sup>_>_0 and extracts revenue</sup><sup>_t_(</sup><sup>_t_+1)</sup><sup>_−_1 = (1</sup><sup>_−o_(1)) E[OPT(</sup><sup>_V_(</sup><sup>_θ_))]</sup> under every tie-breaking rule. 

On the posted-price side, every singleton satisfies _Vi_ ( _θi, {j}_ ) _≤_ max(1 _,_ 4<sup><u>5</u></sup> _t_<sup>) = 1byStep1,soin</sup> any randomized adaptive RSPM each buyer pays at most 1 and expected revenue is at most _t_ . In any randomized adaptive ASPE, condition on the static item prices **p** _∈_ R<sup>[</sup> _≥_<sup>_m_</sup> 0<sup>]and any internal randomness</sup> of the mechanism; each buyer _i_ facing remaining items _Ri_ and entry fee _δi ≥_ 0 either declines entry (receiving _Si_ = _∅_ and paying 0) or enters with _Vi_ ( _θi, Si_ ) _− p_ ( _Si_ ) _≥ δi_ , paying _δi_ + _p_ ( _Si_ ) _≤ Vi_ ( _θi, Si_ ). Realized ASPE revenue therefore never exceeds realized social welfare under adaptive arrival order with optional buyer opt-out, so applying the proof of Theorem A.2, conditionally on the realized 

29 

prices, to the Step-1 item-independent blocking pair bounds expected revenue of any randomized adaptive ASPE (and in particular APostEnRev( _D_ )) by<sup><u>41</u></sup> 12<sup>_t <_</sup><sup><u>7</u></sup> 2<sup>_t_.Combiningtheseboundsgives</sup> 



<!-- Start of picture text -->
7 log (4) m<br>max(︁PostRev( D ) , APostEnRev( D ))︁ ≤ 7 Rev( D ) .<br>2 t ≤ 2( t  + 1) Rev( D ) =  O (︄ log (3) m )︄<br><!-- End of picture text -->

Theorem A.4 contrasts with the _O_ (1) Bayes–Nash equilibrium revenue guarantee of [6] for simultaneous auctions with entry fees or reserves, showing that dominant-strategy incentive compatibility with single-item rationing or static anonymous item prices incurs an inherent Ω(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ) gap. 

_Remark_ A.5 (Necessity of _n_ = Ω(log<sup>(3)</sup> _m/_ log<sup>(4)</sup> _m_ ) buyers for revenue) _._ Unlike fixed-order prophet welfare, where _n_ = 2 buyers suffice in Theorem 1.3, any revenue gap of _R_ against the Cai–Zhao family requires _n_ = Ω( _R_ ) buyers: projecting a BIC, interim IR mechanism onto its highest-revenue buyer _i_<sup>_∗_</sup> _∈_ [ _n_ ] gives Rev( _D_ ) _≤ n_ Rev( _Di_<sup>_∗_</sup> ), and by the single-buyer _O_ (1) guarantee of [36, 9], pricing out all buyers _i̸_ = _i_<sup>_∗_</sup> (via infinite personalized item prices in an RSPM or high personalized entry fees in an ASPE) recovers Ω(1 _/n_ ) Rev( _D_ ) within max(PostRev( _D_ ) _,_ APostEnRev( _D_ )). 

## **B Concentration Bounds, Digraph Construction, Parameter Estimates, and Weight Pools** 

**Lemma B.1** (Concentration bounds) **.** _Let_ (Ω _,_ Pr) _be a finite probability space._ 

- _(1)_ Hoeffding [25, Theorem 2], [33, Theorem 4.12]: _For n ≥_ 1 _, if X_ 1 _, . . . , Xn are mutually independent with aj ≤ Xj ≤ bj and aj < bj, and S_ :=<sup>∑︁</sup><sup>_n_</sup> _j_ =1<sup>_Xj,then_Pr[</sup><sup>_|S−_E[</sup><sup>_S_]</sup><sup>_|≥z_]</sup><sup>_≤_</sup> 2 exp( _−_ 2 _z_<sup>2</sup> _/_<sup>∑︁</sup><sup>_n_</sup> _j_ =1<sup>(</sup><sup>_bj−aj_)2)</sup><sup>_forallz>_0</sup><sup>_._</sup> 

- _(2)_ Chernoff [33, Theorems 4.4–4.5]: _If X_ 1 _, . . . , Xn are mutually independent {_ 0 _,_ 1 _}-valued with S_ :=<sup>∑︁</sup><sup>_n_</sup> _j_ =1<sup>_Xjandµ_:= E[</sup><sup>_S_]</sup><sup>_,then(a)_Pr[</sup><sup>_S≥_(1 +</sup><sup>_ε_)</sup><sup>_µ_0]</sup><sup>_≤_exp(</sup><sup>_−ε_2</sup><sup>_µ_0</sup><sup>_/_3)</sup><sup>_forallµ_0</sup><sup>_≥µwith_</sup> _µ_ 0 _>_ 0 _and ε ∈_ (0 _,_ 1] _, and (b)_ Pr[ _S ≤_ (1 _− ε_ ) _µ_ ] _≤_ exp( _−ε_<sup>2</sup> _µ/_ 2) _for all µ >_ 0 _and ε ∈_ (0 _,_ 1) _._ 

- _(3) For a nonempty finite set Y_ 0 _, a subset A ⊆ Y_ 0 _with β_ := _|A|/|Y_ 0 _|, a random subset W ⊆ Y_ 0 _including each element of Y_ 0 _independently with probability q ∈_ (0 _,_ 1) _and mean µ_ := _q|Y_ 0 _|, and any ε_ 0 _∈_ (0 _,_ 1 _/_ 2] _,_ 



<!-- Start of picture text -->
Pr[︃ W̸ =  ∅ and |W|W∩|A| − β ⃓⃓⃓⃓ ≥ ε 0]︃ ≤ 3 exp(︄ − ε 750 2 µ )︄ .<br><!-- End of picture text -->

_Proof._ Parts (1) and (2) are standard; for _µ_ 0 _> µ_ in (2a), adding _k_ := _⌈µ_ 0 _− µ⌉_ independent Bern(( _µ_ 0 _− µ_ ) _/k_ ) variables raises the mean to _µ_ 0 without decreasing _S_ . 

For (3), set _θ_ :=<sup><u>2</u></sup> 5<sup>_ε_0</sup><sup>_∈_(0</sup><sup>_,_1</sup><sup>_/_5]and</sup><sup>_Ac_:=</sup><sup>_Y_0</sup><sup>_\ A_.Tokeep</sup><sup>_|W∩A|/|W|_within</sup><sup>_±ε_0of</sup><sup>_β_,it</sup> suffices that _|W | >_ (1 _− θ_ ) _µ_ , _|W ∩ A| <_ ( _β_ + _θ_ ) _µ_ , and _|W ∩ A_<sup>_c_</sup> _| <_ (1 _− β_ + _θ_ ) _µ_ : indeed, these three inequalities imply _|W | >_ 0,<sup>_<u>|W</u>_</sup> _|W_<sup>_∩A_</sup> _|_<sup>_<u>|</u>_</sup> _− β <_<sup>_θ_</sup><sup><u>(</u></sup> 1<sup>1</sup> _−_<sup><u>+</u></sup> _θ_<sup>_<u>β</u>_</sup><sup><u>)</u></sup> _≤_ 42 _/θ_ 5<sup>=</sup><sup>_ε_0,andsimilarly</sup><sup>_β−_</sup><sup>_<u>|W</u>_</sup> _|W_<sup>_∩A_</sup> _|_<sup>_<u>|</u>_</sup> = _<u>|W|W∩A|</u>_<sup>_c_</sup> _<u>|</u> −_ (1 _− β_ ) _<_<sup>_θ_</sup><sup><u>(</u></sup> 1<sup>2</sup> _−_<sup>_−_</sup> _θ_<sup>_<u>β</u>_</sup><sup><u>)</u></sup> _≤ ε_ 0. By (2b), Pr[ _|W | ≤_ (1 _− θ_ ) _µ_ ] _≤_ exp( _−θ_<sup>2</sup> _µ/_ 2) _<_ exp( _−θ_<sup>2</sup> _µ/_ 12). For any _B ⊆ Y_ 0 with _b_ := _|B|/|Y_ 0 _|_ , putting _b_ 0 := max( _b, θ/_ 2) _∈_ [ _θ/_ 2 _,_ 1] and _ε_ :=<sup>_θ_</sup> _b_<sup>_<u>/</u>_</sup> 0<sup>2</sup><sup>_∈_(0</sup><sup>_,_1]gives</sup> (1 + _ε_ ) _b_ 0 = max( _b_ + _θ/_ 2 _, θ_ ) _≤ b_ + _θ_ , so (2a) at _µ_ 0 = _b_ 0 _µ ≥ bµ_ yields Pr[ _|W ∩ B| ≥_ ( _b_ + _θ_ ) _µ_ ] _≤_ exp( _−ε_<sup>2</sup> _b_ 0 _µ/_ 3) = exp( _−θ_<sup>2</sup> _µ/_ (12 _b_ 0)) _≤_ exp( _−θ_<sup>2</sup> _µ/_ 12). Applying this bound to _B_ = _A_ and _B_ = _A_<sup>_c_</sup> and summing the three failure probabilities gives 3 exp( _−θ_<sup>2</sup> _µ/_ 12) = 3 exp( _−ε_<sup>2</sup> 0<sup>_µ/_75).</sup> 

_Proof of Lemma 3.3._ Set _h_ := _g −_ 1 _≥_ 2, _N_ 1 :=<sup>∑︁</sup><sup>_h_</sup> _q_ =1<sup>_−_1</sup><sup>_kq≥k≥_2,and</sup><sup>_m_1:= 4</sup><sup>_N_</sup> 1<sup>22</sup><sup>_N_1</sup><sup>_≥_64.</sup> 

30 

**Step 1: Base tournament with common out-neighbors.** By Erdős’s probabilistic proof of Schütte’s theorem [17], see [1, Theorem 1.2.1], a loopless tournament _T_ = ([ _m_ 1] _, E_ 0) in which every _N_ 1-element subset has a common out-neighbor exists whenever (︁ _mN_ 11)︁(1 _−_ 2 _−N_ 1) _m_ 1 _−N_ 1 _<_ 1. Because _N_ 1 _≥_ 2, we have _m_ 1 + 1 _<_ (4 _N_ 1<sup>2+ 1)2</sup><sup>_N_1</sup><sup>_≤_24</sup><sup>_N_1,ln</sup><sup>_m_1</sup><sup>_<_3</sup><sup>_N_1,and</sup><sup>_N_12</sup><sup>_−N_1</sup><sup>_≤_</sup> 2<sup><u>1</u>,whichgives</sup> _m_<sup>_N_</sup> 1<sup>1(1</sup><sup>_−_2</sup><sup>_−N_1)</sup><sup>_m_1</sup><sup>_−N_1</sup><sup>_≤_exp(</sup><sup>_N_1 ln</sup><sup>_m_1</sup><sup>_−_4</sup><sup>_N_</sup> 1<sup>2+</sup><sup>_N_12</sup><sup>_−N_1)</sup><sup>_< e−_3</sup><sup>_/_2</sup><sup>_<_1.Extendingsmallernonempty</sup> subsets to size _N_ 1 fixes _T_ . 

**Step 2: Predecessor-history lift for all** _g ≥_ 3 **.** Each lifted vertex records a base tournament vertex _x ∈_ [ _m_ 1] together with ancestor sets _A_<sup>(1)</sup> _, . . . , A_<sup>(</sup><sup>_h−_2)</sup> tracking vertices reaching it in 1 _, . . . , h−_ 2 steps, and every edge to _x_<sup>_′_</sup> requires _x_<sup>_′_</sup> to beat both _x_ and all recorded ancestors in _T_ . Formally, let _V_ consist of all tuples **x** = ( _x, A_<sup>(1)</sup> _, . . . , A_<sup>(</sup><sup>_h−_2)</sup> ) with _x ∈_ [ _m_ 1] and _A_<sup>(</sup><sup>_r_)</sup> _⊆_ [ _m_ 1] of size _|A_<sup>(</sup><sup>_r_)</sup> _| ≤ k_<sup>_r_</sup> for each _r ∈_ [ _h −_ 2]; when _g_ = 3, we have _h_ = 2 and **x** = ( _x_ ). Writing _A_<sup>(0)</sup> := _{x}_ and _B_<sup>(0)</sup> := _{x_<sup>_′_</sup> _}_ , place a directed edge from **x** = ( _x, A_<sup>(1)</sup> _, . . . , A_<sup>(</sup><sup>_h−_2)</sup> ) to **x**<sup>_′_</sup> = ( _x_<sup>_′_</sup> _, B_<sup>(1)</sup> _, . . . , B_<sup>(</sup><sup>_h−_2)</sup> ) iff 



<!-- Start of picture text -->
A ( r ) ⊆ B ( r +1) for all 0  ≤ r ≤ h − 3 and ( z, x ′ )  ∈ E 0 for all 0  ≤ r ≤ h − 2 and z ∈ A ( r ) .<br><!-- End of picture text -->

**Checking the digraph properties.** Given _{_ **x** 1 _, . . . ,_ **x** _q} ⊆ V_ with 1 _≤ q ≤ k_ , set _B_<sup>(</sup><sup>_r_+1)</sup> := ⋃︁ _qℓ_ =1<sup>_A_(</sup> _ℓ_<sup>_r_)</sup> for _r ∈{_ 0 _, . . . , h −_ 3 _}_ , which has size at most _k_<sup>_r_+1</sup> . Since⃓⃓<sup>⋃︁</sup> _r_<sup>_h_</sup> =0<sup>_−_2</sup> ⋃︁ _qℓ_ =1<sup>_A_(</sup> _ℓ_<sup>_r_)</sup> _≤_<sup>∑︁</sup><sup>_h_</sup> _r_ =0<sup>_−_2</sup><sup>_kr_+1=</sup> _N_ 1, picking a common out-neighbor _x_<sup>_′_</sup> _∈_ [ _m_ 1] of all of them in _T_ yields a common out-neighbor **x**<sup>_′_</sup> _∈ V_ . 

For the girth bound, consider any closed walk ( **w** 0 _, . . . ,_ **w** _ρ_ = **w** 0) of length _ρ ∈_ [ _h_ ] with **w** _s_ = ( _ws, Cs_<sup>(1)</sup><sup>_, . . . , C_</sup> _s_<sup>(</sup><sup>_h−_2)</sup> ) and _Cs_<sup>(0)</sup> := _{ws}_ . By induction on _r_ , history propagation gives _w_ 0 _∈ Cr_<sup>(</sup><sup>_r_)</sup> for every _r ∈{_ 0 _, . . . ,_ min( _ρ −_ 1 _, h −_ 2) _}_ . Setting _r_<sup>_∗_</sup> := min( _ρ −_ 1 _, h −_ 2) _∈{_ 0 _, . . . , h −_ 2 _}_ , the edge ( **w** _r_<sup>_∗_</sup> _,_ **w** _r_<sup>_∗_</sup> +1) forces ( _w_ 0 _, wr_<sup>_∗_</sup> +1) _∈ E_ 0. If _ρ ≤ h −_ 1, then _r_<sup>_∗_</sup> + 1 = _ρ_ gives ( _w_ 0 _, w_ 0) _∈ E_ 0, impossible since _T_ is loopless; if _ρ_ = _h_ , then _r_<sup>_∗_</sup> + 1 = _h −_ 1 gives ( _w_ 0 _, wh−_ 1) _∈ E_ 0, contradicting ( _wh−_ 1 _, w_ 0) _∈ E_ 0 in the tournament _T_ . 

For the size bound, encoding each _A_<sup>(</sup><sup>_r_)</sup> with _r ∈_ [ _h−_ 2] in ([ _m_ 1] _∪{_ 0 _}_ )<sup>_kr_</sup> and using<sup>∑︁</sup><sup>_h_</sup> _r_ =0<sup>_−_2</sup><sup>_kr_=</sup><sup>_N_1</sup><sup>_/k_,</sup> _m_ 1 + 1 _≤_ 2<sup>4</sup><sup>_N_1</sup> , and _N_ 1 _<_ 2 _k_<sup>_g−_2</sup> gives 2 _≤ m_ 1 _≤ V_ 0 := _|V | ≤_ ( _m_ 1 + 1)<sup>_N_1</sup><sup>_/k_</sup> _≤_ 2<sup>4</sup><sup>_N_</sup> 1<sup>2</sup><sup>_/k_</sup> _<_ 2<sup>16</sup><sup>_k_2</sup><sup>_g−_5</sup> . Relabeling _V_ as [ _V_ 0] yields _G_ . Finally, any nonempty _X ⊆_ [ _V_ 0] of size at most _g −_ 1 contains no directed cycle by (i), so _G_ [ _X_ ] is a DAG and admits a topological ordering pos : _X →_ [ _|X|_ ]. 

We now fix the explicit scale parameters and concentration thresholds used in Section 3 and in the proof of Lemma 3.4. For _t ≥_ 2 (with _κ_ := _t_ + 1) and _u ≥_ 1, set _r_ 0 := 3 _t_ , _K_ := 4(6 _t_ )<sup>_t_</sup> , _cs_ := 4<sup>_−_(</sup><sup>_s_+2)</sup> , _qs_ := 2<sup>_−_2</sup><sup>_r_0+</sup><sup>_s_</sup> , and _τs_ := _qcssu_<sup>for</sup><sup>_s ∈{_0</sup><sup>_, . . . , K}_(with</sup><sup>_qK_+1:= 0,</sup><sup>_ρs_:=</sup><sup>_qs −qs_+1,and</sup> _C_ 0( _t_ ) := _cK/qK_ ), and with _γ, δ_ from Section 3 set _π_ min( _t_ ) := _qK_<sup>_t_</sup> _−_ 1<sup>,so</sup><sup>_π_(</sup><sup>_S_)</sup><sup>_≥π_min(</sup><sup>_t_)whenever</sup> _|S| ≤ t_ . By Lemma B.1(3), a single fresh weight vector at scale _s_ shifts the density of a fixed set _A ⊆ U_ on a cell _Y_ ( _S_ ) with _|S| ≤ t −_ 1 whose expected intersection size _qs|Y_ ( _S_ ) _|_ is at least<sup><u>1</u></sup> 2<sup>_uπ_min(</sup><sup>_t_)</sup> by at least _γ/_ 2 with probability at most 3 exp( _−γ_<sup>2</sup> _π_ min( _t_ ) _u/_ 600). To beat all 2<sup>_u_</sup> subsets _A ⊆ U_ across _M_ ( _t_ ) independent witnesses and sum over fewer than _K_<sup>2</sup> scale pairs ( _r, s_ ), we set 



<!-- Start of picture text -->
2400<br>M ( t ) := , N act( t ) := 2 tK 2 M ( t ) ,<br>⌈︃ γ 2 π min( t ) ⌉︃<br><!-- End of picture text -->

and apply Lemma 3.3 at ( _k, g_ ) = ( _N_ act( _t_ ) _, t_ + 1) to obtain _V_ 0 = _V_ 0( _t_ ) with 2 _≤ V_ 0 _<_ 2<sup>16</sup><sup>_N_act(</sup><sup>_t_)2</sup><sup>_t−_3</sup> and _G_ = ([ _V_ 0] _, EG_ ). Finally, writing _Q∗_ := _qK_<sup>_−_1= 22</sup><sup>_r_0+</sup><sup>_K_,weset</sup> 



<!-- Start of picture text -->
m 0( t ) :=  Q∗ 24 t 2 = 2 24 t 2 · 2 r 0+ K , (B.1)<br><!-- End of picture text -->

so that every _t_ -dependent quantity in the concentration proofs lies below _u_<sup>1</sup><sup>_/_12</sup> whenever _u ≥ m_ 0( _t_ ). 

31 

**Lemma B.2** (Parameter estimates) **.** _For every integer t ≥_ 2 _:_ 

- _(1)_ 16 _tq_ 0 _<_ 8 _tκq_ 0 _<_ 1 _,_<sup>∑︁</sup><sup>_K_</sup> _s_ =0<sup>_cs<_</sup> 12<sup><u>1</u></sup><sup>_,_min0</sup><sup>_≤s≤K ρs_=</sup><sup>_ρK_=</sup><sup>_qK,and_</sup><sup>_<u>q</u>_</sup> _cs_<sup>_<u>s</u>< q_</sup> _s_<sup>3</sup><sup>_/_4</sup> _for_ 0 _≤ s ≤ K. For every u ≥_ 1 _with U_ := [ _u_ ] _, the slice weights τs_ = _qcssu_<sup>_alsosatisfy_E</sup><sup>_ω∼ν_Bern</sup> [︁∑︁ _j∈U_<sup>_wj_(</sup><sup>_ω_)</sup> ]︁ _<_ 121<sup>_,_</sup> 2 _τs < τs_ +1 _for_ 0 _≤ s < K, τs >_<sup><u>12</u></sup> _u_<sup>_for_0</sup><sup>_≤s ≤K,and_</sup> _τsrκ_ +2<sup>_<_</sup> 8<sup><u>1</u></sup> _t_<sup>_u_∏︁</sup><sup>_r_</sup> _q_ =1<sup>_qs_</sup> _q_<sup>_forall_1</sup><sup>_≤r≤t_</sup> _and_ 1 _≤ s_ 1 _< · · · < sr ≤ K −_ 2 _._ 



<!-- Start of picture text -->
(2) The threshold m 0( t ) = Q∗ 24 t 2 = 2 24 t 2 · 2 r 0+ K satisfies m 0( t ) < 2 225 t  log2  t , and every integer<br>u ≥ m 0( t ) satisfies<br>max{︂ln  V 0 , M ( t ) , C 0( t ) , (︁ δρKπ min( t ))︁ − 1 }︂ ≤ Q 2 ∗ t 2 ≤ u 1 / 12 ,<br><!-- End of picture text -->

_which in particular implies τK_ = _C_ 0( _t_ ) _/u ≤ u_<sup>_−_11</sup><sup>_/_12</sup> _, π_ min( _t_ )<sup>_−_1</sup> _< u_<sup>1</sup><sup>_/_12</sup> _, u >_ 2<sup>105</sup> _, and_ max( _t, K,_ ln _u_ ) _< u_<sup>1</sup><sup>_/_24</sup> _. For every r ∈{_ 0 _, . . . , K} and every index-distinct S ⊆J with |S| ≤ t satisfying (C1), we also have ρr|Y_ ( _S_ ) _| ≥_<sup><u>1</u></sup> 2<sup>_δ−_1</sup><sup>_u_11</sup><sup>_/_12</sup><sup>_._</sup> 

_Proof._ We verify Parts (1) and (2) in turn. 

**Part (1).** Since _t ≥_ 2, we have _r_ 0 = 3 _t ≥_ 6 and _κ_ = _t_ + 1 _≥_ 3 _>_ 2, while 8 _tκ_ = 8 _t_ ( _t_ + 1) _<_ 8 _t_<sup>2</sup> ( _t_ + 1) _<_ 2<sup>3</sup><sup>_t_+4</sup> _<_ 2<sup>23</sup><sup>_t_</sup> = _q_ 0<sup>_−_1,giving16</sup><sup>_tq_0</sup><sup>_<_8</sup><sup>_tκq_0</sup><sup>_<_1.Also∑︁</sup> _s_<sup>_K_</sup> =0<sup>_cs<_</sup> 161 ∑︁ _∞ℓ_ =0<sup>4</sup><sup>_−ℓ_=</sup> 121 (whence E _ω∼ν_ Bern[<sup><u>∑</u></sup> _j∈U_<sup>_wj_(</sup><sup>_ω_)] =∑︁</sup> _s_<sup>_K_</sup> =0<sup>_ρsuτs<_∑︁</sup><sup>_K_</sup> _s_ =0<sup>_qsuτs_=∑︁</sup><sup>_K_</sup> _s_ =0<sup>_cs<_</sup> 121<sup>),and</sup><sup>_qs_+1=</sup><sup>_q_</sup> _s_<sup>2</sup><sup>_<_</sup><sup><u>1</u></sup> 2<sup>_qs_</sup> gives _ρs >_<sup><u>1</u></sup> 2<sup>_qs≥_</sup><sup><u>1</u></sup> 2<sup>_qK−_1</sup><sup>_>q_</sup> _K_<sup>2</sup> _−_ 1<sup>=</sup><sup>_qK_=</sup><sup>_ρK_for</sup><sup>_s∈{_0</sup><sup>_, . . . , K−_1</sup><sup>_}_.Since</sup><sup>_r_0</sup><sup>_≥_6,</sup><sup><u>1</u></sup> 4<sup>_·_2</sup><sup>_r_0+</sup><sup>_s_=</sup> <u>2</u> _<u>τs</u>_ 2<sup>_r_0</sup><sup>_−_2</sup> 2<sup>_s_</sup> _≥_ 16( _s_ + 1) _>_ 2 _s_ + 4, so<sup>_<u>q</u>_</sup> _cs_<sup>_<u>s</u>_=22</sup><sup>_s_+4</sup><sup>_−_2</sup><sup>_r_0+</sup><sup>_s<_2</sup><sup>_−_</sup> 4<sup><u>3</u></sup><sup>_·_2</sup><sup>_r_0+</sup><sup>_s_</sup> = _qs_<sup>3</sup><sup>_/_4</sup> . Next, _τs_ +1<sup>=8</sup><sup>_qs≤_8</sup><sup>_q_0</sup><sup>_<_1</sup> for _s ∈{_ 0 _, . . . , K −_ 1 _}_ and _τ_ 0 = 16 _q_ <u>10</u> _u_<sup>_≥_</sup><sup><u>2</u></sup> _u_<sup>60</sup> _>_<sup><u>12</u></sup> _u_<sup>,giving2</sup><sup>_τs<τs_+1and</sup><sup>_τs>_</sup><sup><u>12</u></sup> _u_<sup>.Finally,for</sup> any 1 _≤ r ≤ t_ and 1 _≤ s_ 1 _< · · · < sr ≤ K −_ 2,<sup>∑︁</sup><sup>_r_</sup> _q_ =1<sup>2</sup><sup>_r_0+</sup><sup>_sq<_2</sup><sup>_·_2</sup><sup>_r_0+</sup><sup>_sr_gives∏︁</sup><sup>_r_</sup> _q_ =1<sup>_qs_</sup> _q_<sup>_>q_</sup> _s_<sup>2</sup> _r_<sup>,and</sup> _<u>κ</u> qs_<sup>3</sup> _r_<sup>_/_</sup> +2<sup>4=</sup><sup>_q_</sup> _s_<sup>3</sup> _r_<sup>gives</sup> _τsr_ +2<sup>=</sup><sup>_κ_</sup> _c_<sup>_<u>q</u>_</sup> _sr_<sup>_sr_</sup> +2<sup><u>+2</u></sup><sup>_u < κq_</sup> _s_<sup>3</sup> _r_<sup>_/_</sup> +2<sup>4</sup><sup>_u_=</sup><sup>_κq_</sup> _s_<sup>3</sup> _r_<sup>_u ≤κq_0</sup><sup>_q_</sup> _s_<sup>2</sup> _r_<sup>_u <_</sup> 8<sup><u>1</u></sup> _t_<sup>_u_∏︁</sup><sup>_r_</sup> _q_ =1<sup>_qs_</sup> _q_<sup>.</sup> 

**Part (2): Upper bound on** _m_ 0( _t_ ) **.** For every _t ≥_ 2, log2(24 _t_<sup>2</sup> ) + 3 _t <_ 5 + 2 log2 _t_ + 3 _t <_ 10 _t <_ 12<sup>_t_</sup> _≤_ (6 _t_ )<sup>_t_</sup> , so log2 log2 _m_ 0( _t_ ) = log2(24 _t_<sup>2</sup> ) + 3 _t_ + 4(6 _t_ )<sup>_t_</sup> _<_ 5(6 _t_ )<sup>_t_</sup> . Since _t ≥_ 2, we have _t_ log2 _t ≥_ 2 and log2 _t ≥_ 1; combining 5<sup>2</sup> _<_ 2<sup>5</sup> , which gives log2 5 _<_<sup><u>5</u></sup> 2<sup>_≤_</sup><sup><u>5</u></sup> 4<sup>_t_log2</sup><sup>_t_,with64</sup><sup>_<_211,whichgives</sup> log2 6 _<_<sup><u>11</u></sup> 4<sup>_≤_</sup><sup><u>11</u></sup> 4<sup>log2</sup><sup>_t_,yields</sup> 



<!-- Start of picture text -->
log (3) m 0( t )  <  log2 5 +  t  log2 6 +  t  log2  t < t  log2  t  = 5 t  log2  t,<br>(︃ 54 + 11 4 + 1 )︃<br><!-- End of picture text -->

whence _m_ 0( _t_ ) _<_ 2<sup>225</sup><sup>_t_log2</sup><sup>_t_</sup> . 

**Part (2): Bounds in terms of** _Q∗_ **and consequences for** _u ≥ m_ 0( _t_ ) **.** Since _t ≥_ 2, _K_ = 4(6 _t_ )<sup>_t_</sup> _≥_ 576, and _qK−_ 1 = _Q∗_<sup>_−_1</sup><sup>_/_2</sup> , we have _C_ 0( _t_ ) = _cKQ∗ < Q∗_ , _ρ_<sup>_−_</sup> _K_<sup>1</sup> = _Q∗_ , _π_ min( _t_ )<sup>_−_1</sup> = _Q∗_<sup>_t/_2,</sup> <u>1</u> and _M_ ( _t_ ) = _⌈_ 614400 _t_<sup>4</sup> _Q_<sup>_t/_</sup> _∗_<sup>2</sup><sup>_⌉<Q_</sup> _∗_<sup>_t/_2+1</sup><sup>_/_4</sup> . Because log2(2 _tK_<sup>2</sup> ) _< K <_ 4<sup>log2</sup><sup>_Q∗_,wealsohave</sup> _N_ act( _t_ ) = 2 _tK_<sup>2</sup> _M_ ( _t_ ) _< Q∗_<sup>_t/_2+1</sup><sup>_/_2</sup> . Using ( _t/_ 2 + 1 _/_ 2)(2 _t −_ 3) = _t_<sup>2</sup> _−_<sup><u>1</u></sup> 2<sup>_t −_</sup><sup><u>3</u></sup> 2<sup>_<_2</sup><sup>_t_2</sup><sup>_−_1for</sup><sup>_t≥_2</sup> then yields ln _V_ 0 _<_ log2 _V_ 0 _<_ 16 _N_ act( _t_ )<sup>2</sup><sup>_t−_3</sup> _<_ 16 _Q∗_<sup>(</sup><sup>_t/_2+1</sup><sup>_/_2)(2</sup><sup>_t−_3)</sup> _< Q_<sup>2</sup> _∗_<sup>_t_2,and(</sup><sup>_δρKπ_min(</sup><sup>_t_))</sup><sup>_−_1=</sup> 64 _t_<sup>2</sup> _Q∗_<sup>_t/_2+1</sup> _< Q∗_<sup>_t/_2+2</sup> _≤ Q_<sup>2</sup> _∗_<sup>_t_2.</sup> Raising _u ≥ m_ 0( _t_ ) = _Q∗_<sup>24</sup><sup>_t_2</sup> to the 1 _/_ 12 power gives _Q∗_<sup>2</sup><sup>_t_2</sup> _≤ u_<sup>1</sup><sup>_/_12</sup> , whence _π_ min( _t_ )<sup>_−_1</sup> _<_ ( _δρKπ_ min( _t_ ))<sup>_−_1</sup> _≤ u_<sup>1</sup><sup>_/_12</sup> . Whenever (C1) holds on an index-distinct _S ⊆J_ with _|S| ≤ t_ , Part (1) gives _ρr|Y_ ( _S_ ) _| ≥_<sup><u>1</u></sup> 2<sup>_ρKπ_min(</sup><sup>_t_)</sup><sup>_u ≥_</sup><sup><u>1</u></sup> 2<sup>_δ−_1</sup><sup>_u_11</sup><sup>_/_12forevery</sup><sup>_r∈{_0</sup><sup>_, . . . , K}_.Also</sup><sup>_u ≥_224</sup><sup>_t_2</sup><sup>_·_2</sup><sup>_r_0+</sup><sup>_K>_2105,</sup> ln _u_ = 48 ln( _u_<sup>1</sup><sup>_/_48</sup> ) _<_ 48 _u_<sup>1</sup><sup>_/_48</sup> _< u_<sup>1</sup><sup>_/_24</sup> , and _t < K <_ log2 _Q∗ <_ ln _u < u_<sup>1</sup><sup>_/_24</sup> . 

32 

_Proof of Lemma 3.4._ Take _N_ act( _t_ ), _V_ 0( _t_ ), _G_ , and _m_ 0( _t_ ) _<_ 2<sup>225</sup><sup>_t_log2</sup><sup>_t_</sup> as defined above, and fix any _u ≥ m_ 0( _t_ ) with _N_ 0 := _V_ 0 _u_<sup>4</sup> . Sample ( _ωα_ ) _α∈I ∼ ν_ Bern<sup>_I_independently across</sup><sup>_α ∈I_.By Lemma B.2(2),</sup> _|I|_ = _V_ 0<sup>2</sup><sup>_u_4, ln(3(</sup><sup>_K_+1)</sup><sup>_|I|_)</sup><sup>_<_3</sup><sup>_u_1</sup><sup>_/_12,</sup><sup>_t_ln(3(</sup><sup>_K_+1)</sup><sup>_|I|_)</sup><sup>_<_3</sup><sup>_u_1</sup><sup>_/_8, and 1+ln(</sup><sup>_N_0</sup><sup>_/u_)</sup><sup>_<_2</sup><sup>_u_1</sup><sup>_/_12.Let (C2</sup><sup>_′_)</sup> denote the stronger property that _|Js_ ( _A_ ) _| <_ 2 _tM_ ( _t_ ) for every _A ⊆ U_ and _s ∈{_ 1 _, . . . , K −_ 1 _}_ ; summing over fewer than _K_<sup>2</sup> pairs ( _r, s_ ) _∈{_ 1 _, . . . , K −_ 1 _}_<sup>2</sup> at _A_ = _Q≤r_ ( **p** ) shows that (C2<sup>_′_</sup> ) implies _|_ Act( **p** ) _| ≤_ 2 _tK_<sup>2</sup> _M_ ( _t_ ) = _N_ act( _t_ ) for every **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>,hence(C2).WeshowviaLemmaB.1thateach</sup> of Pr[ _¬_ (C1)], Pr[ _¬_ (C2<sup>_′_</sup> ) _∧_ (C1)], and Pr[ _¬_ (C3)] is strictly less than _e_<sup>_−_3</sup> _<_ 1 _/_ 10, so (C1)–(C3) hold simultaneously with probability _>_ 1 _/_ 2. **Verification of (C1).** For _S_ = _∅_ , _|Y_ ( _∅_ ) _|_ = _u ≥_ 2<sup><u>1</u></sup><sup>_uπ_(</sup><sup>_∅_)holdsdeterministically.For1</sup><sup>_≤|S| ≤t_,</sup> _|Y_ ( _S_ ) _| ∼_ Bin( _u, π_ ( _S_ )) has mean _≥ uπ_ min( _t_ ) _> u_<sup>11</sup><sup>_/_12</sup> , so _|Y_ ( _S_ ) _| <_ 2<sup><u>1</u></sup><sup>_uπ_(</sup><sup>_S_)occurswithprobability</sup> at most exp( _−_<sup><u>1</u></sup> 8<sup>_u_11</sup><sup>_/_12)byLemmaB.1(2b).</sup> Union-bounding over at most _t_ ( _K|I|_ )<sup>_t_</sup> nonempty index-distinct sets gives Pr[ _¬_ (C1)] _<_ exp(3 _u_<sup>1</sup><sup>_/_8</sup> _−_ 8<sup><u>1</u></sup><sup>_u_11</sup><sup>_/_12)</sup><sup>_< e−_3.</sup> 

**Verification of (C2**<sup>_′_</sup> **).** Witnessing pairs ( _Sq, αq_ ) need not be independent if _αq′ ∈_ ch( _Sq_ ), so we first extract _M_ ( _t_ ) mutually non-interfering witnesses via a sparse conflict graph. Suppose _|Js_ ( _A_ ) _| ≥ R_ 0 := 2 _tM_ ( _t_ ) for some _A ⊆ U_ and _s ∈{_ 1 _, . . . , K −_ 1 _}_ . Pick _R_ 0 distinct indices _α_ 1 _, . . . , αR_ 0 _∈Js_ ( _A_ ) with witnessing index-distinct sets _S_ 1 _, . . . , SR_ 0 _⊆J_ satisfying _|Sq| ≤ t −_ 1 and _αq ∈/_ ch( _Sq_ ), and form an undirected conflict graph on [ _R_ 0] joining _q̸_ = _q_<sup>_′_</sup> whenever _αq′ ∈_ ch( _Sq_ ) or _αq ∈_ ch( _Sq′_ ). Because each _|Sq| ≤ t −_ 1 and _α_ 1 _, . . . , αR_ 0 are distinct, this graph has at most ( _t −_ 1) _R_ 0 edges and average degree _d ≤_ 2 _t −_ 2; by Turán’s theorem [1, The Probabilistic Lens: Turán’s Theorem], it contains an independent set of size at least _R_ 0 _/_ ( _d_ + 1) _≥_ 2 _t_ <u>2</u> _−t_ 1<sup>_M_(</sup><sup>_t_)</sup><sup>_> M_(</sup><sup>_t_),</sup> yielding a tuple (( _Sℓ_<sup>_′, αℓ_))</sup><sup>_M_</sup> _ℓ_ =1<sup>(</sup><sup>_t_)whoseindices</sup><sup>_α_1</sup><sup>_, . . . , αM_(</sup><sup>_t_)arepairwisedistinctanddisjointfrom</sup> ⋃︁ _ℓ_<sup>ch(</sup><sup>_S_</sup> _ℓ_<sup>_′_).</sup> 

Fix _A ⊆ U_ , _s ∈{_ 1 _, . . . , K −_ 1 _}_ , and such a tuple (( _Sℓ_<sup>_′, αℓ_))</sup><sup>_M_</sup> _ℓ_ =1<sup>(</sup><sup>_t_),andconditionon(</sup><sup>_ωα_)</sup> _α∈_<sup>⋃︁</sup> _ℓ_<sup>ch(</sup><sup>_S_</sup> _ℓ_<sup>_′_)</sup> satisfying _|Y_ ( _Sℓ_<sup>_′_)</sup><sup>_|≥_</sup><sup><u>1</u></sup> 2<sup>_uπ_(</sup><sup>_S_</sup> _ℓ_<sup>_′_)forall</sup><sup>_ℓ∈_[</sup><sup>_M_(</sup><sup>_t_)].Then</sup><sup>_Wℓ_:=</sup><sup>_Y_(</sup><sup>_S_</sup> _ℓ_<sup>_′_)</sup><sup>_∩Ts_(</sup><sup>_ωα_</sup> _ℓ_<sup>)=</sup><sup>_Y_(</sup><sup>_S_</sup> _ℓ_<sup>_′∪{_(</sup><sup>_αℓ, s_)</sup><sup>_}_)</sup> are conditionally mutually independent subsets of _Y_ ( _Sℓ_<sup>_′_)includingeachelementindependently</sup> with probability _qs_ , each of mean _qs|Y_ ( _Sℓ_<sup>_′_)</sup><sup>_| ≥_</sup><sup><u>1</u></sup> 2<sup>_uπ_(</sup><sup>_S_</sup> _ℓ_<sup>_′∪{_(</sup><sup>_αℓ, s_)</sup><sup>_}_)</sup><sup>_≥_</sup><sup><u>1</u></sup> 2<sup>_uπ_min(</sup><sup>_t_).LemmaB.1(3)at</sup> _ε_ 0 = _γ/_ 2 bounds the joint conditional jump probability by 3<sup>_M_(</sup><sup>_t_)</sup> exp( _−M_ ( _t_ )<sup>_<u>γ</u>_2</sup><sup>_π_</sup> 600<sup><u>min(</u></sup><sup>_t_</sup><sup><u>)</u></sup> _u_ ). There are 2<sup>_u_</sup> sets _A_ , fewer than _K_ scales _s_ , and at most ( _t_ ( _K|I|_ )<sup>_t_</sup> )<sup>_M_(</sup><sup>_t_)</sup> tuples. Since 3 _t ≤_ 3<sup>_t_</sup> for all _t ≥_ 2 gives 3 _t_ ( _K|I|_ )<sup>_t_</sup> _≤_ (3 _K|I|_ )<sup>_t_</sup> , we have _M_ ( _t_ )<sup>_<u>γ</u>_2</sup><sup>_π_</sup> 600<sup><u>min(</u></sup><sup>_t_</sup><sup><u>)</u></sup> _≥_ 4 and<sup>_<u>γ</u>_2</sup><sup>_π_</sup> 600<sup><u>min(</u></sup><sup>_t_</sup><sup><u>)</u></sup> _u ≥_ 4 _u/M_ ( _t_ ) _≥_ 4 _u_<sup>11</sup><sup>_/_12</sup> _>_ 6 _u_<sup>1</sup><sup>_/_8</sup> _>_ 2 ln(3 _t_ ( _K|I|_ )<sup>_t_</sup> ), so the union bound gives Pr[ _¬_ (C2<sup>_′_</sup> ) _∧_ (C1)] _<_ 2<sup>_u_</sup> _K_ exp( _−_ 2 _u_ ) _< e_<sup>_−u_</sup> _< e_<sup>_−_3</sup> . 

**Verification of (C3).** To control all **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>and</sup><sup>_B⊆U_simultaneously,weclamppricesto</sup> [0 _, τK_ ]<sup>_U_</sup> and discretize onto a _u_<sup>_−_4</sup><sup>_/_3</sup> -grid. Given any **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>and</sup><sup>_B⊆U_,defining</sup><sup>**p**¯</sup><sup>_∈_[0</sup><sup>_, τK_]</sup><sup>_U_</sup> by _p_ ¯ _j_ := min( _pj, τK_ ) for _j ∈ B_ and _p_ ¯ _j_ := _τK_ for _j ∈/ B_ satisfies Surp _B_ ( _ω,_ **p** ) = Surp _U_ ( _ω,_ ¯ **p** ) for all _ω ∈_ Ωch because _wj_ ( _ω_ ) _≤ τK_ , and hence _µB_ ( **p** ) = _µU_ ( **p** ¯), reducing (C3) to [0 _, τK_ ]<sup>_U_</sup> on _B_ = _U_ . Form the grid _N_ := _{ku_<sup>_−_4</sup><sup>_/_3</sup> : _k ∈{_ 0 _, . . . , ⌊C_ 0( _t_ ) _u_<sup>1</sup><sup>_/_3</sup> _⌋}}_<sup>_U_</sup> , of size _|N| ≤_ ( _u_<sup>5</sup><sup>_/_12</sup> + 1)<sup>_u_</sup> _<_ exp(<sup><u>1</u></sup> 2<sup>_u_25</sup><sup>_/_24).</sup> Fix **q** _∈N_ and _i ∈_ [ _V_ 0]. For each weight vector _ωα_ with _α ∈I_<sup>(</sup><sup>_i_)</sup> , the _u_ summands of Surp _U_ ( _ωα,_ **q** ) are independent in [0 _, τK_ ] with mean _µU_ ( **q** ), so Lemma B.1(1) bounds Pr[ _|_ Surp _U_ ( _ωα,_ **q** ) _− µU_ ( **q** ) _| > u_<sup>_−_1</sup><sup>_/_3</sup> ] _≤_ 2 exp( _−_ 2 _u_<sup>1</sup><sup>_/_3</sup> _/C_ 0( _t_ )<sup>2</sup> ) _≤_ 2 exp( _−_ 2 _u_<sup>1</sup><sup>_/_6</sup> ). Using (︁ _Nu_ 0)︁ _<_ ( _eN_ 0 _/u_ ) _u <_ exp(2 _u_ 13 _/_ 12) and union-bounding _u_ simultaneous failures over _N_ and _i ∈_ [ _V_ 0] gives 

Pr[ _¬_ (C3)] _≤|N|V_ 0(︁ _Nu_ 0)︁2 _u_ exp( _−_ 2 _u_ 7 _/_ 6) _<_ exp(4 _u_ 13 _/_ 12 _−_ 2 _u_ 7 _/_ 6) _< e−_ 3 _._ 

Rounding any **p** ¯ _∈_ [0 _, τK_ ]<sup>_U_</sup> coordinatewise down to **q** _∈N_ shifts Surp _U_ ( _ωα, ·_ ) and _µU_ ( _·_ ) by at most _u · u_<sup>_−_4</sup><sup>_/_3</sup> = _u_<sup>_−_1</sup><sup>_/_3</sup> each, widening _u_<sup>_−_1</sup><sup>_/_3</sup> to 3 _u_<sup>_−_1</sup><sup>_/_3</sup> . 

33 

**Lemma B.3** (High-probability slice-accuracy of a fresh test weight vector) **.** _For every integer t ≥_ 2 _and every integer u ≥ m_ 0( _t_ ) _, with V_ 0 = _V_ 0( _t_ ) _, G_ = ([ _V_ 0] _, EG_ ) _, and N_ 0 = _V_ 0 _u_<sup>4</sup> _as above, fix deterministic weight pools_ ( _ωα_ ) _α∈I satisfying (C1)–(C3) of Lemma 3.4. For every_ **p** _∈_ R<sup>_U_</sup> _≥_ 0<sup>_,a_</sup> _fresh test weight vector σ ∼ ν_ Bern _is slice-accurate on U and on Q≤r_ ( **p** ) _for all r ∈{_ 0 _, . . . , K} with probability strictly greater than_ 1 _− u_<sup>_−_3</sup> _. Proof._ There are _K_ + 2 fixed sets _A ∈{U } ∪{Q≤r_ ( **p** ) : _r ∈{_ 0 _, . . . , K}}_ , _K_ + 1 slices _s ∈{_ 0 _, . . . , K}_ , and at most ( _t_ + 1)( _K|I|_ )<sup>_t_</sup> index-distinct sets _S ⊆J_ with _|S| ≤ t_ . For each triple ( _A, s, S_ ), _|Ws_ ( _σ_ ) _∩A∩Y_ ( _S_ ) _|_ =<sup>∑︁</sup> _j∈Y_ ( _S_ )<sup>**1**[</sup><sup>_j∈A_]</sup><sup>**1**[</sup><sup>_j∈Ws_(</sup><sup>_σ_)] is a sum of</sup><sup>_|Y_(</sup><sup>_S_)</sup><sup>_| ≥_</sup> 2<sup><u>1</u></sup><sup>_uπ_min(</sup><sup>_t_)</sup><sup>_≥_1 independent</sup> [0 _,_ 1]-valued random variables with mean _ρs|A ∩ Y_ ( _S_ ) _|_ . By Lemma B.2(2), we have _δ_<sup>2</sup> _ρ_<sup>2</sup> _K_<sup>_π_min(</sup><sup>_t_)</sup><sup>_>_</sup> ( _δρKπ_ min( _t_ ))<sup>2</sup> _≥ u_<sup>_−_1</sup><sup>_/_6</sup> , so Lemma B.1(1) shows that each triple fails slice-accuracy with probability at most 2 exp( _−_ 2 _δ_<sup>2</sup> _ρ_<sup>2</sup> _s_<sup>_|Y_(</sup><sup>_S_)</sup><sup>_|_)</sup><sup>_≤_2 exp(</sup><sup>_−u_5</sup><sup>_/_6).Union-bounding over all (</sup><sup>_K_+ 2)(</sup><sup>_K_+ 1)(</sup><sup>_t_+ 1)(</sup><sup>_K|I|_)</sup><sup>_t_</sup> triples gives total failure probability _<_ exp(4 _u_<sup>1</sup><sup>_/_8</sup> _− u_<sup>5</sup><sup>_/_6</sup> ) _< e_<sup>_−u_1</sup><sup>_/_2</sup> _< u_<sup>_−_3</sup> . 

## **References** 

- [1] N. Alon and J. H. Spencer, _The Probabilistic Method_ , 4th ed., John Wiley & Sons, Hoboken, NJ, 2016. 

- [2] Y. Anbalagan, H. Huang, S. Lovett, S. Norin, A. Vetta, and H. Wu, _Large supports are required for well-supported Nash equilibria_ , in _Approximation, Randomization, and Combinatorial Optimization. Algorithms and Techniques (APPROX/RANDOM)_ , LIPIcs vol. 40, 2015, pp. 78– 84. 

- [3] M. Babaioff, N. Immorlica, B. Lucier, and S. M. Weinberg, _A simple and approximately optimal mechanism for an additive buyer_ , in _Proceedings of the 55th Annual IEEE Symposium on Foundations of Computer Science (FOCS)_ , 2014, pp. 21–30. 

- [4] K. Banihashem, M. T. Hajiaghayi, D. R. Kowalski, P. Krysta, and J. Olkowski, _Power of posted-price mechanisms for prophet inequalities_ , in _Proceedings of the 2024 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA)_ , 2024, pp. 4580–4604. 

- [5] K. Bhawalkar and T. Roughgarden, _Welfare guarantees for combinatorial auctions with item bidding_ , in _Proceedings of the 22nd Annual ACM-SIAM Symposium on Discrete Algorithms (SODA)_ , 2011, pp. 700–709. 

- [6] Y. Cai, Z. Chen, and J. Wu, _Simultaneous auctions are approximately revenue-optimal for subadditive bidders_ , in _Proceedings of the 64th Annual IEEE Symposium on Foundations of Computer Science (FOCS)_ , 2023, pp. 134–147. 

- [7] Y. Cai, N. R. Devanur, and S. M. Weinberg, _A duality-based unified approach to Bayesian mechanism design_ , in _Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC)_ , 2016, pp. 926–939. 

- [8] Y. Cai, V. Gupta, Y. Jiang, C. Liaw, A. Mehta, G. Velegkas, and D. Wang, _Cogentic: Multiagent orchestration for automated proof discovery_ , arXiv preprint arXiv:2609.40324, 2026. 

- [9] Y. Cai and M. Zhao, _Simple mechanisms for subadditive buyers via duality_ , in _Proceedings of the 49th Annual ACM SIGACT Symposium on Theory of Computing (STOC)_ , 2017, pp. 170–183. 

34 

- [10] S. Chawla, J. D. Hartline, D. L. Malec, and B. Sivan, _Multi-parameter mechanism design and sequential posted pricing_ , in _Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC)_ , 2010, pp. 311–320. 

- [11] E. H. Clarke, _Multipart pricing of public goods_ , _Public Choice_ **11** (1971), 17–33. 

- [12] J. Correa and A. Cristi, _A constant factor prophet inequality for online combinatorial auctions_ , in _Proceedings of the 55th Annual ACM Symposium on Theory of Computing (STOC)_ , 2023, pp. 686–697. 

- [13] P. Cramton, Y. Shoham, and R. Steinberg (eds.), _Combinatorial Auctions_ , MIT Press, Cambridge, MA, 2006. 

- [14] C. Daskalakis, A. Deckelbaum, and C. Tzamos, _Strong duality for a multiple-good monopolist_ , _Econometrica_ **85** (2017), no. 3, 735–767. 

- [15] P. Dütting, T. Kesselheim, and B. Lucier, _An O_ (log log _m_ ) _prophet inequality for subadditive combinatorial auctions_ , _SIAM J. Comput._ **53** (2024), no. 6, FOCS20-239–FOCS20-275. Preliminary version in _FOCS 2020_ , pp. 306–317. 

- [16] L. Einav, C. Farronato, J. Levin, and N. Sundaresan, _Auctions versus posted prices in online markets_ , _J. Political Econ._ **126** (2018), no. 1, 178–215. 

- [17] P. Erdős, _On a problem in graph theory_ , _Math. Gaz._ **47** (1963), no. 361, 220–223. 

- [18] M. Feldman, N. Gravin, and B. Lucier, _Combinatorial auctions via posted prices_ , in _Proceedings of the 26th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA)_ , 2015, pp. 123–135. 

- [19] D. Fotakis, K. Kritharidis, C. Platanos, and T. Tolias, _Nearly tight bounds for static item prices in subadditive combinatorial auctions_ , 2026. Available at `https://github.com/harrisp28/ Nearly-Tight-Bounds-for-Static-Item-Pricing-in-Subadditive-CombinatorialAuctions` . 

- [20] T. Groves, _Incentives in teams_ , _Econometrica_ **41** (1973), no. 4, 617–631. 

- [21] J. A. Haight, _Difference covers which have small k-sums for any k_ , _Mathematika_ **20** (1973), no. 1, 109–118. 

- [22] M. T. Hajiaghayi, R. Kleinberg, and T. Sandholm, _Automated online mechanism design and prophet inequalities_ , in _Proceedings of the 22nd AAAI Conference on Artificial Intelligence (AAAI)_ , 2007, pp. 58–65. 

- [23] S. Hart and N. Nisan, _Approximate revenue maximization with multiple items_ , _J. Econom. Theory_ **172** (2017), 313–347. 

- [24] J. D. Hartline and T. Roughgarden, _Simple versus optimal mechanisms_ , in _Proceedings of the 10th ACM Conference on Electronic Commerce (EC)_ , 2009, pp. 225–234. 

- [25] W. Hoeffding, _Probability inequalities for sums of bounded random variables_ , _J. Amer. Statist. Assoc._ **58** (1963), no. 301, 13–30. 

- [26] S. Khot, R. J. Lipton, E. Markakis, and A. Mehta, _Inapproximability results for combinatorial auctions with submodular utility functions_ , _Algorithmica_ **52** (2008), no. 1, 3–18. 

35 

- [27] R. Kleinberg and S. M. Weinberg, _Matroid prophet inequalities_ , in _Proceedings of the 44th Annual ACM Symposium on Theory of Computing (STOC)_ , 2012, pp. 123–136. 

- [28] U. Krengel and L. Sucheston, _Semiamarts and finite values_ , _Bull. Amer. Math. Soc._ **83** (1977), no. 4, 745–747. 

- [29] B. Lehmann, D. Lehmann, and N. Nisan, _Combinatorial auctions with decreasing marginal utilities_ , _Games Econom. Behav._ **55** (2006), no. 2, 270–296. 

- [30] D. Lehmann, L. I. O’Callaghan, and Y. Shoham, _Truth revelation in approximately efficient combinatorial auctions_ , _J. ACM_ **49** (2002), no. 5, 577–602. 

- [31] S. Li, _Obviously strategy-proof mechanisms_ , _Amer. Econ. Rev._ **107** (2017), no. 11, 3257–3287. 

- [32] P. Milgrom, _Putting Auction Theory to Work_ , Cambridge University Press, Cambridge, 2004. 

- [33] M. Mitzenmacher and E. Upfal, _Probability and Computing: Randomization and Probabilistic Techniques in Algorithms and Data Analysis_ , 2nd ed., Cambridge University Press, Cambridge, 2017. 

- [34] N. Nisan and I. Segal, _The communication requirements of efficient allocations and supporting prices_ , _J. Econom. Theory_ **129** (2006), no. 1, 192–224. 

- [35] S. J. Rassenti, V. L. Smith, and R. L. Bulfin, _A combinatorial auction mechanism for airport time slot allocation_ , _Bell J. Econ._ **13** (1982), no. 2, 402–417. 

- [36] A. Rubinstein and S. M. Weinberg, _Simple mechanisms for a subadditive buyer and applications to revenue monotonicity_ , _ACM Trans. Econ. Comput._ **6** (2018), no. 3–4, 19:1–19:25. Preliminary version in _EC 2015_ , pp. 377–394. 

- [37] E. Samuel-Cahn, _Comparison of threshold stop rules and maximum for independent nonnegative random variables_ , _Ann. Probab._ **12** (1984), no. 4, 1213–1216. 

- [38] W. Vickrey, _Counterspeculation, auctions, and competitive sealed tenders_ , _J. Finance_ **16** (1961), no. 1, 8–37. 

- [39] A. C.-C. Yao, _An n-to-_ 1 _bidder reduction for multi-item auctions and its applications_ , in _Proceedings of the 26th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA)_ , 2015, pp. 92–109. 

36 

