# Intractability of Approximate Correlated Equilibria in Two-Player Convex Games 

### October 27, 2026 

#### **Abstract** 

We show that computing an _ϵ_ -approximate normal-form correlated equilibrium ( _ϵ_ -CE) in two-player convex games admits no fully polynomial-time approximation scheme (FPTAS), resolving a central open question of Anagnostides et al. [1]. Specifically, in the standard firstorder black-box oracle model on the unit Euclidean balls _X_ 1 = _Bd_ 1( **0** _,_ 1) and _X_ 2 = _Bd_ 2( **0** _,_ 1) ( _d_ = _d_ 1 + _d_ 2), we construct a family of<sup><u>1</u></sup> 2<sup>-stronglyconvexquadraticgameswithcostsin[0</sup><sup>_,_1]and</sup> Euclidean Lipschitz constant _L <_ _~~√~~ d_ on which every randomized algorithm outputting a _d_<sup><u>1</u>-CE</sup> with probability at least<sup><u>2</u></sup> 3<sup>requiresatleastexp(Ω(</sup><sup>_d_1</sup><sup>_/_16)) =</sup><sup>_dω_(1)oraclequeries—regardlessof</sup> internal running time or the support size of the output distribution. 

At the core of our construction is a self-map _fV_ : R<sup>_d_0</sup> _→ Bd_ 0 ( **0** _,_ 16<sup><u>1</u>)whosefixed-pointiterates</sup> trace an exact _N_ -step post-order traversal ( _N_ = 3 _·_ 2<sup>_k_</sup> _−_ 2) of a recursive binary-unary tree _Fk_ along near-orthogonal Rademacher vectors. Two combinatorial properties drive the proof: (1) an exact telescoping partition of unity<sup>∑︁</sup> _s∈Fk_<sup>_Ls_(</sup><sup>_w_) = 1</sup><sup>_−wr_</sup> _k_<sup>acrossallcontinuousactivations</sup> _w ∈_ [0 _,_ 1]<sup>_Fk_</sup> , and (2) a post-order stack identity showing that for each vertex _s_<sup>_′_</sup> _∈Fk_ , the active set _B_ ( _s_<sup>_′_</sup> ) partitions the post-order prefix _{u ≤_ post _s_<sup>_′_</sup> _}_ =<sup>⨆︁</sup> _b∈B_ ( _s_<sup>_′_</sup> )<sup>Subtree(</sup><sup>_b_) into disjoint subtrees,</sup> which yields the exact upper-triangular intersection matrix _|_ Path( _s, rk_ ) _∩ B_ ( _s_<sup>_′_</sup> ) _|_ = I[ _s ≤_ post _s_<sup>_′_</sup> ]. Contracting the two-player conditional-expectation residual _AfV_ ( _X_ act) _− X_ act against the nonconservative test vector field _G_ ( _x_ ) =<sup>∑︁</sup> _s∈Fk_<sup>_Ls_(</sup><sup>_w_(</sup><sup>_x_))</sup><sup>_us_(with</sup><sup>_us_= ∑︁</sup> _a∈_ Path( _s,rk_ )<sup>_va_)producesa</sup> strictly positive symmetrized drift exceeding 329<sup>_α_acrossallactivepairsinthepre-terminalslab</sup> _{|⟨x, vrk ⟩| ≤ τ_ 0 _}_ , forcing any algorithm that has not yet discovered the hidden root vector _vrk_ to incur swap regret exceeding _d_<sup><u>1</u>.</sup> 

## **1 Introduction** 

A two-player convex game _G_ = ( _X_ 1 _, X_ 2 _, c_ 1 _, c_ 2) consists of compact convex strategy sets _Xi ⊆ Bdi_ ( **0** _, R_ ) _⊂_ R<sup>_di_</sup> ( _d_ = _d_ 1 + _d_ 2) and _L_ -Lipschitz cost functions _ci_ : _X_ 1 _× X_ 2 _→_ [0 _,_ 1] that are convex in player _i_ ’s own strategy _xi_ for each fixed opponent strategy _x−i_ . A fundamental divide separates tractable and potentially intractable correlated solution concepts in such games: 

- On the positive side, _coarse correlated equilibria_ , _linear correlated equilibria_ , and polydimensional Φ _-equilibria_ all admit algorithms running in time poly( _d, R, L,_ 1 _/ϵ_ ) [5, 4, 1]. 

- On the other hand, for full _normal-form correlated equilibria_ ( _ϵ_ -CE)—where each player demands low swap regret against _all_ strategy modifications _ϕi_ : _Xi →Xi_ —all known algorithms require exp(Ω(1<sup>˜</sup> _/ϵ_ )) oracle queries via the `TreeSwap` framework [7, 3]. 

Recently, Anagnostides et al. [1] (Theorem 3.1) showed that computing an _ϵ_ -CE in two-player convex quadratic games is as hard as finding an _ϵ_<sup>_′_</sup> -approximate fixed point of an unknown norm 

1 

contraction (UnkContr). However, that reduction requires exponentially small precision _ϵ_ = Θ( _γ_<sup>2</sup> _δ_<sup>2</sup> ) when the contraction modulus _γ_ is close to 1, leaving open whether two-player convex games admit an FPTAS running in time poly( _d, R, L,_ 1 _/ϵ_ ) at inverse-polynomial error _ϵ_ = 1 _/_ poly( _d_ ). 

### **1.1 Main Result** 

We resolve this question in the negative: even on exact unit Euclidean balls _Xi_ = _Bdi_ ( **0** _,_ 1) with <u>12</u><sup>-stronglyconvexquadraticcostsandsublinearLipschitzmodulus</sup><sup>_L <_</sup> _~~√~~ d_ , finding a _d_<sup><u>1</u>-CErequires</sup> superpolynomial (exp(Ω( _d_<sup>1</sup><sup>_/_16</sup> ))) oracle calls. **Theorem 1** (Informal Version of Theorem 2) **.** _For every sufficiently large ambient dimension d_ = _d_ 1 + _d_ 2 _, there exists a finite family of two-player convex games on X_ 1 = _Bd_ 1( **0** _,_ 1) _and X_ 2 = _Bd_ 2( **0** _,_ 1) _whose costs c_ 1 _, c_ 2 : _X_ 1 _× X_ 2 _→_ [0 _,_ 1] _are_<sup><u>1</u></sup> 2<sup>_-stronglyconvexineachplayer’sown_</sup> _strategy and L-Lipschitz with L <_ _~~√~~ d, such that any randomized black-box algorithm outputting a d_ <u>1</u><sup>_-CEwithprobabilityatleast_</sup><sup><u>2</u></sup> 3<sup>_requiresatleast_</sup> 2<sup><u>1</u>exp</sup> (︁Ω( _d_<sup>1</sup><sup>_/_16</sup> ))︁ = _d_<sup>_ω_(1)</sup> _first-order queries._ 

### **1.2 Proof Overview and Overcoming Three Structural Barriers** 

Our hard game family implements an asymmetric imitation-chasing dynamic on active coordinates _x_ act _, y_ act _∈_ R<sup>_d_0</sup> padded to unit balls _Xi_ = _Bdi_ ( **0** _,_ 1): 



<!-- Start of picture text -->
2<br>c 1( x, y ) = 1 2 + 1 2 , c 2( x, y ) = 1 2 + 1 2 .<br>4 ∥x pad ∥ 2 4 ∥y pad ∥ 2<br>4⃦⃦ x act  − y act 4⃦⃦ y act  − fV ( x act)⃦⃦ 2<br><!-- End of picture text -->

Here Player 1 wants _x_ act to match Player 2’s action _y_ act, while Player 2 wants _y_ act to match the next-step target _fV_ ( _x_ act). On any _ϵ_ -CE _µ_ , Player 1 can deviate to the conditional expectation _PY_ act( _x_ act) = E _µ_ [ _Y_ act _| X_ act = _x_ act] and Player 2 can deviate to _P_<sup>_⋆_</sup> _fV_ ( _X_ act)( _y_ act) = E _µ_ [ _fV_ ( _X_ act) _| Y_ act = _y_ act]. Composing the two conditional expectation operators yields a self-adjoint contraction _A_ := _PP_<sup>_⋆_</sup> on _L_<sup>2</sup> ( _µ_ 1 _,_ proj; R<sup>_d_0</sup> ) for which low swap regret implies the approximate fixed-point equation 



<!-- Start of picture text -->
AfV ( X act)  − X act L 2 ( µ 1 , proj) ≤ 4 √ ϵ.<br><!-- End of picture text -->

Turning this _L_<sup>2</sup> residual bound into an unconditional exp(Ω( _d_<sup>1</sup><sup>_/_16</sup> ))-query lower bound at inverse-linear precision _ϵ_ = _d_<sup><u>1</u>requiresovercomingthreeclassicalobstaclessimultaneously:</sup> 

1. **The Halpern Iteration Barrier:** If _fV_ were nonexpansive in _any_ norm _∥· ∥⋆_ , anchored Halpern iteration _xn_ +1 = _n_ +21<sup>_x_0 +</sup><sup>_<u>n</u>_</sup> _n_<sup><u>+1</u></sup> +2<sup>_fV_(</sup><sup>_xn_)wouldfindanapproximatefixedpoint</sup><sup>_∥xn −_</sup> _fV_ ( _xn_ ) _∥⋆ ≤_<sup>_~~√~~_</sup> _<u>ϵ</u>_ <u>—and</u> hence an _ϵ_ -CE—in _O_ (1 _/_<sup>_~~√~~_</sup> _<u>ϵ</u>_ <u>) =</u> _O_ ( _~~√~~ d_ ) queries [6, 2]. Thus _fV_ must have Lipschitz constant Lip( _fV_ ) _≫_ 1 (yet still poly( _d_ ) so _c_ 2 remains _O_ ( _~~√~~ d_ )-Lipschitz), which we achieve using narrow piecewise-linear ramp transitions of width _δw_ = 8(2 _kα_ +1)<sup>combinedwith</sup> a Cauchy–Schwarz active-sparsity bound showing at most _O_ ( _τ_ 0<sup>_−_2)=</sup><sup>_O_(</sup><sup>_k_4)treenodescan</sup> activate at any point in _Bd_ 0( **0** _,_ 1). 

2. **The Single-Block Parseval–Brouwer Barrier:** If moving along an _N_ -step walk required keeping _N_ near-orthogonal directions active simultaneously with inner products _≥ α_ , Bessel’s inequality would force norm _~~√~~ N α ≤_ 1, shrinking _α_ to _O_ ( _N_<sup>_−_1</sup><sup>_/_2</sup> ) and driving _α_<sup>2</sup> below _d_<sup><u>1</u></sup> whenever _N ≫ d_ . We circumvent this via space compression on a recursive tree _Fk_ of depth parameter _k_ and size _N_ = 3 _·_ 2<sup>_k_</sup> _−_ 2: at every step _t_ , the active set _B_ ( _st_ ) stores only the roots of maximal completed subtrees—at most _k_ + 1 vectors—allowing _α_ = 16( _k_ <u>1+1)</u><sup>toremain</sup> inverse-logarithmic in _N_ while all iterates stay inside _Bd_ 0( **0** _,_ 16<sup><u>1</u>).</sup> 

2 

3. **The Orbit-Averaging / Conservative Potential Barrier:** As observed in [1] (Section 5.5), taking the uniform average over the first _M_ = _⌈_ 2 _/ϵ⌉_ pure trajectory steps satisfies E[Φ( _fV_ ( _X_ )) _−_ Φ( _X_ )] =<sup>Φ(</sup><sup>_x_(</sup><sup>_M_))</sup> _M_<sup>_−_Φ(</sup><sup>_x_(0))</sup> _≤ ϵ_ for _every_ bounded scalar potential Φ. Hence contracting _AfV_ ( _X_ act) _− X_ act against any conservative gradient field _∇_ Φ( _X_ act) can never prove a query bound larger than _O_ (1 _/ϵ_ ) = _O_ ( _d_ )! 

To break this telescoping cancellation, we contract _AfV_ ( _X_ act) _−X_ act against a _non-conservative_ test vector field 



<!-- Start of picture text -->
G ( x ) = ∑︂ Ls ( w ( x ))  us, where us := ∑︂ va.<br>s∈Fk a∈ Path( s,rk )<br><!-- End of picture text -->

Here two structural identities work in tandem: 

- First, on the negative side ( _−⟨G_ ( _x_ ) _, x⟩_ ), whenever a tree vertex _a_ has nonzero subtree weight _Sa_ ( _w_ ( _x_ )) =<sup>∑︁</sup> _s∈_ Subtree( _a_ )<sup>_Ls_(</sup><sup>_w_(</sup><sup>_x_))</sup><sup>_>_0,vertex</sup><sup>_a_hasnotyetsaturateditsramp</sup> ( _wa_ ( _x_ ) _<_ 1), so _⟨x, va⟩ < τ_ 0 + _δw ≪_ 2 _kα_ +1<sup>,forcing</sup><sup>_⟨G_(</sup><sup>_x_)</sup><sup>_, x⟩<_</sup> 16<sup><u>3</u></sup><sup>_α_everywherebeforethe</sup> root _rk_ activates. 

- Second, on the positive side (<sup><u>1</u></sup> 2<sup>E[</sup><sup>_⟨G_(</sup><sup>_X_act)</sup><sup>_, fV_(</sup><sup>_X_</sup> act<sup>_′_)</sup><sup>_⟩_+</sup><sup>_⟨G_(</sup><sup>_X_</sup> act<sup>_′_)</sup><sup>_, fV_(</sup><sup>_X_act)</sup><sup>_⟩_]),theac-</sup> tive sets _B_ ( _s_<sup>_′_</sup> ) decompose each post-order prefix _{u ≤_ post _s_<sup>_′_</sup> _}_ =<sup>⨆︁</sup> _b∈B_ ( _s_<sup>_′_</sup> )<sup>Subtree(</sup><sup>_b_)</sup> into disjoint subtrees, which implies the exact upper-triangular inner-product identity _|_ Path( _s, rk_ ) _∩ B_ ( _s_<sup>_′_</sup> ) _|_ = I[ _s ≤_ post _s_<sup>_′_</sup> ]. Symmetrizing across any pair ( _s, s_<sup>_′_</sup> ) _∈Fk_<sup>2gives</sup> I[ _s ≤_ post _s_<sup>_′_</sup> ] + I[ _s_<sup>_′_</sup> _≤_ post _s_ ] _≥_ 1, guaranteeing a positive inner product _>_<sup><u>31</u></sup> 64<sup>_α_for</sup><sup>_every_</sup> pair of pre-terminal states ( _x, x_<sup>_′_</sup> )—even if an equilibrium mixes over exponentially many steps of the trajectory! 

## **2 Preliminaries** 

**Notation 1** (Vectors, Projections, and Finite Distributions) **.** Throughout, let N := _{_ 1 _,_ 2 _,_ 3 _, . . . }_ and N0 := _{_ 0 _,_ 1 _,_ 2 _, . . . }_ . For a finite set _S_ , _|S|_ denotes its cardinality and _⊔_ denotes disjoint set union ( _A ∩ B_ = _∅_ ). Sequence concatenation is written ( _a_ 1 _, . . . , ap_ ) _∥_ ( _b_ 1 _, . . . , bq_ ) := ( _a_ 1 _, . . . , ap, b_ 1 _, . . . , bq_ ), and I[ _P_ ] _∈{_ 0 _,_ 1 _}_ denotes the indicator of predicate _P_ . For _m ∈_ N0, R<sup>_m_</sup> denotes _m_ -dimensional Euclidean space (with R<sup>0</sup> := _{_ () _}_ , **0** 0 := (), and _<u>∥</u>_ **0** 0 _<u>∥</u>_ 2 := 0), equipped with standard inner product _⟨x, y⟩_ =<sup>∑︁</sup><sup>_m_</sup> _j_ =1<sup>_xjyj_,Euclideannorm</sup><sup>_∥x∥_2=</sup> ~~√~~ _⟨x, x⟩_ , and _ℓ∞_ norm _∥x∥∞_ = max1 _≤j≤m |xj|_ . We write _Bm_ ( _z_ 0 _, r_ ) := _{z ∈_ R<sup>_m_</sup> : _∥z − z_ 0 _∥_ 2 _≤ r}_ for the closed Euclidean ball of radius _r >_ 0 centered at _z_ 0, _S_<sup>_m−_1</sup> := _{z ∈_ R<sup>_m_</sup> : _∥z∥_ 2 = 1 _}_ for the unit sphere, and 



<!-- Start of picture text -->
Π Bm ( 0 , 1)( z ) := z (︁ z ∈ R m )︁<br>max { 1 , ∥z∥ 2 }<br><!-- End of picture text -->

for radial clamping onto the unit Euclidean ball. For scalars _t ∈_ R and _a < b_ , let ( _t_ )+ := max _{_ 0 _, t}_ and clip[ _a,b_ ]( _t_ ) := min _{b,_ max _{a, t}}_ . When taking extrema over subsets _A ⊆ S_ of a family _w ∈_ [0 _,_ 1]<sup>_S_</sup> , we adopt the standard empty-set conventions min _b∈∅ wb_ := 1 and max _b∈∅ wb_ := _−∞_ (with max _{x, −∞}_ := _x_ for all _x ∈_ R), under which min _b∈A∪{u} wb_ = min {︁ min _b∈A wb, wu_ }︁ holds for all _A ⊆ S_ and _u ∈ S_ . 

For any nonempty set _S_ , ∆fin( _S_ ) denotes the family of finitely supported probability distributions _µ_ =<sup>∑︁</sup><sup>_M_</sup> _r_ =1<sup>_prδ_</sup> _z_<sup>(</sup><sup>_r_)(</sup><sup>_M∈_N,</sup><sup>_pr>_0,∑︁</sup><sup>_M_</sup> _r_ =1<sup>_pr_=1,</sup><sup>_z_(</sup><sup>_r_)</sup><sup>_∈S_),withfinitesupportsupp(</sup><sup>_µ_):=</sup> _{z ∈ S_ : _µ_ ( _{z}_ ) _>_ 0 _}_ and uniform distribution Unif( _S_ ) :=<sup>∑︁</sup> _z∈S |S_ <u>1</u> _|_<sup>_δz_when</sup><sup>_S_isfinite.For</sup> any _ν ∈_ ∆fin( _S_ ) and functions _F, H_ : _S →_ R<sup>_m_</sup> , the Hilbert space _L_<sup>2</sup> <u>(</u> _ν_ <u>; R</u><sup>_m_</sup> <u>)</u> has inner product _⟨F, H⟩L_ 2( _ν_ ;R _m_ ) := E _Z∼ν_ [ _⟨F_ ( _Z_ ) _, H_ ( _Z_ ) _⟩_ ] and norm _∥F ∥L_ 2( _ν_ ;R _m_ ) := _⟨F, F ⟩L_ 2( _ν_ ;R _m_ ). ~~√~~ 

3 

**Definition 1** (Two-Player Convex Games and _ϵ_ -Approximate Correlated Equilibria) **.** A _two-player convex game G_ = ( _X_ 1 _, X_ 2 _, c_ 1 _, c_ 2) specifies (writing _−i_ := 3 _− i_ and ( _x, y_ ) := ( _x_ 1 _, x_ 2) _∈_ R<sup>_d_1</sup> _×_ R<sup>_d_2</sup> ): 

1. Compact convex strategy spaces _Xi ⊂_ R<sup>_di_</sup> ( _i ∈{_ 1 _,_ 2 _}_ , _d_ := _d_ 1 + _d_ 2) satisfying _Bdi_ ( **0** _,_ 1) _⊆ Xi ⊆ Bdi_ ( **0** _, R_ ) for some radius _R ≥_ 1; 

2. Cost functions _ci_ : _X_ 1 _× X_ 2 _→_ [0 _,_ 1] ( _i ∈{_ 1 _,_ 2 _}_ ) such that: 

   - **(Own convexity)** for every fixed _x−i ∈X−i_ , _xi ↦→ ci_ ( _xi, x−i_ ) is convex on _Xi_ ; when differentiable in _xi_ , we write _∇xc_ 1( _x, y_ ) := _∇x_ 1 _c_ 1( _x, y_ ) _∈_ R<sup>_d_1</sup> and _∇yc_ 2( _x, y_ ) := _∇x_ 2 _c_ 2( _x, y_ ) _∈_ R<sup>_d_2</sup> for player _i_ ’s own partial gradient and _∇_<sup>2</sup> _x_<sup>_c_1(</sup><sup>_x, y_)</sup><sup>_, ∇_2</sup> _y_<sup>_c_2(</sup><sup>_x, y_)fortheownpartial</sup> Hessians; 

   - **(Euclidean** _L_ **-Lipschitzness)** for all _x_ 1 _, x_<sup>_′_</sup> 1<sup>_∈X_1and</sup><sup>_x_2</sup><sup>_, x′_</sup> 2<sup>_∈X_2,</sup> 



<!-- Start of picture text -->
ci ( x 1 , x 2)  − ci ( x 1 ′ , x′ 2 ) ≤ L ∥x 1  − x 1 ′ ∥ 2 +  ∥x 2 − x 2 ′ ∥ 2 .<br>(︂ )︂<br><!-- End of picture text -->

For any correlated distribution _µ ∈_ ∆fin( _X_ 1 _× X_ 2), the _swap gap_ (maximum expected swap regret) of player _i ∈{_ 1 _,_ 2 _}_ is 



<!-- Start of picture text -->
SwapGap i ( µ ) := sup E( X 1 ,X 2) ∼µ [︂ ci ( Xi, X−i )  − ci (︁ ϕi ( Xi ) , X−i )︁ ]︂ ,<br>ϕi : Xi→Xi<br><!-- End of picture text -->

where _ϕi_ ranges over all functions from _Xi_ to _Xi_ . A distribution _µ ∈_ ∆fin( _X_ 1 _×X_ 2) is an _ϵ-approximate normal-form correlated equilibrium (ϵ-CE)_ if max _{_ SwapGap1( _µ_ ) _,_ SwapGap2( _µ_ ) _} ≤ ϵ_ . 

**Definition 2** (Black-Box Oracle Model (M1)) **.** In the black-box model **(M1)** [1] (Section 2.1), an algorithm is given ( _d_ 1 _, d_ 2 _, R, L_ ) and accesses: 

1. A _strong separation oracle_ SEP _Xi_ for each _Xi_ ( _i ∈{_ 1 _,_ 2 _}_ ) which, on input _z ∈_ R<sup>_di_</sup> , returns `"FEASIBLE"` if _z ∈Xi_ , or a vector _h ∈_ R<sup>_di_</sup> with _∥h∥∞_ = 1 and max _y∈Xi⟨h, y⟩ < ⟨h, z⟩_ if _z ∈X/ i_ ; 

2. A _first-order game oracle OG_ which, on any query ( _x_ 1 _, x_ 2) _∈_ R<sup>_d_1</sup> _×_ R<sup>_d_2</sup> , returns 



<!-- Start of picture text -->
OG ( x 1 , x 2) := (︁ c 1( x 1 , x 2) , c 2( x 1 , x 2) , ∇x 1 c 1( x 1 , x 2) , ∇x 2 c 2( x 1 , x 2))︁ .<br><!-- End of picture text -->

After at most _Q_ 0 oracle queries and unrestricted internal computation, the algorithm outputs a finitely supported distribution _µ_ =<sup>∑︁</sup><sup>_M_</sup> _j_ =1<sup>_pjδ_</sup> ( _x_<sup>(</sup> 1<sup>_j_)</sup><sup>_,x_(</sup> 2<sup>_j_))</sup><sup>_∈_∆fin(</sup><sup>_X_1</sup><sup>_× X_2)ofarbitrarysupportsize</sup> _M ∈_ N. 

**External Result 1** (Yao’s Minimax Principle [8], Theorem 3) **.** _For any finite nonempty instance family I, distribution π_ 0 _∈_ ∆fin( _I_ ) _, query budget Q_ 0 _∈_ N0 _, randomized Q_ 0 _-query algorithm R (with internal randomness ξ ∼ ν selecting deterministic Q_ 0 _-query algorithms Aξ), and binary predicate S_ ( _I, µ_ out) _∈{_ 0 _,_ 1 _},_ 



<!-- Start of picture text -->
inf S (︁ I, Aξ ( I ))︁ = 1 ≤ sup Pr S (︁ I, A ( I ))︁ = 1 .<br>I∈I ξ Pr ∼ν [︂ ]︂ A det., ≤Q 0 I∼π 0 [︂ ]︂<br><!-- End of picture text -->

4 

## **3 Combinatorial Gadget: The Post-Order Tree** _Fk_ 

To trace an exponential-length trajectory _s_ 1 _, . . . , sN_ while storing at most _k_ + 1 active coordinates at any moment _and_ maintaining an exact partition of unity across all continuous intermediate states _w ∈_ [0 _,_ 1]<sup>_Fk_</sup> , we build a rooted tree _Fk_ of depth parameter _k_ . Each recursive step joins a left copy _Fℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>)andarightcopy</sup><sup>_F_</sup> _ℓ_<sup>(</sup> _−_<sup>_R_</sup> 1<sup>)usingaunary</sup><sup>_bridgevertexbℓ_(parentof</sup><sup>_r_</sup> _ℓ_<sup>(</sup> _−_<sup>_L_)</sup> 1<sup>)followedbythebinary</sup> root _rℓ_ (parent of _bℓ_ and _rℓ_<sup>(</sup> _−_<sup>_R_)</sup> 1<sup>).Inserting</sup><sup>_bℓ_ensuresthateveryvertextransitionintroducesorretires</sup> at most one subtree ceiling at a time so that the activation weights telescope identically. 

**Definition 3** (Post-Order Binary-Unary Tree _Fk_ , Active Sets, and Partition Functions) **.** For any integer _ℓ ∈_ N0 and disjoint ambient vertex sets AmbReq _,_ AmbBlock, define recursively a rooted tree _Fℓ_ = ( _V_ ( _Fℓ_ ) _,_ children) with root _rℓ_ , ordered post-order list PostOrder( _Fℓ_ ), ancestor paths Path _Fℓ_ ( _u, rℓ_ ), and vertex subsets Req( _u_ ) _,_ Block( _u_ ) for each _u ∈ V_ ( _Fℓ_ ) on fresh pairwise disjoint vertices: 

- **Base case (** _ℓ_ = 0 **):** Create a single leaf _r_ 0 disjoint from AmbReq _⊔_ AmbBlock with _V_ ( _F_ 0) := _{r_ 0 _}_ , children( _r_ 0) := _∅_ , PostOrder( _F_ 0) := ( _r_ 0), Path _F_ 0( _r_ 0 _, r_ 0) := _{r_ 0 _}_ , Req( _r_ 0) := AmbReq, and Block( _r_ 0) := _{r_ 0 _} ⊔_ AmbBlock. 

- **Inductive step (** _ℓ ≥_ 1 **):** Create two distinct fresh vertices _bℓ_ ( _bridge_ ) and _rℓ_ ( _root_ ) disjoint from AmbReq _⊔_ AmbBlock, and: 

   1. Build left copy _Fℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>)(root</sup><sup>_r_</sup> _ℓ_<sup>(</sup> _−_<sup>_L_)</sup> 1<sup>) with AmbReq</sup><sup>_L_:= AmbReq and AmbBlock</sup><sup>_L_:=</sup><sup>_{bℓ, rℓ}⊔_</sup> AmbBlock; 

   2. Set children( _bℓ_ ) := _{rℓ_<sup>(</sup> _−_<sup>_L_)</sup> 1<sup>_}_,Req(</sup><sup>_bℓ_):=AmbReq</sup><sup>_⊔{r_</sup> _ℓ_<sup>(</sup> _−_<sup>_L_)</sup> 1<sup>_}_,andBlock(</sup><sup>_bℓ_):=</sup><sup>_{bℓ, rℓ} ⊔_</sup> AmbBlock; 

   3. Recursively build right subtree _Fℓ_<sup>(</sup> _−_<sup>_R_</sup> 1<sup>)withroot</sup><sup>_r_</sup> _ℓ_<sup>(</sup> _−_<sup>_R_)</sup> 1<sup>,AmbReq</sup><sup>_R_:= AmbReq</sup><sup>_⊔{bℓ}_,and</sup> AmbBlock _R_ := _{rℓ} ⊔_ AmbBlock; 

   4. Set children( _rℓ_ ) := _{bℓ, rℓ_<sup>(</sup> _−_<sup>_R_)</sup> 1<sup>_}_,Req(</sup><sup>_rℓ_) := AmbReq</sup><sup>_⊔{bℓ, r_</sup> _ℓ_<sup>(</sup> _−_<sup>_R_)</sup> 1<sup>_}_,andBlock(</sup><sup>_rℓ_) :=</sup><sup>_{rℓ} ⊔_</sup> AmbBlock, keeping (children( _u_ ) _,_ Req( _u_ ) _,_ Block( _u_ )) unchanged for all _u ∈ V_ ( _Fℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>))</sup><sup>_⊔_</sup> _V_ ( _Fℓ_<sup>(</sup> _−_<sup>_R_</sup> 1<sup>));</sup> 

   5. Set _V_ ( _Fℓ_ ) := _V_ ( _Fℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>))</sup><sup>_⊔{bℓ} ⊔V_(</sup><sup>_F_</sup> _ℓ_<sup>(</sup> _−_<sup>_R_</sup> 1<sup>))</sup><sup>_⊔{rℓ}_and</sup> 



<!-- Start of picture text -->
PostOrder( Fℓ ) := PostOrder( Fℓ ( − L 1 ) )  ∥ ( bℓ )  ∥ PostOrder( F ℓ ( − R 1 ))  ∥ ( rℓ ) .<br><!-- End of picture text -->

Along PostOrder( _Fℓ_ ) = ( _u_ 1 _, . . . , uNℓ_ ) ( _Nℓ_ := _|V_ ( _Fℓ_ ) _|_ ), let first( _Fℓ_ ) := _u_ 1, write _ui <_ post _uj ⇐⇒ i < j_ and _ui ≤_ post _uj ⇐⇒ i ≤ j_ , define Path _Fℓ_ ( _rℓ, rℓ_ ) := _{rℓ}_ and Path _Fℓ_ ( _c, rℓ_ ) := _{c} ⊔_ Path _Fℓ_ ( _u, rℓ_ ) for each _c ∈_ children( _u_ ), and define for each _u ∈ V_ ( _Fℓ_ ) its _next-step active set_ 



<!-- Start of picture text -->
B ( u ) := Req( u )  \  children( u ) ∪{u}.<br>(︂ )︂<br><!-- End of picture text -->

Instantiating _ℓ_ = _k ≥_ 2 with AmbReq = AmbBlock = _∅_ defines the top-level tree _Fk_ of size _N_ := _|Fk|_ with post-order sequence ( _s_ 1 _, . . . , sN_ ), root _rk_ = _sN_ , root paths Path( _s, rk_ ) := Path _Fk_ ( _s, rk_ ), and subtrees Subtree( _a_ ) := _{s ∈Fk_ : _a ∈_ Path( _s, rk_ ) _}_ . For any activation vector _w_ = ( _wa_ ) _a∈Fk ∈_ [0 _,_ 1]<sup>_Fk_</sup> and any _s, a ∈Fk_ , define 



<!-- Start of picture text -->
Ls ( w ) := min max , Sa ( w ) := ∑︂ Ls ( w ) .<br>(︃ b∈ Req( s ) wb − b∈ Block( s ) wb )︃+ s∈ Subtree( a )<br><!-- End of picture text -->

5 

Our first lemma establishes the basic recursive properties of _Fk_ : each vertex _st_ ’s next-step active set _B_ ( _st_ ) becomes the prerequisite set Req( _st_ +1) of the very next post-order vertex, has size at most _k_ + 1, and yields an exact partition of unity<sup>∑︁</sup> _s∈Fk_<sup>_Ls_(</sup><sup>_w_) = 1</sup><sup>_−wr_</sup> _k_<sup>.</sup> 

**Lemma 1** (Tree Invariants, Telescoping Partition of Unity, and Subtree Complementarity) **.** _For every integer ℓ ∈{_ 0 _,_ 1 _, . . . , k}:_ 

_1._ **_(Sizes and post-order transitions):_** _Whenever Fℓ is instantiated with disjoint sets_ AmbReq _,_ AmbBlock _disjoint from V_ ( _Fℓ_ ) _, we have |V_ ( _Fℓ_ ) _|_ = 3 _·_ 2<sup>_ℓ_</sup> _−_ 2 _, and every s ∈ V_ ( _Fℓ_ ) _satisfies:_ 

Block( _s_ ) = Path _Fℓ_ ( _s, rℓ_ ) _⊔_ AmbBlock _,_ 1 _≤|_ Path _Fℓ_ ( _s, rℓ_ ) _| ≤_ 2 _ℓ_ + 1 _,_ Req( _s_ ) _∩_ Block( _s_ ) = _∅, |_ Req( _s_ ) _|, |B_ ( _s_ ) _| ≤|_ AmbReq _|_ + _ℓ_ + 1 _._ 

_Moreover, along_ PostOrder( _Fℓ_ ) = ( _u_ 1 _, . . . , uNℓ_ ) _, we have_ Req(first( _Fℓ_ )) = AmbReq _, B_ ( _uNℓ_ ) = _B_ ( _rℓ_ ) = AmbReq _⊔{rℓ}, and B_ ( _ut_ ) = Req( _ut_ +1) _for all_ 1 _≤ t ≤ Nℓ −_ 1 _. In particular, in Fk (_ AmbReq = AmbBlock = _∅), every t ∈{_ 1 _, . . . , N } satisfies |B_ ( _st_ ) _| ≤ k_ + 1 _,_ Req( _st_ ) _⊆ {s_ 1 _, . . . , st−_ 1 _}, and B_ ( _st_ ) _⊆{s_ 1 _, . . . , st}._ 

_2._ **_(Telescoping partition of unity on_** [0 _,_ 1]<sup>_Fk_</sup> **_):_** _For every w ∈_ [0 _,_ 1]<sup>_Fk_</sup> _, writing q_ := min _a∈_ AmbReq _wa ∈_ [0 _,_ 1] _and f_ := max _b∈_ AmbBlock _wb ∈_ [0 _,_ 1] _∪{−∞},_ 



<!-- Start of picture text -->
∑︂ Ls ( w ) = (︁ q − max {wrℓ, f } )︁+ .<br>s∈V  ( Fℓ )<br><!-- End of picture text -->

_At ℓ_ = _k (_ AmbReq = AmbBlock = _∅, so q_ = 1 _and f_ = _−∞),_<sup>∑︁</sup> _s∈Fk_<sup>_Ls_(</sup><sup>_w_) = 1</sup><sup>_−wr_</sup> _k_<sup>_forall_</sup> _w ∈_ [0 _,_ 1]<sup>_Fk_</sup> _._ 

_3._ **_(Ancestor complementarity):_** _For every vertex a ∈Fk and every w ∈_ [0 _,_ 1]<sup>_Fk_</sup> _,_ 



<!-- Start of picture text -->
0 ≤ Sa ( w ) ≤ 1  − wa and ∑︂ Sb ( w ) ≤ (2 k  + 1) ∑︂ Ls ( w ) .<br>b∈Fk s∈Fk<br><!-- End of picture text -->

_Proof._ Since Definition 3 preserves (children( _u_ ) _,_ Req( _u_ ) _,_ Block( _u_ )) across recursive calls, all vertex attributes agree with those in _Fk_ . 

**(1)** We induct on _ℓ ∈{_ 0 _, . . . , k}_ . For _ℓ_ = 0, _V_ ( _F_ 0) = _{r_ 0 _}_ has size 1 = 3 _·_ 2<sup>0</sup> _−_ 2, Path _F_ 0( _r_ 0 _, r_ 0) = _{r_ 0 _}_ of size 1, Block( _r_ 0) = _{r_ 0 _} ⊔_ AmbBlock, Req( _r_ 0) = AmbReq disjoint from Block( _r_ 0), and _B_ ( _r_ 0) = AmbReq _⊔{r_ 0 _}_ of size _|_ AmbReq _|_ + 1. 

For _ℓ ≥_ 1, _|V_ ( _Fℓ_ ) _|_ = 2(3 _·_ 2<sup>_ℓ−_1</sup> _−_ 2) + 2 = 3 _·_ 2<sup>_ℓ_</sup> _−_ 2. Checking each block of _V_ ( _Fℓ_ ) = _V_ ( _Fℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>))</sup><sup>_⊔{bℓ} ⊔V_(</sup><sup>_F_</sup> _ℓ_<sup>(</sup> _−_<sup>_R_</sup> 1<sup>))</sup><sup>_⊔{rℓ}_:</sup> 

- On _V_ ( _Fℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>))(AmbReq</sup><sup>_L_=AmbReq,AmbBlock</sup><sup>_L_=</sup><sup>_{bℓ, rℓ}⊔_AmbBlock),theinduction</sup> hypothesis gives Path _Fℓ_ ( _s, rℓ_ ) = Path _L_ ( _s, rℓ_<sup>(</sup> _−_<sup>_L_)</sup> 1<sup>)</sup><sup>_⊔{bℓ, rℓ}_ofsizeatmost(2</sup><sup>_ℓ−_1) + 2 = 2</sup><sup>_ℓ_+ 1,</sup> Block( _s_ ) = Path _Fℓ_ ( _s, rℓ_ ) _⊔_ AmbBlock disjoint from Req( _s_ ), and _|_ Req( _s_ ) _|, |B_ ( _s_ ) _| ≤|_ AmbReq _|_ + _ℓ_ . 

- At _s_ = _bℓ_ , Path _Fℓ_ ( _bℓ, rℓ_ ) = _{bℓ, rℓ}_ has size 2 _≤_ 2 _ℓ_ + 1, Req( _bℓ_ ) = AmbReq _⊔{rℓ_<sup>(</sup> _−_<sup>_L_)</sup> 1<sup>_}_isdisjoint</sup> from Block( _bℓ_ ) = _{bℓ, rℓ} ⊔_ AmbBlock, and _B_ ( _bℓ_ ) = AmbReq _⊔{bℓ}_ has size _|_ AmbReq _|_ + 1. 

6 

- On _V_ ( _Fℓ_<sup>(</sup> _−_<sup>_R_</sup> 1<sup>))(AmbReq</sup><sup>_R_=AmbReq</sup><sup>_⊔{bℓ}_,AmbBlock</sup><sup>_R_=</sup><sup>_{rℓ}⊔_AmbBlock),theinduc-</sup> tion hypothesis gives Path _Fℓ_ ( _s, rℓ_ ) = Path _R_ ( _s, rℓ_<sup>(</sup> _−_<sup>_R_)</sup> 1<sup>)</sup><sup>_⊔{rℓ}_ofsizeatmost2</sup><sup>_ℓ_,Block(</sup><sup>_s_)=</sup> Path _Fℓ_ ( _s, rℓ_ ) _⊔_ AmbBlock disjoint from Req( _s_ ), and _|_ Req( _s_ ) _|, |B_ ( _s_ ) _| ≤|_ AmbReq _R|_ + _ℓ_ = _|_ AmbReq _|_ + _ℓ_ + 1. 

- At _s_ = _rℓ_ , Path _Fℓ_ ( _rℓ, rℓ_ ) = _{rℓ}_ , Req( _rℓ_ ) = AmbReq _⊔{bℓ, rℓ_<sup>(</sup> _−_<sup>_R_)</sup> 1<sup>_}_hassize</sup><sup>_|_AmbReq</sup><sup>_|_+ 2</sup><sup>_≤_</sup> _|_ AmbReq _|_ + _ℓ_ +1 and is disjoint from Block( _rℓ_ ) = _{rℓ}⊔_ AmbBlock, and _B_ ( _rℓ_ ) = AmbReq _⊔{rℓ}_ has size _|_ AmbReq _|_ + 1. 

Along PostOrder( _Fℓ_ ), the induction hypothesis gives Req(first( _Fℓ_ )) = AmbReq _L_ = AmbReq and handles transitions inside _Fℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>)and</sup><sup>_F_</sup> _ℓ_<sup>(</sup> _−_<sup>_R_</sup> 1<sup>),whilethethreejunctiontransitionsmatchidentically:</sup> 



<!-- Start of picture text -->
B ( rℓ ( − L ) 1 ) = AmbReq  ⊔{r ℓ ( − L ) 1 } = Req( bℓ ) ,<br>B ( bℓ ) = AmbReq  ⊔{bℓ} = Req(first( Fℓ ( − R 1 ))) ,<br>B ( rℓ ( − R ) 1 ) = AmbReq  ⊔{bℓ, r ℓ ( − R ) 1 } = Req( rℓ ) .<br><!-- End of picture text -->

Setting _ℓ_ = _k_ gives Req( _s_ 1) = _∅_ , and induction on _t_ = 1 _, . . . , N_ immediately gives Req( _st_ ) _⊆ {s_ 1 _, . . . , st−_ 1 _}_ and _B_ ( _st_ ) _⊆{s_ 1 _, . . . , st}_ . 

**(2)** Notice first that for any real numbers _Q, A, F_ 0 _∈_ R, exhaustively checking _A ≤ F_ 0, _F_ 0 _< A < Q_ , and _A ≥ Q_ gives the elementary telescoping identity 



<!-- Start of picture text -->
(︁ Q − max {A, F 0 } )︁+ + (︁ min {Q, A} − F 0)︁+ = (︁ Q − F 0)︁+ .<br><!-- End of picture text -->

We induct on _ℓ ∈{_ 0 _, . . . , k}_ . For _ℓ_ = 0, _Lr_ 0( _w_ ) = ( _q −_ max _{wr_ 0 _, f }_ )+. For _ℓ ≥_ 1, let _fR_ := max _{wrℓ, f } ∈_ [0 _,_ 1], _fL_ := max _{wbℓ, fR} ∈_ [0 _,_ 1], and _qR_ := min _{q, wbℓ} ∈_ [0 _,_ 1]. Applying the induction hypothesis and the telescoping identity above to _Fℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>)</sup><sup>_⊔{bℓ}_(eliminating</sup><sup>_w_</sup> _rℓ_<sup>(</sup> _−_<sup>_L_)</sup> 1<sup>)andto</sup> _F_<sup>(</sup><sup>_R_)</sup> _ℓ−_ 1<sup>_⊔{rℓ}_(eliminating</sup><sup>_w_</sup> _rℓ_<sup>(</sup> _−_<sup>_R_)</sup> 1<sup>),andthensummingthetworesults(eliminating</sup><sup>_wbℓ_)yields</sup> 



<!-- Start of picture text -->
∑︂ Ls ( w ) = [︂(︁ q − max {wrℓ ( −L )1 , fL} )︁+ + (︁ min {q, wrℓ ( −L )1 } − fL )︁+]︂<br>s∈V  ( Fℓ )<br>+ [︂(︁ qR − max {wrℓ ( −R )1 , fR} )︁+ + (︁ min {qR, wrℓ ( −R )1 } − fR )︁+]︂<br>=<br>(︁ q − max {wbℓ, fR} )︁+ + (︁ min {q, wbℓ} − fR )︁+ = (︁ q − fR )︁+ .<br><!-- End of picture text -->

**(3)** Every vertex _a ∈Fk_ is introduced in Definition 3 either as a leaf root _r_ 0 ( _ℓ_ = 0, where Subtree( _r_ 0) = _{r_ 0 _}_ and _Sr_ 0( _w_ ) = _Lr_ 0( _w_ ) _≤_ 1 _− wr_ 0), as a bridge _bℓ_ ( _ℓ ≥_ 1, where Subtree( _bℓ_ ) = _V_ ( _Fℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>))</sup><sup>_⊔{bℓ}_hassum(</sup><sup>_q −fL_)+</sup><sup>_≤_1</sup><sup>_−wb_</sup> _ℓ_<sup>),orasaninternalroot</sup><sup>_rℓ_(</sup><sup>_ℓ≥_1,whereSubtree(</sup><sup>_rℓ_) =</sup> _V_ ( _Fℓ_ ) has sum ( _q − fR_ )+ _≤_ 1 _− wrℓ_ ). Hence 0 _≤ Sa_ ( _w_ ) _≤_ 1 _− wa_ for every _a ∈Fk_ . Finally, since _|_ Path( _s, rk_ ) _| ≤_ 2 _k_ + 1 by (1), interchanging sums gives<sup>∑︁</sup> _b∈Fk_<sup>_Sb_(</sup><sup>_w_) = ∑︁</sup> _s∈Fk_<sup>_|_Path(</sup><sup>_s, rk_)</sup><sup>_|Ls_(</sup><sup>_w_)</sup><sup>_≤_</sup> (2 _k_ + 1)<sup>∑︁</sup> _s∈Fk_<sup>_Ls_(</sup><sup>_w_).</sup> 

Next, we formalize two structural consequences of the tree decomposition: at most one vertex per contiguous region between nonzero coordinates of _w_ can have _Ls_ ( _w_ ) _>_ 0, and no vertex after _sq_ can activate if _wa_ = 0 on _{sq, . . . , sN }_ . 

**Lemma 2** (Lowest-Common-Ancestor Sparsity and Prefix Blocking) **.** 

7 

_1._ **_(Active node sparsity):_** _For every w ∈_ [0 _,_ 1]<sup>_Fk_</sup> _,_ 



<!-- Start of picture text -->
{︁ s ∈Fk :  Ls ( w )  >  0}︁⃓⃓ ≤ 1 + {︁ a ∈Fk \ {rk}  :  wa >  0}︁⃓⃓ .<br><!-- End of picture text -->

_2._ **_(Prefix blocking):_** _For every q ∈{_ 1 _, . . . , N −_ 1 _} and every vertex b ∈{sq_ +1 _, . . . , sN },_ 



<!-- Start of picture text -->
Req( b ) ∩ {︁ sq, . . . , sN }︁ = ∅.<br><!-- End of picture text -->

_Proof._ For any pair _u <_ post _v_ in _Fk_ , let _Fℓ_ ( _ℓ ≥_ 1) be the smallest recursive tree containing both _u_ and _v_ . Across _V_ ( _Fℓ_ ) = _V_ ( _Fℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>))</sup><sup>_∥{bℓ} ∥V_(</sup><sup>_F_</sup> _ℓ_<sup>(</sup> _−_<sup>_R_</sup> 1<sup>))</sup><sup>_∥{rℓ}_,minimalityexcludesboth(</sup><sup>_u, v_)</sup><sup>_∈V_(</sup><sup>_F_</sup> _ℓ_<sup>(</sup> _−_<sup>_L_</sup> 1<sup>))2</sup> and ( _u, v_ ) _∈ V_ ( _Fℓ_<sup>(</sup> _−_<sup>_R_</sup> 1<sup>))2,leavingthreeexhaustivecasesforaseparatorvertex</sup><sup>_u⋆_(</sup><sup>_u, v_)</sup><sup>_∈Fk \ {rk}_:</sup> 



<!-- Start of picture text -->
• if u ∈ V  ( Fℓ ( − L 1 ) ) and v =  bℓ , set u⋆ ( u, v ) :=  r ℓ ( − L ) 1 (Subtree( u⋆ ) =  V  ( F ℓ ( − L 1 ) ), u⋆ ∈ Req( bℓ ));<br>• if  u ∈ V  ( Fℓ ( − L 1 ) ) ⊔{bℓ}  and  v ∈ V  ( F ℓ ( − R 1 )) ⊔{rℓ} , set  u⋆ ( u, v ) :=  bℓ (Subtree( u⋆ ) =  V  ( F ℓ ( − L 1 ) ) ⊔{bℓ} ,<br>u ⋆ ∈ AmbReq R ⊆ Req( v ));<br><!-- End of picture text -->



<!-- Start of picture text -->
• if u ∈ V  ( Fℓ ( − R 1 )) and v =  rℓ , set u⋆ ( u, v ) :=  r ℓ ( − R ) 1 (Subtree( u⋆ ) =  V  ( F ℓ ( − R 1 )), u⋆ ∈ Req( rℓ )).<br><!-- End of picture text -->

In all three cases, Subtree( _u_<sup>_⋆_</sup> ( _u, v_ )) is a contiguous post-order interval containing _u_ and ending at _u_<sup>_⋆_</sup> ( _u, v_ ), and _u_<sup>_⋆_</sup> ( _u, v_ ) _∈_ Req( _v_ ) satisfies _u ≤_ post _u_<sup>_⋆_</sup> ( _u, v_ ) _<_ post _v_ . 

For (1), list _{s ∈Fk_ : _Ls_ ( _w_ ) _>_ 0 _}_ in post-order as _si_ 1 _<_ post _· · · <_ post _sip_ ( _p ≥_ 2). Each _aj_ := _u_<sup>_⋆_</sup> ( _sij−_ 1 _, sij_ ) _∈Fk \ {rk}_ (2 _≤ j ≤ p_ ) belongs to Req( _sij_ ), so _waj ≥ Lsij_ ( _w_ ) _>_ 0. Moreover, for 2 _≤ j < j_<sup>_′_</sup> _≤ p_ , Subtree( _aj_ ) ends at _aj <_ post _sij ≤_ post _sij′−_ 1, so _sij′−_ 1 _∈/_ Subtree( _aj_ ) whereas _sij′−_ 1 _∈_ Subtree( _aj′_ ). Hence _a_ 2 _, . . . , ap_ are _p −_ 1 distinct nonzero non-root coordinates of _w_ . 

For (2), since _sq <_ post _b_ for every _b ∈{sq_ +1 _, . . . , sN }_ , setting _ab_ := _u_<sup>_⋆_</sup> ( _sq, b_ ) gives _ab ∈_ Req( _b_ ) and _sq ≤_ post _ab_ , so _ab ∈_ Req( _b_ ) _∩{sq, . . . , sN }_ . 

Finally, we prove the key combinatorial property of the active stack _B_ ( _s_<sup>_′_</sup> ): for every vertex _s_<sup>_′_</sup> _∈Fk_ , the subtrees rooted at _B_ ( _s_<sup>_′_</sup> ) partition the post-order prefix _{u ∈Fk_ : _u ≤_ post _s_<sup>_′_</sup> _}_ , which immediately implies the upper-triangular path intersection matrix _|_ Path( _s, rk_ ) _∩B_ ( _s_<sup>_′_</sup> ) _|_ = I[ _s ≤_ post _s_<sup>_′_</sup> ]. 

**Lemma 3** (Disjoint Prefix Partition and Upper-Triangular Path Intersection) **.** _For every vertex s_<sup>_′_</sup> _∈Fk, the subtrees {_ Subtree( _b_ ) : _b ∈ B_ ( _s_<sup>_′_</sup> ) _} are pairwise disjoint and satisfy_ 



<!-- Start of picture text -->
=<br>{︁ u ∈Fk :  u ≤ post s ′ }︁ ⨆︂ Subtree( b ) .<br>b∈B ( s ′ )<br><!-- End of picture text -->

_Consequently, for every ordered pair of vertices_ ( _s, s_<sup>_′_</sup> ) _∈Fk × Fk,_ 



<!-- Start of picture text -->
= I .<br>Path( s, rk ) ∩ B ( s ′ ) ⃓ [︁ s ≤ post s ′  ]︁<br><!-- End of picture text -->

_Proof._ Write _B_ 0 := _∅_ and _Bt_ := _B_ ( _st_ ) for _t_ = 1 _, . . . , N_ . By Lemma 1(1), Req( _s_ 1) = _B_ 0 and Req( _st_ ) = _Bt−_ 1 for all 2 _≤ t ≤ N_ . Notice that every node _st ∈Fk_ is placed immediately after all subtrees of its children in PostOrder( _Fk_ ), so Subtree( _st_ ) = (︁⨆︁ _c∈_ children( _st_ )<sup>Subtree(</sup><sup>_c_)</sup> )︁ _⊔{st}_ . We verify by a short induction on _t_ = 1 _, . . . , N_ that _{s_ 1 _, . . . , st}_ =<sup>⨆︁</sup> _b∈Bt_<sup>Subtree(</sup><sup>_b_):</sup> 

• For _t_ = 1, _s_ 1 is a leaf (children( _s_ 1) = _∅_ ), _B_ 1 = _{s_ 1 _}_ , and Subtree( _s_ 1) = _{s_ 1 _}_ . 

8 

- Given _{s_ 1 _, . . . , st−_ 1 _}_ =<sup>⨆︁</sup> _b∈Bt−_ 1<sup>Subtree(</sup><sup>_b_)with</sup><sup>_Bt−_1=Req(</sup><sup>_st_)</sup><sup>_⊇_children(</sup><sup>_st_),removing</sup> children( _st_ ) from _Bt−_ 1 and adding _st_ replaces<sup>⨆︁</sup> _c∈_ children( _st_ )<sup>Subtree(</sup><sup>_c_)togetherwith</sup><sup>_{st}̸ ⊆_</sup> _{s_ 1 _, . . . , st−_ 1 _}_ by the single subtree Subtree( _st_ ), yielding the disjoint union _{s_ 1 _, . . . , st}_ = ⨆︁ _b∈Bt_<sup>Subtree(</sup><sup>_b_).</sup> 

Since _b ∈_ Path( _s, rk_ ) _⇐⇒ s ∈_ Subtree( _b_ ), the sets _{_ Subtree( _b_ ) : _b ∈ B_ ( _s_<sup>_′_</sup> ) _}_ being pairwise disjoint with union _{u ∈Fk_ : _u ≤_ post _s_<sup>_′_</sup> _}_ immediately gives _|_ Path( _s, rk_ ) _∩ B_ ( _s_<sup>_′_</sup> ) _|_ = _|{b ∈ B_ ( _s_<sup>_′_</sup> ) : _s ∈_ Subtree( _b_ ) _}|_ = I[ _s ≤_ post _s_<sup>_′_</sup> ]. 

## **4 Hard Game Construction and Analytical Properties** 

**Definition 4** (Hard Two-Player Game Instances _GV_ and _GV,d_ ) **.** For any integer _k ≥_ 2, define the fixed deterministic parameters: 



<!-- Start of picture text -->
1 α<br>N := 3  ·  2 k − 2 , α := δw :=<br>16( k  + 1) , 8(2 k  + 1) ,<br>τ 0 := δw α µ coh := τ  2 0 d 0 := 10 24 k 16 .<br>16 = 128(2 k  + 1) , 16 ,<br><!-- End of picture text -->

Given any tuple of unit vectors _V_ = ( _va_ ) _a∈Fk ∈_ (︁ _S_<sup>_d_0</sup><sup>_−_1)︁</sup><sup>_Fk_</sup> satisfying _|⟨va, vb⟩| ≤ µ_ coh for all distinct _a̸_ = _b ∈Fk_ : 

1. **Radially clamped ramp activations:** For every _z ∈_ R<sup>_d_0</sup> , let _z_ ˆ := Π _Bd_ 0 ( **0** _,_ 1)( _z_ ) = max _{_ 1 _<u>z,∥z∥</u>_ 2 _}_<sup>_∈Bd_0(</sup><sup>**0**</sup><sup>_,_1),defineinnerproducts</sup><sup>_ta_(</sup><sup>_z_ˆ):=</sup><sup>_⟨z, v_ˆ</sup><sup>_a⟩_(</sup><sup>_a∈Fk_),anddefine</sup><sup>_w_(</sup><sup>_z_ˆ)=</sup> 

( _wa_ (ˆ _z_ )) _a∈Fk ∈_ [0 _,_ 1]<sup>_Fk_</sup> by 



<!-- Start of picture text -->
.<br>wa (ˆ z ) := clip[0 , 1]<br>(︃ ⟨z ˆ , vδaw⟩ − τ 0 )︃<br><!-- End of picture text -->

2. **Post-order target self-map** _fV_ : R<sup>_d_0</sup> _→_ R<sup>_d_0</sup> **:** For every _z ∈_ R<sup>_d_0</sup> , define 



<!-- Start of picture text -->
fV ( z ) := α wrk (ˆ z )  vrk + α ∑︂ Ls (︁ w (ˆ z ))︁ ∑︂ vb.<br>s∈Fk b∈B ( s )<br><!-- End of picture text -->

3. **Active-space game** _GV_ **and unit-ball padded game** _GV,d_ **(** _R_ := 1 **):** Define active costs _c_<sup>act</sup> 1<sup>_, c_act</sup> 2 : R<sup>_d_0</sup> _×_ R<sup>_d_0</sup> _→_ [0 _,_ + _∞_ ) by 



<!-- Start of picture text -->
c act 1 ( u, v ) := 1 2 , c act 2 ( u, v ) := 1 2 ,<br>4 ∥u − v∥ 2 4⃦⃦ v − fV ( u )⃦⃦ 2<br><!-- End of picture text -->

forming _GV_ := (︁ _Bd_ 0( **0** _,_ 1) _, Bd_ 0( **0** _,_ 1) _, c_ 1<sup>act</sup><sup>_, c_act</sup> 2 )︁. For any ambient dimension _d ≥ d_ min := 2 _·_ 10<sup>24</sup> _·_ 2<sup>16</sup> , set _d_ 1 := _⌊d/_ 2 _⌋_ , _d_ 2 := _⌈d/_ 2 _⌉_ , _k_ ( _d_ ) := ⌊︂(︁ 10 _<u>d</u>_ <u>1</u><sup>24</sup> )︁1 _/_ 16<sup>⌋︂</sup> _≥_ 2, and _d_ 0 := 10<sup>24</sup> _k_ ( _d_ )<sup>16</sup> _≤ d_ 1 _≤ d_ 2. On _X_ 1 := _Bd_ 1( **0** _,_ 1) and _X_ 2 := _Bd_ 2( **0** _,_ 1), decomposing _x_ = ( _x_ act _, x_ pad) _∈_ R<sup>_d_0</sup> _×_ R<sup>_d_1</sup><sup>_−d_0</sup> and _y_ = ( _y_ act _, y_ pad) _∈_ R<sup>_d_0</sup> _×_ R<sup>_d_2</sup><sup>_−d_0</sup> , define 



<!-- Start of picture text -->
c 1( x, y ) := c act 1 ( x act , y act) + 1 2 , c 2( x, y ) := c act 2 ( x act , y act) + 1 2 ,<br>4 ∥x pad ∥ 2 4 ∥y pad ∥ 2<br><!-- End of picture text -->

defining the padded two-player convex game _GV,d_ := ( _X_ 1 _, X_ 2 _, c_ 1 _, c_ 2). 

9 

We next establish standard Rademacher tail bounds, pairwise incoherence, and an elementary Cauchy–Schwarz active-sparsity bound showing that at most _O_ ( _τ_ 0<sup>_−_2) =</sup><sup>_O_(</sup><sup>_k_4)directionscanexceed</sup> threshold _τ_ 0 at any point of _Bd_ 0( **0** _,_ 1). 

**Lemma 4** (Rademacher Concentration, Pairwise Incoherence, and Active Coordinate Sparsity) **.** _Let k ≥_ 2 _be any integer._ 



<!-- Start of picture text -->
1. (Unit-ball sub-Gaussian tail): For every deterministic vector u ∈ Bd 0( 0 ,  1) , uniform<br>Rademacher unit vector v ∼ Unif(︁ {±d − 0 1 / 2 } d 0)︁ , and threshold τ >  0 ,<br>Pr ≤ 2 exp − d 0  τ  2 , and in particular Pr < 2 − 30 k .<br>v [︂⃓⃓ ⟨u, v⟩ ⃓⃓ > τ ]︂ (︃ 2 )︃ v [︂⃓⃓ ⟨u, v⟩ ⃓⃓ > τ 2 0 ]︂<br><!-- End of picture text -->

_2._ **_(Pairwise incoherence):_** _For independent uniform Rademacher unit vectors V_ = ( _va_ ) _a∈Fk ∼_ Unif(︁ _{±d_<sup>_−_</sup> 0<sup>1</sup><sup>_/_2</sup> _}_<sup>_d_0</sup><sup>_×Fk_)︁</sup> _, with probability at least_ 1 _−_ 2<sup>_−_8</sup><sup>_k_</sup> _, |⟨va, vb⟩| ≤ µ_ coh =<sup>_τ_</sup> 160<sup>2</sup><sup>_holdssimulta-_</sup> _neously for all distinct a̸_ = _b ∈Fk._ 

_3._ **_(Active coordinate sparsity):_** _For any µ_ coh _-incoherent unit vector tuple V_ = ( _va_ ) _a∈Fk and every z_ ˆ _∈ Bd_ 0( **0** _,_ 1) _,_ 



<!-- Start of picture text -->
16 2<br>A (ˆ z ) := {︁ a ∈Fk :  |ta (ˆ z ) | > τ 0}︁⃓⃓ < 15  τ 2 , so 1 +⃓⃓ A (ˆ z ) < τ 2 < 10 10 k 6 .<br>0 0<br><!-- End of picture text -->

= _Proof._ **(1)** Write _v_ = _d_<sup>_−_</sup> 0<sup>1</sup><sup>_/_2</sup> ( _σ_ 1 _, . . . , σd_ 0) with i.i.d. uniform signs _σj ∼_ Unif _{−_ 1 _,_ +1 _}_ . Since<sup>_<u>eη</u>_</sup><sup><u>+</u></sup> 2<sup>_<u>e−η</u>_</sup> _<u>η</u>_<sup>2</sup><sup>_m_</sup> ∑︁ _∞m_ =0 (2 _m_ )!<sup>_≤_exp(</sup><sup>_η_2</sup><sup>_/_2)forevery</sup><sup>_η∈_R,setting</sup><sup>_θ_:=</sup><sup>_d_0</sup><sup>_τ>_0andusing</sup><sup>_∥u∥_2</sup><sup>_≤_1yields</sup> 



<!-- Start of picture text -->
d 0<br>2<br>E v [︁ exp( θ⟨u, v⟩ )]︁ = ∏︂ E σj [︃exp(︃ √ θudj 0 σj )︃]︃ ≤ exp(︃ θ 22 ∥du 0 ∥ 2 )︃ ≤ exp(︃ d 02 τ  2 )︃ .<br>j =1<br><!-- End of picture text -->

Applying Markov’s inequality to _±u_ and union-bounding gives Pr _v_ [ _|⟨u, v⟩| > τ_ ] _≤_ 2 exp( _−d_ 0 _τ_<sup>2</sup> _/_ 2). <u>1 10</u><sup>24</sup> _<u>k</u>_<sup>16</sup> Since _k ≥_ 2 implies _τ_ 0<sup>= 2048(</sup><sup>_k_+ 1)(2</sup><sup>_k_+ 1)</sup><sup>_≤_7680</sup><sup>_k_2,setting</sup><sup>_τ_=</sup><sup>_<u>τ</u>_</sup> 2<sup><u>0</u>yields</sup><sup>_d_</sup><sup><u>0(</u></sup><sup>_τ_</sup><sup><u>0</u></sup> 2<sup>_<u>/</u>_2)2</sup> _≥_ 8(7680 _k_<sup>2</sup> )<sup>2</sup><sup>_>_</sup> 2 _·_ 10<sup>15</sup> _k_<sup>12</sup> _>_ 30 _k_ + 1, giving 2 exp( _−d_ 0 _τ_ 0<sup>2</sup><sup>_/_8)</sup><sup>_<_2</sup><sup>_−_30</sup><sup>_k_.</sup> 

<u>0</u> **(2)** For each unordered pair _{a, b} ⊂Fk_ , conditioning on _va_ and applying (1) at _τ_ = _µ_ coh =<sup>_τ_</sup> 16<sup>2bounds</sup> Pr[ _|⟨va, vb⟩| > µ_ coh] _≤_ 2 exp( _−d_ 0 _τ_ 0<sup>4</sup><sup>_/_512)</sup><sup>_<_2 exp(</sup><sup>_−_100</sup><sup>_k_) since</sup><sup>_d_</sup> 512<sup>0</sup><sup>_τ_</sup> <u>0</u><sup>4</sup><sup>_≥_</sup> 512(768010<sup>24</sup> _<u>k</u>_<sup>16</sup> _k_<sup>2</sup> )<sup>4</sup><sup>_>_5</sup><sup>_·_105</sup><sup>_k_8</sup><sup>_>_100</sup><sup>_k_.</sup> Union-bounding over all (︁ _N_ 2 )︁ _<_ 5 _·_ 2<sup>2</sup><sup>_k_</sup> pairs yields failure probability _<_ 10 _·_ 2<sup>2</sup><sup>_k_</sup> _·_ 2<sup>_−_100</sup><sup>_k_</sup> _<_ 2<sup>_−_8</sup><sup>_k_</sup> . **(3)** Let _A_ := _A_ ( _z_ ˆ) and _m_ := _|A|_ . If _m ≥_ 1, write _ξa_ := _⟨z, v_ ˆ _a⟩_ ( _a ∈ A_ ), so<sup>∑︁</sup> _a∈A_<sup>_ξ_</sup> _a_<sup>2</sup><sup>_> mτ_</sup> 0<sup>2</sup><sup>_>_0.By</sup> Cauchy–Schwarz ( _∥z_ ˆ _∥_ 2 _≤_ 1) and 2 _|ξaξb| ≤ ξa_<sup>2+</sup><sup>_ξ_</sup> _b_<sup>2,</sup> 



<!-- Start of picture text -->
ξa 2 = z, ˆ ∑︂ ξava ≤ ∑︂ ξa 2 +  µ coh ∑︂ ξa 2 + 2 ξ b 2 ≤ (︁1 +  m µ coh)︁ ∑︂ ξa 2 .<br>(︄∑︂ a∈A )︄2 ⟨︄ a∈A ⟩︄2 a∈A a,b∈A a∈A<br>a̸ = b<br>Dividing by ∑︁ a∈A ξ a 2 > 0 gives mτ  2 0 < 1 + mτ 160  2 , i.e., m < 1516 τ 0 2 and 1 +  m < τ 20 2 ≤ 2(7680 k 2)2 <<br>10 10 k 6 .<br><!-- End of picture text -->

10 

Combining active sparsity with piecewise-affine telescoping along segments shows that every game instance _GV,d_ satisfies all convex game and oracle regularity requirements with Lipschitz modulus _L <_ _~~√~~ d_ . 

**Lemma 5** (Regularity, Strong Convexity, Lipschitz Modulus, and Separation Oracle) **.** _For every d ≥ d_ min _and every µ_ coh _-incoherent unit vector tuple V_ = ( _va_ ) _a∈Fk :_ 

_1. Radial clamping z_ ˆ = Π _Bd_ 0 ( **0** _,_ 1)( _z_ ) _is_ 1 _-Lipschitz on_ R<sup>_d_0</sup> _(∥z_ ˆ _− z_ ˆ<sup>_′_</sup> _∥_ 2 _≤∥z − z_<sup>_′_</sup> _∥_ 2 _) with z_ ˆ = _z on Bd_ 0( **0** _,_ 1) _, and ∥fV_ ( _z_ ) _∥_ 2 _≤_ 16<sup><u>1</u></sup><sup>_forallz∈_R</sup><sup>_d_0</sup><sup>_._</sup> 

_2. On X_ 1 = _Bd_ 1( **0** _,_ 1) _and X_ 2 = _Bd_ 2( **0** _,_ 1) _, the costs c_ 1 _, c_ 2 : _X_ 1 _× X_ 2 _→_ [0 _,_ 1] _satisfy_ 0 _≤ ci_ ( _x, y_ ) _≤_ 1 _, have own partial gradients ∇xc_ 1( _x, y_ ) =<sup><u>1</u></sup> 2<sup>(</sup><sup>_x_act</sup><sup>_−y_act</sup><sup>_, x_pad)</sup><sup>_and∇yc_2(</sup><sup>_x, y_)=</sup> <u>12</u><sup>(</sup><sup>_y_act</sup><sup>_−fV_(</sup><sup>_x_act)</sup><sup>_, y_pad)</sup><sup>_withconstantownHessians∇_</sup> _x_<sup>2</sup><sup>_c_1=</sup><sup><u>1</u></sup> 2<sup>_Id_1</sup><sup>_≻_</sup><sup>**0**</sup><sup>_and∇_2</sup> _y_<sup>_c_2=</sup> 2<sup><u>1</u></sup><sup>_Id_2</sup><sup>_≻_</sup><sup>**0**</sup><sup>_,_</sup> 

_and are Euclidean L-Lipschitz with L_ := 10<sup>12</sup> _k_<sup>8</sup> = _d_<sup>1</sup> 0<sup>_/_2</sup> _< d_<sup>1</sup><sup>_/_2</sup> _._ 

_3. Each Xi_ = _Bdi_ ( **0** _,_ 1) _admits a deterministic strong separation oracle_ SEP _Xi independent of V using at most_ 6 _di −_ 1 _scalar operations over {_ + _, −, ×, /, <,_ max _}._ 

_Proof._ **(1)** Since Π _Bd_ 0 ( **0** _,_ 1) is the Euclidean metric projection onto the closed convex set _Bd_ 0( **0** _,_ 1), standard obtuse-angle variational inequalities give _∥z_ ˆ _− z_ ˆ<sup>_′_</sup> _∥_ 2 _≤∥z − z_<sup>_′_</sup> _∥_ 2 for all _z, z_<sup>_′_</sup> _∈_ R<sup>_d_0</sup> . By Lemma 1(1)–(2), _|B_ ( _s_ ) _| ≤ k_ + 1 and<sup>∑︁</sup> _s∈Fk_<sup>_Ls_(</sup><sup>_w_(ˆ</sup><sup>_z_)) = 1</sup><sup>_−wr_</sup> _k_<sup>(ˆ</sup><sup>_z_),so</sup> 



<!-- Start of picture text -->
1<br>fV ( z )⃦⃦ 2 ≤ α wrk (ˆ z ) +  α ( k  + 1)(︁1  − wrk (ˆ z ))︁ ≤ α ( k  + 1) = 16 .<br><!-- End of picture text -->

**(2)** For ( _x, y_ ) _∈ Bd_ 1( **0** _,_ 1) _× Bd_ 2( **0** _,_ 1), expanding Euclidean squares and using _∥fV_ ( _x_ act) _∥_ 2 _≤_ 16<sup><u>1</u>gives</sup> 0 _≤ c_ 1( _x, y_ ) _≤_ 4<sup><u>1</u>(1 + 2 + 1) = 1and0</sup><sup>_≤c_2(</sup><sup>_x, y_)</sup><sup>_≤_</sup> 4<sup><u>1</u>(1 +</sup><sup><u>1</u></sup> 8<sup>+</sup> 2561<sup>)</sup><sup>_<_1,withconstantownHessians</sup> <u>12</u><sup>_Idi_.</sup> To bound Lip( _fV_ ), let _x, x_<sup>_′_</sup> _∈_ R<sup>_d_0</sup> and let _z_ ˆ( _t_ ) := (1 _− t_ ) _x_ ˆ + _tx_ ˆ<sup>_′_</sup> _∈ Bd_ 0( **0** _,_ 1) ( _t ∈_ [0 _,_ 1]). Since each ramp _t ↦→ wa_ ( _z_ ˆ( _t_ )) is piecewise affine with slope magnitude at most _δ_ <u>1</u> _w_<sup>_∥x_ˆ</sup><sup>_′ −x_ˆ</sup><sup>_∥_2,thereexistsa</sup> finite partition 0 = _t_ 0 _< t_ 1 _< · · · < tr_ = 1 such that on every subinterval [ _tj−_ 1 _, tj_ ], every function _gs_ ( _t_ ) := _Ls_ ( _w_ ( _z_ ˆ( _t_ ))) _≥_ 0 ( _s ∈Fk_ ) and _hrk_ ( _t_ ) := _wrk_ ( _z_ ˆ( _t_ )) is affine. Let _t_<sup>_⋆_</sup> _j_<sup>:=</sup><sup>_tj−_1</sup> 2<sup>+</sup><sup>_tj_</sup> _∈_ ( _tj−_ 1 _, tj_ ) be the midpoint of each subinterval. Whenever _gs_ ( _t_<sup>_⋆_</sup> _j_<sup>) = 0,nonnegativityandaffinityon[</sup><sup>_tj−_1</sup><sup>_, tj_]</sup> imply _gs ≡_ 0 on [ _tj−_ 1 _, tj_ ], so _gs_<sup>_′_(</sup><sup>_t⋆_</sup> _j_<sup>) = 0.Whenever</sup><sup>_gs_(</sup><sup>_t⋆_</sup> _j_<sup>)</sup><sup>_>_0,wehave</sup><sup>_|g_</sup> _s_<sup>_′_(</sup><sup>_t⋆_</sup> _j_<sup>)</sup><sup>_| ≤_</sup> _δ_ <u>2</u> _w_<sup>_∥x_ˆ</sup><sup>_′ −x_ˆ</sup><sup>_∥_2,and</sup> by Lemma 2(1) and Lemma 4(3), at most 1 + _|A_ ( _z_ ˆ( _t_<sup>_⋆_</sup> _j_<sup>))</sup><sup>_| <_1010</sup><sup>_k_6indices</sup><sup>_s ∈Fk_satisfy</sup><sup>_gs_(</sup><sup>_t⋆_</sup> _j_<sup>)</sup><sup>_>_0.</sup> Summing _fV_ ( _x_ ˆ<sup>_′_</sup> ) _− fV_ ( _x_ ˆ) =<sup>∑︁</sup><sup>_r_</sup> _j_ =1<sup>(</sup><sup>_tj−tj−_1)</sup> [︁ _αh_<sup>_′_</sup> _rk_<sup>(</sup><sup>_t⋆_</sup> _j_<sup>)</sup><sup>_vr_</sup> _k_<sup>+</sup><sup>_α_∑︁</sup> _s∈Fk_<sup>_g_</sup> _s_<sup>_′_(</sup><sup>_t⋆_</sup> _j_<sup>) ∑︁</sup> _b∈B_ ( _s_ )<sup>_vb_</sup> ]︁ and using _∥x_ ˆ<sup>_′_</sup> _− x_ ˆ _∥_ 2 _≤∥x_<sup>_′_</sup> _− x∥_ 2 gives 



<!-- Start of picture text -->
fV ( x )  − fV ( x ′ )⃦⃦ 2 ≤ (︃ δαw +  α ( k  + 1)(︁10 10 k 6)︁ δ 2 w )︃ ∥x − x ′ ∥ 2 < (︁8  ·  10 11 k 8)︁ ∥x − x ′ ∥ 2 .<br><!-- End of picture text -->

Using _|_<sup><u>1</u></sup> 4<sup>_∥u∥_</sup> 2<sup>2</sup><sup>_−_</sup><sup><u>1</u></sup> 4<sup>_∥v∥_</sup> 2<sup>2</sup><sup>_|≤∥u −v∥_2for</sup><sup>_u, v∈Bd_</sup> 0<sup>(</sup><sup>**0**</sup><sup>_,_2),both</sup><sup>_c_1and</sup><sup>_c_2areEuclidean</sup><sup>_L_-Lipschitz</sup> with _L_ := 10<sup>12</sup> _k_<sup>8</sup> = _d_<sup>1</sup> 0<sup>_/_2</sup> _< d_<sup>1</sup><sup>_/_2</sup> . **(3)** Testing _∥z∥_<sup>2</sup> 2<sup>_≤_1 takes 2</sup><sup>_di_scalar operations; if</sup><sup>_∥z∥_2</sup> 2<sup>_>_1, computing</sup><sup>_m_:= max1</sup><sup>_≤j≤d_</sup> _i_<sup>max</sup><sup>_{zj,_0</sup><sup>_−_</sup> <u>2</u> _zj}_ = _∥z∥∞ >_ 0 and returning _h_ ( _z_ ) := _z/m_ ( _∥h_ ( _z_ ) _∥∞_ = 1, max _y∈Bdi_ ( **0** _,_ 1) _⟨h_ ( _z_ ) _, y⟩≤ ∥_<sup>_<u>∥</u>_</sup> _z_<sup>_z_</sup> _∥_<sup>_<u>∥</u>_</sup> _∞_<sup>2</sup><sup>_<_</sup> _∥_<sup>_<u>∥</u>_</sup> _z_<sup>_z_</sup> _∥_<sup>_<u>∥</u>_</sup> _∞_<sup>2=</sup> _⟨h_ ( _z_ ) _, z⟩_ ) uses 4 _di −_ 1 additional scalar operations (6 _di −_ 1 total). 

Before analyzing arbitrary correlated distributions, we verify that pure iteration from _x_<sup>(0)</sup> = **0** traces all _N_ = 3 _·_ 2<sup>_k_</sup> _−_ 2 vertices of _Fk_ in post-order before terminating at the unique pure Nash equilibrium ( _αvrk , αvrk_ ). 

11 

**Lemma 6** (Exact _N_ -Step Post-Order Trajectory and Terminal Pure Nash Equilibrium) **.** _For any µ_ coh _-incoherent tuple V, starting from x_<sup>(0)</sup> := **0** _∈_ R<sup>_d_0</sup> _, the iterates x_<sup>(</sup><sup>_t_)</sup> := _fV_ ( _x_<sup>(</sup><sup>_t−_1)</sup> ) _satisfy:_ 

_1. For every t ∈{_ 0 _, . . . , N −_ 1 _}, x_<sup>(</sup><sup>_t_)</sup> = _α_<sup>∑︁</sup> _b∈_ Req( _st_ +1)<sup>_vb∈Bd_</sup> 0<sup>(</sup><sup>**0**</sup><sup>_,_</sup> 16<sup><u>1</u>)</sup><sup>_,withLst_+1(</sup><sup>_w_(</sup><sup>_x_(</sup><sup>_t_)))=1</sup> _and Ls_ ( _w_ ( _x_<sup>(</sup><sup>_t_)</sup> )) = 0 _for all s̸_ = _st_ +1 _;_ 

_2. At step N , x_<sup>(</sup><sup>_N_)</sup> = _αvrk satisfies fV_ ( _x_<sup>(</sup><sup>_N_)</sup> ) = _x_<sup>(</sup><sup>_N_)</sup> _, so_ (( _x_<sup>(</sup><sup>_N_)</sup> _,_ **0** ) _,_ ( _x_<sup>(</sup><sup>_N_)</sup> _,_ **0** )) _is an exact pure Nash equilibrium of GV,d with zero cost for both players._ 

_Proof._ Set _Bt_ := Req( _st_ +1) (0 _≤ t ≤ N −_ 1) and _BN_ := _{rk}_ . By Lemma 1(1), _B_ 0 = _∅_ , _B_ ( _st_ +1) = _Bt_ +1 ( _t ≤ N −_ 2), _B_ ( _sN_ ) = _BN_ , and _|Bt| ≤ k_ + 1, so _∥x_<sup>(</sup><sup>_t_)</sup> _∥_ 2 _≤ α_ ( _k_ + 1) = 16<sup><u>1</u>ateverystep.Since</sup> _α − kαµ_ coh _>_<sup><u>3</u></sup> 4<sup>_α>τ_0+</sup><sup>_δw_and(</sup><sup>_k_+ 1)</sup><sup>_αµ_coh</sup><sup>_<τ_0,atstep</sup><sup>_t_wehave</sup><sup>_wa_(</sup><sup>_x_(</sup><sup>_t_))=I[</sup><sup>_a∈Bt_]for</sup> all _a ∈Fk_ . When _t < N_ , disjointness Req( _st_ +1) _∩_ Block( _st_ +1) = _∅_ and _rk ∈_ Block( _st_ +1) yield _wrk_ ( _x_<sup>(</sup><sup>_t_)</sup> ) = 0 and _Lst_ +1( _w_ ( _x_<sup>(</sup><sup>_t_)</sup> )) = 1, so Lemma 1(2) forces _Ls_ ( _w_ ( _x_<sup>(</sup><sup>_t_)</sup> )) = 0 for all _s̸_ = _st_ +1 and _x_<sup>(</sup><sup>_t_+1)</sup> = _α_<sup>∑︁</sup> _b∈Bt_ +1<sup>_vb_.At</sup><sup>_t_=</sup><sup>_N_,</sup><sup>_wr_</sup> _k_<sup>(</sup><sup>_x_(</sup><sup>_N_)) = 1gives</sup><sup>_fV_(</sup><sup>_x_(</sup><sup>_N_)) =</sup><sup>_αvr_</sup> _k_<sup>=</sup><sup>_x_(</sup><sup>_N_).</sup> 

## **5 Hilbert-Space Adjoint Contraction and Non-Conservative Drift** 

We now show that any correlated distribution _µ ∈_ ∆fin( _X_ 1 _×X_ 2) with swap gap at most _ϵ_ projects to a distribution _µ_ proj on active coordinates whose two-step conditional expectation operator _A_ = _PP_<sup>_⋆_</sup> _<u>ϵ</u>_ <u>.</u> satisfies _∥X_ act _− AfV_ ( _X_ act) _∥L_ 2( _µ_ 1 _,_ proj) _≤_ 4<sup>_~~√~~_</sup> 

**Lemma 7** (Active Projection Monotonicity and Hilbert-Space Adjoint Contraction) **.** _Let µ ∈_ ∆fin( _X_ 1 _× X_ 2) _have ϵ_ := max _{_ SwapGap1( _µ_ ) _,_ SwapGap2( _µ_ ) _}, and let µ_ proj _∈_ ∆fin(︁ _Bd_ 0( **0** _,_ 1)<sup>2)︁</sup> _denote the active-coordinate pushforward of_ ( _X_ act _, Y_ act) _under_ ( _X, Y_ ) _∼ µ, with marginals µ_ 1 _,_ proj _, µ_ 2 _,_ proj _._ 

_1._ **_(Swap-gap monotonicity):_** _In GV_ = ( _Bd_ 0( **0** _,_ 1) _, Bd_ 0( **0** _,_ 1) _, c_ 1<sup>act</sup><sup>_, c_</sup> 2<sup>act)</sup><sup>_,eachplayeri ∈{_1</sup><sup>_,_2</sup><sup>_}_</sup> _satisfies_ SwapGap _i_ ( _µ_ proj) _≤_ SwapGap _i_ ( _µ_ ) _≤ ϵ._ 

_2._ **_(Two-step_** _L_<sup>2</sup> **_residual bound):_** _Define total maps P_ : _L_<sup>2</sup> ( _µ_ 2 _,_ proj; R<sup>_d_0</sup> ) _→ L_<sup>2</sup> ( _µ_ 1 _,_ proj; R<sup>_d_0</sup> ) _and P_<sup>_⋆_</sup> : _L_<sup>2</sup> ( _µ_ 1 _,_ proj; R<sup>_d_0</sup> ) _→ L_<sup>2</sup> ( _µ_ 2 _,_ proj; R<sup>_d_0</sup> ) _by_ ( _Ph_ )( _u_ ) := E _µ_ proj[ _h_ ( _Y_ act) _| X_ act = _u_ ] _for u ∈_ supp( _µ_ 1 _,_ proj) _(and_ **0** _otherwise) and_ ( _P_<sup>_⋆_</sup> _g_ )( _v_ ) := E _µ_ proj[ _g_ ( _X_ act) _| Y_ act = _v_ ] _for v ∈_ supp( _µ_ 2 _,_ proj) _(and_ **0** _otherwise). Setting A_ := _PP_<sup>_⋆_</sup> _,_ 



<!-- Start of picture text -->
ϵ.<br>X act  − AfV ( X act)⃦⃦ L 2( µ 1 , proj;R d 0 ) ≤ 4 √<br><!-- End of picture text -->

_3._ **_(Self-adjoint two-step symmetrization):_** _Drawing_ ( _X_ act _, Y_ act) _∼ µ_ proj _and X_ act<sup>_′∼µ_proj(</sup><sup>_· |_</sup> _Y_ act) _conditionally independently given Y_ act _, for any F, H_ : _Bd_ 0( **0** _,_ 1) _→_ R<sup>_d_0</sup> _,_ 



<!-- Start of picture text -->
F ( X act) , A H ( X act)<br>⟨︂ ⟩︂<br>L 2 ( µ 1 , proj)<br>= 1 2 E X act ←Y act →X act ′ [︂⟨︁ F ( X act) , H ( X act ′ ) ⟩︁ + ⟨︁ F ( X act ′ ) , H ( X act) ⟩︁ ]︂ .<br><!-- End of picture text -->

_Proof._ **(1)** Any active deviation _ϕ_<sup>act</sup> _i_ : _Bd_ 0( **0** _,_ 1) _→ Bd_ 0( **0** _,_ 1) lifts to a unit-ball-feasible deviation _ϕi_ ( _z_ act _, z_ pad) := ( _ϕi_<sup>act</sup> ( _z_ act) _,_ **0** ) _∈ Bdi_ ( **0** _,_ 1) on _Xi_ . Since<sup><u>1</u></sup> 4<sup>_∥X_pad</sup><sup>_∥_</sup> 2<sup>2</sup><sup>_≥_0and</sup><sup><u>1</u></sup> 4<sup>_∥Y_pad</sup><sup>_∥_</sup> 2<sup>2</sup><sup>_≥_0,zeroingout</sup> the padding coordinates only decreases player _i_ ’s cost further, so SwapGap _i_ ( _µ_ proj) _≤_ SwapGap _i_ ( _µ_ ) _≤ ϵ_ . 

**(2)** Write ( _U, V_ ) := ( _X_ act _, Y_ act). By convexity of _Bd_ 0( **0** _,_ 1) and Lemma 5(1), both _ϕ_ 1<sup>act(</sup><sup>_u_):=</sup> ( _PV_ )( _u_ ) and _ϕ_<sup>act</sup> 2<sup>(</sup><sup>_v_) := (</sup><sup>_P ⋆fV_(</sup><sup>_U_))(</sup><sup>_v_)map</sup><sup>_Bd_</sup> 0<sup>(</sup><sup>**0**</sup><sup>_,_1)into</sup><sup>_Bd_</sup> 0<sup>(</sup><sup>**0**</sup><sup>_,_1).Byconditionalorthogonality</sup> 

12 

E[ _⟨U − PV_ ( _U_ ) _, PV_ ( _U_ ) _− V ⟩_ ] = 0 and E[ _⟨V − P_<sup>_⋆_</sup> _fV_ ( _U_ )( _V_ ) _, P_<sup>_⋆_</sup> _fV_ ( _U_ )( _V_ ) _− fV_ ( _U_ ) _⟩_ ] = 0, testing _ϕ_<sup>act</sup> 1 and _ϕ_<sup>act</sup> 2 gives<sup><u>1</u></sup> 4<sup>_∥U−PV ∥_2</sup> _L_<sup>2</sup> ( _µ_ 1 _,_ proj)<sup>_≤ϵ_and</sup> 4<sup><u>1</u></sup><sup>_∥V−P ⋆fV_(</sup><sup>_U_)</sup><sup>_∥_2</sup> _L_<sup>2</sup> ( _µ_ 2 _,_ proj)<sup>_≤ϵ_.Since</sup><sup>_∥P∥L_2</sup><sup>_→L_2</sup><sup>_≤_1</sup> by conditional Jensen’s inequality, the triangle inequality gives _∥U − PP_<sup>_⋆_</sup> _fV_ ( _U_ ) _∥L_ 2( _µ_ 1 _,_ proj) _≤∥U − PV ∥L_ 2 + _∥P_ ( _V − P_<sup>_⋆_</sup> _fV_ ( _U_ )) _∥L_ 2 _≤_ 4<sup>_~~√~~_</sup> _<u>ϵ</u>_ <u>.</u> 

**(3)** Conditional independence of _U_ and _U_<sup>_′_</sup> := _X_ act<sup>_′_given</sup><sup>_V_makes(</sup><sup>_U, U′_)=</sup><sup>_d_(</sup><sup>_U′, U_)symmetricwith</sup> E[ _⟨F_ ( _U_ ) _, H_ ( _U_<sup>_′_</sup> ) _⟩_ ] = E _V_ [ _⟨_ ( _P_<sup>_⋆_</sup> _F_ )( _V_ ) _,_ ( _P_<sup>_⋆_</sup> _H_ )( _V_ ) _⟩_ ] = _⟨F_ ( _U_ ) _, PP_<sup>_⋆_</sup> _H_ ( _U_ ) _⟩L_ 2( _µ_ 1 _,_ proj). 

We now contract _AfV_ ( _X_ act) _− X_ act against the non-conservative test vector field _G_ ( _x_ ) = ∑︁ _s∈Fk_<sup>_Ls_(</sup><sup>_w_(</sup><sup>_x_))</sup><sup>_us_,showingthatanyjointprofileplacingnegligiblemasson</sup><sup>_{|⟨x_act</sup><sup>_, vr_</sup> _k_<sup>_⟩|>τ_0</sup><sup>_}_</sup> must suffer swap gap strictly greater than _d_<sup><u>1</u>.</sup> 

**Lemma 8** (Non-Conservative Drift and Swap-Gap Lower Bound) **.** _Let d ≥ d_ min _(k_ = _k_ ( _d_ ) _≥_ 2 _), let V be µ_ coh _-incoherent, and let µ ∈_ ∆fin( _X_ 1 _× X_ 2) _satisfy_ 



<!-- Start of picture text -->
µ 1 , proj x ∈ Bd 0( 0 ,  1) :  |⟨x, vrk ⟩| > τ 0 ≤ 2 − 10 k .<br>(︂{︁ }︁ )︂<br><!-- End of picture text -->

_Then_ 



<!-- Start of picture text -->
α 2<br>max {︁SwapGap1( µ ) , SwapGap2( µ )}︁ ≥<br>512(2 k  + 1) > d 1 .<br><!-- End of picture text -->

_Proof._ Let _ϵ_ := max _{_ SwapGap1( _µ_ ) _,_ SwapGap2( _µ_ ) _}_ , write ( _U, V_ ) := ( _X_ act _, Y_ act) _∼ µ_ proj, and define for each _s ∈Fk_ the path sum _us_ :=<sup>∑︁</sup> _a∈_ Path( _s,rk_ )<sup>_va_andthetestfield</sup><sup>_G_:</sup><sup>_Bd_</sup> 0<sup>(</sup><sup>**0**</sup><sup>_,_1)</sup><sup>_→_R</sup><sup>_d_0by</sup> 



<!-- Start of picture text -->
G ( x ) := ∑︂ Ls (︁ w ( x ))︁ us = ∑︂ Sa (︁ w ( x ))︁ va.<br>s∈Fk a∈Fk<br><!-- End of picture text -->

Since _|_ Path( _s, rk_ ) _| ≤_ 2 _k_ +1 and 2 _k µ_ coh _<_ 1, every _s ∈Fk_ satisfies _∥us∥_<sup>2</sup> 2<sup>_≤|_Path(</sup><sup>_s, rk_)</sup><sup>_|_(1+2</sup><sup>_k µ_coh)</sup><sup>_<_</sup> 2(2 _k_ + 1), so Lemma 1(2) gives _∥G_ ( _x_ ) _∥_ 2 _≤_ ~~√~~ 2(2 _k_ + 1) everywhere on _Bd_ 0( **0** _,_ 1). Applying Cauchy– Schwarz and Lemma 7(2)–(3), 



<!-- Start of picture text -->
4 √ 2(2 k  + 1) √ ϵ ≥ ⟨ G ( U ) , AfV ( U )  − U ⟩︂<br>L 2 ( µ 1 , proj)<br>= 1 2 E U ←V →U ′ [︂⟨︁ G ( U ) , fV ( U ′ )⟩︁ + ⟨︁ G ( U ′ ) , fV ( U )⟩︁ ]︂ − E µ 1 , proj[︂⟨︁ G ( U ) , U ⟩︁ ]︂ .<br><!-- End of picture text -->

Let _E_ 0 := _{x ∈ Bd_ 0( **0** _,_ 1) : _|⟨x, vrk ⟩| ≤ τ_ 0 _}_ denote the pre-terminal slab where the root coordinate _vrk_ has not yet activated ( _wrk_ ( _x_ ) = 0). We bound both terms deterministically across _E_ 0: 

1. **Pointwise upper bound on** _⟨G_ ( _x_ ) _, x⟩_ **for** _x ∈ E_ 0 **:** For _a_ = _rk_ , _Srk_ ( _w_ ( _x_ )) _≤_ 1 gives _Srk_ ( _w_ ( _x_ )) _⟨x, vrk ⟩≤ τ_ 0. For any _a ∈Fk \ {rk}_ , whenever _Sa_ ( _w_ ( _x_ )) _>_ 0, ancestor complementarity (Lemma 1(3)) gives 1 _− wa_ ( _x_ ) _≥ Sa_ ( _w_ ( _x_ )) _>_ 0, so _wa_ ( _x_ ) _<_ 1 and therefore _⟨x, va⟩ < τ_ 0 + _δw_ . Since<sup>∑︁</sup> _a∈Fk_<sup>_Sa_(</sup><sup>_w_(</sup><sup>_x_))</sup><sup>_≤_2</sup><sup>_k_+ 1,every</sup><sup>_x ∈E_0satisfies</sup> 



<!-- Start of picture text -->
=<br>⟨︁ G ( x ) , x ⟩︁ ∑︂ Sa ( w ( x )) ⟨x, va⟩≤ τ 0 + (2 k  + 1)( τ 0 +  δw )<br>a∈Fk<br>1 3<br>= α <<br>(︃ 128(2 k  + 1) + 128 17 )︃ 16 α.<br><!-- End of picture text -->

13 

2. **Pointwise lower bound on**<sup><u>1</u></sup> 2 (︁ _⟨G_ ( _x_ ) _, fV_ ( _x_<sup>_′_</sup> ) _⟩_ + _⟨G_ ( _x_<sup>_′_</sup> ) _, fV_ ( _x_ ) _⟩_ )︁ **for** ( _x, x_<sup>_′_</sup> ) _∈ E_ 0 _×E_ 0 **:** For any _x, x_<sup>_′_</sup> _∈ E_ 0, _wrk_ ( _x_ ) = _wrk_ ( _x_<sup>_′_</sup> ) = 0 and<sup>∑︁</sup> _s∈Fk_<sup>_Ls_(</sup><sup>_w_(</sup><sup>_x_)) = ∑︁</sup> _s_<sup>_′_</sup> _∈Fk_<sup>_Ls′_(</sup><sup>_w_(</sup><sup>_x′_)) = 1.ByLemma3,</sup> _|_ Path( _s, rk_ ) _∩B_ ( _s_<sup>_′_</sup> ) _|_ = I[ _s ≤_ post _s_<sup>_′_</sup> ], and off-diagonal inner products across at most (2 _k_ +1)( _k_ +1) pairs have magnitude at most (2 _k_ + 1)( _k_ + 1) _µ_ coh _<_ 64<sup><u>1</u>.SinceI[</sup><sup>_s ≤_post</sup><sup>_s′_] + I[</sup><sup>_s′≤_post</sup><sup>_s_]</sup><sup>_≥_1</sup> holds for every pair ( _s, s_<sup>_′_</sup> ) _∈Fk_<sup>2,symmetrizingandsummingover(</sup><sup>_s, s′_)</sup><sup>_∈F_</sup> _k_<sup>2yields</sup> 



<!-- Start of picture text -->
1<br>G ( x ) , fV ( x ′ )⟩︁ + ⟨︁ G ( x ′ ) , fV ( x ) ≥ α<br>2 (︂⟨︁ ⟩︁ )︂ 2 − α (2 k  + 1)( k  + 1) µ coh > 31 64 α<br>(giving a pointwise symmetrized drift 1 2 ( ⟨G ( x ) , fV ( x′ )  − x⟩ +  ⟨G ( x′ ) , fV ( x )  − x′⟩ )  > 19 64 α > 32 9 α<br>across all ( x, x ′ )  ∈ E 0  × E 0).<br><!-- End of picture text -->

Outside _E_ 0 _× E_ 0 (which occurs with probability at most 2 _µ_ 1 _,_ proj( _E_ 0<sup>_c_)</sup><sup>_≤_2</sup><sup>_·_2</sup><sup>_−_10</sup><sup>_k_),Cauchy–</sup> Schwarz and _<u>∥fV</u> ∥_ 2 _≤_ 16<sup><u>1</u>bound</sup><sup>_|⟨G_(</sup><sup>_x_)</sup><sup>_, x⟩| ≤_</sup> ~~√~~ 2(2 _k_ + 1) and<sup><u>1</u></sup> 2<sup>_|⟨G_(</sup><sup>_x_)</sup><sup>_, fV_(</sup><sup>_x′_)</sup><sup>_⟩_+</sup><sup>_⟨G_(</sup><sup>_x′_)</sup><sup>_, fV_(</sup><sup>_x_)</sup><sup>_⟩| ≤_</sup> 161 ~~√~~ 2(2 _k_ + 1). Hence 



<!-- Start of picture text -->
4 √ 2(2 k  + 1) √ ϵ ≥ 31 (︁1  − 2  ·  2 − 10 k )︁ − 3 2(2 k  + 1) > α<br>64 α 16 α − 9 8 ·  2 − 10 k √ 4 ,<br>α 2 1 1<br>so ϵ ≥ 512(2 k +1) = 131 072( k +1) 2 (2 k +1) > 3 · 10 24 ( k +1) 16 > d 1 .<br><!-- End of picture text -->

## **6 Oracle Simulation and Proof of Main Theorem** 

Finally, we show that each query in model **(M1)** reveals at most one additional post-order vector _vsq_ along _Fk_ . By enforcing a<sup>_<u>τ</u>_</sup> 2<sup><u>0</u>inner-productmarginagainstallunrevealeddirections</sup><sup>_{vsq, . . . , vsN}_,</sup> the true map _fV_ and the _q_ -step prefix truncation agree identically on an entire open ball of radius _<u>τ</u>_ 20<sup>aroundthe</sup><sup>_q_-thquerypoint—soevenanoraclereturningarbitraryhigher-orderlocalderivatives</sup> with respect to both players’ coordinates learns zero information about _vrk_ = _vsN_ during the first _Q ≤ N −_ 1 queries. **Lemma 9** (Prefix-Only Oracle Simulation) **.** _Let d ≥ d_ min _(k_ = _k_ ( _d_ ) _≥_ 2 _) and draw V ∼ π_ := Unif(︁ _{±d_<sup>_−_</sup> 0<sup>1</sup><sup>_/_2</sup> _}_<sup>_d_0</sup><sup>_×Fk_)︁</sup> _. For any deterministic algorithm A in model_ **_(M1)_** _making at most Q ≤ N −_ 1 = 3 _·_ 2<sup>_k_</sup> _−_ 3 _first-order queries_ ( _x_<sup>(</sup> q<sup>_q_)</sup><sup>_, y_</sup> q<sup>(</sup><sup>_q_))</sup><sup>_Q_</sup> _q_ =1<sup>_(plus any separation queries_SEP</sup><sup>_X_</sup> _i_<sup>_) and outputting_</sup> _µ_ =<sup>∑︁</sup><sup>_M_</sup> _j_ =1<sup>_pjδ_</sup> ( _x_<sup>(</sup><sup>_j_)</sup> _,y_<sup>(</sup><sup>_j_)</sup> )<sup>_∈_∆fin(</sup><sup>_X_1</sup><sup>_× X_2)</sup><sup>_,withprobabilityatleast_1</sup><sup>_−_2</sup><sup>_−_4</sup><sup>_k:_</sup> 

_1. V is µ_ coh _-incoherent (|⟨va, vb⟩| ≤ µ_ coh _for all a̸_ = _b ∈Fk);_ 

- 2<sup>_holds for every a ∈{sq, . . . , sN}, so_</sup> 

- _2. At every query q ∈{_ 1 _, . . . , Q},_ ⃓⃓ _⟨_ Π _Bd_ 0 ( **0** _,_ 1)( _x_<sup>(</sup> q<sup>_q_</sup> _,_ act<sup>))</sup><sup>_, va⟩_⃓⃓</sup><sup>_≤_</sup><sup>_<u>τ</u>_</sup><sup><u>0</u></sup> _fV_ ( _z_ ) = _α_<sup>∑︁</sup> _s∈{s_ 1 _,...,sq}_<sup>_Ls_(</sup><sup>_w_(</sup><sup>_q_)(</sup><sup>_z_ˆ)) ∑︁</sup> _b∈B_ ( _s_ )<sup>_vbholdsontheopenballBd_</sup> 0(︁Π _Bd_ 0 ( **0** _,_ 1)( _x_ q<sup>(</sup><sup>_q_</sup> _,_ act<sup>))</sup><sup>_,_</sup><sup>_<u>τ</u>_</sup> 2<sup><u>0</u></sup> )︁ _;_ 

- _3. The output active marginal satisfies µ_ 1 _,_ proj(︁ _{x ∈ Bd_ 0( **0** _,_ 1) : _|⟨x, vrk ⟩| > τ_ 0 _}_ )︁ _≤_ 2<sup>_−_10</sup><sup>_k_</sup> _._ 

_Proof._ Define a prefix-simulated run of _A_ inductively across steps _q_ = 1 _, . . . , Q_ : 

- Every separation query SEP _Xi_ ( _z_ ) depends only on _z_ and _di_ (Lemma 5(3)), independent of _V_ . 

- Before step _q_ (1 _≤ q ≤ Q_ ), the simulated answers to queries 1 _, . . . , q −_ 1 depend solely on ( _vs_ 1 _, . . . , vsq−_ 1) (the empty tuple for _q_ = 1). Consequently, the _q_ -th simulated query ( _x_ ˜<sup>(</sup> q<sup>_q_)</sup><sup>_,_˜</sup><sup>_y_</sup> q<sup>(</sup><sup>_q_))—andhenceitsclampedactivecomponent</sup><sup>_u_ˆ(</sup> sim<sup>_q_):= Π</sup><sup>_B_</sup> _d_ 0<sup>(</sup><sup>**0**</sup><sup>_,_1)(</sup><sup>_x_˜</sup> q<sup>(</sup><sup>_q_</sup> _,_ act<sup>))</sup><sup>_∈Bd_</sup> 0<sup>(</sup><sup>**0**</sup><sup>_,_1)—is</sup> 

   - a deterministic function of ( _vs_ 1 _, . . . , vsq−_ 1) alone, independent of ( _vsq , . . . , vsN_ ). 

14 

- To answer query _q_ , set _wa_<sup>(</sup><sup>_q_)(</sup><sup>_z_ˆ):=</sup><sup>_w_</sup> _a_<sup>(</sup><sup>_z_ˆ)for</sup><sup>_a∈{s_</sup> 1<sup>_, . . . , s_</sup> _q_<sup>_}_and</sup><sup>_w_</sup> _a_<sup>(</sup><sup>_q_)(</sup><sup>_z_ˆ):=0for</sup><sup>_a∈_</sup> _{sq_ +1 _, . . . , sN }_ , and evaluate costs and gradients using the truncated map 



<!-- Start of picture text -->
fV ( q )( z ) := α ∑︂ Ls (︁ w ( q ) (ˆ z ))︁ ∑︂ vb.<br>s∈{s 1 ,...,sq} b∈B ( s )<br><!-- End of picture text -->

Since _B_ ( _s_ ) _⊆{s_ 1 _, . . . , sq}_ for every _s ∈{s_ 1 _, . . . , sq}_ by Lemma 1(1), the _q_ -th simulated answer depends solely on ( _vs_ 1 _, . . . , vsq_ ), maintaining the induction invariant. 

Let _E_ sim :=<sup>⋂︁</sup><sup>_Q_</sup> _q_ =1 ⋂︁ _a∈{sq,...,sN }_ {︁ _|⟨u_ ˆ<sup>(</sup> sim<sup>_q_)</sup><sup>_, va⟩| ≤_</sup><sup>_<u>τ</u>_</sup> 2<sup><u>0</u></sup> }︁. By Lemma 4(1) conditional on ( _vs_ 1 _, . . . , vsq−_ 1) and a union bound over at most _QN < N_<sup>2</sup> _<_ 9 _·_ 2<sup>2</sup><sup>_k_</sup> pairs ( _q, a_ ), Pr[ _¬E_ sim] _<_ 9 _·_ 2<sup>2</sup><sup>_k_</sup> _·_ 2<sup>_−_30</sup><sup>_k_</sup> . On _E_ sim, for every _z_ with _∥z_ ˆ _− u_ ˆ<sup>(</sup> sim<sup>_q_)</sup><sup>_∥_2</sup><sup>_<_</sup><sup>_<u>τ</u>_</sup> 2<sup><u>0</u>and every</sup><sup>_a ∈{sq, . . . , sN}_(which includes</sup><sup>_rk_=</sup><sup>_sN_),</sup><sup>_|⟨z, v_ˆ</sup><sup>_a⟩| < τ_0,</sup> so _wa_ ( _z_ ˆ) = 0 = _wa_<sup>(</sup><sup>_q_)(</sup><sup>_z_ˆ);moreover,byprefixblocking(Lemma2(2)),every</sup><sup>_b ∈{s_</sup> _q_ +1<sup>_, . . . , s_</sup> _N_<sup>_}_hasan</sup> element in Req( _b_ ) _∩{sq, . . . , sN }_ with zero ramp weight, forcing _Lb_ ( _w_ ( _z_ ˆ)) = 0. Hence _fV_ ( _z_ ) = _fV_<sup>(</sup><sup>_q_)(</sup><sup>_z_)</sup> on an open neighborhood of _x_ ˜<sup>(</sup> q<sup>_q_</sup> _,_ act<sup>),ensuringthatthetrueandsimulatedrunsproduceidentical</sup> queries and identical output distributions _µ_ = _µ_<sup>sim</sup> =<sup>∑︁</sup><sup>_M_</sup> _j_ =1<sup>_p_</sup> _j_<sup>sim</sup> _δ_ ( _x_ (sim _j_ )<sup>_,y_</sup> sim<sup>(</sup><sup>_j_))acrossallsteps.</sup> 

Finally, because _Q ≤ N −_ 1, the simulated output _µ_<sup>sim</sup> depends only on ( _vs_ 1 _, . . . , vsN −_ 1) and is independent of _vrk_ = _vsN_ . Conditioning on ( _vs_ 1 _, . . . , vsN −_ 1), Lemma 4(1) gives for each atom _x_<sup>(</sup><sup>_j_)</sup> sim _,_ act<sup>_∈Bd_</sup> 0<sup>(</sup><sup>**0**</sup><sup>_,_1),</sup> 



<!-- Start of picture text -->
M<br>E vrk [︂ µ sim 1 , proj(︁ {|⟨x, vrk ⟩| > τ 0 } )︁ ]︂ = ∑︂ p sim j v Pr rk [︂⃓⃓ ⟨x ( sim j ) , act , vr k ⟩ ⃓⃓ > τ 0 ]︂ < 2 − 30 k .<br>j =1<br><!-- End of picture text -->

By Markov’s inequality, Pr [︁ _µ_<sup>sim</sup> 1 _,_ proj<sup>(</sup><sup>_{|⟨x, vr_</sup> _k_<sup>_⟩| > τ_0</sup><sup>_}_)</sup><sup>_>_2</sup><sup>_−_10</sup><sup>_k_]︁</sup> _<_ 2<sup>_−_20</sup><sup>_k_</sup> . Union-bounding with _E_ sim and Lemma 4(2) bounds the total failure probability by 2<sup>_−_8</sup><sup>_k_</sup> + 9 _·_ 2<sup>2</sup><sup>_k_</sup> _·_ 2<sup>_−_30</sup><sup>_k_</sup> + 2<sup>_−_20</sup><sup>_k_</sup> _<_ 2<sup>_−_4</sup><sup>_k_</sup> . 

**Theorem 2** (Unconditional Superpolynomial Black-Box Oracle Lower Bound) **.** _In the black-box oracle model_ **_(M1)_** _, computing an ϵ-approximate normal-form correlated equilibrium of two-player convex games at inverse-linear precision ϵ_ = _d_<sup><u>1</u></sup><sup>_admitsnoFPTAS.Specifically,foreveryinteger_</sup> _d ≥ d_ min := 2 _·_ 10<sup>24</sup> _·_ 2<sup>16</sup> _with d_ 1 = _⌊d/_ 2 _⌋, d_ 2 = _⌈d/_ 2 _⌉, and k_ = _k_ ( _d_ ) := ⌊︂(︁ 10 _<u>d</u>_ <u>1</u><sup>24</sup> )︁1 _/_ 16<sup>⌋︂</sup> _≥_ 2 _:_ 

_1. Every instance GV,d_ = ( _X_ 1 _, X_ 2 _, c_ 1 _, c_ 2) _with µ_ coh _-incoherent unit vectors V is a valid two-player convex game on exact unit balls Xi_ = _Bdi_ ( **0** _,_ 1) _(R_ = 1 _), with cost range_ [0 _,_ 1] _, strict_<sup><u>1</u></sup> 2<sup>_-strong_</sup> _convexity in own strategy (∇_<sup>2</sup> _xi_<sup>_ci_=</sup> 2<sup><u>1</u></sup><sup>_Idi),EuclideanLipschitzconstantL_= 1012</sup><sup>_k_8=</sup><sup>_d_</sup> 0<sup>1</sup><sup>_/_2</sup> _< d_<sup>1</sup><sup>_/_2</sup> _, and deterministic strong separation oracle_ SEP _Xi independent of V._ 

_2. At precision ϵ_ := _d_<sup><u>1</u></sup><sup>_,foreveryrandomizedalgorithmRmakingatmost_</sup> 



<!-- Start of picture text -->
ln 2<br>Q 0 ≤ 3  ·  2 k ( d ) − 3 and in particular Q 0 ≤ 2 k ( d ) − 1 > 1<br>(︃ 4 exp (︃ (3  ·  10 24 ) 1 / 16 d 1 / 16 )︃)︃<br><!-- End of picture text -->

_first-order game queries, regardless of internal computation time or output support size M_ = _|_ supp( _µ_ ) _| ∈_ N _, there exists a deterministic valid instance GV ⋆,d on which R fails to output an ϵ-CE with probability at least_<sup><u>7</u></sup> 8<sup>_>_</sup><sup><u>1</u></sup> 3<sup>_._</sup> 

_Proof._ Let _Ik,d ⊆{±d_ 0<sup>_−_1</sup><sup>_/_2</sup> _}_<sup>_d_0</sup><sup>_×Fk_</sup> be the nonempty family of _µ_ coh-incoherent Rademacher tuples (Pr _π_ [ _V ∈Ik,d_ ] _≥_ 1 _−_ 2<sup>_−_8</sup><sup>_k_</sup> by Lemma 4(2)), each satisfying (1) by Lemma 5. For any randomized 

15 

algorithm _R_ making at most _Q_ 0 _≤_ 3 _·_ 2<sup>_k_</sup> _−_ 3 = _N −_ 1 queries, Yao’s Minimax Principle (External Result 1) on Unif( _Ik,d_ ) combined with Lemma 9 and Lemma 8 bounds the worst-case success probability of _R_ by 



<!-- Start of picture text -->
2 − 4 k<br>inf µ is an ϵ -CE of GV,d ≤<br>V∈Ik,d Pr R [︂ ]︂ 1  − 2 − 8 k < 8 1 ,<br><!-- End of picture text -->

so _R_ fails with probability at least<sup><u>7</u></sup> 8<sup>onatleastonedeterministicinstance</sup><sup>_GV⋆,d_(</sup><sup>_V⋆∈Ik,d_).</sup> 

- **6.1 Reconciling Our Lower Bound with Known Positive Results** 

   1. **Constant-** _ϵ_ **PTAS via** `TreeSwap` **[7, 3]:** For any fixed constant _ϵ ∈_ (0 _,_ 1), running noswap-regret dynamics via `TreeSwap` from ( **0** _,_ **0** ) uses exp( _O_<sup>˜</sup> (1 _/ϵ_ )) = _Oϵ_ (1) oracle calls. In our construction, Lemma 8 yields swap gap Ω( _α_<sup>2</sup> _/k_ ) = Θ( _k_<sup>_−_3</sup> ) prior to reaching _rk_ ; whenever _d_ grows past Θ( _ϵ_<sup>_−_16</sup><sup>_/_3</sup> ), our step scale _α_ = 16( _k_ <u>1+1)</u><sup>dropsbelow</sup><sup>_ϵ_1</sup><sup>_/_3,allowingconstant-precision</sup> _ϵ_ -CE profiles supported on early vertices of _Fk_ . At inverse-linear precision _ϵ_ = _d_<sup><u>1</u>,bycontrast,</sup> 512(2 _<u>α</u>_<sup>2</sup> _k_ +1)<sup>_>_</sup> _d_<sup><u>1</u>holdsfor</sup><sup>_everyd ≥d_min,forcingevery</sup> _d_<sup><u>1</u>-CEtodiscover</sup><sup>_vrk_after</sup><sup>_>_3</sup><sup>_·_2</sup><sup>_k_(</sup><sup>_d_)</sup><sup>_−_3</sup> queries. 

   2. **Polynomial-Time Algorithms for Coarse CE, Linear CE, and** Φ **-Equilibria [5, 4, 1]:** Along the _M_ -step pure trajectory _µ_ ¯ _M_ := _M_ <u>1</u> ∑︁ _Mt_ =0 _−_ 1<sup>_δ_</sup> (( _x_<sup>(</sup><sup>_t_)</sup> _,_ **0** ) _,_ ( _x_<sup>(</sup><sup>_t_+1)</sup> _,_ **0** ))<sup>,everysmoothscalar</sup> <u>1</u> = 

   potential Φ : _Bd_ 0( **0** _,_ 1) _→_ [ _−_ 1 _,_ 1] telescopes across steps as _M_ ∑︁ _Mt_ =0 _−_ 1 (︁Φ( _x_<sup>(</sup><sup>_t_+1)</sup> ) _−_ Φ( _x_<sup>(</sup><sup>_t_)</sup> ))︁ Φ( _x_<sup>(</sup><sup>_M_)</sup> <u>)</u> _−_ Φ( _x_<sup>(0)</sup> <u>) 2</u> _M ≤ M_<sup>,vanishingin</sup><sup>_M_=</sup><sup>_O_(1</sup><sup>_/ϵ_)steps.Atthesametime,becauseconsecutive</sup> 

   iterates differ by step length Θ( _α_ ) = Θ( _d_<sup>_−_1</sup><sup>_/_16</sup> ), the full normal-form swap gap of _µ_ ¯ _M_ remains SwapGap1( _µ_ ¯ _M_ ) = 4 _M_ <u>1</u> ∑︁ _Mt_ =0 _−_ 1<sup>_∥x_(</sup><sup>_t_)</sup><sup>_−x_(</sup><sup>_t_+1)</sup><sup>_∥_</sup> 2<sup>2=Θ(</sup><sup>_α_2)</sup><sup>_≫_</sup> _d_ <u>1</u><sup>forall</sup><sup>_M<N_.</sup> While lowdimensional Φ-regret minimizers and Ellipsoid-Against-Hope algorithms find coarse, linear, and polynomial-dimensional Φ-equilibria of _GV,d_ in poly( _d,_ 1 _/ϵ_ ) queries [4, 1], no polynomialquery algorithm can suppress regret against the full _N_ -state non-conservative deviation field _G_ ( _x_ ) =<sup>∑︁</sup> _s∈Fk_<sup>_Ls_(</sup><sup>_w_(</sup><sup>_x_))</sup><sup>_us_.</sup> 

## **References** 

- [1] I. Anagnostides, C. Daskalakis, G. Farina, N. Golowich, T. Sandholm, and B. H. Zhang. On the complexity of correlated equilibria beyond normal-form games. _Preprint_ , arXiv:2605.17665, 2026. 

- [2] J. P. Contreras and R. Cominetti. Optimal error bounds for nonexpansive fixed-point iterations in normed spaces. _Mathematical Programming_ , 199:343–374, 2023. 

- [3] Y. Dagan, C. Daskalakis, M. Fishelson, and N. Golowich. From external to swap regret 2.0: An efficient reduction for large action spaces. In _Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024)_ , pages 1216–1222, 2024. 

- [4] C. Daskalakis, G. Farina, M. Fishelson, C. Pipis, and J. Schneider. Efficient learning and computation of linear correlated equilibrium in general convex games. In _Proceedings of the 57th Annual ACM Symposium on Theory of Computing (STOC 2025)_ , pages 542–553, 2025. 

- [5] G. J. Gordon, A. Greenwald, and C. Marks. No-regret learning in convex games. In _Proceedings of the 25th International Conference on Machine Learning (ICML 2008)_ , pages 360–367, 2008. 

16 

- [6] F. Lieder. On the convergence rate of the Halpern-iteration. _Optimization Letters_ , 15(2):405–418, 2021. 

- [7] B. Peng and A. Rubinstein. Fast swap regret minimization and applications to approximate correlated equilibria. In _Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024)_ , pages 1223–1230, 2024. 

- [8] A. C.-C. Yao. Probabilistic computations: Toward a unified measure of complexity. In _Proceedings of the 18th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1977)_ , pages 222–227, 1977. 

17 

