# Breaking the Square-Root Barrier for the Log-Rank Conjecture<sup>∗</sup> 

#### **Abstract** 

We prove that every Boolean matrix _M_ of real rank _r ≥_ 2 has deterministic communication complexity at most _O_ ( _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_</sup> ), where _ε_ = 5 _×_ 10<sup>_−_6</sup> , and that every Boolean matrix of real rank _r ≥_ 1 contains a monochromatic combinatorial rectangle of density at least 2<sup>_−O_(</sup><sup>_r_1</sup><sup>_/_2</sup><sup>_−ε_)</sup> . This gives a polynomial improvement in the exponent over the _O_ (<sup>_~~√~~_</sup> _<u>r</u>_ log _r_ ) bound of Lovett (2016) and the _O_ (<sup>_~~√~~_</sup> _<u>r</u>_ <u>)</u> bound of Sudakov and Tomon (2023) toward the Log-Rank Conjecture of Lovász and Saks (1988). 

Previous upper bounds rely on the _γ_ 2 factorization norm or matrix discrepancy, which apply to arbitrary real matrices with entries in [0 _,_ 1] and cannot improve upon<sup>_~~√~~_</sup> _<u>r</u>_ <u>.</u> Assuming _M_ contains no large monochromatic rectangle, we construct a product measure under which the associated _{−_ 1 _,_ +1 _}_ sign matrix _S_ has non-negligible bias while remaining stable against product perturbations of small Kullback–Leibler divergence. At non-zero bias, the pointwise identity _S_ ( _x, y_ )<sup>2</sup> = 1 expresses the singular vectors of _S_ linearly as quadratic forms in third-moment singular tensors. We use this quadratic relation to extract bulk singular subspaces whose quadratic slices carry non-trivial Frobenius mass, and rule out such slices using a degree-2 Gaussian tilt and hypercontractivity. 

## **1 Introduction** 

### **1.1 Background and Main Result** 

Let _X_ and _Y_ be finite nonempty sets, and let _M ∈{_ 0 _,_ 1 _}_<sup>_X×Y_</sup> be a Boolean matrix of real rank _r_ = rankR( _M_ ). In Yao’s two-party deterministic communication model [19], Alice holds _x ∈ X_ , Bob holds _y ∈ Y_ , and they wish to evaluate _M_ ( _x, y_ ) by exchanging as few bits as possible; a deterministic protocol is a rooted binary tree in which each internal node queries a _{_ 0 _,_ 1 _}_ -valued function of _x_ or of _y_ (branching into 0- and 1-subtrees) and each leaf is labeled by a real output value (with depth 0 at a leaf and 1 + max of the child depths at an internal node), and it computes _M_ if the leaf reached on ( _x, y_ ) outputs _M_ ( _x, y_ ) for all ( _x, y_ ) _∈ X × Y_ . The _deterministic communication complexity D_<sup>cc</sup> ( _M_ ) is the minimum depth of a deterministic protocol computing _M_ . At the level of partitions, a _combinatorial rectangle_ is a product set _A × B ⊆ X × Y_ , and it is _M -monochromatic_ if there exists _c ∈_ R such that _M_ ( _x, y_ ) = _c_ for all ( _x, y_ ) _∈ A × B_ (in particular, empty rectangles are monochromatic). Letting _χ_ ( _M_ ) denote the minimum _k_ such that _X × Y_ is partitioned into _k_ pairwise disjoint _M_ -monochromatic combinatorial rectangles, a depth- _d_ protocol computing _M_ partitions _X × Y_ into at most 2<sup>_d_</sup> monochromatic leaf rectangles, while each 1-monochromatic rectangle contributes at most 1 to rankR( _M_ ). Thus every nonzero Boolean matrix _M_ satisfies 

log2 rankR( _M_ ) _≤_ log2 _χ_ ( _M_ ) _≤ D_<sup>cc</sup> ( _M_ ) _≤_ rankR( _M_ ) + 1 _._ 

> ∗This paper was entirely obtained by Cogentic [4], an agentic framework for mathematical discovery, using Gemini 4 as the base model. There was no human interaction other than the initial prompt for Cogentic to generate a full proof. The Cogentic harness was built by Yang Cai, Vineet Gupta, Yanchen Jiang, Christopher Liaw, Aranyak Mehta, Grigoris Velegkas, and Di Wang. 

1 

Lovász and Saks [10] conjectured in 1988 that this exponential gap does not occur: the _LogRank Conjecture_ asserts that _D_<sup>cc</sup> ( _M_ ) _≤_ (log2 rankR( _M_ ))<sup>_O_(1)</sup> for every Boolean matrix _M_ with rankR( _M_ ) _≥_ 2. On the lower-bound side, Göös, Pitassi, and Watson [6] constructed Boolean matrices satisfying _D_<sup>cc</sup> ( _M_ ) = Ω<sup>˜︁</sup> ((log2 rankR( _M_ ))<sup>2</sup> ), improving an earlier Ω((log2 rankR( _M_ ))<sup>log3 6</sup> ) separation of Kushilevitz (see [13]). 

On the upper-bound side, Nisan and Wigderson [13] showed that bounding _D_<sup>cc</sup> ( _M_ ) reduces to finding a single large monochromatic rectangle: if every Boolean matrix of real rank 1 _≤ r_<sup>_′_</sup> _≤ r_ contains a monochromatic rectangle of uniform density at least 2<sup>_−f_(</sup><sup>_r′_)</sup> for a nondecreasing function _f_ , then every Boolean matrix _M_ of rank _r ≥_ 2 satisfies 



<!-- Start of picture text -->
⌊ log2  r⌋<br>log2  χ ( M ) ≤ D cc ( M ) ≤ O (︂(log2  r ) 2 + ∑︂ f (︁ r/ 2 k )︁ )︂ . (1.1)<br>k =0<br><!-- End of picture text -->

Gavinsky and Lovett [5] later established that polylogarithmic upper bounds on randomized communication complexity or monochromatic cover number would likewise imply the conjecture. Direct rank-induction arguments gave linear and slightly sublinear bounds, notably _D_<sup>cc</sup> ( _M_ ) = _O_ ( _r_ ) with _χ_ ( _M_ ) _≤ O_ (2<sup>0</sup><sup>_._805</sup><sup>_r_</sup> ) by Kotlov [8] and _D_<sup>cc</sup> ( _M_ ) = _O_ ( _r/_ log _r_ ) via additive combinatorics by Ben-Sasson, Lovett, and Zewi [2]. In 2014, building on _O_ (<sup>_~~√~~_</sup> _<u>r</u>_ log _r_ ) bounds for XOR functions [18] (subsequently refined to _O_ (<sup>_~~√~~_</sup> _<u>r</u>_ <u>)</u> in [17, 12]), Lovett <u>[11]</u> proved that every rank- _r_ Boolean matrix contains a monochromatic rectangle of density 2<sup>_−O_(</sup><sup>_~~√~~_</sup> _<u>r</u>_ log _r_ ) and hence satisfies _D_ cc( _M_ ) _≤ O_ (<sup>_~~√~~_</sup> _<u>r</u>_ log _r_ ). Recently, Sudakov and Tomon [16] removed the logarithmic factor using matrix discrepancy, obtaining monochromatic rectangle density 2<sup>_−O_(</sup><sup>_~~√~~_</sup> _<u>r</u>_ <u>)</u> and _D_ cc( _M_ ) _≤ O_ (<sup>_~~√~~_</sup> _<u>r</u>_ <u>).</u> 

The exponent 1 _/_ 2 is a natural barrier for geometric and discrepancy-theoretic methods, as we recall below. Our main theorem breaks this barrier by an explicit constant in the exponent. 

**Theorem 1.1.** _Let ε_ := 5 _×_ 10<sup>_−_6</sup> _, C_ := 2<sup>38</sup> _, and C_<sup>_′_</sup> := 750 _C. For every pair of finite nonempty sets X, Y and every Boolean matrix M ∈{_ 0 _,_ 1 _}_<sup>_X×Y_</sup> _of real rank r_ = rankR( _M_ ) _≥_ 1 _:_ 

_(1) There is an M -monochromatic rectangle A × B ⊆ X × Y satisfying_ 



<!-- Start of picture text -->
|A| · |B|<br>(1.2)<br>|X| · |Y | ≥ 2 −C r 1 / 2 −ε.<br><!-- End of picture text -->

_(2) Whenever r ≥_ 2 _,_ 



<!-- Start of picture text -->
log2  χ ( M ) ≤ D cc ( M ) ≤ C ′ r 1 / 2 −ε . (1.3)<br><!-- End of picture text -->

For _r ≥ R_ 0 := _⌈e_<sup>4</sup><sup>_×_106</sup> _⌉_ , our proof of (1.2) establishes monochromatic rectangle density at least exp( _−_ 4 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_</sup> ), while for 1 _≤ r < R_ 0 the constant _C_ = 2<sup>38</sup> absorbs the threshold via Gaussian hyperplane rounding; (1.3) with _C_<sup>_′_</sup> = 750 _C_ then follows from (1.2) via an explicit version of (1.1) (Proposition A.3). 

### **1.2 Proof Overview** 

**Why linear tilts stop at**<sup>_~~√~~_</sup> _<u>r</u>_ **<u>.</u>** Associate to _M ∈{_ 0 _,_ 1 _}_<sup>_X×Y_</sup> the sign matrix _S_ = _±_ (2 _M − J_ ) _∈ {−_ 1 _,_ +1 _}_<sup>_X×Y_</sup> (where _J_ is the all-ones matrix), which has real rank _r_<sup>_′_</sup> _≤ r_ + 1. Recall that the _γ_ 2 factorization norm _γ_ 2( _S_ ) is the minimum of (max _x∈X ∥ux∥_ 2)(max _y∈Y ∥vy∥_ 2) over all Euclidean factorizations _S_ ( _x, y_ ) = _⟨ux, vy⟩_ . By John’s ellipsoid theorem [7], every matrix _S ∈_ [ _−_ 1 _,_ 1]<sup>_X×Y_</sup> of rank _r_<sup>_′_</sup> satisfies _γ_ 2( _S_ ) _≤_ _~~√~~ r_<sup>_′_</sup> [9]. Rescaling to vectors _u_ ˜ _x,_ ˜ _vy_ in the Euclidean unit ball gives _|⟨u_ ˜ _x,_ ˜ _vy⟩|_ = ( _r_<sup>_′_</sup> )<sup>_−_1</sup><sup>_/_2</sup> whenever _S_ ( _x, y_ ) _∈{−_ 1 _,_ +1 _}_ . 

2 

Both Lovett’s hyperplane rounding [11] and discrepancy arguments [16] probe this factorization through _degree-_ 1 Gaussian test functions of _g ∼N_ (0 _, Id_ ). Consider a doubly-centered matrix _A_ dc( _x, y_ ) =<sup>∑︁</sup><sup>_r_</sup> _k_<sup>_′_</sup> =1<sup>_σkak_(</sup><sup>_x_)</sup><sup>_bk_(</sup><sup>_y_)underaproductmeasure</sup><sup>_µ_=</sup><sup>_µX× µY_,withflatsingularvalues</sup> _σk ≈_ ( _r_<sup>_′_</sup> )<sup>_−_1</sup><sup>_/_2</sup> and orthonormal singular vectors. Tilting _µX_ linearly along _d ≤ r_<sup>_′_</sup> singular coordinates _w_ ( _x_ ) = ( _a_ 1( _x_ ) _, . . . , ad_ ( _x_ )) with density proportional to exp( _λ⟨g, w_ ( _x_ ) _⟩−_<sup><u>1</u></sup> 2<sup>_λ_2</sup><sup>_∥w_(</sup><sup>_x_)</sup><sup>_∥_</sup> 2<sup>2) costs Kullback–</sup> Leibler divergence _D_ KL( _νX_<sup>(</sup><sup>_g_)</sup><sup>_∥µX_)=∑︁</sup> _x_<sup>_ν_</sup> _X_<sup>(</sup><sup>_g_)(</sup><sup>_x_) ln(</sup><sup>_ν_</sup> _X_<sup>(</sup><sup>_g_)(</sup><sup>_x_)</sup><sup>_/µX_(</sup><sup>_x_))</sup><sup>_≈_</sup><sup><u>1</u></sup> 2<sup>_λ_2</sup><sup>_d_(writing∆(</sup><sup>_X_)forthe</sup> probability simplex on _X_ ) and shifts column _y_ by a centered Gaussian of standard deviation _λ_ ~~<u>√</u>~~ _d/r_<sup>_<u>′</u>_</sup> . Conditioning _Y_ on the _e_<sup>_−T_2</sup><sup>_/_2</sup> -tail event where this shift exceeds _λT_ ~~√~~ _d/r_<sup>_<u>′</u>_</sup> incurs KL cost<sup><u>1</u></sup> 2<sup>_T_2on</sup> _Y_ . For every choice of _λ, T >_ 0 and _d ≤ r_<sup>_′_</sup> , the arithmetic–geometric mean inequality caps the shift per unit of KL divergence at 



<!-- Start of picture text -->
λT √ d/r ′ √ d/r ′<br>12 λ 2 d  + 1 2 T  2 ≤ λT λT √ d = ( r ′ ) − 1 / 2 ,<br><!-- End of picture text -->

because the shift is linear in _λ_ whereas the _X_ -side KL divergence is quadratic in _λ_ . 

Indeed, if one drops the pointwise Boolean constraint _S_ ( _x, y_ ) _∈{−_ 1 _,_ +1 _}_ while keeping unit row and column _L_<sup>2</sup> norms, rank _r_ + 1, positive expectation, and singular-vector concentration, no improvement over<sup>_~~√~~_</sup> _<u>r</u>_ is possible. On _X_ = _Y_ = _{−_ 1 _,_ +1 _}_<sup>_r_</sup> equipped with the uniform product measure _µ_ = _µX × µY_ , the biased Rademacher inner-product matrix 



<!-- Start of picture text -->
A Rad( x, y ) := µ 0 + 1  − µ 2 0 ⟨x, y⟩ (︁ µ 0 ∈ (0 , 21 ] )︁ (1.4)<br>√ r<br><!-- End of picture text -->

has rank _r_ + 1, expectation _µ_ 0, unit row and column _L_<sup>2</sup> norms, and _r_ equal centered singular values _≍ r_<sup>_−_1</sup><sup>_/_2</sup> . Because E _µX_ [ _e_<sup>_⟨θ,x⟩_</sup> ] =<sup>∏︁</sup> _i_<sup>_r_</sup> =1<sup>cosh(</sup><sup>_θi_)</sup><sup>_≤e∥θ∥_2</sup> 2<sup>_/_2</sup> , every _νX ∈_ ∆( _X_ ) satisfies _∥_ E _νX_ [ _x_ ] _∥_ 2 _≤_ ~~√~~ 2 _D_ KL( _νX ∥µX_ ), and Cauchy–Schwarz gives the two-sided stability bound 



<!-- Start of picture text -->
E νX ×νY  [ A Rad]  − µ 0 ≤ r − 1 / 2(︁ D KL( νX ∥µX ) +  D KL( νY ∥µY  ))︁<br><!-- End of picture text -->

for all product measures _νX × νY_ . Changing the rectangle average of _A_ Rad by Ω(1) therefore requires _D_ KL( _νX × νY ∥µ_ ) = Ω(<sup>_~~√~~_</sup> _<u>r</u>_ <u>),</u> corresponding to rectangles of measure 2<sup>_−_Ω(</sup><sup>_~~√~~_</sup> _<u>r</u>_ <u>).</u> 

**Pointwise Booleanity** _S_ ( _x, y_ )<sup>2</sup> = 1 **and degree-** 2 **Gaussian tilts.** Any argument that beats<sup>_~~√~~_</sup> _<u>r</u>_ must therefore exploit _S_ ( _x, y_ )<sup>2</sup> = 1 beyond boundedness and _L_<sup>2</sup> normalization. Suppose _µ_ = _µX ×µY_ is a product measure under which _S ∈{−_ 1 _,_ +1 _}_<sup>_X×Y_</sup> has positive mean _µ_ 0 = E _µ_ [ _S_ ] _≥ r_<sup>_−O_(</sup><sup>_ε_)</sup> bounded away from 1, small row and column marginal fluctuations, and one-sided KL stability of its doublycentered part _A_ dc at scale _κ_ + = _r_<sup>_−_1</sup><sup>_/_2+</sup><sup>_ε_</sup> : 



<!-- Start of picture text -->
E νX ×νY  [ A dc] ≤ κ +(︁ D KL( νX ∥µX ) +  D KL( νY ∥µY  ))︁ ∀ ( νX , νY  )  ∈ ∆( X )  ×  ∆( Y  ) .<br><!-- End of picture text -->

Writing the _µ_ -normalized singular value decomposition of _S_ as 



<!-- Start of picture text -->
m<br>S ( x, y ) = s 1 u 1( x ) v 1( y ) +  A⊥ ( x, y ) , A⊥ ( x, y ) = ∑︂ σkak ( x ) bk ( y ) (1  ≤ m ≤ r ) , (1.5)<br>k =1<br><!-- End of picture text -->

KL stability aligns the top singular mode with the constant mode ( _s_ 1 _≈ µ_ 0, _u_ 1 _≈_ 1, _v_ 1 _≈_ 1) and caps the remaining singular values at _σ_ 1 _≤ r_<sup>_−_1</sup><sup>_/_2+</sup><sup>_O_(</sup><sup>_ε_)</sup> . Squaring (1.5) pointwise and rearranging _S_ ( _x, y_ )<sup>2</sup> = 1 gives 



<!-- Start of picture text -->
− 2 s 1 u 1( x ) v 1( y ) A⊥ ( x, y ) = A⊥ ( x, y ) 2 +  s 2 1 u 1( x )2 v 1( y )2  − 1 . (1.6)<br><!-- End of picture text -->

3 

Projecting (1.6) against _bk_ ( _y_ ) in _L_<sup>2</sup> ( _µY_ ) when _s_ 1 _≥ r_<sup>_−O_(</sup><sup>_ε_)</sup> expresses each linear singular coordinate _−_ 2 _s_ 1 _σku_ 1( _x_ ) _ak_ ( _x_ ) as a _quadratic form ⟨a_ ˆ( _x_ ) _, M_<sup>ˆ︂</sup> _k_<sup>_Ya_ˆ(</sup><sup>_x_)</sup><sup>_⟩_intheweightedsingularvector</sup><sup>_a_ˆ</sup><sup>_i_(</sup><sup>_x_)=</sup> _σi_<sup>1</sup><sup>_/_2</sup> _ai_ ( _x_ ), governed by the third-moment matrices ( _M_<sup>ˆ︂</sup> _k_<sup>_Y_)</sup><sup>_i,j_=(</sup><sup>_σiσj_)1</sup><sup>_/_2E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_bkbibj_](whichvanish</sup> identically for the Rademacher model _A_ Rad). 

This quadratic representation enables a _degree-_ 2 Gaussian tilt that escapes the degree-1 AM– GM barrier. Suppose we find a variance-weighted bulk map _w_ : _X →_ R<sup>_d_</sup> of total variance _τw_ = E _µX_ [ _∥w∥_ 2<sup>2]</sup><sup>_<_</sup><sup>_~~√~~_</sup> _<u>r</u>_ whose quadratic slice matrices _L_<sup>(</sup> _y_<sup>_w_)</sup> = E _x∼µX_ [ _A_ dc( _x, y_ ) _w_ ( _x_ ) _w_ ( _x_ )<sup>_⊤_</sup> ] have typical Frobenius norm _∥L_<sup>(</sup> _y_<sup>_w_)</sup> _∥F ≥ r_<sup>_−O_(</sup><sup>_ε_)</sup> . Tilting _µX_ by the _even_ density cosh( _λ⟨g, w_ ( _x_ ) _⟩_ ) _e_<sup>_−_</sup> 2<sup><u>1</u></sup><sup>_λ_2</sup><sup>_∥w_(</sup><sup>_x_)</sup><sup>_∥_</sup> 2<sup>2</sup> for _g ∼N_ (0 _, Id_ ) eliminates the degree-1 term by symmetry while costing expected KL divergence _O_ ( _λ_<sup>2</sup> _τw_ + _λ_<sup>_~~√~~_</sup> _<u>τw</u>_ <u>).</u> Conditioning _Y_ at KL cost _≈_<sup><u>1</u></sup> 2<sup>_T_2onthequadratic-chaoseventwhere</sup> _~~√~~_ <u>12</u><sup>(</sup><sup>_g⊤L_</sup> _y_<sup>(</sup><sup>_w_)</sup> _g −_ tr( _L_<sup>(</sup> _y_<sup>_w_)</sup> )) _≈∥L_<sup>(</sup> _y_<sup>_w_)</sup> _∥F T_ yields a degree-2 expectation shift of order _λ_<sup>2</sup> _∥L_<sup>(</sup> _y_<sup>_w_)</sup> _∥F T_ . Because both this degree-2 signal and the _X_ -side KL cost<sup><u>1</u></sup> 2<sup>_λ_2</sup><sup>_τw_scalequadraticallyin</sup><sup>_λ_,choosing</sup> _T_ = _r_<sup>Ω(</sup><sup>_ε_)</sup> large enough to overcome _r_<sup>_−O_(</sup><sup>_ε_)</sup> and _λ_<sup>2</sup><sup>_~~√~~_</sup> _<u>r</u>_ ≳ _T_<sup>2</sup> cancels _λ_<sup>2</sup> : 



<!-- Start of picture text -->
λ 2 ∥L ( y w ) ∥F T<br>12 λ 2 τw  + 1 2 T  2 ≳ r− 1 / 2  · r−O ( ε ) T ≫ κ + ,<br><!-- End of picture text -->

violating one-sided KL stability once _λ_ is small enough for Gaussian hypercontractivity to suppress the degree- _≥_ 4 Taylor tail of cosh. 

**Organization of the proof.** After setting up distributional singular value notation, matrix square-root Bregman regularity, and consequences of one-sided KL stability in Section 2, the proof proceeds in four steps across Sections 3–6. 

In Section 3, we state our core structural impossibility result (Theorem 3.1) ruling out biased KL-stable sign matrices at high rank, and deduce Theorem 1.1 from it. Assuming a high-rank Boolean matrix _M_ has no monochromatic rectangle of uniform density exp( _−_ 4 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_</sup> ), a preliminary box-constrained variational step produces a product measure _µ_<sup>(0)</sup> under which _S_ = _±_ (2 _M − J_ ) has bias _≥ r_<sup>_−O_(</sup><sup>_ε_)</sup> at negligible log-density cost. Minimizing the potential 



<!-- Start of picture text -->
J + ( ρX , ρY  ) := ∥S∥ tr ,ρX ×ρY + Λ ∗ g (︁E ρX ×ρY  [ S ])︁ +  B 0(︁ D KL( ρX ∥µ (0) X ) +  D KL( ρY ∥µ (0) Y ) )︁ (1.7)<br><!-- End of picture text -->

with _B_ 0 = _r_<sup>3</sup><sup>_ε_</sup> , Λ _∗_ = _B_ 0 _/κ_ +, distributional trace norm _∥S∥_ tr _,ρX ×ρY_ (defined in Section 2.1), and strictly concave penalty _g_ ( _t_ ) = 2(1 _− t_ ) _−_<sup><u>1</u></sup> 4<sup>(1</sup><sup>_−t_)2thenproducesanequilibriumproductmeasure</sup><sup>_µ_</sup> satisfying all hypotheses of Theorem 3.1: the negative slope _g_<sup>_′_</sup> _≤−_ 1 preserves positive bias, Gaussian hyperplane rounding rules out bias near 1, concavity of _g_ controls marginal variances and one-sided KL stability of _A_ dc, and the second-order remainder of the distributional trace norm _∥S∥_ tr _,·_ controls singular-vector covariance perturbations via a matrix square-root Bregman divergence. 

In Section 4, we regularize the singular vectors on the primary singular modes _I_ 0 and a slightly wider bulk set _I_ 1 _⊇ I_ 0. Whenever a unit direction in the active subspace exhibits an oversized third-moment quadratic form or heavy fourth-moment tail on _X_ , one-sided KL stability forces a companion negative drift on _Y_ . Coupling these shells to exact-product Bernoulli chains thinned to a common rate and applying a level-1 Efron–Stein inequality removes all heavy-tailed directions within a subspace of polynomially small dimension _r_<sup>1</sup><sup>_−_Ω(</sup><sup>_ε_)</sup> . Feeding the resulting fourth-moment bound back into (1.6) bootstraps every surviving bulk direction on _I_ 1 to a sub-exponential tail at scale _ψ_ = _r_<sup>1</sup><sup>_/_8+</sup><sup>_O_(</sup><sup>_ε_)</sup> . 

In Section 5, we extract from (1.6) a variance-weighted sub-exponential map _w_<sup>_Y_</sup> : _Y →_ R<sup>_d_</sup> of total variance _τw ≤ r_<sup>1</sup><sup>_/_2</sup><sup>_−_Ω(</sup><sup>_ε_)</sup> whose off-diagonal quadratic slices of _A_<sup>_⊤_</sup> dc<sup>havemean-squareFrobenius</sup> 

4 

norm _≥ r_<sup>_−O_(</sup><sup>_ε_)</sup> . Contracting (1.6) against typical rows first shows that _k ≈ r_<sup>1</sup><sup>_/_2</sup><sup>_−O_(</sup><sup>_ε_)</sup> independent columns of _S_ are close in _χ_<sup>2</sup> divergence to a product of biased Rademacher bits. Lifting the quadratic representation of _I_ 0-coordinates to _ℓ ≈ r_<sup>1</sup><sup>_/_2</sup><sup>_−O_(</sup><sup>_ε_)</sup> tensor powers and applying a self-normalized matrix Khintchine inequality transfers cubic energy from _I_ 0 into a fourth-moment trace lower bound on _I_ 1, from which a (3 _,_ 3 _,_ 3)-Hölder trace inequality isolates the desired covariance operator _KY_ . 

Finally, in Section 6, we apply the transposed degree-2 Gaussian-chaos argument to ( _Y, X, µY × µX , S_<sup>_⊤_</sup> ) to show that one-sided KL stability forces the off-diagonal slice energy of _w_<sup>_Y_</sup> below the threshold from Section 5. A greedy singular-vector packing argument combining Slepian’s inequality with Pisier’s degree-(1 _,_ 1) chaos bound in the John ellipsoid norm of _A_ dc first shows that typical hollow slices have polynomially small operator norm _r_<sup>_−_Ω(</sup><sup>_ε_)</sup> . Normalizing the slices so the centered quadratic chaos approximates a standard Gaussian at tilt _T_ = _r_<sup>Ω(</sup><sup>_ε_)</sup> , we pair the quadratic-chaos tail event with the even cosh tilt at amplitude _λ_ = _r_<sup>_−_1</sup><sup>_/_4+Ω(</sup><sup>_ε_)</sup> and bound the degree- _≥_ 4 Hermite terms via Bonami–Beckner hypercontractivity, completing the proof. Standard proofs of polynomial derivative bounds, Gaussian comparison, and the quantitative Nisan–Wigderson constant are collected in Appendix A. 

## **2 Preliminaries** 

### **2.1 Notation and Distributional Singular Value Decomposition** 

**Vectors, matrices, and norms.** Throughout the paper, ln denotes the natural logarithm (with 0 ln 0 := 0 and 0 ln(1 _/_ 0) := 0) and log2 denotes the base-2 logarithm. Recall the elementary scalar bounds _−u_ ln _u ≤ e_<sup>_−_1</sup> for _u >_ 0 (hence _u_ ln( _M/u_ ) _≤ Me_<sup>_−_1</sup> for _u ∈_ (0 _, M_ ], with _u ↦→ u_ ln(1 _/u_ ) strictly increasing on (0 _, e_<sup>_−_1</sup> ]) and _he_ ( _u_ ) := _u_ ln(1 _/u_ )+(1 _− u_ ) ln(1 _/_ (1 _− u_ )) _≤ u_ ln( _e/u_ ) for _u ∈_ (0 _,_ 1). Write _t_ + := max( _t,_ 0), _t−_ := max( _−t,_ 0), ln+( _t_ ) := max(0 _,_ ln _t_ ) for _t >_ 0 with ln+( _t_ ) := 0 for _t ≤_ 0, **1** [ _E_ ] _∈{_ 0 _,_ 1 _}_ for the indicator of a condition _E_ , and **1** _E_ for the indicator function of a subset _E_ . For an integer _n ≥_ 1, set [ _n_ ] := _{_ 1 _, . . . , n}_ (with [0] := _∅_ ). For finite index sets _I, J_ (with R<sup>_∅_</sup> := _{_ 0 _}_ ), we view elements of R<sup>_I_</sup> as column vectors (R<sup>_d_</sup> := R<sup>[</sup><sup>_d_]</sup> ) with standard inner product _⟨u, v⟩_ =<sup>∑︁</sup> _i∈I_<sup>_uivi_andnorm</sup><sup>_∥u∥_2=</sup><sup>_⟨u, u⟩_1</sup><sup>_/_2,andwrite</sup><sup>_II_= (</sup><sup>_δij_)</sup><sup>_i,j∈I_(</sup><sup>_Id_:=</sup><sup>_I_</sup> [ _d_ ]<sup>)fortheidentity</sup> matrix, **1** _I_ for the all-ones vector, and _JI,J_ (or _J_ ) for the all-ones matrix. For _D_ 1 _⊆ I_ and _D_ 2 _⊆ J_ , _vD_ 1 _∈_ R<sup>_D_1</sup> and _QD_ 1 _,D_ 2 _∈_ R<sup>_D_1</sup><sup>_×D_2</sup> denote coordinate restrictions. Whenever _I ⊆_ [ _m_ ], we identify R<sup>_I_</sup> with the subspace of vectors in R<sup>_m_</sup> supported on _I_ and extend linear operators on R<sup>_I_</sup> by 0 on R<sup>[</sup><sup>_m_]</sup><sup>_\I_</sup> . For a subspace _V ⊆_ R<sup>_I_</sup> , let _S_ ( _V_ ) := _{u ∈ V_ : _∥u∥_ 2 = 1 _}_ ( _S_<sup>_I_</sup> := _S_ (R<sup>_I_</sup> ) and _S_<sup>_d−_1</sup> := _S_ (R<sup>_d_</sup> )) and let _PV ∈_ R<sup>_I×I_</sup> denote the orthogonal projection onto _V_ ( _PD_ := _P_ R _D_ for _D ⊆_ [ _m_ ]). Let S<sup>_I_</sup> be the space of real symmetric _I × I_ matrices and S<sup>_I_</sup> +<sup>_⊆_S</sup><sup>_I_bethepositivesemidefinite</sup> cone (S<sup>_d_</sup> _,_ S<sup>_d_</sup> +<sup>for</sup><sup>_I_= [</sup><sup>_d_]),writing</sup><sup>_P⪯Q_when</sup><sup>_Q −P∈_S</sup> +<sup>_I_and</sup><sup>_P≻_0when</sup><sup>_P_ispositivedefinite.</sup> Each _P ∈_ S<sup>_I_</sup> +<sup>hasauniquesymmetricsquareroot</sup><sup>_P_1</sup><sup>_/_2</sup><sup>_∈_S</sup><sup>_I_</sup> +<sup>;given</sup><sup>_H_=∑︁</sup> _j_<sup>_λjqjq_</sup> _j_<sup>_⊤∈_S</sup><sup>_I_inan</sup> orthonormal eigenbasis and a predicate _P_ on R, **1** _P_ ( _H_ ) :=<sup>∑︁</sup> _j_ : _P_ ( _λj_ )<sup>_qjq_</sup> _j_<sup>_⊤_denotesthecorresponding</sup> spectral projector. For _P, Q ∈_ R<sup>_I×J_</sup> , define the Frobenius inner product _⟨P, Q⟩F_ := tr( _P_<sup>_⊤_</sup> _Q_ ), Frobenius norm _∥P ∥F_ := _⟨P, P ⟩_<sup>1</sup> _F_<sup>_/_2,operatornorm</sup><sup>_∥P∥_op:=sup</sup> _u∈S_<sup>_J∥Pu∥_2(equalto0when</sup> _J_ = _∅_ ), and Schatten-1 (trace) norm _∥P ∥S_ 1 := tr(( _P_<sup>_⊤_</sup> _P_ )<sup>1</sup><sup>_/_2</sup> ). Recall that 0 _⪯ A_ 1 _⪯ A_ 2 and 0 _⪯ B_ 1 _⪯ B_ 2 in S<sup>_I_</sup> imply tr( _A_ 1 _B_ 1) _≤_ tr( _A_ 2 _B_ 2), and that 0 _⪯ G ⪯ H_ and _L ∈_ S<sup>_I_</sup> imply tr( _GLGL_ ) _≤_ tr( _HLHL_ ) _≤_ tr( _H_<sup>2</sup> _L_<sup>2</sup> ) since tr( _H_<sup>2</sup> _L_<sup>2</sup> _− HLHL_ ) = 2<sup><u>1</u></sup><sup>_∥HL −LH∥_</sup> _F_<sup>2</sup><sup>_≥_0.</sup> 

**Probability measures, KL divergence, and Gaussians.** For a finite nonempty set Ω, let ∆(Ω) be the probability simplex on Ω, and call _λ ∈_ ∆(Ω) _full-support_ if supp( _λ_ ) := _{ω ∈_ Ω: _λ_ ( _ω_ ) _>_ 0 _}_ = Ω. Write Unif _E_ for the uniform distribution on a nonempty subset _E ⊆_ Ω, _λ_<sup>[</sup><sup>_E_]</sup> ( _ω_ ) := _λ_ ( _ω_ ) **1** _E_ ( _ω_ ) _/λ_ ( _E_ ) 

5 

for _λ_ conditioned on an event _E_ of positive _λ_ -measure, and Bern( _q_ ) for the Bernoulli( _q_ ) law on _{_ 0 _,_ 1 _}_ . For _ν, λ ∈_ ∆(Ω) with supp( _ν_ ) _⊆_ supp( _λ_ ), the Kullback–Leibler divergence is 



<!-- Start of picture text -->
D KL( ν∥λ ) := ∑︂ ν ( ω ) ln λ ν ( ( ω ω ) ) ≥ 0 ,<br>ω∈ supp( ν )<br><!-- End of picture text -->

which is additive across product distributions ( _D_ KL( _νX ×νY ∥λX ×λY_ ) = _D_ KL( _νX ∥λX_ )+ _D_ KL( _νY ∥λY_ ) whenever supp( _νX_ ) _⊆_ supp( _λX_ ) and supp( _νY_ ) _⊆_ supp( _λY_ )) and satisfies _D_ KL( _λ_<sup>[</sup><sup>_E_]</sup> _∥λ_ ) = ln(1 _/λ_ ( _E_ )). For any _F_ : supp( _λ_ ) _→_ R, the identity _D_ KL( _ν∥λ_ ) _−_ E _ν_ [ _F_ ] + ln E _λ_ [ _e_<sup>_F_</sup> ] = _D_ KL( _ν∥νF_ ) _≥_ 0 against the tilted measure _νF_ ( _ω_ ) _∝ e_<sup>_F_(</sup><sup>_ω_)</sup> _λ_ ( _ω_ ) yields the Donsker–Varadhan variational formula 



<!-- Start of picture text -->
ln E λ [ e F ] = max (︁E ν [ F ]  − D KL( ν∥λ ))︁ . (2.1)<br>ν∈ ∆(Ω):supp( ν ) ⊆ supp( λ )<br><!-- End of picture text -->

For finite-valued random variables _X, U, V_ with _X ∼ µX_ , let _µX|U_ = _u_ be the conditional law of _X_ given _U_ = _u_ (defaulting to _µX_ if P( _U_ = _u_ ) = 0), and write _H_ ( _U_ ) =<sup>∑︁</sup> _u_ :P( _U_ = _u_ ) _>_ 0<sup>P(</sup><sup>_U_=</sup><sup>_u_) ln(1</sup><sup>_/_P(</sup><sup>_U_=</sup><sup>_u_)),</sup> _I_ ( _X_ ; _U_ ) = E _U_ [ _D_ KL( _µX|U ∥µX_ )], and _I_ ( _X_ ; _U | V_ ) = _I_ ( _X_ ; ( _U, V_ )) _− I_ ( _X_ ; _V_ ); note by data processing that if _U_ and _X_ are conditionally independent given ( _V, T_ ( _X_ )), then _I_ ( _X_ ; _U | V_ ) _≤ H_ ( _T_ ( _X_ )). On a finite product probability space (Ω _,_ P) =<sup>⨂︁</sup><sup>_N_</sup> _s_ =1<sup>(Ω</sup><sup>_s,_P</sup><sup>_s_),for</sup><sup>_F_:Ω</sup><sup>_→_∆(</sup><sup>_X_)wedenoteby</sup> _F_ ¯ _s_ ( _zs_ ) := E( _Zj_ ) _j̸_ = _s_ [ _F_ ( _Z_ 1 _, . . . , zs, . . . , ZN_ )] _∈_ ∆( _X_ ) the marginal average fixing coordinate _s_ . 

Let _γn_ := _N_ (0 _, In_ ) denote the standard Gaussian measure on R<sup>_n_</sup> , with univariate density _ϕ_ ( _s_ ) := (2 _π_ )<sup>_−_1</sup><sup>_/_2</sup> _e_<sup>_−s_2</sup><sup>_/_2</sup> and upper tail Φ<sup>¯</sup> ( _s_ ) := ∫︁ _s∞ ϕ_ ( _u_ ) _du_ . For _g, v ∈_ R<sup>_d_</sup> , define the Hermite coefficient polynomials _ck_ ( _g, v_ ) of degree at most _k_ in _g_ via the generating series 



<!-- Start of picture text -->
∞<br>exp(︂ t⟨g, v⟩− t 2 2 ∥v∥ 2 2 )︂ = ∑︂ ck ( g, v )  t k ( t ∈ R) ,<br>k =0<br><!-- End of picture text -->

so _c_ 0( _g, v_ ) = 1, _c_ 2( _g, v_ ) =<sup><u>1</u></sup> 2<sup>(</sup><sup>_⟨g, v⟩_2</sup><sup>_−∥v∥_</sup> 2<sup>2),cosh(</sup><sup>_t⟨g, v⟩_)</sup><sup>_e−_</sup> 2<sup><u>1</u></sup><sup>_t_2</sup><sup>_∥v∥_2</sup> 2 =<sup>∑︁</sup><sup>_∞_</sup> _ℓ_ =0<sup>_c_2</sup><sup>_ℓ_(</sup><sup>_g, v_)</sup><sup>_t_2</sup><sup>_ℓ_,andequat-</sup> ing power-series coefficients in E _g∼γd_ [exp( _⟨g, tv_ + _sv_<sup>_′_</sup> _⟩−_<sup><u>1</u></sup> 2<sup>_t_2</sup><sup>_∥v∥_</sup> 2<sup>2</sup><sup>_−_</sup> 2<sup><u>1</u></sup><sup>_s_2</sup><sup>_∥v′∥_</sup> 2<sup>2)]=</sup><sup>_ets⟨v,v′⟩_givesthe</sup> orthogonality relation E _g∼γd_ [ _ck_ ( _g, v_ ) _ck′_ ( _g, v_<sup>_′_</sup> )] =<sup>_δkk_</sup> _k_ !<sup>_′⟨v, v′⟩k_.GivenaGaussianmeasure</sup><sup>_γ_anda</sup> norm _∥· ∥V_ on R<sup>_r′_</sup> , write _∥F ∥L_ 2( _γ_ ; _V_ ) := (E _g∼γ_ [ _∥F_ ( _g_ ) _∥V_<sup>2])1</sup><sup>_/_2,andforaninner-productnorm</sup><sup>_∥· ∥H_</sup> on R<sup>_r′_</sup> , let _P_ odd _,_ odd( _γd_ 1 _× γd_ 2; R<sup>_r′_</sup> ) denote the _L_<sup>2</sup> ( _γd_ 1 _× γd_ 2; _H_ )-closure of finite linear combinations ∑︁ _j_<sup>_pj_(</sup><sup>_g_1)</sup><sup>_qj_(</sup><sup>_g_2)</sup><sup>_vj_ofoddscalarpolynomials</sup><sup>_pj, qj_andvectors</sup><sup>_vj∈_R</sup><sup>_r′_.</sup> 

**Distributional norms, singular value decompositions, and quadratic slices.** Given finite nonempty sets _X, Y_ , a product law _µ_ = _µX × µY ∈_ ∆( _X × Y_ ), and a matrix _A ∈_ R<sup>_X×Y_</sup> , define the _µ_ -doubly-centered matrix 



<!-- Start of picture text -->
A dc ,µ ( x, y ) := A ( x, y )  − E y′∼µY  [ A ( x, y ′ )]  − E x′∼µX [ A ( x ′ , y )] + E µ [ A ] ,<br><!-- End of picture text -->

together with the distributional trace and operator norms 



<!-- Start of picture text -->
∥A∥ tr ,µ := diag( µ 1 X / 2)  A diag( µ 1 Y / 2)⃦⃦ S 1 , ∥A∥ op ,µ := diag( µ 1 X / 2)  A diag( µ 1 Y / 2)⃦⃦ op .<br><!-- End of picture text -->

When _X_ 0 := supp( _µX_ ), _Y_ 0 := supp( _µY_ ), and _r_ 0 := rankR( _A|X_ 0 _×Y_ 0) _≥_ 1, a _µ-normalized SVD_ of _A_ on _X_ 0 _× Y_ 0 is a decomposition _A_ ( _x, y_ ) =<sup>∑︁</sup><sup>_r_</sup> _i_ =1<sup>0</sup><sup>_σiai_(</sup><sup>_x_)</sup><sup>_bi_(</sup><sup>_y_)with</sup><sup>_σ_1</sup><sup>_≥· · ·≥σr_</sup> 0<sup>_>_0and</sup> E _µX_ [ _aiaj_ ] = E _µY_ [ _bibj_ ] = _δij_ for all _i, j ∈_ [ _r_ 0]. Relative to such an SVD, write Σ _A_ := diag( _σ_ 1 _, . . . , σr_ 0), _a_ ( _x_ ) := ( _ai_ ( _x_ ))<sup>_r_</sup> _i_ =1<sup>0,</sup><sup>_b_(</sup><sup>_y_):=(</sup><sup>_bi_(</sup><sup>_y_))</sup><sup>_r_</sup> _i_ =1<sup>0,andfor</sup><sup>_νX∈_∆(</sup><sup>_X_)(supp(</sup><sup>_νX_)</sup><sup>_⊆X_0)and</sup><sup>_νY∈_∆(</sup><sup>_Y_)</sup> (supp( _νY_ ) _⊆ Y_ 0), set 



<!-- Start of picture text -->
PX ( A )( νX ) := E x∼ν X [︁(Σ Aa ( x ))(Σ Aa ( x )) ⊤ ]︁ , G ( X A )( νX ) := Σ − A 1 / 2 PX ( A )( νX )Σ − A 1 / 2 ,<br><!-- End of picture text -->

6 



<!-- Start of picture text -->
PY ( A ) ( νY  ) := E y∼νY [︁(Σ Ab ( y ))(Σ Ab ( y )) ⊤ ]︁ , G ( Y A )( νY  ) := Σ − A 1 / 2 PY ( A ) ( νY  )Σ − A 1 / 2 ,<br><!-- End of picture text -->

omitting the superscript ( _A_ ) when _A_ is clear from context. 

Finally, for _µX ∈_ ∆( _X_ ), _A ∈_ R<sup>_X×Y_</sup> , and a map _w_ = ( _w_ 1 _, . . . , wd_ ) : _X →_ R<sup>_d_</sup> , define the _quadratic slice matrix L_<sup>(</sup> _y_<sup>_w_)</sup> _∈_ S<sup>_d_</sup> and its _hollow_ (off-diagonal) part<sup>˚</sup> _L_<sup>(</sup> _y_<sup>_w_)</sup> _∈_ S<sup>_d_</sup> for each _y ∈ Y_ by 



<!-- Start of picture text -->
(︁ L ( yw ))︁ a,b := E x∼µX [︁ A ( x, y ) wa ( x ) wb ( x )]︁ , (︁˚ L ( yw ))︁ a,b := (1  − δab ) (︁ L ( yw ))︁ a,b .<br><!-- End of picture text -->

We say a map _w_ ˜ : Ω _→_ R<sup>_d_</sup> is ( _λ, ψ_ ) _-isotropic sub-exponential_ ( _λ ∈_ ∆(Ω), _ψ >_ 0) if E _λ_ [ ˜ _w_ ˜ _w_<sup>_⊤_</sup> ] = _Id_ and _λ_ ( _|⟨u, w_ ˜ _⟩| ≥ t_ ) _≤_ 2 _e_<sup>_−t/ψ_</sup> for every unit vector _u ∈ S_<sup>_d−_1</sup> and every _t >_ 0. 

### **2.2 Matrix Square-Root Bregman Divergence** 

Let _µ_ = _µX × µY ∈_ ∆( _X × Y_ ) be full-support and let _A ∈_ R<sup>_X×Y_</sup> have rank _m_ = rankR( _A_ ) _≥_ 1 with _µ_ -normalized SVD _A_ ( _x, y_ ) =<sup>∑︁</sup><sup>_m_</sup> _i_ =1<sup>_σiai_(</sup><sup>_x_)</sup><sup>_bi_(</sup><sup>_y_)andΣ = diag(</sup><sup>_σ_1</sup><sup>_, . . . , σm_).For</sup><sup>_P∈_S</sup><sup>_m_</sup> +<sup>,define</sup> the _matrix square-root Bregman divergence_ 



<!-- Start of picture text -->
D sr( P ∥ Σ 2 ) := tr(Σ)  − tr( P 1 / 2 ) + 1 2 tr (︁Σ − 1( P − Σ2))︁ = 1 F ≥ 0 . (2.2)<br>2⃦⃦ Σ − 1 / 2( P  1 / 2  − Σ)⃦⃦ 2<br><!-- End of picture text -->

For arbitrary _A ∈_ R<sup>_X×Y_</sup> and _µ_ = _µX × µY ∈_ ∆( _X × Y_ ), we say ( _A, µ_ ) is _B-Bregman regular_ ( _B >_ 0) if _µX_ and _µY_ are full-support, rankR( _A_ ) _≥_ 1, and there exists a _µ_ -normalized SVD of _A_ satisfying 



<!-- Start of picture text -->
D sr(︁ PX ( νX ) ∥ Σ2)︁ ≤ B D KL( νX ∥µX ) and D sr(︁ PY  ( νY  ) ∥ Σ2)︁ ≤ B D KL( νY ∥µY  )<br><!-- End of picture text -->

for all ( _νX , νY_ ) _∈_ ∆( _X_ ) _×_ ∆( _Y_ ). The next lemma shows via polar factorization that _D_ sr( _PX_ ( _νX_ ) _∥_ Σ<sup>2</sup> ) is independent of the choice of _µ_ -normalized SVD, captures the second-order remainder of _∥A∥_ tr _,νX ×νY_ around _µ_ , and passes automatically to arbitrary subsets of singular modes. 

**Lemma 2.1** (Polar trace-norm identity, first variation, and mode pinching) **.** _Let µ_ = _µX × µY ∈_ ∆( _X × Y_ ) _be full-support, let A ∈_ R<sup>_X×Y_</sup> _have rank m_ = rankR( _A_ ) _≥_ 1 _with µ-normalized SVD A_ ( _x, y_ ) =<sup>∑︁</sup><sup>_m_</sup> _i_ =1<sup>_σiai_(</sup><sup>_x_)</sup><sup>_bi_(</sup><sup>_y_)</sup><sup>_,andsetτ_:=tr(Σ)=</sup><sup>_∥A∥_tr</sup><sup>_,µ,ℓX_(</sup><sup>_x_):=∑︁</sup> _i_<sup>_m_</sup> =1<sup>_σiai_(</sup><sup>_x_)2</sup><sup>_,and_</sup> _ℓY_ ( _y_ ) :=<sup>∑︁</sup><sup>_m_</sup> _i_ =1<sup>_σibi_(</sup><sup>_y_)2</sup><sup>_._</sup> 

- _(1) For all_ ( _νX , νY_ ) _∈_ ∆( _X_ ) _×_ ∆( _Y_ ) _, we have ∥A∥_ tr _,νX ×νY_ = _∥PX_ ( _νX_ )<sup>1</sup><sup>_/_2</sup> Σ<sup>_−_1</sup> _PY_ ( _νY_ )<sup>1</sup><sup>_/_2</sup> _∥S_ 1 _, and the leverage-centered trace defect_ 



<!-- Start of picture text -->
DA,µ ( νX , νY  ) := 1 2 E νX [ ℓX ] + 1 2 E νY  [ ℓY  ]  −∥A∥ tr ,νX ×νY<br><!-- End of picture text -->

_satisfies DA,µ_ ( _νX , νY_ ) _≥_ 0 _, DA,µ_ ( _νX , µY_ ) = _D_ sr( _PX_ ( _νX_ ) _∥_ Σ<sup>2</sup> ) _, and DA,µ_ ( _µX , νY_ ) = _D_ sr( _PY_ ( _νY_ ) _∥_ Σ<sup>2</sup> ) _. Furthermore, ℓX , ℓY , D_ sr( _PX_ ( _νX_ ) _∥_ Σ<sup>2</sup> ) _, and D_ sr( _PY_ ( _νY_ ) _∥_ Σ<sup>2</sup> ) _do not depend on the choice of µ-normalized SVD, and_ ( _A, µ_ ) _is B-Bregman regular if and only if_ ( _A_<sup>_⊤_</sup> _, µY × µX_ ) _is._ 

- _(2) For every h ∈_ R<sup>_X_</sup> _satisfying_<sup>∑︁</sup> _x∈X_<sup>_h_(</sup><sup>_x_) = 0</sup><sup>_,_</sup> 



<!-- Start of picture text -->
∥A∥ tr , ( µX + ηh ) ×µY − τ<br>lim = 1 ∑︂ h ( x ) ℓX ( x ) ,<br>η→ 0 η 2<br>x∈X<br><!-- End of picture text -->

_and symmetrically for perturbations of µY ._ 

7 

- _(3) The function Q ↦→_ tr( _Q_<sup>1</sup><sup>_/_2</sup> ) _is concave on_ S<sup>_m_</sup> +<sup>_.Consequently,if_(</sup><sup>_A, µ_)</sup><sup>_isB-Bregmanregular,_</sup> _then for every nonempty subset J ⊆_ [ _m_ ] _the submatrix AJ_ ( _x, y_ ) :=<sup>∑︁</sup> _i∈J_<sup>_σiai_(</sup><sup>_x_)</sup><sup>_bi_(</sup><sup>_y_)</sup><sup>_hasrank_</sup> _|J| and is also B-Bregman regular under µ._ 

_Proof._ For part (1), let _VX ∈_ R<sup>_X×m_</sup> and _VY ∈_ R<sup>_Y ×m_</sup> have rows _νX_ ( _x_ )<sup>1</sup><sup>_/_2</sup> (Σ _a_ ( _x_ ))<sup>_⊤_</sup> and _νY_ ( _y_ )<sup>1</sup><sup>_/_2</sup> (Σ _b_ ( _y_ ))<sup>_⊤_</sup> , so diag( _νX_<sup>1</sup><sup>_/_2)</sup><sup>_A_diag(</sup><sup>_ν_</sup> _Y_<sup>1</sup><sup>_/_2</sup> ) = _VX_ Σ<sup>_−_1</sup> _VY_<sup>_⊤_,</sup><sup>_V_</sup> _X_<sup>_⊤VX_=</sup><sup>_PX_(</sup><sup>_νX_),and</sup><sup>_V_</sup> _Y_<sup>_⊤VY_=</sup><sup>_PY_(</sup><sup>_νY_).</sup> Since _∥VX w∥_ 2 = _∥PX_ ( _νX_ )<sup>1</sup><sup>_/_2</sup> _w∥_ 2 for all _w ∈_ R<sup>_m_</sup> and _m ≤_ min( _|X|, |Y |_ ), the linear isometry _PX_ ( _νX_ )<sup>1</sup><sup>_/_2</sup> _w ↦→ VX w_ on range( _PX_ ( _νX_ )<sup>1</sup><sup>_/_2</sup> ) extends to a matrix _QX ∈_ R<sup>_X×m_</sup> with orthonormal columns satisfying _VX_ = _QX PX_ ( _νX_ )<sup>1</sup><sup>_/_2</sup> , and similarly _VY_ = _QY PY_ ( _νY_ )<sup>1</sup><sup>_/_2</sup> with _Q_<sup>_⊤_</sup> _Y_<sup>_QY_=</sup><sup>_Im_.</sup> Because left- and right-multiplication by matrices with orthonormal columns preserves singular values, _∥A∥_ tr _,νX ×νY_ = _∥M ∥S_ 1 for _M_ := _PX_ ( _νX_ )<sup>1</sup><sup>_/_2</sup> Σ<sup>_−_1</sup> _PY_ ( _νY_ )<sup>1</sup><sup>_/_2</sup> . Writing an SVD _M_ = _U_ 0 _S_ 0 _W_ 0<sup>_⊤_</sup> with orthogonal _U_ 0 _, W_ 0 _∈_ R<sup>_m×m_</sup> , Cauchy–Schwarz and AM–GM give 



<!-- Start of picture text -->
∥M ∥S 1 = ⟨︁ U 0 ⊤ PX ( νX )1 / 2Σ − 1 / 2 , W ⊤ 0 PY ( νY )1 / 2Σ − 1 / 2⟩︁ F<br>≤ 1 F + 1 F = 1 2 E νX [ ℓX ] + 1 2 E νY  [ ℓY  ] ,<br>2⃦⃦ PX ( νX )1 / 2Σ − 1 / 2⃦⃦ 2 2⃦⃦ Σ − 1 / 2 PY  ( νY  )1 / 2⃦⃦ 2<br><!-- End of picture text -->

so _DA,µ_ ( _νX , νY_ ) _≥_ 0. Evaluating at _νY_ = _µY_ , where _PY_ ( _µY_ ) = Σ<sup>2</sup> and E _µY_ [ _ℓY_ ] = _τ_ , yields _∥A∥_ tr _,νX ×µY_ = tr( _PX_ ( _νX_ )<sup>1</sup><sup>_/_2</sup> ) and _DA,µ_ ( _νX , µY_ ) = _D_ sr( _PX_ ( _νX_ ) _∥_ Σ<sup>2</sup> ). Moreover, writing _MA_ := diag( _µ_<sup>1</sup> _X_<sup>_/_2)</sup><sup>_A_diag(</sup><sup>_µ_1</sup> _Y_<sup>_/_2),wehave((</sup><sup>_MAM_</sup> _A_<sup>_⊤_)1</sup><sup>_/_2)</sup><sup>_x,x_=</sup><sup>_µX_(</sup><sup>_x_)</sup><sup>_ℓX_(</sup><sup>_x_),showingthat</sup><sup>_ℓX_andhence</sup> _D_ sr( _PX_ ( _νX_ ) _∥_ Σ<sup>2</sup> ) =<sup><u>1</u></sup> 2<sup>_τ_+</sup><sup><u>1</u></sup> 2<sup>E</sup><sup>_νX_[</sup><sup>_ℓX_]</sup><sup>_−∥A∥_tr</sup><sup>_,νX×µY_arebasis-invariant,andtranspositionexchanges</sup> _X_ and _Y_ . 

For part (2), since _µX_ is full-support, _νη_ := _µX_ + _ηh_ lies in ∆( _X_ ) for small _|η|_ . Let _R_ := _PX_ ( _νη_ )<sup>1</sup><sup>_/_2</sup> have orthonormal eigenpairs ( _λj, qj_ ) with _λj ≥_ 0. Evaluating _R_ ( _R −_ Σ) + ( _R −_ Σ)Σ = _PX_ ( _νη_ ) _−_ Σ<sup>2</sup> between _qj_ and the _k_ -th standard basis vector _ek_ gives ( _λj_ + _σk_ ) _qj_<sup>_⊤_(</sup><sup>_R −_Σ)</sup><sup>_ek_=</sup><sup>_q_</sup> _j_<sup>_⊤_(</sup><sup>_PX_(</sup><sup>_νη_)</sup><sup>_−_Σ2)</sup><sup>_ek_,</sup> whence _∥R −_ Σ _∥F ≤ σm_<sup>_−_1</sup><sup>_∥PX_(</sup><sup>_νη_)</sup><sup>_−_Σ2</sup><sup>_∥F_=</sup><sup>_O_(</sup><sup>_|η|_).</sup> Thus _D_ sr( _PX_ ( _νη_ ) _∥_ Σ<sup>2</sup> ) = <u>12</u><sup>_∥_Σ</sup><sup>_−_1</sup><sup>_/_2(</sup><sup>_R−_</sup> = <u>1</u> Σ) _∥_<sup>2</sup> _F_ = _O_ ( _η_<sup>2</sup> ), and therefore _∥A∥_ tr _,νη×µY − τ_ 2<sup>_η_∑︁</sup> _x∈X_<sup>_h_(</sup><sup>_x_)</sup><sup>_ℓX_(</sup><sup>_x_)</sup><sup>_−D_sr(</sup><sup>_PX_(</sup><sup>_νη_)</sup><sup>_∥_Σ2)=</sup> <u>12</u><sup>_η_∑︁</sup> _x∈X_<sup>_h_(</sup><sup>_x_)</sup><sup>_ℓX_(</sup><sup>_x_) +</sup><sup>_O_(</sup><sup>_η_2).</sup> 

For part (3), let _Q_ 1 _, Q_ 2 _∈_ S<sup>_m_</sup> +<sup>,set</sup> _Q_ :=<sup><u>1</u></sup> 2<sup>(</sup><sup>_Q_1+</sup><sup>_Q_2),andfor</sup><sup>_η>_0put</sup><sup>_Tη_:=</sup> _Q_ + _ηIm ≻_ 0. Expanding<sup><u>1</u></sup> 2<sup>_∥T −_</sup> _η_<sup>1</sup><sup>_/_4</sup> ( _Q_<sup>1</sup> _j_<sup>_/_2</sup> _− Tη_<sup>1</sup><sup>_/_2</sup> ) _∥_<sup>2</sup> _F_<sup>_≥_0givestr(</sup><sup>_Q_1</sup> _j_<sup>_/_2</sup> ) _≤_<sup><u>1</u></sup> 2<sup>tr(</sup><sup>_T_1</sup> _η_<sup>_/_2</sup> ) +<sup><u>1</u></sup> 2<sup>tr(</sup><sup>_T −_</sup> _η_<sup>1</sup><sup>_/_2</sup> _Qj_ ) for _j ∈{_ 1 _,_ 2 _}_ . Averaging over _j ∈{_ 1 _,_ 2 _}_ , observing that tr( _Tη_<sup>_−_1</sup><sup>_/_2</sup> _Q_ ) _≤_ tr( _Tη_<sup>1</sup><sup>_/_2</sup> ), and letting _η ↓_ 0 yields midpoint concavity, hence concavity by continuity on S<sup>_m_</sup> +<sup>.Nowlet</sup><sup>_UJ_bethediagonalsignmatrixwith+1on</sup> _J_ and _−_ 1 on _J_<sup>_c_</sup> := [ _m_ ] _\ J_ . For _P_ := _PX_ ( _νX_ ), the block-diagonal average _P_ :=<sup><u>1</u></sup> 2<sup>(</sup><sup>_P_+</sup><sup>_UJPUJ_) =</sup> _PJ,J ⊕ PJ c,J c_ satisfies tr( _P_<sup>~~1~~</sup><sup>_/_2</sup> ) _≥_ tr( _P_<sup>1</sup><sup>_/_2</sup> ) and tr(Σ<sup>_−_1</sup> _P_ ) = tr(Σ<sup>_−_1</sup> _P_ ), so 



<!-- Start of picture text -->
D sr(︁ PJ,J ∥ Σ J 2 )︁ ≤ D sr( P ∥ Σ 2)︁ ≤ D sr(︁ P ∥ Σ2)︁ ≤ B D KL( νX ∥µX ) ,<br><!-- End of picture text -->

and the same bound holds on _Y_ ; since _{ai}i∈J_ and _{bi}i∈J_ remain orthonormal in _L_<sup>2</sup> ( _µX_ ) and _L_<sup>2</sup> ( _µY_ ) with _σi >_ 0, _AJ_ has rank _|J| ≥_ 1 with _µ_ -normalized SVD<sup>∑︁</sup> _i∈J_<sup>_σiai_(</sup><sup>_x_)</sup><sup>_bi_(</sup><sup>_y_).</sup> 

Combining _B_ -Bregman regularity with the Donsker–Varadhan variational formula (2.1) yields exponential concentration, variance bounds, cubic Bessel inequalities, and Bures-type trace perturbation bounds for quadratic forms in the singular vectors. 

**Lemma 2.2** (Quadratic MGF, cubic Bessel, and Bures trace bounds) **.** _Let µ_ = _µX × µY ∈_ ∆( _X × Y_ ) _be full-support, and let A_ ( _x, y_ ) =<sup>∑︁</sup><sup>_m_</sup> _i_ =1<sup>_σiai_(</sup><sup>_x_)</sup><sup>_bi_(</sup><sup>_y_)</sup><sup>_(m ≥_1</sup><sup>_)beaµ-normalizedSVDsuchthat_(</sup><sup>_A, µ_)</sup> _is B-Bregman regular (B >_ 0 _)._ 

8 

- _(1) For every R ∈_ S<sup>_m_</sup> _satisfying Im − R ≻_ 0 _,_ 



<!-- Start of picture text -->
a ( x ) ⊤ Σ 1 / 2 R Σ 1 / 2 a ( x )  − tr(Σ R ) 1<br>ln E x∼µX exp ≤ (︁Σ R 2( Im − R ) − 1)︁ .<br>2 B 2 B tr<br>[︄ (︄ )︄]︄<br><!-- End of picture text -->

_In particular, for every Q ∈_ S<sup>_m_</sup> +<sup>_withQ⪯Imandeveryt≥_0</sup><sup>_,µX_(</sup><sup>_a⊤Qa≥_2 tr(</sup><sup>_Q_) +</sup><sup>_t_)</sup><sup>_≤_</sup> _e_<sup>_−σmt/_(4</sup><sup>_B_)</sup> _._ 

- _(2) Every H ∈_ S<sup>_m_</sup> _obeys_ Var _µX_ ( _a_<sup>_⊤_</sup> _Ha_ ) _≤_ 2 _B_<sup>∑︁</sup><sup>_m_</sup> _i,j_ =1 _σσi_ + _iσσjj_<sup>_H_</sup> _i,j_<sup>2</sup><sup>_≤_4</sup><sup>_Bσ_</sup> _m_<sup>_−_1</sup><sup>_∥H∥_2</sup> _F_<sup>_.Byduality,every_</sup> _centered function f_ : _X →_ R _(_ E _µX_ [ _f_ ] = 0 _) satisfies_<sup>∑︁</sup><sup>_m_</sup> _i,j_ =1 _σσi_ + _iσσjj_<sup>(E</sup><sup>_µX_[</sup><sup>_faiaj_])2</sup><sup>_≤_2</sup><sup>_B_E</sup><sup>_µX_[</sup><sup>_f_2]</sup><sup>_,_</sup> _and every function f_ : _X →_ R _satisfies_ 



<!-- Start of picture text -->
m m<br>∑︂ σiσj (︁E µX [ faiaj ])︁2 ≤ 8 Bσ 1 E µX [ f 2] + 2(︁E µX [ f ])︁2 ∑︂ σi 2 .<br>i,j =1 i =1<br><!-- End of picture text -->

- _(3) For every νX ∈_ ∆( _X_ ) _with dX_ := _D_ KL( _νX ∥µX_ ) _and every H ∈_ S<sup>_m_</sup> _,_ 



<!-- Start of picture text -->
tr(︁ H ( GX ( νX )  − Σ))︁⃓⃓ ≤ 2 √ 2  σ 1 BdX ∥H∥F + 2 BdX ∥H∥ op .<br><!-- End of picture text -->

_All three assertions hold symmetrically for_ ( _Y, µY , b, GY_ ) _._ 

_Proof._ For part (1), let _F_ ( _x_ ) := (2 _B_ )<sup>_−_1</sup> ( _a_ ( _x_ )<sup>_⊤_</sup> Σ<sup>1</sup><sup>_/_2</sup> _R_ Σ<sup>1</sup><sup>_/_2</sup> _a_ ( _x_ ) _−_ tr(Σ _R_ )). Given _νX ∈_ ∆( _X_ ), define _U_ := Σ<sup>_−_1</sup><sup>_/_2</sup> ( _PX_ ( _νX_ )<sup>1</sup><sup>_/_2</sup> _−_ Σ), so _∥U ∥_<sup>2</sup> _F_<sup>= 2</sup><sup>_D_sr(</sup><sup>_PX_(</sup><sup>_νX_)</sup><sup>_∥_Σ2)</sup><sup>_≤_2</sup><sup>_B D_KL(</sup><sup>_νX∥µX_)and</sup><sup>_GX_(</sup><sup>_νX_)</sup><sup>_−_Σ =</sup> ( _U_ + Σ<sup>1</sup><sup>_/_2</sup> )( _U_<sup>_⊤_</sup> + Σ<sup>1</sup><sup>_/_2</sup> ) _−_ Σ = _UU_<sup>_⊤_</sup> + _U_ Σ<sup>1</sup><sup>_/_2</sup> + Σ<sup>1</sup><sup>_/_2</sup> _U_<sup>_⊤_</sup> . Completing the square in Frobenius norm gives 



<!-- Start of picture text -->
2 B (︁E νX [ F ]  − D KL( νX ∥µX ))︁ ≤ tr(︁ R ( UU ⊤ +  U Σ1 / 2 + Σ1 / 2 U ⊤ ))︁ −∥U ∥F 2<br>=  − ⃦⃦ ( Im − R ) 1 / 2 U − ( Im − R ) − 1 / 2 R Σ 1 / 2⃦⃦ F 2 + tr (︁Σ R 2( Im − R ) − 1)︁<br>≤ tr(︁Σ R 2( Im − R ) − 1)︁ ,<br><!-- End of picture text -->

and (2.1) yields the moment generating function bound. Taking _R_ :=<sup><u>1</u></sup> 2<sup>_σm_Σ</sup><sup>_−_1</sup><sup>_/_2</sup><sup>_Q_Σ</sup><sup>_−_1</sup><sup>_/_2</sup><sup>_⪯_</sup> 2<sup><u>1</u></sup><sup>_Im_,</sup> where _R_<sup>2</sup> ( _Im − R_ )<sup>_−_1</sup> _⪯ R_ and tr(Σ _R_ ) =<sup><u>1</u></sup> 2<sup>_σm_tr(</sup><sup>_Q_),givesE</sup><sup>_µX_[exp(</sup><sup>_<u>σ</u>_</sup> 4 _B_<sup>_<u>m</u>_(</sup><sup>_a⊤Qa −_2 tr(</sup><sup>_Q_)))]</sup><sup>_≤_1,and</sup> Markov’s inequality yields the tail bound. 

For part (2), fix _H ∈_ S<sup>_m_</sup> and set _Z_ := _a_<sup>_⊤_</sup> _Ha −_ tr( _H_ ), which has _µX_ -mean 0. Applying part (1) at _Rt_ := 2 _Bt_ Σ<sup>_−_1</sup><sup>_/_2</sup> _H_ Σ<sup>_−_1</sup><sup>_/_2</sup> for small _|t| >_ 0 gives<sup><u>1</u></sup> 2<sup>_t_2 E</sup><sup>_µX_[</sup><sup>_Z_2] +</sup><sup>_o_(</sup><sup>_t_2)=ln E</sup><sup>_µX_[</sup><sup>_etZ_]</sup><sup>_≤_</sup> 2 _Bt_<sup>2</sup> tr( _H_ Σ<sup>_−_1</sup> _H_ ) + _O_ ( _|t|_<sup>3</sup> ). Dividing by _t_<sup>2</sup> , sending _t →_ 0, and averaging over _i ↔ j_ gives the variance bound. When E _µX_ [ _f_ ] = 0, testing _Hi,j_ := _σσi_ + _iσσjj_<sup>E</sup><sup>_µX_[</sup><sup>_faiaj_]gives</sup> 



<!-- Start of picture text -->
m<br>σiσj<br>Q := ∑︂ (︁E µX [ faiaj ])︁2 = E µX [ fZ ] ≤∥f ∥L 2( µX )(2 BQ )1 / 2 ,<br>σi  +  σj<br>i,j =1<br><!-- End of picture text -->

so _Q ≤_ 2 _B_ E _µX_ [ _f_<sup>2</sup> ]. For an arbitrary _f_ , decomposing _f_ = ( _f − f_<sup>¯</sup> ) + _f_<sup>¯</sup> with _f_<sup>¯</sup> := E _µX_ [ _f_ ] and using ( _u_ + _v_ )<sup>2</sup> _≤_ 2 _u_<sup>2</sup> + 2 _v_<sup>2</sup> , _σiσj ≤_ 2 _σ_ 1 _σσi_ + _iσσjj_<sup>,andE</sup><sup>_µX_[ ¯</sup><sup>_faiaj_] =</sup><sup>_fδ_¯</sup><sup>_ij_givestheuncenteredbound.</sup> For part (3), with _U_ = Σ<sup>_−_1</sup><sup>_/_2</sup> ( _PX_ ( _νX_ )<sup>1</sup><sup>_/_2</sup> _−_ Σ) satisfying _∥U ∥_<sup>2</sup> _F_<sup>_≤_2</sup><sup>_BdX_,Cauchy–Schwarzgives</sup> 



<!-- Start of picture text -->
tr(︁ H ( GX ( νX )  − Σ))︁⃓⃓ = 2 tr(Σ 1 / 2 HU ) + tr( HUU ⊤ ) ≤ 2 √ 2  σ 1 BdX ∥H∥F + 2 BdX ∥H∥ op .<br><!-- End of picture text -->

9 

### **2.3 One-Sided Kullback–Leibler Stability** 

Even when a doubly-centered matrix _A_ satisfies only an upper bound on E _νX ×νY_ [ _A_ ] in terms of KL divergence, testing against complementary densities ( _M − g_ ) _µX /_ ( _M −_ E _µX_ [ _g_ ]) controls negative expectations weighted by bounded functions _g_ : _X →_ [0 _, M_ ]. We record this reflection principle together with operator-norm, sub-Gaussian projection, and row-average bounds. 

**Lemma 2.3** (Consequences of one-sided KL stability) **.** _Let µ_ = _µX ×µY ∈_ ∆( _X ×Y_ ) _be full-support, let κ_ + _, M∞ >_ 0 _, and suppose A ∈_ [ _−M∞, M∞_ ]<sup>_X×Y_</sup> _is µ-doubly centered (_ E _x∼µX_ [ _A_ ( _x, y_ )] = 0 _for all y ∈ Y and_ E _y∼µY_ [ _A_ ( _x, y_ )] = 0 _for all x ∈ X) and satisfies_ 



<!-- Start of picture text -->
E νX ×νY  [ A ] ≤ κ +(︁ D KL( νX ∥µX ) +  D KL( νY ∥µY  ))︁ ∀ ( νX , νY  )  ∈ ∆( X )  ×  ∆( Y  ) . (2.3)<br><!-- End of picture text -->

_(1) For every M >_ 0 _, every g_ : _X →_ [0 _, M_ ] _with Zg_ := E _µX_ [ _g_ ] _< M , and every νY ∈_ ∆( _Y_ ) _,_ 



<!-- Start of picture text -->
E( x,y ) ∼µX ×νY [︁ g ( x )( −A ( x, y ))]︁ ≤ κ +(︁ Zg  + ( M − Zg )  D KL( νY ∥µY  ))︁<br>≤ κ +(︁ Zg  +  M D KL( νY ∥µY  ))︁ .<br><!-- End of picture text -->

_Consequently, for any g_ : _X →_ [0 _, M_ ] _, the column profile f_ ( _y_ ) := E _x∼µX_ [ _g_ ( _x_ ) _A_ ( _x, y_ )] _vanishes identically if Zg ∈{_ 0 _, M } and satisfies_ 



<!-- Start of picture text -->
− t − κ + Zg<br>µY  ( −f ≥ t )  ≤ exp(︂ )︂ ( ∀t > κ + Zg ) ,<br>κ + M<br>− t − κ + Zg  ln( M/Zg )<br>µY  ( f ≥ t )  ≤ exp(︂ )︂ ( Zg ∈ (0 , M ) , ∀t > κ + Zg  ln( M/Zg )) ,<br>κ + Zg<br>t<br>−<br>µY  ( |f | ≥ t )  ≤ 2 exp ( ∀t ≥ 2 κ + M ) .<br>(︂ )︂<br>2 κ + M<br><!-- End of picture text -->

- _(2) We have ∥A∥_ op _,µ ≤ κ_ + _. Moreover, for every unit_ _<u>function g</u> ∈ L_<sup>2</sup> <u>(</u> _<u>µY</u>_ ) _, setting h_ ( _x_ ) := E _y∼µY_ [ _A_ ( _x, y_ ) _g_ ( _y_ )] _, we have |_ E _νX_ [ _h_ ] _| ≤_ ~~√~~ 2 _M∞κ_ +( _D_ KL( _νX ∥µX_ ) + _e_<sup>_<u>−</u>_</sup><sup><u>1</u></sup> ) _for all νX ∈_ ∆( _X_ ) _and µX_ (︁ _h_ 2 _>_ 2 _M∞κ_ +( _u_ + _e−_ 1))︁ _≤_ 2 _e−u for all u ≥_ 0 _._ 

- _(3) When M∞_ = 4 _, for every νX ∈_ ∆( _X_ ) _, every d ≥ D_ KL( _νX ∥µX_ ) _, and every L >_ 0 _satisfying_ 4 _e_<sup>_−L_</sup> _≤ t∗_ := _κ_ +( _d_ + _L_ ) _, the average A_<sup>¯</sup> _νX_ ( _y_ ) := E _x∼νX_ [ _A_ ( _x, y_ )] _obeys_ 



<!-- Start of picture text -->
∥A ¯ νX ∥L 1( µY  ) ≤ 4 t∗, (  A ¯ νX )+ 2 L 2 ( µY  ) ≤ 2 t ∗ 2 + 16 e−L, ∥A ¯ νX ∥ 2 L 2 ( µY  ) ≤ 16 t∗.<br><!-- End of picture text -->

_Proof._ For part (1), when _Zg < M_ the distribution _ν−_ ( _x_ ) :=<sup>_M_</sup> _M_<sup>_−_</sup> _−_<sup>_<u>g</u>_</sup> _Z_<sup><u>(</u></sup><sup>_x_</sup> _g_<sup><u>)</u></sup><sup>_µX_(</sup><sup>_x_)satisfies</sup> 



<!-- Start of picture text -->
Var µX ( g ) g Zg<br>D KL( ν−∥µX ) ≤ ,<br>( M − Zg ) 2 ≤ ( MZ M − g − Zg Z ) 22 = M − Zg<br><!-- End of picture text -->

where we used ln _s ≤ s −_ 1 and _g_<sup>2</sup> _≤ Mg_ . Because E _x∼µX_ [ _A_ ( _x, y_ )] = 0, we have E _µX ×νY_ [ _g_ ( _−A_ )] = ( _M − Zg_ )E _ν−×νY_ [ _A_ ], and (2.3) gives the reflection bound. If _Zg ∈{_ 0 _, M }_ , then 0 _≤ g ≤ M_ and full support of _µX_ force _g ≡_ 0 or _g ≡ M_ , so _f ≡_ 0 by E _x∼µX_ [ _A_ ( _x, y_ )] = 0, making the first and third tail bounds immediate since the thresholds are positive. For _Zg ∈_ (0 _, M_ ), conditioning _µY_ on _{−f ≥ t}_ gives the lower tail bound, while testing _νX_ := _Zg_<sup>_−_1</sup><sup>_gµX_(with</sup><sup>_D_KL(</sup><sup>_νX∥µX_)</sup><sup>_≤_ln(</sup><sup>_M/Zg_))</sup> against _µ_<sup>[</sup> _Y_<sup>_{f≥t}_]</sup> in (2.3) gives the upper tail bound; for _t ≥_ 2 _κ_ + _M_ , both _κ_ + _Zg_ and _κ_ + _Zg_ ln( _M/Zg_ ) _≤ κ_ + _Me_<sup>_−_1</sup> are strictly less than<sup><u>1</u></sup> 2<sup>_t_,givingthetwo-sidedbound.</sup> 

10 

For part (2), pick unit functions _f_ 1 _∈ L_<sup>2</sup> ( _µX_ ) and _g_ 1 _∈ L_<sup>2</sup> ( _µY_ ) achieving _∥A∥_ op _,µ_ = E _µ_ [ _f_ 1 _Ag_ 1], and put _f_ 0 := _f_ 1 _−_ E _µX_ [ _f_ 1] and _g_ 0 := _g_ 1 _−_ E _µY_ [ _g_ 1]. Testing (1+ _ηf_ 0) _µX ×_ (1+ _ηg_ 0) _µY_ in (2.3) as _η ↓_ 0 yields _η_<sup>2</sup> _∥A∥_ op _,µ ≤_ 2<sup><u>1</u></sup><sup>_κ_+</sup><sup>_η_2(</sup><sup>_∥f_0</sup><sup>_∥_</sup> _L_<sup>22 +</sup><sup>_∥g_0</sup><sup>_∥_2</sup> _L_<sup>2)+</sup><sup>_o_(</sup><sup>_η_2)</sup><sup>_≤κ_+</sup><sup>_η_2 +</sup><sup>_o_(</sup><sup>_η_2), proving</sup><sup>_∥A∥_op</sup><sup>_,µ≤κ_+.Next, for</sup> fixed _νX ∈_ ∆( _X_ ), set _φ_ ( _y_ ) := E _νX_ [ _A_ ( _·, y_ )] _∈_ [ _−M∞, M∞_ ] and _K_ := _κ_ +( _D_ KL( _νX ∥µX_ ) + _e_<sup>_−_1</sup> ). Every event _E ⊆ Y_ of measure _q_ := _µY_ ( _E_ ) _∈_ (0 _,_ 1) obeys E _µY_ [ _φ_ **1** _E_ ] = _q_ E _νX ×µ_ [ _YE_ ]<sup>[</sup><sup>_A_]</sup><sup>_≤κ_+(</sup><sup>_qD_KL(</sup><sup>_νX∥µX_)+</sup> _q_ ln(1 _/q_ )) _≤ K_ ; applying the same to _Y \ E_ since E _µY_ [ _φ_ ] = 0 gives _|_ E _µY_ [ _φ_ **1** _E_ ] _| ≤ K_ for all _E ⊆ Y_ . For any nonnegative _g_ ˜ _∈ L_<sup>2</sup> ( _µY_ ) with _Sg_ ˜ := _∥g_ ˜ _∥L_ 2( _µY_ ) _>_ 0, setting _T_ 0 := 2<sup><u>1</u></sup><sup>_Sg_˜</sup> ~~√~~ _M∞/K_ and using ( _v − T_ 0)+ _≤_ 4 _<u>vT</u>_<sup>2</sup> 0<sup>gives</sup> 



<!-- Start of picture text -->
E µY  [ φg ˜] ≤ K dt  + M∞µY  (˜ g > t )  dt = T 0 K  +  M∞ E µY [︁(˜ g − T 0)+]︁ ≤ Sg ˜ √ M∞K.<br>∫︂0 T 0 ∫︂ T∞ 0<br><!-- End of picture text -->

Decomposing _g_ = _g_ + _− g−_ with _<u>∥g</u>_ + _<u>∥L</u>_ 2 + _<u>∥g−∥L</u>_ 2 _≤_ _~~√~~_ 2 yields _|_ E _νX_ [ _h_ ] _|_ = _|_ E _µY_ [ _φg_ ] _| ≤_<sup>_~~√~~_</sup> 2 _M∞K_ , and conditioning on _{±h >_ ~~√~~ 2 _M∞κ_ +( _u_ + _e_<sup>_<u>−</u>_</sup><sup><u>1</u></sup> ) _}_ gives the tail bound. For part (3), set _F_ := _{y ∈ Y_ : _A_<sup>¯</sup> _νX_ ( _y_ ) _≥ t∗}_ . Testing _νX × µ_<sup>[</sup> _Y_<sup>_F_]</sup> in (2.3) when _µY_ ( _F_ ) _>_ 0 gives _t∗ ≤ κ_ +( _d_ + ln(1 _/µY_ ( _F_ ))), so _µY_ ( _F_ ) _≤ e_<sup>_−L_</sup> . Since E _µY_ [ _A_<sup>¯</sup> _νX_ ] = 0 and _|A_<sup>¯</sup> _νX | ≤_ 4, we obtain 



<!-- Start of picture text -->
E µY [︁( ¯ AνX ) − ]︁ = E µY [︁( ¯ AνX )+]︁ ≤ t∗ + 4 µY  ( F ) ≤ t∗ + 4 e−L ≤ 2 t∗,<br><!-- End of picture text -->

which implies _∥A_<sup>¯</sup> _νX ∥L_ 1 _≤_ 4 _t∗_ , _∥_ ( _A_<sup>¯</sup> _νX_ )+ _∥_<sup>2</sup> _L_<sup>2</sup><sup>_≤t∗_E[(</sup><sup>_A_¯</sup><sup>_νX_)+] + 16</sup><sup>_µY_(</sup><sup>_F_)</sup><sup>_≤_2</sup><sup>_t_</sup> _∗_<sup>2+ 16</sup><sup>_e−L_,</sup><sup>_∥_(</sup><sup>_A_¯</sup><sup>_ν_</sup> _X_<sup>)</sup><sup>_−∥_2</sup> _L_<sup>2</sup><sup>_≤_</sup> 4E[( _A_<sup>¯</sup> _νX_ ) _−_ ] _≤_ 8 _t∗_ , and _∥A_<sup>¯</sup> _νX ∥_<sup>2</sup> _L_<sup>2</sup><sup>_≤_min(16</sup><sup>_,_2</sup><sup>_t_</sup> _∗_<sup>2+ 12</sup><sup>_t∗_)</sup><sup>_≤_16</sup><sup>_t∗_.</sup> 

## **3 Variational Reduction to Biased KL-Stable Sign Matrices** 

Throughout Sections 3–6, we fix the exponent improvement and high-rank threshold 



<!-- Start of picture text -->
ε := 5  ×  10 − 6 , R 0 := ⌈︁ e 4 × 106 ⌉︁ , B 0 := r 3 ε , κ + := r − 1 / 2+ ε . (3.1)<br><!-- End of picture text -->

Notice that for every integer _r ≥ R_ 0, putting _t_ := ln _r ≥_ 4 _×_ 10<sup>6</sup> gives _r_<sup>_ε_</sup> = _e_<sup>_εt_</sup> _≥ e_<sup>20</sup> _>_ 2<sup>28</sup> _>_ 2 _._ 68 _×_ 10<sup>8</sup> , and elementary differentiation on [4 _×_ 10<sup>6</sup> _, ∞_ ) gives ln _r <_<sup><u>1</u></sup> 2<sup>_r_0</sup><sup>_._8</sup><sup>_ε_, 2</sup><sup>_._5</sup><sup>_×_1012(ln</sup><sup>_r_)14</sup><sup>_<_</sup> 2<sup><u>1</u></sup><sup>_r_13</sup><sup>_ε_,</sup> and _e_<sup>_−_</sup> 64<sup><u>1</u></sup><sup>_r_2</sup><sup>_ε_</sup> _< r_<sup>_−_108</sup> . The technical core of our argument is the following structural impossibility theorem, proved in Sections 4–6. 

**Theorem 3.1** (Nonexistence of biased KL-stable sign matrices) **.** _Let r ≥ R_ 0 _be an integer. There do not exist finite nonempty sets X, Y , a full-support product distribution µ_ = _µX × µY ∈_ ∆( _X × Y_ ) _, and a sign matrix S ∈{−_ 1 _,_ +1 _}_<sup>_X×Y_</sup> _with_ rankR( _S_ ) _≤ r_ + 1 _such that, setting µ_ 0 := E _µ_ [ _S_ ] _, cX_ ( _x_ ) := E _y∼µY_ [ _S_ ( _x, y_ )] _− µ_ 0 _, cY_ ( _y_ ) := E _x∼µX_ [ _S_ ( _x, y_ )] _− µ_ 0 _, and A_ dc := _S_ dc _,µ, all four of the following hold for every_ ( _νX , νY_ ) _∈_ ∆( _X_ ) _×_ ∆( _Y_ ) _:_ 

- _(1)_ Positive bias: _µ_ 0 _∈_ [3 _r_<sup>_−_1</sup><sup>_._6</sup><sup>_ε_</sup> _,_ 1 _−_ 2 _r_<sup>_−_3</sup><sup>_._2</sup><sup>_ε_</sup> ] _._ 

- _(2)_ Matrix-Bregman regularity: ( _S, µ_ ) _is B_ 0 _-Bregman regular._ 

- _(3)_ Sub-Gaussian marginals: (E _νX_ [ _cX_ ])<sup>2</sup> _≤_ 4 _κ_ + _D_ KL( _νX ∥µX_ ) _and_ (E _νY_ [ _cY_ ])<sup>2</sup> _≤_ 4 _κ_ + _D_ KL( _νY ∥µY_ ) _. (4)_ One-sided KL stability: E _νX ×νY_ [ _A_ dc] _≤ κ_ +(︁ _D_ KL( _νX ∥µX_ ) + _D_ KL( _νY ∥µY_ ))︁ _._ 

Observe that conditions (1)–(4) of Theorem 3.1 are symmetric under transposition ( _X, Y, µX × µY , S_ ) _↦→_ ( _Y, X, µY × µX , S_<sup>_⊤_</sup> ), since ( _S_<sup>_⊤_</sup> )dc _,µY ×µX_ = _A_ dc<sup>_⊤_preservesthesignofE</sup><sup>_ν_</sup> _X_<sup>_×ν_</sup> _Y_<sup>[</sup><sup>_A_dc].</sup> 

11 

### **3.1 Low-Density Rounding, Box Biasing, and Proof of Theorem 1.1** 

We first record a product-measure version of Gaussian hyperplane rounding [11] that finds a 0- monochromatic rectangle of measure exp( _−O_ (<sup>_~~√~~_</sup> _<u>r</u>_ 0 _<u>p</u>_ <u>))</u> in any Boolean matrix of rank at most _r_ 0 and density _p ≤_<sup><u>1</u></sup> 2<sup>,togetherwithaKL-transferestimateacrossproductdistributions.</sup> 

**Lemma 3.2** (Low-density Gaussian hyperplane rounding and KL transfer) **.** 

- _(1) Let π_ = _πX × πY ∈_ ∆( _X × Y_ ) _be full-support, and let M ∈{_ 0 _,_ 1 _}_<sup>_X×Y_</sup> _satisfy_ rankR( _M_ ) _≤ r_ 0 _(r_ 0 _≥_ 1 _) and p_ := E _π_ [ _M_ ] _∈_ [0 _,_<sup><u>1</u></sup> 2<sup>]</sup><sup>_.Then there exists a_0</sup><sup>_-monochromatic rectangle A×B⊆X×Y_</sup> _for M with π_ ( _A × B_ ) _≥_ 16<sup><u>9</u>exp(</sup><sup>_−_240</sup><sup>_~~√~~_</sup> _<u>r</u>_ 0 _<u>p</u>_ <u>)</u> _._ 

- _(2) Let π_<sup>0</sup> = _πX_<sup>0</sup><sup>_×π_</sup> _Y_<sup>0</sup><sup>_∈_∆(</sup><sup>_X×Y_)</sup><sup>_befull-support,letπ_=</sup><sup>_πX×πY∈_∆(</sup><sup>_X×Y_)</sup><sup>_satisfy_</sup> _D_ KL( _π∥π_<sup>0</sup> ) _≤ D_ 0 _(D_ 0 _≥_ 0 _), and let M_ 0 _∈{_ 0 _,_ 1 _}_<sup>_X×Y_</sup> _satisfy_ rankR( _M_ 0) _≤ r_ 0 _(r_ 0 _≥_ 1 _) and_ E _π_ [ _M_ 0] _≤ p_ 0 _≤_<sup><u>1</u></sup> 8<sup>_.Then there exists a_0</sup><sup>_-monochromatic rectangle A×B⊆_supp(</sup><sup>_πX_)</sup><sup>_×_supp(</sup><sup>_πY_)</sup> _for M_ 0 _satisfying_ 



<!-- Start of picture text -->
9<br>π 0 ( A × B ) > (︁ − 2 D 0  − 4  − 480 √ r 0 p 0)︁ .<br>64 exp<br><!-- End of picture text -->

_Proof._ For part (1), initialize ( _X_ 0 _, Y_ 0 _, π_<sup>(0)</sup> ) := ( _X, Y, π_ ). Given full-support _π_<sup>(</sup><sup>_j_)</sup> = _πX_<sup>(</sup><sup>_j_)</sup><sup>_× π_</sup> _Y_<sup>(</sup><sup>_j_)</sup> _∈_ ∆( _Xj × Yj_ ) ( _j ≥_ 0) with _pj_ := E _π_ ( _j_ )[ _M_ ] _≤_ 2<sup>_−j_</sup> _p_ , Cauchy–Schwarz on the singular values <u>1</u> of _M |Xj ×Yj_ gives _sj_ := _∥M |Xj ×Yj ∥_ tr _,π_ ( _j_ ) _≤_<sup>_~~√~~_</sup> _<u>r</u>_ 0 _<u>pj</u> ≤_ 2<sup>_−j/_2</sup><sup>_~~√~~_</sup> _<u>r</u>_ 0 _<u>p</u>_ <u>.</u> Suppose _sj >_ 4<sup>,so</sup><sup>_rj_:=</sup> rankR( _M |Xj ×Yj_ ) _∈_ [1 _, r_ 0] and _pj ∈_ (0 _,_ 2<sup><u>1</u>].Fixa</sup><sup>_π_(</sup><sup>_j_)-normalizedSVD</sup><sup>_M_(</sup><sup>_x, y_) =∑︁</sup> _i_<sup>_r_</sup> =1<sup>_jτifi_(</sup><sup>_x_)</sup><sup>_hi_(</sup><sup>_y_)</sup> on _Xj × Yj_ , and set _ux_ := ( _τi_<sup>1</sup><sup>_/_2</sup> _fi_ ( _x_ ))<sup>_r_</sup> _i_ =1<sup>_j_and</sup><sup>_vy_:=(</sup><sup>_τ_1</sup> _i_<sup>_/_2</sup> _hi_ ( _y_ ))<sup>_r_</sup> _i_ =1<sup>_j_,so</sup><sup>_M_(</sup><sup>_x, y_)=</sup><sup>_⟨ux, vy⟩_and</sup> E _πX_ ( _j_ )<sup>[</sup><sup>_∥ux∥_</sup> 2<sup>2]=E</sup> _πY_<sup>(</sup><sup>_j_)[</sup><sup>_∥vy∥_</sup> 2<sup>2]=</sup><sup>_sj_.</sup> By Markov’s inequality, _X_<sup>_′_</sup> := _{x ∈ Xj_ : _∥ux∥_<sup>2</sup> 2<sup>_≤_10</sup><sup>_sj}_</sup> and _Y_<sup>_′_</sup> := _{y ∈ Yj_ : _∥vy∥_<sup>2</sup> 2<sup>_≤_10</sup><sup>_sj}_satisfy</sup><sup>_π_</sup> _X_<sup>(</sup><sup>_j_)(</sup><sup>_Xj\ X′_)</sup><sup>_<_</sup> 101<sup>and</sup><sup>_π_</sup> _Y_<sup>(</sup><sup>_j_)(</sup><sup>_Yj\ Y′_)</sup><sup>_<_</sup> 101<sup>,whence</sup> _π_<sup>(</sup><sup>_j_)</sup> (( _X_<sup>_′_</sup> _× Y_<sup>_′_</sup> ) _∩ M_<sup>_−_1</sup> <u>(0))</u> _>_ 1 _− pj −_<sup><u>1</u></sup> 5<sup>_≥_</sup> <u>10</u><sup><u>3</u>and</sup><sup>_π_(</sup><sup>_j_)((</sup><sup>_X′ × Y′_)</sup><sup>_∩M−_1(1))</sup><sup>_≤pj_.</sup> Set _T_ 0 := ~~√~~ 10 _sj_ ln 20, so 1 _< T_ 0 _<_<sup>~~√~~</sup> <u>30</u> _<u>sj</u>_ since _sj >_ 4<sup><u>1</u>andln 20</sup><sup>_∈_(2</sup><sup>_,_3).Put</sup><sup>_q_:=¯Φ(</sup><sup>_T_0)</sup><sup>_>_0,</sup> draw _g ∼ γrj_ and, independently of _g_ , mutually independent Bern( _q_ ) bits _{ξx}x∈X ′_ and _{ζy}y∈Y ′_ , and define 



<!-- Start of picture text -->
Xj +1 := {︁ x ∈ X ′ :  ux̸ = 0 , ⟨g, ux⟩≥ T 0 ∥ux∥ 2}︁ ∪ {︁ x ∈ X ′ :  ux = 0 , ξx = 1}︁ ,<br>Yj +1 := {︁ y ∈ Y ′ :  vy̸ = 0 , ⟨g, −vy⟩≥ T 0 ∥vy∥ 2}︁ ∪ {︁ y ∈ Y ′ :  vy = 0 , ζy = 1}︁ .<br><!-- End of picture text -->

When ( _x, y_ ) _∈_ ( _X_<sup>_′_</sup> _× Y_<sup>_′_</sup> ) _∩ M_<sup>_−_1</sup> (0), orthogonality _⟨ux, −vy⟩_ = 0 makes _{x ∈ Xj_ +1 _}_ and _{y ∈ Yj_ +1 _}_ independent of probability _q_ , giving P(( _x, y_ ) _∈ Xj_ +1 _×Yj_ +1) = _q_<sup>2</sup> . When ( _x, y_ ) _∈_ ( _X_<sup>_′_</sup> _×Y_<sup>_′_</sup> ) _∩M_<sup>_−_1</sup> (1), _⟨ux, vy⟩_ = 1 forces _ux, vy̸_ = 0 and _ρ_ := _−_ ( _∥ux∥_ 2 _∥vy∥_ 2)<sup>_−_1</sup> _∈_ [ _−_ 1 _, −δ_ ] with _δ_ := 101 _sj_<sup>.If</sup><sup>_ρ_=</sup><sup>_−_1,</sup> the two halfspaces are disjoint; if _ρ ∈_ ( _−_ 1 _, −δ_ ], writing _⟨g, −vy/∥vy∥_ 2 _⟩_ = _ρZ_ 1 + ~~√~~ 1 _− ρ_<sup>2</sup> _Z_ 2 for independent standard Gaussians _Z_ 1 _, Z_ 2 gives, for all _z ≥ T_ 0, 



<!-- Start of picture text -->
T 0  − ρz 1 + |ρ|<br>√ 1  − ρ 2 ≥ √ 1  −|ρ| T 0 ≥ (1 +  |ρ| ) T 0 ≥ (1 +  δ ) T 0 ,<br><!-- End of picture text -->

and shifting the Gaussian integral gives Φ<sup>¯</sup> ((1 + _δ_ ) _T_ 0) _≤ e_<sup>_−δT_</sup> 0<sup>2</sup> Φ<sup>¯</sup> ( _T_ 0) = 20<sup><u>1</u></sup><sup>_q_(LemmaA.2(1)),whence</sup> P(( _x, y_ ) _∈ Xj_ +1 _× Yj_ +1) _≤_ 20<sup><u>1</u></sup><sup>_q_2.Consequently,</sup> 



<!-- Start of picture text -->
3<br>E[︂ π ( j ) ( Xj +1  × Yj +1)  − 2 π ( j )(︁ ( Xj +1  × Yj +1)  ∩ M − 1 (1))︁ ]︂ > 10 q 2  − 10 1 q 2 = 1 5 q 2 .<br>pj<br><!-- End of picture text -->

12 

Choosing a realization exceeding<sup><u>1</u></sup> 5<sup>_q_2and setting</sup><sup>_π_(</sup><sup>_j_+1):= (</sup><sup>_π_</sup> _X_<sup>(</sup><sup>_j_))[</sup><sup>_Xj_+1]</sup><sup>_×_(</sup><sup>_π_</sup> _Y_<sup>(</sup><sup>_j_))[</sup><sup>_Yj_+1]yields</sup><sup>_pj_+1</sup><sup>_<_</sup><sup><u>1</u></sup> 2<sup>_pj_</sup> and, by the lower tail bound Φ(<sup>¯</sup> _s_ ) _>_ 2<sup><u>1</u></sup> _s_<sup>_ϕ_(</sup><sup>_s_)for</sup><sup>_s ≥_1(LemmaA.2(1)),</sup> 



<!-- Start of picture text -->
1<br>π ( j ) ( Xj +1  × Yj +1) > 1 5 ¯Φ( √ 30 sj ) 2 > 1200 πsj e − 30 sj > e − 70 sj ,<br><!-- End of picture text -->

since 1200 _πsj < e_<sup>40</sup><sup>_sj_</sup> for 40 _sj >_ 10. Because _sj ≤_ 2<sup>_−j/_2</sup><sup>_~~√~~_</sup> _<u>r</u>_ 0 _<u>p</u> →_ 0, the iteration halts at some step _k ≥_ 0 with _sk ≤_<sup><u>1</u></sup> 4<sup>.If</sup><sup>_sk_= 0, take</sup><sup>_A×B_:=</sup><sup>_Xk ×Yk_; if</sup><sup>_sk∈_(0</sup><sup>_,_</sup><sup><u>1</u></sup> 4<sup>], taking</sup><sup>_A_:=</sup><sup>_{x ∈Xk_:</sup><sup>_∥ux∥_</sup> 2<sup>2</sup><sup>_<_1</sup><sup>_}_</sup> and _B_ := _{y ∈ Yk_ : _∥vy∥_ 2<sup>2</sup><sup>_<_1</sup><sup>_}_gives</sup><sup>_π_(</sup><sup>_k_)(</sup><sup>_A × B_)</sup><sup>_≥_(1</sup><sup>_−sk_)2</sup><sup>_≥_</sup> 169<sup>and</sup><sup>_|M_(</sup><sup>_x, y_)</sup><sup>_|_=</sup><sup>_|⟨ux, vy⟩|<_1</sup> on _A × B_ . Summing the geometric series 70<sup>∑︁</sup> _j≥_ 0<sup>2</sup><sup>_−j/_2=70(2 +</sup> _~~√~~_ 2) _<_ 240 yields _π_ ( _A × B_ ) _≥_ 169<sup>exp(</sup><sup>_−_240</sup><sup>_~~√~~_</sup> _<u>r</u>_ 0 _<u>p</u>_ <u>).</u> 

For part (2), write _DX_ := _D_ KL( _πX ∥πX_<sup>0)and</sup><sup>_DY_:=</sup><sup>_D_KL(</sup><sup>_πY ∥π_</sup> _Y_<sup>0),so</sup><sup>_DX_+</sup><sup>_DY_=</sup><sup>_D_KL(</sup><sup>_π∥π_0)</sup><sup>_≤_</sup> _D_ 0. Applying _−u_ ln _u ≤ e_<sup>_−_1</sup> to _u_ = _πX_ ( _x_ ) _/πX_<sup>0(</sup><sup>_x_)on</sup><sup>_{x∈_supp(</sup><sup>_πX_):</sup><sup>_πX_(</sup><sup>_x_)</sup><sup>_<π_</sup> _X_<sup>0(</sup><sup>_x_)</sup><sup>_}_gives</sup> E _πX_ [ln+( _πX /πX_<sup>0)]</sup><sup>_≤DX_+</sup><sup>_e−_1.ByMarkov’sinequality,</sup><sup>_X_0:=</sup><sup>_{x ∈_supp(</sup><sup>_πX_) : ln(</sup><sup>_πX_(</sup><sup>_x_)</sup><sup>_/π_</sup> _X_<sup>0(</sup><sup>_x_))</sup><sup>_≤_</sup> 2 _DX_ + 2 _}_ satisfies _πX_ ( _X_ 0) _≥_ 1 _−_<sup>_<u>D</u>_</sup> 2 _D_<sup>_<u>X</u>_</sup> _X_<sup><u>+</u></sup><sup>_<u>e</u>_</sup> +2<sup>_−_1</sup><sup>_>_</sup> 2<sup><u>1</u>,andsymmetrically</sup><sup>_πY_(</sup><sup>_Y_0)</sup><sup>_>_</sup><sup><u>1</u></sup> 2<sup>atthreshold2</sup><sup>_DY_+ 2.</sup> Under _π_ ˆ := _πX_<sup>[</sup><sup>_X_0]</sup> _× πY_<sup>[</sup><sup>_Y_0]</sup> , we have E _π_ ˆ[ _M_ 0] _≤_ 4 _p_ 0 _≤_ 2<sup><u>1</u>,sopart(1)givesa0-monochromaticrectangle</sup> _A × B ⊆ X_ 0 _× Y_ 0 with _π_ ˆ( _A × B_ ) _≥_ 16<sup><u>9</u>exp(</sup><sup>_−_480</sup><sup>_~~√~~_</sup> _<u>r</u>_ 0 _<u>p</u>_ 0). Since _πX_ ( _x_ ) _πY_ ( _y_ ) _≤ e_<sup>2(</sup><sup>_DX_+</sup><sup>_DY_)+4</sup> _π_<sup>0</sup> ( _x, y_ ) _≤ e_<sup>2</sup><sup>_D_0+4</sup> _π_<sup>0</sup> ( _x, y_ ) on _X_ 0 _× Y_ 0, we obtain _π_<sup>0</sup> ( _A × B_ ) _≥ e_<sup>_−_2</sup><sup>_D_0</sup><sup>_−_4</sup> _π_ ( _A × B_ ) _>_<sup><u>1</u></sup> 4<sup>_e−_2</sup><sup>_D_0</sup><sup>_−_4</sup><sup>_π_ˆ(</sup><sup>_A × B_)</sup><sup>_≥_</sup> 649<sup>exp(</sup><sup>_−_2</sup><sup>_D_0</sup><sup>_−_4</sup><sup>_−_480</sup><sup>_~~√~~_</sup> _<u>r</u>_ 0 _<u>p</u>_ 0). 

Next, starting from any sign matrix _G ∈{−_ 1 _,_ +1 _}_<sup>_X×Y_</sup> of rank at most _r_ + 1 with nonnegative expectation under _π_<sup>0</sup> , we construct a product measure with expectation at least 4 _r_<sup>_−β_</sup> and bounded log-density ratio. 

**Lemma 3.3** (Box-constrained biasing) **.** _Let r ≥_ 2 _be an integer, let β >_ 0 _satisfy r_<sup>_β_</sup> _≥_ 100 _and r_<sup>1</sup><sup>_/_2</sup><sup>_−β_</sup> _≥_ 1 _, let π_<sup>0</sup> = _πX_<sup>0</sup><sup>_× π_</sup> _Y_<sup>0</sup><sup>_∈_∆(</sup><sup>_X× Y_)</sup><sup>_befull-support,andletG∈{−_1</sup><sup>_,_+1</sup><sup>_}X×Ysatisfy_</sup> rankR( _G_ ) _≤ r_ + 1 _and_ E _π_ 0[ _G_ ] _≥_ 0 _. Then there exists ν_<sup>0</sup> = _νX_<sup>0</sup><sup>_× ν_</sup> _Y_<sup>0</sup><sup>_∈_∆(</sup><sup>_X× Y_)</sup><sup>_satisfying_</sup> 



<!-- Start of picture text -->
X ( x ) Y ( y )<br>E ν 0[ G ] ≥ 4  r −β , max max<br>x∈ supp( νX 0 ) ln π ν X 00 ( x ) + y∈ supp( νY 0 ) ln π ν Y 00 ( y ) < 800  r 1 / 2 −β + 4 .<br><!-- End of picture text -->

_Proof._ Put _D_ := 400 _r_<sup>1</sup><sup>_/_2</sup><sup>_−β_</sup> _≥_ 400, and let ( _νX_<sup>1</sup><sup>_, ν_</sup> _Y_<sup>1) minimize the continuous functional</sup><sup>_J_(</sup><sup>_νX, νY_) :=</sup> _−_ E _νX ×νY_ [ _G_ ] +<sup><u>1</u></sup> 4<sup>_r−_1</sup><sup>_/_2</sup><sup>_D_KL(</sup><sup>_νX× νY ∥π_0)overthecompactbox</sup><sup>_{νX∈_∆(</sup><sup>_X_) :</sup><sup>_νX≤eDπ_</sup> _X_<sup>0</sup><sup>_} × {νY∈_</sup> ∆( _Y_ ) : _νY ≤ e_<sup>_D_</sup> _πY_<sup>0</sup><sup>_}_.Set</sup><sup>_ν_1:=</sup><sup>_ν_</sup> _X_<sup>1</sup><sup>_× ν_</sup> _Y_<sup>1.IfE</sup> _ν_<sup>1[</sup><sup>_G_]</sup><sup>_≥_4</sup><sup>_r−β_,then</sup><sup>_ν_0:=</sup><sup>_ν_1alreadysatisfiesboth</sup> bounds. Suppose instead that E _ν_ 1[ _G_ ] _<_ 4 _r_<sup>_−β_</sup> _≤_ 25<sup><u>1</u>.Optimality</sup><sup>_J_(</sup><sup>_ν_</sup> _X_<sup>1</sup><sup>_, ν_</sup> _Y_<sup>1)</sup><sup>_≤J_(</sup><sup>_π_</sup> _X_<sup>0</sup><sup>_, π_</sup> _Y_<sup>0) =</sup><sup>_−_E</sup> _π_<sup>0[</sup><sup>_G_]</sup><sup>_≤_0</sup> gives E _ν_ 1[ _G_ ] _≥_ 0 and _D_ KL( _ν_<sup>1</sup> _∥π_<sup>0</sup> ) _≤_ 4 _r_<sup>1</sup><sup>_/_2</sup> E _ν_ 1[ _G_ ] _<_ 16 _r_<sup>1</sup><sup>_/_2</sup><sup>_−β_</sup> . Define the interior sets _A_ := _{x ∈ X_ : 0 _< νX_<sup>1(</sup><sup>_x_)</sup><sup>_<eDπ_</sup> _X_<sup>0(</sup><sup>_x_)</sup><sup>_}_and</sup><sup>_B_:=</sup><sup>_{y∈Y_:0</sup><sup>_<ν_</sup> _Y_<sup>1(</sup><sup>_y_)</sup><sup>_<eDπ_</sup> _Y_<sup>0(</sup><sup>_y_)</sup><sup>_}_.Sinceln(</sup><sup>_ν_</sup> _X_<sup>1</sup><sup>_/π_</sup> _X_<sup>0)=</sup><sup>_D_on</sup> supp( _νX_<sup>1)</sup><sup>_\ A_,wehave</sup><sup>_D ν_</sup> _X_<sup>1(</sup><sup>_X\ A_)</sup><sup>_≤D_KL(</sup><sup>_ν_</sup> _X_<sup>1</sup><sup>_∥π_</sup> _X_<sup>0) +</sup><sup>_e−_1</sup><sup>_<_17</sup><sup>_r_1</sup><sup>_/_2</sup><sup>_−β_,so</sup><sup>_ν_</sup> _X_<sup>1(</sup><sup>_A_)</sup><sup>_>_</sup><sup><u>383</u></sup> 400<sup>_>_</sup><sup><u>22</u></sup> 23<sup>and</sup> symmetrically _νY_<sup>1(</sup><sup>_B_)</sup><sup>_>_</sup><sup><u>22</u></sup> 23<sup>.Under</sup><sup>_ν_˜:=</sup><sup>_ν_˜</sup><sup>_X×_˜</sup><sup>_νY_with</sup><sup>_ν_˜</sup><sup>_X_:=(</sup><sup>_ν_</sup> _X_<sup>1)[</sup><sup>_A_]and</sup><sup>_ν_˜</sup><sup>_Y_:=(</sup><sup>_ν_</sup> _Y_<sup>1)[</sup><sup>_B_],wehave</sup> _pAB_ := _νX_<sup>1(</sup><sup>_A_)</sup><sup>_ν_</sup> _Y_<sup>1(</sup><sup>_B_)</sup><sup>_>_</sup><sup><u>484</u></sup> 529<sup>,so</sup><sup>_m_˜:= E</sup><sup>_ν_˜[</sup><sup>_G_]obeys</sup><sup>_|_˜</sup><sup>_m −_E</sup><sup>_ν_1[</sup><sup>_G_]</sup><sup>_| ≤_2(1</sup> _p_<sup>_−_</sup> _AB_<sup>_<u>pAB</u>_</sup><sup><u>)</u></sup> _<_ 484<sup><u>90</u>,giving</sup><sup>_|_˜</sup><sup>_m| <_</sup> 4<sup><u>1</u>.</sup> For any zero-mean unit-variance functions _u ∈ L_<sup>2</sup> ( _ν_ ˜ _X_ ) supported on _A_ and _v ∈ L_<sup>2</sup> ( _ν_ ˜ _Y_ ) supported on _B_ , ( _νX_<sup>1(1 +</sup><sup>_ϵu_)</sup><sup>_, ν_</sup> _Y_<sup>1(1 +</sup><sup>_ϵv_))remainsintheboxforsmall</sup><sup>_|ϵ|_,andsecond-orderoptimalityat</sup><sup>_ϵ_= 0</sup> yields 



<!-- Start of picture text -->
0  ≤ d 2 J (︁ νX 1 (1 +  ϵu ) , ν Y 1 (1 +  ϵv ) )︁<br>dϵ 2<br>ϵ =0<br>=  − 2 pAB  E ν ˜[︁ G dc ,ν ˜( x, y ) u ( x ) v ( y )]︁ + 41 r− 1 / 2(︁ ν X 1 ( A ) +  ν Y 1 ( B ) )︁ .<br><!-- End of picture text -->

13 

Testing top singular vectors of _G_ dc _,ν_ ˜ _|A×B_ gives _∥G_ dc _,ν_ ˜ _∥_ op _,ν_ ˜ _≤_<sup><u>1</u></sup> 8<sup>_r−_1</sup><sup>_/_2(</sup><sup>_ν_</sup> _X_<sup>1(</sup><sup>_A_)</sup><sup>_−_1+</sup><sup>_ν_</sup> _Y_<sup>1(</sup><sup>_B_)</sup><sup>_−_1)</sup><sup>_<_</sup><sup><u>23</u></sup> 88<sup>_r−_1</sup><sup>_/_2.</sup> Since rankR( _G_ dc _,ν_ ˜ _|A×B_ ) _≤ r_ + 1 _≤_<sup><u>3</u></sup> 2<sup>_r_,weobtainE</sup><sup>_ν_˜[</sup><sup>_G_2</sup> dc _,ν_ ˜<sup>]</sup><sup>_<_</sup> 2<sup><u>3</u>(</sup><sup><u>23</u></sup> 88<sup>)2</sup><sup>_<_</sup><sup><u>1</u></sup> 9<sup>.By</sup><sup>_L_2(</sup><sup>_ν_˜)-orthogonalityof</sup> _G_ = _m_ ˜ + ( _rG − m_ ˜ ) + ( _cG − m_ ˜ ) + _G_ dc _,ν_ ˜ (where _rG_ ( _x_ ) := E _ν_ ˜ _Y_ [ _G_ ( _x, ·_ )] and _cG_ ( _y_ ) := E _ν_ ˜ _X_ [ _G_ ( _·, y_ )]) and _G_<sup>2</sup> _≡_ 1, we get Var _ν_ ˜ _X_ ( _rG_ ) + Var _ν_ ˜ _Y_ ( _cG_ ) _>_ 1 _−_ 16<sup><u>1</u></sup><sup>_−_</sup><sup><u>1</u></sup> 9<sup>_>_</sup><sup><u>4</u></sup> 5<sup>.Assumingwithoutlossofgeneralitythat</sup> E _ν_ ˜ _X_ [ _rG_<sup>2]</sup><sup>_>_</sup><sup><u>2</u></sup> 5<sup>,thepointwiseinequality</sup><sup>_t_2</sup><sup>_≤_</sup><sup><u>1</u></sup> 8<sup>_−_</sup><sup><u>7</u></sup> 8<sup>_t_+</sup> 4<sup><u>7</u></sup><sup>**1**[</sup><sup>_t ≥_</sup><sup><u>1</u></sup> 8<sup>]on[</sup><sup>_−_1</sup><sup>_,_1]gives</sup><sup>_ν_˜</sup><sup>_X_(</sup><sup>_P_)</sup><sup>_>_</sup> 2809<sup>_>_</sup> 32<sup><u>1</u>for</sup> _P_ := _{x ∈ A_ : _rG_ ( _x_ ) _≥_<sup><u>1</u></sup> 8<sup>_}_.Setting</sup><sup>_ν_0:=</sup><sup>_ν_˜</sup> _X_<sup>[</sup><sup>_P_]</sup><sup>_×_˜</sup><sup>_νY_yieldsE</sup><sup>_ν_0[</sup><sup>_G_]</sup><sup>_≥_</sup><sup><u>1</u></sup> 8<sup>_>_4</sup><sup>_r−β_andlog-densitysum</sup> less than 2 _D_ + ln(32 _·_ 23<sup>2</sup> _/_ 22<sup>2</sup> ) _<_ 800 _r_<sup>1</sup><sup>_/_2</sup><sup>_−β_</sup> + 4. 

_Proof of Theorem 1.1 assuming Theorem 3.1._ We prove (1.2) with _C_ := 2<sup>38</sup> and (1.3) with _C_<sup>_′_</sup> := 750 _C_ . Let _M ∈{_ 0 _,_ 1 _}_<sup>_X×Y_</sup> have rankR( _M_ ) _≤ r_ ( _r ≥_ 1). If rankR( _M_ ) = 0, then _M_ = 0 on _X × Y_ . Assume 1 _≤_ rankR( _M_ ) _≤ r_ , and set _π_<sup>0</sup> := Unif _X ×_ Unif _Y_ . 

First suppose 1 _≤ r < R_ 0, so _r < e_<sup>4</sup><sup>_×_106</sup> and _r_<sup>_ε_</sup> _< e_<sup>20</sup> _<_ 2<sup>29</sup> . Either _M_ (rank _≤ r_ ) or _J − M_ (rank _≤ r_ + 1) has _π_<sup>0</sup> -mean _p ≤_<sup><u>1</u></sup> 2<sup>;since(</sup><sup>_r_+ 1)</sup><sup>_p ≤r_,Lemma3.2(1)producesan</sup><sup>_M_-monochromatic</sup> rectangle _A × B ⊆ X × Y_ with 



<!-- Start of picture text -->
9<br>π 0 ( A × B ) ≥ 16 e− 240 √ r > e− 241 √ r = 2 − (241 /  ln 2) √ r > 2 −C r 1 / 2 −ε ,<br><!-- End of picture text -->

since ln 2<sup><u>241</u></sup><sup>_rε<_29</sup><sup>_·_229= 238=</sup><sup>_C_.</sup> 

Now suppose _r ≥ R_ 0, and assume toward a contradiction that no _M_ -monochromatic rectangle has uniform density at least exp( _−_ 4 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_</sup> ). Choose _S_ 0 _∈{_ 2 _M − J, J −_ 2 _M }_ with E _π_ 0[ _S_ 0] _≥_ 0, so rankR( _S_ 0) _≤ r_ + 1. Applying Lemma 3.3 to _S_ 0 with _β_ = 1 _._ 6 _ε_ and restricting _ν_<sup>0</sup> and _S_ 0 to _X_ b _× Y_ b := supp( _νX_<sup>0)</sup><sup>_×_supp(</sup><sup>_ν_</sup> _Y_<sup>0)givesafull-supportproductmeasure</sup><sup>_µ_(0)=</sup><sup>_µ_(0)</sup> _X_<sup>_× µ_(0)</sup> _Y_ and _S_ b _∈ {−_ 1 _,_ +1 _}_<sup>_X_b</sup><sup>_×Y_b</sup> with _t_ 0 := E _µ_ (0)[ _S_ b] _≥_ 4 _r_<sup>_−_1</sup><sup>_._6</sup><sup>_ε_</sup> and log-density sum _<_ 800 _r_<sup>1</sup><sup>_/_2</sup><sup>_−_1</sup><sup>_._6</sup><sup>_ε_</sup> + 4 _<_ 0 _._ 05 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_</sup> . Thus no _S_ b-monochromatic rectangle has _µ_<sup>(0)</sup> -measure at least exp( _−_ 3 _._ 95 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_</sup> ). Put Λ _∗_ := _B_ 0 _/κ_ + = _r_<sup>1</sup><sup>_/_2+2</sup><sup>_ε_</sup> and _g_ ( _t_ ) := 2(1 _− t_ ) _−_<sup><u>1</u></sup> 4<sup>(1</sup><sup>_−t_)2on[</sup><sup>_−_1</sup><sup>_,_1],notingthat</sup><sup>_g_(0)=</sup><sup><u>7</u></sup> 4<sup>,</sup> _g_<sup>_′_</sup> ( _t_ ) = _−_<sup><u>3+</u></sup> 2<sup>_<u>t</u>_</sup> _≤−_ 1, and _g_ ( _t_ 2) _− g_ ( _t_ 1) = _−_<sup><u>3+</u></sup> 2<sup>_<u>t</u>_</sup><sup><u>1</u>(</sup><sup>_t_2</sup><sup>_−t_1)</sup><sup>_−_</sup> 4<sup><u>1</u>(</sup><sup>_t_2</sup><sup>_−t_1)2.Let(</sup><sup>_µ_ˆ</sup><sup>_X,_ˆ</sup><sup>_µY_)minimize</sup> the continuous potential _J_<sup>+</sup> of (1.7) (with _S_ b in place of _S_ ) over ∆( _X_ b) _×_ ∆( _Y_ b), and restrict _µ_ ˆ := _µ_ ˆ _X × µ_ ˆ _Y_ and _S_ b to the nonempty supports _X∗ × Y∗_ := supp( _µ_ ˆ _X_ ) _×_ supp( _µ_ ˆ _Y_ ) to obtain full-support _µ_ = _µX × µY_ and _S ∈{−_ 1 _,_ +1 _}_<sup>_X∗×Y∗_</sup> (satisfying 1 _≤_ rankR( _S_ ) _≤_ rankR( _S_ b) _≤ r_ + 1) with _µ_ 0 := E _µ_ [ _S_ ], marginals _cX , cY_ , and _A_ dc := _S_ dc _,µ_ . Because _∥S∥_ tr _,µ ≥_ E _µ_ [ _S_<sup>2</sup> ] = 1 and _∥S_ b _∥_ tr _,µ_ (0) _≤_<sup>_~~√~~_</sup> _r_ + 1, optimality _J_<sup>+</sup> (ˆ _µX ,_ ˆ _µY_ ) _≤J_<sup>+</sup> ( _µ_<sup>(0)</sup> _X_<sup>_, µ_</sup> _Y_<sup>(0))gives</sup> 



<!-- Start of picture text -->
1 + Λ ∗g ( µ 0) +  B 0 D KL(ˆ µ∥µ (0) ) ≤ √ r  + 1 + Λ ∗g ( t 0) .<br><!-- End of picture text -->

If _µ_ 0 _<_ 3 _r_<sup>_−_1</sup><sup>_._6</sup><sup>_ε_</sup> , then Λ _∗_ ( _g_ ( _µ_ 0) _− g_ ( _t_ 0)) _≥_ Λ _∗_ <u>(</u> _t_ 0 _− µ_ 0) _> r_<sup>1</sup><sup>_/_2+0</sup><sup>_._4</sup><sup>_ε_</sup> _>_<sup>_~~√~~_</sup> _r_ + 1, a contradiction; thus _µ_ 0 _≥_ 3 _r_<sup>_−_1</sup><sup>_._6</sup><sup>_ε_</sup> and _D_ KL( _µ_ ˆ _∥µ_<sup>(0)</sup> ) _≤ B_ 0<sup>_−_1(</sup><sup>_~~√~~_</sup> _r_ + 1 +<sup><u>7</u></sup> 4<sup>Λ</sup><sup>_∗_)</sup><sup>_<_1</sup><sup>_._76</sup><sup>_r_1</sup><sup>_/_2</sup><sup>_−ε_.If</sup><sup>_µ_0</sup><sup>_>_1</sup><sup>_−_2</sup><sup>_r−_3</sup><sup>_._2</sup><sup>_ε_,then</sup> _M_ 0 :=<sup><u>1</u></sup> 2<sup>(</sup><sup>_J−S_b)</sup><sup>_∈{_0</sup><sup>_,_1</sup><sup>_}X_b</sup><sup>_×Y_bhasrankR(</sup><sup>_M_0)</sup><sup>_≤_1 + rankR(</sup><sup>_S_b)</sup><sup>_≤r_+ 2andE</sup><sup>_µ_ˆ[</sup><sup>_M_0]</sup><sup>_< r−_3</sup><sup>_._2</sup><sup>_ε<_</sup><sup><u>1</u></sup> 8<sup>,</sup> so Lemma 3.2(2) (applied with _r_ 0 = _r_ + 2 _≥_ 1) produces an _S_ b-monochromatic rectangle of _µ_<sup>(0)</sup> - measure exceeding 649<sup>exp(</sup><sup>_−_3</sup><sup>_._52</sup><sup>_r_1</sup><sup>_/_2</sup><sup>_−ε −_4</sup><sup>_−_480</sup> ~~√~~ ( _r_ + 2) _r_<sup>_<u>−</u>_</sup><sup><u>3</u></sup><sup>_<u>.</u>_</sup><sup><u>2</u></sup><sup>_<u>ε</u>_</sup> ) _>_ exp( _−_ 3 _._ 6 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_</sup> ), contradicting the exp( _−_ 3 _._ 95 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_</sup> ) bound. Hence condition (1) of Theorem 3.1 holds. 

Finally, identify any ( _νX , νY_ ) _∈_ ∆( _X∗_ ) _×_ ∆( _Y∗_ ) with their zero-extensions to _X_ b and _Y_ b. Differentiating _J_<sup>+</sup> ( _µX_ + _η_ ( _νX − µX_ ) _, µY_ ) at _η_ = 0 via Lemma 2.1(2) gives 



<!-- Start of picture text -->
B 0(︁ D KL( νX ∥µ (0) X )  − D KL( µX ∥µ (0) X ) )︁ =  B 0  D KL( νX ∥µX )  − 12 (︂E νX [︁ ℓ ( XS )]︁ −∥S∥ tr ,µ )︂<br>3 + µ 0<br>+ Λ ∗ E νX [ cX ] ,<br>2<br><!-- End of picture text -->

14 

and symmetrically on _Y∗_ . Substituting both identities into _J_<sup>+</sup> ( _νX , νY_ ) _−J_<sup>+</sup> ( _µX , µY_ ) _≥_ 0 and using (E _νX ×νY_ [ _S_ ] _− µ_ 0) _−_ E _νX_ [ _cX_ ] _−_ E _νY_ [ _cY_ ] = E _νX ×νY_ [ _A_ dc] yields 



<!-- Start of picture text -->
DS,µ ( νX , νY  )+Λ ∗ 3 + µ 0 E νX ×νY  [ A dc]+ Λ ∗ (︁E νX ×νY  [ S ] −µ 0)︁2 ≤ B 0(︁ D KL( νX ∥µX )+ D KL( νY ∥µY  ))︁ .<br>2 4<br><!-- End of picture text -->

Since _DS,µ_ ( _νX , νY_ ) _≥_ 0 (Lemma 2.1(1)),<sup><u>3+</u></sup> 2<sup>_<u>µ</u>_</sup><sup><u>0</u></sup> _>_ 1, and _B_ 0 _/_ Λ _∗_ = _κ_ +, setting _νY_ = _µY_ (or _νX_ = _µX_ ) establishes conditions (2) and (3) of Theorem 3.1, while dropping the first and third terms establishes condition (4). This contradicts Theorem 3.1, proving (1.2) for all _r ≥_ 1; Proposition A.3 then yields (1.3). 

### **3.2 The Deflated SVD and the Boolean Cubic Identity** 

Suppose ( _X, Y, µ, S_ ) satisfies conditions (1)–(4) of Theorem 3.1 at rank _r ≥ R_ 0. When rankR( _S_ ) = _m_ + 1 with _m ≥_ 1, we call a _µ_ -normalized SVD 



<!-- Start of picture text -->
m<br>S ( x, y ) = s 1 u 1( x ) v 1( y ) +  A⊥ ( x, y ) , A⊥ ( x, y ) := ∑︂ σkak ( x ) bk ( y ) ( s 1 ≥ σ 1 ≥· · · ≥ σm >  0)<br>k =1<br><!-- End of picture text -->

a _µ-deflated SVD_ of _S_ . Relative to it, write Σ := diag( _σ_ 1 _, . . . , σm_ ), _AI_ ( _x, y_ ) :=<sup>∑︁</sup> _k∈I_<sup>_σkak_(</sup><sup>_x_)</sup><sup>_bk_(</sup><sup>_y_)</sup> and Σ _I_ := ( _δkjσk_ ) _k,j∈I_ for nonempty _I ⊆_ [ _m_ ], _a_ := ( _ak_ ) _k_<sup>_m_</sup> =1<sup>,</sup><sup>_a_ˆ:=Σ1</sup><sup>_/_2</sup><sup>_a_,</sup><sup>_b_:=(</sup><sup>_bk_)</sup><sup>_m_</sup> _k_ =1<sup>,ˆ</sup><sup>_b_:=Σ1</sup><sup>_/_2</sup><sup>_b_,</sup> _u_ ¯1 := E _µX_ [ _u_ 1], _v_ ¯1 := E _µY_ [ _v_ 1], _u_ 1<sup>_⊥_:=</sup><sup>_u_1</sup><sup>_−u_¯1,</sup><sup>_v_</sup> 1<sup>_⊥_:=</sup><sup>_v_1</sup><sup>_−v_¯1,</sup><sup>_a_¯:=E</sup><sup>_µ_</sup> _X_<sup>[</sup><sup>_a_],¯</sup><sup>_b_:=E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_b_],</sup><sup>_g_</sup> 1<sup>_X_(</sup><sup>_x_):=</sup> E _y∼µY_ [ _A_ dc( _x, y_ ) _v_ 1<sup>_⊥_(</sup><sup>_y_)],and</sup><sup>_g_</sup> 1<sup>_Y_(</sup><sup>_y_):=E</sup><sup>_x∼µ_</sup> _X_<sup>[</sup><sup>_A_dc(</sup><sup>_x, y_)</sup><sup>_u_</sup> 1<sup>_⊥_(</sup><sup>_x_)].Definethethird-momentmatrices</sup> _E_<sup>_X_</sup> _, E_<sup>_Y_</sup> _, M_<sup>ˆ︂</sup> _k_<sup>_X,_</sup> _M_<sup>ˆ︂</sup> _k_<sup>_Y∈_S</sup><sup>_m_by</sup> 



<!-- Start of picture text -->
Ek,j X := E µ X [︁( s 1 u⊥ 1 ) akaj ]︁ , Ek,j Y := E µ Y [︁( s 1 v 1 ⊥ ) bkbj ]︁ , (︁ˆ︂ Mk Y )︁ i,j := ( σiσj )1 / 2E µY  [ bkbibj ]<br><!-- End of picture text -->

(with _M_<sup>ˆ︂</sup> _k_<sup>_X_definedsymmetrically),andfixthesingular-valueindexsets</sup> _I_ 0 := {︁ _k ∈_ [ _m_ ] : _σk ≥ r−_ 1 _/_ 2 _−β_ 0 }︁ _⊆ I_ 1 := {︁ _k ∈_ [ _m_ ] : _σk ≥ r−_ 1 _/_ 2 _−β_ 1 }︁ _, β_ 0 := 12 _ε, β_ 1 := 150 _ε._ (3.2) 

**Lemma 3.4** (Deflated SVD and Boolean cubic identity) **.** _Suppose_ ( _X, Y, µ, S_ ) _satisfies conditions (1)– (4) of Theorem 3.1 at r ≥ R_ 0 _. Then_ rankR( _S_ ) = _m_ + 1 _with_ 1 _≤ m ≤ r. Fixing a µ-deflated SVD of S with v_ ¯1 _≥_ 0 _, all of the following hold both as stated and under transposition X ↔ Y (writing dX_ := _D_ KL( _νX ∥µX_ ) _for νX ∈_ ∆( _X_ ) _):_ 

- _(1)_ Spectrum and pointwise bounds: _We have ∥A_ dc _∥_ op _,µ ≤ κ_ + _,_ rankR( _A_ dc) _∈_ [1 _, r_ +1] _, ∥A_ dc _∥_ tr _,µ ∈_ [4 _,_<sup>_~~√~~_</sup> _r_ + 1] _, ∥cX ∥_<sup>2</sup> _L_<sup>2</sup> ( _µX_ )<sup>_≤_2</sup><sup>_κ_+</sup><sup>_,andµX_(</sup><sup>_|cX|≥s_)</sup><sup>_≤_2</sup><sup>_e−s_2</sup><sup>_/_(4</sup><sup>_κ_+)</sup><sup>_foralls>_0</sup><sup>_.Thesingular_</sup> _values and top singular vectors satisfy_ 



<!-- Start of picture text -->
|s 1  − µ 0 | < r − 1 / 2+2 . 6 ε , s 1 ∈ [︁2 . 9  r− 1 . 6 ε, 1  − 1 . 9  r− 3 . 2 ε ]︁ , σ 1 < r − 1 / 2+2 . 6 ε ,<br>m<br>∑︂ σk 2 = 1  − s 1 2 >  3 . 79  r− 3 . 2 ε, ∑︂ σk 2 ≤ r− 24 ε, ∑︂ σk 2 >  3 . 78  r− 3 . 2 ε,<br>k =1 k/∈I 0 k∈I 0<br>|I 0 | >  3 . 78  r 1 − 8 . 4 ε , u ¯1 ,  ¯ v 1 ∈ (︁1  − 0 . 25  r− 1 / 2+4 . 2 ε, 1]︁ ,<br>∥a ¯ ∥ 2 2 ≤∥u⊥ 1 ∥ 2 L 2 ( µX ) <  0 . 25  r− 1 / 2+4 . 2 ε, |µ 0  − s 1 u ¯1 v ¯1 | < r − 1+6 . 8 ε ,<br>∥ Σ 1 / 2 a ¯ ∥ 2 <  0 . 5  r − 1 / 2+3 . 4 ε , ∥ Σ¯ a∥ 2 <  0 . 5  r − 3 / 4+4 . 7 ε .<br><!-- End of picture text -->

15 

_Pointwise on X × Y , we have |s_ 1 _u_ 1( _x_ ) _| ≤_ 1 _, |u_ 1( _x_ ) _| <_ 0 _._ 35 _r_<sup>1</sup><sup>_._6</sup><sup>_ε_</sup> _, |s_ 1 _u_<sup>_⊥_</sup> 1<sup>(</sup><sup>_x_)</sup><sup>_|≤_2</sup><sup>_,_</sup> ∑︁ _mk_ =1<sup>_σ_</sup> _k_<sup>2</sup><sup>_ak_(</sup><sup>_x_)2</sup><sup>_≤_1</sup><sup>_,∥aI_(</sup><sup>_x_)</sup><sup>_∥_2</sup><sup>_≤_(min</sup><sup>_k∈I σk_)</sup><sup>_−_1</sup><sup>_fornonemptyI⊆_[</sup><sup>_m_]</sup><sup>_,|A⊥_(</sup><sup>_x, y_)</sup><sup>_|≤_</sup> min(1 + _|u_ 1( _x_ ) _|,_ 0 _._ 36 _r_<sup>1</sup><sup>_._6</sup><sup>_ε_</sup> ) _, s_ 1 _u_<sup>_⊥_</sup> 1<sup>(</sup><sup>_x_) =</sup><sup>_v_¯1</sup><sup>_cX_(</sup><sup>_x_) +</sup><sup>_g_</sup> 1<sup>_X_(</sup><sup>_x_)</sup><sup>_,and_E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_A⊥_(</sup><sup>_x, ·_)] = (1</sup><sup>_−v_¯</sup> 1<sup>2)</sup><sup>_cX_(</sup><sup>_x_) +</sup> ( _µ_ 0 _− s_ 1 _u_ ¯1 _v_ ¯1) _− v_ ¯1 _g_ 1<sup>_X_(</sup><sup>_x_)</sup><sup>_._</sup> 

- _(2)_ Concentration and KL perturbations: _For every nonempty I ⊆_ [ _m_ ] _with σ∗_ := min _k∈I σk,_ ( _AI , µ_ ) _is B_ 0 _-Bregman regular, µX_ ( _a_<sup>_⊤_</sup> _I_<sup>_QaI≥_2 tr(</sup><sup>_Q_) +</sup><sup>_t_)</sup><sup>_≤e−σ∗t/_(4</sup><sup>_B_0)</sup><sup>_forallQ∈_S</sup><sup>_I_</sup> +<sup>_with_</sup> _Q ⪯ II and t ≥_ 0 _, and µX_ ( _∥a_ ˆ _∥_<sup>2</sup> 2<sup>_≥_3</sup><sup>_~~√~~_</sup> _<u>r</u>_ <u>)</u> _≤ e_<sup>_−_</sup> 4<sup><u>1</u></sup><sup>_r_1</sup><sup>_/_2</sup><sup>_−_3</sup><sup>_ε_</sup> _. Moreover, for all t >_ 0 _and νX ∈_ ∆( _X_ ) _,_ 



<!-- Start of picture text -->
t 2<br>E νX [ g 1 X ]⃓⃓ ≤ √ 2  r − 1+5 . 2 ε ( dX + 1) , µX ( |g 1 X | > t )  ≤ 2 e  exp (︂ − 2  r − 1+5 . 2 ε )︂ ,<br>µX (︁ s 1 u 1 < 21 µ 0 )︁ ≤ 3 e− 81 r 1 / 2 − 4 . 2 ε , µX (︁ |u 1 ⊥ | > 1 2 )︁ ≤ 3 e− 81 r 1 / 2 − 4 . 2 ε ,<br>µX (︁ |s 1 u 1 ⊥ | > 1 2 r− 1 / 4+1 . 5 ε )︁ ≤ 3 e− 64 1 r 2 ε <  3  r − 108 ,<br>∥s 1 u 1 ⊥∥ 2 L 2 ( µX ) <  5 κ + , ∥s 1 u 1 ⊥∥ 4 L 4 ( µX ) <  513 κ + 2 ,<br>B 0 dX m<br>E νX [ u 2 1 ]  − 1⃓⃓ ≤ 3 √ s 1 + 2 B s 0 1 dX , k ∑︂=1 σk 2 (︁E νX [ ak ])︁2 ≤ 100 κ +( dX + ln  r ) .<br><!-- End of picture text -->

- _(3)_ Boolean cubic identity and _E_<sup>_Y_</sup> bounds: _Setting L_<sup>_E_</sup> _k_<sup>(</sup><sup>_x_):=2</sup><sup>_u_1(</sup><sup>_x_) ∑︁</sup><sup>_m_</sup> _j_ =1<sup>_σjE_</sup> _k,j_<sup>_Yaj_(</sup><sup>_x_)</sup><sup>_,forall_</sup> _x ∈ X and k ∈_ [ _m_ ] _,_ 



<!-- Start of picture text -->
− 2 s 1 v ¯1 u 1( x )  σkak ( x ) = tr(︁ˆ︂ Mk Y (ˆ a ( x )ˆ a ( x ) ⊤ − Σ) )︁ +  s 21 E µ Y [ v 1 2 bk ] (︁ u 1( x )2  − 1)︁ +  LkE ( x )<br>(3.3)<br>= ⟨︁ a ˆ( x ) , M ˆ︂ k Y a ˆ( x ) ⟩︁ − ¯ bk  +  s 21 u 1( x )2 E µ Y [ v 1 2 bk ] +  LE k ( x ) .<br>Furthermore, ∑︁ m k,j =1 σkσj ( E k,j Y )2 < 20  r− 1+6 . 6 ε, ∥ Σ1 / 2 EY ∥ op 2 < r− 1+5 . 6 ε, and ∥E [ Y m ] ,I 1 ∥ op 2 <<br>r − 1 / 2+3 ε .<br><!-- End of picture text -->

_Proof._ For part (1), Lemma 2.3(2) gives _∥A_ dc _∥_ op _,µ ≤ κ_ +, and testing condition (3) on (1 + _ηcX_ ) _µX_ ( _η ↓_ 0) and _µ_<sup>[</sup> _X_<sup>_{±cX≥s}_]</sup> yields _δX_<sup>2:=</sup><sup>_∥cX∥_2</sup> _L_<sup>2</sup><sup>_≤_2</sup><sup>_κ_+(likewise</sup><sup>_δ_</sup> _Y_<sup>2:=</sup><sup>_∥cY ∥_2</sup> _L_<sup>2</sup><sup>_≤_2</sup><sup>_κ_+)and</sup><sup>_µX_(</sup><sup>_|cX|≥_</sup> _s_ ) _≤_ 2 _e_<sup>_−s_2</sup><sup>_/_(4</sup><sup>_κ_+)</sup> . By _L_<sup>2</sup> ( _µ_ )-orthogonality of _S_ = _µ_ 0 + _cX_ + _cY_ + _A_ dc and _S_<sup>2</sup> _≡_ 1, we have E _µ_ [ _A_ dc<sup>2] =</sup> 1 _−µ_<sup>2</sup> 0<sup>_−δ_</sup> _X_<sup>2</sup><sup>_−δ_</sup> _Y_<sup>2</sup><sup>_>_1</sup><sup>_._99</sup><sup>_r−_3</sup><sup>_._2</sup><sup>_ε_, whence rankR(</sup><sup>_A_dc)</sup><sup>_∈_[1</sup><sup>_, r_+1],</sup><sup>_~~√~~_</sup> _r_ + 1 _≥∥A_ dc _∥_ tr _,µ ≥ κ_<sup>_−_</sup> +<sup>1E</sup><sup>_µ_[</sup><sup>_A_</sup> dc<sup>2]</sup><sup>_>_4,</sup> and rankR( _S_ ) = _m_ + 1 with 1 _≤ m ≤ r_ . The top two _µ_ -singular values _τ_ 1 _≥ τ_ 2 _≥_ 0 of _µ_ 0 + _cX_ + _cY_ agree with those of (︁ _δµX_ 0 _δ_ 0 _Y_ )︁, 2 _κ_ <u>+ 2</u> _<u>δX δY</u>_ <u>2</u> so 0 _≤ τ_ 1 _− µ_ 0 _≤ µ_ 0 _≤_ 3<sup>_r−_1</sup><sup>_/_2+2</sup><sup>_._6</sup><sup>_ε_and</sup><sup>_τ_2=</sup> _τ_ 1 _≤_ 3<sup>_r−_1</sup><sup>_/_2+2</sup><sup>_._6</sup><sup>_ε_.</sup> Weyl’s inequality then gives _|s_ 1 _− µ_ 0 _| < r_<sup>_−_1</sup><sup>_/_2+2</sup><sup>_._6</sup><sup>_ε_</sup> and _σ_ 1 _< r_<sup>_−_1</sup><sup>_/_2+2</sup><sup>_._6</sup><sup>_ε_</sup> , from which the bounds on _s_ 1,<sup>∑︁</sup> _σk_<sup>2=1</sup><sup>_−s_</sup> 1<sup>2,</sup> ∑︁ _k/∈I_ 0<sup>_σ_</sup> _k_<sup>2</sup><sup>_≤r · r−_1</sup><sup>_−_24</sup><sup>_ε_,∑︁</sup> _k∈I_ 0<sup>_σ_</sup> _k_<sup>2,and</sup><sup>_|I_0</sup><sup>_| ≥σ_</sup> 1<sup>_−_2</sup> ∑︁ _k∈I_ 0<sup>_σ_</sup> _k_<sup>2follow.</sup> Projecting _S_ against _v_ 1 in _L_<sup>2</sup> ( _µY_ ) gives _s_ 1 _u_ 1( _x_ ) = E _µY_ [ _S_ ( _x, ·_ ) _v_ 1], whence _s_ 1 _u_ 1<sup>_⊥_(</sup><sup>_x_) =</sup><sup>_v_¯1</sup><sup>_cX_(</sup><sup>_x_) +</sup> _g_ 1<sup>_X_(</sup><sup>_x_) and E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_A⊥_(</sup><sup>_x, ·_)] = (1</sup><sup>_−v_¯</sup> 1<sup>2)</sup><sup>_cX_(</sup><sup>_x_)+(</sup><sup>_µ_0</sup><sup>_−s_1</sup><sup>_u_¯1</sup><sup>_v_¯1)</sup><sup>_−v_¯1</sup><sup>_g_</sup> 1<sup>_X_(</sup><sup>_x_).Because</sup><sup>_∥g_</sup> 1<sup>_X∥_</sup> _L_<sup>2</sup><sup>_≤κ_+</sup><sup>_∥v_</sup> 1<sup>_⊥∥_</sup> _L_<sup>2</sup><sup>_≤_</sup> _κ_ +, we have _∥u_<sup>_⊥_</sup> 1<sup>_∥_</sup> _L_<sup>2</sup><sup>_≤s−_</sup> 1<sup>1(</sup><sup>_~~√~~_</sup> <u>2</u> _<u>κ</u>_ + + _κ_ +) _<_ 0 _._ 49 _r_<sup>_−_1</sup><sup>_/_4+2</sup><sup>_._1</sup><sup>_ε_</sup> , giving _∥a_ ¯ _∥_<sup>2</sup> 2<sup>_≤_1</sup><sup>_−u_¯2</sup> 1<sup>=</sup><sup>_∥u⊥_</sup> 1<sup>_∥_2</sup> _L_<sup>2</sup><sup>_<_</sup> 0 _._ 25 _r_<sup>_−_1</sup><sup>_/_2+4</sup><sup>_._2</sup><sup>_ε_</sup> (and symmetrically on _Y_ ), _|µ_ 0 _− s_ 1 _u_ ¯1 _v_ ¯1 _| ≤ σ_ 1 _∥a_ ¯ _∥_ 2 _∥_<sup>¯</sup> _b∥_ 2 _< r_<sup>_−_1+6</sup><sup>_._8</sup><sup>_ε_</sup> , _u_ ¯1 _,_ ¯ _v_ 1 _∈_ (1 _−_ 0 _._ 25 _r_<sup>_−_1</sup><sup>_/_2+4</sup><sup>_._2</sup><sup>_ε_</sup> _,_ 1] (in particular _u_ ¯1 _>_ 0, preserving the sign convention under transposition), and the bounds on _∥_ Σ<sup>1</sup><sup>_/_2</sup> _a_ ¯ _∥_ 2 and _∥_ Σ _a_ ¯ _∥_ 2. Parseval’s identity _s_<sup>2</sup> 1<sup>_u_1(</sup><sup>_x_)2 + ∑︁</sup><sup>_m_</sup> _k_ =1<sup>_σ_</sup> _k_<sup>2</sup><sup>_ak_(</sup><sup>_x_)2= E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_S_(</sup><sup>_x, ·_)2] = 1</sup> yields all pointwise bounds. 

For part (2), Lemma 2.1(3) gives _B_ 0-Bregman regularity of ( _AI , µ_ ) and ( _s_ 1 _u_ 1 _v_ 1<sup>_⊤, µ_),so</sup> Lemma 2.2(1) and (3) yield the quadratic tails, _µX_ ( _∥a_ ˆ _∥_<sup>2</sup> 2<sup>_≥_3</sup><sup>_~~√~~_</sup> _<u>r</u>_ <u>)</u> _≤ e_<sup>_−_</sup> 4<sup><u>1</u></sup><sup>_r_1</sup><sup>_/_2</sup><sup>_−_3</sup><sup>_ε_</sup> (via _R_ =<sup><u>1</u></sup> 2<sup>_Im_),</sup> and the perturbation bound on E _νX_ [ _u_ 1<sup>2].</sup> Lemma 2.3(2) applied to _A_ dc _∈_ [ _−_ 4 _,_ 4]<sup>_X×Y_</sup> and 

16 

_v_ 1<sup>_⊥/∥v_</sup> 1<sup>_⊥∥_</sup> _L_<sup>2(when</sup><sup>_v_</sup> 1<sup>_⊥_</sup> _̸_<sup>_≡_0,where8</sup><sup>_κ_+</sup><sup>_∥v_</sup> 1<sup>_⊥∥_2</sup> _L_<sup>2</sup><sup>_<_2</sup><sup>_r−_1+5</sup><sup>_._2</sup><sup>_ε_)boundsE</sup><sup>_νX_[</sup><sup>_g_</sup> 1<sup>_X_]and</sup><sup>_µX_(</sup><sup>_|g_</sup> 1<sup>_X|>t_).</sup> From _s_ 1 _u_<sup>_⊥_</sup> 1 = _v_ ¯1 _cX_ + _g_ 1<sup>_X_,Minkowski’sinequalitygives</sup><sup>_∥s_1</sup><sup>_u⊥_</sup> 1<sup>_∥_</sup> _L_<sup>2</sup> ( _µX_ )<sup>_≤_</sup><sup>_~~√~~_</sup> <u>2</u> _<u>κ</u>_ + + _κ_ +, hence _∥s_ 1 _u_<sup>_⊥_</sup> 1<sup>_∥_2</sup> _L_<sup>2</sup> ( _µX_ )<sup>_<_5</sup><sup>_κ_+;integratingthesub-Gaussiantailsof</sup><sup>_cX_and</sup><sup>_g_</sup> 1<sup>_X_givesE</sup><sup>_µ_</sup> _X_<sup>[</sup><sup>_c_</sup> _X_<sup>4]</sup><sup>_≤_64</sup><sup>_κ_2</sup> +<sup>and</sup> 8E _µX_ [( _g_ 1<sup>_X_)4]</sup><sup>_≤_128</sup><sup>_e r−_2+10</sup><sup>_._4</sup><sup>_ε<κ_2</sup> +<sup>,so(</sup><sup>_a_+</sup><sup>_b_)4</sup><sup>_≤_8</sup><sup>_a_4+ 8</sup><sup>_b_4yields</sup><sup>_∥s_1</sup><sup>_u_</sup> 1<sup>_⊥∥_4</sup> _L_<sup>4</sup> ( _µX_ )<sup>_<_513</sup><sup>_κ_</sup> +<sup>2;and</sup> _{|s_ 1 _u_<sup>_⊥_</sup> 1<sup>_| > s} ⊆{|cX| ≥s/_2</sup><sup>_}∪{|g_</sup> 1<sup>_X| > s/_2</sup><sup>_}_gives</sup><sup>_µX_(</sup><sup>_|s_1</sup><sup>_u⊥_</sup> 1<sup>_| > s_)</sup><sup>_≤_3</sup><sup>_e−s_2</sup><sup>_/_(16</sup><sup>_κ_+)for</sup><sup>_s ≥_</sup> 2<sup><u>1</u></sup><sup>_r−_1</sup><sup>_/_4+1</sup><sup>_._5</sup><sup>_ε_,</sup> which also yields the tail bounds on _s_ 1 _u_ 1 and _|u_<sup>_⊥_</sup> 1<sup>_|_.Finally,Lemma2.3(3)at</sup><sup>_L_=ln</sup><sup>_r_gives</sup> _∥_ E _νX_ [ _A_ dc( _·, y_ )] _∥_<sup>2</sup> _L_<sup>2</sup> ( _µY_ )<sup>_≤_16</sup><sup>_κ_+(</sup><sup>_dX_+ ln</sup><sup>_r_),andapplyingCauchy–SchwarzandParsevalin</sup><sup>_L_2(</sup><sup>_µY_)to</sup> the five-term decomposition 



<!-- Start of picture text -->
E νX [ A⊥ ( ·, y )] = E µX [ A⊥ ( ·, y )] + E νX [ A dc( ·, y )] + (1  − v ¯1 2)E ν X [ cX ]  − v ¯1E ν X [ g 1 X ]  − E ν X [ s 1 u 1 ⊥ ]  v 1 ⊥ ( y )<br><!-- End of picture text -->

gives<sup>∑︁</sup><sup>_m_</sup> _k_ =1<sup>_σ_</sup> _k_<sup>2(E</sup><sup>_ν_</sup> _X_<sup>[</sup><sup>_ak_])2</sup><sup>_≤_100</sup><sup>_κ_+(</sup><sup>_dX_+ ln</sup><sup>_r_).</sup> For part (3), projecting 1 = ( _s_ 1 _u_ 1( _x_ ) _v_ 1( _y_ ) + _A⊥_ ( _x, y_ ))<sup>2</sup> against _bk_ ( _y_ ) in _L_<sup>2</sup> ( _µY_ ) and substituting _s_ 1 _v_ 1 = _s_ 1 _v_ ¯1 + _s_ 1 _v_ 1<sup>_⊥_givesthesecondlineof(3.3);subtractingits</sup><sup>_µX_-expectation ¯</sup><sup>_bk_=</sup><sup>_s_2</sup> 1<sup>E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_v_</sup> 1<sup>2</sup><sup>_bk_] +</sup> tr( _M_<sup>ˆ︂</sup> _k_<sup>_Y_Σ)givesthefirst.Lemma2.2(2)on</sup><sup>_A_</sup> _⊥_<sup>_⊤_withcentered</sup><sup>_f_=</sup><sup>_s_1</sup><sup>_v_</sup> 1<sup>_⊥_gives∑︁</sup><sup>_m_</sup> _k,j_ =1<sup>_σkσj_(</sup><sup>_E_</sup> _k,j_<sup>_Y_)2</sup><sup>_≤_</sup> 4 _B_ 0 _σ_ 1 _∥s_ 1 _v_ 1<sup>_⊥∥_2</sup> _L_<sup>2</sup><sup>_<_20</sup><sup>_r−_1+6</sup><sup>_._6</sup><sup>_ε_.</sup> On _Ys_ := _{y ∈ Y_ : _|s_ 1 _v_ 1<sup>_⊥_(</sup><sup>_y_)</sup><sup>_|≤_</sup> <u>12</u><sup>_r−_1</sup><sup>_/_4+1</sup><sup>_._5</sup><sup>_ε}_,wehave</sup><sup>_pc_:=</sup> _µY_ ( _Y \ Ys_ ) _<_ 3 _r_<sup>_−_108</sup> _< e_<sup>_−_1</sup> by part (2), and when _pc >_ 0, Lemma 2.2(3) on _A_<sup>_⊤_</sup> _⊥_<sup>at</sup><sup>_µ_[</sup> _Y_<sup>_Y \Ys_]</sup> bounds _pc_ E _µY_ [ _Y \Ys_ ][ _⟨u,_<sup>ˆ</sup> _b⟩_<sup>2</sup> ] _< r_<sup>_−_106</sup> for all _u ∈ S_<sup>_m−_1</sup> . Pairing **1** _Y \Ys⟨u,_<sup>ˆ</sup> _b⟩_ (and **1** _Y \Ys⟨_ Σ<sup>_−_</sup> _I_ 1<sup>1</sup><sup>_/_2</sup> _w,_<sup>ˆ</sup> _bI_ 1 _⟩_ , where _∥_ Σ<sup>_−_</sup> _I_ 1<sup>1</sup><sup>_/_2</sup> _∥_ op _≤ r_<sup>1</sup><sup>_/_4+75</sup><sup>_ε_</sup> ) against the unit-variance factor _⟨w, b⟩_ (respectively _⟨u, b⟩_ ) via Cauchy–Schwarz on _Y \ Ys_ and combining with _Ys_ yields _∥_ Σ<sup>1</sup><sup>_/_2</sup> _E_<sup>_Y_</sup> _∥_ op _< r_<sup>_−_1</sup><sup>_/_2+2</sup><sup>_._8</sup><sup>_ε_</sup> and _∥E_ [<sup>_Y_</sup> _m_ ] _,I_ 1<sup>_∥_op</sup><sup>_< r−_1</sup><sup>_/_4+1</sup><sup>_._5</sup><sup>_ε_.</sup> 

## **4 Bulk Singular-Vector Regularization** 

To exploit the Boolean cubic identity (3.3) quantitatively on the primary singular modes _I_ 0 and the wider bulk index set _I_ 1 from (3.2), we first remove a subspace of polynomially small dimension _r_<sup>1</sup><sup>_−_Ω(</sup><sup>_ε_)</sup> so that every remaining unit direction has bounded third-moment quadratic forms and fourth-moment tails. Feeding the resulting fourth-moment bound on _I_ 1 back into (3.3) then upgrades all surviving bulk directions to sub-exponential concentration at scale _r_<sup>1</sup><sup>_/_8+</sup><sup>_O_(</sup><sup>_ε_)</sup> . 

### **4.1 A Level-** 1 **Efron–Stein Inequality and Thinned Bernoulli Coupling** 

We begin by deducing a level-1 Efron–Stein correlation bound for bounded matrices of controlled distributional trace norm directly from Chebyshev’s endpoint derivative inequality for real algebraic polynomials (Lemma A.1(2)). 

**Lemma 4.1** (Level-1 Efron–Stein inequality) **.** _Let X, Y be finite nonempty sets, let µ_ = _µX × µY ∈_ ∆( _X × Y_ ) _be full-support, and let A ∈_ [ _−M∞, M∞_ ]<sup>_X×Y_</sup> _with M∞ >_ 0 _satisfy L_ := _∥A∥_ tr _,µ ≥ M∞. For any finite product probability space_ (Ω _,_ P) =<sup>⨂︁</sup><sup>_N_</sup> _s_ =1<sup>(Ω</sup><sup>_s,_P</sup><sup>_s_)</sup><sup>_withN≥_1</sup><sup>_andanymapsF_:Ω</sup><sup>_→_</sup> ∆( _X_ ) _and G_ : Ω _→_ ∆( _Y_ ) _satisfying_ EP[ _F_ ] = _µX and_ EP[ _G_ ] = _µY ,_ 



<!-- Start of picture text -->
N<br>∑︂(︂E zs∼ P s [︁E F  ¯ s ( zs ) ×G ¯ s ( zs ) [ A ] ]︁ − E µ [ A ])︂ ⃓ ≤ 2( e  + 1)  M∞ ⌈︁ln( eL/M∞ )⌉︁2 .<br>s =1<br><!-- End of picture text -->

_Proof._ Fix a _µ_ -normalized SVD _A_ ( _x, y_ ) =<sup>∑︁</sup><sup>_r_</sup> _k_<sup>_A_</sup> =1<sup>_σkak_(</sup><sup>_x_)</sup><sup>_bk_(</sup><sup>_y_),anddefinethecoordinateprojections</sup> _fk_ ( _Z_ ) := E _F_ ( _Z_ )[ _ak_ ] and _hk_ ( _Z_<sup>_′_</sup> ) := E _G_ ( _Z′_ )[ _bk_ ], which satisfy _∥fk∥L_ 2(P) _≤_ 1 and _∥hk∥L_ 2(P) _≤_ 1 by 

17 

Jensen’s inequality and EP[ _F_ ] = _µX_ , EP[ _G_ ] = _µY_ . Expand _fk_ =<sup>∑︁</sup> _S⊆_ [ _N_ ]<sup>_fk,S_and</sup><sup>_hk_=∑︁</sup> _S⊆_ [ _N_ ]<sup>_hk,S_</sup> into their _L_<sup>2</sup> (P)-orthogonal Efron–Stein components 



<!-- Start of picture text -->
fk,S ( Z ) := ∑︂ ( − 1) |S\T | E[︁ fk ( Z ) ( Zs ) s∈T ]︁ ,<br>T ⊆S<br><!-- End of picture text -->

with _hk,S_ defined analogously. 

For _u ∈_ [0 _,_ 1], let ( _Z, Z_<sup>_′_</sup> ) _∼ Tu_ be coupled by drawing _Z ∼_ P and, independently for each _s ∈_ [ _N_ ], setting _Zs_<sup>_′_=</sup><sup>_Zs_withprobability</sup><sup>_u_andredrawing</sup><sup>_Z_</sup> _s_<sup>_′∼_P</sup><sup>_s_independentlywithprobability1</sup><sup>_−u_.</sup> Then the noise-correlated expectation 



<!-- Start of picture text -->
N rA<br>P ( u ) := E( Z,Z′ ) ∼Tu [︁E F ( Z ) ×G ( Z′ )[ A ]]︁ = ∑︂ cdu d , cd := ∑︂ σk ∑︂ ⟨fk,S, hk,S⟩L 2(P) ,<br>d =0 k =1 |S| = d<br><!-- End of picture text -->

is a polynomial of degree at most _N_ satisfying _|P_ ( _u_ ) _| ≤ M∞_ for all _u ∈_ [0 _,_ 1], whose linear coefficient _c_ 1 equals the level-1 sum on the left-hand side of the lemma, and whose coefficients satisfy ∑︁ _Nd_ =0<sup>_|cd|≤_∑︁</sup><sup>_r_</sup> _k_<sup>_A_</sup> =1<sup>_σk∥fk∥L_2(P)</sup><sup>_∥hk∥L_2(P)</sup><sup>_≤L_byCauchy–SchwarzandParseval’sidentity.Setting</sup> _K_ := _⌈_ ln( _eL/M∞_ ) _⌉≥_ 1 and truncating _Q_ ( _u_ ) :=<sup>∑︁min(</sup> _d_ =0<sup>_K,N_)</sup> _cdu_<sup>_d_</sup> , we have _Q_<sup>_′_</sup> (0) = _c_ 1 and, for every _u ∈_ [0 _, e_<sup>_−_1</sup> ], 



<!-- Start of picture text -->
|Q ( u ) | ≤|P ( u ) |  +  e − ( K +1) L ≤ (1 +  e − 1 )  M∞.<br><!-- End of picture text -->

Applying Lemma A.1(2) to _Q_ on [0 _, e_<sup>_−_1</sup> ] yields _|c_ 1 _|_ = _|Q_<sup>_′_</sup> (0) _| ≤_ 2 _eK_<sup>2</sup> (1 + _e_<sup>_−_1</sup> ) _M∞_ = 2( _e_ + 1) _M∞K_<sup>2</sup> . 

Next, we bound singular-vector tail overflow via the matrix square-root Bregman divergence and show how coupling an event _E ⊆ X_ to an exact-product Bernoulli bit and thinning by an independent coin preserves the posterior law given bit 1 while contracting the mutual-information increment linearly in the thinning rate. 

**Lemma 4.2** (Matrix-Bregman tail overflow and thinned Bernoulli coupling) **.** 

- _(1) Let µ_ = _µX × µY ∈_ ∆( _X × Y_ ) _be full-support and let A_ ( _x, y_ ) =<sup>∑︁</sup><sup>_d_</sup> _k_ =1<sup>_σkak_(</sup><sup>_x_)</sup><sup>_bk_(</sup><sup>_y_)</sup><sup>_with_</sup> _d ≥_ 1 _be a µ-normalized SVD such that_ ( _A, µ_ ) _is B-Bregman regular for some B >_ 0 _, with σ∗_ := _σd >_ 0 _. For ν ∈_ ∆( _X_ ) _, define_ ∆( _ν_ ) := Σ<sup>_−_</sup> _A_<sup>1</sup><sup>_/_2</sup> ( _PX_<sup>(</sup><sup>_A_)(</sup><sup>_ν_)1</sup><sup>_/_2</sup><sup>_−_Σ</sup><sup>_A_)</sup><sup>_andSX_(</sup><sup>_ν_):=</sup> 3Σ<sup>_−_</sup> _A_<sup>1</sup><sup>_/_2</sup> ∆( _ν_ )∆( _ν_ )<sup>_⊤_</sup> Σ<sup>_−_</sup> _A_<sup>1</sup><sup>_/_2</sup> _∈_ S<sup>_d_</sup> +<sup>_, and for any finite-valued random variable Ucoupled to X∼µX,_</sup> _set R_<sup>_X_</sup> ( _U_ ) := E _U_ [ _S_<sup>_X_</sup> ( _µX|U_ )] _∈_ S+<sup>_d.Then_tr(</sup><sup>_RX_(</sup><sup>_U_))</sup><sup>_≤_</sup><sup><u>6</u></sup> _σ_<sup>_<u>B</u>_</sup> _∗_<sup>_I_(</sup><sup>_X_;</sup><sup>_U_)</sup><sup>_,andforallν∈_∆(</sup><sup>_X_)</sup><sup>_,_</sup> _u ∈ S_<sup>_d−_1</sup> _, H >_ 0 _, and E ⊆{x ∈ X_ : _|⟨u, a_ ( _x_ ) _⟩| ≥ H},_ (︁ _ν_ ( _E_ ) _−_ 8 _H −_ 2)︁+<sup>_≤H−_2</sup><sup>_u⊤SX_(</sup><sup>_ν_)</sup><sup>_u._</sup> 

- _(2) Let µX ∈_ ∆( _X_ ) _be full-support, let Z_ 0 _be a finite-valued random variable coupled to X ∼ µX , let E ⊆ X have p_ := _µX_ ( _E_ ) _∈_ (0 _,_<sup><u>1</u></sup> 8<sup>]</sup><sup>_,and let q∈_[</sup><sup>_p,_</sup><sup><u>1</u></sup> 8<sup>]</sup><sup>_with K_:=</sup><sup>_q/p ≥_1</sup><sup>_satisfy_E[(</sup><sup>_µX|Z_</sup> 0<sup>(</sup><sup>_E_)</sup><sup>_−_</sup> _q_ )+] _≤_ 321<sup>_p.Thenforeveryθ∈_(0</sup><sup>_,_1]</sup><sup>_,thereexistabitZ_</sup> 1<sup>(0)</sup> _∼_ Bern( _q_ ) _independent of Z_ 0 _, a coin ξ ∼_ Bern( _θ_ ) _independent of_ ( _X, Z_ 0 _, Z_ 1<sup>(0))</sup><sup>_,andathinnedbitZ_˜︁1:=</sup><sup>_Z_</sup> 1<sup>(0)</sup><sup>_ξ∼_Bern(</sup><sup>_θq_)</sup> _independent of Z_ 0 _such that I_ ( _X_ ; ( _Z_ 0 _, Z_<sup>˜︁</sup> 1)) _− I_ ( _X_ ; _Z_ 0) _≤ θ he_ ( _p_ ) _and_ 



<!-- Start of picture text -->
µX|Z ˜︁1=1 − µX = µ X|Z 1 (0) =1 − µX = γ (˜ µ − ν′ ) ,<br><!-- End of picture text -->

_where_ ( _γ,_ ˜ _µ, ν_<sup>_′_</sup> ) _does not depend on θ, γ ∈_ [ 4<sup><u>3</u></sup> _K_<sup>_,_</sup> _K_<sup><u>1</u>]</sup><sup>_,µ_˜</sup><sup>_∈_∆(</sup><sup>_X_)</sup><sup>_satisfies_supp(</sup><sup>_µ_˜)</sup><sup>_⊆Eand_</sup> _µ_ ˜ _≤_ 3<sup><u>4</u></sup> _p_<sup>_µX,andν′_=</sup><sup>_g′µX∈_∆(</sup><sup>_X_)</sup><sup>_hasdensityg′_:</sup><sup>_X→_[0</sup><sup>_,_</sup><sup><u>4</u></sup> 3<sup>_K_]</sup><sup>_._</sup> 

18 



<!-- Start of picture text -->
Proof. For part (1), applying the elementary inequality ∥u  +  w∥ 2 2 ≤ 3 2 ∥u∥ 2 2 + 3 ∥w∥ 2 2 gives<br>u ⊤ E ν [ aa ⊤ ] u = PX ( A )( ν )1 / 2Σ − A 1 u ⃦⃦ 2 2 = u  + ∆( ν ) ⊤ Σ − A 1 / 2 u ⃦⃦ 2 2 ≤ 3 2 +  u⊤S X ( ν )  u.<br>By Markov’s inequality on E ⊆{|⟨u, a⟩| ≥ H} , we obtain ( ν ( E )  − 8 H − 2 )+ ≤ ( ν ( E )  − 3 2 H − 2)+ ≤<br>H − 2 u ⊤ S X ( ν )  u . Moreover, B -Bregman regularity gives<br>3 6<br>tr(︁ S X ( ν ))︁ ≤ ∥ ∆( ν ) ∥F 2 = D sr(︁ PX  ( A ) ( ν ) ∥ Σ A 2 )︁ ≤ 6 B D KL( ν∥µX ) ,<br>σ∗ σ∗ σ∗<br><!-- End of picture text -->

and taking expectations over _U_ yields tr( _R_<sup>_X_</sup> ( _U_ )) _≤_<sup><u>6</u></sup> _σ_<sup>_<u>B</u>_</sup> _∗_<sup>_I_(</sup><sup>_X_;</sup><sup>_U_).</sup> 

For part (2), write _P_ ( _z_ ) := _µX|Z_ 0= _z_ ( _E_ ), _α_ 1( _z_ ) := min(1 _, q/P_ ( _z_ )) (taken to be 1 when _P_ ( _z_ ) = 0), and _α_ 0( _z_ ) :=<sup><u>(</u></sup><sup>_<u>q−P</u>_</sup><sup><u>(</u></sup><sup>_z_</sup><sup><u>))+</u></sup> (taken to be 0 when _P_ ( _z_ ) = 1). Then 0 _≤ α_ 0( _z_ ) _≤ q ≤ α_ 1( _z_ ) _≤_ 1, and 1 _−P_ ( _z_ ) defining _Z_ 1<sup>(0)</sup> _∈{_ 0 _,_ 1 _}_ conditional on ( _Z_ 0 = _z, X_ = _x_ ) by 



<!-- Start of picture text -->
P(︁ Z 1(0) = 1 Z 0 =  z, X =  x )︁ := α 1( z ) 1 E ( x ) +  α 0( z )(︁1  − 1 E ( x ))︁<br><!-- End of picture text -->

gives P( _Z_ 1<sup>(0)</sup> = 1 _| Z_ 0 = _z_ ) = _q_ for every _z ∈_ supp(P _Z_ 0), so _Z_ 1<sup>(0)</sup> _∼_ Bern( _q_ ) is independent of _Z_ 0. Because _Z_ 1<sup>(0)</sup> and _X_ are conditionally independent given ( _Z_ 0 _,_ **1** _E_ ( _X_ )), data processing yields _I_ ( _X_ ; _Z_ 1<sup>(0)</sup> _| Z_ 0) _≤ H_ ( **1** _E_ ( _X_ )) = _he_ ( _p_ ). Setting _ϕ_ ( _x_ ) := E[ _α_ 0( _Z_ 0) _| X_ = _x_ ] _∈_ [0 _, q_ ] and _ψ_ 1( _x_ ) := E[ _α_ 1( _Z_ 0) _− α_ 0( _Z_ 0) _| X_ = _x_ ] _∈_ [0 _,_ 1], Bayes’ rule gives _µX|Z_ 1(0)=1<sup>(</sup><sup>_x_)=</sup><sup>_q−_1(</sup><sup>_ϕ_(</sup><sup>_x_) +</sup><sup>_ψ_1(</sup><sup>_x_)</sup><sup>**1**</sup><sup>_E_(</sup><sup>_x_))</sup><sup>_µX_(</sup><sup>_x_).Put</sup><sup>_γ_:=</sup><sup>_q−_1E</sup><sup>_µX_[</sup><sup>_ψ_1</sup><sup>**1**</sup><sup>_E_]=1</sup><sup>_−_</sup> _q_<sup>_−_1</sup> E _µX_ [ _ϕ_ ] _≤ p/q_ = 1 _/K_ . Using _P_ ( _z_ ) _α_ 1( _z_ ) = _P_ ( _z_ ) _−_ ( _P_ ( _z_ ) _− q_ )+ and _α_ 0( _z_ ) _≤ q ≤_<sup><u>1</u></sup> 8<sup>,wehave</sup> 



<!-- Start of picture text -->
qγ = E[︁ P ( Z 0)(︁ α 1( Z 0)  − α 0( Z 0))︁]︁ ≥ (︂ 78 − 32 1 )︂ p > 4 3 p,<br><!-- End of picture text -->

so _γ ∈_ [ 4<sup><u>3</u></sup> _K_<sup>_,_</sup> _K_<sup><u>1</u>].Defining</sup><sup>_µ_˜:=(</sup><sup>_qγ_)</sup><sup>_−_1</sup><sup>_ψ_1</sup><sup>**1**</sup><sup>_EµX_and</sup><sup>_ν′_:=</sup><sup>_g′µX_with</sup><sup>_g′_:=(</sup><sup>_qγ_)</sup><sup>_−_1(</sup><sup>_q −ϕ_)</sup><sup>_∈_[0</sup><sup>_,_</sup><sup><u>4</u></sup> 3<sup>_K_]</sup> gives _µX|Z_ 1(0)=1<sup>_−µX_=</sup><sup>_γ_(</sup><sup>_µ_˜</sup><sup>_−ν′_).Finally,for</sup><sup>_ξ∼_Bern(</sup><sup>_θ_)independentof(</sup><sup>_X, Z_0</sup><sup>_, Z_</sup> 1<sup>(0)),thethinned</sup> bit _Z_<sup>˜︁</sup> 1 = _Z_ 1<sup>(0)</sup><sup>_ξ_satisfiesP(</sup><sup>_Z_˜︁1=1</sup><sup>_|Z_0=</sup><sup>_z_)=</sup><sup>_θq_(hence</sup><sup>_Z_˜︁1</sup><sup>_∼_Bern(</sup><sup>_θq_)isindependentof</sup><sup>_Z_0),</sup> _µX|Z_ ˜︁1=1<sup>=</sup><sup>_µ_</sup> _X|Z_ 1<sup>(0)</sup> =1<sup>because</sup><sup>_{ξ_=1</sup><sup>_}_isindependentof(</sup><sup>_X, Z_</sup> 1<sup>(0)),andsince</sup><sup>_I_(</sup><sup>_X_;</sup><sup>_ξ|Z_0)=0and</sup> _Z_ ˜︁1 = 0 whenever _ξ_ = 0, 



<!-- Start of picture text -->
I (︁ X ; ( Z 0 , Z ˜︁1))︁ − I ( X ;  Z 0) = I ( X ; Z ˜︁1 | Z 0) ≤ I (︁ X ; ( Z  ˜︁1 , ξ )  | Z 0)︁ = θ I (︁ X ;  Z 1(0) | Z 0)︁ ≤ θ he ( p ) .<br><!-- End of picture text -->

### **4.2 Low-Codimension Regularization and Sub-Exponential Tail Bootstrap** 

For any unit vector _u ∈ S_<sup>_I_</sup> , orthonormality E _µX_ [ _⟨u, aI ⟩_<sup>2</sup> ] = 1 forces any shell _Es ⊆{|⟨u, aI ⟩| ≥ Hs_<sup>_X}_</sup> to have measure _p_<sup>_X_</sup> _s_<sup>_≤_(</sup><sup>_H_</sup> _s_<sup>_X_)</sup><sup>_−_2,soitsinverse-Markovmultiplier</sup><sup>_M_</sup> _s_<sup>_X_</sup> := ( _p_<sup>_X_</sup> _s_<sup>(</sup><sup>_H_</sup> _s_<sup>_X_)2)</sup><sup>_−_1satisfies</sup> _Ms_<sup>_X_</sup> _≥_ 1, while pointwise singular-vector bounds keep _Ms_<sup>_X_</sup> _< r_<sup>1</sup><sup>_/_2</sup> . Bucketing ( _Ms_<sup>_X, M_</sup> _s_<sup>_Y_)into</sup> _Bθ_ := _⌈_<sup><u>1</u></sup> 2<sup>log2</sup><sup>_r⌉<_ln</sup><sup>_r_dyadicintervals[2</sup><sup>_b−_1</sup><sup>_,_2</sup><sup>_b_)andweightingtheBregmanoverflowoperatorsby</sup> 2<sup>_b_</sup> cancels _Ms_<sup>_X_</sup> up to a factor of 2 in the mutual-information budget. Throughout the sequel, we fix the regularization exponents and sub-exponential scale 



<!-- Start of picture text -->
α 0 := 42 ε, α 1 := 385 ε, ψ := r 1 / 8+360 ε . (4.1)<br><!-- End of picture text -->

19 

**Proposition 4.3** (Low-codimension bulk regularization and sub-exponential bootstrap) **.** _Suppose_ ( _X, Y, µ, S_ ) _satisfies conditions (1)–(4) of Theorem 3.1 at r ≥ R_ 0 _, and fix a µ-deflated SVD with v_ ¯1 _≥_ 0 _as in Lemma 3.4. For any α ∈_ [42 _ε,_ 2 _×_ 10<sup>_−_3</sup> ] _and β ∈_ [12 _ε,_<sup><u>2</u></sup> 5<sup>_α_]</sup><sup>_,setI_:=</sup><sup>_{k∈_[</sup><sup>_m_] :</sup><sup>_σk≥r−_1</sup><sup>_/_2</sup><sup>_−β}_</sup> _and cW_ := 2 _α −_ 3 _β −_ 17 _ε ≥_ 16 _._ 6 _ε. Then there exists a subspace W∗_ ( _I_ ) _⊆_ R<sup>_I_</sup> _with_ dim _W∗_ ( _I_ ) _< r_<sup>1</sup><sup>_−cW_</sup> _containing_ Σ<sup>_q_</sup> _I_<sup>_a_¯</sup><sup>_Iand_Σ</sup><sup>_q_</sup> _I_<sup>¯</sup><sup>_bIforallq∈{−_1</sup><sup>_, −_</sup><sup><u>1</u></sup> 2<sup>_,_0</sup><sup>_,_</sup><sup><u>1</u></sup> 2<sup>_}suchthat,settingV∗_(</sup><sup>_I_):=</sup><sup>_W∗_(</sup><sup>_I_)</sup><sup>_⊥∩_R</sup><sup>_Iand_</sup> _U_ ( _I_ ) :=<sup>⋃︁</sup> _p∈{−_ 1 _,−_ 1 _/_ 2 _,_ 0 _,_ 1 _/_ 2 _,_ 1 _}_<sup>_S_(Σ</sup> _I_<sup>_p_(</sup><sup>_V∗_(</sup><sup>_I_)))</sup><sup>_:_</sup> 

- _(1) For all u, w ∈U_ ( _I_ ) _, |_ E _µX_ [ _⟨w, aI ⟩⟨u, aI ⟩_<sup>2</sup> ] _| ≤ r_<sup>_α_</sup> _and |_ E _µY_ [ _⟨w, bI ⟩⟨u, bI ⟩_<sup>2</sup> ] _| ≤ r_<sup>_α_</sup> _._ 

- _(2) For every z ∈U_ ( _I_ ) _and every t ≥_ _~~√~~_ <u>12</u><sup>_rα/_2</sup><sup>_,µX_(</sup><sup>_|⟨z, aI⟩| ≥t_)</sup><sup>_≤r_2</sup><sup>_αt−_4</sup><sup>_andµY_(</sup><sup>_|⟨z, bI⟩| ≥t_)</sup><sup>_≤_</sup> _r_<sup>2</sup><sup>_α_</sup> _t_<sup>_−_4</sup> _; consequently_ E _µX_ [ _⟨z, aI ⟩_<sup>4</sup> ] _< r_<sup>2</sup><sup>_α_+</sup><sup>_ε_</sup> _and_ E _µY_ [ _⟨z, bI ⟩_<sup>4</sup> ] _< r_<sup>2</sup><sup>_α_+</sup><sup>_ε_</sup> _._ 

- _(3) At_ ( _β, α_ ) = ( _β_ 1 _, α_ 1) _on I_ 1 _, every z ∈ S_ ( _V∗_ ( _I_ 1)) _∪ S_ (Σ<sup>1</sup> _I_ 1<sup>_/_2(</sup><sup>_V∗_(</sup><sup>_I_1)))</sup><sup>_andeveryt>_0</sup><sup>_satisfy_</sup> _µX_ ( _|⟨z, aI_ 1 _⟩| ≥ t_ ) _≤_ 2 _e_<sup>_−t/ψ_</sup> _and µY_ ( _|⟨z, bI_ 1 _⟩| ≥ t_ ) _≤_ 2 _e_<sup>_−t/ψ_</sup> _._ 

_Proof._ Observe first that _cW ≥_<sup><u>4</u></sup> 5<sup>_α −_17</sup><sup>_ε ≥_16</sup><sup>_._6</sup><sup>_ε_,</sup><sup>_I⊇I_0</sup><sup>_̸_=</sup><sup>_∅_,and</sup><sup>_σ∗_:= min</sup><sup>_k∈I σk≥r−_1</sup><sup>_/_2</sup><sup>_−β_.Set</sup> _Bθ_ := _⌈_<sup><u>1</u></sup> 2<sup>log2</sup><sup>_r⌉<_ln</sup><sup>_r_,</sup><sup>_JH_:=</sup><sup>_⌈_0</sup><sup>_._51 log2</sup><sup>_r⌉<_0</sup><sup>_._77 ln</sup><sup>_r_(usingln 2</sup><sup>_>_</sup><sup><u>2</u></sup> 3<sup>fromln 2=</sup> ∫︁01 _/_ 3 12 _− dtt_<sup><u>2</u></sup><sup>_>_</sup><sup><u>2</u></sup> 3<sup>),</sup> and _t_ 0 := _~~√~~_ <u>12</u><sup>_rα/_2</sup><sup>_>_8.</sup> We first run a symmetric dyadic-multiplier Bernoulli regularization loop to construct _W∗_ ( _I_ ) and establish parts (1) and (2). Define the operators _R_<sup>_X_</sup> _, R_<sup>_Y_</sup> _∈_ S<sup>_I_</sup> +<sup>associatedto</sup><sup>_AI_and</sup><sup>_A_</sup> _I_<sup>_⊤_via</sup> Lemmas 3.4(2) and 4.2(1), and maintain exact-product Bernoulli chains _Z<s_<sup>_X,_(</sup><sup>_b_)</sup> coupled to _X ∼ µX_ and _Z<s_<sup>_Y,_(</sup><sup>_b_)</sup> coupled to _Y ∼ µY_ for each bucket _b ∈_ [ _Bθ_ ], initialized to the constant 0 at _s_ = 1. At step _s ≥_ 1, form the dyadically weighted overflow matrices 



<!-- Start of picture text -->
Bθ Bθ<br>R X s− 1 := ∑︂ 2 b R X (︁ Z<s X, ( b ) )︁ , R Y s− 1 := ∑︂ 2 b R Y  (︁ Z<s Y, ( b ) )︁ ,<br>b =1 b =1<br><!-- End of picture text -->

the excluded subspaces _Ws_<sup>_X_</sup> _−_ 1<sup>:= span</sup><sup>_{a_¯</sup><sup>_I,_Σ</sup><sup>_I_¯</sup><sup>_bI}_+ range(</sup><sup>**~~1~~**</sup> _R_ _~~X~~ s−_ 1<sup>_≥_1</sup><sup>_/_32)and</sup><sup>_W Y_</sup> _s−_ 1<sup>:= span</sup><sup>_{_¯</sup><sup>_bI,_Σ</sup><sup>_Ia_¯</sup><sup>_I}_+</sup> range( **~~1~~** _R_ _~~Y~~ s−_ 1<sup>_≥_1</sup><sup>_/_32),andtheactivesubspaces</sup><sup>_U_</sup> _s_<sup>_X_</sup> _−_ 1<sup>:=(</sup><sup>_W X_</sup> _s−_ 1<sup>+ Σ</sup><sup>_−_</sup> _I_<sup>1(</sup><sup>_W Y_</sup> _s−_ 1<sup>))</sup><sup>_⊥∩_R</sup><sup>_I_and</sup><sup>_U_</sup> _s_<sup>_Y_</sup> _−_ 1<sup>:=</sup> ( _Ws_<sup>_Y_</sup> _−_ 1<sup>+ Σ</sup><sup>_−_</sup> _I_<sup>1(</sup><sup>_W X_</sup> _s−_ 1<sup>))</sup><sup>_⊥∩_R</sup><sup>_I_.Theprocesshaltsatstep</sup><sup>_s_unlessoneoffourtriggersoccurs:(1X)</sup> there exist _u, w ∈ S_ ( _Us_<sup>_X_</sup> _−_ 1<sup>) with</sup><sup>_|_E</sup><sup>_µ_</sup> _X_<sup>[</sup><sup>_⟨w, aI⟩⟨u, aI⟩_2]</sup><sup>_| > rα_;(2X) there exist</sup><sup>_u ∈S_(</sup><sup>_U_</sup> _s_<sup>_X_</sup> _−_ 1<sup>),</sup><sup>_σ∈{±_1</sup><sup>_}_,</sup> and _Hs_<sup>_X≥t_0with</sup><sup>_µX_(</sup><sup>_σ⟨u, aI⟩≥H_</sup> _s_<sup>_X_)</sup><sup>_>_</sup><sup><u>1</u></sup> 2<sup>_r_2</sup><sup>_α_(</sup><sup>_H_</sup> _s_<sup>_X_)</sup><sup>_−_4;or(1Y),(2Y),thesymmetrictriggerson</sup> ( _Y, µY , bI , Us_<sup>_Y_</sup> _−_ 1<sup>).</sup> Suppose trigger (1X) or (2X) occurs at step _s_ ; the analysis when (1Y) or (2Y) occurs is identical after exchanging _X_ and _Y_ . If (1X) occurs, Cauchy–Schwarz bounds E _µX_ [ **1** [ _|⟨u, aI ⟩| < t_ 0] _|⟨w, aI ⟩|⟨u, aI ⟩_<sup>2</sup> ] _≤ t_<sup>2</sup> 0<sup>_∥w∥_2=</sup><sup><u>1</u></sup> 2<sup>_rα_.Discarding</sup><sup>_{|⟨u, aI⟩|<t_0</sup><sup>_}_,choosing</sup><sup>_σ∈{±_1</sup><sup>_}_,andparti-</sup> tioning _|⟨u, aI ⟩| ∈_ [ _t_ 0 _, r_<sup>1</sup><sup>_/_2+</sup><sup>_β_</sup> ] into at most _JH_ dyadic shells yields _Hs_<sup>_X≥t_0and</sup><sup>_E_</sup> _s_<sup>(0)</sup> _⊆{|⟨u, aI ⟩| ∈_ [ _Hs_<sup>_X,_2</sup><sup>_H_</sup> _s_<sup>_X_]</sup><sup>_}_ofmeasure</sup><sup>_p_</sup> _s_<sup>(0)</sup> := _µX_ ( _Es_<sup>(0))</sup><sup>_≤_(</sup><sup>_H_</sup> _s_<sup>_X_)</sup><sup>_−_2satisfying</sup> 



<!-- Start of picture text -->
r α r α<br>E µX [︁ 1 Es (0) ( σ⟨w, aI ⟩ )+ ]︁ ><br>16 JH ( Hs X )2 > 13( Hs X )2 ln  r.<br><!-- End of picture text -->

Set _w_ 0 := _<u>r</u>_<sup>_α_</sup> 26 _ps_<sup>(0)</sup> ( _Hs_<sup>_X_)2 ln</sup><sup>_r>_1;discarding</sup><sup>_{σ⟨w, aI⟩<w_0</sup><sup>_}_andshelling[</sup><sup>_w_0</sup><sup>_, r_1</sup><sup>_/_2+</sup><sup>_β_]intoatmost</sup> _JH_ dyadic intervals produces _Ws_<sup>_X_</sup> _≥ w_ 0 and _Es ⊆ Es_<sup>(0)</sup> _∩{σ⟨w, aI ⟩∈_ [ _Ws_<sup>_X,_2</sup><sup>_W X_</sup> _s_<sup>]</sup><sup>_}_with</sup><sup>_pX_</sup> _s_<sup>:=</sup> _<u>r</u>_<sup>_α_</sup> _<u>r</u>_<sup>_α_</sup> _µX_ ( _Es_ ) _>_ 0 and _p_<sup>_X_</sup> _s_<sup>_W X_</sup> _s > s_<sup>_}_,Markov’s</sup> 52 _JH_ ( _Hs_<sup>_X_)2ln</sup><sup>_r>_</sup> 41( _Hs_<sup>_X_)2(ln</sup><sup>_r_)2.Since</sup><sup>_Es⊆{|⟨u, aI⟩|≥HX_</sup> <u>1</u> _Ms_<sup>_Xrα_</sup> inequality gives _p_<sup>_X_</sup> _s_<sup>_≤_(</sup><sup>_H_</sup> _s_<sup>_X_)</sup><sup>_−_2</sup><sup>_<_</sup> 64<sup>,so</sup><sup>_M_</sup> _s_<sup>_X_</sup> := ( _p_<sup>_X_</sup> _s_<sup>(</sup><sup>_H_</sup> _s_<sup>_X_)2)</sup><sup>_−_1</sup><sup>_≥_1and</sup><sup>_W X_</sup> _s >_ 41(ln _r_ )<sup><u>2</u>.Because</sup> 

20 

_Ws_<sup>_X_</sup> _≤_ max _x∈Es ∥aI_ ( _x_ ) _∥_ 2 _≤ r_<sup>1</sup><sup>_/_2+</sup><sup>_β_</sup> , we obtain _Ms_<sup>_X_</sup> _<_ 41(ln _r_ )<sup>2</sup> _r_<sup>1</sup><sup>_/_2+</sup><sup>_β−α_</sup> _< r_<sup>1</sup><sup>_/_2</sup> , _p_<sup>_X_</sup> _s_<sup>_>r−_1</sup><sup>_._6,and</sup> ( _Ws_<sup>_X_)2</sup><sup>_>_</sup> 1681(ln _Ms_<sup>_Xr_2</sup> _r_<sup>_α_</sup> )<sup><u>4</u>;set</sup><sup>_w∗_:=</sup><sup>_w_.</sup> If instead (2X) occurs, put _Es_ := _{σ⟨u, aI ⟩≥ Hs_<sup>_X}_,</sup><sup>_W X_</sup> _s_ := _Hs_<sup>_X_</sup> _≥ t_ 0 _>_ 8, and _w∗_ := _u_ , so _p_<sup>_X_</sup> _s_<sup>:=</sup><sup>_µX_(</sup><sup>_Es_)</sup><sup>_∈_(</sup><sup><u>1</u></sup> 2<sup>_r_2</sup><sup>_α_(</sup><sup>_H_</sup> _s_<sup>_X_)</sup><sup>_−_4</sup><sup>_,_(</sup><sup>_H_</sup> _s_<sup>_X_)</sup><sup>_−_2]and</sup><sup>_M_</sup> _s_<sup>_X_</sup> := ( _p_<sup>_X_</sup> _s_<sup>(</sup><sup>_H_</sup> _s_<sup>_X_)2)</sup><sup>_−_1</sup><sup>_≥_1.Since</sup><sup>_H_</sup> _s_<sup>_X≤r_1</sup><sup>_/_2+</sup><sup>_β_and</sup> 2 _α −_ 4 _β ≥_<sup><u>2</u></sup> 5<sup>_α≥_16</sup><sup>_._8</sup><sup>_ε_,wefirsthave</sup><sup>_p_</sup> _s_<sup>_X_</sup> _>_ 2<sup><u>1</u></sup><sup>_r_2</sup><sup>_α_(</sup><sup>_H_</sup> _s_<sup>_X_)</sup><sup>_−_4</sup><sup>_≥_</sup><sup><u>1</u></sup> 2<sup>_r−_2+2</sup><sup>_α−_4</sup><sup>_β>r−_2,whichimplies</sup> _dX_ := _D_ KL( _µ_<sup>[</sup> _X_<sup>_Es_]</sup><sup>_∥µX_) = ln(1</sup><sup>_/p_</sup> _s_<sup>_X_)</sup><sup>_<_2 ln</sup><sup>_r_.ApplyingLemma3.4(2)at</sup><sup>_µ_[</sup> _X_<sup>_Es_]</sup> then gives _σ∗_<sup>2(</sup><sup>_H_</sup> _s_<sup>_X_)2</sup><sup>_≤_</sup> 100 _κ_ +( _dX_ + ln _r_ ) _<_ 300 _κ_ + ln _r_ , whence ( _Hs_<sup>_X_)2</sup><sup>_<_300(ln</sup><sup>_r_)</sup><sup>_r_1</sup><sup>_/_2+2</sup><sup>_β_+</sup><sup>_ε_.</sup> Substituting this upper bound back into _p_<sup>_X_</sup> _s_<sup>_>_</sup><sup><u>1</u></sup> 2<sup>_r_2</sup><sup>_α_(</sup><sup>_H_</sup> _s_<sup>_X_)</sup><sup>_−_4and</sup><sup>_M_</sup> _s_<sup>_X_</sup> _<_ 2( _Hs_<sup>_X_)2</sup><sup>_r−_2</sup><sup>_α_yields</sup><sup>_pX_</sup> _s_<sup>_>r−_1</sup><sup>_._6,</sup><sup>_M_</sup> _s_<sup>_X_</sup> _< r_<sup>1</sup><sup>_/_2</sup> , and ( _Ws_<sup>_X_)2</sup><sup>_>_</sup><sup><u>1</u></sup> 2<sup>_M_</sup> _s_<sup>_Xr_2</sup><sup>_α>_</sup> 1681(ln _Ms_<sup>_Xr_2</sup> _r_<sup>_α_</sup> )<sup><u>4</u>.</sup> In either case, the bucket index _b_<sup>_X_</sup> _s_<sup>:=</sup><sup>_⌊_log</sup> 2<sup>_M_</sup> _s_<sup>_X⌋_+ 1</sup><sup>_∈_[</sup><sup>_Bθ_]satisfies</sup><sup>_M_</sup> _s_<sup>_X≤_2</sup><sup>_b_</sup> _s_<sup>_X_</sup> _≤_ 2 _Ms_<sup>_X_,and</sup> _qs_<sup>_X_</sup> := 8( _Hs_<sup>_X_)</sup><sup>_−_2=8</sup><sup>_M_</sup> _s_<sup>_XpX_</sup> _s_<sup>liesin[</sup><sup>_pX_</sup> _s_<sup>_,_</sup><sup><u>1</u></sup> 8<sup>].Because</sup><sup>_u⊥W X_</sup> _s−_ 1<sup>,wehave2</sup><sup>_b_</sup> _s_<sup>_X_</sup> _u_<sup>_⊤_</sup> _R_<sup>_X_</sup> ( _Z<s_<sup>_X,_(</sup><sup>_b_</sup> _s_<sup>_X_)</sup> ) _u ≤ u_<sup>_⊤_</sup> _R_<sup>_~~X~~_</sup> _s−_ 1<sup>_u ≤_</sup> 32<sup><u>1</u>,soLemma4.2(1)givesE[(</sup><sup>_µ_</sup> _X,_ ( _b_<sup>_X_</sup> _s_<sup>)</sup> ( _Es_ ) _− qs_<sup>_X_)+]</sup><sup>_≤_</sup> 32<sup><u>1</u></sup><sup>_p_</sup> _s_<sup>_X_.Lemma4.2(2)therefore</sup> _X|Z<s_ provides ( _γs_<sup>_X,_˜</sup><sup>_µX_</sup> _s_<sup>_, ν_</sup> _s,X_<sup>_′_)with</sup><sup>_γ_</sup> _s_<sup>_X∈_[</sup> 32 _M_ <u>3</u> _s_<sup>_X,_</sup> 8 _M_ <u>1</u> _s_<sup>_X_],supp(</sup><sup>_µ_˜</sup> _s_<sup>_X_)</sup><sup>_⊆Es_,</sup><sup>_D_KL(</sup><sup>_µ_˜</sup><sup>_X_</sup> _s_<sup>_∥µX_)</sup><sup>_≤_ln</sup> 3 _p_ <u>4</u><sup>_X_</sup> _s_<sup>_<_1</sup><sup>_._7 ln</sup><sup>_r_,</sup> and _νs,X_<sup>_′_=</sup><sup>_g_</sup> _s,X_<sup>_′µX_with</sup><sup>_g_</sup> _s,X_<sup>_′_:</sup><sup>_X→_[0</sup><sup>_,_</sup><sup><u>32</u></sup> 3<sup>_M_</sup> _s_<sup>_X_].</sup> We next extract a companion negative-drift shell on _Y_ . Set _vs_<sup>_⊥_:=</sup><sup>_P_</sup> ( _Ws_<sup>_Y_</sup> _−_ 1<sup>)</sup><sup>_⊥∩_R</sup><sup>_I_Σ</sup><sup>_I_E</sup><sup>_µ_˜</sup> _s_<sup>_X_[</sup><sup>_aI_]and</sup> _ε_ 2 := _∥vs_<sup>_⊥∥_</sup> 2<sup>2;since</sup><sup>_σ_Σ</sup><sup>_−_</sup> _I_<sup>1</sup><sup>_w∗⊥W Y_</sup> _s−_ 1<sup>,wehave</sup><sup>_ε_2</sup><sup>_≥σ_</sup> _∗_<sup>2(</sup><sup>_W X_</sup> _s_<sup>)2</sup><sup>_>M_</sup> _<u>s</u>_ 1681(ln<sup>_Xr−_1+2</sup> _r_<sup>_α_</sup> )<sup>_−_</sup><sup><u>4</u>2</sup><sup>_β_</sup> _>_ 0. Define _u_<sup>_Y_</sup> _s_<sup>:=</sup> _−vs_<sup>_⊥/_</sup><sup>_~~√~~_</sup> _<u>ε</u>_ 2 _∈ S_ (( _Ws_<sup>_Y_</sup> _−_ 1<sup>)</sup><sup>_⊥∩_R</sup><sup>_I_)and</sup><sup>_f_1(</sup><sup>_y_):=E</sup> _µ_ ˜<sup>_X_</sup> _s_<sup>[</sup><sup>_A_dc(</sup><sup>_·, y_)]</sup><sup>_∈_[</sup><sup>_−_4</sup><sup>_,_4].Because</sup><sup>_u_</sup> _s_<sup>_Y⊥_¯</sup><sup>_bI,_Σ</sup><sup>_Ia_¯</sup><sup>_I_and</sup> E _µY_ [ _v_ 1 _bk_ ] = 0, we obtain E _µY_ [( _−f_ 1) _⟨u_<sup>_Y_</sup> _s_<sup>_, bI⟩_] =</sup><sup>_~~√~~_</sup> _<u>ε</u>_ 2, which also implies _∥f_ 1 _∥L_ 1( _µY_ ) _≥_ 4<sup><u>1</u></sup><sup>_∥f_1</sup><sup>_∥_2</sup> _L_<sup>2</sup> ( _µY_ )<sup>_≥_</sup> <u>14</u><sup>_ε_2</sup><sup>_>_0.ByLemma2.3(3)appliedat</sup><sup>_d_=1</sup><sup>_._7 ln</sup><sup>_r_and</sup><sup>_L_=ln</sup><sup>_r_,wehave</sup><sup>_∥f_1</sup><sup>_∥L_1(</sup><sup>_µ_</sup> _Y_<sup>)</sup><sup>_<_11</sup><sup>_κ_+ ln</sup><sup>_r_</sup> and _∥_ ( _f_ 1)+ _∥L_ 2( _µY_ ) _<_ 6(ln _r_ ) _r_<sup>_−_1</sup><sup>_/_2+</sup><sup>_ε_</sup> _<_ 0 _._ 01<sup>_~~√~~_</sup> _<u>ε</u>_ 2, leaving E _µY_ [( _−f_ 1)+ _|⟨u_<sup>_Y_</sup> _s_<sup>_, bI⟩|_]</sup><sup>_>_0</sup><sup>_._99</sup><sup>_~~√~~_</sup> _<u>ε</u>_ 2. Put 0 _._ 24<sup>_~~<u>√</u>~~_</sup> _<u>ε</u>_ 2 _h_ 0 := _∥f_ 1 _∥L_ 1( _µY_ )<sup>_>_8;discarding</sup><sup>_{_(</sup><sup>_−f_1)+</sup><sup>_<_0</sup><sup>_._24</sup><sup>_~~√~~_</sup> _<u>ε</u>_ 2 _<u>}</u>_ and _{|⟨u_<sup>_Y_</sup> _s_<sup>_, bI⟩| < h_0</sup><sup>_}_leavesatleast0</sup><sup>_._51</sup><sup>_~~√~~_</sup> _<u>ε</u>_ 2, and shelling ( _−f_ 1)+ _∈_ [0 _._ 24<sup>_~~√~~_</sup> _<u>ε</u>_ 2 _<u>,</u>_ 4] and _|⟨u_<sup>_Y_</sup> _s_<sup>_, bI⟩| ∈_[</sup><sup>_h_0</sup><sup>_, r_1</sup><sup>_/_2+</sup><sup>_β_] into at most</sup><sup>_JH×JH_dyadic rectangles</sup> yields _hs ∈_ [0 _._ 24<sup>_~~√~~_</sup> _<u>ε</u>_ 2 _<u>,</u>_ 4], _Hs_<sup>_Y≥h_0</sup><sup>_>_8,and</sup><sup>_Fs⊆{−f_1</sup><sup>_∈_[</sup><sup>_hs,_2</sup><sup>_hs_]</sup><sup>_,|⟨uY_</sup> _s_<sup>_, bI_</sup><sup>_<u>⟩|</u>∈_[</sup><sup>_H_</sup> _s_<sup>_Y,_2</sup><sup>_H_</sup> _s_<sup>_Y_]</sup><sup>_}_with</sup> _p_<sup>_Y_</sup> _s_<sup>:=</sup><sup>_µY_(</sup><sup>_Fs_)</sup><sup>_∈_(0</sup><sup>_,_(</sup><sup>_H_</sup> _s_<sup>_Y_)</sup><sup>_−_2],</sup><sup>_M_</sup> _s_<sup>_Y_:= (</sup><sup>_pY_</sup> _s_<sup>(</sup><sup>_H_</sup> _s_<sup>_Y_)2)</sup><sup>_−_1</sup><sup>_≥_1,and</sup><sup>_pY_</sup> _s_<sup>_hsH_</sup> _s_<sup>_Y>_0</sup><sup>_._51</sup> 4 _J_<sup>_~~<u>√</u>~~_</sup> _H_<sup><u>2</u></sup> _<u>ε</u>_ 2 _>_<sup>0</sup> (ln<sup>_._21</sup> _r_<sup>_~~<u>√</u>~~_</sup> ) _<u>ε</u>_<sup><u>2</u></sup> 2<sup>.Dividing</sup> _p_<sup>_Y_</sup> _s_<sup>(</sup><sup>_M_</sup> _s_<sup>_Y_)</sup><sup>_−_1</sup><sup>_h_2</sup> _s_<sup>_>_</sup><sup><u>0</u></sup> (ln<sup>_<u>.</u>_</sup><sup><u>044</u></sup> _r_ )<sup>_<u>ε</u>_</sup><sup><u>42</u>by</sup><sup>_p_</sup> _s_<sup>_Yhs≤∥f_1</sup><sup>_∥_</sup> _L_<sup>1</sup> ( _µY_ )<sup>_<_11</sup><sup>_κ_+ln</sup><sup>_r_gives</sup> 



<!-- Start of picture text -->
s M s Y r− 1 / 2+2 α− 2 β−ε<br>hs > M X .<br>421 , 000(ln  r ) 9<br><!-- End of picture text -->

Since _hs ≤_ 4 and _Ms_<sup>_X≥_1,thisforces</sup><sup>_M_</sup> _s_<sup>_Y∈_[1</sup><sup>_, r_1</sup><sup>_/_2),</sup><sup>_pY_</sup> _s_<sup>_> r−_1</sup><sup>_._6,</sup><sup>_bY_</sup> _s_<sup>:=</sup><sup>_⌊_log</sup> 2<sup>_M_</sup> _s_<sup>_Y⌋_+ 1</sup><sup>_∈_[</sup><sup>_Bθ_]with</sup> _Ms_<sup>_Y≤_2</sup><sup>_b_</sup> _s_<sup>_Y_</sup> _≤_ 2 _Ms_<sup>_Y_, and</sup><sup>_q_</sup> _s_<sup>_Y_:= 8(</sup><sup>_H_</sup> _s_<sup>_Y_)</sup><sup>_−_2= 8</sup><sup>_M_</sup> _s_<sup>_YpY_</sup> _s_<sup>_∈_[</sup><sup>_pY_</sup> _s_<sup>_,_</sup><sup><u>1</u></sup> 8<sup>].Since</sup><sup>_u_</sup> _s_<sup>_Y⊥W_</sup> _s_<sup>_Y_</sup> _−_ 1<sup>, Lemma 4.2(1) gives</sup> E[( _µ Y,_ ( _b_<sup>_Y_</sup> _s_ )( _Fs_ ) _− qs_<sup>_Y_)+]</sup><sup>_≤_</sup> 32<sup><u>1</u></sup><sup>_p_</sup> _s_<sup>_Y_,soLemma4.2(2)furnishes(</sup><sup>_γ_</sup> _s_<sup>_Y,_˜</sup><sup>_µY_</sup> _s_<sup>_, ν_</sup> _s,Y_<sup>_′_)with</sup><sup>_ν_</sup> _s,Y_<sup>_′_=</sup><sup>_g_</sup> _s,Y_<sup>_′µY_.</sup> _Y |Z<s_ We now thin both bits to the common rate _q_ ¯ _s_ := min( _qs_<sup>_X, q_</sup> _s_<sup>_Y_)</sup><sup>_≥_8</sup><sup>_r−_1</sup><sup>_−_2</sup><sup>_β_:append</sup><sup>_Z_˜︁</sup> _s_<sup>_X∼_Bern(</sup><sup>_q_¯</sup><sup>_s_)</sup> to _Z_<sup>_X,_(</sup><sup>_bX_</sup> _s_<sup>)</sup> at _θs_<sup>_X_:=</sup><sup>_q_¯</sup><sup>_s/q_</sup> _s_<sup>_X_and</sup><sup>_Z_˜︁</sup> _s_<sup>_Y∼_Bern(</sup><sup>_q_¯</sup><sup>_s_) to</sup><sup>_ZY,_(</sup><sup>_b_</sup> _s_<sup>_Y_)</sup> at _θs_<sup>_Y_:=</sup><sup>_q_¯</sup><sup>_s/q_</sup> _s_<sup>_Y_via Lemma 4.2(2).Because</sup> _−f_ 1 _≥ hs_ across supp( _µ_ ˜<sup>_Y_</sup> _s_<sup>)</sup><sup>_⊆Fs_,Lemma2.3(1)givesE</sup> _µ_ ˜<sup>_X_</sup> _s_<sup>_×ν_</sup> _s,Y_<sup>_′_[</sup><sup>_−A_dc]</sup><sup>_≤κ_+(1 +</sup><sup><u>32</u></sup> 3<sup>_M_</sup> _s_<sup>_Y·_1</sup><sup>_._7 ln</sup><sup>_r_)</sup><sup>_<_</sup> 0 _._ 02 _hs_ and E _ν′ s,X_<sup>_×µ_˜</sup><sup>_Ys_[</sup><sup>_−A_dc]</sup><sup>_<_0</sup><sup>_._02</sup><sup>_hs_,whilecondition(4)ofTheorem3.1givesE</sup><sup>_ν_</sup> _s,X_<sup>_′×ν_</sup> _s,Y_<sup>_′_[</sup><sup>_A_dc]</sup><sup>_≤_</sup> _κ_ + ln((<sup><u>32</u></sup> 3<sup>)2</sup><sup>_r_)</sup><sup>_<_0</sup><sup>_._01</sup><sup>_hs_.Expanding(</sup><sup>_µ_</sup> _X|Z_ ˜︁ _s_<sup>_X_=1</sup><sup>_−µX_)</sup><sup>_×_(</sup><sup>_µY |_</sup> _Z_<sup>˜︁</sup> _s_<sup>_Y_=1</sup><sup>_−µY_)thereforeyields</sup> 

_r_<sup>_−_1</sup><sup>_/_2+2</sup><sup>_α−_2</sup><sup>_β−ε_</sup> _s_<sup>_γ_</sup> _s_<sup>_Yhs>_</sup> E _µX|Z_ ˜︁ _s_<sup>_X_=1</sup><sup>_×µY |_</sup> _Z_<sup>˜︁</sup> _s_<sup>_Y_</sup> =1<sup>[</sup><sup>_−A_dc]</sup><sup>_>_0</sup><sup>_._95</sup><sup>_γX_</sup> 5 _._ 1 _×_ 10<sup>7</sup> (ln _r_ )<sup>9</sup><sup>_,_</sup> and the single-step level-1 contribution _<u>q</u>_ ¯ _<u>s</u> Z_<sup>_X_</sup> _Zs_<sup>_Y_</sup> =1<sup>[</sup><sup>_−A_dc]exceeds</sup><sup>_<u>q</u>_¯</sup><sup>_<u>s</u>_</sup> 5<sup>_r_</sup> _._<sup>_−_</sup> 1 _×_<sup>1</sup><sup>_/_</sup> 10<sup>2+27</sup> (ln<sup>_α−_</sup> _r_<sup>2</sup><sup>_β_</sup> )<sup><u>9</u></sup><sup>_−ε_.Since</sup> 1 _−q_ ¯ _s_<sup>E</sup><sup>_µ_</sup> _X|_ ˜︁ _s_<sup>=1</sup><sup>_×µY |_˜︁</sup> _∥A_ dc _∥_ tr _,µ ∈_ [4 _,_<sup>_~~√~~_</sup> _r_ + 1] implies 8( _e_ + 1) _⌈_ ln( _e∥A_ dc _∥_ tr _,µ/_ 4) _⌉_<sup>2</sup> _<_ 30(ln _r_ )<sup>2</sup> , applying Lemma 4.1 to _−A_ dc 

21 

within each nonempty bucket pair ( _bX , bY_ ) _∈_ [ _Bθ_ ]<sup>2</sup> after _S_ 0 steps sums to 



<!-- Start of picture text -->
S 0<br>∑︂ q ¯ s < 1 . 53  ×  10 9 (ln  r ) 13 r 1 / 2 − 2 α +2 β + ε ,<br>s =1<br><!-- End of picture text -->

ensuring termination at some step _T∗ ≥_ 1. 

To bound the dimension of the excluded subspace at termination, note that 2<sup>_b_</sup> _s_<sup>_X_</sup> _θs_<sup>_Xhe_(</sup><sup>_p_</sup> _s_<sup>_X_)</sup><sup>_≤_</sup> 2 _Ms_<sup>_X_</sup> 8 _Mqs_ ¯<sup>_X_</sup> _<u>s</u>_<sup>_pX_</sup> _s_<sup>_p_</sup> _s_<sup>_X_ln(</sup><sup>_e/pX_</sup> _s_<sup>)</sup><sup>_<_</sup><sup><u>1</u></sup> 2<sup>(ln</sup><sup>_r_)</sup><sup>_q_¯</sup><sup>_s_.ByLemma4.2(2)andthemutual-informationchainrule,</sup> ∑︁ _Bb_ =1 _θ_<sup>2</sup><sup>_bI_(</sup><sup>_X_;</sup><sup>_Z_</sup> _<T_<sup>_X,_(</sup> _∗_<sup>_b_))</sup><sup>_<_7</sup><sup>_._65</sup><sup>_×_108(ln</sup><sup>_r_)14</sup><sup>_r_1</sup><sup>_/_2</sup><sup>_−_2</sup><sup>_α_+2</sup><sup>_β_+</sup><sup>_ε_,soLemma4.2(1)givestr(</sup> _R_<sup>_~~X~~_</sup> _T∗−_ 1<sup>)</sup><sup>_<_4</sup><sup>_._6</sup><sup>_×_</sup> 10<sup>9</sup> (ln _r_ )<sup>14</sup> _r_<sup>1</sup><sup>_−_(2</sup><sup>_α−_3</sup><sup>_β−_4</sup><sup>_ε_)</sup> , and symmetrically on _Y_ . Defining _Q_ 0 := _{−_ 2 _, −_<sup><u>3</u></sup> 2<sup>_, −_1</sup><sup>_, −_</sup><sup><u>1</u></sup> 2<sup>_,_0</sup><sup>_,_</sup><sup><u>1</u></sup> 2<sup>_,_1</sup><sup>_}_and</sup> 



<!-- Start of picture text -->
W∗ ( I ) := ∑︂ (︂Σ q I (︁ W XT∗− 1)︁ + Σ qI (︁ W YT∗− 1)︁ )︂ ,<br>q∈Q 0<br><!-- End of picture text -->

we have dim _W∗_ ( _I_ ) _≤_ 14(︁2 + 32 max(tr( _R_<sup>_~~X~~_</sup> _T∗−_ 1<sup>)</sup><sup>_,_tr(</sup> _R_<sup>_~~Y~~_</sup> _T∗−_ 1<sup>))</sup> )︁ _<_ 40 + 2 _._ 1 _×_ 1012(ln _r_ )14 _r_ 1 _−_ (2 _α−_ 3 _β−_ 4 _ε_ ) _< r_<sup>1</sup><sup>_−cW_</sup> and _U_ ( _I_ ) _⊆ S_ ( _UT_<sup>_X_</sup> _∗−_ 1<sup>)</sup><sup>_∩S_(</sup><sup>_U_</sup> _T_<sup>_Y_</sup> _∗−_ 1<sup>).Since no trigger fires at step</sup><sup>_T∗_, part (1) and the tail bounds</sup> of part (2) hold, and integrating E _µX_ [ _⟨z, aI ⟩_<sup>4</sup> ] _≤ t_ 0<sup>4+ 4</sup> ∫︁ _tr_ 01 _/_ 2+ _β r_<sup>2</sup><sup>_α_</sup> _t_<sup>_−_1</sup> _dt <_ (<sup><u>1</u></sup> 4<sup>+ 2</sup><sup>_._1 ln</sup><sup>_r_)</sup><sup>_r_2</sup><sup>_α< r_2</sup><sup>_α_+</sup><sup>_ε_</sup> completes part (2). 

It remains to prove the sub-exponential bootstrap in part (3) at ( _β, α_ ) = ( _β_ 1 _, α_ 1) on _I_ 1. Fix _z ∈ S_ ( _V∗_ ( _I_ 1)) _∪ S_ (Σ<sup>1</sup> _I_ 1<sup>_/_2(</sup><sup>_V∗_(</sup><sup>_I_1)))and</sup><sup>_σ∈{±_1</sup><sup>_}_,andset</sup><sup>_z_˜:=</sup><sup>_σ_Σ</sup><sup>_−_</sup> _I_ 1<sup>1</sup><sup>_z_and</sup><sup>_z_ˆ:=</sup><sup>_z/_˜</sup><sup>_∥z_˜</sup><sup>_∥_2</sup><sup>_∈U_(</sup><sup>_I_1),noting</sup> _∥z_ ˜ _∥_ 2 _≤ r_<sup>1</sup><sup>_/_2+150</sup><sup>_ε_</sup> . Because Σ<sup>_−_</sup> _I_ 1<sup>1¯</sup><sup>_bI_</sup> 1<sup>_,_Σ</sup> _I_<sup>_−_</sup> 1<sup>1</sup><sup>_/_2</sup> ¯ _bI_ 1 _∈ W∗_ ( _I_ 1), we have E _µY_ [ _⟨z, b_ ˜ _I_ 1 _⟩_ ] = 0; Lemmas 2.2(2) and 3.4(2)–(3) therefore give _∥H_<sup>ˆ︁</sup> _z∥F ≤_<sup>_~~√~~_</sup> 4 _B_ 0 _σ_ 1 _∥z_ ˜ _∥_ 2 _<_ 2 _r_<sup>1</sup><sup>_/_4+152</sup><sup>_._8</sup><sup>_ε_</sup> for _H_ ˆ︁ _z_ :=<sup>∑︁</sup> _k∈I_ 1<sup>_z_˜</sup><sup>_k_</sup> _M_<sup>ˆ︂</sup> _k_<sup>_Y_,</sup> _∥_ Σ<sup>1</sup><sup>_/_2</sup> _E_<sup>_Y_</sup> _z_ ˜ _∥_ 2 _< r_<sup>152</sup><sup>_._8</sup><sup>_ε_</sup> , and _s_<sup>2</sup> 1<sup>_|_E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_v_</sup> 1<sup>2</sup><sup>_⟨z, b_˜</sup><sup>_I_</sup> 1<sup>_⟩_]</sup><sup>_|_=</sup><sup>_s_2</sup> 1<sup>_|_E</sup><sup>_µ_</sup> _Y_<sup>[(</sup><sup>_v_</sup> 1<sup>_⊥_)2</sup><sup>_⟨z, b_˜</sup><sup>_I_</sup> 1<sup>_⟩_]</sup><sup>_|≤∥s_1</sup><sup>_v_</sup> 1<sup>_⊥∥_2</sup> _L_<sup>4</sup><sup>_∥z_˜</sup><sup>_∥_2</sup><sup>_<_23</sup><sup>_r_151</sup><sup>_ε_.</sup> For any _w ∈ S_<sup>_m−_1</sup> , split _|w_<sup>_⊤_</sup> _H_<sup>ˆ︁</sup> _zw| ≤∥z_ ˜ _∥_ 2 E _µY_ [ _|⟨z, b_ ˆ _I_ 1 _⟩|⟨w,_<sup>ˆ</sup> _b⟩_<sup>2</sup> ] at _S_ 1 := _r_<sup>1</sup><sup>_/_8+192</sup><sup>_._5</sup><sup>_ε_</sup> _> t_ 0. The contribution from _{|⟨z, b_ ˆ _I_ 1 _⟩| < S_ 1 _}_ is at most _∥z_ ˜ _∥_ 2 _S_ 1 _σ_ 1 _< r_<sup>1</sup><sup>_/_8+345</sup><sup>_._1</sup><sup>_ε_</sup> . On each nonempty dyadic shell _Fj_ := _{|⟨z, b_ ˆ _I_ 1 _⟩| ∈_ [ _Tj,_ 2 _Tj_ ) _}_ with _Tj_ := 2<sup>_j−_1</sup> _S_ 1 _≤ r_<sup>1</sup><sup>_/_2+150</sup><sup>_ε_</sup> , part (2) gives _pj_ := _µY_ ( _Fj_ ) _≤ p_ ¯ _j_ := _r_<sup>2</sup><sup>_α_1</sup> _Tj_<sup>_−_4</sup> _∈_ ( _r_<sup>_−_2</sup> _, r_<sup>_−_1</sup><sup>_/_2</sup> ], so _p_ ¯ _j < e_<sup>_−_1</sup> and ln(1 _/p_ ¯ _j_ ) _<_ 2 ln _r_ . Applying Lemma 2.2(3) on _A⊥_<sup>_⊤_</sup> with _H_ = _ww_<sup>_⊤_</sup> , AM–GM, and monotonicity of _p ↦→ p_ ln(1 _/p_ ) on (0 _, e_<sup>_−_1</sup> ] gives _pj_ E [ _Fj_ ][ _⟨w,_<sup>ˆ</sup> _b⟩_<sup>2</sup> ] _≤ µY_ 2 _σ_ 1 _p_ ¯ _j_ +4 _B_ 0 _p_ ¯ _j_ ln(1 _/p_ ¯ _j_ ) _<_ 8 _._ 5 _B_ 0(ln _r_ ) _p_ ¯ _j_ . Summing 2 _Tj ·_ 8 _._ 5 _B_ 0(ln _r_ ) _r_<sup>2</sup><sup>_α_1</sup> _Tj_<sup>_−_4</sup> over _j ≥_ 1 and multiplying by _∥z_ ˜ _∥_ 2 contributes less than 20(ln _r_ ) _r_<sup>1</sup><sup>_/_8+345</sup><sup>_._5</sup><sup>_ε_</sup> _<_ 0 _._ 1 _r_<sup>1</sup><sup>_/_8+347</sup><sup>_ε_</sup> , proving _∥H_<sup>ˆ︁</sup> _z∥_ op _<_ 1 _._ 1 _r_<sup>1</sup><sup>_/_8+347</sup><sup>_ε_</sup> . Now suppose toward a contradiction that _µX_ ( _σ⟨z, aI_ 1 _⟩≥ t_ ) _> e_<sup>_−t/ψ_</sup> for some _t > ψ_ ln 2, where necessarily _t ≤ r_<sup>1</sup><sup>_/_2+150</sup><sup>_ε_</sup> . Because _e_<sup>_−t/ψ_</sup> _>_ 6 _e_<sup>_−_</sup><sup><u>1</u></sup> 8<sup>_r_1</sup><sup>_/_2</sup><sup>_−_4</sup><sup>_._2</sup><sup>_ε_</sup> _≥_ 2 _µX_ ( _s_ 1 _u_ 1 _<_<sup><u>1</u></sup> 2<sup>_µ_0),theevent</sup> _E_ := _{σ⟨z, aI_ 1 _⟩≥ t, s_ 1 _u_ 1 _≥_<sup><u>1</u></sup> 2<sup>_µ_0</sup><sup>_}_satisfies</sup><sup>_µX_(</sup><sup>_E_)</sup><sup>_∈_(</sup><sup><u>1</u></sup> 2<sup>_e−t/ψ, t−_2],and</sup><sup>_ν_:=</sup><sup>_µ_</sup> _X_<sup>[</sup><sup>_E_]</sup> satisfies _dE_ := _D_ KL( _ν∥µX_ ) _∈_ (1 _,_ 2 _t/ψ_ ). Contracting the first identity of (3.3) against _−z_ ˜ under _ν_ and bounding the right-hand side via Lemmas 2.2(3) and 3.4(2) yields 2 _._ 9 _r_<sup>_−_1</sup><sup>_._6</sup><sup>_ε_</sup> _t <_ 2¯ _v_ 1 E _ν_ [︁( _s_ 1 _u_ 1)( _σ⟨z, aI_ 1 _⟩_ )]︁ _<_ 2 _._ 5 _r_ 1 _/_ 8+350 _εdE <_ 5 _r−_ 10 _εt,_ 

a contradiction. Summing over _σ ∈{±_ 1 _}_ (the bound being immediate for _t ≤ ψ_ ln 2) and exchanging _X_ and _Y_ proves part (3). 

## **5 Extracting Dense Quadratic Slices** 

In this section we extract from any biased KL-stable sign matrix a variance-weighted sub-exponential map _w_<sup>_Y_</sup> : _Y →_ R<sup>_d_</sup> of total variance _τw < r_<sup>1</sup><sup>_/_2</sup><sup>_−_760</sup><sup>_ε_</sup> whose hollow quadratic slices of _A_<sup>_⊤_</sup> dc<sup>havemean-</sup> square Frobenius norm exceeding _r_<sup>_−_3400</sup><sup>_ε_</sup> . 

22 

### **5.1 Self-Normalized Matrix Khintchine and a** (3 _,_ 3 _,_ 3) **-Hölder Fourth-Moment Lift** 

We first establish a self-normalized matrix Khintchine decoupling inequality under small expected _χ_<sup>2</sup> divergence from a product of biased Rademacher bits, followed by an uncentered (3 _,_ 3 _,_ 3)-Hölder fourth-moment lift for symmetric 3-tensors. 

**Lemma 5.1** (Self-normalized matrix Khintchine and _χ_<sup>2</sup> -transfer inequality) **.** _Let X, Y be finite nonempty sets, let µ_ = _µX × µY ∈_ ∆( _X × Y_ ) _, let S ∈{−_ 1 _,_ +1 _}_<sup>_X×Y_</sup> _satisfy µ_ ˜0 := E _µ_ [ _S_ ] _∈_ ( _−_ 1 _,_ 1) _, and set A_<sup>˜</sup> ( _x, y_ ) := ( _S_ ( _x, y_ ) _− µ_ ˜0) _/_ ~~√~~ 1 _− µ_ ˜<sup>2</sup> 0<sup>_andC_0:=(1 +</sup><sup>_|µ_˜0</sup><sup>_|_)</sup><sup>_/_</sup> ~~√~~ 1 _− µ_ ˜<sup>2</sup> 0<sup>_.Foranintegerk≥_1</sup> _and_ **y** = ( _y_ 1 _, . . . , yk_ ) _∈ Y_<sup>_k_</sup> _, define p_ **y** ( _w_ ) := _µX_ ( _{x ∈ X_ : ( _S_ ( _x, y_ 1) _, . . . , S_ ( _x, yk_ )) = _w}_ ) _, p_ 0( _w_ ) := ∏︁ _ks_ =1 1+ _<u>µ</u>_ ˜20 _ws for w ∈{−_ 1 _,_ +1 _}_<sup>_k_</sup> _, and_ 



<!-- Start of picture text -->
χ 2 S,µ ( y ) := ∑︂ p 0( w )(︂ p y ( w ) )︂2 .<br>p 0( w ) − 1<br>w∈{− 1 , +1 } k<br><!-- End of picture text -->

_If_ E **y** _∼µ⊗Y k_<sup>[</sup><sup>_χ_</sup> _S,µ_<sup>2(</sup><sup>**y**)]</sup><sup>_≤_0</sup><sup>_._02</sup><sup>_,thenforeveryintegerN≥_2</sup><sup>_,every_Φ:</sup><sup>_Y→_S</sup><sup>_N,andeveryv_(</sup><sup>_·_):</sup><sup>_X→_</sup> _S_<sup>_N−_1</sup> _,_ 



<!-- Start of picture text -->
0 √ ln  N + 1<br>(︂E( x,y ) ∼µ [︁ A ˜( x, y ) ⟨vx,  Φ( y ) vx⟩ ]︁ )︂2 ≤ 27  C 2 √ k E( x,y ) ∼µ [︁ ∥ Φ( y ) vx∥ 22]︁ .<br><!-- End of picture text -->

_Proof._ We begin with the standard Rademacher trace moment bound: for _Y_ 1 _, . . . , Yk ∈_ S<sup>_N_</sup> with _V_ :=<sup>∑︁</sup><sup>_k_</sup> _s_ =1<sup>_Y_</sup> _s_<sup>2,</sup><sup>_ϵ∼_Unif</sup> _{−_ 1 _,_ +1 _}_<sup>_k_,and</sup><sup>_W_:=∑︁</sup> _s_<sup>_k_</sup> =1<sup>_ϵsYs_,inductionon</sup><sup>_q≥_1givesE</sup><sup>_ϵ_[tr(</sup><sup>_W_2</sup><sup>_q_)]</sup><sup>_≤_</sup> (2 _q −_ 1)!! _N ∥V ∥_<sup>_q_</sup> op<sup>.Indeed,</sup><sup>_q_= 1followsfromE[tr(</sup><sup>_W_2)] = tr(</sup><sup>_V_)</sup><sup>_≤N∥V ∥_op,andfor</sup><sup>_q≥_2,drawing</sup> = _d I ∼_ Unif [ _k_ ] independently of _ϵ_ and setting ∆:= 2 _ϵI YI_ and _W_<sup>_′_</sup> := _W −_ ∆gives ( _W, W_<sup>_′_</sup> _,_ ∆) ( _W_<sup>_′_</sup> _, W, −_ ∆) and E _I_ [ _W_<sup>_′_</sup> _| ϵ_ ] = (1 _− k_<sup><u>2</u>)</sup><sup>_W_,whence</sup> 



<!-- Start of picture text -->
2 q− 2<br>4<br>k E [︁tr( W  2 q )]︁ = E[︁tr(︁∆( W  2 q− 1  − ( W ′ )2 q− 1))︁]︁ = ∑︂ E[︁tr(︁∆ W j ∆( W ′ )2 q− 2 −j )︁]︁ .<br>j =0<br><!-- End of picture text -->

_<u>j</u>_ Expanding in orthonormal eigenbases of _W_ and _W_<sup>_′_</sup> and applying _λ_<sup>_j_</sup> _a_<sup>_ν_</sup> _b_<sup>2</sup><sup>_q−_2</sup><sup>_−j_</sup> _≤_ 2 _q−_ 2<sup>_λ_</sup> _a_<sup>2</sup><sup>_q−_2</sup> + 2 _<u>q</u>_ 2 _−q−_ 2 _−_ 2 _<u>j</u>_<sup>_ν_</sup> _b_<sup>2</sup><sup>_q−_2</sup> together with E _I_ [∆<sup>2</sup> _| ϵ_ ] = _k_<sup><u>4</u></sup><sup>_V_,whichsatisfies</sup> _k_<sup><u>4</u></sup><sup>_V⪯_</sup> _k_<sup><u>4</u></sup><sup>_∥V ∥_op</sup><sup>_IN_,yieldsE[tr(</sup><sup>_W_2</sup><sup>_q_)]</sup><sup>_≤_</sup> (2 _q −_ 1) _∥V ∥_ op E[tr( _W_<sup>2</sup><sup>_q−_2</sup> )], completing the induction. Since (2 _q −_ 1)!! _≤ q_<sup>_q_</sup> , choosing _q_ := _⌈_ ln _N ⌉_ and applying Jensen’s inequality gives E _ϵ_ [ _∥W ∥_<sup>2</sup> op<sup>]</sup><sup>_≤_(E[tr(</sup><sup>_W_2</sup><sup>_q_)])1</sup><sup>_/q≤e_(ln</sup><sup>_N_+ 1)</sup><sup>_∥V ∥_op.</sup> Next, <u>given</u> _X_ 1 _, . . . , Xk ∈_ S<sup>_N_</sup> , _V_ :=<sup>∑︁</sup><sup>_k_</sup> _s_ =1<sup>_X_</sup> _s_<sup>2,and</sup><sup>_µ_1</sup><sup>_>_0,definetheresolventweight</sup><sup>_P_:=</sup> ( _IN_ + _µ_<sup>_−_</sup> 1<sup>1</sup> _V_ )<sup>_−_1</sup><sup>_/_2</sup> , _Q_ := _IN − P_ , and _M_ ( _w_ ˜) :=<sup>∑︁</sup><sup>_k_</sup> _s_ =1<sup>_w_˜</sup><sup>_sXs_.Forindependentcenteredvariables</sup> _w_ ˜ _s ∈_ [ _−C_ 0 _, C_ 0] and an independent copy _w_ ˜<sup>_′_</sup> , symmetrizing _Ys_ := ( _w_ ˜ _s − w_ ˜ _s_<sup>_′_)</sup><sup>_PXsP_,whichsatisfies</sup> ∑︁ _ks_ =1<sup>_Y_</sup> _s_<sup>2</sup><sup>_⪯_4</sup><sup>_C_</sup> 0<sup>2</sup><sup>_P_</sup> _V P ⪯_ 4 _C_ 0<sup>2</sup><sup>_µ_1</sup><sup>_IN_,givesE</sup><sup>_w_˜[</sup><sup>_∥PM_(</sup><sup>_w_˜)</sup><sup>_P∥_2</sup> op<sup>]</sup><sup>_≤_4</sup><sup>_eC_</sup> 0<sup>2(ln</sup><sup>_N_+ 1)</sup><sup>_µ_1.Moreover,since</sup> (1 _−_ (1 + _t_ )<sup>_−_1</sup><sup>_/_2</sup> )<sup>2</sup> _≤ t_ for _t ≥_ 0 implies _Q_<sup>2</sup> _⪯ µ_<sup>_−_</sup> 1<sup>1</sup> _V_ , for any _v ∈ S_<sup>_N−_1</sup> and _w_ ˜ _∈_ [ _−C_ 0 _, C_ 0]<sup>_k_</sup> we write _⟨v, M_ ( _w_ ˜) _v⟩_ = _⟨v, PM_ ( _w_ ˜) _Pv⟩_ +<sup><u>∑</u></sup><sup>_k_</sup> _s_<sup>︁</sup> =1<sup>_⟨Xs_(</sup><sup>_P_+</sup><sup>_IN_)</sup><sup>_v,w_˜</sup><sup>_sQv⟩_andapplyCauchy–Schwarzover</sup><sup>_s ∈_[</sup><sup>_k_]</sup> using ( _P_ + _IN_ ) _V_ ( _P_ + _IN_ ) _⪯_ 4 _V_ and _∥Qv∥_ 2 _≤ µ_<sup>_−_</sup> 1<sup>1</sup><sup>_/_2</sup> _⟨v, V v⟩_<sup>1</sup><sup>_/_2</sup> to obtain 



<!-- Start of picture text -->
⟨v, M ( ˜ w ) v⟩ ≤∥PM ( ˜ w ) P ∥ op + 2 C 0 √ k/µ 1  ⟨v, V v⟩.<br><!-- End of picture text -->

Now set _E_ := E _µ_ [ _A_<sup>˜</sup> ( _x, y_ ) _⟨vx,_ Φ( _y_ ) _vx⟩_ ] and _V_ 0 := E _µ_ [ _∥_ Φ( _y_ ) _vx∥_ 2<sup>2];if</sup><sup>_V_0= 0,then</sup><sup>_E_= 0 by Cauchy–</sup> Schwarz. Assume _V_ 0 _>_ 0, apply the resolvent split to _Xs_ := Φ( _ys_ ) and _w_ ˜ _s_ := ( _S_ ( _x, ys_ ) _−µ_ ˜0) _/_ ~~√~~ 1 _− µ_ ˜<sup>2</sup> 0<sup>,</sup> 

23 

transfer E _x∼µX_ [ _∥PM_ ( _w_ ˜) _P ∥_ op] from _p_ **y** to _p_ 0 via Cauchy–Schwarz at factor (1 + _χ_<sup>2</sup> _S,µ_<sup>(</sup><sup>**y**))1</sup><sup>_/_2,and</sup> average over **y** _∼ µ_<sup>_⊗_</sup> _Y_<sup>_k_</sup> to obtain 

_k|E| ≤_ 2 _~~√~~_ 1 _._ 02 _e C_ 0 _~~√~~_ ln _N_ + 1 _µ_<sup>1</sup> 1<sup>_/_2</sup> + 2 _C_ 0 _k_<sup>3</sup><sup>_/_2</sup> _V_ 0 _µ_<sup>_−_</sup> 1<sup>1</sup><sup>_/_2</sup> _._ Optimizing over _µ_ 1 _>_ 0, dividing by _k_ , squaring, and using _e_ =<sup>∑︁</sup><sup>_∞_</sup> _n_ =0 _n_ <u>1!</u><sup>_<_</sup><sup><u>163</u></sup> 60<sup>+</sup> 6001<sup>=</sup><sup><u>1631</u></sup> 600<sup>sothat</sup> 256 _·_ 1 _._ 02 _e <_ 27<sup>2</sup> completes the proof. **Lemma 5.2** (Uncentered (3 _,_ 3 _,_ 3)-Hölder fourth-moment lift) **.** _Let µ_ ˜ _X ∈_ ∆( _G_ ) _on a finite nonempty set G, let d∗ ≥_ 1 _be an integer, and let_ ( _T_<sup>ˆ︁</sup> _s,t,u_ ) _s,t,u∈_ [ _d∗_ ] _be a real_ 3 _-tensor invariant under all permutations of_ ( _s, t, u_ ) _. Define_ ( _M_<sup>ˆ︂</sup> _u_ ) _s,t_ := _T_<sup>ˆ︁</sup> _s,t,u, M_<sup>ˆ︂</sup> ( _z_ ) :=<sup>∑︁</sup><sup>_d_</sup> _u_<sup>_∗_</sup> =1<sup>_zu_ˆ︂</sup> _Mu ∈_ S<sup>_d∗_</sup> _, and_ Φˆ︁ ( _H_ ) :=<sup>∑︁</sup><sup>_d_</sup> _u∗_ =1 _M_<sup>ˆ︂</sup> _uHM_<sup>ˆ︂</sup> _u ∈_ S<sup>_d∗_</sup> _for H ∈_ S<sup>_d∗_</sup> _, and suppose ∥_ Φ<sup>ˆ︁</sup> ( _Id∗_ ) _∥_ op _≤_ Λ1 _with_ Λ1 _>_ 0 _. Then_ Φˆ︁ ( _zz⊤_ ) = _M_ ˆ︂( _z_ )<sup>2</sup> _,_ 0 _⪯_ Φ<sup>ˆ︁</sup> ( _H_ ) _⪯_ Λ1 _∥H∥_ op _Id∗ for all H ∈_ S<sup>_d_</sup> +<sup>_∗,andforanymapw_ˆ:</sup><sup>_G→_R</sup><sup>_d∗_</sup> _satisfying_ max _x∈G ∥w_ ˆ( _x_ ) _∥_ 2 _≤ W∞ with W∞ >_ 0 _and M_ 4 := E _µ_ ˜ _X_ [tr( _M_<sup>ˆ︂</sup> ( _w_ ˆ)<sup>4</sup> )] _>_ 0 _, we have_ E _x,x′∼µ_ ˜ _X_ [ _⟨w_ ˆ( _x_ ) _, w_ ˆ( _x_<sup>_′_</sup> ) _⟩_<sup>4</sup> ] _>_ 0 _and there exists u∗ ∈ S_<sup>_d∗−_1</sup> _satisfying_ 



<!-- Start of picture text -->
M 3 4<br>tr(︂Φˆ︁ (︁ˆ︂ M ( u∗ ) 2)︁2)︂ ≥ d∗ Λ 2 1 W  4 ∞ E x,x′∼µ ˜ X [ ⟨w ˆ( x ) , w ˆ( x′ ) ⟩ 4] .<br>Proof. Permutation symmetry gives ( M ˆ︂ ( z )) s,u = ∑︁ t d =1 ∗ zt  ˆ︁ Ts,t,u = ( M  ˆ︂ uz ) s , and hence<br>d∗<br>Φ(ˆ︁ zz ⊤ ) = ∑︂( M ˆ︂ uz )( M ˆ︂ uz ) ⊤ = M ˆ︂ ( z ) 2 ,<br>u =1<br><!-- End of picture text -->

while for _H ∈_ S<sup>_d_</sup> +<sup>_∗_thebound0</sup><sup>_⪯H⪯∥H∥_op</sup><sup>_Id_</sup> _∗_<sup>gives0</sup><sup>_⪯_Φˆ︁(</sup><sup>_H_)</sup><sup>_⪯∥H∥_op ˆ︁Φ(</sup><sup>_Id_</sup> _∗_<sup>)</sup><sup>_⪯_Λ1</sup><sup>_∥H∥_op</sup><sup>_Id_</sup> _∗_<sup>.On</sup> the Hilbert space _V_ := (S<sup>_d∗_</sup> _, ⟨·, ·⟩F_ ) of dimension _D_ :=<sup><u>1</u></sup> 2<sup>_d∗_(</sup><sup>_d∗_+ 1),definetheself-adjointpositive</sup> semidefinite operators _A_ := Φ<sup>ˆ︁2</sup> and 



<!-- Start of picture text -->
C ( H ) := E µ ˜ X [︁ ⟨w ˆ ˆ w⊤, H⟩F w ˆ ˆ w⊤ ]︁ .<br><!-- End of picture text -->

Expanding in orthonormal eigenbases _{Ei}_<sup>_D_</sup> _i_ =1<sup>of</sup><sup>_C_witheigenvalues</sup><sup>_ci≥_0and</sup><sup>_{Fj}D_</sup> _j_ =1<sup>of</sup><sup>_A_with</sup> eigenvalues _aj ≥_ 0, and putting _ωi,j_ := _⟨Ei, Fj⟩F_<sup>2</sup><sup>_≥_0sothat∑︁</sup><sup>_D_</sup> _i_ =1<sup>_ωi,j_=∑︁</sup><sup>_D_</sup> _j_ =1<sup>_ωi,j_=1,Hölder’s</sup> inequality with exponents (3 _,_ 3 _,_ 3) yields 



<!-- Start of picture text -->
(︁tr( CA ))︁3 = ∑︂ (︁ ωi,j 1 / 3 a 1 j / 3 )︁(︁ ωi,j 1 / 3 c i 2 / 3 )︁(︁ ωi,j 1 / 3 c i 1 / 3 a 2 j / 3 )︁ ≤ tr( A ) tr( C 2 ) tr( CA 2 ) .<br>(︄ i,jD =1 )︄3<br><!-- End of picture text -->

Here tr( _CA_ ) = E _µ_ ˜ _X_ [ _∥_ Φ<sup>ˆ︁</sup> ( _w_ ˆ ˆ _w_<sup>_⊤_</sup> ) _∥_<sup>2</sup> _F_<sup>] =</sup><sup>_M_4</sup><sup>_>_0,tr(</sup><sup>_C_2) = E</sup><sup>_x,x′∼µ_˜</sup> _X_<sup>[</sup><sup>_⟨w_ˆ(</sup><sup>_x_)</sup><sup>_,w_ˆ(</sup><sup>_x′_)</sup><sup>_⟩_4]</sup><sup>_>_0since</sup><sup>_C̸_= 0,and</sup> because tr( _M_<sup>ˆ︂</sup> _uM_<sup>ˆ︂</sup> _v_ ) = (Φ<sup>ˆ︁</sup> ( _Id∗_ )) _u,v_ , we have tr( _A_ ) _≤_<sup>∑︁</sup><sup>_d_</sup> _a,b_<sup>_∗_</sup> =1<sup>_∥_∑︁</sup> _u_<sup>_d∗_</sup> =1 _M_<sup>ˆ︂</sup> _ueae_<sup>_⊤_</sup> _b M_<sup>ˆ︂</sup> _u∥_<sup>2</sup> _F_<sup>=</sup><sup>_∥_Φˆ︁(</sup><sup>_Id_</sup> _∗_<sup>)</sup><sup>_∥_2</sup> _F_<sup>_≤_</sup> _d∗_ Λ<sup>2</sup> 1<sup>.Selecting</sup><sup>_x_0</sup><sup>_∈_supp(</sup><sup>_µ_˜</sup><sup>_X_)maximizing</sup><sup>_∥_Φˆ︁2(</sup><sup>_w_ˆ(</sup><sup>_x_)</sup><sup>_w_ˆ(</sup><sup>_x_)</sup><sup>_⊤_)</sup><sup>_∥_2</sup> _F_<sup>_≥_tr(</sup><sup>_CA_2)</sup><sup>_>_0andsetting</sup><sup>_u∗_:=</sup> _w_ ˆ( _x_ 0) _/∥w_ ˆ( _x_ 0) _∥_ 2 _∈ S_<sup>_d∗−_1</sup> gives tr( _CA_<sup>2</sup> ) _≤ W∞_<sup>4tr(Φ(ˆ︁ˆ︂</sup> _M_ ( _u∗_ )<sup>2</sup> )<sup>2</sup> ), establishing the claim. 

### **5.2 Construction of the Weighted Slice Map** 

We now combine multi-column _χ_<sup>2</sup> decoupling on typical rows, the Σ<sup>1</sup><sup>_/_2</sup> -weighted cubic slice energy on _I_ 0, a tensor-power application of Lemma 5.1, and Lemma 5.2 on _I_ 1 to construct the variance-weighted hollow slice map _w_<sup>_Y_</sup> . 

24 

**Proposition 5.3** (Extraction of a dense weighted hollow quadratic slice map) **.** _Suppose_ ( _X, Y, µ, S_ ) _satisfies conditions (1)–(4) of Theorem 3.1 at r ≥ R_ 0 _, and fix a µ-deflated SVD with v_ ¯1 _≥_ 0 _as in Lemma 3.4. Then there exist an integer d ∈_ [2 _, r_ ] _, weights µ_ 1 _, . . . , µd ∈_ (0 _,_ 1] _satisfying τw_ :=<sup>∑︁</sup><sup>_d_</sup> _a_ =1<sup>_µa<r_1</sup><sup>_/_2</sup><sup>_−_760</sup><sup>_ε,andorthonormalvectorse_1</sup><sup>_, . . . , ed∈SI_1</sup><sup>_suchthat,settingw_˜</sup><sup>_Y_(</sup><sup>_y_):=</sup> ( _⟨ea, bI_ 1( _y_ ) _⟩_ )<sup>_d_</sup> _a_ =1<sup>_andwY_(</sup><sup>_y_) := (</sup><sup>_~~√~~_</sup> _<u>µa</u> w_ ˜ _a_<sup>_Y_(</sup><sup>_y_))</sup><sup>_d_</sup> _a_ =1<sup>_∈_R</sup><sup>_d:_</sup> 

_(1) w_ ˜<sup>_Y_</sup> _is_ ( _µY , ψ_ ) _-isotropic sub-exponential and satisfies_ E _µY_ [ _⟨u, w_ ˜<sup>_Y_</sup> _⟩_<sup>4</sup> ] _< K_ 4 := _r_<sup>2</sup><sup>_α_1+</sup><sup>_ε_</sup> = _r_<sup>771</sup><sup>_ε_</sup> _for all u ∈ S_<sup>_d−_1</sup> _, ∥w_<sup>_Y_</sup> ( _y_ ) _∥_ 2 _≤∥w_ ˜<sup>_Y_</sup> ( _y_ ) _∥_ 2 _≤ r_<sup>1</sup><sup>_/_2+</sup><sup>_β_1</sup> _for all y ∈ Y , and_ 



<!-- Start of picture text -->
s<br>µY (︁ w ˜ Y  ( y ) ⊤Qw  ˜ Y  ( y )  ≥ 2 tr( Q ) +  s )︁ ≤ exp(︂ − )︂<br>4 B 0 r 1 / 2+ β 1<br><!-- End of picture text -->

_for all Q ∈_ S<sup>_d_</sup> +<sup>_withQ ⪯Idandalls ≥_0</sup><sup>_._</sup> 

_(2) The hollow quadratic slice matrices_<sup>˚</sup> _Lx_<sup>(</sup><sup>_wY_)</sup> _∈_ S<sup>_d_</sup> _for x ∈ X formed from A_<sup>_⊤_</sup> dc<sup>_andwYunderµY_</sup> _satisfy_ E _x∼µX_ [ _∥_<sup>˚</sup> _Lx_<sup>(</sup><sup>_wY_)</sup> _∥_<sup>2</sup> _F_<sup>]</sup><sup>_> r−_3400</sup><sup>_ε._</sup> _Proof._ Note first that for any decomposition _C_ = _B_ + _R_ in S<sup>_I_</sup> , Young’s inequality and Cauchy– Schwarz in an orthonormal eigenbasis of _C_ give _|_ tr( _C_<sup>3</sup> _B_ ) _| ≤_<sup><u>3</u></sup> 4<sup>tr(</sup><sup>_C_4) +</sup><sup><u>1</u></sup> 4<sup>tr(</sup><sup>_B_4)and</sup><sup>_|_tr(</sup><sup>_C_3</sup><sup>_R_)</sup><sup>_| ≤_</sup> _∥C∥_ op(tr( _C_<sup>4</sup> ))<sup>1</sup><sup>_/_2</sup> _∥R∥F ≤_ 8<sup><u>1</u>tr(</sup><sup>_C_4) + 2</sup><sup>_∥C∥_2</sup> op<sup>_∥R∥_</sup> _F_<sup>2,whence</sup> 



<!-- Start of picture text -->
tr( C 4 ) ≤ 2 tr( B 4 ) + 16 ∥C∥ 2 op ∥R∥ F 2 . (5.1)<br><!-- End of picture text -->

Apply Proposition 4.3 at ( _β_ 0 _, α_ 0) = (12 _ε,_ 42 _ε_ ) on _I_ 0 and at ( _β_ 1 _, α_ 1) = (150 _ε,_ 385 _ε_ ) on _I_ 1 to obtain _W∗_ ( _I_ 0) _⊆_ R<sup>_I_0</sup> with dim _W∗_ ( _I_ 0) _< r_<sup>1</sup><sup>_−_31</sup><sup>_ε_</sup> and _W∗_ := _W∗_ ( _I_ 1) _⊆_ R<sup>_I_1</sup> with dim _W∗ < r_<sup>1</sup><sup>_−_303</sup><sup>_ε_</sup> , so _V∗_ := _V∗_ ( _I_ 1) = _W∗_<sup>_⊥∩_R</sup><sup>_I_1hasdimension</sup><sup>_d∗_:= dim</sup><sup>_V∗≥|I_0</sup><sup>_| −_dim</sup><sup>_W∗>_3</sup><sup>_._7</sup><sup>_r_1</sup><sup>_−_8</sup><sup>_._4</sup><sup>_ε≥_2.Put</sup><sup>_U_0:=</sup> _W∗_ ( _I_ 0) + Σ<sup>_−_</sup> _I_ 0<sup>1</sup><sup>_PI_</sup> 0<sup>(</sup><sup>_W∗_)</sup><sup>_⊆_R</sup><sup>_I_0,whichsatisfiesdim</sup><sup>_U_0</sup><sup>_<_2</sup><sup>_r_1</sup><sup>_−_31</sup><sup>_ε_,andset</sup><sup>_V_0:=</sup><sup>_U_</sup> 0<sup>_⊥∩_R</sup><sup>_I_0</sup><sup>_⊆V∗_(</sup><sup>_I_0);</sup> by construction, Σ<sup>_−_</sup> _I_ 0<sup>1(</sup><sup>_V_0)</sup><sup>_⊆V∗_,andhence</sup><sup>_PV_</sup> _∗_<sup>Σ</sup> _I_<sup>_−_</sup> 0<sup>1</sup><sup>_PV_</sup> 0<sup>= Σ</sup> _I_<sup>_−_</sup> 0<sup>1</sup><sup>_PV_</sup> 0<sup>.</sup> We first show that _k_ := _⌊r_<sup>1</sup><sup>_/_2</sup><sup>_−_13</sup><sup>_ε_</sup> _⌋≥_ 2 independent columns decouple in _χ_<sup>2</sup> divergence on the typical row event 



<!-- Start of picture text -->
GX := {︁ x ∈ X :  |cX ( x ) | ≤ r− 1 / 4+1 . 5 ε, |g 1 X ( x ) | ≤ r− 1 / 2+3 . 6 ε, ∥a ˆ( x ) ∥ 2 2 ≤ 3 √ r } ︁ .<br><!-- End of picture text -->

By Lemma 3.4(1)–(2), we have _µX_ ( _X \GX_ ) _<_ 4 _e_<sup>_−_</sup> 4<sup><u>1</u></sup><sup>_r_2</sup><sup>_ε_</sup> _< r_<sup>_−_108</sup> . Set _µ_ ˜ _X_ := _µ_<sup>[</sup> _X_<sup>_GX_]</sup> , _µ_ ˜0 := E _µ_ ˜ _X ×µY_ [ _S_ ] _∈_ [2 _._ 99 _r_<sup>_−_1</sup><sup>_._6</sup><sup>_ε_</sup> _,_ 1 _−_ 1 _._ 99 _r_<sup>_−_3</sup><sup>_._2</sup><sup>_ε_</sup> ] (so 1 _− µ_ ˜<sup>2</sup> 0<sup>_>_3</sup><sup>_._9</sup><sup>_r−_3</sup><sup>_._2</sup><sup>_ε_),and</sup> _K_<sup>˜︂</sup> ( _x, x_<sup>_′_</sup> ) := E _µY_ [( _S_ ( _x, ·_ ) _− µ_ ˜0)( _S_ ( _x_<sup>_′_</sup> _, ·_ ) _− µ_ ˜0)]. For _x, x_<sup>_′_</sup> _∈GX_ , Lemma 3.4(1) gives _u_ 1( _x_ ) _∈_ (0 _._ 99 _,_ 1 _._ 01), _|u_ 1( _x_ )<sup>2</sup> _−_ 1 _| <_ 0 _._ 71 _r_<sup>_−_1</sup><sup>_/_4+3</sup><sup>_._1</sup><sup>_ε_</sup> , _|A⊥_ ( _x, y_ ) _| <_ 2 _._ 01, _|_ E _µY_ [ _A⊥_ ( _x, ·_ )] _| <_ 1 _._ 01 _r_<sup>_−_1</sup><sup>_/_2+4</sup><sup>_._2</sup><sup>_ε_</sup> , and _|s_ 1 _u_ 1( _x_ ) _v_ ¯1 _− µ_ ˜0 _| <_ 1 _._ 01 _r_<sup>_−_1</sup><sup>_/_4+1</sup><sup>_._5</sup><sup>_ε_</sup> ; expanding _S_ ( _x, y_ ) _− µ_ ˜0 = _A⊥_ ( _x, y_ ) + _s_ 1 _u_ 1( _x_ ) _v_ 1<sup>_⊥_(</sup><sup>_y_)+(</sup><sup>_s_1</sup><sup>_u_1(</sup><sup>_x_)</sup><sup>_v_¯1</sup><sup>_−µ_˜0)showsthat</sup><sup>_K⊥_(</sup><sup>_x, x′_):=</sup> ∑︁ _mj_ =1<sup>_σ_</sup> _j_<sup>2</sup><sup>_aj_(</sup><sup>_x_)</sup><sup>_aj_(</sup><sup>_x′_)satisfies</sup><sup>_|_</sup> _K_<sup>˜︂</sup> ( _x, x_<sup>_′_</sup> ) _− K⊥_ ( _x, x_<sup>_′_</sup> ) _| <_ 3 _r_<sup>_−_1</sup><sup>_/_2+4</sup><sup>_._2</sup><sup>_ε_</sup> . Fix _x_<sup>_′_</sup> _∈GX_ , put _wx′_ := Σ _a_ ( _x_<sup>_′_</sup> ) with _∥wx′∥_ 2 _≤_ 1 and _H_<sup>ˆ︁</sup> _x′_ :=<sup>∑︁</sup><sup>_m_</sup> _j_ =1<sup>(</sup><sup>_wx′_)</sup><sup>_j_ˆ︂</sup> _Mj_<sup>_Y_</sup> = Σ<sup>1</sup><sup>_/_2</sup> E _µY_ [ _A⊥_ ( _x_<sup>_′_</sup> _, ·_ ) _bb_<sup>_⊤_</sup> ]Σ<sup>1</sup><sup>_/_2</sup> , which obeys _∥H_<sup>ˆ︁</sup> _x′∥_ op _≤_ 2 _._ 01 _σ_ 1 and _∥H_<sup>ˆ︁</sup> _x′∥F <_ 2 _._ 9 _r_<sup>_−_1</sup><sup>_/_4+2</sup><sup>_._8</sup><sup>_ε_</sup> by Lemma 2.2(2), while _∥_ Σ<sup>1</sup><sup>_/_2</sup> _E_<sup>_Y_</sup> _wx′∥_ 2 _< r_<sup>_−_1</sup><sup>_/_2+2</sup><sup>_._8</sup><sup>_ε_</sup> and _s_<sup>2</sup> 1<sup>_|_E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_v_</sup> 1<sup>2</sup><sup>_A⊥_(</sup><sup>_x′, ·_)]</sup><sup>_|<_1</sup><sup>_._1</sup><sup>_r−_1</sup><sup>_/_2+4</sup><sup>_._2</sup><sup>_ε_.Set</sup><sup>_τK_:=5</sup><sup>_r−_1</sup><sup>_/_2+8</sup><sup>_._2</sup><sup>_ε_.Whenever</sup><sup>_Eσ_:=</sup><sup>_{x∈GX_:</sup> _σK_<sup>˜︂</sup> ( _x, x_<sup>_′_</sup> ) _≥ s}_ is nonempty for _σ ∈{±_ 1 _}_ and _s ≥ τK_ , contracting the first line of (3.3) against _−σwx′_ under _ν_ := _µ_<sup>[</sup> _X_<sup>_Eσ_]</sup> (whose KL divergence _dE_ := _D_ KL( _ν∥µX_ ) satisfies _dE ≤_ ln(1 _/µ_ ˜ _X_ ( _Eσ_ )) + 1) via Lemma 2.2(3) gives 5 _._ 1 _r_<sup>_−_1</sup><sup>_._6</sup><sup>_ε_</sup> _s <_ 11 _r_<sup>_−_1</sup><sup>_/_2+6</sup><sup>_._6</sup><sup>_ε_</sup> max(1 _, dE_ ), forcing _dE > τ_<sup><u>2</u></sup> _K_<sup>_<u>s</u>≥_1 +</sup> _τsK_<sup>andhence</sup> _µ_ ˜ _X_ ( _|K_<sup>˜︂</sup> ( _·, x_<sup>_′_</sup> ) _| ≥ s_ ) _≤_ 2 _e e_<sup>_−s/τK_</sup> for all _s >_ 0. Expanding<sup>_<u>p</u>_</sup> _p_<sup>**<u>y</u>**</sup> 0(<sup><u>(</u></sup> _w_<sup>_w_</sup> )<sup><u>)</u></sup><sup>_−_1inthe</sup><sup>_L_2(</sup><sup>_p_0)-orthonormalWalsh</sup> basis of ( _w_ 1 _, . . . , wk_ ) yields 



<!-- Start of picture text -->
k k K m 0 ] k<br>X [˜︂<br>E y ∼µ⊗Y k [︁ χ 2 S,µ ˜ X ×µY ( y ) ]︁ = m ∑︂0=1 (︄ m 0)︄ E(1 µ ˜  −⊗ 2 µ ˜ 2 0 ) m 0 < 1 . 1  r− 8 . 8 ε  + m ∑︂0=2 2 e (︁1 . 4  r− 1 . 6 ε )︁ m 0 < 0 . 02 .<br><!-- End of picture text -->

25 

Second, we establish a polynomial lower bound on the Σ<sup>1</sup><sup>_/_2</sup> -weighted cubic slice energy on _V_ 0. Set _L_<sup>ˆ︁</sup> _y,I_ 0 := E _x∼µX_ [ _A⊥_ ( _x, y_ ) _a_ ˆ _I_ 0( _x_ ) _a_ ˆ _I_ 0( _x_ )<sup>_⊤_</sup> ] _∈_ S<sup>_I_0</sup> , _L_<sup>ˆ︁</sup> _y,V_ 0 := _PV_ 0 _L_<sup>ˆ︁</sup> _y,I_ 0 _PV_ 0, _E_<sup>ˆ︁</sup> _V_ 0 := E _µY_ [ _∥L_<sup>ˆ︁</sup> _y,V_ 0 _∥F_<sup>2],</sup> _h_ ˆ _V_ ( _x, y_ ) := _⟨a_ ˆ _I_ 0( _x_ ) _, L_<sup>ˆ︁</sup> _y,V_ 0 _a_ ˆ _I_ 0( _x_ ) _⟩_ , and _Dx_ := E _y∼µY_ [ _A⊥_ ( _x, y_ )<sup>ˆ</sup> _b_ ( _y_ )<sup>ˆ</sup> _b_ ( _y_ )<sup>_⊤_</sup> ] _∈_ S<sup>_m_</sup> . Applying Lemma 2.2(2) to _f_ = _⟨v,_ ˆ _aI_ 0 _⟩_ for _v ∈ S_<sup>_I_0</sup> gives _∥_ E _µY_ [ _L_<sup>ˆ︁2</sup> _y,I_ 0<sup>]</sup><sup>_∥_op</sup><sup>_≤_8</sup><sup>_B_0</sup><sup>_σ_</sup> 1<sup>3+2</sup><sup>_σ_1</sup><sup>_∥_Σ1</sup><sup>_/_2</sup><sup>_a_¯</sup><sup>_∥_2</sup> 2<sup>_<_</sup> 8 _._ 01 _r_<sup>_−_3</sup><sup>_/_2+10</sup><sup>_._8</sup><sup>_ε_</sup> , and symmetrically _∥_ E _µX_ [ _Dx_<sup>2]</sup><sup>_∥_op</sup><sup>_<_8</sup><sup>_._01</sup><sup>_r−_3</sup><sup>_/_2+10</sup><sup>_._8</sup><sup>_ε_.Multiplyingthe</sup><sup>_Y_-sidefirst</sup> identity of (3.3) by _σjbj_ ( _y_ ), taking E _µY_ , and summing over _j ∈ I_ 0 produces left-hand side _−_ 2 _s_ 1 _u_ ¯1 _v_ ¯1 ∑︁ _j∈I_ 0<sup>_σ_</sup> _j_<sup>2</sup><sup>_−_2</sup><sup>_u_¯1</sup> ∑︁ _j∈I_ 0<sup>_σ_</sup> _j_<sup>2</sup><sup>_E_</sup> _j,j_<sup>_Y<−_21</sup><sup>_._89</sup><sup>_r−_4</sup><sup>_._8</sup><sup>_ε_.Ontheright-handside,Cauchy–Schwarz</sup> and Lemma 2.2(2) bound _|_<sup>∑︁</sup> _j,i,i_<sup>_′_</sup> _∈I_ 0<sup>_σj_(</sup> _M_<sup>ˆ︂</sup> _j_<sup>_X_)</sup><sup>_i,i′_(</sup> _M_<sup>ˆ︂</sup> _j_<sup>_Y_)</sup><sup>_i,i′|≤_(E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_∥L_ˆ︁</sup><sup>_y,I_</sup> 0<sup>_∥_</sup> _F_<sup>2])1</sup><sup>_/_2(8</sup><sup>_._01</sup><sup>_r_1</sup><sup>_/_2+5</sup><sup>_._6</sup><sup>_ε_)1</sup><sup>_/_2;</sup> the terms with ( _i, i_<sup>_′_</sup> ) _∈/ I_ 0<sup>2contributeatmost2 ∑︁</sup> _i/∈I_ 0<sup>_σi_(8</sup><sup>_B_0</sup><sup>_σ_1+</sup><sup>_a_¯</sup> _i_<sup>2+¯</sup><sup>_b_2</sup> _i_<sup>)</sup><sup>_<_16</sup><sup>_._02</sup><sup>_r−_6</sup><sup>_._4</sup><sup>_ε<_</sup> 0 _._ 05 _r_<sup>_−_4</sup><sup>_._8</sup><sup>_ε_</sup> ; and the remaining three sums contribute less than 0 _._ 04 _r_<sup>_−_4</sup><sup>_._8</sup><sup>_ε_</sup> . Thus E _µY_ [ _∥L_<sup>ˆ︁</sup> _y,I_ 0 _∥F_<sup>2]</sup><sup>_>_</sup> <u>218</u> _.._ 018<sup>2</sup><sup>_r−_1</sup><sup>_/_2</sup><sup>_−_15</sup><sup>_._2</sup><sup>_ε>_59</sup><sup>_._3</sup><sup>_r−_1</sup><sup>_/_2</sup><sup>_−_15</sup><sup>_._2</sup><sup>_ε_,andsubtracting2(dim</sup><sup>_U_0)</sup><sup>_∥_E</sup><sup>_µY_[</sup><sup>_L_ˆ︁2</sup> _y,I_ 0<sup>]</sup><sup>_∥_op</sup><sup>_<_33</sup><sup>_r−_1</sup><sup>_/_2</sup><sup>_−_20</sup><sup>_._2</sup><sup>_ε_yields</sup> _E_ ˆ︁ _V_ 0 _>_ 58 _r−_ 1 _/_ 2 _−_ 15 _._ 2 _ε_ . Moreover, Lemma 2.2(2) on _AI_ 0 gives E _µY_ [Var _µX_ ( _h_ ˆ _V_ ( _·, y_ ))] _≤_ 4 _B_ 0 _σ_ 1 ˆ︁ _EV_ 0 and E _µY_ [(tr(Σ _I_ 0 _L_<sup>ˆ︁</sup> _y,V_ 0))<sup>2</sup> ] _≤_ 8 _B_ 0 _σ_ 1<sup>3+ 2</sup><sup>_∥_Σ</sup><sup>_a_¯</sup><sup>_∥_2</sup> 2<sup>_<_9</sup><sup>_r−_3</sup><sup>_/_2+10</sup><sup>_._8</sup><sup>_ε_,whenceE</sup><sup>_µ_[</sup><sup>_h_ˆ</sup> _V_<sup>2]</sup><sup>_<_4</sup><sup>_._1</sup><sup>_r−_1</sup><sup>_/_2+5</sup><sup>_._6</sup><sup>_εE_ˆ︁</sup><sup>_V_</sup> 0<sup>.</sup> For _x ∈GX_ , we have E _µY_ [ _v_ 1 _h_<sup>ˆ</sup> _V_ ( _x, ·_ )] = 0, and Proposition 4.3(2) on _S_ (Σ<sup>1</sup> _I_ 0<sup>_/_2(</sup><sup>_V∗_(</sup><sup>_I_0)))gives</sup> _|_ E _µY_ [ _h_<sup>ˆ</sup> _V_ ( _x, ·_ )] _| ≤_ 3<sup>_~~√~~_</sup> _<u>r</u> ∥_ Σ<sup>¯</sup> _b∥_ 2 _σ_ 1 _r_<sup>_α_0+0</sup><sup>_._5</sup><sup>_ε_</sup> _<_ 2 _r_<sup>_−_3</sup><sup>_/_4+49</sup><sup>_._8</sup><sup>_ε_</sup> ; comparing E _µ_ [ _A⊥h_<sup>ˆ</sup> _V_ ] = _E_ ˆ︁ _V_ 0 with E _µ_ ˜ _X ×µY_ [( _S − µ_ ˜0) _u_ 1<sup>2</sup><sup>_h_ˆ</sup><sup>_V_]thereforegives</sup> ~~√~~ 1 _− µ_ ˜<sup>2</sup> 0<sup>_|_E</sup><sup>_µ_˜</sup> _X_<sup>_×µ_</sup> _Y_<sup>[ ˜</sup><sup>_A u_</sup> 1<sup>2</sup><sup>_h_ˆ</sup><sup>_V_]</sup><sup>_| >_0</sup><sup>_._98</sup><sup>_E_ˆ︁</sup><sup>_V_</sup> 0<sup>.</sup> Third, we lift this correlation via tensor powers and Lemma 5.1 to lower-bound _D_ 4 := E _µX_ [ **1** _GX_ tr(( _PV∗Dx_<sup>2</sup><sup>_PV_</sup> _∗_<sup>)2)].Define</sup><sup>_q_:=(E</sup><sup>_µ_</sup> _Y_<sup>[(</sup><sup>_v_</sup> 1<sup>_⊥_)2</sup><sup>_bj_])</sup><sup>_m_</sup> _j_ =1<sup>,whichsatisfies</sup><sup>_s_</sup> 1<sup>4</sup><sup>_∥q∥_</sup> 2<sup>2</sup><sup>_≤∥s_1</sup><sup>_v_</sup> 1<sup>_⊥∥_4</sup> _L_<sup>4</sup><sup>_<_</sup> 513 _κ_<sup>2</sup> +<sup>.For</sup><sup>_x ∈GX_,set</sup> 



<!-- Start of picture text -->
z ( x ) := (8 √ r ) − 1 / 2(︂ a ˆ( x ) , 2 r 1 / 4 u 1( x ) , √ 8 √ r −∥a ˆ( x ) ∥ 2 2 − 4 √ r u 1( x ) 2 ) ∈ S m +1 ,<br><!-- End of picture text -->

and for each _j ∈ I_ 0 define 



<!-- Start of picture text -->
M ˜︂ j := − s 1 v 4¯1 √ σr 1 / 2 ⎛⎜⎜ 2 r 1 1 / 4 (Σ M 1 ˆ︂ / 2 j YEY ej ) ⊤ 2 r 1 1 / 4 4 Σ s √ 2 1 1 r / 2 qEj Y ej 00⎞⎟⎟<br>j 0 0 0<br>⎝ ⎠ ∈ S m +2 .<br><!-- End of picture text -->

Because Σ<sup>_−_</sup> _I_ 0<sup>1</sup><sup>_/_2</sup> ¯ _bI_ 0 _∈ W∗_ ( _I_ 0) _⊆ U_ 0 and E _µY_ [ _v_ 1<sup>2</sup><sup>_bj_]=</sup><sup>_qj−v_¯</sup> 1<sup>2¯</sup><sup>_bj_,thesecondlineof(3.3)gives</sup> _⟨z_ ( _x_ ) _,_ (<sup>∑︁</sup> _j∈I_ 0<sup>_vj_˜︂</sup> _Mj_ ) _z_ ( _x_ ) _⟩_ = _u_ 1( _x_ ) _⟨v,_ ˆ _aI_ 0( _x_ ) _⟩_ for all _x ∈GX_ and _v ∈ V_ 0. Set _ℓ_ := _⌊r_<sup>1</sup><sup>_/_2</sup><sup>_−_62</sup><sup>_ε_</sup> _⌋≥_ 2, _N_ := ( _m_ + 2)<sup>_ℓ_</sup> , _vx_ := _z_ ( _x_ )<sup>_⊗ℓ_</sup> _∈ S_<sup>_N−_1</sup> , and Φ( _y_ ) := (︁2 _ℓ_ )︁ _−_ 1 ∑︁1 _≤j_ 1 _<j_ 2 _≤ℓ_<sup>_Q_</sup> _y_<sup>(</sup><sup>_j_1</sup><sup>_,j_2)</sup> _∈_ S<sup>_N_</sup> , where _Q_<sup>(</sup> _y_<sup>_j_1</sup><sup>_,j_2)</sup> acts as<sup>∑︁</sup> _i,j∈I_ 0<sup>(</sup><sup>_L_ˆ︁</sup><sup>_y,V_</sup> 0<sup>)</sup><sup>_i,j_˜︂</sup> _Mi ⊗ M_<sup>˜︂</sup> _j_ on tensor factors ( _j_ 1 _, j_ 2) and as _Im_ +2 on the remaining _ℓ −_ 2 factors, so that _⟨vx,_ Φ( _y_ ) _vx⟩_ = _u_ 1( _x_ )<sup>2</sup> _h_<sup>ˆ</sup> _V_ ( _x, y_ ). Defining _G_<sup>˜︁</sup> _x ∈_ S<sup>_I_</sup> +<sup>0by</sup><sup>_w⊤G_˜︁</sup><sup>_xw_:=</sup><sup>_∥_∑︁</sup> _j∈I_ 0<sup>(</sup><sup>_PV_</sup> 0<sup>_w_)</sup><sup>_j_˜︂</sup> _Mjz_ ( _x_ ) _∥_ 2<sup>2</sup> and decomposing _M_<sup>˜︂</sup> _jz_ ( _x_ ) orthogonally along _z_ ( _x_ ) and _z_ ( _x_ )<sup>_⊥_</sup> gives 



<!-- Start of picture text -->
2<br>∥ Φ( y ) vx∥ 2 2 ≤ u 1( x )4 h ˆ V ( x, y )2 + 4 )︁ ⊤G ˜︁ x (︁ˆ︁ Ly,V 0 a ˆ I 0( x ))︁ + (︁˜︁ Gx 2 L ˆ︁2 y,V 0 )︁ .<br>ℓ u 1( x )2(︁ˆ︁ Ly,V 0 a ˆ I 0( x ) ℓ ( ℓ − 1) tr<br><!-- End of picture text -->

_~~<u>√</u>~~_ <u>ln</u> _<u>N</u>_ <u>+1</u> Applying Lemma 5.1 on _µ_ ˜ _X × µY_ (where (1 + _µ_ ˜0)<sup>2 27</sup> _~~√~~ k <_ 109 _~~√~~_ ln _r r_<sup>_−_24</sup><sup>_._5</sup><sup>_ε_</sup> _< r_<sup>_−_23</sup><sup>_._5</sup><sup>_ε_</sup> ) gives E _µ_ ˜ _X ×µY_ [ _∥_ Φ( _y_ ) _vx∥_ 2<sup>2]</sup><sup>_>_0</sup><sup>_._96</sup><sup>_r_23</sup><sup>_._5</sup><sup>_ε_ˆ︁</sup><sup>_E_</sup> _V_<sup>2</sup> 0<sup>;subtractingE</sup><sup>_µ_˜</sup> _X_<sup>_×µ_</sup> _Y_<sup>[</sup><sup>_u_</sup> 1<sup>4</sup><sup>_h_ˆ2</sup> _V_<sup>]</sup><sup>_<_4</sup><sup>_._4</sup><sup>_r−_1</sup><sup>_/_2+5</sup><sup>_._6</sup><sup>_εE_ˆ︁</sup><sup>_V_</sup> 0<sup>_<_</sup> 0 _._ 01 _r_<sup>23</sup><sup>_._5</sup><sup>_ε_ˆ︁</sup> _EV_<sup>2</sup> 0<sup>impliesmax(</sup><sup>_T_ˆ︁1</sup><sup>_,T_ˆ︁2)</sup><sup>_>_0</sup><sup>_._45</sup><sup>_r_23</sup><sup>_._5</sup><sup>_ε_ˆ︁</sup><sup>_E_</sup> _V_<sup>2</sup> 0<sup>_>_1400</sup><sup>_r−_1</sup><sup>_−_6</sup><sup>_._9</sup><sup>_ε_,where</sup> 



<!-- Start of picture text -->
T ˆ︁1 := 5 ℓ E µ [︁ 1 GX ( L ˆ︁ y,V 0 a ˆ I 0) ⊤G ˜︁ x ( L ˆ︁ y,V 0 a ˆ I 0)]︁ , T ˆ︁2 := ℓ ( ℓ 2 −. 1 1) E µ [︁ 1 GX tr( G  ˜︁ x 2 L ˆ︁2 y,V 0 ) ]︁ .<br><!-- End of picture text -->

26 

To bound _T_<sup>ˆ︁</sup> 1 and _T_<sup>ˆ︁</sup> 2 in terms of _D_ 4, define _γ_ 0 := ( _s_ 21<sup>_~~<u>√</u>~~_</sup> _v_ ¯1 _<u>r</u>_ )<sup><u>2</u></sup><sup>_<_0</sup><sup>_._24</sup><sup>_r_1</sup><sup>_/_2+3</sup><sup>_._2</sup><sup>_ε_.Notingthatforevery</sup> _v ∈ V_ 0 the sum<sup>∑︁</sup> _j∈I_ 0<sup>_σ_</sup> _j_<sup>_−_1</sup><sup>_/_2</sup> _vjM_<sup>ˆ︂</sup> _j_<sup>_Ya_ˆ(</sup><sup>_x_)equals</sup><sup>_Dx_Σ</sup> _I_<sup>_−_</sup> 0<sup>1</sup><sup>_v_and</sup><sup>_PV∗_Σ</sup><sup>_−_</sup> _I_ 0<sup>1</sup><sup>_PV_</sup> 0<sup>= Σ</sup><sup>_−_</sup> _I_ 0<sup>1</sup><sup>_PV_</sup> 0<sup>,on</sup><sup>_GX_wehave</sup> _G_ ˜︁ _x ⪯ H_ ˆ︁1( _x_ ) + _H_ ˆ︁2( _x_ ), where 



<!-- Start of picture text -->
H ˆ︁1( x ) := 2 γ 0 PV 0Σ − I 0 1 (︁ PV∗Dx 2 PV ∗ )︁Σ −I 01 PV 0 ,<br>H ˆ︁2( x ) :=  PV 0Σ − I 0 1 / 2 (︂2 γ 0 u 1( x ) 2 ( E Y ) ⊤ Σ E Y<br>+ 2 γ √ 0 r (︁( EY  ) ⊤ Σ1 / 2 a ˆ( x )ˆ a ( x ) ⊤ Σ1 / 2 EY +  s 41 u 1( x )2 qq⊤ )︁)︂ Σ − I 0 1 / 2 PV 0 .<br><!-- End of picture text -->

Using _σj_<sup>_−_1</sup><sup>_σi_=</sup><sup>_σ_</sup> _j_<sup>_−_2(</sup><sup>_σjσi_)</sup><sup>_≤r_1+24</sup><sup>_εσjσi_for</sup><sup>_j∈I_0togetherwithLemma3.4(3),weobtain</sup> tr( _H_<sup>ˆ︁</sup> 1( _x_ )<sup>2</sup> ) _≤_ 0 _._ 24 _r_<sup>3+54</sup><sup>_._4</sup><sup>_ε_</sup> tr(( _PV∗Dx_<sup>2</sup><sup>_PV_</sup> _∗_<sup>)2),tr(</sup><sup>_H_ˆ︁2(</sup><sup>_x_))</sup><sup>_<_10</sup><sup>_r_1</sup><sup>_/_2+33</sup><sup>_._8</sup><sup>_ε_,and</sup><sup>_∥H_ˆ︁2(</sup><sup>_x_)</sup><sup>_∥_op</sup><sup>_< r_20</sup><sup>_._8</sup><sup>_ε_for all</sup> _x ∈GX_ . Taking E _µY_ inside the trace gives E _µY_ [tr( _G_<sup>˜︁</sup> _x_<sup>2</sup><sup>_L_ˆ︁2</sup> _y,V_ 0<sup>)]</sup><sup>_≤∥_E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_L_ˆ︁2</sup> _y,I_ 0<sup>]</sup><sup>_∥_op tr(</sup><sup>_G_˜︁</sup> _x_<sup>2),and0</sup><sup>_⪯G_˜︁</sup><sup>_x⪯_</sup> _H_ ˆ︁1( _x_ ) + _H_ ˆ︁2( _x_ ) implies tr( _G_ ˜︁2 _x_<sup>)</sup><sup>_≤_2 tr(</sup><sup>_H_ˆ︁1(</sup><sup>_x_)2)+2 tr(</sup><sup>_H_ˆ︁2(</sup><sup>_x_)2),whence</sup><sup>_T_ˆ︁2</sup><sup>_<_8</sup><sup>_._2</sup><sup>_r_1</sup><sup>_/_2+189</sup><sup>_._2</sup><sup>_εD_4+</sup> 337 _r_<sup>_−_2+189</sup><sup>_._4</sup><sup>_ε_</sup> . Furthermore, for _u_ 0 _, w_ 0 _∈ S_ ( _V_ 0), Proposition 4.3(2) on _S_ (Σ<sup>1</sup> _I_ 0<sup>_/_2(</sup><sup>_V∗_(</sup><sup>_I_0)))gives</sup> E _µY_ [( _u_ 0<sup>_⊤L_ˆ︁</sup><sup>_y,V_</sup> 0<sup>_w_0)2]</sup><sup>_≤σ_</sup> 1<sup>4</sup><sup>_r_2</sup><sup>_α_0+</sup><sup>_ε< r−_2+95</sup><sup>_._4</sup><sup>_ε_,soevery</sup><sup>_x ∈GX_and</sup><sup>_H∈_S</sup><sup>_I_</sup> +<sup>0vanishingon</sup><sup>_U_0satisfy</sup> 



<!-- Start of picture text -->
E µY [︁ ⟨L ˆ︁ y,V 0 a ˆ I 0( x ) , H  ˆ︁ Ly,V 0 a ˆ I 0( x ) ⟩ ]︁ ≤ 3  r− 3 / 2+95 . 4 ε  tr( H ) .<br><!-- End of picture text -->

Splitting _H_<sup>ˆ︁</sup> 1( _x_ ) spectrally at _τH_ := _r_<sup>1</sup><sup>_/_2</sup><sup>_−_60</sup><sup>_ε_</sup> bounds the _< τH_ contribution to _T_<sup>ˆ︁</sup> 1 by<sup><u>5</u></sup> _ℓ_<sup>_τHσ_1 ˆ︁</sup><sup>_EV_0</sup><sup>_<_</sup> 5 _._ 01 _r_<sup>_−_1</sup><sup>_/_2+4</sup><sup>_._6</sup><sup>_ε_</sup> _E_<sup>ˆ︁</sup> _V_ 0 _<_ 0 _._ 05 _r_<sup>23</sup><sup>_._5</sup><sup>_ε_ˆ︁</sup> _EV_<sup>2</sup> 0<sup>,boundsthe</sup><sup>_H_ˆ︁2(</sup><sup>_x_)contributionby151</sup><sup>_r−_3</sup><sup>_/_2+191</sup><sup>_._2</sup><sup>_ε_,andbounds</sup> the _≥ τH_ contribution via tr( _H_<sup>ˆ︁</sup> 1( _x_ ) **1** _H_ ˆ︁1( _x_ ) _≥τH_<sup>)</sup><sup>_≤τ_</sup> _H_<sup>_−_1tr(</sup><sup>_H_ˆ︁1(</sup><sup>_x_)2)by3</sup><sup>_._61</sup><sup>_r_1</sup><sup>_/_2+271</sup><sup>_._8</sup><sup>_εD_4.Combining</sup> the bounds on _T_<sup>ˆ︁</sup> 1 and _T_<sup>ˆ︁</sup> 2 yields _D_ 4 _>_ 372 _r_<sup>_−_3</sup><sup>_/_2</sup><sup>_−_278</sup><sup>_._7</sup><sup>_ε_</sup> _>_ 380 _r_<sup>_−_3</sup><sup>_/_2</sup><sup>_−_279</sup><sup>_ε_</sup> . Fourth, we apply Lemma 5.2 on _V∗_ to construct _w_<sup>_Y_</sup> . Decomposing R<sup>_m_</sup> = _V∗ ⊕ W∗ ⊕_ R<sup>[</sup><sup>_m_]</sup><sup>_\I_1</sup> writes _PV∗Dx_<sup>2</sup><sup>_PV_</sup> _∗_<sup>=</sup><sup>_C_ˆ︁</sup> _x_<sup>2+</sup><sup>_E_2(</sup><sup>_x_)</sup><sup>_E_2(</sup><sup>_x_)</sup><sup>_⊤_+</sup><sup>_E_3(</sup><sup>_x_)</sup><sup>_E_3(</sup><sup>_x_)</sup><sup>_⊤_, where</sup><sup>_C_ˆ︁</sup><sup>_x_:=</sup><sup>_PV_</sup> _∗_<sup>_DxPV_</sup> _∗_<sup>,</sup><sup>_E_2(</sup><sup>_x_) :=</sup><sup>_PV_</sup> _∗_<sup>_DxPW_</sup> _∗_<sup>,</sup> and _E_ 3( _x_ ) := _PV∗DxP_ [ _m_ ] _\I_ 1. On _GX_ , we have _∥Dx∥_ op _≤_ 2 _._ 01 _σ_ 1 and _∥E_ 3( _x_ ) _∥_<sup>2</sup> op<sup>_≤_4</sup><sup>_._05</sup><sup>_σ_1</sup><sup>_r−_1</sup><sup>_/_2</sup><sup>_−β_1,</sup> while 



<!-- Start of picture text -->
E µX [︁ ∥E 2 ∥F 2 ]︁ ≤ (dim  W∗ )⃦⃦ E µX [ Dx 2 ]⃦⃦ op < 8 . 01  r− 1 / 2 − 292 . 2 ε, E µX [︁ ∥E 3 ∥F 2 ]︁ < 8 . 01  r− 1 / 2 − 141 . 8 ε<br><!-- End of picture text -->

via E _µX_ [ _∥E_ 3 _∥F_<sup>2]</sup><sup>_≤_∑︁</sup> _i/∈I_ 1<sup>_σiσ_1(8</sup><sup>_B_0</sup><sup>_σ_1+2¯</sup><sup>_b_</sup> _i_<sup>2); thus 4E</sup><sup>_µ_</sup> _X_<sup>[</sup><sup>**1**</sup><sup>_G_</sup> _X_<sup>(</sup><sup>_∥E_2</sup><sup>_E_</sup> 2<sup>_⊤∥_2</sup> _F_<sup>+</sup><sup>_∥E_3</sup><sup>_E_</sup> 3<sup>_⊤∥_2</sup> _F_<sup>)]</sup><sup>_<_260</sup><sup>_r−_3</sup><sup>_/_2</sup><sup>_−_287</sup><sup>_ε_</sup> and E _µX_ [ **1** _GX_ tr( _C_<sup>ˆ︁</sup> _x_<sup>4)]</sup> _>_ 185 _r_<sup>_−_3</sup><sup>_/_2</sup><sup>_−_279</sup><sup>_ε_</sup> . Choose an orthonormal basis ( _fu_ )<sup>_d_</sup> _u_<sup>_∗_</sup> =1<sup>of</sup><sup>_V∗_,set</sup> _w_ ˆ( _x_ ) := ( _⟨fu,_ ˆ _aI_ 1( _x_ ) _⟩_ )<sup>_d_</sup> _u_<sup>_∗_</sup> =1<sup>,anddefinethesymmetric3-tensor</sup><sup>_T_ˆ︁</sup><sup>_s,t,u_:= E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_⟨fs,_ˆ</sup><sup>_bI_</sup> 1<sup>_⟩⟨ft,_ˆ</sup><sup>_bI_</sup> 1<sup>_⟩⟨fu,_ˆ</sup><sup>_bI_</sup> 1<sup>_⟩_].</sup> Splitting _A⊥_ ( _x, y_ ) = ˆ _a_ ( _x_ )<sup>_⊤_ˆ</sup> _b_ ( _y_ ) along _V∗ ⊕ W∗ ⊕_ R<sup>[</sup><sup>_m_]</sup><sup>_\I_1</sup> decomposes _C_<sup>ˆ︁</sup> _x_ = _M_<sup>ˆ︂</sup> ( _w_ ˆ( _x_ )) + _R_ 1( _x_ ) + _R_ 2( _x_ ) with E _µX_ [ _∥R_ 1 _∥F_<sup>2]</sup> _≤_ (dim _W∗_ )8 _B_ 0 _σ_ 1<sup>3+2</sup><sup>_σ_1</sup><sup>_∥_Σ1</sup><sup>_/_2¯</sup><sup>_b∥_2</sup> 2 _<_ 8 _._ 1 _r_<sup>_−_1</sup><sup>_/_2</sup><sup>_−_292</sup><sup>_._2</sup><sup>_ε_</sup> and E _µX_ [ _∥R_ 2 _∥F_<sup>2]</sup> _≤_ ∑︁ _j /∈I_ 1<sup>_σ_</sup> _j_<sup>2(8</sup><sup>_B_0</sup><sup>_σ_1+ 2¯</sup><sup>_b_2</sup> _j_<sup>)</sup><sup>_<_8</sup><sup>_._1</sup><sup>_r−_1</sup><sup>_/_2</sup><sup>_−_294</sup><sup>_._4</sup><sup>_ε_.Applying(5.1)with16E</sup><sup>_µ_</sup> _X_<sup>[</sup><sup>**1**</sup><sup>_G_</sup> _X_<sup>_∥C_ˆ︁</sup><sup>_x∥_</sup> op<sup>2</sup><sup>_∥R_1+</sup><sup>_R_2</sup><sup>_∥_</sup> _F_<sup>2]</sup><sup>_<_</sup> 1100 _r_<sup>_−_3</sup><sup>_/_2</sup><sup>_−_287</sup><sup>_ε_</sup> gives _M_ 4 := E _µ_ ˜ _X_ [tr( _M_<sup>ˆ︂</sup> ( ˆ _w_ )<sup>4</sup> )] _>_ 92 _r_<sup>_−_3</sup><sup>_/_2</sup><sup>_−_279</sup><sup>_ε_</sup> . Since Σ<sup>1</sup> _I_ 1<sup>_/_2¯</sup><sup>_bI_</sup> 1<sup>_∈W∗_,Lemma2.2(2)gives</sup><sup>_∥_Φˆ︁(</sup><sup>_Id_</sup> _∗_<sup>)</sup><sup>_∥_op</sup><sup>_≤_4</sup><sup>_B_0</sup><sup>_σ_</sup> 1<sup>2</sup><sup>_<_4</sup><sup>_r−_1+8</sup><sup>_._2</sup><sup>_ε_=:Λ1.On</sup><sup>_GX_,</sup> _∥w_ ˆ( _x_ ) _∥_ 2 _≤_ _~~√~~_ 3 _r_<sup>1</sup><sup>_/_4</sup> =: _W∞_ , and Proposition 4.3(2) gives 



<!-- Start of picture text -->
W∞ 4 E x,x′∼µ ˜ X [︁ ⟨w ˆ( x ) , w ˆ( x′ ) ⟩ 4]︁ ≤ W∞  8 σ 1 2 max E µ ˜ X [︁ ⟨z, aI 1 ⟩ 4]︁ < 82  r 1+776 . 2 ε.<br>z∈S (Σ 1 I 1 / 2( V∗ ))<br><!-- End of picture text -->

Lemma 5.2 therefore yields _u∗ ∈ S_<sup>_d∗−_1</sup> satisfying tr(Φ<sup>ˆ︁</sup> ( _M_<sup>ˆ︂</sup> ( _u∗_ )<sup>2</sup> )<sup>2</sup> ) _>_ 593 _r_<sup>_−_9</sup><sup>_/_2</sup><sup>_−_1629</sup><sup>_._6</sup><sup>_ε_</sup> _>_ 4400 _r_<sup>_−_9</sup><sup>_/_2</sup><sup>_−_1630</sup><sup>_ε_</sup> . By Proposition 4.3(1) on _S_ (Σ<sup>1</sup> _I_ 1<sup>_/_2(</sup><sup>_V∗_)),wehave</sup><sup>_∥_</sup> _M_<sup>ˆ︂</sup> ( _u∗_ ) _∥_ op _≤ σ_ 1<sup>3</sup><sup>_/_2</sup> _r_<sup>_α_1</sup> _< r_<sup>_−_3</sup><sup>_/_4+388</sup><sup>_._9</sup><sup>_ε_</sup> =: _M_ 1. Put _Z_ 1 := _M_ 1<sup>_−_2</sup> _M_ ˆ︂( _u∗_ )<sup>2</sup> _⪯ Id∗_ , _Z_ 2 := Λ<sup>_−_</sup> 1<sup>1</sup> Φˆ︁ ( _Z_ 1) _⪯ Id∗_ , and _Z∗_ :=<sup><u>1</u></sup> 2<sup>(</sup><sup>_Z_1 +</sup><sup>_Z_2)</sup><sup>_⪯_</sup> 

27 

_Id∗_ (identified with<sup>∑︁</sup><sup>_d_</sup> _s,t_<sup>_∗_</sup> =1<sup>(</sup><sup>_Z∗_)</sup><sup>_s,tfsf_</sup> _t_<sup>_⊤_</sup> _∈_ S<sup>_I_</sup> +<sup>1).Becausetr(</sup><sup>_Z_2)</sup><sup>_≤M_</sup> 1<sup>_−_2</sup> tr( _M_<sup>ˆ︂</sup> ( _u∗_ )<sup>2</sup> ) _≤ M_ 1<sup>_−_2Λ1,we</sup> have tr( _Z∗_ ) _≤ M_ 1<sup>_−_2Λ1= 4</sup><sup>_r_1</sup><sup>_/_2</sup><sup>_−_769</sup><sup>_._6</sup><sup>_ε< r_1</sup><sup>_/_2</sup><sup>_−_760</sup><sup>_ε_and</sup> 



<!-- Start of picture text -->
tr(︁ Z∗ Φ(ˆ︁ Z∗ ))︁ ≥ 21 tr (︁ Z 1 ˆ︁Φ( Z 2))︁ = 12 M 1 − 4Λ − 1 1 tr(︂Φˆ︁ (︁ˆ︂ M ( u∗ ) 2)︁2)︂ > 550  r − 1 / 2 − 3193 . 8 ε .<br><!-- End of picture text -->

Finally, set _KY_ := _σ_ 1<sup>_−_1Σ1</sup> _I_ 1<sup>_/_2</sup><sup>_Z∗_Σ1</sup> _I_ 1<sup>_/_2</sup> _∈_ S<sup>_I_</sup> +<sup>1,whichsatisfies0</sup><sup>_⪯KY⪯II_</sup> 1<sup>,anddiagonalize</sup> _KY_ =<sup>∑︁</sup><sup>_d_</sup> _a_ =1<sup>_µaeae_</sup> _a_<sup>_⊤_with</sup><sup>_d_:= rank(</sup><sup>_KY_)</sup><sup>_∈_[1</sup><sup>_, r_],</sup><sup>_µa∈_(0</sup><sup>_,_1],</sup><sup>_τw_= tr(</sup><sup>_KY_)</sup><sup>_≤_tr(</sup><sup>_Z∗_)</sup><sup>_< r_1</sup><sup>_/_2</sup><sup>_−_760</sup><sup>_ε_,and</sup> orthonormal vectors _e_ 1 _, . . . , ed ∈ S_ (Σ<sup>1</sup> _I_ 1<sup>_/_2(</sup><sup>_V∗_)).Proposition4.3(2)–(3)andLemma3.4(1)–(2)give</sup> part (1) for _w_ ˜<sup>_Y_</sup> and _w_<sup>_Y_</sup> . Setting _c_<sup>_′_</sup> _a,b_<sup>(</sup><sup>_u_):=E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_⟨fu,_ˆ</sup><sup>_bI_</sup> 1<sup>_⟩w_</sup> _a_<sup>_Yw_</sup> _b_<sup>_Y_]andusing∑︁</sup> _a_<sup>_d_</sup> =1<sup>_w_</sup> _a_<sup>_Y_(</sup><sup>_y_)</sup><sup>_w_</sup> _a_<sup>_Y_(</sup><sup>_y′_)=</sup> _σ_ 1<sup>_−_1ˆ</sup><sup>_bI_</sup> 1<sup>(</sup><sup>_y_)</sup><sup>_⊤Z∗_ˆ</sup><sup>_bI_</sup> 1<sup>(</sup><sup>_y′_)gives∑︁</sup><sup>_d_</sup> _u_<sup>_∗_</sup> =1 ∑︁ _da,b_ =1<sup>_c′_</sup> _a,b_<sup>(</sup><sup>_u_)2=</sup><sup>_σ_</sup> 1<sup>_−_2</sup> tr( _Z∗_ Φ<sup>ˆ︁</sup> ( _Z∗_ )) _>_ 550 _r_<sup>1</sup><sup>_/_2</sup><sup>_−_3199</sup><sup>_ε_</sup> _>_ 321<sup>_r_1</sup><sup>_/_2</sup><sup>_−_3199</sup><sup>_ε_.</sup> Bessel’s inequality on _{bj}j∈I_ 1 bounds the diagonal sum by 



<!-- Start of picture text -->
d d∗ d<br>∑︂ ∑︂ c ′ a,a ( u )2 ≤ ∑︂ µ 2 a σ 1 E µ Y [︁( ˜ waY )4]︁ ≤ τwσ 1 K 4 < r 14 ε,<br>a =1 u =1 a =1<br><!-- End of picture text -->

leaving<sup>∑︁</sup> 1 _≤a̸_ = _b≤d_ ∑︁ _du∗_ =1<sup>_c′_</sup> _a,b_<sup>(</sup><sup>_u_)2</sup><sup>_>_</sup> 331<sup>_r_1</sup><sup>_/_2</sup><sup>_−_3199</sup><sup>_ε>_0andforcing</sup><sup>_d≥_2.</sup> For each _a̸_ = _b_ , put _ca,b_ := ( _σj_ E _µY_ [ _bjwa_<sup>_Yw_</sup> _b_<sup>_Y_])</sup><sup>_m_</sup> _j_ =1<sup>,</sup><sup>_c_ˆ</sup><sup>_a,b_:= (</sup><sup>_s_1E</sup><sup>_µ_</sup> _Y_<sup>[</sup><sup>_v_</sup> 1<sup>_⊥w_</sup> _a_<sup>_Yw_</sup> _b_<sup>_Y_]</sup><sup>_, ca,b_)</sup><sup>_∈_R</sup><sup>_m_+1,and</sup><sup>_z_¯:= (</sup><sup>_u_¯1</sup><sup>_,_¯</sup><sup>_a_)with</sup><sup>_∥z_¯</sup><sup>_∥_2</sup><sup>_≤_1.</sup> Since Σ<sup>_−_</sup> _I_ 1<sup>1</sup><sup>_/_2</sup> _a_ ¯ _I_ 1 _∈ W∗_ implies _{_ 0 _} ×_ Σ<sup>_−_</sup> _I_ 1<sup>1</sup><sup>_/_2</sup> ( _V∗_ ) _⊆ z_ ¯<sup>_⊥_</sup> and _⟨_ Σ<sup>_−_</sup> _I_ 1<sup>1</sup><sup>_/_2</sup> _fu, ca,b⟩_ = _c_<sup>_′_</sup> _a,b_<sup>(</sup><sup>_u_),projectingonto</sup> Σ<sup>_−_</sup> _I_ 1<sup>1</sup><sup>_/_2</sup> (<sup>∑︁</sup><sup>_d_</sup> _u_<sup>_∗_</sup> =1<sup>_c′_</sup> _a,b_<sup>(</sup><sup>_u_)</sup><sup>_fu_)yields</sup> 



<!-- Start of picture text -->
d∗<br>E µX [︁(︁(˚ Lx ( wY  )) a,b )︁2]︁ = c ˆ ⊤a,b ( Im +1 − z ¯ z ¯ ⊤ )ˆ ca,b ≥ r− 1 / 2 −β 1 ∑︂ c ′ a,b ( u )2 ,<br>u =1<br>and summing over a̸  =  b gives E µX [ ∥ ˚ L ( x wY  ) ∥ 2 F ]  > 33 1 r− 3349 ε > r− 3400 ε .<br><!-- End of picture text -->

## **6 Refuting Dense Slices via Degree-** 2 **Gaussian Chaos** 

We now show that any tuple ( _X, Y, µ, S_ ) satisfying Theorem 3.1 forces the hollow quadratic slice energy of every variance-weighted sub-exponential map of trace less than _r_<sup>1</sup><sup>_/_2</sup><sup>_−_760</sup><sup>_ε_</sup> to be at most _r_<sup>_−_3400</sup><sup>_ε_</sup> . Applying this refutation to the transposed tuple ( _Y, X, µY × µX , S_<sup>_⊤_</sup> ) and the map _w_<sup>_Y_</sup> from Proposition 5.3 completes the proof of Theorem 3.1. 

### **6.1 Pisier’s Degree-** (1 _,_ 1) **Inequality and Quadratic-Chaos Cumulants** 

We first prove Pisier’s degree-(1 _,_ 1) projection inequality [14] using the trigonometric Fejér–Bernstein bound (Lemma A.1(1)), followed by a two-point cumulant estimate for centered degree-2 Gaussian chaos. 

**Lemma 6.1** (Pisier’s degree-(1 _,_ 1) chaos inequality) **.** _Let r_<sup>_′_</sup> _, d_ 1 _, d_ 2 _≥_ 1 _be integers, let a norm ∥· ∥E and an inner-product norm ∥· ∥H on_ R<sup>_r′_</sup> _satisfy c_ 1 _∥v∥H ≤∥v∥E ≤ c_ 2 _∥v∥H with_ 0 _< c_ 1 _≤ c_ 2 _, and set ME_ := _c_ 2 _/c_ 1 _≥_ 1 _and CP_ := 9 _⌈_ ln( _eME_ ) _⌉. For every u ∈P_ odd _,_ odd( _γd_ 1 _× γd_ 2; R<sup>_r′_</sup> ) _, setting β_ ( _h_ 1 _, h_ 2) := E( _g_ 1 _,g_ 2) _∼γd_ 1 _×γd_ 2 [ _u_ ( _g_ 1 _, g_ 2) _⟨g_ 1 _, h_ 1 _⟩⟨g_ 2 _, h_ 2 _⟩_ ] _, we have_ 



<!-- Start of picture text -->
∥β∥L 2( γd 1 ×γd 2 ; E ) ≤ CP 2 ∥u∥ L 2 ( γd 1 ×γd 2 ; E ) .<br><!-- End of picture text -->

28 

_Proof._ Define the normalized multivariate Hermite polynomials _{Hα}α∈_ Z _d≥_ 10<sup>via</sup><sup>_e⟨z,g⟩−∥z∥_</sup> 2<sup>2</sup><sup>_/_2</sup> = ∑︁ _α_ _~~√~~_ _<u>z</u>_<sup>_α_</sup> _α_ !<sup>_Hα_(</sup><sup>_g_), which satisfy E</sup><sup>_γd_</sup> 1<sup>[</sup><sup>_HαHα′_] =</sup><sup>_δαα′_and E</sup><sup>_g′∼γd_</sup> 1<sup>[</sup><sup>_Hα_(</sup><sup>_h_cos</sup><sup>_θ_+</sup><sup>_g′_sin</sup><sup>_θ_)] = (cos</sup><sup>_θ_)</sup><sup>_|α|Hα_(</sup><sup>_h_).</sup> Expand any R<sup>_r′_</sup> -valued odd polynomial _f_ =<sup>∑︁</sup><sup>_M_</sup> _j_ =0<sup>_f_2</sup><sup>_j_+1intodegree-(2</sup><sup>_j_+1)Hermitecompo-</sup> nents, where _f_ 1( _h_ ) = ( _P_ 1 _f_ )( _h_ ) := E _g∼γd_ 1 [ _f_ ( _g_ ) _⟨g, h⟩_ ], and define the Ornstein–Uhlenbeck operator ( _P_ 1 _/_ 2 _F_ )( _h_ ) := E _g′∼γd_ 1 [ _F_ ( _e_<sup>_−_1</sup><sup>_/_2</sup> _h_ + _~~√~~_ 1 _− e_<sup>_−_1</sup> _g_<sup>_′_</sup> )] (so _P_ 1 _/_ 2 _fk_ = _e_<sup>_−k/_2</sup> _fk_ ), _L_ := _⌈_ ln( _eME_ ) _⌉≥_ 1, _N_ := 2 _L −_ 1, _f≤N_ :=<sup>∑︁min(</sup> _j_ =0<sup>_M,L−_1)</sup> _f_ 2 _j_ +1, and _f>N_ := _f − f≤N_ . Applying Lemma A.1(1) at _θ_ 0 =<sup>_<u>π</u>_</sup> 2 to the trigonometric polynomial 



<!-- Start of picture text -->
min( M,L− 1)<br>Th ( θ ) := E g′∼γd 1 [︁( P 1 / 2 f≤N )( h  cos  θ  +  g′  sin  θ )]︁ = ∑︂ e − ( j +1 / 2) (cos  θ ) 2 j +1 f 2 j +1( h ) ,<br>j =0<br><!-- End of picture text -->

for which _Th_<sup>_′_(</sup><sup>_<u>π</u>_</sup> 2<sup>)=</sup><sup>_−e−_1</sup><sup>_/_2(</sup><sup>_P_1</sup><sup>_f_)(</sup><sup>_h_),andapplyingJensen’sinequalityover</sup><sup>_φ_and(</sup><sup>_h, g′_)gives</sup> _∥P_ 1 _f ∥L_ 2( _γd_ 1 ; _E_ ) _≤_ 2 _e_<sup>1</sup><sup>_/_2</sup> _N ∥P_ 1 _/_ 2 _f≤N ∥L_ 2( _γd_ 1 ; _E_ ). On the high-degree tail, passing to _∥· ∥H_ yields 



<!-- Start of picture text -->
∥P 1 / 2 f>N ∥L 2( γd 1 ; E ) ≤ c 2 e − (2 L +1) / 2 ∥f>N ∥L 2( γd 1 ; H )<br>≤ MEe −L− 1 / 2 ∥f ∥L 2( γd 1 ; E ) ≤ e − 3 / 2 ∥f ∥L 2( γd 1 ; E ) .<br><!-- End of picture text -->

Since 4 _e_<sup>1</sup><sup>_/_2</sup> (1 + _e_<sup>_−_3</sup><sup>_/_2</sup> ) _<_ 9, the triangle inequality gives _∥P_ 1 _f ∥L_ 2( _γd_ 1 ; _E_ ) _≤ CP ∥f ∥L_ 2( _γd_ 1 ; _E_ ). Applying this one-variable bound successively in _g_ 2 and _g_ 1 on finite odd tensor sums and passing to the _L_<sup>2</sup> ( _γd_ 1 _× γd_ 2; _H_ )-closure completes the proof. 

**Lemma 6.2** (Centered quadratic-chaos cumulant bounds) **.** _Let d ≥_ 1 _be an integer, let δ ∈_ (0 _,_<sup><u>1</u></sup> 4<sup>]</sup><sup>_,_</sup> _and let L_<sup>ˆ︁</sup> _y, L_<sup>ˆ︁</sup> _y′ ∈_ S<sup>_d_</sup> _satisfy ∥L_<sup>ˆ︁</sup> _y∥F_ = _∥L_<sup>ˆ︁</sup> _y′∥F_ = 1 _and ∥L_<sup>ˆ︁</sup> _y∥_ op _, ∥L_<sup>ˆ︁</sup> _y′∥_ op _≤ δ. Define Qy_ ( _g_ ) := _~~√~~_ <u>12</u><sup>(</sup><sup>_g⊤L_ˆ︁</sup><sup>_yg −_tr(</sup><sup>_L_ˆ︁</sup><sup>_y_))</sup><sup>_,Qy′_(</sup><sup>_g_) :=</sup> _~~√~~_ <u>12</u><sup>(</sup><sup>_g⊤L_ˆ︁</sup><sup>_y′g −_tr(</sup><sup>_L_ˆ︁</sup><sup>_y′_))</sup><sup>_,ρy,y′_:=</sup><sup>_⟨L_ˆ︁</sup><sup>_y,L_ˆ︁</sup><sup>_y′⟩F ,andψy_(</sup><sup>_s_) := ln E</sup><sup>_γd_[</sup><sup>_esQy_]</sup> _for |s| ≤_ 4<sup><u>1</u></sup> _δ_<sup>_.ThenforeveryT∈_(0</sup><sup>_,_</sup> 8<sup><u>1</u></sup> _δ_<sup>]</sup><sup>_satisfyingδT_3</sup><sup>_≤_</sup><sup><u>1</u></sup> 8<sup>_and_3</sup><sup>_δT_2</sup><sup>_≤_</sup> 4<sup><u>1</u></sup><sup>_,_</sup> 



<!-- Start of picture text -->
ψy ( T )  − T  2 ≤ δT 3 , E γd [︁ eTQy−ψy ( T ) 1 [ Qy ∈ [ T − 3 , T + 3]]]︁ ≥ 2<br>2 3 ,<br><!-- End of picture text -->

_and_ E _γd_ [ _e_<sup>_TQy−ψy_(</sup><sup>_T_)</sup> _e_<sup>_TQy′−ψy′_(</sup><sup>_T_)</sup> ] _≤ e_ exp( _ρy,y′T_<sup>2</sup> ) _._ 

_Proof._ Let _ν_ 1 _, . . . , νd ∈_ [ _−δ, δ_ ] be the eigenvalues of _L_<sup>ˆ︁</sup> _y_ , so<sup>∑︁</sup> _i_<sup>_d_</sup> =1<sup>_ν_</sup> _i_<sup>2= 1.Byorthogonalinvariance</sup> _<u>νi</u>_ of _γd_ , _Qy_ ( _g_ ) has the distribution of<sup>∑︁</sup> _i_<sup>_d_</sup> =1 _~~√~~_ 2<sup>(</sup><sup>_Z_</sup> _i_<sup>2</sup><sup>_−_1)forindependent</sup><sup>_Z_1</sup><sup>_, . . . , Zd∼N_(0</sup><sup>_,_1).For</sup> _~~<u>√</u>~~_ <u>2 (</u> _~~<u>√</u>~~_ 2 _sνi_ <u>)</u><sup>_k_</sup> _|s| ≤_ 4<sup><u>1</u></sup> _δ_<sup>,wehave</sup><sup>_|_</sup> _~~√~~_ 2 _sνi| ≤_ 4<sup>_<_1,so</sup><sup>_−_</sup><sup><u>1</u></sup> 2<sup>ln(1</sup><sup>_−_</sup> _~~√~~_ 2 _sνi_ ) _−_ _~~√~~_<sup>_<u>sν</u>_</sup> 2<sup>_<u>i</u>_=</sup> 2<sup><u>1</u></sup> ∑︁ _∞k_ =2 _k_ cancels the linear term for each _i ∈_ [ _d_ ] and gives _∞_ 2<sup>_k/_2</sup> _s_<sup>_k_</sup> _d ψy_ ( _s_ ) =<sup>_s_2</sup> ∑︂ ∑︂ _νi_<sup>_k,_</sup> 2<sup>+1</sup> 2 _k k_ =3 _i_ =1 _νi_<sup>2</sup> whence _|ψy_ ( _s_ ) _−_<sup>_<u>s</u>_</sup> 2<sup>2</sup><sup>_|≤δ|s|_3,</sup><sup>_|ψ_</sup> _y_<sup>_′_(</sup><sup>_s_)</sup><sup>_−s|≤_3</sup><sup>_δs_2,and</sup><sup>_ψ_</sup> _y_<sup>_′′_(</sup><sup>_s_)=∑︁</sup> _i_<sup>_d_</sup> =1 (1 _−_ _~~√~~_ 2 _sνi_ )<sup>2</sup><sup>_<_</sup><sup><u>5</u></sup> 2<sup>.Underthe</sup> tilted measure _νT,y_ ( _dg_ ) := _e_<sup>_TQy_(</sup><sup>_g_)</sup><sup>_−ψy_(</sup><sup>_T_)</sup> _γd_ ( _dg_ ), we have E _νT,y_ [ _Qy_ ] = _ψy_<sup>_′_(</sup><sup>_T_)</sup><sup>_∈_[</sup><sup>_T−_</sup> 4<sup><u>1</u></sup><sup>_, T_+</sup><sup><u>1</u></sup> 4<sup>]and</sup> 5 _<u>/</u>_ 2 Var _νT,y_ ( _Qy_ ) = _ψy_<sup>_′′_(</sup><sup>_T_)</sup><sup>_<_</sup> 2<sup><u>5</u>,soChebyshev’sinequalityyields</sup><sup>_νT,y_(</sup><sup>_|Qy−T|>_3)</sup><sup>_≤_</sup> (11 _/_ 4)<sup><u>2</u></sup><sup>_<_</sup> 3<sup><u>1</u>.</sup> Likewise, _M_ := _L_<sup>ˆ︁</sup> _y_ + _L_<sup>ˆ︁</sup> _y′ ∈_ S<sup>_d_</sup> satisfies _Qy_ ( _g_ ) + _Qy′_ ( _g_ ) = _~~√~~_ <u>12</u><sup>(</sup><sup>_g⊤Mg −_tr(</sup><sup>_M_)),</sup><sup>_∥M∥_op</sup><sup>_≤_2</sup><sup>_δ_,and</sup> _∥M ∥_<sup>2</sup> _F_<sup>= 2(1 +</sup><sup>_ρy,y′_)</sup><sup>_≤_4,giving</sup> 



<!-- Start of picture text -->
ln E γd [︁ eT ( Qy + Qy′ )]︁ ≤ (1 +  ρy,y′ ) T  2 + 6 δT  3 ≤ ψy ( T ) +  ψy′ ( T ) +  ρy,y′T  2 + 8 δT  3 ,<br><!-- End of picture text -->

which is at most _ψy_ ( _T_ ) + _ψy′_ ( _T_ ) + _ρy,y′T_<sup>2</sup> + 1 since 8 _δT_<sup>3</sup> _≤_ 1. 

29 

### **6.2 Operator-Norm Control, Hypercontractive** cosh **-Tilt, and Proof of Theorem 3.1** 

Fix the operator-norm exponent and quadratic-chaos tilt parameters 



<!-- Start of picture text -->
η := 7600 ε, k ˜ := r 3600 ε , T := 1 √ k ˜ = 1 λ := r − 1 / 4+1800 ε . (6.1)<br>2 2 r 1800 ε,<br><!-- End of picture text -->

**Proposition 6.3** (Annihilation of weighted hollow quadratic slices) **.** _Suppose_ ( _X, Y, µ, S_ ) _satisfies conditions (1)–(4) of Theorem 3.1 at r ≥ R_ 0 _, and fix a µ-deflated SVD with v_ ¯1 _≥_ 0 _as in Lemma 3.4. Let d ∈_ [2 _, r_ ] _, let µ_ 1 _, . . . , µd ∈_ (0 _,_ 1] _satisfy τw_ :=<sup>∑︁</sup><sup>_d_</sup> _a_ =1<sup>_µa<r_1</sup><sup>_/_2</sup><sup>_−_760</sup><sup>_ε,andletorthonormal_</sup> _vectors e_ 1 _, . . . , ed ∈ S_<sup>_I_1</sup> _define a_ ( _µX , ψ_ ) _-isotropic sub-exponential map w_ ˜( _x_ ) := ( _⟨ea, aI_ 1( _x_ ) _⟩_ )<sup>_d_</sup> _a_ =1 _obeying_ E _µX_ [ _⟨u, w_ ˜ _⟩_<sup>4</sup> ] _< K_ 4 := _r_<sup>771</sup><sup>_ε_</sup> _for all u ∈ S_<sup>_d−_1</sup> _, ∥w_ ˜( _x_ ) _∥_ 2 _≤ r_<sup>1</sup><sup>_/_2+</sup><sup>_β_1</sup> _for all x ∈ X, and µX_ ( _w_ ˜( _x_ )<sup>_⊤_</sup> _Qw_ ˜( _x_ ) _≥_ 2 tr( _Q_ ) + _s_ ) _≤_ exp( _−_ 4 _B_ 0 _r_<sup>1</sup> _<u>s</u>_<sup>_/_2+</sup><sup>_β_1)</sup><sup>_forallQ∈_S</sup> +<sup>_dwithQ⪯Idandalls≥_0</sup><sup>_._</sup> _Set w_ ( _x_ ) := (<sup>_~~√~~_</sup> _<u>µa</u> w_ ˜ _a_ ( _x_ ))<sup>_d_</sup> _a_ =1<sup>_,formL_(</sup> _y_<sup>_w_)</sup> _,_<sup>˚</sup> _L_<sup>(</sup> _y_<sup>_w_)</sup> _∈_ S<sup>_d_</sup> _for y ∈ Y from A_ dc _, µX , and w, and define S_ 0 := 2 _τw_ + 400 _B_ 0 _r_<sup>1</sup><sup>_/_2+</sup><sup>_β_1</sup> ln _r, X_ 0 := _{x ∈ X_ : _∥w_ ( _x_ ) _∥_<sup>2</sup> 2<sup>_≤S_0</sup><sup>_},s_0:=</sup><sup>_~~√~~_</sup> 24 _κ_ + _K_ 4 _<u>,</u> and K_ 2 _ℓ_ ( _x, x_<sup>_′_</sup> ) := **1** _X_ 0( _x_ ) **1** _X_ 0( _x_<sup>_′_</sup> ) _⟨w_ ( _x_ ) _, w_ ( _x_<sup>_′_</sup> ) _⟩_<sup>2</sup><sup>_ℓ_</sup> _for ℓ ≥_ 2 _. Then:_ 

_(1) µX_ ( _X \ X_ 0) _≤ r_<sup>_−_100</sup> _, every ℓ ≥_ 2 _satisfies ∥K_ 2 _ℓ∥L_ 2( _µ⊗X_ 2<sup>)</sup><sup>_≤_</sup> _~~√~~_ 2 _K_ 4<sup>1</sup><sup>_/_2</sup> _S_ 0<sup>_ℓ_(8</sup><sup>_ℓψ_ln</sup><sup>_r_)2</sup><sup>_ℓ−_2</sup><sup>_with_</sup> _<u>λ</u>_<sup>4</sup><sup>_ℓ_</sup> ∑︁ _∞ℓ_ =2 (2 _ℓ_ )!<sup>_∥K_2</sup><sup>_ℓ∥_</sup> _L_<sup>2</sup> ( _µ_<sup>_⊗_</sup> _X_<sup>2)</sup><sup>_<r−_3</sup><sup>_/_4+16300</sup><sup>_ε<r−_2</sup><sup>_/_3</sup><sup>_,thesliceboundsµY_(max</sup><sup>_a∈_[</sup><sup>_d_]</sup><sup>_|_(</sup><sup>_L_</sup> _y_<sup>(</sup><sup>_w_)</sup> ) _a,a| ≥_ 20 _s_ 0 _~~√~~_ ln _r_ ) _≤_ 2 _r_<sup>_−_399</sup> _and_ E _µY_ [ _∥_<sup>˚</sup> _Ly_<sup>(</sup><sup>_w_)</sup> _∥_<sup>4</sup> _F_<sup>]</sup><sup>_≤_4</sup><sup>_τ_4</sup> _w_<sup>_s_4</sup> 0<sup>_< rhold,andµY_(</sup><sup>_∥_˚</sup><sup>_L_</sup> _y_<sup>(</sup><sup>_w_)</sup> _∥_ op _≥ r_<sup>_−η_</sup> ) _≤_ 4 _r_<sup>_−_11</sup> _. (2)_ E _y∼µY_ [ _∥_<sup>˚</sup> _Ly_<sup>(</sup><sup>_w_)</sup> _∥_<sup>2</sup> _F_<sup>]</sup><sup>_≤r−_3400</sup><sup>_ε._</sup> 

_Proof._ Set _Dµ_ := diag( _µ_ 1 _, . . . , µd_ ) _⪯ Id_ , so tr( _Dµ_ ) = _τw_ , _S_ 0 _∈_ ( _r_<sup>1</sup><sup>_/_2+153</sup><sup>_ε_</sup> _, r_<sup>1</sup><sup>_/_2+180</sup><sup>_ε_</sup> ), and _ρ_ 0 := 4 _eλ_<sup>2</sup> _S_ 0<sup>1</sup><sup>_/_2</sup> _ψ_ ln _r < r_<sup>_−_1</sup><sup>_/_8+4140</sup><sup>_ε_</sup> . Because _∥Dµ_<sup>1</sup><sup>_/_2</sup><sup>_u∥_</sup> 2<sup>_≤_1forevery</sup><sup>_u∈Sd−_1,theweightedmap</sup><sup>_w_</sup> inherits _µX_ ( _|⟨u, w⟩| ≥ t_ ) _≤_ 2 _e_<sup>_−t/ψ_</sup> for all _t >_ 0 and E _µX_ [ _⟨u, w⟩_<sup>4</sup> ] _< K_ 4. For part (1), testing _Q_ = _Dµ_ at _s_ = 400 _B_ 0 _r_<sup>1</sup><sup>_/_2+</sup><sup>_β_1</sup> ln _r_ gives _µX_ ( _X \ X_ 0) _≤ r_<sup>_−_100</sup> . For _u ∈ S_<sup>_d−_1</sup> and _k ≥_ 2, splitting E _µX_ [ _⟨u, w⟩_<sup>2</sup><sup>_k_</sup> ] at _t∗_ := 4 _kψ_ ln _r_ (putting _v_ 0 := 4 _k_ ln _r_ and using (1 + _s/v_ 0)<sup>2</sup><sup>_k−_1</sup> _≤ e_<sup>_s/_2</sup> to get ∫︁ _v∞_ 0<sup>_v_2</sup><sup>_k−_1</sup><sup>_e−v dv≤_2</sup><sup>_v_</sup> 0<sup>2</sup><sup>_k−_1</sup> _e_<sup>_−v_0</sup> ) gives E _µX_ [ _⟨u, w⟩_<sup>2</sup><sup>_k_</sup> ] _≤_ 2 _K_ 4 _t∗_<sup>2</sup><sup>_k−_4</sup> . Applying this bound at _k_ = 2 _ℓ_ for each fixed _x_<sup>_′_</sup> _∈ X_ 0 bounds _∥K_ 2 _ℓ∥L_ 2( _µ⊗X_ 2<sup>),and(2</sup><sup>_ℓ_)!</sup><sup>_≥_(2</sup><sup>_ℓ/e_)2</sup><sup>_ℓ_gives</sup> 



<!-- Start of picture text -->
∑︂ ℓ∞ =2 (2 λℓ 4 ℓ )! ∥K 2 ℓ∥L 2( µ X ⊗ 2) ≤ (8 √ ψ 2 ln  K 4  r 1 / ) 22 ∑︂ ℓ∞ =2 ℓ − 2 ρ 2 0 ℓ < r − 3 / 4+16300 ε < r − 2 / 3 .<br><!-- End of picture text -->

Next, fix _u ∈ S_<sup>_d−_1</sup> and _t ∈_ [4<sup>_~~√~~_</sup> _κ_ + _K_ 4 _,_ 4], and set _Mt_ := 6 _K_ 4 _/t_ and _g_ ( _x_ ) := _⟨u, w_ ˜( _x_ ) _⟩_<sup>2</sup> **1** [ _⟨u, w_ ˜( _x_ ) _⟩_<sup>2</sup> _≤ Mt_ ]. Truncating above _Mt_ changes _u_<sup>_⊤_</sup> _L_<sup>( ˜</sup> _y_<sup>_w_)</sup> _u_ by at most<sup><u>4</u></sup> _M_<sup>_<u>K</u>_</sup> _t_<sup><u>4</u>=</sup> 3<sup><u>2</u></sup><sup>_t_,while</sup><sup>_Zg_:=E</sup><sup>_µX_[</sup><sup>_g_]=1</sup><sup>_−_</sup> E _µX_ [ _⟨u, w_ ˜ _⟩_<sup>2</sup> **1** [ _⟨u, w_ ˜ _⟩_<sup>2</sup> _> Mt_ ]] _≥_ 1 _− M_<sup>_<u>K</u>_</sup><sup><u>4</u></sup> _t_<sup>=1</sup><sup>_−_</sup> 6<sup>_<u>t</u>≥_</sup><sup><u>1</u></sup> 3<sup>and</sup><sup>_Zg≤_E</sup><sup>_µX_[</sup><sup>_⟨u,w_˜</sup><sup>_⟩_2]=1</sup><sup>_<Mt_ensure</sup> _Zg ∈_ [<sup><u>1</u></sup> 3<sup>_,_1]</sup><sup>_⊂_(0</sup><sup>_, Mt_),</sup><sup>_κ_+</sup><sup>_Zg≤κ_+</sup><sup>_<_</sup> 121<sup>_t_,and</sup><sup>_κ_+</sup><sup>_Zg_ln(</sup><sup>_Mt/Zg_)</sup><sup>_<_</sup> 121<sup>_t_;applyingthelower-and</sup> upper-tail bounds of Lemma 2.3(1) at threshold<sup><u>1</u></sup> 3<sup>_t_therefore yields</sup><sup>_µY_(</sup><sup>_|u⊤L_</sup> _y_<sup>( ˜</sup><sup>_w_)</sup> _u| ≥ t_ ) _≤_ 2 _e_<sup>_−t_2</sup><sup>_/s_</sup> 0<sup>2</sup> for all _t >_ 0 (as 2 _e_<sup>_−t_2</sup><sup>_/s_</sup> 0<sup>2</sup> _>_ 1 for _t <_ 4<sup>_~~√~~_</sup> _κ_ + _K_ 4 and _|u_<sup>_⊤_</sup> _L_<sup>( ˜</sup> _y_<sup>_w_)</sup> _u| ≤_ 4). Since ( _L_<sup>(</sup> _y_<sup>_w_)</sup> ) _a,b_ =<sup>_~~√~~_</sup> _<u>µaµb</u>_ ( _L_<sup>( ˜</sup> _y_<sup>_w_)</sup> ) _a,b_ , a union bound over _a ∈_ [ _d_ ] gives _µY_ (max _a∈_ [ _d_ ] _|_ ( _Ly_<sup>(</sup><sup>_w_)</sup> ) _a,a| ≥_ 20 _s_ 0 _~~√~~_ ln _r_ ) _≤_ 2 _r_<sup>_−_399</sup> ; writing _e_ ˆ1 _, . . . ,_ ˆ _ed_ for the standard basis of R<sup>_d_</sup> and polarizing _u±_ = ( _e_ ˆ _a±e_ ˆ _b_ ) _/_ _~~√~~_ 2 _∈ S_<sup>_d−_1</sup> for _a̸_ = _b_ gives E _µY_ [( _Ly_<sup>( ˜</sup><sup>_w_)</sup> )<sup>4</sup> _a,b_<sup>]</sup><sup>_≤_4</sup><sup>_s_</sup> 0<sup>4,</sup> so Cauchy–Schwarz with weights _µaµb_ yields E _µY_ [ _∥_<sup>˚</sup> _Ly_<sup>(</sup><sup>_w_)</sup> _∥_<sup>4</sup> _F_<sup>]</sup><sup>_≤_4</sup><sup>_τ_</sup> _w_<sup>4</sup><sup>_s_4</sup> 0<sup>_< r_.</sup> 

To prove the operator-norm tail in part (1), suppose toward a contradiction that _µY_ ( _∥_<sup>˚</sup> _L_<sup>(</sup> _y_<sup>_w_)</sup> _∥_ op _≥ r_<sup>_−η_</sup> ) _>_ 4 _r_<sup>_−_11</sup> . For any hollow matrix _H ∈_ S<sup>_d_</sup> and a uniform random bipartition [ _d_ ] = _D_ 1 _⊔D_ 2, zeroing 

30 

the _D_ 1 _× D_ 1 and _D_ 2 _× D_ 2 blocks produces _H_<sup>˜︁</sup> _D_ 1 _,D_ 2 satisfying E[ _H_<sup>˜︁</sup> _D_ 1 _,D_ 2] =<sup><u>1</u></sup> 2<sup>_H_and</sup><sup>_∥H_˜︁</sup><sup>_D_1</sup><sup>_,D_2</sup><sup>_∥_op=</sup> _∥HD_ 1 _,D_ 2 _∥_ op _≤∥H∥_ op, whence P( _∥HD_ 1 _,D_ 2 _∥_ op _≥_ 4<sup><u>1</u></sup><sup>_∥H∥_op)</sup><sup>_≥_</sup><sup><u>1</u></sup> 3<sup>.Consequently,somebipartition</sup> [ _d_ ] = _D_ 1 _⊔ D_ 2 with _d_ 1 := _|D_ 1 _| ≥_ 1 and _d_ 2 := _|D_ 2 _| ≥_ 1 satisfies _µY_ ( _Y_ 0) _>_ 0 _._ 9 _r_<sup>_−_11</sup> for _Y_ 0 := _{y ∈ Y_ : _∥_ (<sup>˚</sup> _L_<sup>(</sup> _y_<sup>_w_)</sup> ) _D_ 1 _,D_ 2 _∥_ op _≥_<sup><u>1</u></sup> 4<sup>_r−η,|v_</sup> 1<sup>_⊥_(</sup><sup>_y_)</sup><sup>_| ≤_</sup><sup><u>1</u></sup> 2<sup>_}_;on</sup><sup>_Y_0, the truncated block (</sup><sup>_By_)</sup><sup>_a,b_:= E</sup><sup>_µX_[</sup><sup>**1**</sup><sup>_X_0</sup><sup>_A_dc(</sup><sup>_·, y_)</sup><sup>_wawb_]</sup> for _a ∈ D_ 1 and _b ∈ D_ 2 obeys _∥By∥_ op _>_<sup><u>1</u></sup> 5<sup>_r−η_=:</sup><sup>_η_1.Factor</sup><sup>_A_dc(</sup><sup>_x, y_)=</sup><sup>_⟨x_0(</sup><sup>_x_)</sup><sup>_, y_0(</sup><sup>_y_)</sup><sup>_⟩_inR</sup><sup>_r_0with</sup> _r_ 0 := rankR( _A_ dc) _∈_ [1 _, r_ + 1] via a _µ_ -normalized SVD; since _µY_ is full-support, _{y_ 0( _y_ ) : _y ∈ Y }_ spans R<sup>_r_0</sup> , so _∥v∥E_ := max _y∈Y |⟨v, y_ 0( _y_ ) _⟩|_ is a norm on R<sup>_r_0</sup> . By John’s ellipsoid theorem [7], there is an inner-product norm _∥· ∥H_ on R<sup>_r_0</sup> satisfying _∥v∥H ≤∥v∥E ≤_<sup>_~~√~~_</sup> _<u>r</u>_ 0 _∥v∥H_ , for which _CP_ := 9 _⌈_ ln( _e_<sup>_~~√~~_</sup> _<u>r</u>_ 0) _⌉ <_ 5 ln _r_ . Setting _λ_ 0 := (2 _S_ 0<sup>1</sup><sup>_/_2</sup> _ψ_ )<sup>_−_1</sup><sup>_/_2</sup> and 



<!-- Start of picture text -->
0 ∥w∥ 2<br>u ( g 1 , g 2) := E µX [︂ 1 X 0  x 0 sinh(︁ λ 0 ⟨g 1 , wD 1 ⟩ )︁ sinh(︁ λ 0 ⟨g 2 , wD 2 ⟩ )︁ e−λ 2 2 / 2]︂ ,<br>combining |  sinh  s ′ 1 sinh  s′ 2 | ≤ 2 1 (cosh( s 1 ′ +  s′ 2 ) + cosh( s′ 1 − s′ 2 )) and |A dc | ≤ 4 with<br><!-- End of picture text -->



<!-- Start of picture text -->
E x,x′∼µX [︂ 1 X 0( x ) 1 X 0( x ′ ) cosh(︁ λ 02 ⟨w ( x ) , w ( x′ ) ⟩ )︁ ]︂ ≤ 3<br><!-- End of picture text -->

yields E _γd_ 1 _×γd_ 2 [ _∥u∥E_<sup>2]</sup><sup>_≤_48.Since</sup><sup>_∥β_(</sup><sup>_h_1</sup><sup>_, h_2)</sup><sup>_∥E_=</sup><sup>_λ_2</sup> 0<sup>max</sup><sup>_y∈Y|h_</sup> 1<sup>_⊤Byh_2</sup><sup>_|_,Lemma6.1gives</sup> 



<!-- Start of picture text -->
E( h 1 ,h 2) ∼γd 1 ×γd 2 [︂max y∈Y |h 1 ⊤Byh 2 | ]︂ ≤ λ − 0 2 C P 2 √ 48 < 350(ln  r ) 2 r 3 / 8+450 ε < r 3 / 8+500 ε . (6.2)<br><!-- End of picture text -->

On the other hand, decompose _A_ dc( _x, y_ ) = _A⊥_ ( _x, y_ ) + _v_ 1<sup>_⊥_(</sup><sup>_y_)(</sup><sup>_s_1</sup><sup>_u⊥_</sup> 1<sup>(</sup><sup>_x_))+</sup><sup>_β_0(</sup><sup>_y_)</sup><sup>_−ϕ_0(</sup><sup>_x_),</sup> where _β_ 0( _y_ ) := _u_ ¯1 _s_ 1 _v_ 1<sup>_⊥_(</sup><sup>_y_)</sup><sup>_−cY_(</sup><sup>_y_)and</sup><sup>_ϕ_0(</sup><sup>_x_):=∑︁</sup><sup>_m_</sup> _j_ =1<sup>_σj_¯</sup><sup>_bjaj_(</sup><sup>_x_)satisfies</sup><sup>_∥ϕ_0</sup><sup>_∥_</sup> _L_<sup>2</sup> ( _µX_ )<sup>=</sup><sup>_∥_Σ¯</sup><sup>_b∥_2</sup><sup>_<_</sup> 0 _._ 5 _r_<sup>_−_3</sup><sup>_/_4+4</sup><sup>_._7</sup><sup>_ε_</sup> . For any _p_ 0 _∈ S_<sup>_D_1</sup> , set ( _Vp_ 0) _j,b_ := _σj_<sup>1</sup><sup>_/_2</sup> E _µX_ [ _aj⟨p_ 0 _, wD_ 1 _⟩wb_ ] for _j ∈_ [ _m_ ] _, b ∈ D_ 2 and _Mp_ 0 := _Vp_ 0 _Vp_<sup>_⊤_</sup> 0<sup>_∈_S</sup> +<sup>_m_.</sup> Bessel’s inequality gives _∥Mp_ 0 _∥_ op _≤ σ_ 1 _K_ 4 =: Λ _M < r_<sup>_−_1</sup><sup>_/_2+773</sup><sup>_._6</sup><sup>_ε_</sup> , tr(Σ _Mp_ 0) _≤ σ_ 1<sup>2</sup><sup>_τwK_4</sup><sup>_<r−_1</sup><sup>_/_2+17</sup><sup>_ε_,and</sup><sup>_∥B_</sup> _y_<sup>_⊤p_0</sup><sup>_∥_2</sup><sup>_≤_(ˆ</sup><sup>_b_(</sup><sup>_y_)</sup><sup>_⊤Mp_</sup> 0<sup>ˆ</sup><sup>_b_(</sup><sup>_y_))1</sup><sup>_/_2 + 2</sup><sup>_r−_1</sup><sup>_/_4+386</sup><sup>_ε_forall</sup><sup>_y∈Y_0.</sup> Applying Lemma 2.2(1) on _A_<sup>_⊤_</sup> _⊥_<sup>with</sup><sup>_R_:=(2Λ</sup><sup>_M_)</sup><sup>_−_1</sup><sup>_Mp_</sup> 0<sup>showsthatat</sup><sup>_M_0:=</sup><sup>_r_1</sup><sup>_/_2</sup><sup>_−_16000</sup><sup>_ε_,</sup> we have _µY_ ( _{y ∈ Y_ 0 : _∥By_<sup>_⊤p_0</sup><sup>_∥_2</sup><sup>_≥_</sup> 40 _<u>η</u>_ <u>1</u><sup>_}_)</sup><sup>_<e−_2</sup><sup>_M_0,andsymmetricallyfor</sup><sup>_∥Byq_0</sup><sup>_∥_2with</sup> _q_ 0 _∈ S_<sup>_D_2</sup> . Putting _K_ := _⌊e_<sup>_M_0</sup> _⌋_ , so 2 _Ke_<sup>_−_2</sup><sup>_M_0</sup> _< µY_ ( _Y_ 0), we greedily choose _y_ 1 _, . . . , yK ∈ Y_ 0 and top singular-vector pairs ( _uℓ, vℓ_ ) _∈ S_<sup>_D_1</sup> _× S_<sup>_D_2</sup> satisfying _Byℓvℓ_ = _sℓuℓ_ with _sℓ ≥ η_ 1 and _∥By_<sup>_⊤_</sup> _ℓ_<sup>_uj∥_2</sup><sup>_, ∥By_</sup> _ℓ_<sup>_vj∥_2</sup><sup>_<_</sup> 40 _<u>η</u>_ <u>1</u><sup>forall1</sup><sup>_≤j<ℓ≤K_,whichalsoforces</sup><sup>_|⟨uj, uℓ⟩|<_0</sup><sup>_._025.</sup> Partition [ _L_<sup>2</sup> ] with _L_ := _⌊K_<sup>1</sup><sup>_/_2</sup> _<u>⌋</u>_ into _L_ blocks _Ib_ of size _L_ . Comparing ( _⟨uj, g_ 1 _⟩_ ) _j∈Ib_ for _g_ 1 _∼ γd_ 1 against ( _~~√~~_ 0 _._ 975 _ζj_ + _~~√~~_ 0 _._ 025 _ζ_ 0)<sup>_L_</sup> _j_ =1<sup>forindependentstandardGaussians</sup><sup>_ζ_0</sup><sup>_, . . . , ζL_via</sup> Slepian’s inequality [15] gives P(max _j∈Ib⟨uj, g_ 1 _⟩ <_ 0 _._ 67<sup>_~~√~~_</sup> _M_ 0) _<_ 0 _._ 08, while a union bound gives P(max1 _≤j<ℓ≤L_ 2 _|⟨Byℓvj, g_ 1 _⟩| ≥_ 0 _._ 07 _η_ 1 _~~√~~ M_ 0) _<_ 0 _._ 01. Hence with _γd_ 1-probability exceeding<sup><u>3</u></sup> 4<sup>,at</sup> least _mS_ := _⌈L/_ 2 _⌉≥_ 1000 blocks, where ln _mS >_ 0 _._ 48 _M_ 0, yield indices _j_ 1 _< · · · < jmS_ satisfying _∥By_<sup>_⊤_</sup> _ja′_<sup>_g_1</sup><sup>_−B_</sup> _y_<sup>_⊤_</sup> _ja_<sup>_g_1</sup><sup>_∥_2</sup><sup>_>_0</sup><sup>_._60</sup><sup>_η_1</sup> _~~√~~ M_ 0 for all _a < a_<sup>_′_</sup> . Applying Lemma A.2(1)–(2) in _g_ 2 _∼ γd_ 2 then gives 



<!-- Start of picture text -->
E( g 1 ,g 2) ∼γd 1 ×γd 2 [︂max y∈Y |g 1 ⊤Byg 2 | ]︂ > 0 . 10 η 1 M 0 = 0 . 02  r 1 / 2 − 23600 ε > r 3 / 8+500 ε<br><!-- End of picture text -->

(since<sup><u>1</u></sup> 8<sup>= 25000</sup><sup>_ε_),contradicting(6.2).</sup> 

For part (2), suppose toward a contradiction that _θ_ := E _µY_ [ _∥_<sup>˚</sup> _Ly_<sup>(</sup><sup>_w_)</sup> _∥_<sup>2</sup> _F_<sup>]</sup><sup>_>r−_3400</sup><sup>_ε_.Bypart(1)</sup> and the Paley–Zygmund inequality, _µY_ ( _∥_<sup>˚</sup> _L_<sup>(</sup> _y_<sup>_w_)</sup> _∥_<sup>2</sup> _F_<sup>_≥_</sup> 2 _<u>θ</u>_<sup>)</sup><sup>_>_</sup> <u>14</u><sup>_r−_1</sup><sup>_−_6800</sup><sup>_ε>r−_1</sup><sup>_−_6801</sup><sup>_ε_.</sup> Put _q_ := 2 _⌈k/_<sup>˜</sup> 2 _⌉∈_ [ _k,_<sup>˜</sup> _k_<sup>˜</sup> + 2). For each _ℓ ≥_ 2, the matrix _Mj,j_<sup>(2</sup><sup>_ℓ′_):= (</sup><sup>_σjσj′_)1</sup><sup>_/_2E</sup><sup>_x,x′∼µ_</sup> _X_<sup>[</sup><sup>_aj_(</sup><sup>_x_)</sup><sup>_K_2</sup><sup>_ℓ_(</sup><sup>_x, x′_)</sup><sup>_aj′_(</sup><sup>_x′_)]</sup> in S<sup>_m_</sup> +<sup>satisfies</sup><sup>_∥M_(2</sup><sup>_ℓ_)</sup><sup>_∥_op</sup><sup>_,_tr(Σ</sup><sup>_M_(2</sup><sup>_ℓ_))</sup><sup>_≤_Λ</sup><sup>_ℓ_:=</sup><sup>_σ_1</sup><sup>_∥K_2</sup><sup>_ℓ∥_</sup> _L_<sup>2</sup> ( _µ_<sup>_⊗_</sup> _X_<sup>2);applyingLemma2.2(1)on</sup><sup>_A_</sup> _⊥_<sup>_⊤_with</sup> 

31 

_R_ = (2Λ _ℓ_ )<sup>_−_1</sup> _M_<sup>(2</sup><sup>_ℓ_)</sup> when Λ _ℓ >_ 0 shows that _Y_ 1 :=<sup>⋂︁</sup><sup>_∞_</sup> _ℓ_ =2<sup>_{y∈Y_: ˆ</sup><sup>_b_(</sup><sup>_y_)</sup><sup>_⊤M_(2</sup><sup>_ℓ_)ˆ</sup><sup>_b_(</sup><sup>_y_)</sup><sup>_≤_802</sup><sup>_B_0</sup><sup>_ℓ_(ln</sup><sup>_r_)Λ</sup><sup>_ℓ}_</sup> satisfies _µY_ ( _Y \ Y_ 1) _<_ 2 _r_<sup>_−_400</sup> . Define the regular column set 

_Y∗_ := _Y_ 1 _∩_ {︂ _y ∈ Y_ : _∥_<sup>˚</sup> _L_<sup>(</sup> _y_<sup>_w_)</sup> _∥F_<sup>2</sup><sup>_≥_</sup> 2<sup>_<u>θ</u>,∥_˚</sup><sup>_L_(</sup> _y_<sup>_w_)</sup> _∥_ op _< r_<sup>_−η_</sup> _,_ max _a∈_ [ _d_ ]<sup>_|_(</sup><sup>_L_</sup> _y_<sup>(</sup><sup>_w_)</sup> ) _a,a| <_ 20 _s_ 0 _~~√~~_ ln _r, |s_ 1 _v_ 1<sup>_⊥_(</sup><sup>_y_)</sup><sup>_| ≤_</sup><sup><u>1</u></sup> 2<sup>_r−_1</sup><sup>_/_4+1</sup><sup>_._5</sup><sup>_ε,|cY_(</sup><sup>_y_)</sup><sup>_| ≤r−_1</sup><sup>_/_4+1</sup><sup>_._5</sup><sup>_ε_}︂</sup> _,_ which has measure _mW_ := _µY_ ( _Y∗_ ) _>_<sup><u>1</u></sup> 2<sup>_r−_1</sup><sup>_−_6801</sup><sup>_ε_.On</sup><sup>_Y∗_,wehave</sup><sup>_|v_</sup> 1<sup>_⊥_(</sup><sup>_y_)</sup><sup>_| <_</sup><sup><u>1</u></sup> 2<sup>,</sup><sup>_|β_0(</sup><sup>_y_)</sup><sup>_| ≤_</sup><sup><u>3</u></sup> 2<sup>_r−_1</sup><sup>_/_4+1</sup><sup>_._5</sup><sup>_ε_,</sup> _∥L_<sup>(</sup> _y_<sup>_w_)</sup> _∥F ≥_ ~~√~~ _θ/_ 2 _>_ _~~√~~_ <u>12</u><sup>_r−_1700</sup><sup>_ε_,and</sup><sup>_∥L_ˆ︁</sup><sup>_y∥_op</sup><sup>_<_2</sup><sup>_r−_5900</sup><sup>_ε_=:</sup><sup>_δ_0for</sup><sup>_L_ˆ︁</sup><sup>_y_:=</sup><sup>_L_</sup> _y_<sup>(</sup><sup>_w_)</sup> _/∥L_<sup>(</sup> _y_<sup>_w_)</sup> _∥F ∈_ S<sup>_d_</sup> , so _δ_ 0 _T_<sup>3</sup> _<_<sup><u>1</u></sup> 8<sup>and3</sup><sup>_δ_0</sup><sup>_T_2</sup><sup>_<_</sup><sup><u>1</u></sup> 4<sup>.</sup> We next show that the quadratic-chaos tail event on _Y∗_ has large measure with constant Gaussian probability. Decomposing _L_<sup>ˆ︁</sup> _y_ = _P_ + _− P−_ with 0 _⪯ P± ⪯ δ_ 0 _Id_ and _∥P±∥F ≤_ 1, the matrix _Q±_ := _δ_ 0<sup>_−_1</sup><sup>_D_</sup> _µ_<sup>1</sup><sup>_/_2</sup><sup>_P_</sup> _±_<sup>_D_</sup> _µ_<sup>1</sup><sup>_/_2</sup> _⪯ Id_ satisfies _δ_ 0 tr( _Q±_ ) = tr( _DµP±_ ) _≤_<sup>_~~√~~_</sup> _<u>τw</u>_ <u>,</u> so _µX_ ( _w_<sup>_⊤_</sup> _P±w ≥ MP_ ) _≤ r_<sup>_−_100</sup> for _MP_ := 2<sup>_~~√~~_</sup> _<u>τw</u>_ + 400 _δ_ 0 _B_ 0 _r_<sup>1</sup><sup>_/_2+</sup><sup>_β_1</sup> ln _r < r_<sup>1</sup><sup>_/_2</sup><sup>_−_5700</sup><sup>_ε_</sup> . Because _∥L_<sup>(</sup> _y_<sup>_w′_)</sup><sup>_∥F ⟨L_ˆ︁</sup><sup>_y,L_ˆ︁</sup><sup>_y′⟩F_=</sup> E _µX_ [( _w_<sup>_⊤_</sup> _L_<sup>ˆ︁</sup> _yw_ ) _A_ dc( _·, y_<sup>_′_</sup> )], the two-sided tail bound of Lemma 2.3(1) applied to **1** [ _w_<sup>_⊤_</sup> _P±w < MP_ ] _w_<sup>_⊤_</sup> _P±w_ at threshold <u>13</u> ~~√~~ _θ/_ 2 _u_ gives _µY_ ( _{y_<sup>_′_</sup> _∈ Y∗_ : _|⟨L_<sup>ˆ︁</sup> _y, L_<sup>ˆ︁</sup> _y′⟩F | ≥ u}_ ) _≤_ 4 _e_<sup>_−c_0</sup><sup>_u_</sup> for _~~<u>√</u>~~ θ/_ 2 <u>1</u> all _u ∈_ [ _T_<sup>_−_2</sup> _,_ 1], where _c_ 0 := 6 _κ_ + _MP > r_<sup>3980</sup><sup>_ε_</sup> . Setting _Qy_ ( _g_ ) := _~~√~~_ 2<sup>(</sup><sup>_g⊤L_ˆ︁</sup><sup>_yg−_tr(</sup><sup>_L_ˆ︁</sup><sup>_y_)),</sup> _Y_ +( _g_ ) := _{y ∈ Y∗_ : _Qy_ ( _g_ ) _∈_ [ _T −_ 3 _, T_ + 3] _}_ , and _W_ ( _g_ ) := E _µY_ [ **1** _Y_ +( _g_ )( _y_ ) _e_<sup>_TQy_(</sup><sup>_g_)</sup><sup>_−ψy_(</sup><sup>_T_)</sup> ], Lemma 6.2 and layer-cake integration over _u ∈_ [ _T_<sup>_−_2</sup> _,_ 1] give E _γd_ [ _W_ ] _≥_<sup><u>2</u></sup> 3<sup>_mW_andE</sup><sup>_γd_[</sup><sup>_W_2]</sup><sup>_<_7</sup><sup>_._41</sup><sup>_m_</sup> _W_<sup>2(using</sup> _e_<sup>2</sup> _<_ 2 _._ 72<sup>2</sup> _<_ 7 _._ 4). By Paley–Zygmund, _γd_ ( _W ≥_<sup><u>1</u></sup> 4<sup>_mW_)</sup><sup>_>_</sup> 43<sup><u>1</u>,andwhenever</sup><sup>_W_(</sup><sup>_g_)</sup><sup>_≥_</sup> 4<sup><u>1</u></sup><sup>_mW_wehave</sup> _µY_ ( _Y_ +( _g_ )) _> e_<sup>_−k_˜</sup> . 

Now introduce the even cosh-tilt on _X_ 0: put _fg_ ( _x_ ) := **1** _X_ 0( _x_ ) cosh( _λ⟨g, w_ ( _x_ ) _⟩_ ) _e_<sup>_−λ_2</sup><sup>_∥w_(</sup><sup>_x_)</sup><sup>_∥_</sup> 2<sup>2</sup><sup>_/_2</sup> , _Z_ ( _g_ ) := E _µX_ [ _fg_ ] _>_ 0, _νX_<sup>(</sup><sup>_g_)</sup> := _Z_ ( _g_ )<sup>_−_1</sup> _fgµX_ , and _D_ ( _g_ ) := E _µX_ [ _fg_ ln+ _fg_ ], so E _γd_ [ _Z_ ] _≤_ 1 and _Z_ ( _g_ ) _D_ KL( _νX_<sup>(</sup><sup>_g_)</sup><sup>_∥µX_)</sup><sup>_≤D_(</sup><sup>_g_) +</sup><sup>_e−_1.UndertheGaussianshift</sup><sup>_G_=</sup><sup>_Z_0 +</sup><sup>_σv_with</sup><sup>_Z_0</sup><sup>_∼N_(0</sup><sup>_,_1)and</sup> _σv_ := _λ∥w_ ( _x_ ) _∥_ 2, we have E _γd_ [ _fg_ ( _x_ ) ln+ _fg_ ( _x_ )] _≤_ E _Z_ 0[(<sup><u>1</u></sup> 2<sup>_σ_</sup> _v_<sup>2+</sup><sup>_σvZ_0)++</sup><sup>_σv_(</sup><sup>_−Z_0)+]</sup><sup>_≤_</sup><sup><u>1</u></sup> 2<sup>_σ_</sup> _v_<sup>2+</sup><sup>_σv_, whence</sup> E _γd_ [ _D_ ] _≤_<sup><u>1</u></sup> 2<sup>_λ_2</sup><sup>_τw_+</sup><sup>_λ_</sup><sup>_~~√~~_</sup> _<u>τw</u> < r_<sup>2841</sup><sup>_ε_</sup> _< k_<sup>˜</sup> . Therefore the event 



<!-- Start of picture text -->
E := {︂ g ∈ R d :  W ( g )  ≥ 1 4 mW , Z ( g )  <  200 , D ( g )  <  200˜ k, ∥g∥ 2 2 ≤ d  + 40 √ d }<br><!-- End of picture text -->

satisfies _γd_ ( _E_ ) _>_ 1001<sup>.</sup> For every _y ∈ Y∗_ , substituting the Hermite expansion _fg_ ( _x_ ) = **1** _X_ 0( _x_ )<sup>∑︁</sup><sup>_∞_</sup> _ℓ_ =0<sup>_λ_2</sup><sup>_ℓc_2</sup><sup>_ℓ_(</sup><sup>_g, w_(</sup><sup>_x_))decomposesE</sup><sup>_µ_</sup> _X_<sup>[</sup><sup>_fgA_dc(</sup><sup>_·, y_)] =</sup><sup>_m_0(</sup><sup>_y_) +</sup><sup>_m_2(</sup><sup>_y_;</sup><sup>_g_) +</sup><sup>_m≥_4(</sup><sup>_y_;</sup><sup>_g_),where</sup> 



<!-- Start of picture text -->
m 0( y ) :=  − E µX [︁ 1 X\X 0 A dc( ·, y )]︁ ,<br>m 2( y ;  g ) := λ 2 y ∥F Qy ( g )  − λ 2 [︁ 1 X\X 0 A dc( ·, y )( ⟨g, w⟩ 2  −∥w∥ 22 ) ]︁ ,<br>√ 2 ∥L ( w ) 2 E µX<br>∞<br>m≥ 4( y ;  g ) := ∑︂ λ 2 ℓ E µX [︁ 1 X 0 A dc( ·, y ) c 2 ℓ ( g, w )]︁ .<br>ℓ =2<br><!-- End of picture text -->

For every _g ∈E_ and _y ∈ Y_ +( _g_ ) _⊆ Y∗_ , we have _m_ 0( _y_ ) + _m_ 2( _y_ ; _g_ ) _>_ 0 _._ 24 _r_<sup>_−_1</sup><sup>_/_2+3700</sup><sup>_ε_</sup> , whereas testing condition (4) of Theorem 3.1 on ( _νX_<sup>(</sup><sup>_g_)</sup><sup>_, µ_[</sup> _Y_<sup>_Y_+(</sup><sup>_g_)]</sup> [ _Y_ +( _g_ )][ _m_ 0 + _m_ 2( _·_ ; _g_ ) + _m≥_ 4( _·_ ; _g_ )] _≤_ ) gives E _µY κ_ +( _D_ ( _g_ ) + _e_<sup>_−_1</sup> + _Z_ ( _g_ ) _k_<sup>˜</sup> ) _<_ 403 _r_<sup>_−_1</sup><sup>_/_2+3601</sup><sup>_ε_</sup> _<_ 0 _._ 04 _r_<sup>_−_1</sup><sup>_/_2+3700</sup><sup>_ε_</sup> , forcing 



<!-- Start of picture text -->
E g∼γd [︂ 1 E ( g ) E y∼µ [ YY +( g )][︁ −m≥ 4( y ;  g )]︁ ]︂ > 0 . 002  r − 1 / 2+3700 ε . (6.3)<br><!-- End of picture text -->

32 

Finally, we bound the degree- _≥_ 4 chaos via Bonami–Beckner hypercontractivity [3, 1]. By part (1) and Hermite orthogonality, _Hφ_ ( _g_ ) :=<sup>∑︁</sup><sup>_∞_</sup> _ℓ_ =2<sup>_λ_2</sup><sup>_ℓ_E</sup><sup>_µ_</sup> _X_<sup>[</sup><sup>**1**</sup><sup>_X_</sup> 0<sup>_φ c_2</sup><sup>_ℓ_(</sup><sup>_g, w_)]satisfies</sup><sup>_∥Hφ∥_</sup> _L_<sup>2</sup> ( _γd_ )<sup>_≤_</sup> _r_<sup>_−_3</sup><sup>_/_8+8150</sup><sup>_ε_</sup> _∥φ∥L_ 2( _µX_ ), so Ψ0 := 2<sup><u>1</u></sup><sup>_|H_</sup> _s_ 1 _u_<sup>_⊥_</sup> 1<sup>_|_+</sup> 2<sup><u>3</u></sup><sup>_r−_1</sup><sup>_/_4+1</sup><sup>_._5</sup><sup>_ε|H_</sup><sup>**1**</sup><sup>_X|_+</sup><sup>_|Hϕ_0</sup><sup>_|_obeysE</sup><sup>_γd_[Ψ0]</sup><sup>_< r−_1</sup><sup>_/_2</sup><sup>_−_16800</sup><sup>_ε_.</sup> For _y ∈ Y∗ ⊆ Y_ 1 and _ℓ ≥_ 2, the polynomial _m_ ˜︁ 2 _ℓ_ ( _y_ ; _g_ ) := _λ_<sup>2</sup><sup>_ℓ_</sup> E _µX_ [ **1** _X_ 0 _A⊥_ ( _·, y_ ) _c_ 2 _ℓ_ ( _g, w_ )] of to- _<u>λ</u>_<sup>4</sup><sup>_ℓ_</sup> tal degree at most 2 _ℓ_ satisfies _∥m_ ˜︁ 2 _ℓ_ ( _y_ ; _·_ ) _∥_<sup>2</sup> _L_<sup>2</sup> ( _γd_ )<sup>=</sup> (2 _ℓ_ )!<sup>ˆ</sup><sup>_b_(</sup><sup>_y_)</sup><sup>_⊤M_(2</sup><sup>_ℓ_)ˆ</sup><sup>_b_(</sup><sup>_y_)</sup><sup>_<r−_3</sup><sup>_/_4</sup><sup>_−_328</sup><sup>_ερ_</sup> 0<sup>2</sup><sup>_ℓ_.Setting</sup> _Rℓ_ ( _g_ ) := (E _µY_ [ **1** _Y∗_ ( _y_ ) _|m_ ˜︁ 2 _ℓ_ ( _y_ ; _g_ ) _|_<sup>_q_</sup> ])<sup>1</sup><sup>_/q_</sup> , Hölder’s inequality with _µY_ ( _Y_ +( _g_ )) _> e_<sup>_−k_˜</sup> and _q ≥ k_<sup>˜</sup> gives E _µ_ [ _YY_ +( _g_ )][ _|m_ ˜︁ 2 _ℓ_ ( _·_ ; _g_ ) _|_ ] _≤ eRℓ_ ( _g_ ) for all _g ∈E_ . Because _∥m_ ˜︁ 2 _ℓ_ ( _y_ ; _·_ ) _∥Lq_ ( _γd_ ) _≤_ ( _q −_ 1)<sup>_ℓ_</sup> _∥m_ ˜︁ 2 _ℓ_ ( _y_ ; _·_ ) _∥L_ 2( _γd_ ) with _q −_ 1 _<_ 2 _k_<sup>˜</sup> , Jensen’s inequality gives E _γd_ [ _Rℓ_ ] _< r_<sup>_−_3</sup><sup>_/_8</sup><sup>_−_164</sup><sup>_ε_</sup> _ρ_ ˜<sup>_ℓ_</sup> for _ρ_ ˜ := 2 _kρ_<sup>˜</sup> 0 _< r_<sup>_−_1</sup><sup>_/_8+7750</sup><sup>_ε_</sup> _< r_<sup>_−_1</sup><sup>_/_12</sup> . Since _A_ dc( _x, y_ ) = _A⊥_ ( _x, y_ ) + _v_ 1<sup>_⊥_(</sup><sup>_y_)(</sup><sup>_s_1</sup><sup>_u⊥_</sup> 1<sup>(</sup><sup>_x_))+</sup><sup>_β_0(</sup><sup>_y_)</sup><sup>_−ϕ_0(</sup><sup>_x_)implies</sup><sup>_|m≥_4(</sup><sup>_y_;</sup><sup>_g_)</sup><sup>_|≤_Ψ0(</sup><sup>_g_)+</sup> ∑︁ _∞ℓ_ =2<sup>_|m_˜︁2</sup><sup>_ℓ_(</sup><sup>_y_;</sup><sup>_g_)</sup><sup>_|_forall</sup><sup>_y∈Y∗_,Tonelli’stheoremandsummingover</sup><sup>_ℓ≥_2yield</sup> 



<!-- Start of picture text -->
∞<br>E γd [Ψ0] +  e ∑︂ E γd [ Rℓ ] < 4  r − 1 / 2 − 9000 ε < 0 . 002  r − 1 / 2+3700 ε ,<br>ℓ =2<br><!-- End of picture text -->

contradicting (6.3). 

_Proof of Theorem 3.1._ Suppose toward a contradiction that ( _X, Y, µ, S_ ) satisfies conditions (1)–(4) of Theorem 3.1 at _r ≥ R_ 0, and fix a _µ_ -deflated SVD with _v_ ¯1 _≥_ 0 as in Lemma 3.4. Proposition 5.3 produces an integer _d ∈_ [2 _, r_ ], weights _µ_ 1 _, . . . , µd ∈_ (0 _,_ 1] with _τw_ =<sup>∑︁</sup><sup>_d_</sup> _a_ =1<sup>_µa<r_1</sup><sup>_/_2</sup><sup>_−_760</sup><sup>_ε_,and</sup> orthonormal vectors _e_ 1 _, . . . , ed ∈ S_<sup>_I_1</sup> defining maps _w_ ˜<sup>_Y_</sup> _, w_<sup>_Y_</sup> : _Y →_ R<sup>_d_</sup> whose hollow quadratic slices of _A_<sup>_⊤_</sup> dc<sup>under</sup><sup>_µY_satisfy E</sup><sup>_x∼µ_</sup> _X_<sup>[</sup><sup>_∥_˚</sup><sup>_L_</sup> _x_<sup>(</sup><sup>_wY_)</sup> _∥_<sup>2</sup> _F_<sup>]</sup><sup>_> r−_3400</sup><sup>_ε_.By Lemma 2.1(1), the identity (</sup><sup>_S⊤_)dc</sup><sup>_,µ_</sup> _Y_<sup>_×µ_</sup> _X_<sup>=</sup> _A_<sup>_⊤_</sup> dc<sup>,andLemma3.4(1),thetransposedtuple(</sup><sup>_Y, X, µY× µX, S⊤_)alsosatisfiesconditions(1)–(4)of</sup> Theorem 3.1, with ( _µY × µX_ )-deflated SVD _S_<sup>_⊤_</sup> ( _y, x_ ) = _s_ 1 _v_ 1( _y_ ) _u_ 1( _x_ ) +<sup>∑︁</sup><sup>_m_</sup> _k_ =1<sup>_σkbk_(</sup><sup>_y_)</sup><sup>_ak_(</sup><sup>_x_)satisfying</sup> _u_ ¯1 _>_ 0 and the same bulk index set _I_ 1. Applying Proposition 6.3 to ( _Y, X, µY × µX , S_<sup>_⊤_</sup> ) and ( ˜ _w_<sup>_Y_</sup> _, w_<sup>_Y_</sup> ) gives E _x∼µX_ [ _∥_<sup>˚</sup> _Lx_<sup>(</sup><sup>_wY_)</sup> _∥_<sup>2</sup> _F_<sup>]</sup><sup>_≤r−_3400</sup><sup>_ε_,acontradiction.</sup> 

## **A Classical Analytic, Gaussian, and Protocol Estimates** 

In this appendix we give self-contained proofs of the vector-valued Fejér–Bernstein and Chebyshev derivative bounds, the Gaussian tail and smooth-maximum comparison estimates, and the quantitative Nisan–Wigderson rank-halving reduction invoked in the main text. 

**Lemma A.1** (Vector-valued Fejér–Bernstein and Chebyshev derivative bounds) **.** _Let_ (R<sup>_n′_</sup> _, ∥· ∥_ ) _with n_<sup>_′_</sup> _≥_ 1 _be any finite-dimensional normed space, and let K ≥_ 1 _be an integer._ 

_(1) Define the Fejér kernel FK−_ 1( _φ_ ) := _K_ <u>1</u> ∑︁ _Kj_ =0 _−_ 1<sup>_eijφ_⃓⃓2=1+2 ∑︁</sup> _m_<sup>_K_</sup> =1<sup>_−_1</sup> (︁1 _− Km_ )︁ cos( _mφ_ ) _≥_ 0 _for φ ∈_ R _, which satisfies_ 21 _π_ ∫︁02 _π FK−_ 1( _φ_ ) _dφ_ = 1 _. For every trigonometric polynomial T_ ( _θ_ ) = _a_ 0 +<sup>∑︁</sup><sup>_K_</sup> _k_ =1<sup>(</sup><sup>_ak_cos(</sup><sup>_kθ_) +</sup><sup>_bk_sin(</sup><sup>_kθ_))</sup><sup>_witha_0</sup><sup>_, ak, bk∈_R</sup><sup>_n′andeveryθ_0</sup><sup>_∈_R</sup><sup>_,_</sup> 



<!-- Start of picture text -->
∥T ′ ( θ 0) ∥≤ 2 K ∥T ( θ 0 +  φ ) ∥ FK− 1( φ )  dφ ≤ 2 K max<br>2 π ∫︂02 π θ∈ [0 , 2 π ] ∥T ( θ ) ∥.<br><!-- End of picture text -->

- _(2) For every real interval_ [ _a, b_ ] _with a < b and every algebraic polynomial Q_ ( _u_ ) =<sup>∑︁</sup><sup>_K_</sup> _d_ =0<sup>_cdudof_</sup> _degree at most K with coefficients cd ∈_ R<sup>_n′_</sup> _,_ 



<!-- Start of picture text -->
2 K 2<br>∥Q ′ ( a ) ∥≤<br>b − a u max ∈ [ a,b ] ∥Q ( u ) ∥.<br><!-- End of picture text -->

33 

_Proof._ For part (1), applying the product-to-sum identity 2 sin( _Kφ_ ) cos( _mφ_ ) = sin(( _K_ + _m_ ) _φ_ ) + sin(( _K − m_ ) _φ_ ) gives 



<!-- Start of picture text -->
K− 1<br>2 K  sin( Kφ ) FK− 1( φ ) = 2 K  sin( Kφ ) + 2 ∑︂ ( K − m )(︁sin(( K  +  m ) φ ) + sin(( K − m ) φ ))︁ .<br>m =1<br><!-- End of picture text -->

For each integer 1 _≤ k ≤ K_ , the coefficient of sin( _kφ_ ) in this sine polynomial equals 2 _k_ (coming from _m_ = _K − k_ ), while all remaining terms have frequency strictly larger than _K_ and are orthogonal to cos( _k_ ( _θ_ 0 + _φ_ )) and sin( _k_ ( _θ_ 0 + _φ_ )) on [0 _,_ 2 _π_ ]. Expanding cos( _k_ ( _θ_ 0 + _φ_ )) and sin( _k_ ( _θ_ 0 + _φ_ )) and integrating against 21 _π_<sup>2</sup><sup>_K_sin(</sup><sup>_Kφ_)</sup><sup>_FK−_1(</sup><sup>_φ_)</sup><sup>_dφ_thereforeproduces</sup><sup>_−k_sin(</sup><sup>_kθ_0)and</sup><sup>_k_cos(</sup><sup>_kθ_0)for</sup> every 1 _≤ k ≤ K_ (and 0 for _k_ = 0), giving _T_<sup>_′_</sup> ( _θ_ 0) = 21 _π_ ∫︁02 _π T_ ( _θ_ 0 + _φ_ ) 2 _K_ sin( _Kφ_ ) _FK−_ 1( _φ_ ) _dφ_ . Applying the triangle inequality with _|_ sin( _Kφ_ ) _| ≤_ 1 and _FK−_ 1( _φ_ ) _≥_ 0 yields part (1). For part (2), let _TK_ ( _x_ ) :=<sup>∑︁</sup><sup>_⌊_</sup> _m_<sup>_K/_</sup> =0<sup>2</sup><sup>_⌋_</sup> (︁2 _Km_ )︁ _xK−_ 2 _m_ ( _x_ 2 _−_ 1) _m_ be the _K_ -th Chebyshev polynomial, which satisfies _TK_ (cos _θ_ ) = cos( _Kθ_ ) for all _θ ∈_ R. Differentiating in _θ_ gives _TK_<sup>_′_(cos</sup><sup>_θ_) =</sup><sup>_K_sin</sup> sin<sup><u>(</u></sup> _θ_<sup>_Kθ_</sup><sup><u>)</u></sup> on (0 _, π_ ), and sending _θ ↓_ 0 yields _TK_<sup>_′_(1)=</sup><sup>_K_2.</sup> Set _xj_ := cos( _jπ/K_ ) for 0 _≤ j ≤ K_ , so 1 = _x_ 0 _> x_ 1 _> · · · > xK_ = _−_ 1 and _TK_ ( _xj_ ) = ( _−_ 1)<sup>_j_</sup> . Define _ω_ ( _x_ ) :=<sup>∏︁</sup> _m_<sup>_K_</sup> =0<sup>(</sup><sup>_x−xm_) and the Lagrange</sup> basis polynomials _ℓj_ ( _x_ ) :=<sup>∏︁</sup> _m̸_ = _j xxj−−xxmm_<sup>.For each 0</sup><sup>_≤j≤K_, the derivative</sup><sup>_ω′_(</sup><sup>_xj_) =∏︁</sup> _m̸_ = _j_<sup>(</sup><sup>_xj −xm_)</sup> has sign ( _−_ 1)<sup>_j_</sup> . Consequently, _ℓ_<sup>_′_</sup> 0<sup>(1)=∑︁</sup> _m_<sup>_K_</sup> =1 1 _−_ <u>1</u> _xm_<sup>_>_0,andfor1</sup><sup>_≤j≤K_,differentiating</sup> _ω_ <u>(</u> _x_ <u>)</u> _ω_<sup>_′_</sup> <u>(1)</u> _ℓj_ ( _x_ ) = _ω_<sup>_<u>′</u>_</sup> ( _xj_ )( _x−xj_ )<sup>at</sup><sup>_x_=1gives</sup><sup>_ℓ_</sup> _j_<sup>_′_(1)=</sup> _ω_<sup>_<u>′</u>_</sup> ( _xj_ )(1 _−xj_ )<sup>,whichalsohassign(</sup><sup>_−_1)</sup><sup>_j_.Differentiating</sup> _TK_ ( _x_ ) =<sup>∑︁</sup><sup>_K_</sup> _j_ =0<sup>(</sup><sup>_−_1)</sup><sup>_jℓj_(</sup><sup>_x_)at</sup><sup>_x_=1thereforegives∑︁</sup><sup>_K_</sup> _j_ =0<sup>_|ℓ′_</sup> _j_<sup>(1)</sup><sup>_|_=∑︁</sup> _j_<sup>_K_</sup> =0<sup>(</sup><sup>_−_1)</sup><sup>_jℓ′_</sup> _j_<sup>(1)=</sup><sup>_T ′_</sup> _K_<sup>(1)=</sup><sup>_K_2.</sup> Interpolating _p_ ( _x_ ) := _Q_ (︁ _<u>a</u>_ <u>+2</u> _<u>b</u>_<sup>_−_</sup><sup>_<u>b−</u>_</sup> 2<sup>_<u>a</u>x_</sup> )︁ = ∑︁ _Kj_ =0<sup>_ℓj_(</sup><sup>_x_)</sup><sup>_p_(</sup><sup>_xj_) coordinatewise on [</sup><sup>_−_1</sup><sup>_,_1] and differentiating</sup> at _x_ = 1 yields _∥Q_<sup>_′_</sup> ( _a_ ) _∥_ = _b−_ <u>2</u> _a_<sup>_∥p′_(1)</sup><sup>_∥≤_</sup><sup><u>2</u></sup> _b_<sup>_<u>K</u>_</sup> _−a_<sup>2max</sup><sup>_u∈_[</sup><sup>_a,b_]</sup><sup>_∥Q_(</sup><sup>_u_)</sup><sup>_∥_.</sup> 

**Lemma A.2** (Gaussian tails, i.i.d. maximum, and smooth-maximum comparison) **.** 

- _(1) For all s ≥_ 0 _,_ Φ<sup>¯</sup> ( _s_ ) _≤_<sup><u>1</u></sup> 2<sup>_e−s_2</sup><sup>_/_2</sup><sup>_,_P</sup><sup>_Z∼N_(0</sup><sup>_,_1)(</sup><sup>_|Z| ≥s_)</sup><sup>_≤e−s_2</sup><sup>_/_2</sup><sup>_,and_¯Φ((1 +</sup><sup>_δ_)</sup><sup>_s_)</sup><sup>_≤e−δs_2 ¯Φ(</sup><sup>_s_)</sup><sup>_for_</sup> _all δ ≥_ 0 _; for all s ≥_ 1 _,_ Φ<sup>¯</sup> ( _s_ ) _> s_<sup><u>2</u></sup> _<u>s</u>_ +1<sup>_ϕ_(</sup><sup>_s_)</sup><sup>_≥_</sup> 21 _s_<sup>_ϕ_(</sup><sup>_s_)</sup><sup>_.Moreover,foreveryintegerm_0</sup><sup>_≥_1000</sup> _and independent ζ_ 1 _, . . . , ζm_ 0 _∼N_ (0 _,_ 1) _,_ E[max _a∈_ [ _m_ 0] _ζa_ ] _>_<sup><u>1</u></sup> 2 _~~√~~_ ln _m_ 0 _._ 

- _(2) Let Z_<sup>(1)</sup> _, Z_<sup>(2)</sup> _be centered Gaussian vectors in_ R<sup>_m_0</sup> _with m_ 0 _≥_ 1 _satisfying_ E[( _Za_<sup>(1)</sup> _− Zb_<sup>(1))2]</sup><sup>_≥_</sup> E[( _Za_<sup>(2)</sup> _− Zb_<sup>(2))2]</sup><sup>_foralla, b ∈_[</sup><sup>_m_0]</sup><sup>_.Then_E[max</sup><sup>_a∈_[</sup><sup>_m_</sup> 0<sup>]</sup><sup>_Z_</sup> _a_<sup>(1)]</sup><sup>_≥_E[max</sup> _a∈_ [ _m_ 0]<sup>_Z_</sup> _a_<sup>(2)]</sup><sup>_._</sup> 

_Proof._ For part (1), when _s ≥_ 0 we have Φ<sup>¯</sup> ( _s_ ) = ∫︁0 _∞_<sup>_ϕ_(</sup><sup>_s_+</sup><sup>_v_)</sup><sup>_dv≤e−s_2</sup><sup>_/_2 ¯Φ(0) =</sup><sup><u>1</u></sup> 2<sup>_e−s_2</sup><sup>_/_2,symmetry</sup> gives P( _|Z| ≥ s_ ) _≤ e_<sup>_−s_2</sup><sup>_/_2</sup> , and for _δ ≥_ 0 the substitution _u ↦→ u_ + _δs_ gives Φ<sup>¯</sup> ((1 + _δ_ ) _s_ ) = <u>∫︁</u> _s∞ ϕ_ ( _u_ + _δs_ ) _du ≤ e_<sup>_−δs_2 ¯</sup> Φ( _s_ ) since ( _u_ + _δs_ )<sup>2</sup> _≥ u_<sup>2</sup> + 2 _δs_<sup>2</sup> on [ _s, ∞_ ). For _u ≥ s ≥_ 1, differentiating _− u_<sup><u>2</u></sup> _<u>u</u>_ +1<sup>_ϕ_(</sup><sup>_u_)</sup> gives (︁1 _−_ ( _u_<sup><u>2</u></sup> +1)2<sup><u>2</u></sup> )︁ _ϕ_ ( _u_ ) _< ϕ_ ( _u_ ), and integrating over [ _s, ∞_ ) yields ¯Φ( _s_ ) _> s_<sup><u>2</u></sup> _<u>s</u>_ +1<sup>_ϕ_(</sup><sup>_s_)</sup><sup>_≥_</sup> 2<sup><u>1</u></sup> _s_<sup>_ϕ_(</sup><sup>_s_).Now</sup> let _m_ 0 _≥_ 1000, so _s∗_ :=<sup>_~~√~~_</sup> ln _m_ 0 _>_ _~~<u>√</u>~~_ 6 _>_ 1 and 2 _π_ ln 1000 _<_ 50. Since _t ↦→_ ~~√~~ _t/_ ln _t_ increases on ( _e, ∞_ ), we obtain _m_ 0Φ<sup>¯</sup> ( _s∗_ ) _>_<sup><u>1</u></sup> 2 ~~√~~ 2 _π_ ln _<u>m</u>_ <u>0</u> _m_ 0<sup>_≥_</sup> 2<sup><u>1</u></sup> ~~√~~ <u>100050</u><sup>=</sup> _~~√~~_ 5 _>_ 2, whence _M∗_ := max _a∈_ [ _m_ 0] _ζa_ satisfies P( _M∗ < s∗_ ) = (1 _−_ Φ(<sup>¯</sup> _s∗_ ))<sup>_m_0</sup> _≤ e_<sup>_−m_0 ¯Φ(</sup><sup>_s∗_)</sup> _< e_<sup>_−_2</sup> _<_<sup><u>1</u></sup> 7<sup>.Applying</sup><sup>_M∗≥s∗_</sup><sup>**1**[</sup><sup>_M∗≥s∗_]</sup><sup>_−_</sup><sup><u>(</u></sup><sup>_ζ_1)</sup><sup>_−_</sup><sup>**1**[</sup><sup>_M∗<_</sup> _s∗_ ] and Cauchy–Schwarz with E[( _ζ_ 1)<sup>2</sup> _−_<sup>] =</sup> 2<sup><u>1</u>givesE[</sup><sup>_M∗_]</sup><sup>_>_</sup><sup><u>6</u></sup> 7<sup>_s∗−_</sup> _~~√~~_ <u>114</u><sup>_>_</sup> 2<sup><u>1</u></sup><sup>_s∗_since</sup> 145 _~~√~~_ 6 _>_ _~~√~~_ <u>114</u><sup>.</sup> For part (2), realize _Z_<sup>(1)</sup> = _A_ 1 _G_ 1 and _Z_<sup>(2)</sup> = _A_ 2 _G_ 2 using independent standard Gaussian vectors _G_ 1 _∼ γk_ 1 and _G_ 2 _∼ γk_ 2. For _β >_ 0, define _Fβ_ ( _z_ ) := _β_<sup><u>1</u>ln ∑︁</sup> _a_<sup>_m_</sup> =1<sup>0</sup><sup>_eβza_,</sup><sup>_pa_(</sup><sup>_z_):=</sup><sup>_∂aFβ_(</sup><sup>_z_)=</sup> _e_<sup>_βza_</sup> _/_<sup>∑︁</sup><sup>_m_</sup> _c_ =1<sup>0</sup><sup>_eβzc_,</sup><sup>_Z_(</sup><sup>_t_):=</sup> _~~√~~ t Z_<sup>(1)</sup> +<sup>_~~√~~_</sup> 1 _− t Z_<sup>(2)</sup> , and _φβ_ ( _t_ ) := E[ _Fβ_ ( _Z_ ( _t_ ))] for _t ∈_ [0 _,_ 1]. Note that ∑︁ _mb_ =10<sup>_pb_(</sup><sup>_z_) = 1and</sup><sup>_∂a∂bFβ_(</sup><sup>_z_) =</sup><sup>_β_(</sup><sup>_pa_(</sup><sup>_z_)</sup><sup>_δab −pa_(</sup><sup>_z_)</sup><sup>_pb_(</sup><sup>_z_)).Differentiating</sup><sup>_φβ_(</sup><sup>_t_)on(0</sup><sup>_,_1),applying</sup> 

34 

univariate Gaussian integration by parts E _g∼γ_ 1[ _g h_ ( _g_ )] = E _g∼γ_ 1[ _h_<sup>_′_</sup> ( _g_ )] coordinatewise in _G_ 1 and _G_ 2, and symmetrizing over ( _a, b_ ) yields 



<!-- Start of picture text -->
m 0<br>φ ′ β ( t ) = β 4 ∑︂ E[︁ pa ( Z ( t )) pb ( Z ( t ))]︁ (︂ E[︁( Za (1) − Zb (1))2]︁ − E [︁( Za (2) − Zb (2))2]︁)︂ ≥ 0 .<br>a,b =1<br><!-- End of picture text -->

Hence E[ _Fβ_ ( _Z_<sup>(1)</sup> )] _≥_ E[ _Fβ_ ( _Z_<sup>(2)</sup> )], and since max _a za ≤ Fβ_ ( _z_ ) _≤_ max _a za_ + _β_<sup>_−_1</sup> ln _m_ 0, letting _β →∞_ gives the inequality. 

**Proposition A.3** (Explicit Nisan–Wigderson rank-halving reduction) **.** _Suppose ε_ 0 _∈_ (0 _,_<sup><u>1</u></sup> 4<sup>]</sup><sup>_and_</sup> _C_ 0 _≥_ 1 _are constants such that for every integer k ≥_ 1 _, all finite nonempty sets X, Y , and every Boolean matrix M ∈{_ 0 _,_ 1 _}_<sup>_X×Y_</sup> _with_ 1 _≤_ rankR( _M_ ) _≤ k, there exists an M -monochromatic combinatorial rectangle A × B ⊆ X × Y satisfying |_<sup>_<u>|</u>_</sup> _X_<sup>_A|_</sup> _|·|_<sup>_·|B_</sup> _Y |_<sup>_<u>|</u>≥_2</sup><sup>_−C_0</sup><sup>_k_1</sup><sup>_/_2</sup><sup>_−ε_0</sup><sup>_.Thenforeveryinteger_</sup> _r ≥_ 2 _, all finite nonempty sets X, Y , and every Boolean matrix M ∈{_ 0 _,_ 1 _}_<sup>_X×Y_</sup> _with_ rankR( _M_ ) _≤ r,_ log2 _χ_ ( _M_ ) _≤ D_<sup>cc</sup> ( _M_ ) _≤_ 750 _C_ 0 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_0</sup> _. Proof._ Following Nisan and Wigderson [13], call a rooted full binary tree of 1-bit Alice/Bob queries whose leaf rectangles are _M_ -monochromatic (allowing empty leaves) a _protocol tree_ for _M_ . We first verify by strong induction on _L ≥_ 1 that any matrix _M_ admitting a protocol tree _T_ 0 with _L_ leaves satisfies _D_<sup>cc</sup> ( _M_ ) _≤_ 2 _⌈_ log3 _/_ 2 _L⌉_ , the base case _L_ = 1 being trivial. For _L ≥_ 2, walk from the root of _T_ 0 into any child with strictly more than<sup><u>2</u></sup> 3<sup>_L_leavesuntilreachinganinternalnode</sup><sup>_u_with</sup> _>_<sup><u>2</u></sup> 3<sup>_L_leaveswhoseheavierchild</sup><sup>_v_(withsibling</sup><sup>_w_)has</sup><sup>_Lv∈_(</sup><sup><u>1</u></sup> 3<sup>_L,_</sup><sup><u>2</u></sup> 3<sup>_L_]leaves,so1</sup><sup>_≤L −Lv<_</sup><sup><u>2</u></sup> 3<sup>_L_.</sup> The inputs reaching _v_ form a rectangle _Av × Bv ⊆ X × Y_ . Alice sends **1** _Av_ ( _x_ ) and Bob sends **1** _Bv_ ( _y_ ): on _Av × Bv_ , restricting the subtree at _v_ leaves _Lv ≤_ 3<sup><u>2</u></sup><sup>_L_leaves,whileoneachofthe</sup> other three subrectangles, replacing the subtree at _u_ by that at _w_ leaves _L − Lv <_<sup><u>2</u></sup> 3<sup>_L_leaves.</sup> Induction gives _D_<sup>cc</sup> ( _M_ ) _≤_ 2 + 2 _⌈_ log3 _/_ 2(<sup><u>2</u></sup> 3<sup>_L_)</sup><sup>_⌉_=2</sup><sup>_⌈_log3</sup><sup>_/_2</sup><sup>_L⌉_,andsincelog2(3</sup><sup>_/_2)</sup><sup>_>_</sup> 7<sup><u>4</u>,wehave</sup> 2 _⌈_ log3 _/_ 2 _L⌉ <_ 2(log3 _/_ 2 _L_ + 1) _<_ 5 log2 _L_ for all _L ≥_ 3 (and directly at _L_ = 2). 

Merging identical rows and identical columns preserves rankR( _M_ ), _χ_ ( _M_ ), and _D_<sup>cc</sup> ( _M_ ), and ensures _|X|, |Y | ≤_ 2<sup>_kM_</sup> (hence _|X| · |Y | ≤_ 4<sup>_kM_</sup> ) whenever _kM_ := rankR( _M_ ) _≥_ 1, since distinct rows have distinct _{_ 0 _,_ 1 _}_ -restrictions to a set of _kM_ linearly independent columns (and symmetrically for columns). Up to bijection of _X_ and _Y_ , there are only finitely many deduplicated Boolean matrices of rank at most _k_ (each having _|X|, |Y | ≤_ max(1 _,_ 2<sup>_k_</sup> )); let _L_<sup>_∗_</sup> ( _k_ ) for _k ≥_ 0 denote the maximum over all finite Boolean matrices of rank at most _k_ of the minimum leaf count of a protocol tree, so _L_<sup>_∗_</sup> (0) = 1 and _L_<sup>_∗_</sup> (1) _≤_ 4. 

Fix _k ≥_ 2, and set _δ_ := 2<sup>_−C_0</sup><sup>_k_1</sup><sup>_/_2</sup><sup>_−ε_0</sup> _∈_ (0 _,_ 2<sup><u>1</u>]and</sup><sup>_k′_:=</sup><sup>_⌊_</sup> 4<sup><u>3</u></sup><sup>_k⌋≥_1.Notefirstthatforany</sup> Boolean matrix _M ∈{_ 0 _,_ 1 _}_<sup>_X×Y_</sup> of rank _rM ≥_ 1 and any nonempty _M_ -monochromatic rectangle _A × B ⊆ X × Y_ with _A_<sup>_c_</sup> := _X \ A_ and _B_<sup>_c_</sup> := _Y \ B_ , we have 



<!-- Start of picture text -->
rankR(︁ M |A×Bc )︁ + rankR(︁ M |Ac×B )︁ ≤ rM + 1 .<br><!-- End of picture text -->

This is immediate when _A_<sup>_c_</sup> = _∅_ , _B_<sup>_c_</sup> = _∅_ , _|A|_ = 1, or _|B|_ = 1 (since rankR( _M |A×Bc_ ) _≤|A|_ and rankR( _M |Ac×B_ ) _≤ rM_ , and symmetrically), so assume _A_<sup>_c_</sup> _, B_<sup>_c̸_</sup> = _∅_ and _|A|, |B| ≥_ 2. If _M |A×B_ = 0, rows in _A_ spanning the row space of _M |A×Bc_ together with rows in _A_<sup>_c_</sup> spanning the row space of _M |Ac×B_ are linearly independent in _M_ , giving sum at most _rM_ . If _M |A×B_ = _JA,B_ , pick ( _x_ 0 _, y_ 0) _∈ A × B_ , set _A_<sup>_′_</sup> := _A \ {x_ 0 _}_ and _B_<sup>_′_</sup> := _B \ {y_ 0 _}_ , subtract row _x_ 0 from each row in _A_<sup>_′_</sup> , and subtract _M_ ( _x_<sup>_′_</sup> _, y_ 0) times row _x_ 0 from each row _x_<sup>_′_</sup> _∈ A_<sup>_c_</sup> to obtain a matrix _M_<sup>˜︂</sup> of rank _rM_ satisfying _M_<sup>˜︂</sup> ( _x_ 0 _, y_ 0) = 1, _M_<sup>˜︂</sup> ( _x, y_ 0) = 0 for all _x̸_ = _x_ 0, and _M_<sup>˜︂</sup> _|A′×B′_ = 0. Because column _y_ 0 of _M_<sup>˜︂</sup> is supported on _{x_ 0 _}_ , applying the zero-block case to _M_<sup>˜︂</sup> _|_ ( _A′∪Ac_ ) _×_ ( _B′∪Bc_ ) gives 

35 

_rM −_ 1 _≥_ rankR( _M_<sup>˜︂</sup> _|A′×Bc_ ) + rankR( _M_<sup>˜︂</sup> _|Ac×B′_ ), and since rankR( _M_<sup>˜︂</sup> _|A′×Bc_ ) _≥_ rankR( _M |A×Bc_ ) _−_ 1 and rankR( _M_<sup>˜︂</sup> _|Ac×B′_ ) _≥_ rankR( _M |Ac×B_ ) _−_ 1, the bound follows. 

We now verify by induction on _t ≥_ 0 that any Boolean matrix _M ∈{_ 0 _,_ 1 _}_<sup>_X×Y_</sup> on finite nonempty sets _X, Y_ satisfying rankR( _M_ ) _≤ k_ and _|X| · |Y | ·_ (1 _− δ_ )<sup>_t_</sup> _<_ 1 admits a protocol tree with at most _t_ (1 + _L_<sup>_∗_</sup> ( _k_<sup>_′_</sup> )) leaves. The base case _t_ = 0 is vacuous since _|X| · |Y | ≥_ 1. For _t_ = _s_ + 1 _≥_ 1, if rankR( _M_ ) = 0, then _M_ = 0 is monochromatic and 1 _≤ t_ (1 + _L_<sup>_∗_</sup> ( _k_<sup>_′_</sup> )) leaf suffices. Otherwise 1 _≤ rM_ := rankR( _M_ ) _≤ k_ , so by hypothesis there exists an _M_ -monochromatic rectangle _A × B ⊆ X × Y_ with _|_<sup>_<u>|</u>_</sup> _X_<sup>_A|_</sup> _|·|_<sup>_·|B_</sup> _Y |_<sup>_<u>|</u>≥δ>_0(hence</sup><sup>_A, B̸_=</sup><sup>_∅_).Both</sup><sup>_Ac_:=</sup><sup>_X\ A_and</sup><sup>_Bc_:=</sup><sup>_Y\ B_satisfy</sup> _|A_<sup>_c_</sup> _| · |Y | ·_ (1 _− δ_ )<sup>_s_</sup> _≤|X| · |Y | ·_ (1 _− δ_ )<sup>_t_</sup> _<_ 1 and _|X| · |B_<sup>_c_</sup> _| ·_ (1 _− δ_ )<sup>_s_</sup> _<_ 1. If _A_<sup>_c_</sup> = _B_<sup>_c_</sup> = _∅_ , 1 leaf suffices; if _A_<sup>_c̸_</sup> = _∅_ and _B_<sup>_c_</sup> = _∅_ , Alice sends **1** _A_ ( _x_ ), giving 1 leaf on _A × Y_ and at most _s_ (1 + _L_<sup>_∗_</sup> ( _k_<sup>_′_</sup> )) leaves on _A_<sup>_c_</sup> _× Y_ by the induction hypothesis (and symmetrically if _A_<sup>_c_</sup> = _∅_ and _B_<sup>_c̸_</sup> = _∅_ ). If _A_<sup>_c_</sup> _, B_<sup>_c̸_</sup> = _∅_ , the rank-split bound gives min(rankR( _M |A×Bc_ ) _,_ rankR( _M |Ac×B_ )) _≤⌊_<sup>_<u>rM</u>_</sup> 2<sup><u>+1</u></sup> _⌋≤⌊_<sup>_<u>k</u>_</sup><sup><u>+1</u></sup> 2<sup>_⌋≤k′_;assuming</sup> without loss of generality that rankR( _M |A×Bc_ ) _≤ k_<sup>_′_</sup> , Alice sends **1** _A_ ( _x_ ) and on _A_ Bob sends **1** _B_ ( _y_ ), yielding 1 leaf on _A × B_ , at most _L_<sup>_∗_</sup> ( _k_<sup>_′_</sup> ) leaves on _A × B_<sup>_c_</sup> , and at most _s_ (1 + _L_<sup>_∗_</sup> ( _k_<sup>_′_</sup> )) leaves on _A_<sup>_c_</sup> _× Y_ , for at most _t_ (1 + _L_<sup>_∗_</sup> ( _k_<sup>_′_</sup> )) leaves in total. Now take any finite Boolean matrix _M_ with rankR( _M_ ) _≤ k_ . If rankR( _M_ ) = 0, 1 leaf suffices; if 1 _≤ rM_ := rankR( _M_ ) _≤ k_ , deduplicating rows and columns reduces to _|X| · |Y | ≤_ 4<sup>_rM_</sup> _≤_ 4<sup>_k_</sup> , so at _Tk_ := _⌈_ (2 _k_ ln 2 + 1) _δ_<sup>_−_1</sup> _⌉≤_ 4 _kδ_<sup>_−_1</sup> we have _|X| · |Y | ·_ (1 _− δ_ )<sup>_Tk_</sup> _≤_ 4<sup>_k_</sup> _e_<sup>_−δTk_</sup> _≤ e_<sup>_−_1</sup> _<_ 1, giving _L_<sup>_∗_</sup> ( _k_ ) _≤ Tk_ (1 + _L_<sup>_∗_</sup> ( _k_<sup>_′_</sup> )) _≤_ 8 _kδ_<sup>_−_1</sup> _L_<sup>_∗_</sup> ( _k_<sup>_′_</sup> ). Because ln _k_ = 4 ln( _k_<sup>1</sup><sup>_/_4</sup> ) _<_ 4 _k_<sup>1</sup><sup>_/_2</sup><sup>_−ε_0</sup> , we have log2(8 _k_ ) _<_ 9 _C_ 0 _k_<sup>1</sup><sup>_/_2</sup><sup>_−ε_0</sup> and log2 _L_<sup>_∗_</sup> ( _k_ ) _≤_ 10 _C_ 0 _k_<sup>1</sup><sup>_/_2</sup><sup>_−ε_0</sup> + log2 _L_<sup>_∗_</sup> ( _⌊_<sup><u>3</u></sup> 4<sup>_k⌋_).Since(3</sup><sup>_/_4)1</sup><sup>_/_2</sup><sup>_−ε_0</sup><sup>_≤_(3</sup><sup>_/_4)1</sup><sup>_/_4</sup><sup>_<_</sup><sup><u>27</u></sup> 29<sup>,iteratingdown</sup> to log2 _L_<sup>_∗_</sup> (1) _≤_ 2 _≤_ 2 _C_ 0 yields log2 _L_<sup>_∗_</sup> ( _r_ ) _≤_ 2 _C_ 0 + 145 _C_ 0 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_0</sup> _<_ 150 _C_ 0 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_0</sup> for all _r ≥_ 2, and therefore log2 _χ_ ( _M_ ) _≤ D_<sup>cc</sup> ( _M_ ) _≤_ 750 _C_ 0 _r_<sup>1</sup><sup>_/_2</sup><sup>_−ε_0</sup> . 

## **References** 

- [1] W. Beckner. Inequalities in Fourier analysis. _Annals of Mathematics_ , 102(1):159–182, 1975. 

- [2] E. Ben-Sasson, S. Lovett, and N. Zewi. An additive combinatorics approach to the log-rank conjecture. _Computational Complexity_ , 23(2):269–288, 2014. Preliminary version in _Proceedings of the 44th Annual ACM Symposium on Theory of Computing (STOC)_ , pages 657–666, 2012. 

- [3] A. Bonami. Étude des coefficients de Fourier des fonctions de _L_<sup>_p_</sup> ( _G_ ). _Annales de l’Institut Fourier_ , 20(2):335–402, 1970. 

- [4] Y. Cai, V. Gupta, Y. Jiang, C. Liaw, A. Mehta, G. Velegkas, and D. Wang. Cogentic: Multi-agent orchestration for automated proof discovery. arXiv preprint arXiv:2609.40324, 2026. 

- [5] D. Gavinsky and S. Lovett. En route to the log-rank conjecture: New reductions and equivalent formulations. _Information Processing Letters_ , 114(7):370–373, 2014. 

- [6] M. Göös, T. Pitassi, and T. Watson. Deterministic communication vs. partition number. _SIAM Journal on Computing_ , 47(6):2435–2450, 2018. 

- [7] F. John. Extremum problems with inequalities as subsidiary conditions. In _Studies and Essays Presented to R. Courant on his 60th Birthday_ , pages 187–204. Interscience, New York, 1948. 

- [8] A. Kotlov. Rank and chromatic number of a graph. _Journal of Graph Theory_ , 26(1):1–8, 1997. 

36 

- [9] N. Linial, S. Mendelson, G. Schechtman, and A. Shraibman. Complexity measures of sign matrices. _Combinatorica_ , 27(4):439–463, 2007. 

- [10] L. Lovász and M. Saks. Lattices, Möbius functions and communication complexity. _Journal of Computer and System Sciences_ , 47(2):322–349, 1993. Preliminary version in _Proceedings of the 29th Annual Symposium on Foundations of Computer Science (FOCS)_ , pages 81–90, 1988. 

- [11] S. Lovett. Communication is bounded by root of rank. _Journal of the ACM_ , 63(1):1:1–1:9, 2016. Preliminary version in _Proceedings of the 46th Annual ACM Symposium on Theory of Computing (STOC)_ , pages 842–846, 2014. 

- [12] N. S. Mande and S. Sanyal. On parity decision trees for Fourier-sparse Boolean functions. In _Proceedings of the 24th International Conference on Randomization and Computation (RANDOM)_ , volume 176 of _LIPIcs_ , pages 36:1–36:16, 2020. 

- [13] N. Nisan and A. Wigderson. On rank vs. communication complexity. _Combinatorica_ , 15(4):557– 565, 1995. 

- [14] G. Pisier. Probabilistic methods in the geometry of Banach spaces. In _Probability and Analysis (Varenna, 1985)_ , volume 1206 of _Lecture Notes in Mathematics_ , pages 167–241. Springer, Berlin, 1986. 

- [15] D. Slepian. The one-sided barrier problem for Gaussian noise. _Bell System Technical Journal_ , 41(2):463–501, 1962. 

- [16] B. Sudakov and I. Tomon. Matrix discrepancy and the log-rank conjecture. _Mathematical Programming_ , 2025. Preprint, `arXiv:2311.18524` , 2023. 

- [17] A. Shpilka, A. Tal, and B. L. Volk. On the structure of Boolean functions with small spectral norm. _Computational Complexity_ , 26(1):229–273, 2017. 

- [18] H. Y. Tsang, C. H. Wong, N. Xie, and S. Zhang. Fourier sparsity, spectral norm, and the log-rank conjecture. In _Proceedings of the 54th Annual IEEE Symposium on Foundations of Computer Science (FOCS)_ , pages 658–667, 2013. 

- [19] A. C.-C. Yao. Some complexity questions related to distributive computing. In _Proceedings of the 11th Annual ACM Symposium on Theory of Computing (STOC)_ , pages 209–213, 1979. 

37 

