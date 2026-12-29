# Unconditional Integer Factorization in Time _LN_ [1 _/_ 3 _, O_ (1)]<sup>∗</sup> 

##### **Abstract** 

We construct an unconditional, zero-error Las Vegas algorithm on a uniform classical multitape Turing machine that computes the complete prime factorization of every integer _N ≥_ 2 in worstcase expected time _LN_ [1 _/_ 3 _,_ 105] and worst-case deterministic workspace _LN_ [1 _/_ 3 _,_ 40], where 



<!-- Start of picture text -->
Lx ( α, c ) := exp(︁ c (ln  x ) α (ln ln  x ) 1 −α )︁<br><!-- End of picture text -->

and _T_ ( _x_ ) _≤ Lx_ [ _α, c_ ] means lim sup _x→∞_ (ln max(1 _, T_ ( _x_ ))) _/_ ((ln _x_ )<sup>_α_</sup> (ln ln _x_ )<sup>1</sup><sup>_−α_</sup> ) _≤ c_ . Every prime factor in the output is certified deterministically by the Agrawal–Kayal–Saxena primality test, and the product of prime powers is checked directly against _N_ . Every implied constant and finite threshold in the proof is effectively computable, and the argument relies on no unproven hypotheses. 

This establishes the number-field-sieve exponent 1 _/_ 3 unconditionally with a single explicit finite constant, improving on the rigorous _LN_ [1 _/_ 2 _,_ 1] bound of Lenstra and Pomerance (1992) and matching the asymptotic exponent of the heuristic General Number Field Sieve. The proof combines four self-contained ingredients: a Siegel-zero-free single-integer hybrid smooth weight that cancels local Euler factors in arithmetic progressions; a truncated discrete Laplace sampler for mod- _N_ polynomials that decouples evaluation fibers; smoothness-cancelling backward telescoping along a bounded-depth geometric descent ladder; and Stark–Chebotarev square certification paired with deterministic 3-adic Newton–Hensel square roots, transcript-symmetric Dixon fruitfulness, and strong-induction self-reduction of cofactors. 

## **1 Introduction** 

### **1.1 Main result** 

How fast can a classical algorithm provably factor an arbitrary integer _N ≥_ 2 without unproven number-theoretic hypotheses? Subexponential complexity is measured by the two-parameter scale 



<!-- Start of picture text -->
Lx ( α, c ) := exp(︁ c (ln  x ) α (ln ln  x )1 −α )︁ ( x > e, α ∈ [0 ,  1] , c ∈ R) ,<br><!-- End of picture text -->

where ln _x_ denotes the natural logarithm. For a nonnegative function _T_ ( _x_ ), we write _T_ ( _x_ ) _≤ Lx_ [ _α, c_ ] as _x →∞_ when 



<!-- Start of picture text -->
ln max(1 , T ( x ))<br>lim sup<br>x→∞ (ln  x ) α (ln ln  x ) 1 −α ≤ c.<br><!-- End of picture text -->

For more than three decades, a wide gap separated rigorous factoring bounds from heuristic algorithms. Dixon’s random-squares method [7] gave the first rigorous subexponential bound 

> ∗This paper was entirely obtained by Cogentic [4], an agentic framework for mathematical discovery, using Gemini 4 as the base model. There was no human interaction other than the initial prompt for Cogentic to generate a full proof. The Cogentic harness was built by Yang Cai, Vineet Gupta, Yanchen Jiang, Christopher Liaw, Aranyak Mehta, Grigoris Velegkas, and Di Wang. 

1 

_LN_ [1 _/_ 2 _,_ 2 _~~√~~_ 2]. In 1992, Lenstra and Pomerance [12] proved an unconditional zero-error Las Vegas factoring bound of _LN_ [1 _/_ 2 _,_ 1] using random imaginary quadratic class groups. By contrast, the General Number Field Sieve (GNFS; see Buhler, Lenstra, and Pomerance [3] and Coppersmith [5]) runs in time _LN_ [︁1 _/_ 3 _,_ (64 _/_ 9)1 _/_ 3]︁, but only under unproven smoothness, splitting, and full-rank heuristics. 

In this paper, we prove unconditionally that every integer _N ≥_ 2 can be completely factored in worst-case expected time _LN_ [1 _/_ 3 _,_ 105] and worst-case deterministic workspace _LN_ [1 _/_ 3 _,_ 40]. Our computational model is a single uniform classical probabilistic multitape Turing machine _M_ equipped with a read-once tape of independent fair coin flips _ω ∈{_ 0 _,_ 1 _}_<sup>N</sup> (defined formally in Section 2.1). Let _TM_ ( _N_ ; _ω_ ) denote the total number of bit operations before halting, and let _SM_ ( _N_ ) := sup _ω∈{_ 0 _,_ 1 _}_ N _SM_ ( _N_ ; _ω_ ) denote the worst-case deterministic workspace across all work, input, and output tapes. 

**Theorem 1.1** (Unconditional Las Vegas factorization in time _LN_ [1 _/_ 3 _,_ 105]) **.** _There exists an unconditional, zero-error Las Vegas uniform probabilistic multitape Turing machine M with the following properties for every integer N ≥_ 2 _given in standard binary representation:_ 

- (1) _M_ ( _N_ ) _halts with probability_ 1 _over its internal fair coin flips ω ∈{_ 0 _,_ 1 _}_<sup>N</sup> _. Every halting execution outputs the exact complete prime factorization N_ =<sup>∏︁</sup><sup>_k_</sup> _i_ =1<sup>_pe_</sup> _i_<sup>_i_(</sup><sup>_p_1</sup><sup>_< · · · < pkprime,_</sup> _ei ∈_ N) _, certified deterministically via Agrawal–Kayal–Saxena primality testing of each pi and direct multiplication_<sup>∏︁</sup><sup>_k_</sup> _i_ =1<sup>_pe_</sup> _i_<sup>_i_=</sup><sup>_N._</sup> 

- (2) _The worst-case expected number of bit operations satisfies_ 



<!-- Start of picture text -->
ln E ω [ T ︁ M ( N ;  ω )]<br>lim sup<br>N →∞ (ln  N ) 1 / 3 (ln ln  N ) 2 / 3 ≤ 105 ,<br><!-- End of picture text -->

_that is,_ E _ω_ [ _TM_ ( _N_ ; _ω_ )] _≤ LN_ [1 _/_ 3 _,_ 105] _. Moreover, the worst-case deterministic workspace satisfies SM_ ( _N_ ) _≤ LN_ [1 _/_ 3 _,_ 40] _. All implied constants and finite thresholds in the proof are effectively computable._ 

_Remark_ 1.2 (Effectivity, uniformity, and worst-case workspace) _._ Three features of Theorem 1.1 deserve emphasis: 

- (a) _Zero unproven hypotheses and effective constants._ The proof uses only classical, peer-reviewed results of analytic and algebraic number theory, all with effective constants (Proposition 2.6). In particular, we do not invoke Siegel’s ineffective theorem on real zeros of Dirichlet _L_ -functions. Every constant and threshold in our analysis is effectively computable. 

- (b) _Uniformity and finite-threshold safety._ The machine _M_ is a single uniform Turing machine with no advice strings and no hardcoded analytic constants. For small inputs, step-for-step interleaving with deterministic trial division guarantees zero-error termination on every coin tape _ω_ . 

- (c) _Deterministic workspace._ The workspace bound _SM_ ( _N_ ) _≤ LN_ [1 _/_ 3 _,_ 40] holds deterministically for every coin sequence _ω ∈{_ 0 _,_ 1 _}_<sup>N</sup> , not merely in expectation, because failed outer phases overwrite their scratch tapes and every recursive call operates on a strictly smaller integer _≤_ 2<sup><u>1</u></sup> _~~√~~ N_ . We have chosen transparent explicit constants (105 and 40) rather than optimizing them at the expense of clarity. 

### **1.2 Overview of the proof for a general mathematician** 

To factor an odd composite integer _N_ that is not a prime power, congruence-of-squares methods seek two units _Z, Y ∈_ (Z _/N_ Z)<sup>_×_</sup> such that _Z_<sup>2</sup> _≡ Y_<sup>2</sup> (mod _N_ ) and _Z̸ ≡±Y_ (mod _N_ ). Then gcd( _Z − Y, N_ ) is a nontrivial divisor of _N_ . 

2 

In the General Number Field Sieve, one chooses an irreducible homogeneous polynomial _f_ ( _X, Y_ ) _∈_ Z[ _X, Y_ ] with leading coefficient _cd_ and degree _d ≈_ (ln _N/_ ln ln _N_ )<sup>1</sup><sup>_/_3</sup> that vanishes at a point ( _g_ 0 _, g_ 1) (mod _N_ ). Letting _θ_ be an algebraic integer root of the associated monic polynomial _f_<sup>˜</sup> , the assignment _θ ↦→ cdg_ 0 _g_ 1<sup>_−_1</sup> mod _N_ defines a ring homomorphism _φ_ : Z[ _θ_ ] _→_ Z _/N_ Z. One then searches for coprime pairs ( _a, b_ ) _∈_ Z<sup>2</sup> whose rational linear form _ag_ 1 _− bg_ 0 and algebraic norm _f_ ( _a, b_ ) are both _B_ -smooth (have all prime factors _≤ B_ ), uses linear algebra over F2 to combine relations into a simultaneous rational and algebraic square, and projects the two square roots into Z _/N_ Z. 

Four fundamental obstacles kept this paradigm heuristic for over three decades: 

- (i) _Siegel zeros in smooth-number arithmetic progressions._ Proving that values along an arithmetic progression are _y_ -smooth runs directly into possible Siegel zeros of Dirichlet _L_ -functions modulo divisors of the step size. 

- (ii) _Polynomial-value smoothness across a descent._ Current sieve methods cannot prove unconditionally that a fixed high-degree polynomial _f_ ( _a, b_ ) takes _B_ -smooth values at small points ( _a, b_ ). Randomizing the polynomial solves one evaluation, but descending large primes across multiple levels introduces adaptive conditioning between parent and child evaluations. 

- (iii) _Algebraic square certification and square roots._ Even prime-ideal valuations above unramified primes do not ensure that an algebraic number is a square, because of units, the 2-torsion of the class group, ramified primes, and the conductor of Z[ _θ_ ] inside the maximal order _OK_ . Moreover, computing the square root of a product of _LN_ (1 _/_ 3 _, c_ ) algebraic numbers without height blowup requires a rigorous _p_ -adic or Archimedean algorithm. 

- (iv) _Fruitfulness._ Even after producing _Z_<sup>2</sup> _≡ Y_<sup>2</sup> (mod _N_ ), deterministic or correlated relations might yield the trivial congruence _Z ≡±Y_ (mod _N_ ). 

Our proof overcomes all four obstacles simultaneously through four interacting mechanisms. Throughout this overview, write Λ1 _/_ 3 := (ln _N_ )<sup>1</sup><sup>_/_3</sup> (ln ln _N_ )<sup>2</sup><sup>_/_3</sup> , Λ2 _/_ 3 := (ln _N_ )<sup>2</sup><sup>_/_3</sup> (ln ln _N_ )<sup>1</sup><sup>_/_3</sup> , and Υ := (ln _N/_ ln ln _N_ )<sup>1</sup><sup>_/_3</sup> . 

**1. A Siegel-zero-free single-integer hybrid smooth weight (Section 3).** Instead of counting all _y_ 1-smooth integers in a short arithmetic progression _z_ 0 + _m_ AP _t_ , we detect smooth integers with a custom four-fold convolution weight _w_ ˜︁ _y_ 1 _,u_ 0 = ( _c_ 0 _∗ c_ 1 _∗ c_ 1 _∗ c_ 1) _/_ (4 _u_ 0)! (Definition 3.4). It counts representations 



<!-- Start of picture text -->
1<br>n  =  m 1 p 1 p 2  · · · p 4 u 0 − 1 , m 1 ∈ (︂ 2 y 1 , y 1 ]︂ ∩ Z , pi ∈P ( y 1) := {︂ p prime : 1 2 y 1 < p ≤ y 1 }︂ .<br><!-- End of picture text -->

The single unrestricted integer factor _m_ 1 solves two problems at once: 

- _Exact local-factor cancellation._ Whenever _g_ AP := gcd( _z_ 0 _, m_ AP) _≤ y_ 1<sup>3</sup><sup>_/_10</sup> , we have _g_ AP _<_<sup><u>1</u></sup> 2<sup>_y_1,</sup> so _g_ AP is coprime to every prime _pi ∈P_ ( _y_ 1) and must divide _m_ 1. Putting _m_<sup>_′_</sup> := _m_ AP _/g_ AP and _m_<sup>_′_</sup> 1<sup>:=</sup><sup>_m_1</sup><sup>_/g_AP,theconditiongcd(</sup><sup>_m′_</sup> 1<sup>_, m′_) = 1contributesadensityfactor</sup><sup>_φ_(</sup><sup>_m′_)</sup><sup>_/m′_that</sup> cancels against 1 _/φ_ ( _m_<sup>_′_</sup> ) from Dirichlet character orthogonality: 



<!-- Start of picture text -->
1 1 1<br>g AP · φ ( m m′ ′ ) · φ ( m ′ ) = m AP .<br><!-- End of picture text -->

Thus the main-term density _ν_ ( _z_ 0; _y_ 1 _, u_ 0) is completely independent of the arithmetic progression modulus _m_ AP. 

- _Elimination of Siegel zeros._ We split nonprincipal characters _χ_ mod _m_<sup>_′_</sup> at conductor _y_ 1<sup>3</sup><sup>_/_5</sup> . Low-conductor characters ( _r ≤ y_ 1<sup>3</sup><sup>_/_5</sup> ) that make the prime polynomial _Py_ 1( _χ_<sup>_∗_</sup> _, it_ ) large are 

3 

rare: an explicit hybrid large sieve (Lemma 3.2) limits their count to at most (ln _N_ )<sup>83</sup> . For each such heavy low-conductor character, we bypass _L_ -function zeros completely by applying the Pólya–Vinogradov inequality and a truncated Brun sieve (Lemma 3.3) directly to the single integer variable _m_<sup>_′_</sup> 1<sup>.Everyremainingcharacterhassmall</sup><sup>_Py_</sup> 1<sup>(</sup><sup>_χ∗, it_)orlargeconductor</sup> in ( _y_ 1<sup>3</sup><sup>_/_5</sup> _, Q_ AP], where the hybrid large sieve rules out all but a tiny set _F_ bad of exceptional conductors. 

For every progression modulus _m_ AP _≤ Q_ AP free of divisors in _F_ bad, Lemma 3.5 proves an unconditional asymptotic formula for the average of _w_ ˜︁ _y_ 1 _,u_ 0 with super-polynomial relative error exp( _−_ 27(ln ln _N_ )<sup>2</sup> ). 

**2. Discrete Laplace polynomial sampling and mod-** _N_ **decoupling (Section 4).** To avoid unproven smoothness heuristics for a fixed polynomial, we randomize two binary forms _f_ 1 _, f_ 2 of odd degree _d ≈_<sup><u>1</u></sup> 2<sup>Υ.Wefixabasepair(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_∈_[</sup><sup>_G,_2</sup><sup>_G_]2with</sup><sup>_G ≈LN_(2</sup><sup>_/_3</sup><sup>_,_3),pickamonicirreducible</sup> _h_ 0 _∈_ F3[ _X_ ] of degree _d_ , and parameterize _fc_ ˜( _X, Y_ ) =<sup>∑︁</sup><sup>_d_</sup> _i_ =0<sup>(</sup><sup>_c_¯</sup><sup>_i_+3</sup><sup>_c_˜</sup><sup>_i_)</sup><sup>_XiYd−i_so that</sup><sup>_fc_˜(</sup><sup>_X,_1)</sup><sup>_≡h_0(</sup><sup>_X_)</sup> (mod 3) and _fc_ ˜( _g_ 0 _, g_ 1) _≡_ 0 (mod _N_ ). Pinning _fc_ ˜ mod 3 = _h_ 0 automatically guarantees irreducibility over Q and 3 ∤ _fc_ ˜( _a, b_ ) for every primitive pair ( _a, b_ ). 

Instead of a uniform box or a discrete Gaussian, we draw ˜ _c_<sup>(1)</sup> _,_ ˜ _c_<sup>(2)</sup> independently from a truncated discrete Laplace distribution _G_ Lap( _c_ ˜) = exp( _−α_ Lap _∥c_ ˜ _∥_ 1) **1** _c_ ˜ _∈B_ ˜︁<sup>restrictedtothemod-</sup><sup>_N_coset</sup><sup>_L_˜︁</sup><sup>_N_</sup> (Definition 4.1). Writing the _ℓ_ 1 exponential weight as a layer-cake mixture of axis-aligned boxes [ _−Ri, Ri_ ] allows exact polynomial-time sampling via (3 _/_ 4)-LLL lattice reduction (Lemma 4.2(2)). Crucially, the Laplace weight gives both multiplicative shift invariance (Lemma 4.2(4)) and exact decoupling of any _R ≤⌈J/_ 2 _⌉_ +3 polynomial evaluations from the mod- _N_ constraint (Lemma 4.2(3)), with tail error _LN_ (1 _/_ 3 _, −_ 5) far smaller than the squared smoothness density _LN_ (1 _/_ 3 _, −_ 3 _._ 88). 

**3. Smoothness-cancelling path telescoping on a geometric ladder (Section 4).** A random residue _w_ = _z_<sup>2</sup> mod _N_ has size _≈ N_ , so it is rarely directly _B_ -smooth for _B ≈ LN_ (1 _/_ 3 _,_ 18). Instead, we first split _w ≡ x_ 1 _<u>y</u>_ 1<sup>_−_1</sup> (mod _N_ ) via two-dimensional Lagrange–Gauss reduction into coprime integers _x_ 1 _, y_ 1 _≤_<sup><u>1</u></sup> 2 _~~√~~ N_ that each factor into _r_ 0 _≈_<sup><u>3</u></sup> 2<sup>Υ primes in (</sup><sup><u>1</u></sup> 2<sup>_Q_0</sup><sup>_, Q_0],where</sup><sup>_Q_0</sup><sup>_≈_(</sup><sup><u>1</u></sup> 2 _~~√~~ N_ )<sup>1</sup><sup>_/r_0</sup> _≈ LN_ (2 _/_ 3 _,_ 1 _/_ 3) (Proposition 2.3). To eliminate each prime _q_ 0 _∈_ (<sup><u>1</u></sup> 2<sup>_Q_0</sup><sup>_, Q_0]downtothefactorbase</sup><sup>_B_,webuildageometricladder</sup> of prime scales: 



<!-- Start of picture text -->
Y 0 :=  Q 0 , Yj := ⌊︁exp(︁(3 / 4) j  ˆ︁ ℓQ )︁⌋︁ (1  ≤ j < J ) , YJ :=  B,<br><!-- End of picture text -->

with _J ≤_ 1 _._ 2 ln ln _N_ . At depth 0, we search the special- _q_ 0 lattice Λ _q_ 0 _,rq_ rat0<sup>=</sup><sup>_{ag_1</sup><sup>_≡bg_0(mod</sup><sup>_q_0)</sup><sup>_}_</sup> in a box _Bq_ 0 of side _Eq_ 0 _≈_<sup>_~~√~~_</sup> _<u>q</u>_ 0 _LN_ (1 _/_ 3 _,_ 2) so that ( _ag_ 1 _− bg_ 0) _/q_ 0 is _B_ -smooth (Lemma 4.3) and _f_ 1( _a, b_ ) is _Y_ 2-smooth. At each deeper algebraic node _q ∈ Ij_ := ( _Yj_ +1 _, Yj_ ] on side _ι ∈{_ 1 _,_ 2 _}_ , we cancel _ag_ 1 _− bg_ 0 between the two homomorphisms _φ_ 1 _, φ_ 2 via 



<!-- Start of picture text -->
1  ≡ cι,dc − ι ′ ,d 1 φι ( γι ( a )) − 1 φι′ ( γι′ ( a )) (mod N ) ( ι ′ := 3  − ι )<br><!-- End of picture text -->

and require both _fι_ ( **a** ) _/q_ and _fι′_ ( **a** ) to be _y_ ( _j_ )-smooth, where _y_ ( _j_ ) := _Y_ min( _j_ +2 _,J_ ). Because every child jumps at least two rungs down the ladder, the recursion depth never exceeds _⌈J/_ 2 _⌉≤_ 0 _._ 65 ln ln _N_ , and the total tree size is at most (log2 _N_ )<sup>_⌈J/_2</sup><sup>_⌉_+1</sup> _≤_ exp((ln ln _N_ )<sup>2</sup> ) = _LN_ [1 _/_ 3 _, o_ (1)]. 

At every node, shifting _fc_ ˜ by a homogeneous multiple of the ancestor vanishing polynomial _P_ anc( _X, Y_ ) =<sup>∏︁</sup> _t<r_<sup>(</sup><sup>_b_</sup> _t_<sup>_∗X−a∗_</sup> _t_<sup>_Y_)andusingProposition2.4togetherwithLemma3.5provessecond-</sup> moment concentration (Lemma 4.4): a node fails local goodness with conditional probability at most exp( _−_ 25(ln ln _N_ )<sup>2</sup> ). To propagate this across depth _r ≤_ 0 _._ 65 ln ln _N_ without losing the 

4 

subexponential smoothness density _µt_ at each edge, Definition 4.5 accepts each candidate **a** with probability _X_ **a** (the product of _w_ ˜︁ weights). On the locally good event _Z_<sup>˜︁</sup> alg _≥_ 2<sup><u>1</u></sup><sup>_µt_,theselection</sup> probability of **a** is bounded by _µ_ <u>2</u> _t_<sup>_X_</sup><sup>**a**.Takingtheexpectationinbackwardtelescopingcancels</sup><sup>_µt_</sup> identically at every edge, multiplying by only 3 log2 _N_ per depth (Lemma 4.6): 



<!-- Start of picture text -->
(3 log2  N ) ⌈J/ 2 ⌉ ·  2 e − 25(ln ln  N )2 ≤ e − 23(ln ln  N )2 ≪ (ln  N ) − 6 .<br><!-- End of picture text -->

Thus a single random pair ( _f_ 1 _, f_ 2) successfully descends at least 3 _/_ 4 of all primes in (<sup><u>1</u></sup> 2<sup>_Q_0</sup><sup>_, Q_0]with</sup> probability at least 9 _/_ 10. 

**4. Square certification,** 3 **-adic roots, blind Dixon fruitfulness, and strong induction (Sections 5–6).** Collecting _R_ tot _≈ LN_ (1 _/_ 3 _,_ 18) descended relations and clearing all factor-base parities over F2 places each side’s algebraic product into the enlarged obstruction group _VA_<sup>_′_</sup> _ι_<sup>_⊆K_</sup> _ι_<sup>_×_</sup> of elements with even Jordan–Hölder length at every maximal ideal of _Aι_ = Z[ _θι_ ] outside _cι,d_ (Proposition 2.5 and Lemma 5.1). We append _L_ ch = _O_ ((ln _N_ )<sup>2</sup> ) uniform degree-1 quadratic character columns at prime scale _x_ ch = 2<sup>_K_ch</sup> with _K_ ch _≈ LN_ (1 _/_ 3 _,_ 8 _/_ 15). Because _d_ is odd and (2 _d_ )! = _LN_ (1 _/_ 3 _,_ 1 _/_ 3 + _o_ (1)) _≪_ ln _x_ ch, Stark’s lemma and Landau–Page repulsion allow at most one exceptional quadratic subfield per number field _Kι_ , while effective Chebotarev eliminates every other nontrivial obstruction class. Hence the surviving kernel inside ( _VA_<sup>_′_</sup> 1<sup>_/_(</sup><sup>_K_</sup> 1<sup>_×_)2)</sup><sup>_×_(</sup><sup>_V_</sup> _A_<sup>_′_</sup> 2<sup>_/_(</sup><sup>_K_</sup> 2<sup>_×_)2)has</sup> F2-dimension at most 2. Extracting 3 independent kernel vectors guarantees a nonzero combination that is a genuine square on both sides. Because _fι_ ( _X,_ 1) mod 3 = _h_ 0( _X_ ) is irreducible of odd degree _d_ , we have 4 _|_ (3<sup>_d_</sup> + 1) and Z[ _θι_ ] _/_ 3Z[ _θι_ ]<sup>_∼_</sup> = F3 _d_ , so an explicit initial root _β_ 0 = _α_ 0<sup>(3</sup><sup>_d_+1)</sup><sup>_/_4</sup> _∈_ F<sup>_×_</sup> 3<sup>_d_liftsdeterministicallyby</sup> quadratic 3-adic Newton–Hensel iteration in Z3[ _θι_ ] to recover the exact integer polynomial square root _β_<sup>ˆ</sup> _ι_ ( _X_ ) _∈_ Z[ _X_ ] (Lemma 5.2). Throughout relation collection and linear algebra, each secret unit _zm ∈_ (Z _/N_ Z)<sup>_×_</sup> is sealed and exposed only through _wm_ = _zm_<sup>2mod</sup><sup>_N_.Onceweconstruct</sup><sup>_Y_</sup> with _Y_<sup>2</sup> _≡_<sup>∏︁</sup> _m∈T_<sup>_wm_(mod</sup><sup>_N_),unsealing</sup><sup>_Z_:=∏︁</sup> _m∈T_<sup>_zm_mod</sup><sup>_N_splits</sup><sup>_N_withexactconditional</sup> probability 1 _−_ 2<sup>1</sup><sup>_−ω_(</sup><sup>_N_)</sup> _≥_ 1 _/_ 2 (Lemma 5.3). 

Finally, how do we factor the smooth-ratio cofactors _x_ 1 _, y_ 1 _≤_<sup><u>1</u></sup> 2 _~~√~~ N_ and the descent cofactors _≤ N_<sup>1</sup><sup>_/_10</sup> unconditionally? We simply call our own algorithm recursively! Because 



<!-- Start of picture text -->
(︁ln( 12 √ N ))︁1 / 3 <  2 − 1 / 3(ln  N )1 / 3 (2 − 1 / 3 <  0 . 7938) ,<br><!-- End of picture text -->

a strong-induction bound of _LN_ (1 _/_ 3 _,_ 104) contracts to _LN_ (1 _/_ 3 _,_ 82 _._ 56) on each cofactor, leaving more than 21 _._ 4 units in the exponent to absorb the _M_ cap _≤ LN_ (1 _/_ 3 _,_ 21 _._ 15) trials per outer phase: 21 _._ 15 + 82 _._ 56 = 103 _._ 71 _<_ 104 _<_ 105. Interleaving step-for-step with deterministic trial division handles all finite thresholds uniformly without non-uniform advice. 

### **1.3 Parameter summary and organization** 

Table 1 summarizes the principal scales and their roles in the proof. The paper is organized as follows: 

- **Section 2** fixes notation, the Turing-machine model, standard primitives, four self-contained auxiliary propositions (proved in Appendix A), the classical peer-reviewed theorems used, and the non-circular parameter schedule (Definition 2.7 and Lemma 2.8). 

- **Section 3** develops the analytic machinery: Gevrey-2 cutoffs (Lemma 3.1), the explicit hybrid large sieve (Lemma 3.2), the truncated Brun sieve (Lemma 3.3), the Siegel-free short-interval AP asymptotic for _w_ ˜︁ _y_ 1 _,u_ 0 (Lemma 3.5), and special- _q_ lattice-box geometry (Lemma 3.6). 

5 

Table 1: Principal algorithmic and analytic scales for _N ≥ N_ 0 (Λ1 _/_ 3 = (ln _N_ )<sup>1</sup><sup>_/_3</sup> (ln ln _N_ )<sup>2</sup><sup>_/_3</sup> , Λ2 _<u>/</u>_ 3 = (ln _N_ )<sup>2</sup><sup>_/_3</sup> (ln ln _N_ )<sup>1</sup><sup>_/_3</sup> , Υ = (ln _N/_ ln ln _N_ )<sup>1</sup><sup>_/_3</sup> ). 

|Symbol|Asymptotic scale|Role in the algorithm and proof|
|---|---|---|
|_d, r_0|1<br>2<sup>Υ (odd),</sup><br>3<br>2<sup>Υ</sup>|Degree of _f_1_, f_2 and prime count per root co-<br>factor|
|_Q_0|_LN_(2_/_3_,_1_/_3)|Root prime scale: _Q_<sup>_r_0</sup><br>0 <sup>_≤_1</sup><br>2<br>_~~√~~_<br>_N_, _Q_<sup>2</sup><sup>_r_0</sup><br>0<br>_≥_<sup>1</sup><br>8<sup>_N_</sup>|
|_B_|_LN_(1_/_3_,_18)|Factor-base smoothness bound<br>|
|_G, M_|_LN_(2_/_3_,_3), 3_LN_(2_/_3_,_8)|Base pair scale (_g_0_, g_1)_∈_[_G,_2_G_]<sup>2 </sup>and leading<br>scale|
|_W, W_cut_,_ Λ0|_LN_(2_/_3_,_8_−o_(1)), _LN_(2_/_3_,_7_−o_(1)), 32Λ1_/_3|Laplace box width, layer-cake floor, and decay<br>rate|
|_J, Yj_|_≤_1_._2 ln ln_N_, exp((3_/_4)<sup>_j_ </sup>ln_Q_0)|Geometric descent ladder from _Y_0 =_Q_0 down<br>to _YJ_ =_B_|
|_Eq, Bq_|_~~√~~_<br>_qLN_(1_/_3_,_2)|Special-_q_ box [ <sup>3</sup><br>4<sup>_Eq, Eq_]</sup><sup>_×_ [</sup> <sup>1</sup><br>8<sup>_Eq,_</sup> <sup>1</sup><br>4<sup>_Eq_]</sup>|
|_S_skew_, M_bins|_LN_(1_/_3_,_1_/_2), _LN_(1_/_3_,_19_/_100)|Non-skewness threshold and Level-0 slope-bin<br>count|
|_H_0_, K_0_, E_gcd|_LN_(1_/_3_,_21_/_5), _e_<sup>160(ln ln</sup><sup>_N_)2</sup>, _e_<sup>(ln</sup><sup>_N_)1</sup><sup>_/_4</sup>|Composite bad-conductor and ancestor-gcd<br>cutoffs|
|_K_ch_, x_ch|_LN_(1_/_3_,_8_/_15), 2<sup>_K_ch</sup>|Stark–Chebotarev quadratic-character prime<br>scale|
|_R_tot_, M_cap|_LN_(1_/_3_,_18 +_o_(1)), _LN_(1_/_3_,_21_._1 +_o_(1))|Target relation count and trials per outer phase|



- **Section 4** constructs the discrete Laplace polynomial ensemble and layer-cake sampler (Lemma 4.2), proves Level-0 rational smoothing (Lemma 4.3) and local second-moment concentration (Lemma 4.4), specifies `DescentTree` (Definition 4.5), and proves global descent readiness by path telescoping (Lemma 4.6). 

- **Section 5** proves Stark–Chebotarev square certification (Lemma 5.1), deterministic 3-adic Newton–Hensel square roots (Lemma 5.2), and transcript-symmetric Dixon fruitfulness (Lemma 5.3). 

- **Section 6** specifies the complete machine _M_ (Definition 6.1) and proves Theorem 1.1. 

- **Appendix A** gives self-contained proofs of Propositions 2.2–2.5. 

## **2 Preliminaries, Computational Model, and Parameter Schedule** 

This section establishes our notation, computational model, and standard Turing-machine primitives. We then state four self-contained auxiliary propositions (whose proofs appear in Appendix A), record the classical peer-reviewed theorems invoked in our proof, and specify our algorithmic and analytic parameters in strict non-circular order. 

### **2.1 Notation, computational model, and standard primitives** 

Throughout the paper, N = _{_ 1 _,_ 2 _,_ 3 _, . . . }_ ; ln _x_ denotes the natural logarithm for _x >_ 0, and log2 _x_ := (ln _x_ ) _/_ (ln 2). For a finite set _S_ , _|S|_ or # _S_ denotes its cardinality. For _n ∈_ N, we write: 

- _φ_ ( _n_ ) := _|_ (Z _/n_ Z)<sup>_×_</sup> _|_ for Euler’s totient function and _µ_ ( _n_ ) for the Möbius function; 

- _ω_ ( _n_ ) :=<sup>∑︁</sup> _p|n_<sup>1forthenumberofdistinctprimedivisorsof</sup><sup>_n_andΩ(</sup><sup>_n_):=∑︁</sup> _p_<sup>_e_</sup> _∥n_<sup>_e_forthe</sup> number of prime divisors counted with multiplicity (with _ω_ (1) := Ω(1) := 0); 

- _π_ ( _x_ ) := # _{p_ prime : _p ≤ x}_ and _P_<sup>+</sup> ( _n_ ) := max( _{_ 1 _} ∪{p_ prime : _p | n}_ ), calling _n ∈_ Z _\ {_ 0 _}_ 

6 

_y-smooth_ if _P_<sup>+</sup> ( _|n|_ ) _≤ y_ . 

Sums and products indexed by _p, q, ℓ_ run over rational primes unless stated otherwise. For a prime _p_ and _m ∈_ Z _\ {_ 0 _}_ , _vp_ ( _m_ ) _∈_ Z _≥_ 0 is the _p_ -adic valuation ( _p_<sup>_vp_(</sup><sup>_m_)</sup> _∥ m_ ). For ( _a, b_ ) _∈_ Z<sup>2</sup> _\ {_ (0 _,_ 0) _}_ , we write gcd( _a, b_ ) := gcd( _|a|, |b|_ ) _≥_ 1 (with gcd(0 _, m_ ) := _|m|_ ) and call ( _a, b_ ) _primitive_ if gcd( _a, b_ ) = 1. For _x, y ∈_ R<sup>_m_</sup> , set _⟨x, y⟩_ :=<sup>∑︁</sup><sup>_m_</sup> _i_ =1<sup>_xiyi_,</sup><sup>_∥x∥_1:=∑︁</sup><sup>_m_</sup> _i_ =1<sup>_|xi|_,</sup><sup>_∥x∥_2:=</sup><sup>_⟨x, x⟩_1</sup><sup>_/_2,and</sup><sup>_∥x∥∞_:=</sup> max1 _≤i≤m |xi|_ . For a full-rank lattice Λ _⊂_ R<sup>_m_</sup> , det(Λ) denotes its covolume and Λ<sup>_∗_</sup> := _{y ∈_ R<sup>_m_</sup> : _⟨y, h⟩∈_ Z _∀h ∈_ Λ _}_ denotes its dual lattice. When _m_ = 2, the successive minima are _λ_ 1(Λ) := min _v∈_ Λ _\{_ 0 _} ∥v∥_ 2 and _λ_ 2(Λ) := min _{_ max( _∥v_ 1 _∥_ 2 _, ∥v_ 2 _∥_ 2) : _v_ 1 _, v_ 2 _∈_ Λ linearly independent _}_ . For probability distributions _µ, ν_ on a countable set _X_ , their total-variation distance is _d_ TV( _µ, ν_ ) := sup _E⊆X |µ_ ( _E_ ) _− ν_ ( _E_ ) _|_ = 2<sup><u>1</u></sup> ∑︁ _x∈X_<sup>_|µ_(</sup><sup>_x_)</sup><sup>_−ν_(</sup><sup>_x_)</sup><sup>_|_,andUnif(</sup><sup>_X_)denotestheuniformlawonafinite</sup> nonempty set _X_ . A starred sum ∑︂ _∗ χ_<sup>_∗_</sup> mod _r_<sup>runsoverprimitiveDirichletcharactersofconductor</sup><sup>_r_.</sup> For real _x ≥_ 16, define the subexponential building blocks 



<!-- Start of picture text -->
Λ1 / 3( x ) := (ln  x ) 1 / 3 (ln ln  x ) 2 / 3 , Λ2 / 3( x ) := (ln  x ) 2 / 3 (ln ln  x ) 1 / 3 , Υ( x ) := .<br>(︃ ln lnln  x x )︃1 / 3<br><!-- End of picture text -->

For _c ∈_ R, write _Lx_ (1 _/_ 3 _, c_ ) := exp( _c_ Λ1 _/_ 3( _x_ )) and _Lx_ (2 _/_ 3 _, c_ ) := exp( _c_ Λ2 _/_ 3( _x_ )). For all _x ≥_ 2 and _c >_ 0, define 

_Fc_ ( _x_ ) := exp(︂ _c_ (ln _x_ )<sup>1</sup><sup>_/_3(︁</sup> ln max( _e,_ ln _x_ ))︁2 _/_ 3<sup>)︂</sup> _≥_ 1 _,_ 

which agrees with _Lx_ (1 _/_ 3 _, c_ ) for every _x ≥ e_<sup>_e_</sup> . 

**Definition 2.1** (Uniform zero-error Las Vegas multitape Turing machine) **.** A _uniform zero-error Las Vegas multitape Turing machine M_ is a single fixed multitape Turing machine equipped with a read-once random-bit tape supplying independent fair coin flips _ω_ = ( _ω_ 1 _, ω_ 2 _, . . ._ ) _∈{_ 0 _,_ 1 _}_<sup>N</sup> at unit cost per bit read, together with standard input, work, and output tapes. For each integer _N ≥_ 2 given in standard binary of bit-length _b_ := _⌈_ log2( _N_ + 1) _⌉_ , let _TM_ ( _N_ ; _ω_ ) _∈_ N _∪{_ + _∞}_ be the total number of transitions before halting, and let _SM_ ( _N_ ; _ω_ ) be the maximum number of tape cells visited across the input, work, and output tapes (excluding the read-once coin tape, whose head never moves left and stores no state). We require Pr _ω_ [ _TM_ ( _N_ ; _ω_ ) _< ∞_ ] = 1 for every _N ≥_ 2, and that every halting execution outputs the exact prime factorization _N_ =<sup>∏︁</sup><sup>_k_</sup> _i_ =1<sup>_pe_</sup> _i_<sup>_i_withprimes</sup><sup>_p_1</sup><sup>_< · · · < pk_and</sup> integers _ei ≥_ 1. The worst-case expected time is E _ω_ [ _TM_ ( _N_ ; _ω_ )], and the worst-case deterministic workspace is _SM_ ( _N_ ) := sup _ω∈{_ 0 _,_ 1 _}_ N _SM_ ( _N_ ; _ω_ ). 

We use the following standard primitives on a uniform multitape Turing machine: 

- _Integer arithmetic._ Addition, multiplication, division with remainder, and extended Euclidean gcd on _n_ -bit integers run deterministically in _O_ ( _n_<sup>2</sup> ) bit operations and _O_ ( _n_ ) space (with multiplication in _O_ ( _n_ log _n_ ) bit operations by Harvey and van der Hoeven [8, Theorem 1.1]). Modular exponentiation _a_<sup>_e_</sup> mod _m_ runs in _O_ ((log2( _e_ + 1))(log2 _m_ )<sup>2</sup> ) bit operations and _O_ (log2 _m_ ) space. 

- _Deterministic_ (3 _/_ 4) _-LLL lattice reduction._ Given a basis ( **w** 1 _, . . . ,_ **w** _n_ ) of a full-rank lattice Λ _⊂_ Z<sup>_n_</sup> with max _j ∥_ **w** _j∥_ 2 _≤ B_ 0 ( _B_ 0 _≥_ 2), the LLL algorithm of Lenstra, Lenstra, and Lovász [11, Proposition 1.26] computes a (3 _/_ 4)-LLL-reduced basis ( **b** 1 _, . . . ,_ **b** _n_ )—whose Gram– Schmidt orthogonalization ( **b**<sup>_∗_</sup> 1<sup>_, . . . ,_</sup><sup>**b**</sup><sup>_∗_</sup> _n_<sup>)satisfies</sup><sup>_|µj,m|≤_1</sup><sup>_/_2for1</sup><sup>_≤m<j≤n_and</sup> _∥_ **b**<sup>_∗_</sup> _j_ +1<sup>_∥_</sup> 2<sup>2</sup><sup>_≥_(</sup><sup><u>3</u></sup> 4<sup>_−µ_2</sup> _j_ +1 _,j_<sup>)</sup><sup>_∥_</sup><sup>**b**</sup><sup>_∗_</sup> _j_<sup>_∥_</sup> 2<sup>2</sup><sup>_≥_</sup><sup><u>1</u></sup> 2<sup>_∥_</sup><sup>**b**</sup><sup>_∗_</sup> _j_<sup>_∥_</sup> 2<sup>2—indeterministic</sup><sup>_O_(</sup><sup>_n_6(log</sup> 2<sup>_B_0)3)bitoperationsand</sup> _O_ ( _n_<sup>3</sup> log2 _B_ 0) space. 

- _Deterministic primality certification._ By the Agrawal–Kayal–Saxena theorem [1, Theorem 5.1] and its errata [2], testing whether an integer _n ≥_ 2 is prime runs deterministically in 

7 

_O_ ((log2 _n_ )<sup>11</sup> ) bit operations and _O_ ((log2 _n_ )<sup>7</sup> ) space with effective constants. Indeed, Lemma 4.3 of [1] bounds the auxiliary modulus by _r ≤_ max _{_ 3 _, ⌈_ (log2 _n_ )<sup>5</sup> _⌉}_ , so polynomial residues and multiplications modulo ( _X_<sup>_r_</sup> _−_ 1 _, n_ ) occupy at most _O_ ( _r_ (log2 _n_ ) log log( _n_ + 3)) _⊆ O_ ((log2 _n_ )<sup>7</sup> ) bits of workspace. 

- _Deterministic perfect-power extraction._ For _n ≥_ 2 and each integer _k_ with 2 _≤ k ≤⌊_ log2 _n⌋_ , binary search on [2 _,_ 2<sup>_⌈_(log2</sup><sup>_n_)</sup><sup>_/k⌉_</sup> ] checks whether _n_ = _m_<sup>_k_</sup> for some _m ∈_ N. This takes total time _O_ ((log2 _n_ )<sup>4</sup> ) and space _O_ (log2 _n_ ). Iterating writes _n_ = _n_<sup>_k_</sup> 0<sup>0with</sup><sup>_k_0</sup><sup>_∈_Nand</sup><sup>_n_0</sup><sup>_≥_2nota</sup> perfect power. 

- _Exact uniform and Bernoulli sampling._ To sample uniformly on _{_ 0 _,_ 1 _, . . . , K −_ 1 _}_ ( _K ∈_ N), return 0 if _K_ = 1; otherwise set _m_ := _⌈_ log2 _K⌉_ , draw _m_ fair bits as _u ∈{_ 0 _, . . . ,_ 2<sup>_m_</sup> _−_ 1 _}_ , and repeat until _u < K_ . Each attempt succeeds with probability _K/_ 2<sup>_m_</sup> _>_ 1 _/_ 2, taking expected time _O_ (log2( _K_ + 1)) and deterministic space _O_ (log2( _K_ + 1)) by overwriting _u_ . Capping at _T_ attempts fails with probability _<_ 2<sup>_−T_</sup> while keeping the conditional output law given acceptance equal to Unif( _{_ 0 _, . . . , K −_ 1 _}_ ). For integers 0 _≤ P ≤ Q_ ( _Q ≥_ 1), drawing _u ∼_ Unif( _{_ 0 _, . . . , Q−_ 1 _}_ ) and returning **1** _u<P_ realizes an exact Bernoulli( _P/Q_ ) coin in expected time and deterministic space _O_ (log2( _Q_ + 1)). 

- _Exact monic irreducible sampling over_ F3 _._ Given an odd integer _d ≥_ 3, draw _h_ 0( _X_ ) = _X_<sup>_d_</sup> +<sup>∑︁</sup><sup>_d_</sup> _i_ =0<sup>_−_1</sup><sup>_h_¯</sup><sup>_iXi_(</sup><sup>_h_¯</sup><sup>_i∈{_0</sup><sup>_,_1</sup><sup>_,_2</sup><sup>_}_)uniformlyfromthe3</sup><sup>_d_monicdegree-</sup><sup>_d_polynomialsinF3[</sup><sup>_X_].</sup> Test deterministically whether _X_<sup>3</sup><sup>_d_</sup> _≡ X_ (mod _h_ 0) and gcd( _X_<sup>3</sup><sup>_d/ℓ_</sup> _− X, h_ 0) = 1 in F3[ _X_ ] for every prime divisor _ℓ | d_ . These two conditions hold if and only if _h_ 0 is irreducible over F3. By Möbius inversion, there are _d_<sup><u>1</u></sup> ∑︁ _e|d_<sup>_µ_(</sup><sup>_e_)3</sup><sup>_d/e≥_</sup> _d_<sup><u>1</u>(3</sup><sup>_d −d ·_3</sup><sup>_d/_3)</sup><sup>_≥_</sup> 2<sup><u>3</u></sup> _d_<sup>_d_suchirreducibles(since</sup> _d ·_ 3<sup>_−_2</sup><sup>_d/_3</sup> _≤_ 1 _/_ 3 _<_ 1 _/_ 2 for _d ≥_ 3), so each proposal succeeds with probability _≥_ 21 _d_<sup>,taking</sup> expected _O_ ( _d_<sup>5</sup> ) bit operations and deterministic _O_ ( _d_<sup>2</sup> ) space. 

### **2.2 Auxiliary lattice, algebraic, and analytic tools** 

We begin with four self-contained auxiliary propositions on mod- _N_ polynomial lattices, twodimensional lattice reduction, discrete homogeneous linear forms, and monogenic orders. To keep the main narrative focused, we defer their elementary proofs to Appendix A. 

**Proposition 2.2** (Mod- _N_ polynomial lattice bound) **.** _Let N ≥_ 3 _, d_ 0 _≥_ 2 _, and G ≥_ 2 _be integers, and let g_ 0 _, g_ 1 _∈_ Z _satisfy_ 1 _≤ g_ 0 _, g_ 1 _≤_ 2 _G and_ gcd( _g_ 0 _, g_ 1) = gcd( _g_ 1 _, N_ ) = 1 _. Let mN ∈{_ 0 _, . . . , N −_ 1 _} be the unique integer with g_ 1 _mN ≡ g_ 0 (mod _N_ ) _. For each integer n ≥_ 2 _, put_ 



<!-- Start of picture text -->
n− 1<br>Λ n := ( h 0 , . . . , hn− 1)  ∈ Z n : ∑︂ hsm s N ≡ 0 (mod N ) ,<br>{︃ s =0 }︃<br><!-- End of picture text -->

_and for each rN ∈_ Z _, put_ 



<!-- Start of picture text -->
d 0 − 1<br>Ld 0 ,N ( rN ) := c  = ( c 0 , . . . , cd 0 − 1)  ∈ Z d 0 : ∑︂ cim i N ≡ rN (mod N ) .<br>{︃ }︃<br>i =0<br><!-- End of picture text -->

- (1) Dual-lattice and LLL bound. _For every integer n ≥_ 2 _with g_ 1<sup>_n−_1</sup> _> N/_ 2 _, we have_ [Z<sup>_n_</sup> : Λ _n_ ] = det(Λ _n_ ) = _N , every y ∈_ Λ<sup>_∗_</sup> _n_<sup>_\ {_0</sup><sup>_}satisfies∥y∥∞≥_</sup> 41 _G_<sup>_,andevery_(3</sup><sup>_/_4)</sup><sup>_-LLL-reduced_</sup> _basis_ ( **b** 1 _, . . . ,_ **b** _n_ ) _of_ Λ _n satisfies_ max1 _≤j≤n ∥_ **b** _j∥_ 2 _≤_ 2<sup>(</sup><sup>_n_+3)</sup><sup>_/_2</sup> _G. Consequently, the fundamental parallelepiped Pn_ := _{_<sup>∑︁</sup><sup>_n_</sup> _j_ =1<sup>_θj_</sup><sup>**b**</sup><sup>_j_:</sup><sup>_θj∈_[</sup><sup>_−_1</sup><sup>_/_2</sup><sup>_,_1</sup><sup>_/_2)</sup><sup>_}satisfies_Vol</sup><sup>_n_(</sup><sup>_Pn_)=</sup><sup>_Nand_</sup> sup _z∈Pn ∥z∥∞ ≤ n_ 2<sup>(</sup><sup>_n_+1)</sup><sup>_/_2</sup> _G._ 

8 

- (2) Box count on arbitrary cosets. _Let B_ 0 =<sup>∏︁</sup><sup>_d_</sup> _i_ =0<sup>0</sup><sup>_−_1[</sup><sup>_Ai, Bi_]</sup><sup>_haveintegerendpointsAi< Bi,and_</sup> _put W_ min := min0 _≤i≤d_ 0 _−_ 1( _Bi − Ai_ ) _and M_ 0 := _|_ Z<sup>_d_0</sup> _∩B_ 0 _|_ =<sup>∏︁</sup><sup>_d_</sup> _i_ =0<sup>0</sup><sup>_−_1(</sup><sup>_Bi−Ai_+1)</sup><sup>_.Ifg_</sup> 1<sup>_d_0</sup><sup>_−_1</sup> _> N/_ 2 _and W_ min _≥_ 16 _d_ 0 _η, where η_ := _d_ 02<sup>(</sup><sup>_d_0+1)</sup><sup>_/_2</sup> _G, then for every rN ∈_ Z _,_ 



<!-- Start of picture text -->
M 0 1  − 6 d 0 η ≤|Ld 0 ,N ( rN )  ∩B 0 | ≤ M 0 1 + 16 d 0 η .<br>N (︃ W min )︃ N (︃ 3 W min )︃<br><!-- End of picture text -->

**Proposition 2.3** (Lagrange–Gauss reduction and smooth modular ratio splitting) **.** 

- (1) _Let_ Λ = Z _w_ 1 +Z _w_ 2 _⊂_ Z<sup>2</sup> _be a rank-_ 2 _lattice with_ max( _∥w_ 1 _∥_ 2 _, ∥w_ 2 _∥_ 2) _≤ B_ 0 ( _B_ 0 _≥_ 2) _. Lagrange– Gauss reduction computes a basis_ ( _v_ 1 _, v_ 2) _of_ Λ _satisfying ∥v_ 1 _∥_ 2 _≤∥v_ 2 _∥_ 2 _and |⟨v_ 1 _, v_ 2 _⟩| ≤_<sup><u>1</u></sup> 2<sup>_∥v_1</sup><sup>_∥_</sup> 2<sup>2</sup> _deterministically in O_ ((ln _B_ 0)<sup>3</sup> ) _bit operations and O_ (ln _B_ 0) _space. Every such basis obeys_ 



<!-- Start of picture text -->
∥x 1 v 1 +  x 2 v 2 ∥ 2 2 ≥ 1 (︁ x 12 ∥v 1 ∥ 2 2 +  x 2 2 ∥v 2 ∥ 2 2 )︁ ( ∀x 1 , x 2 ∈ R) ,<br>2<br><!-- End of picture text -->



<!-- Start of picture text -->
∥v 1 ∥ 2 =  λ 1(Λ) , ∥v 2 ∥ 2 =  λ 2(Λ) , and det(Λ)  ≤∥v 1 ∥ 2 ∥v 2 ∥ 2 ≤ √ 23 det(Λ) .<br><!-- End of picture text -->

- (2) _Let N ≥_ 15 _be an odd integer, put GN_ := (Z _/N_ Z)<sup>_×_</sup> _, and put QN_ := _{x_<sup>2</sup> : _x ∈ GN }. Let Q ⊆{p prime_ : _p_ ∤ _N, p ≤ Q_ 0 _} be a finite set of distinct primes of cardinality MQ_ := _|Q| ≥_ 16 _, and let r_ 0 _≥_ 1 _be an integer satisfying_ 2 _r_ 0 _≤ MQ/_ 4 _and Q_<sup>_r_</sup> 0<sup>0</sup><sup>_≤_</sup><sup><u>1</u></sup> 2 _~~√~~ N . Fix any s ∈ QN , draw t ∼_ Unif( _GN_ ) _, set z_ := _st_<sup>2</sup> mod _N ∈ QN , let_ ( _x_ 1 _, y_ 1) _be a shortest nonzero vector_ ( _computed by part_ (1)) _of Lz_ := _{_ ( _x, y_ ) _∈_ Z<sup>2</sup> : _x ≡ zy_ (mod _N_ ) _}, and replace_ ( _x_ 1 _, y_ 1) _by_ ( _−x_ 1 _, −y_ 1) _if x_ 1 _<_ 0 _. Then the probability that x_ 1 =<sup>∏︁</sup> _p∈A_<sup>_pandy_1=∏︁</sup> _q∈B_<sup>_qforsomedisjointr_0</sup><sup>_-element_</sup> _subsets A, B ⊆Q is at least_ 



<!-- Start of picture text -->
1 2 r 0 MQ − 1 2 r 0 MQ r 0 e 3 r 0+1 .<br>φ ( N ) (︄ r 0 )︄(︄ 2 r 0 )︄ |QN | (︄ r 0 )︄<br><!-- End of picture text -->

**Proposition 2.4** (Equidistribution of discrete homogeneous linear forms) **.** _Let n ≥_ 1 _be an integer, let a, b ∈_ Z _\ {_ 0 _} satisfy_ gcd( _a, b_ ) = 1 _, set C_ := max( _|a|, |b|_ ) _≥_ 1 _, and let W_ 0 _≥_ 4 _nC be an integer. For w_ = ( _w_ 0 _, . . . , wn_ ) _∼_ Unif((Z _∩_ [ _−W_ 0 _, W_ 0])<sup>_n_+1</sup> ) _, set_ 



<!-- Start of picture text -->
n n<br>Sn ( w ) := ∑︂ wia i ( −b ) n−i , qn ( z ) := Pr w [ Sn ( w ) =  z ] , Rn :=  W 0 ∑︂ |a| i |b| n−i ≤ ( n  + 1) W 0 C n .<br>i =0 i =0<br><!-- End of picture text -->

_Let q_ ˜︁ _n_ : R _→_ [0 _, ∞_ ) _denote the probability density of the continuous sum_<sup>∑︁</sup> _i_<sup>_n_</sup> =0<sup>_Uiai_(</sup><sup>_−b_)</sup><sup>_n−i,where_</sup> _U_ 0 _, . . . , Un ∼_ Unif([ _−W_ 0 _, W_ 0]) _are independent. Then q_ ˜︁ _n is continuous, even, nonincreasing on_ [0 _, ∞_ ) _, supported on_ [ _−Rn, Rn_ ] _, and satisfies ∥q_ ˜︁ _n∥∞_ = _q_ ˜︁ _n_ (0) _≤_ (2 _W_ 0 _C_<sup>_n_</sup> )<sup>_−_1</sup> _. Put_ ∆ _q_ ˜︁ _n_ ( _R_ ) := _q_ ˜︁ _n_ ( _R_ ) _− q_ ˜︁ _n_ ( _R_ + 1) _≥_ 0 _for all integers R ≥_ 0 ( _which vanishes for R > Rn_ ) _. Then every function f_ : Z _→_ [0 _,_ 1] _satisfies_ 



<!-- Start of picture text -->
Rn R<br>E w [︁ f ( Sn ( w ))]︁ − ∑︂ ∆ q ˜︁ n ( R ) ∑︂ f ( z ) ⃓ ⃓⃓⃓ ≤ 9 n ( n  + 1) C ,<br>W 0<br>R =0 z = −R<br>Rn<br>∑︂ (2 R  + 1)∆ q ˜︁ n ( R )  − 1 ⃓ ⃓⃓⃓ ≤ 9 n ( n  + 1) C ,<br>W 0<br>R =0<br><!-- End of picture text -->

_and_<sup>∑︁</sup><sup>_R_</sup> _R_<sup>0</sup> =0<sup>_−_1(2</sup><sup>_R_+ 1)∆</sup><sup>_q_˜︁</sup><sup>_n_(</sup><sup>_R_)</sup><sup>_≤_</sup> _WR_ 0 _C_ <u>0</u><sup>_<u>n</u>forallintegersR_0</sup><sup>_≥_1</sup><sup>_._</sup> 

**Proposition 2.5** (Monogenic length valuations and square-obstruction dimension) **.** _Let f_ ( _X, Y_ ) = ∑︁ _di_ =0<sup>_aiXiYd−i∈_Z[</sup><sup>_X, Y_]</sup><sup>_beirreducibleover_Q</sup><sup>_ofodddegreed≥_3</sup><sup>_withad_</sup> _̸_<sup>=0</sup><sup>_and_∆</sup><sup>_f_:=</sup> disc( _f_ ( _X,_ 1)) _̸_ = 0 _. Let α_ rt _∈_ C _satisfy f_ ( _α_ rt _,_ 1) = 0 _, and put K_ := Q( _α_ rt) ([ _K_ : Q] = _d_ ) _, θ_ := _adα_ rt _∈OK, and A_ := Z[ _θ_ ] _⊆OK. Let f_<sup>˜</sup> ( _X_ ) := _a_<sup>_d_</sup> _d_<sup>_−_1</sup> _f_ ( _X/ad,_ 1) _∈_ Z[ _X_ ] _be the monic minimal polynomial of θ over_ Q _, with discriminant_ ∆:= disc(<sup>˜</sup> _f_<sup>˜</sup> ) = _a_<sup>(</sup> _d_<sup>_d−_1)(</sup><sup>_d−_2)</sup> ∆ _f̸_ = 0 _._ 

9 

- (1) _For every maximal ideal_ p _∈_ Max( _A_ ) _, the Jordan–Hölder length l_ p _,A_ ( _x_ ) := length _A_ p( _A_ p _/xA_ p) _∈_ Z _≥_ 0 ( _x ∈ A \ {_ 0 _}_ ) _satisfies l_ p _,A_ ( _xy_ ) = _l_ p _,A_ ( _x_ ) + _l_ p _,A_ ( _y_ ) _and extends uniquely to a group homomorphism l_ p _,A_ : _K_<sup>_×_</sup> _→_ Z _. For every prime p_ ∤ ∆<sup>˜</sup> _, we have A ⊗_ Z Z( _p_ ) = _OK ⊗_ Z Z( _p_ ) _, so maximal ideals_ p _∋ p of A biject with prime ideals_ P _| pOK and satisfy l_ p _,A_ = ordP _._ 

- (2) _Define VA_ := _{x ∈ K_<sup>_×_</sup> : _l_ p _,A_ ( _x_ ) _≡_ 0 (mod 2) _∀_ p _∈_ Max( _A_ ) _}. Then_ ( _K_<sup>_×_</sup> )<sup>2</sup> _⊆ VA,_ 



<!-- Start of picture text -->
dimF2 (︁ VA/ ( K× )2)︁ ≤ 2 d  log2( |  ˜∆ |  + 4) +  d,<br><!-- End of picture text -->

_and f_<sup>˜</sup><sup>_′_</sup> ( _θ_ ) _OK ⊆ A._ 

We also collect the classical peer-reviewed theorems of analytic and algebraic number theory used in the paper. Every implied constant below is effective. 

**Proposition 2.6** (Classical analytic and algebraic number theory bounds) **.** 

- (1) Prime number theorem and Brun–Titchmarsh inequality [6, Chapter 18, p. 113], [13, Theorem 2]. _There exist effective absolute constants c_ PNT _>_ 0 _and C_ PNT _≥_ 1 _such that for all real x ≥_ 2 _, putting_ Li( _x_ ) := ∫︁2 _x_<sup>(ln</sup><sup>_t_)</sup><sup>_−_1</sup><sup>_dt,_</sup> 



<!-- Start of picture text -->
|π ( x )  − Li( x ) | ≤ C PNT  x  exp(︁ −c PNT √ ln  x )︁ .<br><!-- End of picture text -->

_Moreover, for all real u ≥_ 1 _and h >_ 1 _,_ 



<!-- Start of picture text -->
π ( u  +  h )  − π ( u )  < 2 h<br>ln  h .<br><!-- End of picture text -->

- (2) Pólya–Vinogradov inequality [14, Theorem 9.18] (see also [6, Chapter 23]). _For every primitive Dirichlet character χ_<sup>_∗_</sup> _of conductor r >_ 1 _and all integers M_ 1 _∈_ Z _and L ≥_ 1 _,_ 



<!-- Start of picture text -->
M 1+ L<br>∑︂ χ ∗ ( n ) ⃓ ⃓⃓⃓ < √ r ln  r.<br>n = M 1+1<br><!-- End of picture text -->

- (3) Landau–Page repulsion [6, Chapter 14, p. 95]. _There exists an effective absolute constant c_ LP _∈_ (0 _,_ 1 _/_ 4) _such that for every real Z ≥_ 3 _, among all real primitive Dirichlet characters χ_<sup>_∗_</sup> _of conductor r ≤ Z, at most one has an L-function L_ ( _s, χ_<sup>_∗_</sup> ) _with a real zero β ≥_ 1 _− c_ LP _/_ ln _Z._ 

- (4) Multiplicative large sieve inequality [9, Theorem 7.13]. _For all integers Q ≥_ 1 _, M_ 1 _∈_ Z _, L ≥_ 1 _, and all complex numbers aM_ 1+1 _, . . . , aM_ 1+ _L,_ 



<!-- Start of picture text -->
Q M 1+ L 2 M 1+ L<br>∑︂ r ∑︂ ∗ ∑︂ anχ ∗ ( n ) ⃓ ≤ ( L − 1 +  Q 2 ) ∑︂ |an| 2 .<br>r =1 φ ( r ) χ ∗ mod  r n = M 1+1 n = M 1+1<br><!-- End of picture text -->

- (5) Stark’s lemma and effective Chebotarev density [15, Lemma 8], [10, Theorem 1.3]. _There exist effective absolute constants c_ St _, c_ LO _>_ 0 _and C_ LO _≥_ 1 _with the following properties:_ 

   - (i) _For any number field E/_ Q _of degree nE_ = [ _E_ : Q] _>_ 1 _and absolute discriminant dE_ = _|_ ∆ _E|, the Dedekind zeta function ζE_ ( _s_ ) _has at most one zero in {_ Re( _s_ ) _≥_ 1 _−_ (4 ln _dE_ )<sup>_−_1</sup> _, |_ Im( _s_ ) _| ≤_ (4 ln _dE_ )<sup>_−_1</sup> _}. If such a zero β_ 0 _exists, it is real and simple; moreover, if β_ 0 _≥_ 1 _−_ ( _c_ St _nE_ ! ln _dE_ )<sup>_−_1</sup> _, then ζF_ ( _β_ 0) = 0 _for some quadratic subfield F ⊆ E._ 

10 

- (ii) _For any finite Galois extension E/K of number fields with G_ = Gal( _E/K_ ) _, nE_ = [ _E_ : Q] _>_ 1 _, and dE_ = _|_ ∆ _E|, every conjugacy class C ⊆ G, and all real x ≥_ exp(10 _nE_ (ln _dE_ )<sup>2</sup> ) _, the count πC_ ( _x, E/K_ ) _of prime ideals_ P _⊂OK unramified in E with NK/_ Q(P) _≤ x and Artin symbol_ Art _E/K_ (P) = _C obeys_ 



<!-- Start of picture text -->
πC ( x, E/K )  − |C| (︁ −c LO  n−E 1 / 2 √ ln  x )︁ ,<br>|G| Li( x ) ⃓ ⃓⃓⃓ ≤ | | G C | | Li( xβ 0) +  C LO  x  exp<br><!-- End of picture text -->

_where the term_<sup>_<u>|</u>_</sup> _|_<sup>_C_</sup> _G_<sup>_<u>|</u>_</sup> _|_<sup>Li(</sup><sup>_xβ_0)</sup><sup>_ispresentonlyiftherealzeroβ_0</sup><sup>_ofζE_(</sup><sup>_s_)</sup><sup>_exists._</sup> 

### **2.3 Non-circular parameter schedule** 

Every algorithmic quantity below is computed deterministically from _N_ in strict dependency order, with no circular references and no hidden analytic constants. 

**Definition 2.7** (Algorithmic and analytic parameters) **.** Fix the explicit rational constants 



<!-- Start of picture text -->
δ := 1 g := 3 , τ := 1 µ  := 8 , β := 18 , η 0 := 2 , ρ  := 3 κ ch := 8<br>2 , 3 , 4 , 15 ,<br><!-- End of picture text -->

together with _κ_ 0 :=<sup><u>1</u></sup> 2<sup>ln 2</sup><sup>_∈_(0</sup><sup>_._3465</sup><sup>_,_0</sup><sup>_._3466)andtheexplicitcutoff</sup><sup>_N_alg:= 210000.Foreveryinteger</sup> _N > N_ alg, define the following quantities in order: 

- (1) _Computable logarithmic scales and precision._ Compute deterministic dyadic rationals _L_ ˆ︁1 _, L_ ˆ︁2 _,_ ˆ︁Λ1 _/_ 3 _,_ ˆ︁Λ2 _/_ 3 _,_ Υˆ︁ _∈_ 2 _−_ 30Z satisfying 



<!-- Start of picture text -->
|L ˆ︁ 1  − ln  N | ≤ 2 − 25 , |L ˆ︁ 2  − ln ln  N | ≤ 2 − 25 ,<br>| Λ ˆ︁ 1 / 3  − Λ1 / 3( N ) | ≤ 2 − 20 , | Λ ˆ︁ 2 / 3  − Λ2 / 3( N ) | ≤ 2 − 20 , | Υ ˆ︁  − Υ( N ) | ≤ 2 − 20 .<br><!-- End of picture text -->

Set the fine precision _P_ log := _⌈_ 60 _L_<sup>ˆ︁</sup> 2<sup>2+ 40</sup><sup>_⌉∈_N.Foranypositiverational</sup><sup>_x∈_[2</sup><sup>_, N_2]given</sup> as a reduced fraction with numerator and denominator _≤ N_<sup>2</sup> , let ln<sup>ˆ︁</sup> ( _x_ ) _∈_ 2<sup>_−P_log</sup> Z be the deterministic dyadic rational obtained by approximating ln _x_ to error _≤_ 2<sup>_−P_log</sup><sup>_−_2</sup> and rounding to the nearest multiple of 2<sup>_−P_log</sup> (so _|_ ln<sup>ˆ︁</sup> ( _x_ ) _−_ ln _x| ≤_ 2<sup>_−P_log</sup> ). Similarly, let _κ_ ˆ︁0 _∈_ 2<sup>_−P_log</sup> Z satisfy _|κ_ ˆ︁0 _− κ_ 0 _| ≤_ 2<sup>_−P_log</sup> . 

(2) _Primary integer scales._ Define 



<!-- Start of picture text -->
d  := 2⌊︂ 2 δ Υˆ︁ ⌋︂ + 1 , r 0 := ⌈︂ 21 τ Υˆ︁ ⌉︂ = ⌈︂ 32 Υˆ︁ ⌉︂ , Q 0 := max{︁ q ∈ N : 4 q 2 r 0 ≤ N }︁ ,<br>B := ⌈︁exp( β  ˆ︁Λ1 / 3)⌉︁ , G  := ⌈︁exp( g Λˆ︁ 2 / 3)⌉︁ , M := 3⌈︁exp( µ Λˆ︁ 2 / 3)⌉︁ ,<br>Kξ := ⌈︁exp(30 L ˆ︁22 ) ⌉︁ , W := ⌊︂ M ⌋︂ , W cut := ⌈︁ W exp( − Λˆ︁ 2 / 3)⌉︁ , Λ0 := ⌈︁32Λˆ︁ 1 / 3⌉︁ .<br>6 Kξ<br><!-- End of picture text -->

Throughout, integer ceilings and floors of exp( _x_ ) are computed via a deterministic rational approximation to exp( _x_ ) of relative error _≤_ 2<sup>_−P_log</sup> , followed by integer ceiling or floor; hence each lies in [(1 _−_ 2<sup>_−P_log</sup> ) _e_<sup>_x_</sup> _−_ 1 _,_ (1 + 2<sup>_−P_log</sup> ) _e_<sup>_x_</sup> + 1]. 

- (3) _Geometric descent ladder and tuned smoothness grid._ Put _ℓ_<sup>ˆ︁</sup> _Q_ := ln<sup>ˆ︁</sup> (max(2 _, Q_ 0)) and _ℓ_<sup>ˆ︁</sup> _B_ := ln(max(2ˆ︁ _, B_ )), and define 



<!-- Start of picture text -->
J := min<br>{︁ j ∈ N : (3 / 4) j  ˆ︁ ℓQ ≤ ℓ ˆ︁ B + 1}︁ ,<br><!-- End of picture text -->

11 



<!-- Start of picture text -->
Y 0 :=  Q 0 , Yj := ⌊︁exp(︁(3 / 4) j  ˆ︁ ℓQ )︁⌋︁ (1  ≤ j ≤ J − 1) , YJ :=  B.<br><!-- End of picture text -->

Whenever _B_ = _YJ < YJ−_ 1 _< · · · < Y_ 1 _< Y_ 0 = _Q_ 0, partition ( _B, Q_ 0] into buckets _Ij_ := ( _Yj_ +1 _, Yj_ ] (0 _≤ j ≤ J −_ 1) and assign to bucket _Ij_ the child smoothness cap _y_ ( _j_ ) := _Y_ min( _j_ +2 _,J_ ). Set _u_ cap := _⌈_ 4Υ<sup>ˆ︁</sup> _⌉_ and _L_ grid := _⌈_ 6 _u_ cap _ℓ_<sup>ˆ︁</sup> _Q⌉_ . For each _k ∈{_ 2 _, . . . , J}_ and _ℓ ∈{_ 0 _,_ 1 _, . . . , L_ grid _}_ , set _yk,ℓ_ := _⌊E_<sup>ˆ︁</sup> _k,ℓ⌋_ , where _E_<sup>ˆ︁</sup> _k,ℓ_ approximates _Yk_ exp( _−ℓ/_ (10 _u_ cap)) to relative error _≤_ 2<sup>_−P_log</sup> . To each rational scale _X∗ ∈_ [2 _, N_ ] paired with a cap _Yk_ (2 _≤ k ≤ J_ , _Yk ≥_ 4), assign deterministically 



<!-- Start of picture text -->
lnˆ︁ ( X∗ ) lnˆ︁ ( X∗ )<br>u 0( X∗, Yk ) := , ℓ∗ ( X∗, Yk ) := 10 u cap ln(ˆ︁ Yk )  − κ ˆ︁0  − .<br>⌈︃ 4(ln( ˆ︁ Yk )  − 1 / 2) ⌉︃ ⌊︃ (︃ 4 u 0( X∗, Yk ) )︃⌋︃<br><!-- End of picture text -->

Set _y∗_ ( _X∗, Yk_ ) := _yk,ℓ∗_ ( _X∗,Yk_ ) whenever _u_ 0( _X∗, Yk_ ) _≥_ 10 and 0 _≤ ℓ∗_ ( _X∗, Yk_ ) _≤ L_ grid; otherwise set _u_ 0( _X∗, Yk_ ) := 10 and _y∗_ ( _X∗, Yk_ ) := 0 as an out-of-range sentinel, and extend this same sentinel ( _u_ 0( _X∗, Yk_ ) := 10, _y∗_ ( _X∗, Yk_ ) := 0) to any positive rational _X∗ ∈/_ [2 _, N_ ] or _Yk <_ 4. (4) _Lattice-box, truncation, character, and validity parameters._ For each integer _q ∈_ ( _B, Q_ 0], define 



<!-- Start of picture text -->
Eq := 8⌈︂ 18 √ q exp( η 0Λ ˆ︁ 1 / 3)⌉︂ , Bq := (︂Z  ∩ [︂ 43 Eq, Eq ]︂)︂ × (︂Z  ∩ [︂ 81 Eq, 4 1 Eq ]︂)︂ .<br><!-- End of picture text -->

Define the computable cutoffs 



<!-- Start of picture text -->
S skew := ⌈︁exp(︁ 12 Λˆ︁ 1 / 3 )︁⌉︁ , M bins := ⌈︁exp(︁ 10019 Λˆ︁ 1 / 3 )︁⌉︁ , M wed := ⌈︁exp(︁45 L ˆ︁22)︁⌉︁ ,<br>H 0 := ⌈︁exp(︁ 215 Λˆ︁ 1 / 3 )︁⌉︁ , K 0 := ⌈︁exp(︁160 L ˆ︁22)︁⌉︁ , E gcd := ⌈︁exp(︁ˆ︁ L 11 / 4)︁⌉︁ ,<br><!-- End of picture text -->

with _L_<sup>ˆ︁1</sup> 1<sup>_/_4</sup> approximated to additive error _≤_ 2<sup>_−_20</sup> . For each prime _p_ , put _eH_ 0( _p_ ) := max _{e ∈_ Z _≥_ 0 : _p_<sup>_e_</sup> _≤ H_ 0 _}_ . Set _K_ ch := _⌈_ exp( _κ_ chΛ<sup>ˆ︁</sup> 1 _/_ 3) _⌉_ and _x_ ch := 2<sup>_K_ch</sup> . We say that `ParamsValid` ( _N_ ) holds if: 



<!-- Start of picture text -->
d ≥ 9 , r 0 ≥ 10 , J ≥ 4 , 2 100 ≤ B =  YJ <  2 B − 1  < YJ− 1 < · · · < Y 1 < Y 0 =  Q 0 ,<br>d > J + 4 , G d−J− 4 > N, W ≥ 8 W cut , W cut ≥ 16( d  + 1)⌈︁( d  + 1)2( d +3) / 2 G ⌉︁ .<br><!-- End of picture text -->

Finally, define four analytic-only auxiliary scales (never computed by the algorithm): 



<!-- Start of picture text -->
θ ls :=  LN (1 / 3 , − 3 / 5) , T Mel :=  LN (1 / 3 ,  1) ,<br>M pair := ⌈︁ LN (1 / 3 ,  3 / 20)⌉︁ , MG := ⌈︁exp(︁30(ln ln  N )2)︁⌉︁ .<br><!-- End of picture text -->

**Lemma 2.8** (Computability and asymptotic parameter inequalities) **.** _For every integer N > N_ alg _, all algorithmic quantities in Definition 2.7_ ( _evaluating Eq, eH_ 0( _p_ ) _, and_ ( _y∗_ ( _X∗, Yk_ ) _, u_ 0( _X∗, Yk_ )) _on demand, testing_ _`ParamsValid`_ ( _N_ ) _, and representing x_ ch = 2<sup>_K_ch</sup> _by K_ ch) _are deterministically computable in_ (ln _N_ )<sup>_O_(1)</sup> _bit operations and_ (ln _N_ )<sup>_O_(1)</sup> _space. Moreover, there exists an effective integer threshold N_ 0 _> N_ alg _such that for every N ≥ N_ 0 _,_ _`ParamsValid`_ ( _N_ ) _holds, x_ ch _has bit-length K_ ch + 1 _≤ LN_ (1 _/_ 3 _,_ 3 _/_ 5) _, and:_ 



<!-- Start of picture text -->
(1) d ≥ 9 is odd, d = ( 1 2 + o (1))Υ( N ) , r 0 ≥ 10 , Q 0 r 0 ≤ 12 √ N , Q 2 0 r 0 ≥ 18 N , and ln  Q 0 =<br>( 3 1 +  o (1))Λ2 / 3( N ) .<br>(2) G d−J− 4 > N , W ≥ LN (2 / 3 ,  7 . 99) , W cut ≥ LN (2 / 3 ,  6 . 99) , and<br><!-- End of picture text -->



<!-- Start of picture text -->
W cut<br>16( d  + 1)⌈︁( d  + 1)2( d +3) / 2 G ⌉︁ ≤ LN (2 / 3 ,  3 . 01)  ≤<br>LN (2 / 3 ,  3 . 9) .<br><!-- End of picture text -->

12 

- (3) 4 _≤ J ≤_ 1 _._ 2 ln ln _N , B_ = _YJ <_ 2 _B −_ 1 _< YJ−_ 1 _< · · · < Y_ 1 _< Y_ 0 = _Q_ 0 _, and every q ∈ Ij_ (0 _≤ j ≤ J −_ 1) _satisfies q > Yj_ +1 _≥ y_ ( _j_ ) _≥ B, Eq ≤ q/LN_ (1 _/_ 3 _,_ 6 _._ 9) _, and_ (ln _q_ ) _/_ ln _y_ ( _j_ ) _≤_<sup><u>16</u></sup> 9<sup>+10</sup><sup>_−_3</sup><sup>_._</sup> _Every prime p ∈_ ( _B, y_ ( _j_ )] _lies in Ij′ with j_<sup>_′_</sup> _≥ j_ + 2 _. Every sequence p_ 0 _∈ Ij_ 0 _, . . . , pr−_ 1 _∈ Ijr−_ 1 _with jt_ +1 _≥ jt_ + 2 _satisfies r ≤⌈J/_ 2 _⌉≤_ 0 _._ 65 ln ln _N , Ept >_ 8 _Ept_ +1 _, and_ 



<!-- Start of picture text -->
r− 1<br>∑︂ ln(2 Ept )  ≤ 8 7 ln  Q 0 + 0 . 01 Λ2 / 3( N )  ≤ 0 . 40 Λ2 / 3( N ) .<br>t =0<br><!-- End of picture text -->

- (4) _The grid {yk,ℓ}_ (2 _≤ k ≤ J,_ 0 _≤ ℓ ≤ L_ grid) _has at most_ 12(ln _N_ )(ln ln _N_ ) _index pairs_ ( _k, ℓ_ ) _. In each of the following cases:_ • _q ∈ Ij_ (0 _≤ j ≤ J −_ 1) _,_ ( _a, b_ ) _∈Bq, X∗ ∈{Ma_<sup>_d_</sup> _/q, Ma_<sup>_d_</sup> _}, and Yk_ = _y_ ( _j_ ) _;_ 

• _q_ 0 _∈_ (<sup><u>1</u></sup> 2<sup>_Q_0</sup><sup>_, Q_0]</sup><sup>_,_(</sup><sup>_a, b_)</sup><sup>_∈Bq_0</sup><sup>_,_(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_∈_[</sup><sup>_G,_2</sup><sup>_G_]2</sup><sup>_,X∗_= (</sup><sup>_ag_1</sup><sup>_−bg_0)</sup><sup>_/q_0</sup><sup>_,andYk_=</sup><sup>_B;_</sup> _Definition 2.7_ (3) _produces u_ 0 _∈_ [max(10 _,_ 30<sup><u>1</u>Υ(</sup><sup>_N_))</sup><sup>_,u_cap]</sup><sup>_,ℓ∗∈{_0</sup><sup>_,_1</sup><sup>_, . . . , L_grid</sup><sup>_},andy∗∈_</sup> [ _Yk_<sup>1</sup><sup>_−_10</sup><sup>_−_3</sup> _, Yk_ ] _⊆_ [ _B_<sup>0</sup><sup>_._99</sup> _, Q_ 0] ( _so y∗ ≥_ 2<sup>100</sup> ) _satisfying_ 4 _u_ 0 _≤_ 0 _._ 96 Υ( _N_ ) ( _with_ 4 _u_ 0 _≤_ 0 _._ 16 Υ( _N_ ) _for X∗_ = ( _ag_ 1 _− bg_ 0) _/q_ 0 _, and_ 4 _u_ 0 _≤_ 0 _._ 46 Υ( _N_ ) _when q ∈_ (<sup><u>1</u></sup> 2<sup>_Q_0</sup><sup>_, Q_0]</sup><sup>_,X∗_=</sup><sup>_Mad,Yk_=</sup><sup>_Y_2)</sup><sup>_,_</sup> 



<!-- Start of picture text -->
(8 u 0 ln  y∗ ) u 0 ≤ LN (1 / 3 ,  0 . 25) .<br>4 u 0(ln  y∗ − κ 0)  − ln  X∗ ⃓⃓ ≤ 1 2 ,<br><!-- End of picture text -->

_Proof. Computability and fixed-point precision._ Let _b_ := _⌈_ log2( _N_ + 1) _⌉_ . Given any target precision _P∗ ∈_ N, set _P_ work( _P∗_ ) := _P∗_ + _⌈_ log2 _b⌉_ + 60. First compute ln 2<sup>ˆ︃</sup> _∈_ 2<sup>_−_2</sup><sup>_P_work(</sup><sup>_P∗_)</sup> Z with _|_ ln 2<sup>ˆ︃</sup> _−_ ln 2 _| ≤_ 2<sup>_−_2</sup><sup>_P_work(</sup><sup>_P∗_)</sup> by truncating ln 2 = 2<sup>∑︁</sup> _i_<sup>_P_</sup> =0<sup>work(</sup><sup>_P∗_)</sup> 3<sup>_−_(2</sup><sup>_i_+1)</sup> _/_ (2 _i_ + 1) in fixed-point precision 2 _P_ work( _P∗_ ) + _⌈_ log2 _P_ work( _P∗_ ) _⌉_ + 10 (the tail is _<_ 3<sup>_−_2</sup><sup>_P_work(</sup><sup>_P∗_)</sup> _<_ 2<sup>_−_3</sup><sup>_P_work(</sup><sup>_P∗_)</sup> ). For any reduced rational _x_ = _u/v ∈_ [2 _, N_<sup>2</sup> ] (1 _≤ u, v ≤ N_<sup>2</sup> ), find _m ∈_ Z _≥_ 1 ( _m ≤_ 2 _b_ ) such that _s_ := _u/_ (2<sup>_m_</sup> _v_ ) _∈_ [1 _,_ 2). Set _z_ := ( _s −_ 1) _/_ ( _s_ + 1) _∈_ [0 _,_ 1 _/_ 3) and _z_ ˆ := _⌊_ 2<sup>_P_work(</sup><sup>_P∗_)</sup> _z⌋_ 2<sup>_−P_work(</sup><sup>_P∗_)</sup> , which shifts ln _s_ by at most <u>94</u><sup>2</sup><sup>_−P_work(</sup><sup>_P∗_).Evaluating</sup><sup>_m_</sup> ln 2<sup>ˆ︃</sup> +2<sup>∑︁</sup> _i_<sup>_P_</sup> =0<sup>work(</sup><sup>_P∗_)</sup> _z_ ˆ<sup>2</sup><sup>_i_+1</sup> _/_ (2 _i_ +1) in fixed-point precision 2 _P_ work( _P∗_ ) incurs total additive error at most 4 _·_ 2<sup>_−P_work(</sup><sup>_P∗_)</sup> _≪_ 2<sup>_−P∗−_2</sup> (since _m ·_ 2<sup>_−_2</sup><sup>_P_work(</sup><sup>_P∗_)</sup> _≤_ 2 _b ·_ 2<sup>_−_2</sup><sup>_P_work(</sup><sup>_P∗_)</sup> _<_ 2<sup>_−P_work(</sup><sup>_P∗_)</sup> ) and runs in _O_ ((ln _N_ )<sup>2</sup> + _P_ work( _P∗_ )<sup>3</sup> ) bit operations and _O_ (ln _N_ + _P_ work( _P∗_ )) space. Applying this routine with _P_ 0 := 2 _⌈_ log2 _b⌉_ + 80 = _O_ (ln ln _N_ ) yields ln _N_ and ln ln _N_ to additive error _≤_ 2<sup>_−P_0</sup> . Binary search on cubes and fourth powers followed by rounding to 2<sup>_−_30</sup> Z produces _L_ ˆ︁1 _, L_ ˆ︁2 _,_ ˆ︁Λ1 _/_ 3 _,_ ˆ︁Λ2 _/_ 3 _,_ Υˆ︁ and _L_ ˆ︁1<sup>1</sup><sup>_/_4</sup> to the stated tolerances (since Λ1 _/_ 3( _N_ ) _,_ Λ2 _/_ 3( _N_ ) _,_ Υ( _N_ ) _,_ (ln _N_ )<sup>1</sup><sup>_/_4</sup> _< b_ and _b ·_ 2<sup>_−P_0+2</sup> _≪_ 2<sup>_−_25</sup> ). Applying the same routine with _P∗_ = _P_ log = _O_ ((ln ln _N_ )<sup>2</sup> ) computes ln<sup>ˆ︁</sup> ( _x_ ) and _κ_ ˆ︁0 =<sup><u>1</u></sup> 2 ln 2<sup>ˆ︃</sup> in (ln _N_ )<sup>_O_(1)</sup> time and _O_ (ln _N_ ) space, with 2<sup>_−P_log</sup> _≤_ 2<sup>_−_40</sup> exp( _−_ 59 _._ 9(ln ln _N_ )<sup>2</sup> ). Similarly, every exponential argument _t_ in Definition 2.7 obeys _|t| ≤_ 6 ln _N_ for all _N > N_ alg. Put _P_ w := _P_ work( _P_ log), _m_ := _⌊t/_ ln 2<sup>ˆ︃</sup> + 1 _/_ 2 _⌋∈_ Z ( _|m| ≤_ 10 _b_ ), and _v_ ˆ := _t − m_ ln 2<sup>ˆ︃</sup> ( _|v_ ˆ _| <_ 0 _._ 35 and _|v_ ˆ _−_ ( _t − m_ ln 2) _| ≤|m| ·_ 2<sup>_−_2</sup><sup>_P_w</sup> _<_ 2<sup>_−P_w</sup> ). Truncating<sup>∑︁</sup><sup>_P_</sup> _i_ =0<sup>w</sup><sup>_v_ˆ</sup><sup>_i/i_!inprecision2</sup><sup>_P_wandscalingby2</sup><sup>_m_</sup> approximates exp( _t_ ) to relative error _≤_ 6 _·_ 2<sup>_−P_w</sup> _<_ 2<sup>_−P_log</sup><sup>_−_2</sup> in (ln _N_ )<sup>_O_(1)</sup> time and _O_ (ln _N_ ) space. In _Eq_ , approximating<sup>_~~√~~_</sup> _<u>q</u>_ by 2<sup>_−P_log</sup><sup>_−_4</sup> _⌊_ ~~√~~ 2<sup>2</sup><sup>_P_log+8</sup> _q⌋_ gives relative error _≤_ 2<sup>_−P_log</sup> on<sup><u>1</u></sup> 8 _~~√~~_ _<u>q</u>_ exp( _η_ 0Λ<sup>ˆ︁</sup> 1 _/_ 3). Binary search and multiplication compute _Q_ 0 and _eH_ 0( _p_ ) in (ln _N_ )<sup>_O_(1)</sup> time and space; checking _G_<sup>_d−J−_4</sup> _> N_ succeeds immediately when ( _d − J −_ 4) _⌊_ log2 _G⌋≥ b_ , or by direct multiplication when _d − J −_ 4 _≤ b_ . 

_Proof of_ (1) _–_ (3) _._ Since _r_ 0 = (<sup><u>3</u></sup> 2<sup>+</sup><sup>_o_(1))Υ(</sup><sup>_N_), we have (</sup><sup><u>1</u></sup> 2 _~~√~~ N_ )<sup>1</sup><sup>_/r_0</sup> = exp((<sup><u>1</u></sup> 3<sup>+</sup><sup>_o_(1))Λ2</sup><sup>_/_3(</sup><sup>_N_)).Because</sup> _Q_ 0 _>_ (<sup><u>1</u></sup> 2 _~~<u>√</u>~~ N_ )<sup>1</sup><sup>_/r_0</sup> _−_ 1 and _r_ 0 _/Q_ 0 _→_ 0, we obtain _Q_<sup>2</sup> 0<sup>_r_0</sup> _≥_<sup><u>1</u></sup> 4<sup>_N_(1</sup><sup>_−Q_</sup> 0<sup>_−_1)2</sup><sup>_r_0</sup><sup>_≥_</sup><sup><u>1</u></sup> 8<sup>_N_,proving(1).</sup> Next, 3 ln(41 _/_ 3)<sup>_<_1</sup><sup>_._159yields</sup><sup>_J_= (</sup> 3 ln(41 _/_ 3)<sup>+</sup><sup>_o_(1)) ln ln</sup><sup>_N∈_[4</sup><sup>_,_1</sup><sup>_._2 ln ln</sup><sup>_N_],so(</sup><sup>_d −J−_4) ln</sup><sup>_G_=</sup> (<sup><u>3</u></sup> 2<sup>+</sup><sup>_o_(1)) ln</sup><sup>_N>_ln</sup><sup>_N_.Byminimalityof</sup><sup>_J_,(3</sup><sup>_/_4)</sup><sup>_J−_1</sup><sup>_ℓ_ˆ︁</sup><sup>_Q>ℓ_ˆ︁</sup><sup>_B_+ 1,giving</sup><sup>_YJ−_1</sup><sup>_> eB −_2</sup><sup>_>_2</sup><sup>_B −_1</sup><sup>_>_</sup> _B_ = _YJ_ , while _Yj/Yj_ +1 _≥ B_<sup>1</sup><sup>_/_5</sup> for all 0 _≤ j ≤ J −_ 2. For _q ∈ Ij_ , we have _q > B ≥ LN_ (1 _/_ 3 _,_ 17 _._ 99), 

13 

so _Eq/q_ = _q_<sup>_−_1</sup><sup>_/_2</sup> _LN_ (1 _/_ 3 _,_ 2 + _o_ (1)) _≤ LN_ (1 _/_ 3 _, −_ 6 _._ 9), and (ln _q_ ) _/_ ln _y_ ( _j_ ) is at most (4 _/_ 3)<sup>2</sup> + _o_ (1) _≤_ <u>169</u><sup>+ 10</sup><sup>_−_3when</sup><sup>_j≤J−_2,or</sup><sup><u>4</u></sup> 3<sup>(1 + 2</sup><sup>_/_ln</sup><sup>_B_)</sup><sup>_<_</sup><sup><u>16</u></sup> 9<sup>when</sup><sup>_j_=</sup><sup>_J−_1.Theinterval(</sup><sup>_B, y_(</sup><sup>_j_)]isempty</sup> for _j ≥ J −_ 2 and equals<sup>⨆︁</sup><sup>_J_</sup> _j_<sup>_′−_</sup> =<sup>1</sup> _j_ +2<sup>_Ij′_for</sup><sup>_j≤J −_3.Anysequence</sup><sup>_pt∈Ijt_with</sup><sup>_jt_+1</sup><sup>_≥jt_+ 2satisfies</sup> _jt ≥_ 2 _t_ , _r ≤⌈J/_ 2 _⌉≤_ 0 _._ 65 ln ln _N_ , _pt/pt_ +1 _> Yjt_ +1 _/Yjt_ +2 _≥ B_<sup>1</sup><sup>_/_5</sup> (so _Ept >_ 8 _Ept_ +1), and 



<!-- Start of picture text -->
r− 1 ∞<br>∑︂ ln(2 Ept )  ≤ 1 2 (ln  Q 0) ∑︂(︂ 169 )︂ t +  o (︁Λ2 / 3( N ))︁ = 87 ln  Q 0 +  o (︁Λ2 / 3( N ))︁ ≤ 0 . 40 Λ2 / 3( N ) .<br>t =0 t =0<br><!-- End of picture text -->

Part (2) and `ParamsValid` ( _N_ ) follow directly from _µ_ = 8, _g_ = 3, and ln _Kξ_ = _o_ (Λ2 _/_ 3( _N_ )). _Proof of_ (4) _._ The grid size is bounded by ( _J −_ 1)( _L_ grid+1) _≤_ (1 _._ 2 ln ln _N_ )(6 _·_ 4 _._ 01 Υ( _N_ ) _·_ 0 _._ 34 Λ2 _/_ 3( _N_ )+ 2) _≤_ 12(ln _N_ )(ln ln _N_ ). In the algebraic case _X∗ ∈{Ma_<sup>_d_</sup> _/q, Ma_<sup>_d_</sup> _}_ with _q ∈ Ij_ and ( _a, b_ ) _∈Bq_ , we have 



<!-- Start of picture text -->
ln  X∗ = ( µ  +  δη 0 +  o (1))Λ2 / 3( N ) + (︂ 2 δ Υ( N )  − 1 X∗ = Mad/q  +  O (1) )︂ ln  q.<br><!-- End of picture text -->

Dividing by ln _y_ ( _j_ ) gives 



<!-- Start of picture text -->
ln  X∗ + 1 Υ( N ) = Υ( N )  <  0 . 95 Υ( N )<br>ln  y ( j ) ≤ (︃ 8 + 118 4 · 16 9 +  o (1) )︃ (︂ 1718 +  o (1) )︂<br><!-- End of picture text -->

and (ln _X∗_ ) _/_ ln _y_ ( _j_ ) _≥_ 2<sup>_<u>δ</u>_Υ(</sup><sup>_N_)</sup><sup>_−_2</sup><sup>_≥_</sup><sup><u>1</u></sup> 5<sup>Υ(</sup><sup>_N_).In the root algebraic subcase</sup><sup>_q∈_(</sup> 2<sup><u>1</u></sup><sup>_Q_0</sup><sup>_, Q_0],</sup><sup>_X∗_=</sup><sup>_Mad_,</sup> _Yk_ = _Y_ 2, using ln _Y_ 2 = ( 16<sup><u>3</u>+</sup><sup>_o_(1))Λ2</sup><sup>_/_3(</sup><sup>_N_) gives (ln</sup><sup>_X∗_)</sup><sup>_/_ln</sup><sup>_Y_2= (</sup> 9<sup><u>4</u>+</sup><sup>_o_(1))Υ(</sup><sup>_N_)</sup><sup>_<_0</sup><sup>_._45 Υ(</sup><sup>_N_).In the</sup> rational case _X∗_ = ( _ag_ 1 _− bg_ 0) _/q_ 0 _∈_ [<sup><u>1</u></sup> 4<sup>_Eq_0</sup><sup>_G/q_0</sup><sup>_,_2</sup><sup>_Eq_0</sup><sup>_G/q_0]with</sup><sup>_Yk_=</sup><sup>_B_,weobtain(ln</sup><sup>_X∗_)</sup><sup>_/_ln</sup><sup>_B_=</sup> (<sup>3</sup><sup>_−_</sup> 18<sup>1</sup><sup>_<u>/</u>_6</sup> + _o_ (1))Υ( _N_ ) = ( 108<sup><u>17</u>+</sup><sup>_o_(1))Υ(</sup><sup>_N_)</sup><sup>_∈_[0</sup><sup>_._15 Υ(</sup><sup>_N_)</sup><sup>_,_0</sup><sup>_._159 Υ(</sup><sup>_N_)].Henceineverycase</sup><sup>_u_0</sup><sup>_∈_</sup> [max(10 _,_ 30<sup><u>1</u>Υ(</sup><sup>_N_))</sup><sup>_,u_cap]and4</sup><sup>_u_0</sup><sup>_≤_0</sup><sup>_._96 Υ(</sup><sup>_N_),with4</sup><sup>_u_0</sup><sup>_≤_0</sup><sup>_._16 Υ(</sup><sup>_N_)and4</sup><sup>_u_0</sup><sup>_≤_0</sup><sup>_._46 Υ(</sup><sup>_N_)inthe</sup> two subcases. 

Put ∆ _∗_ := ln<sup>ˆ︁</sup> ( _Yk_ ) _− κ_ ˆ︁0 _−_ ln<sup>ˆ︁</sup> ( _X∗_ ) _/_ (4 _u_ 0). By definition of _u_ 0, we have ln<sup>ˆ︁</sup> ( _X∗_ ) _/_ (4 _u_ 0) _≤_ ln<sup>ˆ︁</sup> ( _Yk_ ) _−_ 2<sup><u>1</u>,</sup> so ∆ _∗ ≥_<sup><u>1</u></sup> 2<sup>_−κ_ˆ︁0</sup><sup>_>_0</sup><sup>_._15</sup><sup>_>_0,giving</sup><sup>_ℓ∗≥_0.Conversely,lnˆ︁(</sup><sup>_X∗_)</sup><sup>_/_(4</sup><sup>_u_0)</sup><sup>_>_(1</sup><sup>_−u_</sup> 0<sup>_−_1)(ln ˆ︁(</sup><sup>_Yk_)</sup><sup>_−_</sup><sup><u>1</u></sup> 2<sup>),</sup> which yields ∆ _∗ < u_<sup>_−_</sup> 0<sup>1</sup> lnˆ︁ ( _Yk_ ) + 0 _._ 16 _≤_ (30 _/_ Υ( _N_ ) + _o_ (1)) ln _Yk ≤_ 5 _·_ 10 _−_ 4 ln _Yk_ for _N ≥ N_ 0. Thus _ℓ∗ ≤_ 10 _u_ cap∆ _∗ ≤_ 0 _._ 01 _u_ cap ln _Q_ 0 _≤ L_ grid. Since _|_ ln _yk,ℓ∗ −_ (ln _Yk − ℓ∗/_ (10 _u_ cap)) _| ≤_ 3 _·_ 2<sup>_−P_log</sup> and _ℓ∗/_ (10 _u_ cap) _∈_ (∆ _∗ −_ (10 _u_ cap)<sup>_−_1</sup> _,_ ∆ _∗_ ] _⊆_ (0 _._ 14 _,_ 5 _·_ 10<sup>_−_4</sup> ln _Yk_ ], we deduce _y∗_ = _yk,ℓ∗ ∈_ [ _Yk_<sup>1</sup><sup>_−_10</sup><sup>_−_3</sup> _, Yk_ ] _⊆_ [ _B_<sup>0</sup><sup>_._99</sup> _, Q_ 0] and 



<!-- Start of picture text -->
4 u 0 + 24 u cap 2 −P log ≤ 2<br>4 u 0(ln  y∗ − κ 0)  − ln  X∗ ⃓⃓ ≤ 10 u cap 5 +  o (1)  ≤ 2 1 .<br><!-- End of picture text -->

Finally, _u_ 0 _≤_ 0 _._ 24 Υ( _N_ ) and 8 _u_ 0 ln _y∗ ≤_ 8 _·_ 0 _._ 24 Υ( _N_ ) _·_ 0 _._ 20 Λ2 _/_ 3( _N_ ) _<_ ln _N_ imply (8 _u_ 0 ln _y∗_ )<sup>_u_0</sup> _≤_ exp(0 _._ 24 Λ1 _/_ 3( _N_ )) _< LN_ (1 _/_ 3 _,_ 0 _._ 25). 

## **3 Siegel-Free Short-Interval Hybrid Smoothness and Lattice Geometry** 

This section builds the analytic and lattice tools that replace heuristic smoothness assumptions. We first construct Gevrey-2 logarithmic cutoffs, an explicit hybrid large sieve, and a truncated Brun sieve on short intervals (Lemmas 3.1–3.3). We then introduce the four-fold hybrid smooth weight _w_ ˜︁ _y_ 1 _,u_ 0 and prove its unconditional, Siegel-zero-free asymptotic in short arithmetic progressions (Lemma 3.5). Finally, we prove the special- _q_ lattice-box counting, skewness excision, and bad-conductor avoidance estimates needed for every descent level (Lemma 3.6). 

14 

**Lemma 3.1** (Gevrey-2 logarithmic cutoff and Mellin decay) **.** _For every real δ_ 1 _∈_ (0 _,_ 1 _/_ 2] _and η_ 1 _∈_ (0 _,_ 1 _/_ 8] _, put σ_ :=<sup><u>1</u></sup> 2<sup>_η_1</sup><sup>_δ_1</sup><sup>_>_0</sup><sup>_.Thenthereexistsmoothfunctionsψ−, ψ_+: (0</sup><sup>_, ∞_)</sup><sup>_→_[0</sup><sup>_,_1]</sup><sup>_with_</sup> _the following properties:_ 

- (1) _ψ−_ ( _u_ ) _≤_ **1** [1 _,_ 1+ _δ_ 1]( _u_ ) _≤ ψ_ +( _u_ ) _for all u >_ 0 _,_ supp( _ψ−_ ) _⊆_ [1 _,_ 1 + _δ_ 1] _,_ supp( _ψ_ +) _⊆_ [ _e_<sup>_−η_1</sup><sup>_δ_1</sup> _,_ (1 + _δ_ 1) _e_<sup>_η_1</sup><sup>_δ_1</sup> ] _⊆_ [<sup><u>1</u></sup> 2<sup>_,_2]</sup><sup>_,_</sup> ∫︁0 _∞_<sup>_|ψ_</sup> _±_<sup>_′_(</sup><sup>_u_)</sup><sup>_| du_= 2</sup><sup>_,and_</sup> 



<!-- Start of picture text -->
0  ≤ ψ +( u )  − ψ− ( u )  ≤ 1 [ e−η 1 δ 1 , eη 1 δ 1 ]( u ) +  1 [(1+ δ 1) e−η 1 δ 1 ,  (1+ δ 1) eη 1 δ 1 ]( u ) ( ∀u >  0) .<br>(2) Putting ψ ˆ︂ ± ( it ) := ∫︁0 ∞ ψ± ( u ) uit− 1  du for t ∈ R , we have | ψ  ˆ︂ ± ( it ) | ≤ 2 δ 1 for all t ∈ R , ψ± ( u ) =<br>21 π ∫︁ −∞∞ ψ ˆ︂ ± ( it ) u −it dt for all u > 0 , ∫︁ −∞∞ | ψ  ˆ︂ ± ( it ) | dt ≤ 120 + 4 ln(1 /η 1) , and for every real<br>T ≥ 2000 /σ,<br>√ σT<br>|ψ ˆ︂ ± ( it ) | dt ≤ 106  δ 1 (︁1 + √ σT )︁ exp − .<br>∫︂ |t|>T σ (︃ 10 )︃<br><!-- End of picture text -->

_Proof._ Define _h_ ( _s_ ) := _e_<sup>_−_1</sup><sup>_/s_</sup> for _s >_ 0 and _h_ ( _s_ ) := 0 for _s ≤_ 0; then _h ∈ C_<sup>_∞_</sup> (R). Fix _s >_ 0 and an integer _k ≥_ 0. The function _z ↦→ e_<sup>_−_1</sup><sup>_/z_</sup> is holomorphic on the disk _|z − s| ≤ s/_ 2. On the boundary circle _z_ = _s_ (1 + 2<sup><u>1</u></sup><sup>_eiϑ_),wehave</sup> 



<!-- Start of picture text -->
1 + 2 1 cos  ϑ 1 / 2<br>Re(1 /z ) =<br>s (5 / 4 + cos  ϑ ) ≥ (9 / 4) s > 5 1 s .<br><!-- End of picture text -->

By Cauchy’s integral formula and the inequality _x_<sup>_k_</sup> _/k_ ! _≤ e_<sup>_x_</sup> at _x_ = 5<sup><u>1</u></sup> _s_<sup>,</sup> 



<!-- Start of picture text -->
k !<br>|h ( k ) ( s ) | ≤ ( s/ 2) k e− 1 / (5 s ) =  k ! 10 k  ( e 51 s/ (5) −sk ) ≤ 10 k ( k !)2 .<br><!-- End of picture text -->

Put _ϕ_ 0( _x_ ) := _h_ (1 + _x_ ) _h_ (1 _− x_ ), which is supported on [ _−_ 1 _,_ 1]. For _|x| <_ 1, Leibniz’s rule gives 



<!-- Start of picture text -->
k k<br>k<br>|ϕ ( 0 k )( x ) | ≤ ∑︂ 10 j ( j !) 2 10 k−j (( k − j )!) 2 = 10 k k ! ∑︂ j ! ( k − j )!  ≤ 10 k ( k  + 1)( k !) 2 ≤ 20 k ( k !) 2 .<br>j =0 (︄ j )︄ j =0<br><!-- End of picture text -->

Since _I_ 0 := ∫︁ _−_ 11<sup>_ϕ_0(</sup><sup>_x_)</sup><sup>_dx≥_</sup> ∫︁ _−_ 1 _/_ 12 _/_ 2<sup>(</sup><sup>_e−_2)2</sup><sup>_dx_=</sup><sup>_e−_4,thenormalizedbump</sup><sup>_ϕ_:=</sup><sup>_I_</sup> 0<sup>_−_1</sup><sup>_ϕ_0</sup><sup>_∈C_</sup> _c_<sup>_∞_([</sup><sup>_−_1</sup><sup>_,_1])</sup> satisfies _ϕ ≥_ 0, ∫︁ _−_ 11<sup>_ϕ_(</sup><sup>_x_)</sup><sup>_dx_= 1,and</sup><sup>_∥ϕ_(</sup><sup>_k_)</sup><sup>_∥∞≤e_420</sup><sup>_k_(</sup><sup>_k_!)2forall</sup><sup>_k≥_0.</sup> Set _δ_<sup>_′_</sup> := ln(1+ _δ_ 1) _∈_ [<sup><u>2</u></sup> 3<sup>_δ_1</sup><sup>_, δ_1] (since</sup><sup>_δ_1</sup><sup>_≤_1</sup><sup>_/_2).Because</sup><sup>_η_1</sup><sup>_≤_1</sup><sup>_/_8, we have 2</sup><sup>_σ_=</sup><sup>_η_1</sup><sup>_δ_1</sup><sup>_≤_</sup> 16<sup><u>3</u></sup><sup>_δ′<_</sup> 4<sup><u>1</u></sup><sup>_δ′_.</sup> Define _ρσ_ ( _v_ ) := _σ_<sup>_−_1</sup> _ϕ_ ( _v/σ_ ) (supported on [ _−σ, σ_ ]), _I−_ := [ _σ, δ_<sup>_′_</sup> _− σ_ ], _I_ + := [ _−σ, δ_<sup>_′_</sup> + _σ_ ], _G±_ := **1** _I± ∗ ρσ ∈ Cc_<sup>_∞_(R),and</sup><sup>_ψ±_(</sup><sup>_u_) :=</sup><sup>_G±_(ln</sup><sup>_u_)for</sup><sup>_u >_0.Since</sup><sup>_ρσ≥_0and</sup> ∫︁ _−σσ_<sup>_ρσ_= 1,thefunction</sup><sup>_G−_</sup> rises monotonically from 0 to 1 on [0 _,_ 2 _σ_ ], equals 1 on [2 _σ, δ_<sup>_′_</sup> _−_ 2 _σ_ ], falls monotonically from 1 to 0 on [ _δ_<sup>_′_</sup> _−_ 2 _σ, δ_<sup>_′_</sup> ], and vanishes elsewhere. Likewise, _G_ + rises from 0 to 1 on [ _−_ 2 _σ,_ 0], equals 1 on [0 _, δ_<sup>_′_</sup> ], falls from 1 to 0 on [ _δ_<sup>_′_</sup> _, δ_<sup>_′_</sup> + 2 _σ_ ], and vanishes elsewhere. Hence ∫︁0 _∞_<sup>_|ψ_</sup> _±_<sup>_′_(</sup><sup>_u_)</sup><sup>_| du_=</sup> ∫︁R<sup>_|G_</sup> _±_<sup>_′_(</sup><sup>_v_)</sup><sup>_| dv_= 2,and</sup> the remaining assertions of (1) follow immediately (since 2 _σ ≤_ 16<sup><u>1</u></sup><sup>_<_ln 2and</sup><sup>_δ′_+ 2</sup><sup>_σ≤_</sup> 16<sup><u>9</u></sup><sup>_<_ln 2).</sup> For (2), substituting _v_ = ln _u_ yields _ψ_<sup>ˆ︂</sup> _±_ ( _it_ ) = ∫︁R<sup>_G±_(</sup><sup>_v_)</sup><sup>_eitv dv_=</sup> **1**<sup>ˆ︃</sup> _I±_ ( _t_ ) _ϕ_<sup>ˆ︁</sup> ( _σt_ ), where _F_<sup>ˆ︁</sup> ( _t_ ) := ∫︁R<sup>_F_(</sup><sup>_v_)</sup><sup>_eitv dv_.Fourierinversionholdspointwisebecause</sup><sup>_G±∈C_</sup> _c_<sup>_∞_(R).Forevery</sup><sup>_t ∈_R,</sup><sup>_|_</sup> **1**<sup>ˆ︃</sup> _I±_ ( _t_ ) _| ≤_ min( _|I±|,_ 2 _/|t|_ ) with _<u>|I±| ≤</u> δ_<sup>_′_</sup> + 2 _σ ≤_ 2 _δ_ 1, and _|ϕ_<sup>ˆ︁</sup> ( _σt_ ) _| ≤_ 1, so _|ψ_<sup>ˆ︂</sup> _±_ ( _it_ ) _| ≤_ 2 _δ_ 1. When _σ|t| ≥_ 2000 _>_ 80 _e_<sup>2</sup> , set _k_ := _⌊_ ~~√~~ _σ|t|/_ (20 _e_<sup><u>2</u></sup> ) _⌋≥_ 2. Integrating _ϕ_<sup>ˆ︁</sup> ( _σt_ ) = ∫︁ _−_ 11<sup>_ϕ_(</sup><sup>_x_)</sup><sup>_eiσtx dx_byparts</sup><sup>_k_timesgives</sup> 



<!-- Start of picture text -->
− √ σ|t|<br>|ϕ ˆ︁ ( σt ) | ≤ 2 ∥ϕ ( k ) ∥∞ ≤ 2 e 4 ≤ 2 e 4 e − 2 k ≤ 2 e 6 exp ,<br>( σ|t| ) k (︃ 20 σ|kt| 2 )︃ k (︃ 10 )︃<br><!-- End of picture text -->

using 20 _e_<sup>2</sup> _<_ 148 _<_ 400 so 2 _/_ _~~√~~_ 20 _e_<sup>2</sup> _>_ 1 _/_ 10. Split ∫︁ _−∞∞_<sup>_|_</sup> _ψ_<sup>ˆ︂</sup> _±_ ( _it_ ) _| dt_ into three ranges: 

15 



<!-- Start of picture text -->
• |t| ≤ δ 1 − 1: at most 2 δ 1 − 1 ·  2 δ 1 = 4;<br>• δ 1 − 1 < |t| ≤ 2000 /σ : at most 2 ∫︁ δ 20001 − 1 /σ 2 t dt  = 4 ln(4000 /η 1);<br>• |t| > 2000 /σ : substituting w = √ σt/ 10 ≥ √ 20 yields at most 2 ∫︁2000 ∞ /σ 4 et 6 e− √ σt/ 10  dt =<br>16 e 6 ∫︁ √ ∞ 20 w− 1 e−w dw <  16 e 6 e− √ 20 <  80.<br><!-- End of picture text -->

Summing gives ∫︁ _−∞∞_<sup>_|_</sup> _ψ_<sup>ˆ︂</sup> _±_ ( _it_ ) _| dt ≤_ 84 + 4 ln 4000 + 4 ln(1 _/η_ 1) _<_ 120 + 4 ln(1 _/η_ 1). Finally, for _T ≥_ 2000 _/σ_ , using _|ψ_<sup>ˆ︂</sup> _±_ ( _it_ ) _| ≤_ 4 _e_<sup>6</sup> _δ_ 1 _e_<sup>_−_</sup><sup>_~~√~~_</sup> _σ|t|/_ 10 and ∫︁ _T∞_<sup>_e−a_</sup> _~~√~~ t dt_ =<sup>2(1+</sup> _a_<sup>_a_</sup><sup><u>2</u></sup> _~~<u>√</u>~~ T_ <u>)</u> _e_<sup>_−a_</sup> _~~√~~ T_ with _a_ =<sup>_~~√~~_</sup> _<u>σ/</u>_ 10 yields 



<!-- Start of picture text -->
√ σT √ σT √ σT<br>|ψ ˆ︂ ± ( it ) | dt ≤ 8 e 6 δ 1  · 200 1 + exp − ≤ 106  δ 1 (︁1 + √ σT )︁ exp − .<br>∫︂ |t|>T σ (︃ 10 )︃ (︃ 10 )︃ σ (︃ 10 )︃<br><!-- End of picture text -->

**Lemma 3.2** (Explicit hybrid large sieve inequality) **.** _For all integers Q ≥_ 1 _and X ≥_ 2 _, every real T ≥_ 3 _, and all complex numbers a_ 1 _, . . . , aX , put A_ ( _χ, it_ ) :=<sup>∑︁</sup><sup>_X_</sup> _n_ =1<sup>_anχ_(</sup><sup>_n_)</sup><sup>_n−it.Then_</sup> 



<!-- Start of picture text -->
Q<br>∑︂ ∑︂ ∗ sup |A ( χ ∗ , it ) | 2 ≤ 120 ln( eX ) (︁ X +  Q 2( T + 1))︁ ∑︂ X |an| 2 .<br>r =1 χ ∗ mod  r |t|≤T n =1<br><!-- End of picture text -->

_Proof._ Set _U_ := _T_ + 1 _≥_ 4. For any _F ∈ C_<sup>1</sup> ([ _−U, U_ ]) and _t_ 0 _∈_ [ _−T, T_ ], the fundamental theorem of calculus on [ _t_ 0 _−_ 1 _, t_ 0] _⊆_ [ _−U, U_ ] gives 



<!-- Start of picture text -->
d<br>|F ( t 0) | 2 = (︁( t − t 0 + 1) |F ( t ) | 2)︁ dt ≤ (︁ |F ( t ) | 2 + 2 |F ( t ) | |F ′ ( t ) | )︁ dt.<br>∫︂ t 0 t− 0 1 dt ∫︂ t 0 t− 0 1<br><!-- End of picture text -->

Applying 2 _|F | |F_<sup>_′_</sup> _| ≤ λ_ opt _|F |_<sup>2</sup> + _λ_<sup>_−_</sup> opt<sup>1</sup><sup>_|F ′|_2with</sup><sup>_λ_opt:= ln(</sup><sup>_eX_)</sup><sup>_≥_1yieldstheSobolevinequality</sup> 



<!-- Start of picture text -->
sup |F ( t 0) | 2 ≤ 2 ln( eX ) |F ( t ) | 2 dt  + (︁ln( eX ) |F ′ ( t ) | 2 dt. (3.1)<br>|t 0 |≤T ∫︂ −UU )︁ − 1 ∫︂ − U U<br><!-- End of picture text -->

Next, for any complex sequence ( _cn_ )<sup>_X_</sup> _n_ =1<sup>,set</sup><sup>_KU_(</sup><sup>_ξ_) :=</sup><sup>_U_</sup><sup>**1**</sup> [ _−_ 1 _/_ (2 _U_ ) _,_ 1 _/_ (2 _U_ )]<sup>(</sup><sup>_ξ_).ItsFouriertrans-</sup> sin( _t/_ <u>(2</u> _U_ <u>))</u> sin(1 _<u>/</u>_ 2) <u>9 4</u> form _K_<sup>ˆ︃</sup> _U_ ( _t_ ) = _t/_ (2 _U_ ) obeys _|K_<sup>ˆ︃</sup> _U_ ( _t_ ) _| ≥_ 1 _/_ 2 _>_ 10<sup>,so</sup><sup>_|_</sup> _K_<sup>ˆ︃</sup> _U_ ( _t_ ) _|_<sup>2</sup> _≥_ 5<sup>for</sup><sup>_|t|≤U_.</sup> Since _K_ ˆ︃ _U_ ( _t_ )<sup>∑︁</sup><sup>_X_</sup> _n_ =1<sup>_cne−it_ln</sup><sup>_n_istheFouriertransformof</sup><sup>_ξ↦→_∑︁</sup> _n_<sup>_X_</sup> =1<sup>_cnKU_(</sup><sup>_ξ −_ln</sup><sup>_n_),Plancherel’sidentity</sup> and the substitution _x_ = _e_<sup>_ξ−_1</sup><sup>_/_(2</sup><sup>_U_)</sup> give 



<!-- Start of picture text -->
2 2<br>X<br>2  dx<br>∫︂ −UU ∑︂ cnn −it dt ≤ 5 4 ·  2 πU 2 ∫︂ −∞∞ ∑︂ cn dξ = 5 2 π U 2 ∫︂ e − X 1 /U ∑︂ cn x .<br>n =1 |  ln  n−ξ|≤ 1 / (2 U ) x≤n≤xe 1 /U<br><!-- End of picture text -->

For each _x ∈_ [ _e_<sup>_−_1</sup><sup>_/U_</sup> _, X_ ], the set _{n ∈_ N : _x ≤ n ≤ xe_<sup>1</sup><sup>_/U_</sup> _}_ is an interval of _L ≤ x_ ( _e_<sup>1</sup><sup>_/U_</sup> _−_ 1) + 1 consecutive integers. Because _U ≥_ 4, we have _e_<sup>1</sup><sup>_/U_</sup> _−_ 1 _≤_ 2 _/U_ , so _L −_ 1 + _Q_<sup>2</sup> _≤_<sup><u>2</u></sup> _U_<sup>_<u>x</u>_+</sup><sup>_Q_2.Setting</sup> _cn_ := _anχ_<sup>_∗_</sup> ( _n_ ), applying Proposition 2.6(4) with _φ_ ( _<u>rr</u>_ )<sup>_≥_1,andinterchangingsummationand</sup> integration yield 



<!-- Start of picture text -->
Q X<br>r ∑︂=1 χ ∗ ∑︂mod ∗ r ∫︂ −UU |A ( χ ∗ , it ) | 2 dt ≤ 5 2 π U 2 n ∑︂=1 |an| 2 ∫︂ nen − 1 /U (︃ 2 Ux +  Q 2 )︃ dxx .<br><!-- End of picture text -->

Each _n ∈{_ 1 _, . . . , X}_ satisfies ∫︁ _nen_<sup>_−_1</sup><sup>_/U_</sup> _U_<sup><u>2</u></sup><sup>_dx_=</sup><sup><u>2</u></sup> _U_<sup>_<u>n</u>_(1</sup><sup>_−e−_1</sup><sup>_/U_)</sup><sup>_≤_</sup><sup><u>2</u></sup> _U_<sup>_<u>X</u>_</sup><sup><u>2</u>and</sup> ∫︁ _nen_<sup>_−_1</sup><sup>_/UQ_2</sup><sup>_<u>dx</u>_</sup> _x_<sup>=</sup><sup>_<u>Q</u>_</sup> _U_<sup>2.Since</sup> <u>52</u> _<u>π</u>_<sup>_<_8,the</sup><sup>_L_2-integralsumisatmost16(</sup><sup>_X_+</sup><sup>_Q_2</sup><sup>_U_) ∑︁</sup> _n_<sup>_X_</sup> =1<sup>_|an|_2.Applyingthesameboundto</sup> _A_<sup>_′_</sup> ( _χ_<sup>_∗_</sup> _, it_ ) =<sup>∑︁</sup><sup>_X_</sup> _n_ =1<sup>(</sup><sup>_−i_ln</sup><sup>_n_)</sup><sup>_anχ∗_(</sup><sup>_n_)</sup><sup>_n−it_(using(ln</sup><sup>_n_)2</sup><sup>_≤_(ln(</sup><sup>_eX_))2)andinsertingbothestimates</sup> into (3.1) gives the constant 2 _·_ 16 + 16 = 48 _<_ 120. 

16 

**Lemma 3.3** (Truncated Brun sieve on short intervals) **.** _Let z ≥_ 16 _be real, let ℓ_ 0 _∈_ N _satisfy ℓ_ 0 _≥_ 8 ln ln _z, and let m_<sup>_′_</sup> _∈_ N _. For every real interval J_ 0 = [ _α, β_ 0] _or_ ( _α, β_ 0] _with_ 0 _≤ α ≤ β_ 0 _, put_ len( _J_ 0) := _β_ 0 _− α. Then:_ 

(1) Coprime count. 



<!-- Start of picture text -->
# {n ∈ J 0  ∩ Z : gcd( n, m ′ ) = 1 }− φ ( m′ ) +2 e −ℓ 0 len( J 0)+2 z 2 ℓ 0 + ω ( m ′ ) .<br>m ′ len( J 0) ⃓ ⃓ ≤ (︃ 2 ω ( zm′ ) )︃<br>Character twist. For every primitive Dirichlet character χ ∗ of conductor r >  1 dividing m ′ ,<br>∑︂ χ ∗ ( n ) ⃓ ⃓⃓⃓ ≤ (︃ ω ( zm′ ) +  e −ℓ 0 )︃ len( J 0) +  z 2 ℓ 0 √ r ln  r  +  z 2 ℓ 0 +  ω ( m ′ ) .<br>n∈J 0 ∩ Z<br>gcd( n,m ′ )=1<br><!-- End of picture text -->

(2) Character twist. _For every primitive Dirichlet character χ_<sup>_∗_</sup> _of conductor r >_ 1 _dividing m_<sup>_′_</sup> _,_ 

_Proof._ If _m_<sup>_′_</sup> = 1, then _|_ #( _J_ 0 _∩_ Z) _−_ len( _J_ 0) _| ≤_ 1 _<_ 2 _z_<sup>2</sup><sup>_ℓ_0</sup> proves (1), and (2) is vacuous. Assume _m_<sup>_′_</sup> _≥_ 2, and factor the squarefree kernel of _m_<sup>_′_</sup> as _qzq>z_ , where _qz_ :=<sup>∏︁</sup> _p|m_<sup>_′_</sup> _, p≤z_<sup>_p_and</sup><sup>_q>z_:=∏︁</sup> _p|m_<sup>_′_</sup> _, p>z_<sup>_p_.</sup> Deleting all _n ∈ J_ 0 _∩_ Z with gcd( _n, q>z_ ) _>_ 1 removes at most<sup>∑︁</sup> _p|q>z_<sup>(len(</sup><sup>_J_0)</sup><sup>_/p_+1)</sup><sup>_≤ω_</sup><sup><u>(</u></sup><sup>_m_</sup> _z_<sup>_′_</sup><sup><u>)</u></sup> len( _J_ 0)+ _ω_ ( _m_<sup>_′_</sup> ) integers (this removes _n_ = 0 whenever _q>z >_ 1, whereas if _qz >_ 1 then gcd(0 _, qz_ ) = _qz >_ 1 and _χ_<sup>_∗_</sup> (0) = 0). For every _k ≥_ 1, the alternating binomial identities<sup>∑︁2</sup> _j_ =0<sup>_ℓ_0</sup><sup>_−_1(</sup><sup>_−_1)</sup><sup>_j_(︁</sup><sup>_k_</sup> _j_ )︁ = _−_ (︁2 _kℓ_ 0 _−−_ 11)︁ _≤_ 0 and ∑︁2 _j_ =0 _ℓ_ 0<sup>(</sup><sup>_−_1)</sup><sup>_j_(︁</sup><sup>_k_</sup> _j_ )︁ = (︁ _k_ 2 _−ℓ_ 01)︁ _≥_ 0 imply that for all _n ∈_ Z, 



<!-- Start of picture text -->
1 gcd( n,qz )=1  − ∑︂ µ ( e ) ⃓ ⃓⃓⃓ ≤ ∑︂ 1 .<br>e| gcd( n,qz ) e| gcd( n,qz )<br>ω ( e ) ≤ 2 ℓ 0 − 1 ω ( e )=2 ℓ 0<br><!-- End of picture text -->

Every squarefree _e | qz_ with _ω_ ( _e_ ) _≤_ 2 _ℓ_ 0 obeys _e ≤ z_<sup>2</sup><sup>_ℓ_0</sup> , so there are at most _z_<sup>2</sup><sup>_ℓ_0</sup> such divisors. Using<sup>∑︁</sup> _p≤z_<sup>_p−_1</sup><sup>_≤_2 ln ln</sup><sup>_z_+ 1</sup><sup>_≤_3 ln ln</sup><sup>_z_(for</sup><sup>_z≥_16),</sup><sup>_m_!</sup><sup>_≥_(</sup><sup>_m/e_)</sup><sup>_m_,and</sup><sup>_ℓ_0</sup><sup>_≥_8 ln ln</sup><sup>_z_(giving</sup> 163 _<u>e</u>_<sup>_<_0</sup><sup>_._51</sup><sup>_< e−_0</sup><sup>_._67),every</sup><sup>_m ≥_2</sup><sup>_ℓ_0obeys</sup> 



<!-- Start of picture text -->
1<br>∑︂ ≤ < e − 0 . 67 m .<br>e ≤ (3 ln ln m !  z ) m (︃ 163 e )︃ m<br>e|qz<br>ω ( e )= m<br><!-- End of picture text -->

Thus the _m_ = 2 _ℓ_ 0 sum is _< e_<sup>_−_1</sup><sup>_._34</sup><sup>_ℓ_0</sup> _< e_<sup>_−ℓ_0</sup> , and summing over all _m ≥_ 2 _ℓ_ 0 gives _<_<sup>_<u>e</u>_</sup> 1<sup>_−_</sup> _−_<sup>1</sup> 0<sup>_._34</sup> _._ 51<sup>_ℓ_0</sup><sup>_< e−ℓ_0.</sup> For (1), summing over _n ∈ J_ 0 _∩_ Z with _|_ # _{n ∈ J_ 0 _∩_ Z : _e | n} −_ len( _J_ 0) _/e| ≤_ 1 approximates the count of gcd( _n, qz_ ) = 1 by len( _J_ 0)<sup>∑︁</sup> _e|qz, ω_ ( _e_ ) _≤_ 2 _ℓ_ 0 _−_ 1<sup>_µ_(</sup><sup>_e_)</sup><sup>_/e_witherroratmost</sup><sup>_e−ℓ_0 len(</sup><sup>_J_0) + 2</sup><sup>_z_2</sup><sup>_ℓ_0.</sup> Completing the sum to _φ_ ( _qz_ ) _/qz_ adds _< e_<sup>_−ℓ_0</sup> len( _J_ 0), while _|φ_ ( _qz_ ) _/qz − φ_ ( _m_<sup>_′_</sup> ) _/m_<sup>_′_</sup> _|_ = ( _φ_ ( _qz_ ) _/qz_ )(1 _−_ ∏︁ _p|q>z_<sup>(1</sup><sup>_−p−_1))</sup><sup>_≤ω_(</sup><sup>_m′_)</sup><sup>_/z_.Addingthe</sup><sup>_q>z_-removalerrorproves(1).</sup> 

For (2), put _qz_<sup>_′_:=∏︁</sup> _p|qz, p_ ∤ _r_<sup>_p_.Since</sup><sup>_χ∗_(</sup><sup>_n_)=0whenevergcd(</sup><sup>_n, r_)</sup><sup>_>_1(including</sup><sup>_n_=0),the</sup> sieve applies with _qz_<sup>_′_inplaceof</sup><sup>_qz_.Foreach</sup><sup>_e | q_</sup> _z_<sup>_′_with</sup><sup>_ω_(</sup><sup>_e_)</sup><sup>_≤_2</sup><sup>_ℓ_0</sup><sup>_−_1,wehave</sup><sup>_|χ∗_(</sup><sup>_e_)</sup><sup>_|_= 1,and</sup> Proposition 2.6(2) bounds the sum of _χ_<sup>_∗_</sup> over ( _e_<sup>_−_1</sup> _J_ 0) _∩_ Z by<sup>_~~√~~_</sup> _<u>r</u>_ ln _r_ . Summing over _e_ bounds the twisted sum over gcd( _n, qz_ ) = 1 by _z_<sup>2</sup><sup>_ℓ_0</sup><sup>_~~√~~_</sup> _<u>r</u>_ ln _r_ + _e_<sup>_−ℓ_0</sup> len( _J_ 0) + _z_<sup>2</sup><sup>_ℓ_0</sup> ; adding the _q>z_ -removal term yields (2). 

We now introduce our four-fold hybrid smooth weight. Because it contains one unrestricted dyadic integer _m_ 1 alongside 4 _u_ 0 _−_ 1 dyadic primes, small common factors _g_ 0 = gcd( _z_ 0 _, m_ AP) are forced into _m_ 1, cancelling local Euler factors and eliminating all Siegel-zero obstructions. 

17 

**Definition 3.4** (Single-integer hybrid smooth weight) **.** For integers _y_ 1 _≥_ 2<sup>100</sup> and _u_ 0 _≥_ 10, set _I_ ( _y_ 1) := (<sup><u>1</u></sup> 2<sup>_y_1</sup><sup>_, y_1]</sup><sup>_∩_Zand</sup><sup>_P_(</sup><sup>_y_1):=</sup><sup>_{p_prime:</sup> <u>12</u><sup>_y_1</sup><sup>_<p≤y_1</sup><sup>_}_.</sup> Define arithmetic functions _c_ 0 _, c_ 1 _, wy_ 1 _,u_ 0 : N _→_ Z _≥_ 0 by 



<!-- Start of picture text -->
c 0( m ) := #{︁( m 1 , p 1 , . . . , pu 0 − 1)  ∈I ( y 1)  × P ( y 1) u 0 − 1 :  m 1 p 1  · · · pu 0 − 1 =  m }︁ ,<br>c 1( m ) := #{︁( p 1 , . . . , pu 0)  ∈P ( y 1) u 0 :  p 1  · · · pu 0 =  m }︁ ,<br>wy 1 ,u 0( n ) := ( c 0  ∗ c 1  ∗ c 1  ∗ c 1)( n )<br>= #{︁( m 1 , p 1 , . . . , p 4 u 0 − 1)  ∈I ( y 1)  × P ( y 1)4 u 0 − 1 :  m 1 p 1  · · · p 4 u 0 − 1 =  n }︁ .<br>Set w ˜︁ y 1 ,u 0( n ) :=  wy 1 ,u 0( n ) / (4 u 0)! for n ∈ N, and extend to Z by w ˜︁ y 1 ,u 0( n ) := 0 for n ≤ 0.<br><!-- End of picture text -->

**Lemma 3.5** (Computability and Siegel-free short-interval AP asymptotic for _w_ ˜︁ _y_ 1 _,u_ 0) **.** _Call a pair_ ( _y_ 1 _, u_ 0) _∈_ N<sup>2</sup> admissible _if y_ 1 _∈_ [ _B_<sup>0</sup><sup>_._99</sup> _, Q_ 0] _, u_ 0 _∈_ [max(10 _,_ 30<sup><u>1</u>Υ(</sup><sup>_N_))</sup><sup>_,u_cap]</sup><sup>_,_4</sup><sup>_u_0</sup><sup>_≤_0</sup><sup>_._96 Υ(</sup><sup>_N_)</sup><sup>_,and_</sup> (8 _u_ 0 ln _y_ 1)<sup>_u_0</sup> _≤ LN_ (1 _/_ 3 _,_ 0 _._ 25) _. Let N ≥ N_ 0 ( _enlarging the effective threshold N_ 0 _as needed_ ) _, let_ ( _y_ 1 _, u_ 0) _be admissible, and put x_ 1 := _y_ 1<sup>_u_0</sup><sup>_,Q_AP(</sup><sup>_y_1</sup><sup>_, u_0):=</sup><sup>_⌊x_1</sup> 1<sup>_/_2</sup> _y_ 1<sup>_−_1</sup><sup>_/_16</sup> _⌋, ZP_ ( _y_ 1) :=<sup>∑︁</sup> _p∈P_ ( _y_ 1)<sup>_p−_1</sup><sup>_,_</sup> _Py_ 1( _χ, it_ ) :=<sup>∑︁</sup> _p∈P_ ( _y_ 1)<sup>_χ_(</sup><sup>_p_)</sup><sup>_p−it,andC_1(</sup><sup>_χ, it_) :=</sup><sup>_Py_</sup> 1<sup>(</sup><sup>_χ, it_)</sup><sup>_u_0</sup><sup>_._</sup> 

- (1) Support, range, and polynomial-time evaluation. _Every n ∈_ N _with w_ ˜︁ _y_ 1 _,u_ 0( _n_ ) _>_ 0 _is y_ 1 _-smooth, lies in_ (( _y_ 1 _/_ 2)<sup>4</sup><sup>_u_0</sup> _, y_ 1<sup>4</sup><sup>_u_0</sup> ] _, and satisfies w_ ˜︁ _y_ 1 _,u_ 0( _n_ ) _∈_ (0 _,_ 1] _∩_ Q _with denominator dividing_ (4 _u_ 0)! _. If moreover vq_ ( _n_ ) _≤_ 1 _for every q ∈P_ ( _y_ 1) _, then w_ ˜︁ _y_ 1 _,u_ 0( _n_ ) _∈{_ 4 _u_<sup><u>1</u></sup> 0<sup>_,_1</sup><sup>_}.Giventhecomplete_</sup> _prime factorization of n ∈_ [1 _, N_ ] _, the exact reduced fraction w_ ˜︁ _y_ 1 _,u_ 0( _n_ ) _is deterministically computable in_ (ln _N_ )<sup>_O_(1)</sup> _bit operations and_ (ln _N_ )<sup>_O_(1)</sup> _space_ ( _and this holds for all y_ 1 _≥_ 2<sup>100</sup> _and_ 10 _≤ u_ 0 _≤ u_ cap) _._ 

- (2) Exceptional conductor sets. _Define_ 



<!-- Start of picture text -->
X heavy( y 1) := {︂ primitive χ ∗ of conductor r ∈ [2 , y 1 3 / 5 ] :<br>sup |Py 1( χ ∗ , it ) | >  (ln  N ) − 20 |P ( y 1) | }︂ ,<br>|t|≤T Mel<br>F bad( y 1 , u 0) := {︂ r ∈ Z  ∩ (︁ y 13 / 5 , Q AP( y 1 , u 0)]︁ :  ∃ primitive χ∗ mod  r, ∃t ∈ [ −T Mel , T Mel] ,<br>.<br>|C 1( χ ∗ , it ) | > θ ls  |P ( y 1) | u 0 }︂<br><!-- End of picture text -->

_Then |X_ heavy( _y_ 1) _| ≤_ (ln _N_ )<sup>83</sup> _and |F_ bad( _y_ 1 _, u_ 0) _| ≤ LN_ (1 _/_ 3 _,_ 1 _._ 46) _._ 

- (3) Universal main-term density and comparability. _For every real X_ 0 _>_ 0 _with |_ 4 _u_ 0(ln _y_ 1 _− κ_ 0) _−_ ln _X_ 0 _| ≤_ 2 _and every H ∈_ (0 _,_<sup><u>1</u></sup> 4<sup>_X_0]</sup><sup>_,writingP_:=</sup><sup>_p_1</sup><sup>_· · · p_4</sup><sup>_u_0</sup><sup>_−_1</sup><sup>_,define_</sup> 



<!-- Start of picture text -->
1 1 X 0 /y 1 ≤P ≤ 2 X 0 /y 1<br>ν ( X 0;  y 1 , u 0) := ∑︂ ,<br>(4 u 0)! P<br>p ∈P ( y 1) 4 u 0 − 1<br>1 max(︁0 , min( X 0 +  H, y 1 P )  − max( X 0 , 12 y 1 P ) )<br>ν ¯( X 0 , H ;  y 1 , u 0) := ∑︂ .<br>(4 u 0)!  H P<br>p ∈P ( y 1) 4 u 0 − 1<br><!-- End of picture text -->

_Then_ 



<!-- Start of picture text -->
1 ZP ( y 1) 4 u 0 − 1 3 ZP ( y 1) 4 u 0 − 1<br>≤ ν ( X 0;  y 1 , u 0)  ≤ ,<br>10 √ u 0 (4 u 0)! √ u 0 (4 u 0)!<br>ν ( X 0;  y 1 , u 0)  ≥ 1<br>2 (5 u 0 ln  y 1) − 4 u 0 ≥ LN (1 / 3 , − 0 . 97) .<br><!-- End of picture text -->

18 

_For every X_ 0<sup>_′>_0</sup><sup>_with|X_</sup> 0<sup>_′−X_0</sup><sup>_| ≤e−_29(ln ln</sup><sup>_N_)2</sup><sup>_X_0</sup><sup>_andeveryH′∈_(0</sup><sup>_, X_0</sup><sup>_e−_29(ln ln</sup><sup>_N_)2]</sup><sup>_,_</sup> 



<!-- Start of picture text -->
max(︂⃓⃓ ν ( X 0 ′ ;  y 1 , u 0)  − ν ( X 0;  y 1 , u 0)⃓⃓ ,<br>ν ¯( X 0 ′ , H ′ ;  y 1 , u 0)  − ν ( X 0;  y 1 , u 0) )︂ ≤ e − 28(ln ln  N )2 ν ( X 0;  y 1 , u 0) .<br><!-- End of picture text -->

_Moreover, for any fixed Yk ∈_ [ _B, Q_ 0] (2 _≤ k ≤ J_ ) _and any two scales X∗, X∗_<sup>_′∈_[</sup><sup>_B_40</sup><sup>_, N_]</sup><sup>_in_</sup> _the range of Lemma 2.8_ (4) _obeying |_ ln _X∗_<sup>_′−_ln</sup><sup>_X∗|≤_Υ(</sup><sup>_N_)</sup><sup>_,theirtunedparametersfrom_</sup> _Definition 2.7_ (3) _satisfy ν_ ( _X∗_<sup>_′_;</sup><sup>_y_</sup> _∗_<sup>_′, u′_</sup> 0<sup>)</sup><sup>_/ν_(</sup><sup>_X∗_;</sup><sup>_y∗, u_0)</sup><sup>_≤_(ln</sup><sup>_N_)5</sup><sup>_._</sup> (4) Short-interval AP asymptotic and unconditional upper bound. _Let z_ 0 _, R, m_ AP _∈_ N _satisfy ω_ ( _m_ AP) _≤_ 2 ln _N , g_ AP := gcd( _z_ 0 _, m_ AP) _≤ y_ 1<sup>3</sup><sup>_/_10</sup> _, and |_ 4 _u_ 0(ln _y_ 1 _− κ_ 0) _−_ ln _z_ 0 _| ≤_ 2 _. Put H_ := 2 _m_ AP _R and X_ 0 := _z_ 0 _− m_ AP _R._ 

- (a) _If m_ AP _≤ Q_ AP( _y_ 1 _, u_ 0) _, m_ AP _has no divisor in F_ bad( _y_ 1 _, u_ 0) ( _with no restriction on divisors ≤ y_ 1<sup>3</sup><sup>_/_5</sup> ) _, and X_ 0 _LN_ (1 _/_ 3 _, −_ 1 _/_ 5) _≤ H ≤ X_ 0 _e_<sup>_−_29(ln ln</sup><sup>_N_)2</sup> _, then_ 



<!-- Start of picture text -->
R<br>1<br>2 R  + 1 ∑︂ w ˜︁ y 1 ,u 0( z 0 +  m AP t )  − ν ( z 0;  y 1 , u 0) ⃓ ⃓⃓⃓ ≤ e − 27(ln ln  N )2 ν ( z 0;  y 1 , u 0) .<br>t = −R<br><!-- End of picture text -->



<!-- Start of picture text -->
(b) For every m AP ∈ N ( even if divisible by an element of F bad( y 1 , u 0)) , every u ′ ∈<br>{ 1 , . . . ,  2 u 0 } with ( y 1 / 2) u′ +1 ≥ 6 m AP( z 0 /H ) , and every H ∈ (0 , 2 1 z 0] ,<br>R<br>1<br>2 R  + 1 ∑︂ w ˜︁ y 1 ,u 0( z 0 +  m AP t )  ≤ 20 √ u 0 ( u ′ + 1)(︁3( u′  + 1) ln  y 1)︁ u ′ ν ( z 0;  y 1 , u 0) .<br>t = −R<br><!-- End of picture text -->

_Proof. Proof of_ (1) _._ If _P_<sup>+</sup> ( _n_ ) _> y_ 1, then _wy_ 1 _,u_ 0( _n_ ) = 0. Otherwise write _n_ = _M_ sm ∏︁ _q∈P_ ( _y_ 1)<sup>_qeq_</sup> with _P_<sup>+</sup> ( _M_ sm) _≤ y_ 1 _/_ 2, and set _E_ :=<sup>∑︁</sup> _q∈P_ ( _y_ 1)<sup>_eq_.Inanyrepresentation</sup><sup>_n_=</sup><sup>_m_1</sup><sup>_p_1</sup><sup>_· · · p_4</sup><sup>_u_</sup> 0<sup>_−_1with</sup> _m_ 1 _∈I_ ( _y_ 1) and _pi ∈P_ ( _y_ 1), we have ( _y_ 1 _/_ 2)<sup>4</sup><sup>_u_0</sup> _< n ≤ y_ 1<sup>4</sup><sup>_u_0</sup> and _M_ sm _| m_ 1. If some _q ∈P_ ( _y_ 1) divides _m_ 1, then 1 _≤ m_ 1 _/q <_ 2 forces _m_ 1 = _q_ and _M_ sm = 1. Therefore: 

• if _M_ sm = 1, then _m_ 1 _> y_ 1 _/_ 2 _>_ 1 forces _m_ 1 _∈P_ ( _y_ 1), so _w_ ˜︁ _y_ 1 _,u_ 0( _n_ ) = **1** _E_ =4 _u_ 0 _/_<sup>∏︁</sup> _q∈P_ ( _y_ 1)<sup>(</sup><sup>_eq_!);</sup> • if _M_ sm _>_ 1, then _m_ 1 = _M_ sm uniquely, so _w_ ˜︁ _y_ 1 _,u_ 0( _n_ ) = **1** _M_ sm _∈I_ ( _y_ 1) **1** _E_ =4 _u_ 0 _−_ 1 _/_ (4 _u_ 0 ∏︁ _q∈P_ ( _y_ 1)<sup>(</sup><sup>_eq_!)).</sup> In both cases, _w_ ˜︁ _y_ 1 _,u_ 0( _n_ ) _∈_ [0 _,_ 1] _∩_ Q has denominator dividing (4 _u_ 0)!, equals 1 or 4 _u_ <u>10</u><sup>whenpositive</sup> with all _eq ≤_ 1, and is computable from the prime factorization of _n_ in deterministic (ln _N_ )<sup>_O_(1)</sup> time and space. 

_Proof of_ (2) _._ Since _y_ 1 _≥ B_<sup>0</sup><sup>_._99</sup> _≥ LN_ (1 _/_ 3 _,_ 17 _._ 8), Proposition 2.6(1) gives _|P_ ( _y_ 1) _|_ = (<sup><u>1</u></sup> 2<sup>+</sup> _O_ ((ln _y_ 1)<sup>_−_1</sup> )) ln<sup>_<u>y</u>_</sup> _y_<sup><u>1</u></sup> 1<sup>_≥_</sup> 2 _._ 1 ln _<u>y</u>_ <u>1</u> _y_ 1<sup>.</sup> Write _Py_ 1( _χ_<sup>_∗_</sup> _, it_ )<sup>2</sup> =<sup>∑︁</sup> _n_<sup>_y_</sup> 1<sup>2</sup> =1<sup>_bnχ∗_(</sup><sup>_n_)</sup><sup>_n−it_with</sup><sup>_bn∈{_0</sup><sup>_,_1</sup><sup>_,_2</sup><sup>_}_and</sup> 1 ∑︁ _yn_<sup>2</sup> =1<sup>_b_</sup> _n_<sup>2</sup><sup>_≤_2</sup><sup>_|P_(</sup><sup>_y_1)</sup><sup>_|_2.Since</sup><sup>_y_</sup> 1<sup>4</sup><sup>_/_5</sup> _≥ LN_ (1 _/_ 3 _,_ 14 _._ 2) _≥ T_ Mel + 1, we have _y_ 1<sup>6</sup><sup>_/_5</sup> ( _T_ Mel + 1) _≤ y_ 1<sup>2.Applying</sup> Lemma 3.2 with _Q_ = _⌊y_ 1<sup>3</sup><sup>_/_5</sup> _⌋_ , _X_ = _y_ 1<sup>2,and</sup><sup>_T_=</sup><sup>_T_Melyields</sup> ∑︂ ∑︂ _∗_ sup _|Py_ 1( _χ_<sup>_∗_</sup> _, it_ ) _|_<sup>4</sup> _≤_ 120 ln( _ey_ 1<sup>2) (2</sup><sup>_y_</sup> 1<sup>2)</sup><sup>_·_2</sup><sup>_|P_(</sup><sup>_y_1)</sup><sup>_|_2</sup><sup>_≤_6000(ln</sup><sup>_y_1)3</sup><sup>_|P_(</sup><sup>_y_1)</sup><sup>_|_4</sup><sup>_._</sup> _r≤y_ 1<sup>3</sup><sup>_/_5</sup> _χ_<sup>_∗_</sup> mod _r |t|≤T_ Mel 

Since ln _y_ 1 _≤_ ln _Q_ 0 _≤_ 0 _._ 35 Λ2 _/_ 3( _N_ ), we have 6000(ln _y_ 1)<sup>3</sup> _≤_ (ln _N_ )<sup>3</sup> , so Chebyshev’s inequality gives _|X_ heavy( _y_ 1) _| ≤_ (ln _N_ )<sup>83</sup> . 

Likewise, _c_ 1( _m_ ) _≤ u_ 0! gives<sup>∑︁</sup><sup>_x_</sup> _m_<sup>1</sup> =1<sup>_c_1(</sup><sup>_m_)2</sup><sup>_≤u_0!</sup><sup>_|P_(</sup><sup>_y_1)</sup><sup>_|u_0,and</sup><sup>_y_</sup> 1<sup>1</sup><sup>_/_8</sup> _≥ LN_ (1 _/_ 3 _,_ 2 _._ 2) _≥ T_ Mel + 1 gives _Q_<sup>2</sup> AP<sup>(</sup><sup>_T_Mel + 1)</sup><sup>_≤x_1.Lemma3.2yields</sup> 

∑︂ ∑︂ _∗_ sup _|C_ 1( _χ_<sup>_∗_</sup> _, it_ ) _|_<sup>2</sup> _≤_ 240 ln( _ex_ 1) _x_ 1 _u_ 0! _|P_ ( _y_ 1) _|_<sup>_u_0</sup> _≤_ 240(ln _N_ )(3 _u_ 0 ln _y_ 1)<sup>_u_0</sup> _|P_ ( _y_ 1) _|_<sup>2</sup><sup>_u_0</sup> _. r≤Q_ AP _χ_<sup>_∗_</sup> mod _r |t|≤T_ Mel 

19 

Because (3 _u_ 0 ln _y_ 1)<sup>_u_0</sup> _≤ LN_ (1 _/_ 3 _,_ 0 _._ 25) and _θ_ ls<sup>_−_2</sup> = _LN_ (1 _/_ 3 _,_ 1 _._ 20), Chebyshev’s inequality gives _|F_ bad( _y_ 1 _, u_ 0) _| ≤_ 240(ln _N_ ) _LN_ (1 _/_ 3 _,_ 1 _._ 45) _≤ LN_ (1 _/_ 3 _,_ 1 _._ 46). _Proof of_ (3) _: local limit bounds._ Put _m_ := 4 _u_ 0 _−_ 1 _∈_ [ 15<sup><u>2</u>Υ(</sup><sup>_N_)</sup><sup>_−_1</sup><sup>_,_0</sup><sup>_._96 Υ(</sup><sup>_N_)].Draw</sup><sup>_p_1</sup><sup>_, . . . , pm_</sup> independently from _P_ ( _y_ 1) under the probability law Q( _p_ ) := ( _ZP_ ( _y_ 1) _p_ )<sup>_−_1</sup> , so that _ν_ ( _X_ 0; _y_ 1 _, u_ 0) = _ZP_ <u>(</u> _<u>y</u>_ <u>1)</u><sup>_m_</sup> Q[ _X_ 0 _/y_ 1 _≤ P ≤_ 2 _X_ 0 _/y_ 1]. By the prime number theorem (Proposition 2.6(1)) and Abel (4 _u_ 0)! summation, 



<!-- Start of picture text -->
1 1<br>ZP ( y 1) = ln ln 2  y 1 (︂1+ O (︁(ln  y 1) − 1)︁ )︂ ∈ [︃ 2 ln  y 1 , ln  y 1 ]︃ , µ 1 := EQ[ln  p 1] = ln  y 1 −κ 0 + O (︁(ln  y 1) − 1)︁ ,<br>σ 1 2 := VarQ(ln  p 1) = (ln 2 12 )2 (︂1 +  O (︁(ln  y 1) − 1)︁ )︂ , ϕ 1( t ) := EQ[︁ eit (ln  p 1 −µ 1)]︁ = sin κ (0 κt 0 t ) +  O (︃ 1 +ln  y| 1 t| )︃<br>for all t ∈ R. Put S := ∑︁ m i =1 ln  pi and x∗ := ln( X 0 /y 1) + κ 0; then |x∗ − mµ 1 | ≤ 2 . 5 (since<br>m/  ln  y 1 → 0) and {X 0 /y 1 ≤ P ≤ 2 X 0 /y 1 } = {|S − x∗| ≤ κ 0 } . The tent function h− ( x ) :=<br>max(0 ,  1  − 3 |x| ) ≤ 1 [ −κ 0 ,κ 0]( x ) (since 3 1 < κ 0) has Fourier transform h ˆ︂ − ( t ) = 1 3 ( sin t/ ( t 6 / 6) ) 2 ≥ 0,<br>yielding<br><!-- End of picture text -->



<!-- Start of picture text -->
Q[ |S − x∗| ≤ κ 0]  ≥ 1 h ˆ︂ − ( t )  e −it ( x∗−mµ 1) ϕ 1( t ) m dt.<br>2 π ∫︂R<br><!-- End of picture text -->

Split this integral into four ranges: 

- _|t| ≤ m_<sup>_−_2</sup><sup>_/_5</sup> : since _|_ ln _p_ 1 _− µ_ 1 _| ≤_ ln 2 _<_ 1, we have _ϕ_ 1( _t_ ) = 1 _−_<sup><u>1</u></sup> 2<sup>_σ_</sup> 1<sup>2</sup><sup>_t_2 +</sup><sup>_O_(</sup><sup>_|t|_3),so</sup><sup>_ϕ_1(</sup><sup>_t_)</sup><sup>_m_=</sup> _e_<sup>_−_</sup> 2<sup><u>1</u></sup><sup>_σ_</sup> 1<sup>2</sup><sup>_mt_2</sup> (1 + _O_ ( _m|t|_<sup>3</sup> )) and _e_<sup>_−it_(</sup><sup>_x∗−mµ_1)</sup> = 1 + _O_ ( _|t|_ ). This range integrates to 3 _~~√~~_ 12+ _π σo_ <u>(11</u> _~~√~~_ <u>)</u> _<u>m</u>_<sup>_>_</sup> 2<sup>_~~√~~_</sup> <u>1</u> _<u>m</u>_<sup>(as3</sup> _~~√~~_ 2 _π_ 2<sup><u>ln 2</u></sup> _~~√~~_ 3<sup>_<_1</sup><sup>_._51</sup><sup>_<_2).</sup> 

- _m_<sup>_−_2</sup><sup>_/_5</sup> _< |t| ≤_ 2: here _κ_ 0 _|t| ≤_ ln 2 _<_ 0 _._ 7, so<sup>sin</sup> _κ_<sup><u>(</u></sup> 0<sup>_κ_</sup> _t_<sup><u>0</u></sup><sup>_t_</sup><sup><u>)</u></sup> _∈_ [0 _,_ 1 _−_<sup><u>1</u></sup> 8<sup>_κ_</sup> 0<sup>2</sup><sup>_t_2],while1</sup> ln<sup><u>+</u></sup> _y_<sup>_<u>|t</u>_</sup> 1<sup>_<u>|</u>≤_</sup> ln3 _y_ 1<sup>_≪_</sup> 161<sup>_κ_</sup> 0<sup>2</sup><sup>_m−_4</sup><sup>_/_5(since</sup><sup>_m_4</sup><sup>_/_5</sup><sup>_≪_(ln</sup><sup>_N_)4</sup><sup>_/_15</sup><sup>_≪_(ln</sup><sup>_N_)1</sup><sup>_/_3</sup><sup>_≪_ln</sup><sup>_y_1).Hence</sup><sup>_|ϕ_1(</sup><sup>_t_)</sup><sup>_|m≤e−κ_</sup> 0<sup>2</sup><sup>_m_1</sup><sup>_/_5</sup><sup>_/_16</sup> , contributing _o_ ( _m_<sup>_−_1</sup><sup>_/_2</sup> ). 

- 2 _< |t| ≤_ (ln _y_ 1)<sup>9</sup><sup>_/_10</sup> : here _κ_ 0 _|t| >_ ln 2 _>_ 0 _._ 69, so _|_<sup>sin</sup> _κ_<sup><u>(</u></sup> 0<sup>_κ_</sup> _t_<sup><u>0</u></sup><sup>_t_</sup><sup><u>)</u></sup> _| ≤_<sup>sin</sup> 0<sup><u>(</u></sup> _._<sup>0</sup> 69<sup>_._69)</sup> _<_ 0 _._ 93, while _O_ ((1 + _|t|_ ) _/_ ln _y_ 1) = _O_ ((ln _y_ 1)<sup>_−_1</sup><sup>_/_10</sup> ) _≤_ 0 _._ 02. Thus _|ϕ_ 1( _t_ ) _| ≤_ 0 _._ 95, contributing _≤_ 0 _._ 95<sup>_m_</sup> = _o_ ( _m_<sup>_−_1</sup><sup>_/_2</sup> ). 

- • _|t| >_ (ln _y_ 1)<sup>9</sup><sup>_/_10</sup> : since _|h_<sup>ˆ︂</sup> _−_ ( _t_ ) _| ≤_ 12 _t_<sup>_−_2</sup> and _|ϕ_ 1( _t_ ) _| ≤_ 1, the tail is at most<sup><u>12</u></sup> _π_<sup>(ln</sup><sup>_y_1)</sup><sup>_−_9</sup><sup>_/_10</sup><sup>_≪_</sup> (ln _N_ )<sup>_−_3</sup><sup>_/_10</sup> = _o_ ( _m_<sup>_−_1</sup><sup>_/_2</sup> ) (as _m_<sup>_−_1</sup><sup>_/_2</sup> _≫_ (ln _N_ )<sup>_−_1</sup><sup>_/_6</sup> ). 

Therefore Q[ _|S − x∗| ≤ κ_ 0] _≥_ 4<sup>_~~√~~_</sup> <u>1</u> _<u>m</u>_<sup>_>_</sup> 10<sup>_~~√~~_</sup> <u>1</u> _<u>u</u>_ 0<sup>.Conversely,</sup><sup>_h_+(</sup><sup>_x_) := max(0</sup><sup>_,_1</sup><sup>_−_</sup> 2<sup>_<u>|</u>_</sup> _κ_<sup>_x|_</sup> 0<sup>)</sup><sup>_≥_</sup> 2<sup><u>1</u></sup><sup>**1**[</sup><sup>_−κ_</sup> 0<sup>_,κ_</sup> 0<sup>](</sup><sup>_x_)</sup> has _h_<sup>ˆ︂</sup> +( _t_ ) = 2 _κ_ 0(<sup>sin</sup> _κ_<sup><u>(</u></sup> 0<sup>_κ_</sup> _t_<sup><u>0</u></sup><sup>_t_</sup><sup><u>)</u></sup> )<sup>2</sup> _≥_ 0, and the same four-range argument on _π_<sup><u>1</u></sup> ∫︁R _h_<sup>ˆ︂</sup> +( _t_ ) _|ϕ_ 1( _t_ ) _|_<sup>_m_</sup> _dt_ gives Q[ _|S − x∗| ≤ κ_ 0] _≤_<sup><u>2</u></sup> _π_<sup>_<u>κ</u>_</sup><sup><u>0</u></sup> ~~√~~ _σ_ <u>21</u><sup><u>2</u></sup> _<u>π</u>_<sup>_m_(1 +</sup><sup>_o_(1))</sup><sup>_<_</sup> _~~√~~_ <u>3</u> _<u>u</u>_ 0<sup>.Using(4</sup><sup>_u_0)!</sup><sup>_≤_6</sup><sup>_~~√~~_</sup> _<u>u</u>_ 0 (4 _u_ 0 _/e_ )<sup>4</sup><sup>_u_0</sup> and _ZP_ ( _y_ 1) _≥_ 0 _._ 68 _/_ ln _y_ 1 yields _ν_ ( _X_ 0; _y_ 1 _, u_ 0) _≥_<sup><u>1</u></sup> 2<sup>(5</sup><sup>_u_0 ln</sup><sup>_y_1)</sup><sup>_−_4</sup><sup>_u_0</sup><sup>_≥LN_(1</sup><sup>_/_3</sup><sup>_, −_0</sup><sup>_._97),since4</sup><sup>_u_0</sup><sup>_≤_0</sup><sup>_._96 Υ(</sup><sup>_N_)and</sup> 5 _u_ 0 ln _y_ 1 _<_ ln _N_ . _Proof of_ (3) _: continuity and comparability._ Both **1** _X_ 0 _′_<sup>_/y_1</sup><sup>_≤P≤_2</sup><sup>_X_</sup> 0<sup>_′/y_1and(</sup><sup>_H′_)</sup><sup>_−_1 max(0</sup><sup>_,_min(</sup><sup>_X_</sup> 0<sup>_′_+</sup> _H_<sup>_′_</sup> _, y_ 1 _P_ ) _−_ max( _X_ 0<sup>_′,_</sup><sup><u>1</u></sup> 2<sup>_y_1</sup><sup>_P_))liein[0</sup><sup>_,_1]andcoincidewith</sup><sup>**1**</sup><sup>_X_</sup> 0<sup>_/y_</sup> 1<sup>_≤P≤_2</sup><sup>_X_</sup> 0<sup>_/y_</sup> 1<sup>unless</sup><sup>_P_fallsinoneof</sup> the two closed intervals 



<!-- Start of picture text -->
Ej := 0 ) , j  max( X 0 , X 0 ′ +  H ′ ) =: [ Aj, Bj ] ( j ∈{ 1 ,  2 } ) .<br>[︃ j  min( yX 1 0 , X ′ y 1 ]︃<br><!-- End of picture text -->

Notice _Bj/Aj ≤_ (1 + 2 _e_<sup>_−_29(ln ln</sup><sup>_N_)2</sup> ) _/_ (1 _− e_<sup>_−_29(ln ln</sup><sup>_N_)2</sup> ) _≤_ 1 + 4 _e_<sup>_−_29(ln ln</sup><sup>_N_)2</sup> . Conditioned on _P_<sup>_′_</sup> := _p_ 2 _· · · pm_ , if ( _Ej/P_<sup>_′_</sup> ) _∩_ (<sup><u>1</u></sup> 2<sup>_y_1</sup><sup>_, y_1] is nonempty, then</sup><sup>_Aj/P ′≤y_1and (</sup><sup>_Bj −Aj_)</sup><sup>_/P ′≤_4</sup><sup>_y_1</sup><sup>_e−_29(ln ln</sup><sup>_N_)2=:</sup> _h_ 0 _> y_ 1<sup>4</sup><sup>_/_5</sup> _>_ 2. Setting _u_ := max(<sup><u>1</u></sup> 2<sup>_y_1</sup><sup>_,Aj/P ′−_1)</sup><sup>_≥_1, every point of the closed-endpoint intersection</sup> 

20 

( _Ej/P_<sup>_′_</sup> ) _∩_ (<sup><u>1</u></sup> 2<sup>_y_1</sup><sup>_, y_1]liesstrictlyabove</sup><sup>_u_andatmost</sup><sup>_u_+</sup><sup>_h_0 + 1,henceinsidethehalf-openinterval</sup> ( _u, u_ + _h_ 0 + 1]. By the Brun–Titchmarsh inequality (Proposition 2.6(1)), 



<!-- Start of picture text -->
Q[︁ p 1 ∈ ( u, u  +  h 0 + 1]]︁ ≤ ZP ( y 1) − 1  · 2 · 2( 4 h 0 + 1) ≤ 30 e − 29(ln ln  N )2 .<br>y 1 5 ln  y 1<br><!-- End of picture text -->

Summing over _j ∈{_ 1 _,_ 2 _}_ gives Q[ _P ∈ E_ 1 _∪ E_ 2] _≤_ 60 _e_<sup>_−_29(ln ln</sup><sup>_N_)2</sup> _≤ e_<sup>_−_28(ln ln</sup><sup>_N_)2</sup> Q[ _|S − x∗| ≤ κ_ 0], since 600<sup>_~~√~~_</sup> _<u>u</u>_ 0 _≪ e_<sup>(ln ln</sup><sup>_N_)2</sup> . 

For comparability at a fixed _Yk_ when _|_ ln _X∗_<sup>_′−_ln</sup><sup>_X∗|≤_Υ(</sup><sup>_N_),becauseln</sup><sup>_Yk≥_ln</sup><sup>_B≫_Υ(</sup><sup>_N_),</sup> Definition 2.7(3) yields _|u_<sup>_′_</sup> 0<sup>_−u_0</sup><sup>_| ≤_1,</sup><sup>_|_ln ln</sup><sup>_y_</sup> _∗_<sup>_′−_ln ln</sup><sup>_y∗| ≤_1,and</sup><sup>_|_4</sup><sup>_u′_</sup> 0<sup>ln</sup><sup>_y_</sup> _∗_<sup>_′−_4</sup><sup>_u_0ln</sup><sup>_y∗| ≤|_ln</sup><sup>_X_</sup> _∗_<sup>_′−_</sup> ln _X∗|_ + 4 _κ_ 0 + 1 _≤_ 2Υ( _N_ ), while 4 _u_ 0 ln _y∗ ≥_ ln _X∗ ≥_ 40 ln _B ≫_ Υ( _N_ ). By Stirling’s formula and _ZP_ ( _y∗_ ) = ln<sup><u>ln 2</u></sup> _y∗_<sup>(1 +</sup><sup>_O_(1</sup><sup>_/_ln</sup><sup>_y∗_))(with</sup><sup>_u_0</sup><sup>_/_ln</sup><sup>_y∗_=</sup><sup>_o_(1)),</sup> 



<!-- Start of picture text -->
ln =  − 4 u 0 ln + ln ln  y∗ − 1<br>(︃ ZP ((4 y∗u )04)! u 0 − 1 )︃ (︃ 4 ue 0 ln 2 ln y∗ )︃ 2 ln(8 πu 0) +  O (1) .<br><!-- End of picture text -->

Between ( _y∗, u_ 0) and ( _y∗_<sup>_′, u′_</sup> 0<sup>), the Stirling term</sup><sup>_−_</sup><sup><u>1</u></sup> 2<sup>ln(8</sup><sup>_πu_0) cancels up to</sup><sup>_|_</sup><sup><u>1</u></sup> 2<sup>ln(</sup><sup>_u_</sup> 0<sup>_′/u_0)</sup><sup>_|_=</sup><sup>_O_(1</sup><sup>_/u_0) =</sup> _o_ (1), while _|_ ln ln _y∗_<sup>_′−_ln ln</sup><sup>_y∗| ≤_1and</sup> 



<!-- Start of picture text -->
0 ln y ∗ ′ 4 u 0  ·  2Υ( N ) 3Υ( N )<br>4 u 0 ln ≤ (︁(ln ln  N ) − 1)︁ =  o (1) .<br>(︃ 44 uu′ 0 ln  y∗ ) min(4 u 0 ln  y∗,  4 u ′ 0 ln  y ∗ ′ ) ≤ min(ln  y∗,  ln  y∗ ′ ) =  O<br><!-- End of picture text -->

<u>0</u><sup>ln</sup><sup>_<u>y</u>_</sup> _<u>∗</u>_<sup>_′_</sup> <u>0</u><sup>ln</sup><sup>_<u>y</u>_</sup> _<u>∗</u>_<sup>_′_</sup> <u>0</u><sup>ln</sup><sup>_<u>y</u>_</sup> _<u>∗</u>_<sup>_′_</sup> Writing _−_ 4 _u_<sup>_′_</sup> 0<sup>ln(4</sup><sup>_u_</sup> _e_<sup>_′_</sup> ln 2<sup>) + 4</sup><sup>_u_0 ln(4</sup><sup>_u_</sup> _e_<sup><u>0</u></sup> ln 2<sup>ln</sup><sup>_<u>y∗</u>_)=4(</sup><sup>_u_0</sup><sup>_−u_</sup> 0<sup>_′_) ln(4</sup><sup>_u_</sup> _e_<sup>_′_</sup> ln 2<sup>)</sup><sup>_−_4</sup><sup>_u_0 ln(4</sup> 4<sup>_u_</sup> _u_<sup>_′_</sup> 0 ln _y∗_<sup>)showsthat</sup> ln( _ZP_ ( _y∗_ )<sup>4</sup><sup>_u_0</sup><sup>_−_1</sup> _/_ (4 _u_ 0)!) changes by at most 



<!-- Start of picture text -->
0 ) max(ln y∗,  ln y ∗ ′ )<br>4 ln +  O (1)  ≤ 4 ln ln  N +  O (1)<br>(︃ 4 max( u 0 , u′ e  ln 2 )︃<br><!-- End of picture text -->

(since 4 max( _u_ 0 _, u_<sup>_′_</sup> 0<sup>) max(ln</sup><sup>_y∗,_ln</sup><sup>_y_</sup> _∗_<sup>_′_)</sup><sup>_<_ln</sup><sup>_N_).Combiningwiththetwo-sidedboundon</sup><sup>_ν_(adding</sup> ln(30 ~~√~~ _u_ 0 _/u_<sup>_′_</sup> 0<sup>) =</sup><sup>_O_(1))yields</sup><sup>_ν_(</sup><sup>_X_</sup> _∗_<sup>_′_;</sup><sup>_y_</sup> _∗_<sup>_′, u′_</sup> 0<sup>)</sup><sup>_/ν_(</sup><sup>_X∗_;</sup><sup>_y∗, u_0)</sup><sup>_≤O_((ln</sup><sup>_N_)4)</sup><sup>_≤_(ln</sup><sup>_N_)5.</sup> _Proof of_ (4)(a) _._ Set _m_<sup>_′_</sup> := _m_ AP _/g_ AP _∈_ N and _z_ 0<sup>_′_:=</sup><sup>_z_0</sup><sup>_/g_AP</sup><sup>_∈_N,sogcd(</sup><sup>_z_</sup> 0<sup>_′, m′_) = 1.Because</sup><sup>_g_AP</sup><sup>_≤_</sup> _y_ 1<sup>3</sup><sup>_/_10</sup> _<_<sup><u>1</u></sup> 2<sup>_y_1,everyrepresentation</sup><sup>_n_=</sup><sup>_m_1</sup><sup>_p_1</sup><sup>_· · · p_4</sup><sup>_u_0</sup><sup>_−_1with</sup><sup>_g_AP</sup><sup>_| n_hasgcd(</sup><sup>_g_AP</sup><sup>_, p_1</sup><sup>_· · · p_4</sup><sup>_u_0</sup><sup>_−_1) = 1,</sup> forcing _g_ AP _| m_ 1. Put _m_<sup>_′_</sup> 1<sup>:=</sup><sup>_m_1</sup><sup>_/g_AP</sup><sup>_∈I′_:= (</sup> 2 _gy_ AP1<sup>_,_</sup> _g_<sup>_<u>y</u>_</sup> AP<sup><u>1</u>]</sup><sup>_∩_Zand</sup><sup>_Pm′_(</sup><sup>_y_1) :=</sup><sup>_{p∈P_(</sup><sup>_y_1) :</sup><sup>_p_∤</sup><sup>_m′}_.</sup> Define 



<!-- Start of picture text -->
c ′ 0 ,m ′ ( k ) := # {︁( m 1 ′ , p 1 , . . . , pu 0 − 1)  ∈I′ × Pm′ ( y 1) u 0 − 1 : gcd( m 1 ′ , m′ ) = 1 , m′ 1 p 1 · · · pu 0 − 1 =  k }︁ ,<br>c 1 ,m′ ( k ) := #{︁( p 1 , . . . , pu 0)  ∈Pm′ ( y 1) u 0 :  p 1  · · · pu 0 =  k }︁ ,<br>and w ′ :=  c ′ 0 ,m ′ ∗ c 1 ,m′ ∗ c 1 ,m′ ∗ c 1 ,m′ ≥ 0. Then, putting δ 1 :=  H/X 0,<br><!-- End of picture text -->



<!-- Start of picture text -->
R<br>Σ := ∑︂ wy 1 ,u 0( z 0 +  m AP t ) = ∑︂ w ′ ( n ′ )  1 [1 , 1+ δ 1]( g AP n ′ /X 0) .<br>t = −R n ′ ≡z 0 ′ (mod m ′ )<br><!-- End of picture text -->

Note also the elementary bound _φ_ ( _<u>mm</u>_<sup>_′′_</sup> )<sup>=∏︁</sup> _p|m_<sup>_′_</sup> _p−p_ 1<sup>_≤_∏︁</sup> _i_<sup>_ω_</sup> =1<sup>(</sup><sup>_m′_)</sup> _<u>i</u>_ <u>+1</u> _i_ = _ω_ ( _m_<sup>_′_</sup> ) + 1 _≤_ 3 ln _N_ . Since _X_ 0 _≥_ <u>12</u><sup>_z_0</sup><sup>_≥y_</sup> 1<sup>3</sup><sup>_u_0</sup> and _Q_ AP _≤ y_ 1<sup>_u_0</sup><sup>_/_2</sup> , the radius _R_ = _H/_ (2 _m_ AP) satisfies _R ≥ X_ 0 _LN_ (1 _/_ 3 _, −_ 1 _/_ 5) _/_ (2 _Q_ AP) _≥ y_ 1<sup>20,so</sup> 2 _R_ <u>2</u> _<u>R</u>_ +1<sup>= 1</sup><sup>_−O_(</sup><sup>_y_</sup> 1<sup>_−_20</sup> ). Apply Lemma 3.1 with _δ_ 1 = _H/X_ 0 and _η_ 1 := _e_<sup>_−_30(ln ln</sup><sup>_N_)2</sup> , noting that _LN_ (1 _/_ 3 _, −_ 1 _/_ 5) _≤ δ_ 1 _≤ e_<sup>_−_29(ln ln</sup><sup>_N_)2</sup> and _σ_ =<sup><u>1</u></sup> 2<sup>_η_1</sup><sup>_δ_1</sup><sup>_≥LN_(1</sup><sup>_/_3</sup><sup>_, −_0</sup><sup>_._21).</sup> 

21 

Because _w_<sup>_′_</sup> _≥_ 0, we have Σ _− ≤_ Σ _≤_ Σ+, where we set Σ _±_ :=<sup>∑︁</sup> _n_<sup>_′_</sup> _≡z_ 0<sup>_′_(mod</sup><sup>_m′_)</sup><sup>_w′_(</sup><sup>_n′_)</sup><sup>_ψ±_(</sup><sup>_g_AP</sup><sup>_n′/X_0).</sup> By Dirichlet character orthogonality modulo _m_<sup>_′_</sup> (with _X_ 1 = _X_ 2 = _∅_ if _m_<sup>_′_</sup> = 1), 



<!-- Start of picture text -->
1<br>Σ ± = M prin ± + ∑︂ χ ( z 0 ′ )  S± ( χ ) + ∑︂ χ ( z 0 ′ )  S± ( χ ) ,<br>φ ( m ′ ) (︄ χ∈X 1 χ∈X 2 )︄<br><!-- End of picture text -->

where _S±_ ( _χ_ ) :=<sup>∑︁</sup><sup>_∞_</sup> _n_<sup>_′_</sup> =1<sup>_w′_(</sup><sup>_n′_)</sup><sup>_χ_(</sup><sup>_n′_)</sup><sup>_ψ±_(</sup><sup>_g_AP</sup><sup>_n′/X_0),</sup><sup>_M_</sup> prin<sup>_±_:=</sup><sup>_S±_(</sup><sup>_χ_0),</sup><sup>_X_1consistsofallnonprincipal</sup> _χ_ mod _m_<sup>_′_</sup> induced by some _χ_<sup>_∗_</sup> _∈X_ heavy( _y_ 1) of conductor _r | m_<sup>_′_</sup> (so _|X_ 1 _| ≤_ (ln _N_ )<sup>83</sup> by (2)), and _X_ 2 consists of all remaining nonprincipal _χ_ mod _m_<sup>_′_</sup> . Set _z_ := _⌈e_<sup>40(ln ln</sup><sup>_N_)2</sup> _⌉_ and _ℓ_ 0 := _⌈_ 35(ln ln _N_ )<sup>2</sup> _⌉_ ; then _ℓ_ 0 _≥_ 8 ln ln _z_ ,<sup>_ω_</sup><sup><u>(</u></sup><sup>_m_</sup> _z_<sup>_′_</sup><sup><u>)</u></sup> + _e_<sup>_−ℓ_0</sup> _≤_<sup><u>3</u></sup> 2<sup>_e−_35(ln ln</sup><sup>_N_)2,and</sup><sup>_z_2</sup><sup>_ℓ_0</sup><sup>_≤_exp(2900(ln ln</sup><sup>_N_)4)</sup><sup>_≤y_</sup> 1<sup>10</sup><sup>_−_3</sup> . We bound the three pieces in turn: 

- _Principal term M_ prin<sup>_±._Put</sup><sup>_M_prin:=∑︁</sup> _X_ 0 _≤g_ AP _n_<sup>_′_</sup> _≤X_ 0+ _H_<sup>_w′_(</sup><sup>_n′_).Forfixed</sup><sup>**p**</sup><sup>_∈Pm′_(</sup><sup>_y_1)4</sup><sup>_u_0</sup><sup>_−_1</sup> ( _P_ = _p_ 1 _· · · p_ 4 _u_ 0 _−_ 1), _m_ 1<sup>_′_runsover</sup><sup>_JP_:= [</sup><sup>_X_0</sup><sup>_/_(</sup><sup>_g_AP</sup><sup>_P_)</sup><sup>_,_(</sup><sup>_X_0 +</sup><sup>_H_)</sup><sup>_/_(</sup><sup>_g_AP</sup><sup>_P_)]</sup><sup>_∩_(</sup> 2 _gy_ AP1<sup>_,_</sup> _g_<sup>_<u>y</u>_</sup> AP<sup><u>1</u>],which</sup> has length _L_ ( _P_ ) _/_ ( _g_ AP _P_ ) with _L_ ( _P_ ) := max(0 _,_ min( _X_ 0 + _H, y_ 1 _P_ ) _−_ max( _X_ 0 _,_<sup><u>1</u></sup> 2<sup>_y_1</sup><sup>_P_)).Note</sup> that _JP̸_ = _∅_ implies<sup>_<u>X</u>_</sup> _g_ AP<sup><u>0+</u></sup> _P_<sup>_<u>H</u>>_</sup> 2 _gy_ AP1<sup>andhence</sup><sup>_P<_3</sup><sup>_X_0</sup><sup>_/y_1,so</sup><sup>**1**</sup><sup>_J_</sup> _P̸_<sup>=</sup><sup>_∅≤_</sup><sup><u>3</u></sup> _y_<sup>_<u>X</u>_</sup> 1 _P_<sup><u>0</u>(coveringalsothe</sup> singleton case _L_ ( _P_ ) = 0). Apply Lemma 3.3(1) to _JP_ , divide by (2 _R_ +1)(4 _u_ 0)! _φ_ ( _m_<sup>_′_</sup> ), and cancel ( _g_ AP _m_<sup>_′_</sup> )<sup>_−_1</sup> = _m_<sup>_−_</sup> AP<sup>1= 2</sup><sup>_R/H_.Using</sup> _φ_ ( _<u>mm</u>_<sup>_′′_</sup> )<sup>_≤_3 ln</sup><sup>_N_,</sup><sup>_<u>g</u>_</sup><sup><u>AP</u></sup> _y_ 1 _H_<sup>_X_</sup><sup><u>0</u></sup> _≤ y_ 1<sup>_−_7</sup><sup>_/_10</sup> _LN_ (1 _/_ 3 _,_ 1 _/_ 5) _≤ y_ 1<sup>_−_0</sup><sup>_._68</sup> , and _ZP_ <u>(</u> _<u>y</u>_ <u>1)</u><sup>4</sup><sup>_u_0</sup><sup>_−_1</sup> (4 _u_ 0)! _≤_ 10<sup>_~~√~~_</sup> _<u>u</u>_ 0 _ν_ ( _z_ 0; _y_ 1 _, u_ 0) yields 



<!-- Start of picture text -->
M prin 2 R L ( P )<br>∑︂ +  O (︁ e− 34(ln ln  N )2 ν ( z 0;  y 1 , u 0))︁ .<br>(2 R  + 1)(4 u 0)!  φ ( m ′ ) = (2 R  + 1)(4 u 0)!  H P<br>p ∈Pm′ ( y 1) 4 u 0 − 1<br><!-- End of picture text -->

Restoring tuples with some _pi | m_<sup>_′_</sup> adds at most (4 _u_ 0 _−_ 1)<sup>2</sup><sup>_ω_</sup> _y_<sup><u>(</u></sup><sup>_m_</sup> 1<sup>_′_</sup><sup><u>)</u></sup> _ZP_ <u>((4</u> _<u>y</u>_ <u>1</u> _u_ <u>)0</u><sup>4</sup> )!<sup>_u_0</sup><sup>_−_2</sup> _≪ y_ 1<sup>_−_1</sup><sup>_/_2</sup> _ν_ ( _z_ 0; _y_ 1 _, u_ 0), and part (3) (since _|X_ 0 _− z_ 0 _|_ =<sup><u>1</u></sup> 2<sup>_H≤e−_29(ln ln</sup><sup>_N_)2</sup><sup>_z_0)matches</sup><sup>_ν_¯(</sup><sup>_X_0</sup><sup>_, H_;</sup><sup>_y_1</sup><sup>_, u_0)to</sup><sup>_ν_(</sup><sup>_z_0;</sup><sup>_y_1</sup><sup>_, u_0)</sup> within _e_<sup>_−_28(ln ln</sup><sup>_N_)2</sup> _ν_ ( _z_ 0; _y_ 1 _, u_ 0). By Lemma 3.1(1), _|M_ prin<sup>_±−M_prin</sup><sup>_|_isboundedbythesum</sup> of _w_<sup>_′_</sup> ( _n_<sup>_′_</sup> ) over _g_ AP _n_<sup>_′_</sup> _∈_ [ _X_ 0 _e_<sup>_−η_1</sup><sup>_δ_1</sup> _, X_ 0 _e_<sup>_η_1</sup><sup>_δ_1</sup> ] _∪_ [( _X_ 0 + _H_ ) _e_<sup>_−η_1</sup><sup>_δ_1</sup> _,_ ( _X_ 0 + _H_ ) _e_<sup>_η_1</sup><sup>_δ_1</sup> ], two intervals each of length _≤_ 6 _η_ 1 _H_ . Applying Lemma 3.3(1) identically bounds _|M_ prin<sup>_±−M_prin</sup><sup>_|/_((2</sup><sup>_R_+</sup> 1)(4 _u_ 0)! _φ_ ( _m_<sup>_′_</sup> )) by 240<sup>_~~√~~_</sup> _<u>u</u>_ 0 _η_ 1 _ν_ ( _z_ 0; _y_ 1 _, u_ 0) + _O_ ( _y_ 1<sup>_−_0</sup><sup>_._65</sup> _ν_ ( _z_ 0; _y_ 1 _, u_ 0)) _≤ e_<sup>_−_29(ln ln</sup><sup>_N_)2</sup> _ν_ ( _z_ 0; _y_ 1 _, u_ 0). Thus 



<!-- Start of picture text -->
M ±<br>(2 R  + 1)(4p u rin0)!  φ ( m ′ ) − ν ( z 0;  y 1 , u 0) ⃓ ⃓⃓⃓ ≤ 4 1 e− 27(ln ln  N )2  ν ( z 0;  y 1 , u 0) .<br><!-- End of picture text -->

• _Heavy low-conductor characters χ ∈X_ 1 _._ Let _χ ∈X_ 1 be induced by _χ_<sup>_∗_</sup> mod _r_ (2 _≤ r ≤ y_ 1<sup>3</sup><sup>_/_5</sup> , _r | m_<sup>_′_</sup> ). For fixed **p** _∈Pm′_ ( _y_ 1)<sup>4</sup><sup>_u_0</sup><sup>_−_1</sup> , the inner sum<sup>∑︁</sup> _m_<sup>_′_</sup> 1<sup>_∈I′,_gcd(</sup><sup>_m′_</sup> 1<sup>_,m′_)=1</sup><sup>_χ∗_(</sup><sup>_m_</sup> 1<sup>_′_)</sup><sup>_ψ±_(</sup><sup>_g_AP</sup><sup>_Pm′_</sup> 1<sup>_/X_0)</sup> _<u>y</u>_ <u>1 2</u> _<u>H</u>_ is supported on ( _a∗, b∗_ ] := ( 2 _g_ AP<sup>_,_</sup> _g_<sup>_<u>y</u>_</sup> AP<sup><u>1</u>]</sup><sup>_∩_[</sup><sup>_<u>X</u>_</sup><sup><u>0</u></sup> _g_<sup>_<u>e</u>_</sup> AP<sup>_−η_</sup> _P_<sup>1</sup><sup>_δ_1</sup> _,_<sup>_X_</sup><sup><u>0(1</u></sup> _g_<sup><u>+</u></sup> AP<sup>_δ_</sup><sup><u>1</u></sup> _P_<sup><u>)</u></sup><sup>_eη_1</sup><sup>_δ_1</sup> ], which has length _≤ g_ AP _P_<sup>and</sup> is nonempty only for _P ≤_<sup><u>4</u></sup> _y_<sup>_<u>X</u>_</sup> 1<sup><u>0</u>.Put</sup><sup>_A_(</sup><sup>_u_) :=∑︁</sup> _m_<sup>_′_</sup> 1<sup>_∈_(</sup><sup>_a∗,u_]</sup><sup>_∩_Z</sup><sup>_,_gcd(</sup><sup>_m′_</sup> 1<sup>_,m′_)=1</sup><sup>_χ∗_(</sup><sup>_m_</sup> 1<sup>_′_)and</sup><sup>_fP_(</sup><sup>_u_) :=</sup> _ψ±_ ( _g_ AP _Pu/X_ 0). Riemann–Stieltjes integration by parts, ∫︁ _ab∗∗_<sup>_|f_</sup> _P_<sup>_′_(</sup><sup>_u_)</sup><sup>_| du ≤_</sup> ∫︁0 _∞_<sup>_|ψ_</sup> _±_<sup>_′_(</sup><sup>_v_)</sup><sup>_| dv_= 2</sup> (Lemma 3.1(1)), and Lemma 3.3(2) bound this inner sum by 



<!-- Start of picture text -->
3 sup |A ( u ) | ≤ 9 e− 35(ln ln  N )2 H + 6 z 2 ℓ 0 √ r  (ln  r )  1 P ≤ 4 X 0 /y 1 .<br>u∈ [ a∗,b∗ ] g AP P<br><!-- End of picture text -->

Because _r ≤ y_ 1<sup>3</sup><sup>_/_5</sup> and _g_ AP _≤ y_ 1<sup>3</sup><sup>_/_10</sup> give _z_<sup>2</sup><sup>_ℓ_0</sup><sup>_~~√~~_</sup> _<u>r</u>_ (ln _r_ )<sup>_<u>g</u>_</sup><sup><u>AP</u></sup> _y_ 1 _H_<sup>_X_</sup><sup><u>0</u></sup> _≤ y_ 1<sup>_−_0</sup><sup>_._37</sup> _≪ e_<sup>_−_35(ln ln</sup><sup>_N_)2</sup> , summing over **p** and dividing by (2 _R_ + 1)(4 _u_ 0)! _φ_ ( _m_<sup>_′_</sup> ) (using _φ_ ( _<u>mm</u>_<sup>_′′_</sup> )<sup>_≤_3 ln</sup><sup>_N_)yields</sup><sup>_|S±_(</sup><sup>_χ_)</sup><sup>_|/_((2</sup><sup>_R_+</sup> 1)(4 _u_ 0)! _φ_ ( _m_<sup>_′_</sup> )) _≤ e_<sup>_−_34(ln ln</sup><sup>_N_)2</sup> _ν_ ( _z_ 0; _y_ 1 _, u_ 0). Summing over all _|X_ 1 _| ≤_ (ln _N_ )<sup>83</sup> characters contributes at most 4<sup><u>1</u></sup><sup>_e−_27(ln ln</sup><sup>_N_)2</sup><sup>_ν_(</sup><sup>_z_0;</sup><sup>_y_1</sup><sup>_, u_0).</sup> 

22 

• _Remaining nonprincipal characters χ ∈X_ 2 _._ By Lemma 3.1(2), 



<!-- Start of picture text -->
S± ( χ ) = 1 ψ ˆ︂ ± ( it ) ( X 0 /g AP) it C 0 ′ ,m ′ ( χ, it )  C 1 ,m′ ( χ, it )3  dt,<br>2 π ∫︂R<br><!-- End of picture text -->

where _C_ 0<sup>_′_</sup> _,m_<sup>_′_and</sup><sup>_C_1</sup><sup>_,m′_aretheDirichletpolynomialsof</sup><sup>_c′_</sup> 0 _,m_<sup>_′_and</sup><sup>_c_1</sup><sup>_,m′_.</sup> Using ln _X_ 0 _≥_ 4 _u_ 0(ln _y_ 1 _− κ_ 0) _−_ 2 _._ 1, _e_<sup>_κ_0</sup> = _~~√~~_ 2, and ( _~~√~~_ 2 ln 2)<sup>_−_1</sup> _<_ 1 _._ 021 (so ( _~~√~~_ 2 ln 2)<sup>_−_4</sup><sup>_u_0</sup> = _e_<sup>_O_(Υ(</sup><sup>_N_))</sup> = _LN_ (1 _/_ 3 _, o_ (1))), part (3) gives 



<!-- Start of picture text -->
y 1 |P ( y 1) | 4 u 0 − 1<br>X 0(4 u 0)!  ν ( z 0;  y 1 , u 0) ≤ 20 √ u 0  e 3 ( √ 2 ln 2) − 4 u 0 ≤ LN (1 / 3 ,  0 . 005) .<br><!-- End of picture text -->

For _|t| > T_ Mel = _LN_ (1 _/_ 3 _,_ 1), we have _σT_ Mel _≥ LN_ (1 _/_ 3 _,_ 0 _._ 79) _>_ 2000, so exp( _−_<sup>_~~√~~_</sup> _σT_ Mel _/_ 10) _≤_ exp( _−LN_ (1 _/_ 3 _,_ 0 _._ 39)) _≪ N_<sup>_−_100</sup> . Bounding _|C_ 0<sup>_′_</sup> _,m_<sup>_′|≤_</sup> _gy_ AP1<sup>_|P_(</sup><sup>_y_1)</sup><sup>_|u_0</sup><sup>_−_1and</sup><sup>_|C_1</sup><sup>_,m′|≤|P_(</sup><sup>_y_1)</sup><sup>_|u_0</sup> trivially makes the _|t| > T_ Mel tail at most _N_<sup>_−_50</sup> _ν_ ( _z_ 0; _y_ 1 _, u_ 0). Now take _|t| ≤ T_ Mel and _χ ∈X_ 2 induced by _χ_<sup>_∗_</sup> mod _r_ (2 _≤ r ≤ Q_ AP, _r | m_<sup>_′_</sup> ). If _r ≤ y_ 1<sup>3</sup><sup>_/_5</sup> , then _χ_<sup>_∗_</sup> _∈X/_ heavy( _y_ 1) gives _|Py_ 1( _χ_<sup>_∗_</sup> _, it_ ) _| ≤_ (ln _N_ )<sup>_−_20</sup> _|P_ ( _y_ 1) _|_ ; removing the _≤_ 2 ln _N_ primes _p | m_<sup>_′_</sup> yields _|C_ 1 _,m′_ ( _χ, it_ ) _| ≤_ (2(ln _N_ )<sup>_−_20</sup> )<sup>_u_0</sup> _|P_ ( _y_ 1) _|_<sup>_u_0</sup> _≤ LN_ (1 _/_ 3 _, −_ 0 _._ 65) _|P_ ( _y_ 1) _|_<sup>_u_0</sup> _< θ_ ls _|P_ ( _y_ 1) _|_<sup>_u_0</sup> (since _u_ 0 _≥_ 301<sup>Υ(</sup><sup>_N_)).If</sup><sup>_r>y_</sup> 1<sup>3</sup><sup>_/_5</sup> , then _r ∈F/_ bad( _y_ 1 _, u_ 0) gives _|Py_ 1( _χ_<sup>_∗_</sup> _, it_ ) _| ≤ θ_ ls<sup>1</sup><sup>_/u_0</sup> _|P_ ( _y_ 1) _|_ (with _θ_ ls<sup>_−_1</sup><sup>_/u_0</sup> _≤_ (ln _N_ )<sup>18</sup> ), so removing _p | m_<sup>_′_</sup> yields _|C_ 1 _,m′_ ( _χ, it_ ) _| ≤_<sup><u>11</u></sup> 10<sup>_θ_ls</sup><sup>_|P_(</sup><sup>_y_1)</sup><sup>_|u_0.</sup> To control the remaining two factors of _C_ 1 _,m′_ in _L_<sup>2</sup> , write 



<!-- Start of picture text -->
1<br>∑︂ |C 1 ,m′ ( χ, it ) | 2 ≤ ∑︂ c 1 ,m′ ( n 1) ∑︂ c 1 ,m′ ( n 2) .<br>φ ( m ′ ) χ  mod  m ′ n 1 n 2 ≡n 1 (mod m ′ )<br><!-- End of picture text -->

Set _k_ := _⌈_ (ln _m_<sup>_′_</sup> ) _/_ ln( _y_ 1 _/_ 2) _⌉∈{_ 1 _, . . . , u_ 0 _}_ (since 2 _≤ m_<sup>_′_</sup> _≤ Q_ AP _< y_ 1<sup>_u_0</sup><sup>_/_2</sup> and _u_ 0 _≥_ 10). For fixed _n_ 1 (gcd( _n_ 1 _, m_<sup>_′_</sup> ) = 1) and fixed ( _pk_ +1 _, . . . , pu_ 0) _∈Pm′_ ( _y_ 1)<sup>_u_0</sup><sup>_−k_</sup> , the prefix _Mk_ := _p_ 1 _· · · pk ∈_ [1 _, y_ 1<sup>_k_]isrestrictedtooneresidueclassmodulo</sup><sup>_m′_.Thisallowsatmost</sup> _m_<sup>_<u>y</u>_</sup> <u>1</u><sup>_k′_+ 1</sup><sup>_≤_2</sup> _m_<sup>_<u>y</u>_</sup> <u>1</u><sup>_k′_integers</sup> (as _y_ 1<sup>_k>_(</sup><sup>_y_1</sup><sup>_/_2)</sup><sup>_k≥m′_),eachwithatmost</sup><sup>_k_!prime-tuplerepresentations.Hence</sup> 



<!-- Start of picture text -->
1<br>∑︂ c 1 ,m′ ( n 2)  ≤ 2 k ! yk |P ( y 1) | u 0 −k ≤ 2(3 u 0 ln y 1) u 0 |P ( y 1) | u 0 .<br>m ′ m ′<br>n 2 ≡n 1 (mod m ′ )<br><!-- End of picture text -->

Combining this _L_<sup>2</sup> estimate with _|C_ 0<sup>_′_</sup> _,m_<sup>_′_(</sup><sup>_χ, it_)</sup><sup>_|≤_</sup> _gy_ AP1<sup>_|P_(</sup><sup>_y_1)</sup><sup>_|u_0</sup><sup>_−_1and</sup> <u>∫R</u><sup>_|_</sup> _ψ_<sup>ˆ︂</sup> _±_ ( _it_ ) _| dt ≤_ 130(ln ln _N_ )<sup>2</sup> (Lemma 3.1(2)), and dividing by (2 _R_ + 1)(4 _u_ 0)! _≥ gδ_ AP1 _<u>Xm</u>_ <u>0</u><sup>_<u>′</u>_(4</sup><sup>_u_0)!,cancels</sup> ( _g_ AP _m_<sup>_′_</sup> )<sup>_−_1</sup> and bounds the _|t| ≤ T_ Mel contribution by 



<!-- Start of picture text -->
50(ln ln  N ) 2 δ 1 − 1 θ ls(3 u 0 ln  y 1) u 0  y 1 |P ( y 1) | 4 u 0 − 1<br>X 0(4 u 0)!<br>≤ LN (︂1 / 3 , 1 5 − 3 5 + 0 . 25 + 0 . 01 )︂ ν ( z 0;  y 1 , u 0)<br>=  LN (1 / 3 , − 0 . 14)  ν ( z 0;  y 1 , u 0)  ≤ 1<br>4 e− 27(ln ln  N )2  ν ( z 0;  y 1 , u 0) .<br><!-- End of picture text -->

Adding the three estimates for both Σ _−_ and Σ+ proves (4)(a). 

_Proof of_ (4)(b) _._ Write each representation _z_ 0 + _m_ AP _t_ = _g_ AP _N_ 1 _P_<sup>_′_</sup> ( _|t| ≤ R_ ) with _N_ 1 := _m_<sup>_′_</sup> 1<sup>_p_1</sup><sup>_· · · pu′∈_</sup> (( _y_ 1 _/_ 2)<sup>_u′_+1</sup> _/g_ AP _, y_ 1<sup>_u′_+1</sup> _/g_ AP] and _P_<sup>_′_</sup> := _pu′_ +1 _· · · p_ 4 _u_ 0 _−_ 1. Fix ( _pu′_ +1 _, . . . , p_ 4 _u_ 0 _−_ 1) _∈P_ ( _y_ 1)<sup>4</sup><sup>_u_0</sup><sup>_−_1</sup><sup>_−u′_</sup> . Solutions exist only if gcd( _P_<sup>_′_</sup> _, m_<sup>_′_</sup> ) = 1 and _g_ AP _N_ 1 _P_<sup>_′_</sup> _≤ z_ 0 +<sup><u>1</u></sup> 2<sup>_H≤_</sup> <u>54</u><sup>_z_0</sup><sup>_<_</sup> <u>32</u><sup>_z_0,whichforces</sup> 

23 

_P_<sup>_′_</sup> _<_<sup><u>3</u></sup> 2<sup>_z_0(</sup><sup>_y_1</sup><sup>_/_2)</sup><sup>_−_(</sup><sup>_u′_+1).Then</sup><sup>_N_1liesinanintervaloflength</sup> _g_ AP _<u>HP</u>_<sup>_<u>′</u>_andinthesingleresidueclass</sup> _z_ 0<sup>_′_(</sup><sup>_P ′_)</sup><sup>_−_1(mod</sup><sup>_m′_),leavingatmost</sup> _g_ AP _<u>Hm</u>_<sup>_<u>′</u>_</sup> _P_<sup>_<u>′</u>_+ 1=</sup> _m_ AP _<u>H</u> P_<sup>_<u>′</u>_+ 1</sup><sup>_≤_</sup> _m_ AP2 _<u>HP</u>_<sup>_<u>′</u>_=</sup><sup><u>4</u></sup> _P_<sup>_<u>R′</u>_integers</sup><sup>_N_1(since</sup> _m_ AP _<u>H</u> P_<sup>_<u>′</u>≥_2</sup><sup>_H_</sup> 3<sup><u>(</u></sup> _m_<sup>_<u>y</u>_</sup><sup><u>1</u></sup> AP<sup>_<u>/</u>_2)</sup> _z_<sup>_u_</sup> 0<sup>_′_+1</sup> _≥_ 4). By the proof of (1), each _g_ AP _N_ 1 has at most ( _u_<sup>_′_</sup> + 1)! representations as _m_ 1 _p_ 1 _· · · pu′_ . Summing over ( _pu′_ +1 _, . . . , p_ 4 _u_ 0 _−_ 1) and applying part (3) yields 



<!-- Start of picture text -->
Σ<br>ZP ( y 1) 4 u 0 − 1 −u′ ≤ 20 √ u 0 ( u ′ + 1)! (2 ln  y 1) u′ ν ( z 0;  y 1 , u 0)<br>(2 R  + 1)(4 u 0)! ≤ 2( (4 u′ u  + 1 0)! )!<br>≤ 20 √ u 0 ( u ′ + 1)(︁3( u′  + 1) ln  y 1)︁ u ′ ν ( z 0;  y 1 , u 0) .<br><!-- End of picture text -->

**Lemma 3.6** (Lattice-box sampling, skewness excision, and bad-conductor geometry) **.** _Let N ≥ N_ 0 _have no prime factors ≤ B, and fix g_ 0 _, g_ 1 _∈_ [ _G,_ 2 _G_ ] _∩_ Z _with_ gcd( _g_ 0 _, g_ 1) = gcd( _g_ 0 _g_ 1 _, N_ ) = 1 _. Define the global bad-conductor set and exceptional prime set_ 



<!-- Start of picture text -->
S bad := ⋃︂ F bad( yk,ℓ, u 0) ,<br>2 ≤k≤J, 0 ≤ℓ≤L grid , u 0 ∈ N<br>( yk,ℓ,u 0) admissible<br><!-- End of picture text -->



<!-- Start of picture text -->
Q exc := {︁ q prime  :  B < q ≤ Q 0 , ( q | N or ∃f ∈S bad , q | f )}︁ .<br><!-- End of picture text -->

- (1) Exceptional set sizes. _We have |S_ bad _| ≤ LN_ (1 _/_ 3 _,_ 1 _._ 48) _and |Q_ exc _| ≤ LN_ (1 _/_ 3 _,_ 1 _._ 49) _. Every prime q ∈_ ( _B, Q_ 0] _\ Q_ exc _satisfies q_ ∤ 3 _N and q_ ∤ _f for all f ∈S_ bad _._ 

- (2) Non-skewed special- _q_ box count and exact sampler. _For any prime q ∈_ ( _B, Q_ 0] _and rq ∈ {_ 0 _, . . . , q −_ 1 _}, put_ Λ _q,rq_ := _{_ ( _a, b_ ) _∈_ Z<sup>2</sup> : _a ≡ brq_ (mod _q_ ) _}_ (det Λ _q,rq_ = _q_ ) _. Call_ ( _q, rq_ ) non-skewed _if λ_ 1(Λ _q,rq_ ) _≥_<sup>_~~√~~_</sup> _<u>q/S</u>_ skew _. If_ ( _q, rq_ ) _is non-skewed, then_ 



<!-- Start of picture text -->
E 2<br>q q<br>33 q ≤| Λ q,rq ∩Bq| ≤ 31 E 2 q ,<br>E 2<br>q<br>#{︁( a, b )  ∈ Λ q,rq ∩Bq : gcd( a, b ) = 1}︁ = π 6 2 32 q (︂1 +  O (︁ LN (1 / 3 , − 1 / 2))︁ )︂ .<br><!-- End of picture text -->

   - _A deterministic algorithm tests non-skewness in O_ ((ln _N_ )<sup>3</sup> ) _time and O_ (ln _N_ ) _space. When_ ( _q, rq_ ) _is non-skewed, an exact rejection sampler draws from_ Unif(Λ _q,rq ∩Bq_ ) _with per-proposal acceptance probability ≥_ 8251<sup>_,takingO_((ln</sup><sup>_N_)2)</sup><sup>_timeanddeterministicO_(ln</sup><sup>_N_)</sup><sup>_spaceper_</sup> _proposal._ 

- (3) Bad-child rarity in arithmetic progressions. _Let_ ( _y_ 1 _, u_ 0) _be admissible, let_ **a** = ( _a, b_ ) _∈_ [1 _, N_ ]<sup>2</sup> _be primitive with_ max( _a, b_ ) _≥_<sup>_~~√~~_</sup> _<u>y</u>_ 1 _<u>,</u> and let Y_ forb _∈_ [1 _, N_<sup>_J_2+2</sup><sup>_J_</sup> ] _be an integer. Let P_ bad( **a** _, Y_ forb; _y_ 1) _be the set of primes p ∈_ ( _B, y_ 1] _such that p ∈Q_ exc _, or p | b, or p | Y_ forb _, or_ ( _p_ ∤ _b and_ ( _p, ab_<sup>_−_1</sup> mod _p_ ) _is skewed_ ) _. Then for all z_ 0 _, R, m_ AP _∈_ N _with g_ AP := gcd( _z_ 0 _, m_ AP) _≤_ min( _B, y_ 1<sup>3</sup><sup>_/_10</sup> ) _, |_ 4 _u_ 0(ln _y_ 1 _− κ_ 0) _−_ ln _z_ 0 _| ≤_ 2 _, and H_ := 2 _m_ AP _R ∈_ (0 _,_ 2<sup><u>1</u></sup><sup>_z_0]</sup><sup>_,andeveryu′∈_</sup> _{_ 1 _, . . . ,_ 2 _u_ 0 _} satisfying_ ( _y_ 1 _/_ 2)<sup>_u′_</sup> _≥_ 6 _m_ AP( _z_ 0 _/H_ ) _,_ 



<!-- Start of picture text -->
R<br>1<br>2 R  + 1 ∑︂ w ˜︁ y 1 ,u 0( z 0 +  m AP t )  1 ∃p∈P bad( a ,Y forb; y 1): p| ( z 0+ m AP t )<br>t = −R<br><!-- End of picture text -->



<!-- Start of picture text -->
≤ (︁3( u′  + 1) ln  y 1)︁ u ′ LN (1 / 3 , − 0 . 93)  ν ( z 0;  y 1 , u 0) .<br><!-- End of picture text -->

- (4) Composite bad-conductor avoidance on Λ _q,rq ∩Bq_ . _Let q ∈_ ( _B, Q_ 0] _\Q_ exc _be a prime with_ ( _q, rq_ ) _non-skewed, let r ∈{_ 0 _, . . . , ⌈J/_ 2 _⌉}, let_ **a** 0<sup>_∗, . . . ,_</sup><sup>**a**</sup> _r_<sup>_∗_</sup> _−_ 1<sup>_∈_[1</sup><sup>_, N_]2</sup><sup>_be pairwise distinct primitive pairs_</sup> _with a_<sup>_∗_</sup> _t_<sup>_>_4</sup><sup>_Eq,andlety_</sup> 0<sup>_∗, . . . , y_</sup> _r_<sup>_∗_</sup> _−_ 1<sup>_∈_[1</sup><sup>_, N_2]</sup><sup>_beintegers.PutR_anc:=∏︁</sup> 0 _≤t_ 1 _<t_ 2 _<r_<sup>_|b_</sup> _t_<sup>_∗_</sup> 1<sup>_a∗_</sup> _t_ 2<sup>_−_</sup> 

24 

_a_<sup>_∗_</sup> _t_ 1<sup>_b∗_</sup> _t_ 2<sup>_|∈_[1</sup><sup>_, Nr_2]</sup><sup>_,andforprimitive_</sup><sup>**a**=(</sup><sup>_a, b_)</sup><sup>_∈Bqput_∆</sup><sup>_t_(</sup><sup>**a**):=</sup><sup>_|b_</sup> _t_<sup>_∗a−a∗_</sup> _t_<sup>_b|≥_1</sup><sup>_and_</sup> _its prime-to-q part_ ∆<sup>_′_</sup> _t_<sup>(</sup><sup>**a**):=∆</sup><sup>_t_(</sup><sup>**a**)</sup><sup>_/qvq_(∆</sup><sup>_t_(</sup><sup>**a**))</sup><sup>_∈_N</sup><sup>_._</sup> _Define A_ alg _as the set of primitive_ **a** = ( _a, b_ ) _∈_ Λ _q,rq ∩Bq satisfying_ gcd( _ag_ 1 _− bg_ 0 _, N_ ) = 1 _and, for every_ 0 _≤ t < r:_ 

(i) _M_ wed ∆ _t_ ( **a** ) _≥ a_<sup>_∗_</sup> _t_<sup>_Eq;_</sup> 

(ii) gcd(∆<sup>_′_</sup> _t_<sup>(</sup><sup>**a**)</sup><sup>_, y_</sup> _t_<sup>_∗_)</sup><sup>_≤E_gcd</sup><sup>_and_∏︁</sup> _p|_ gcd(∆<sup>_′_</sup> _t_<sup>(</sup><sup>**a**)</sup><sup>_,R_anc)</sup><sup>_p ≤E_gcd</sup><sup>_;_</sup> (iii<sup>_′_</sup> )<sup>∏︁</sup> _p|_ ∆<sup>_′_</sup> _t_<sup>(</sup><sup>**a**):</sup><sup>_p_2</sup><sup>_≤H_0</sup><sup>_, vp_(∆</sup><sup>_′_</sup> _t_<sup>(</sup><sup>**a**))</sup><sup>_≥_2</sup><sup>_p_min(</sup><sup>_vp_(∆</sup> _t_<sup>_′_(</sup><sup>**a**))</sup><sup>_, eH_</sup> 0<sup>(</sup><sup>_p_))</sup> _≤ K_ 0 _. Let A_<sup>0</sup> clean<sup>_bethesubsetof_</sup><sup>**a**</sup><sup>_∈A_alg</sup><sup>_suchthatforevery_0</sup><sup>_≤t<r,noprimepowerpe>H_0</sup> _dividing any f ∈S_ bad _divides_ ∆<sup>_′_</sup> _t_<sup>(</sup><sup>**a**)</sup><sup>_.Callanorderedpair_(</sup><sup>**a**1</sup><sup>_,_</sup><sup>**a**2)</sup><sup>_∈_(</sup><sup>_A_0</sup> clean<sup>)2AP-admissible</sup> _if_ **a** 1 _̸_ = **a** 2 _, |b_ 2 _a_ 1 _− a_ 2 _b_ 1 _| ≥ Eq_<sup>2</sup><sup>_/M_pair</sup><sup>_,and_</sup> 



<!-- Start of picture text -->
m AP( a 1 ,  a 2) := 3 q ∏︂ ∆ t ( a 1) · |b 2 a 1  − a 2 b 1 |<br>(︄ rt =0 − 1 )︄ q<br><!-- End of picture text -->

_has no divisor in S_ bad _. Then there exists a subset A_ clean _⊆A_<sup>0</sup> clean<sup>_⊆A_alg</sup><sup>_satisfying_</sup> 



<!-- Start of picture text -->
|A clean | ≥ (︁1  − e− 34(ln ln  N )2 )︁# { ( a, b )  ∈ Λ q,rq ∩Bq : gcd( a, b ) = 1 },<br>|A alg  \ A clean | ≤ 5 LN (1 / 3 ,  1 . 50) ,<br><!-- End of picture text -->

_such that every_ **a** 1 _∈A_ clean _has an AP-admissible partner_ **a** 2 _∈A_ clean _, and for each_ **a** 2 _∈A_ clean _:_ (a) _at most LN_ (1 _/_ 3 _,_ 1 _._ 50) _elements_ **a** 1 _∈A_ clean _\ {_ **a** 2 _} have m_ AP( **a** 1 _,_ **a** 2) _divisible by some f ∈S_ bad _;_ 

(b) _at most LN_ (1 _/_ 3 _, −_ 0 _._ 14) _|A_ clean _| elements_ **a** 1 _∈A_ clean _\{_ **a** 2 _} obey |b_ 2 _a_ 1 _− a_ 2 _b_ 1 _| < Eq_<sup>2</sup><sup>_/M_pair</sup><sup>_._</sup> _Proof. Proof of_ (1) _._ By Lemma 2.8(4), there are at most 12(ln _N_ )(ln ln _N_ ) _u_ cap _≤_ 50(ln _N_ )<sup>2</sup> admissible triples ( _k, ℓ, u_ 0). Each contributes _|F_ bad( _yk,ℓ, u_ 0) _| ≤ LN_ (1 _/_ 3 _,_ 1 _._ 46) (Lemma 3.5(2)), and every _f ∈F_ bad( _yk,ℓ, u_ 0) satisfies _f ≤ Q_ 0<sup>_u_0</sup><sup>_/_2</sup> _< N_ , hence _ω_ ( _f_ ) _≤_ log2 _N_ . Since _ω_ ( _N_ ) _≤_ log2 _N_ and _B >_ 3, part (1) follows. 

_Proof of_ (2) _._ Apply Proposition 2.3(1) to the basis ( _q,_ 0) _,_ ( _rq,_ 1) of Λ _q,rq_ to obtain a reduced basis ( _v_ 1 _, v_ 2) in deterministic _O_ ((ln _N_ )<sup>3</sup> ) time and _O_ (ln _N_ ) space, and test non-skewness by checking _∥v_ 1 _∥_<sup>2</sup> 2<sup>_S_</sup> skew<sup>2</sup><sup>_≥q_.When (</sup><sup>_q, rq_) is non-skewed,</sup><sup>_∥v_2</sup><sup>_∥_2</sup><sup>_≤_</sup> _~~√~~_ <u>23</u><sup>_q/∥v_1</sup><sup>_∥_2</sup><sup>_≤_</sup> _~~√~~_ <u>23</u> _~~√~~_ _<u>q S</u>_ skew _≤ EqLN_ (1 _/_ 3 _, −_ 1 _._ 49). The fundamental parallelepiped _P_ := _{θ_ 1 _v_ 1 + _θ_ 2 _v_ 2 : _θi ∈_ [ _−_ 1 _/_ 2 _,_ 1 _/_ 2) _}_ has area _q_ and diameter _≤_ 2 _∥v_ 2 _∥_ 2 _≤_ 2 _EqLN_ (1 _/_ 3 _, −_ 1 _._ 49) =: _ρ_ 0. Comparing the disjoint tiles _x_ + _P_ ( _x ∈_ Λ _q,rq ∩Bq_ ) against the outer and inner _ρ_ 0-neighborhoods of [<sup><u>3</u></sup> 4<sup>_Eq, Eq_]</sup><sup>_×_[</sup><sup><u>1</u></sup> 8<sup>_Eq,_</sup> 4<sup><u>1</u></sup><sup>_Eq_](area</sup> 321<sup>_E_</sup> _q_<sup>2)gives</sup><sup>_|_Λ</sup><sup>_q,r_</sup> _q_<sup>_∩Bq|_=</sup> _E_<sup>2</sup> _E_<sup>2</sup> _E_<sup>2</sup> 32 _<u>qq</u>_<sup>(1 +</sup><sup>_O_(</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_1</sup><sup>_._49)))</sup><sup>_∈_[</sup> 33 _<u>qq</u>_<sup>_,_</sup> 31 _<u>qq</u>_<sup>].</sup> 

Since _Eq < q_ (Lemma 2.8(3)), every _e ∈_ [1 _, Eq_ ] satisfies gcd( _e, q_ ) = 1, so Möbius inversion expresses the primitive count as<sup>∑︁</sup><sup>_E_</sup> _e_ =1<sup>_qµ_(</sup><sup>_e_)</sup><sup>_|_Λ</sup><sup>_q,r_</sup> _q_<sup>_∩_(</sup><sup>_e−_1</sup><sup>_Bq_)</sup><sup>_|_.Put</sup><sup>_E_1:=</sup><sup>_⌊LN_(1</sup><sup>_/_3</sup><sup>_,_1</sup><sup>_/_2)</sup><sup>_⌋_.Summing</sup> _E_<sup>2</sup> 1 _≤ e ≤ E_ 1 by area comparison yields 32 _<u>qq</u>_<sup>(</sup> _π_<sup><u>62</u>+</sup><sup>_O_(</sup><sup>_E_</sup> 1<sup>_−_1)) +</sup><sup>_O_(</sup><sup>_Eqρ_0</sup> _q_<sup>ln</sup><sup>_E_1</sup> ). For _E_ 1 _< e ≤ Eq_ , every ( _a_<sup>_′_</sup> _, b_<sup>_′_</sup> ) = _x_ 1 _v_ 1 + _x_ 2 _v_ 2 _∈_ Λ _q,rq ∩_ ( _e_<sup>_−_1</sup> _Bq_ ) obeys _|xi| ≤_ 2 _Eq/_ ( _e∥vi∥_ 2) by Proposition 2.3(1), contributing at most<sup>∑︁</sup> _e>E_ 1 36 _qeE_<sup><u>2</u></sup> _<u>q</u>_<sup>2+ ∑︁</sup> _e≤Eq e∥_ 4 _vE_ 1 _<u>q∥</u>_ 2<sup>_≪_</sup> _Eqq_<sup>2</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_1</sup><sup>_/_2).Finally,putting</sup><sup>_Ki_:=</sup><sup>_⌊_2</sup><sup>_Eq/∥vi∥_2</sup><sup>_⌋≥_1,</sup> every point of Λ _q,rq ∩Bq_ has _|xi| ≤ Ki_ , and<sup>∏︁</sup> _i_<sup>2</sup> =1<sup>(2</sup><sup>_Ki_+ 1)</sup><sup>_≤_</sup> 25 _qEq_<sup>2</sup> _≤_ 825 _|_ Λ _q,rq ∩Bq|_ . Drawing ( _x_ 1 _, x_ 2) _∼_ Unif([ _−K_ 1 _, K_ 1] _×_ [ _−K_ 2 _, K_ 2]) and accepting iff _x_ 1 _v_ 1 + _x_ 2 _v_ 2 _∈Bq_ yields the exact rejection sampler. 

_Proof of_ (3) _._ Abbreviate _P_ bad := _P_ bad( **a** _, Y_ forb; _y_ 1). If _p ∈_ (<sup><u>1</u></sup> 2<sup>_P_1</sup><sup>_, P_1](</sup><sup>_B≤P_1</sup><sup>_≤y_1)has</sup><sup>_p_∤</sup><sup>_b_</sup> and ( _p, ab_<sup>_−_1</sup> mod _p_ ) skewed, then some ( _u, v_ ) _∈_ Z<sup>2</sup> _\ {_ (0 _,_ 0) _}_ with _∥_ ( _u, v_ ) _∥_ 2 _<_<sup>_~~√~~_</sup> _P_ 1 _/S_ skew _<_<sup>_~~√~~_</sup> _<u>y</u>_ 1 _≤_ 

25 

max( _a, b_ ) satisfies _p |_ ( _ub−va_ ). Because gcd( _a, b_ ) = 1, we have _ub−va̸_ = 0, and _|ub−va| ≤_ 2 _N_<sup>3</sup><sup>_/_2</sup> has at most 2 log2 _N_ prime divisors. Counting ( _u, v_ ) up to sign produces at most 8(log2 _N_ ) _P_ 1 _S_ skew<sup>_−_2skewed</sup> primes in (<sup><u>1</u></sup> 2<sup>_P_1</sup><sup>_, P_1].Adding</sup><sup>_|Q_exc</sup><sup>_|≤LN_(1</sup><sup>_/_3</sup><sup>_,_1</sup><sup>_._49)(note</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_,_1</sup><sup>_._49)</sup><sup>_/B≤LN_(1</sup><sup>_/_3</sup><sup>_, −_16</sup><sup>_._5)),</sup> _ω_ ( _b_ ) _≤_ log2 _N_ , and _ω_ ( _Y_ forb) _≤_ ( _J_<sup>2</sup> + 2 _J_ ) log2 _N ≤_ 4(ln _N_ )(ln ln _N_ )<sup>2</sup> gives _|P_ bad _∩_ (<sup><u>1</u></sup> 2<sup>_P_1</sup><sup>_, P_1]</sup><sup>_|≤_</sup> _P_ 1 _LN_ (1 _/_ 3 _, −_ 0 _._ 95) for all _P_ 1 _∈_ [ _B, y_ 1]. Dyadic summation over ( _B, y_ 1] yields<sup>∑︁</sup> _p∈P_ bad<sup>_p−_1</sup><sup>_≤_</sup> 2(log2 _y_ 1 + 1) _LN_ (1 _/_ 3 _, −_ 0 _._ 95) _≤ LN_ (1 _/_ 3 _, −_ 0 _._ 94). Now set _m_<sup>_′_</sup> := _m_ AP _/g_ AP and _z_ 0<sup>_′_:=</sup><sup>_z_0</sup><sup>_/g_AP(gcd(</sup><sup>_z_</sup> 0<sup>_′, m′_) = 1).Suppose</sup><sup>_|t| ≤R_,</sup><sup>_n_:=</sup><sup>_z_0 +</sup><sup>_m_AP</sup><sup>_t_=</sup> _m_ 1 _p_ 1 _· · · p_ 4 _u_ 0 _−_ 1, and some _p ∈P_ bad divides _n_ . Then _g_ AP _| m_ 1 (since _g_ AP _≤ y_ 1<sup>3</sup><sup>_/_10</sup> _<_<sup><u>1</u></sup> 2<sup>_y_1;set</sup> _m_<sup>_′_</sup> 1<sup>:=</sup><sup>_m_1</sup><sup>_/g_AP),</sup><sup>_p_∤</sup><sup>_g_AP(as</sup><sup>_p>B≥g_AP),and</sup><sup>_p_∤</sup><sup>_m′_(as</sup><sup>_p|_(</sup><sup>_n/g_AP)andgcd(</sup><sup>_n/g_AP</sup><sup>_, m′_)=1).</sup> Either (A) _p_ = _pi_ for some 1 _≤ i ≤_ 4 _u_ 0 _−_ 1, or (B) _p | m_<sup>_′_</sup> 1<sup>:</sup> 

- _Case_ (A) _._ Multiplying by 4 _u_ 0 _−_ 1 to place _p_ = _p_ 4 _u_ 0 _−_ 1 (note 4 _u_ 0 _−_ 1 _− u_<sup>_′_</sup> _≥_ 2 _u_ 0 _−_ 1 _≥_ 19) and repeating the proof of Lemma 3.5(4)(b) with _N_ 1 = _m_<sup>_′_</sup> 1<sup>_p_1</sup><sup>_· · · pu′_foreachfixed</sup> ( _pu′_ +1 _, . . . , p_ 4 _u_ 0 _−_ 2) _∈P_ ( _y_ 1)<sup>4</sup><sup>_u_0</sup><sup>_−_2</sup><sup>_−u′_</sup> and _p_ 4 _u_ 0 _−_ 1 _∈P_ bad _∩P_ ( _y_ 1) contributes at most (4 _u_ 0 _−_ 1)<sup>2(</sup> (4<sup>_u_</sup> _u_<sup>_′_</sup><sup><u>+</u></sup> 0)!<sup>1)!</sup><sup>_ZP_(</sup><sup>_y_1)4</sup><sup>_u_0</sup><sup>_−_2</sup><sup>_−u′_∑︁</sup> _p∈P_ bad<sup>_p−_1to</sup> (2 _R_ +1)(41 _u_ 0)! ∑︁ _Rt_ = _−R_<sup>.</sup> 

- _Case_ (B) _._ Put _m_<sup>_′′_</sup> 1<sup>:=</sup><sup>_m′_</sup> 1<sup>_/p_,</sup><sup>_N_</sup> 1<sup>_′′_:=</sup><sup>_m′′_</sup> 1<sup>_p_1</sup><sup>_· · · pu′_,and</sup><sup>_P ′_:=</sup><sup>_pu′_+1</sup><sup>_· · · p_4</sup><sup>_u_</sup> 0<sup>_−_1,so</sup><sup>_n_=</sup><sup>_g_AP</sup><sup>_pN_</sup> 1<sup>_′′P ′_</sup> with _g_ AP _pN_ 1<sup>_′′_=</sup><sup>_m_1</sup><sup>_p_1</sup><sup>_· · · pu′>_(</sup><sup>_y_1</sup><sup>_/_2)</sup><sup>_u′_+1.</sup> Fix _p ∈P_ bad and ( _pu′_ +1 _, . . . , p_ 4 _u_ 0 _−_ 1) with gcd( _P_<sup>_′_</sup> _, m_<sup>_′_</sup> ) = 1 and _P_<sup>_′_</sup> _<_<sup><u>3</u></sup> 2<sup>_z_0(</sup><sup>_y_1</sup><sup>_/_2)</sup><sup>_−_(</sup><sup>_u′_+1).Since</sup><sup>_p_∤</sup><sup>_m′_and</sup> _m_ AP _<u>HpP</u>_<sup>_<u>′</u>≥H_</sup> 3<sup><u>(</u></sup> _m_<sup>_<u>y</u>_</sup><sup><u>1</u></sup> AP<sup>_<u>/</u>_2</sup> _z_<sup><u>)</u></sup> 0<sup>_u′·_</sup><sup>_<u>y</u>_</sup> _p_<sup><u>1</u></sup><sup>_≥_2,</sup><sup>_N_</sup> 1<sup>_′′_</sup> lies in an interval of length _g_ AP _<u>HpP</u>_<sup>_<u>′</u>_andinthesingleresidueclass</sup><sup>_z_</sup> 0<sup>_′_(</sup><sup>_pP ′_)</sup><sup>_−_1(mod</sup><sup>_m′_),leaving</sup> _<u>H</u>_ <u>3</u> _<u>R</u>_ 

- at most _m_ AP _pP_<sup>_<u>′</u>_+ 1</sup><sup>_≤_</sup> _pP_<sup>_<u>′</u>_choicesof</sup><sup>_N_</sup> 1<sup>_′′_,eachgivingatmost(</sup><sup>_u′_+ 1)!representationsof</sup> _g_ AP _pN_ 1<sup>_′′_=</sup><sup>_m_1</sup><sup>_p_1</sup><sup>_· · · pu′_.Summingcontributesatmost2(</sup> (4<sup>_u_</sup> _u_<sup>_′_</sup><sup><u>+</u></sup> 0)!<sup>1)!</sup><sup>_ZP_(</sup><sup>_y_1)4</sup><sup>_u_0</sup><sup>_−_1</sup><sup>_−u′_∑︁</sup> _p∈P_ bad<sup>_p−_1.</sup> 

Adding Cases (A) and (B) and applying Lemma 3.5(3), ( _u_<sup>_′_</sup> + 1)! 2<sup>_u′_</sup> _≤_ (3( _u_<sup>_′_</sup> + 1))<sup>_u′_</sup> , and 80 _u_<sup>3</sup> 0<sup>_/_2</sup> (2 ln _y_ 1) _≪ LN_ (1 _/_ 3 _,_ 0 _._ 01) proves (3). 

_Proof of_ (4) _: sublattice bound and pruning to A_<sup>0</sup> clean<sup>_._Because</sup><sup>**a**</sup> 0<sup>_∗, . . . ,_</sup><sup>**a**</sup> _r_<sup>_∗_</sup> _−_ 1<sup>_∈_[1</sup><sup>_, N_]2arepairwise</sup> distinct and primitive, each _|b_<sup>_∗_</sup> _t_ 1<sup>_a∗_</sup> _t_ 2<sup>_−a∗_</sup> _t_ 1<sup>_b∗_</sup> _t_ 2<sup>_|_liesin[1</sup><sup>_,_2</sup><sup>_N_2],giving</sup><sup>_R_anc</sup><sup>_∈_[1</sup><sup>_, Nr_2].Also</sup><sup>_a ≤Eq< a_</sup> _t_<sup>_∗_</sup> _E_<sup>2</sup> forces ∆ _t_ ( **a** ) _≥_ 1. Put _A_ 0 := _{_ ( _a, b_ ) _∈_ Λ _q,rq ∩Bq_ : gcd( _a, b_ ) = 1 _}_ ; by (2), _|A_ 0 _| ≥_ 60 _<u>qq</u>_<sup>_≥LN_(1</sup><sup>_/_3</sup><sup>_,_3</sup><sup>_._99).</sup> Take any _m ∈_ N with gcd( _m, q_ ) = 1 and any ( _u, v_ ) _∈_ Z<sup>2</sup> satisfying gcd( _u, v, p_ ) = 1 for every _p | m_ , and let ( _w_ 1 _, w_ 2) be a reduced basis of Λ<sup>_′_</sup> := _{_ ( _a, b_ ) _∈_ Λ _q,rq_ : _ua ≡ vb_ (mod _m_ ) _}_ (det Λ<sup>_′_</sup> = _qm_ ). Every ( _a, b_ ) = _z_ 1 _w_ 1 + _z_ 2 _w_ 2 _∈_ Λ<sup>_′_</sup> _∩A_ 0 obeys gcd( _z_ 1 _, z_ 2) = 1 and _|zi| ≤_ 2 _Eq/∥wi∥_ 2 (Proposition 2.3(1)). Since _Bq ⊂_ (0 _, ∞_ )<sup>2</sup> contains at most one of _±_ ( _z_ 1 _w_ 1 + _z_ 2 _w_ 2), _z_ 2 = 0 leaves at most one of _±w_ 1, while _z_ 2 _̸_ = 0 restricts to 1 _≤ z_ 2 _≤⌊_ 2 _Eq/∥w_ 2 _∥_ 2 _⌋_ (requiring _⌊_ 2 _Eq/∥w_ 1 _∥_ 2 _⌋≥⌊_ 2 _Eq/∥w_ 2 _∥_ 2 _⌋≥_ 1), contributing at most (2 _⌊_ 2 _Eq/∥w_ 1 _∥_ 2 _⌋_ +1) _⌊_ 2 _Eq/∥w_ 2 _∥_ 2 _⌋≤ ∥w_ 112 _∥_ 2 _E∥wq_<sup>2</sup> 2 _∥_ 2<sup>_≤_</sup> 12 _qmEq_<sup>2</sup><sup>_<_</sup> 20 _qmEq_<sup>2points.Moreover,</sup> if _m > Eq_<sup>2</sup><sup>_/q_(inparticular</sup><sup>_m>H_0),anytwopoints(</sup><sup>_a, b_)</sup><sup>_,_(</sup><sup>_a′, b′_)</sup><sup>_∈_Λ</sup><sup>_′ ∩A_0obey</sup><sup>_qm|_(</sup><sup>_ab′ −a′b_)</sup> with _|ab_<sup>_′_</sup> _− a_<sup>_′_</sup> _b| <_ 4<sup><u>1</u></sup><sup>_E_</sup> _q_<sup>2</sup><sup>_< qm_,forcing(</sup><sup>_a, b_) = (</sup><sup>_a′, b′_).Thus</sup> 



<!-- Start of picture text -->
| Λ ′ ∩A 0 | ≤ 20 qm E q 2 + 1 ( ∀m ≥ 1) , and | Λ ′ ∩A 0 | ≤ 1 ( ∀m > Eq 2 /q ) . (3.2)<br><!-- End of picture text -->

We now bound _|A_ 0 _\ A_<sup>0</sup> clean<sup>_|_using(3.2):</sup> 

- _Coprimality to N :_ Each prime _p | N_ obeys _p > B > H_ 0 and _p̸_ = _q_ , deleting at most _ω_ ( _N_ ) _≤_ log2 _N_ points with gcd( _ag_ 1 _− bg_ 0 _, N_ ) _>_ 1. 

- _Condition_ (i) _:_ If _a_<sup>_∗_</sup> _t_<sup>_/b∗_</sup> _t_<sup>_≥_9, then</sup><sup>_a∗_</sup> _t_<sup>_b−b∗_</sup> _t_<sup>_a ≥a∗_</sup> _t_<sup>(</sup><sup><u>1</u></sup> 8<sup>_−_</sup><sup><u>1</u></sup> 9<sup>)</sup><sup>_Eq> a_</sup> _t_<sup>_∗Eq/M_wedon all of</sup><sup>_Bq_.If</sup><sup>_a_</sup> _t_<sup>_∗/b∗_</sup> _t_<sup>_<_</sup> 9, then _M_ wed∆ _t_ ( **a** ) _< a_<sup>_∗_</sup> _t_<sup>_Eq_confines(</sup><sup>_a, b_)</sup><sup>_∈Bq_(</sup><sup>_b ∈_[</sup><sup><u>1</u></sup> 8<sup>_Eq,_</sup> 4<sup><u>1</u></sup><sup>_Eq_])to</sup><sup>_|a −_(</sup><sup>_a_</sup> _t_<sup>_∗/b∗_</sup> _t_<sup>)</sup><sup>_b| <_9</sup><sup>_Eq/M_wed,</sup> whose _ρ_ 0-neighborhood has area _≤ M_ 3 _E_ wed _<u>q</u>_<sup>2,deletingatmost</sup> _qM_ 3 _rE_ wed _<u>q</u>_<sup>2</sup><sup>_≤e−_44(ln ln</sup><sup>_N_)2</sup><sup>_|A_0</sup><sup>_|_points.</sup> 

26 

- _Difference A_ alg _\ A_ clean<sup>0</sup><sup>_:_Eachprime</sup><sup>_p_dividingsome</sup><sup>_f∈S_badsatisfies</sup><sup>_p̸_=</sup><sup>_q_(as</sup><sup>_q∈Q/_exc)</sup> and _p_<sup>_eH_0(</sup><sup>_p_)+1</sup> _> H_ 0 _> Eq_<sup>2</sup><sup>_/q_,deletingatmost1pointper(</sup><sup>_t, p_)andgiving</sup><sup>_|A_alg</sup><sup>_\ A_</sup> clean<sup>0</sup><sup>_|≤_</sup> _r_ (log2 _N_ ) _|S_ bad _| ≤ LN_ (1 _/_ 3 _,_ 1 _._ 50). 

- _Condition_ (iii<sup>_′_</sup> ) _:_ If the product for _t_ exceeds _K_ 0, its shortest prime-power prefix exceeding _K_ 0 is a powerful integer _s ∈_ ( _K_ 0 _, K_ 0 _H_ 0] (since _p_<sup>2</sup> _≤ H_ 0 = _⇒ eH_ 0( _p_ ) _≥_ 2) dividing ∆ _t_<sup>_′_(</sup><sup>**a**),</sup> with all prime factors _≤ H_ 0<sup>1</sup><sup>_/_2</sup> _< B < q_ (so gcd( _s, q_ ) = 1). Every powerful integer has the form _u_<sup>2</sup> _v_<sup>3</sup> , so # _{s ≤ X_ : _s_ powerful _} ≤ ζ_ (3 _/_ 2) _X_<sup>1</sup><sup>_/_2</sup> _≤_ 3 _X_<sup>1</sup><sup>_/_2</sup> , and Abel summation gives ∑︁ _s>K_ 0 powerful<sup>_s−_1</sup><sup>_≤_6</sup><sup>_K_</sup> 0<sup>_−_1</sup><sup>_/_2</sup> . By (3.2), at most _r_ ( 120 _Eq_<sup>2</sup> + 3( _K_ 0 _H_ 0)<sup>1</sup><sup>_/_2</sup> ) _≤ e_<sup>_−_78(ln ln</sup><sup>_N_)2</sup> _|A_ 0 _| qK_ 0<sup>1</sup><sup>_/_2</sup> 

- points fail (iii<sup>_′_</sup> ) (as ( _K_ 0 _H_ 0)<sup>1</sup><sup>_/_2</sup> _≤ LN_ (1 _/_ 3 _,_ 2 _._ 11) _≪|A_ 0 _|_ ). 

- _Condition_ (ii) _:_ Fix 0 _≤ t < r_ and _Y ∈{yt_<sup>_∗, R_anc</sup><sup>_}_(</sup><sup>_ω_(</sup><sup>_Y_)</sup><sup>_≤_(ln ln</sup><sup>_N_)2 log</sup> 2<sup>_N≤_(ln</sup><sup>_N_)2).</sup> Removing all **a** _∈A_ 0 with some _p | Y_ , _p > K_ 0 ( _p̸_ = _q_ ) dividing ∆<sup>_′_</sup> _t_<sup>(</sup><sup>**a**)deletesatmost</sup> _ω_ ( _Y_ )( 20 _qKE_ 0 _<u>q</u>_<sup>2+ 1)</sup><sup>_≤e−_150(ln ln</sup><sup>_N_)2</sup><sup>_|A_0</sup><sup>_|_points;removingthosewith</sup><sup>_peH_0(</sup><sup>_p_)+1</sup><sup>_|_∆</sup> _t_<sup>_′_(</sup><sup>**a**)forsome</sup> _p ≤ K_ 0 deletes at most _K_ 0 _≪ e_<sup>_−_150(ln ln</sup><sup>_N_)2</sup> _|A_ 0 _|_ points. On all remaining points obeying (iii<sup>_′_</sup> ), the powerful part of gcd(∆<sup>_′_</sup> _t_<sup>(</sup><sup>**a**)</sup><sup>_, Y_) is at most</sup><sup>_K_0</sup><sup>_≤_exp(</sup><sup><u>1</u></sup> 4<sup>(ln</sup><sup>_N_)1</sup><sup>_/_4).Put</sup><sup>_PY_:=</sup><sup>_{p_:</sup><sup>_p | Y,p ≤_</sup> _K_ 0 _}_ (all _< B < q_ ), _S_ ( **a** ) :=<sup>∑︁</sup> _p∈PY_<sup>(ln</sup><sup>_p_)</sup><sup>**1**</sup> _p|_ ∆ _t_ ( **a** )<sup>,and</sup><sup>_m_:=</sup><sup>_⌈_200 ln ln</sup><sup>_N⌉_(so</sup><sup>_K_</sup> 0<sup>_m≪|A_0</sup><sup>_|_).</sup> Grouping tuples ( _p_ 1 _, . . . , pm_ ) _∈PY_<sup>_m_bytheirset</sup><sup>_Q⊆PY_of</sup><sup>_k_:=</sup><sup>_|Q|∈{_1</sup><sup>_, . . . , m}_distinct</sup> primes (at most _k_<sup>_m_</sup> tuples per _Q_ , each imposing _sQ_ :=<sup>∏︁</sup> _p∈Q_<sup>_p|_∆</sup><sup>_t_(</sup><sup>**a**)withgcd(</sup><sup>_sQ, q_) = 1,</sup> which holds for at most<sup><u>1201</u></sup> _sQ_<sup>_|A_0</sup><sup>_|_pointsof</sup><sup>_A_0by(3.2))andnoting</sup><sup>_AY_:=∑︁</sup> _p∈PY_ ln _pp ≤_ ∑︁ _p≤_ (ln _N_ )<sup>3ln</sup> _p_<sup>_<u>p</u>_+</sup><sup>_ω_(</sup><sup>_Y_)</sup><sup><u>3 ln ln</u></sup> (ln _N_ )<sup>_<u>N</u>_</sup><sup><u>3</u></sup><sup>_≤_7 ln ln</sup><sup>_N<_ln</sup><sup>_K_0,weobtain</sup> 



<!-- Start of picture text -->
1 m<br>|A 0 | a ∑︂ ∈A 0 S ( a ) m ≤ 1201 k ∑︂=1(ln  K 0) m−k k m A kY k ! ≤ 1201( m  ln  K 0) meAY /  ln  K 0 ≤ 3603( m  ln  K 0) m.<br><!-- End of picture text -->

Since _m_ ln _K_ 0 _≤_ 4 _·_ 10<sup>4</sup> (ln ln _N_ )<sup>3</sup> _≤_<sup><u>1</u></sup> 2<sup>(ln</sup><sup>_N_)1</sup><sup>_/_4(ln</sup><sup>_N_)</sup><sup>_−_1</sup><sup>_/_5,Markov’sinequalitybounds#</sup><sup>_{_</sup><sup>**a**</sup><sup>_∈_</sup> _A_ 0 : _S_ ( **a** ) _>_<sup><u>1</u></sup> 2<sup>(ln</sup><sup>_N_)1</sup><sup>_/_4</sup><sup>_}_by3603(ln</sup><sup>_N_)</sup><sup>_−m/_5</sup><sup>_|A_0</sup><sup>_|≤e−_39(ln ln</sup><sup>_N_)2</sup><sup>_|A_0</sup><sup>_|_,and</sup><sup>_S_(</sup><sup>**a**)</sup><sup>_≤_</sup><sup><u>1</u></sup> 2<sup>(ln</sup><sup>_N_)1</sup><sup>_/_4</sup> implies (ii). 

Summing these five bounds yields _|A_ 0 _\ A_<sup>0</sup> clean<sup>_| ≤e−_35(ln ln</sup><sup>_N_)2</sup><sup>_|A_0</sup><sup>_|_.</sup> _Proof of_ (4) _: AP-admissible partners and final pruning._ Fix **a** 2 _∈A_<sup>0</sup> clean<sup>andput</sup><sup>_V_:=</sup> _{_ **a** 0<sup>_∗, . . . ,_</sup><sup>**a**</sup> _r_<sup>_∗_</sup> _−_ 1<sup>_,_</sup><sup>**a**2</sup><sup>_}_(</sup><sup>_V_</sup> := _r_ + 1 _≤_ ln ln _N_ ). The wedge _|b_ 2 _a_ 1 _− a_ 2 _b_ 1 _| < Eq_<sup>2</sup><sup>_/M_pairrestricts</sup> ( _a_ 1 _, b_ 1) _∈Bq_ to _|a_ 1 _−_ ( _a_ 2 _/b_ 2) _b_ 1 _| <_ 8 _Eq/M_ pair, hitting at most _qM_ 9 _E_ pair _<u>q</u>_<sup>2</sup><sup>_≤_</sup> 2<sup><u>1</u></sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_0</sup><sup>_._14)</sup><sup>_|A_</sup> clean<sup>0</sup><sup>_|_</sup> points (and symmetrically when **a** 1 is fixed). 

Now suppose some _f ∈S_ bad divides _m_ AP( **a** 1 _,_ **a** 2) for **a** 1 _∈A_<sup>0</sup> clean<sup>_\{_</sup><sup>**a**2</sup><sup>_}_.</sup> Since _q ∈Q/_ exc, the integer _f_<sup>_′′_</sup> := _f/_ gcd( _f,_ 3) _≥_<sup><u>1</u></sup> 3<sup>(</sup><sup>_B_0</sup><sup>_._99)3</sup><sup>_/_5</sup><sup>_≥LN_(1</sup><sup>_/_3</sup><sup>_,_10</sup><sup>_._6)satisfiesgcd(</sup><sup>_f′′, q_)=1anddivides</sup> (︁∏︁ _tr_ =0 _−_ 1<sup>∆</sup> _t_<sup>_′_(</sup><sup>**a**1)</sup> )︁ _·_ ( _|b_ 2 _a_ 1 _− a_ 2 _b_ 1 _|/q_ ). Define _f ♭_ := ∏︁ _p_<sup>_α_</sup> _∥f_<sup>_′′ p⌈α/V ⌉_.Foreachprimepower</sup><sup>_pα∥f′′_,</sup> pigeonhole picks some _v ∈V_ with _p_<sup>_⌈α/V ⌉_</sup> _| |bva_ 1 _− avb_ 1 _|_ . 

- If _f_<sup>_♭_</sup> _> H_ 0, then either some _p_<sup>_β_</sup> _∥ f_<sup>_♭_</sup> exceeds _H_ 0 _> Eq_<sup>2</sup><sup>_/q_(hittingatmost</sup><sup>_V_points</sup><sup>**a**1</sup><sup>_∈A_0</sup> by (3.2)), or a prime-power prefix _f_ 0<sup>_♭| f♭_liesin(</sup><sup>_H_0</sup><sup>_, H_</sup> 0<sup>2].Inthelattercase,</sup><sup>_ω_(</sup><sup>_f_</sup> 0<sup>_♭_)</sup><sup>_≤_26 Υ(</sup><sup>_N_),</sup> so there are at most _V_<sup>_ω_(</sup><sup>_f_</sup> 0<sup>_♭_)</sup> = _LN_ (1 _/_ 3 _, o_ (1)) maps _{p | f_ 0<sup>_♭} →V_.BytheChineseremainder</sup> theorem, each map imposes one congruence modulo _f_ 0<sup>_♭>H_0</sup><sup>_>E_</sup> _q_<sup>2</sup><sup>_/q_coprimeto</sup><sup>_q_,hitting</sup> at most 1 point **a** 1 _∈A_ 0 by (3.2). Summing over _|S_ bad _| ≤ LN_ (1 _/_ 3 _,_ 1 _._ 48) yields at most _LN_ (1 _/_ 3 _,_ 1 _._ 50) elements **a** 1. 

- We claim _f_<sup>_♭_</sup> _≤ H_ 0 is impossible on _A_<sup>0</sup> clean<sup>.Foreachprime</sup><sup>_p | f′′_and0</sup><sup>_≤t < r_,put</sup><sup>_γt_(</sup><sup>_p_) :=</sup> _vp_ (gcd( _f_<sup>_′′_</sup> _,_ ∆ _t_<sup>_′_(</sup><sup>**a**1))),anddefinetheunit-exponentindexset</sup><sup>_S_1(</sup><sup>_p_) :=</sup><sup>_{_0</sup><sup>_≤t < r_:</sup><sup>_γt_(</sup><sup>_p_) = 1</sup><sup>_}_.</sup> 

27 

By definition of _A_<sup>0</sup> clean<sup>,wehave</sup><sup>_pγt_(</sup><sup>_p_)</sup><sup>_≤H_0forall</sup><sup>_p_and</sup><sup>_t_.Partitiontheprime-powerfactors</sup> of<sup>∏︁</sup><sup>_r_</sup> _t_ =0<sup>_−_1gcd(</sup><sup>_f′′,_∆</sup> _t_<sup>_′_(</sup><sup>**a**1))intothreedisjointclasses:</sup> 

- (a) factors with _γt_ ( _p_ ) _≥_ 2: here _p_<sup>2</sup> _≤ H_ 0, so by condition (iii<sup>_′_</sup> ) they multiply to at most _K_ 0 for each _t_ , hence _≤ K_ 0<sup>_r_intotal;</sup> 

- (b) factors with _γt_ ( _p_ ) = 1 and _|S_ 1( _p_ ) _| ≥_ 2: choosing two distinct indices _t_ 1 _< t_ 2 in _S_ 1( _p_ ) gives _p |_ ∆<sup>_′_</sup> _t_ 1<sup>(</sup><sup>**a**1)and</sup><sup>_p |_∆</sup><sup>_′_</sup> _t_ 2<sup>(</sup><sup>**a**1),whichwithgcd(</sup><sup>_a_1</sup><sup>_, b_1) = 1forces</sup><sup>_p |_(</sup><sup>_b∗_</sup> _t_ 1<sup>_a∗_</sup> _t_ 2<sup>_−a∗_</sup> _t_ 1<sup>_b∗_</sup> _t_ 2<sup>)</sup><sup>_| R_anc;</sup> hence by condition (ii) these primes multiply to at most _E_ gcd for each _t_ , giving _≤ E_ gcd<sup>_r_</sup> in total; 

- (c) factors with _γt_ ( _p_ ) = 1 and _|S_ 1( _p_ ) _|_ = 1: each such prime _p | f_<sup>_′′_</sup> occurs at a unique index _t_ and contributes _p_<sup>1</sup> _| f_<sup>_♭_</sup> , so their product divides _f_<sup>_♭_</sup> . 

Together with _|b_ 2 _a_ 1 _− a_ 2 _b_ 1 _|/q ≤ LN_ (1 _/_ 3 _,_ 4 _._ 01), this gives 



<!-- Start of picture text -->
f ′′ ≤ ∏︂ gcd(︁ f ′′,  ∆ t′ ( a 1) )︁ · |b 2 a 1  − a 2 b 1 |<br>(︄ rt =0 − 1 )︄ q<br>≤ f ♭ K 0 r E gcd r LN (1 / 3 ,  4 . 01)  ≤ LN (1 / 3 ,  8 . 25)  < LN (1 / 3 ,  10 . 6)  ≤ f ′′,<br><!-- End of picture text -->

a contradiction. 

Finally, summing (a) over all **a** 2 _∈A_<sup>0</sup> clean<sup>showsthatatmost</sup><sup>_|A_</sup> clean<sup>0</sup><sup>_|LN_(1</sup><sup>_/_3</sup><sup>_,_1</sup><sup>_._50)ordered</sup> pairs ( **a** 1 _,_ **a** 2) with **a** 1 _̸_ = **a** 2 have _m_ AP( **a** 1 _,_ **a** 2) divisible by some _f ∈S_ bad. Define _A_ clean as the set of **a** 1 _∈A_<sup>0</sup> clean<sup>forwhichatmost</sup><sup><u>1</u></sup> 4<sup>_|A_</sup> clean<sup>0</sup><sup>_|_choicesof</sup><sup>**a**2</sup><sup>_∈A_0</sup> clean<sup>_\ {_</sup><sup>**a**1</sup><sup>_}_failthiscondition.</sup> Markov’s inequality yields _|A_<sup>0</sup> clean<sup>_\ A_clean</sup><sup>_| ≤_4</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_,_1</sup><sup>_._50),so</sup><sup>_|A_alg</sup><sup>_\ A_clean</sup><sup>_| ≤_5</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_,_1</sup><sup>_._50)and</sup> _|A_ clean _| ≥_ (1 _− e_<sup>_−_34(ln ln</sup><sup>_N_)2</sup> ) _|A_ 0 _|_ . Every **a** 1 _∈A_ clean therefore has at least _|A_<sup>0</sup> clean<sup>_| −_1</sup><sup>_−_</sup><sup><u>1</u></sup> 4<sup>_|A_</sup> clean<sup>0</sup><sup>_| −_</sup> _LN_ (1 _/_ 3 _, −_ 0 _._ 14) _|A_<sup>0</sup> clean<sup>_| −_4</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_,_1</sup><sup>_._50)</sup><sup>_>_</sup><sup><u>1</u></sup> 2<sup>_|A_clean</sup><sup>_| ≥_1AP-admissiblepartnersinside</sup><sup>_A_clean.</sup> 

## **4 Discrete Laplace Polynomial Coupling, Concentration, and Path Telescoping** 

This section builds the randomized two-field polynomial ensemble and proves that a single random pair ( _f_ 1 _, f_ 2) supports full prime-ideal descent across the geometric ladder _Y_ 0 _> Y_ 1 _> · · · > YJ_ = _B_ . We first define the mod-3-pinned discrete Laplace law and establish its exact layer-cake LLL sampler, mod- _N_ evaluation decoupling, and multiplicative shift invariance (Lemma 4.2). We next prove Level-0 rational smoothing (Lemma 4.3) and local second-moment concentration at every descent depth (Lemma 4.4). Finally, we specify the bounded-budget subroutine `DescentTree` (Definition 4.5) and propagate local concentration globally by smoothness-cancelling backward path telescoping (Lemma 4.6). 

**Definition 4.1** (Mod-3-pinned mod- _N_ polynomial lattice and discrete Laplace law) **.** Let _N ≥ N_ 0 have no prime factors _≤ B_ . Fix _g_ 0 _, g_ 1 _∈_ [ _G,_ 2 _G_ ] _∩_ Z with gcd( _g_ 0 _, g_ 1) = gcd( _g_ 0 _g_ 1 _,_ 3 _N_ ) = 1, and fix a monic irreducible polynomial _h_ 0( _X_ ) = _X_<sup>_d_</sup> +<sup>∑︁</sup><sup>_d_</sup> _i_ =0<sup>_−_1</sup><sup>_h_¯</sup><sup>_iXi∈_F3[</sup><sup>_X_](¯</sup><sup>_hi∈{_0</sup><sup>_,_1</sup><sup>_,_2</sup><sup>_}_,</sup><sup>_h_¯</sup><sup>_d_:= 1).</sup> 

(1) Set _c_ ¯ := ( _h_<sup>¯</sup> 0 _, . . . , h_<sup>¯</sup> _d−_ 1 _, M_ + 3 _W_ + 1) _∈_ Z<sup>_d_+1</sup> . For _c_ ˜ = ( _c_ ˜0 _, . . . ,_ ˜ _cd_ ) _∈_ Z<sup>_d_+1</sup> , set _c_ ( _c_ ˜) := _c_ ¯ + 3 _c_ ˜ and define the homogeneous degree- _d_ binary form _fc_ ˜( _X, Y_ ) :=<sup>∑︁</sup><sup>_d_</sup> _i_ =0<sup>_ci_(˜</sup><sup>_c_)</sup><sup>_XiYd−i∈_Z[</sup><sup>_X, Y_].</sup> 

(2) Let _mN ∈{_ 0 _, . . . , N −_ 1 _}_ satisfy _g_ 1 _mN ≡ g_ 0 (mod _N_ ), and let _rN ∈{_ 0 _, . . . , N −_ 1 _}_ satisfy 3 _g_ 1<sup>_drN≡−f_</sup><sup>**0**(</sup><sup>_g_0</sup><sup>_, g_1)(mod</sup><sup>_N_)(well-definedsincegcd(3</sup><sup>_g_1</sup><sup>_, N_) = 1).Define</sup> 



<!-- Start of picture text -->
d<br>L ˜︁ N := c ˜  ∈ Z d +1 : ∑︂ c ˜ im i N ≡ rN (mod N ) , B ˜︁ := (Z  ∩ [ −W, W ]) d +1 ,<br>{︃ }︃<br>i =0<br><!-- End of picture text -->

28 



<!-- Start of picture text -->
B ˜︁core := {︂ c ˜  ∈ B ˜︁ :  ∥c ˜ ∥ 1 ≤ 1 4 W }︂ , B ˜︁mid := {︂ c ˜  ∈ B ˜︁ :  ∥c ˜ ∥ 1 ≤ 1 2 W }︂ .<br><!-- End of picture text -->

- _B_<sup>.</sup> For any nonempty sub- 

- (3) Put _α_ Lap := Λ0 _/W >_ 0 and _G_ Lap( _c_ ˜) := exp( _−α_ Lap _∥c_ ˜ _∥_ 1) **1** _c_ ˜ _∈_ ˜︁ set _U ⊆ B_<sup>˜︁</sup> , set _Z_ 0( _U_ ) :=<sup>∑︁</sup> _c_ ˜ _∈U_<sup>_G_Lap(</sup><sup>_c_˜)andletP0(</sup><sup>_·|U_)denotetheprobabilitymeasure</sup> _Z_ 0( _U_ )<sup>_−_1</sup> _G_ Lap(˜ _c_ ) **1** _c_ ˜ _∈U_ . Write P0 := P0( _· | B_<sup>˜︁</sup> ) and PLap := P0( _· | L_<sup>˜︁</sup> _N ∩ B_<sup>˜︁</sup> ). 

- **Lemma 4.2** (Exact layer-cake sampler, mod- _N_ fiber decoupling, and Laplace sub-averaging) **.** _Assume the notation and hypotheses of Definition 4.1_ ( _N ≥ N_ 0) _._ 

- (1) Algebraic and Archimedean properties. _Every c_ ˜ _∈ L_<sup>˜︁</sup> _N ∩ B_<sup>˜︁</sup> _satisfies fc_ ˜( _g_ 0 _, g_ 1) _≡_ 0 (mod _N_ ) _, fc_ ˜( _X, Y_ ) _≡ X_<sup>_d_</sup> +<sup>∑︁</sup><sup>_d_</sup> _i_ =0<sup>_−_1</sup><sup>_h_¯</sup><sup>_iXiYd−i_(mod3)</sup><sup>_,fc_˜</sup><sup>_isirreducibleover_Q</sup><sup>_,_3∤</sup><sup>_fc_˜(</sup><sup>_a, b_)</sup><sup>_forevery_</sup> _primitive pair_ ( _a, b_ ) _∈_ Z<sup>2</sup> _, cd_ ( _c_ ˜) _∈_ [ _M_ + 1 _, M_ (1 + 2 _Kξ_<sup>_−_1)]</sup><sup>_withcd_(</sup><sup>_c_˜)</sup><sup>_≡_1(mod3)</sup><sup>_,andfor_</sup> _every q ∈_ ( _B, Q_ 0] _and_ ( _a, b_ ) _∈Bq,_ 



<!-- Start of picture text -->
Ma d (︁ 1  − Kξ − 1 )︁ ≤ fc ˜( a, b )  ≤ Mad (︁1 + 2 Kξ− 1)︁ .<br><!-- End of picture text -->

- (2) Polynomial-time sampler and global tails. _There is a uniform zero-error Las Vegas Turing machine outputting c_ ˜ _∈ L_<sup>˜︁</sup> _N ∩ B_<sup>˜︁</sup> _with law_ Palg _obeying d_ TV(Palg _,_ PLap) _≤ LN_ (2 _/_ 3 _, −_ 1 _/_ 2) _in expected time and deterministic space_ (ln _N_ )<sup>_O_(1)</sup> _. Capping its inner LLL-box rejection loop at ⌈_ 10( _L_<sup>ˆ︁</sup> 1 + 1)<sup>2</sup> _⌉ proposals_ ( _and each coordinate uniform draw at ⌈_ 10( _L_<sup>ˆ︁</sup> 1 + 1)<sup>2</sup> _⌉ attempts_ ) _runs in deterministic_ (ln _N_ )<sup>_O_(1)</sup> _time and fails with probability ≤ e_<sup>_−_5(ln</sup><sup>_N_)2</sup> _. Moreover,_ 



<!-- Start of picture text -->
P0(︁˜︁ B \ B ˜︁core)︁ ≤ LN (1 / 3 , − 5 / 2) , PLap(︁˜︁ B \ B ˜︁core)︁ ≤ LN (1 / 3 , − 5 / 2) ,<br>PLap(︂ ∥c ˜ ∥∞ > 5 8 W )︂ ≤ LN (1 / 3 , − 5) .<br><!-- End of picture text -->

- (3) Fiber tail, mod- _N_ decoupling, and expectation transfer. _Let_ 0 _≤ R ≤⌈J/_ 2 _⌉_ + 3 _, and let_ **v** 1 _, . . . ,_ **v** _R ∈_ Z<sup>2</sup> _be pairwise non-collinear primitive pairs satisfying vs,_ 1 _≥_ 3 _vs,_ 2 _≥_ 3 _,_ ∏︁ _Rs_ =1<sup>(2</sup><sup>_vs,_1)</sup><sup>_≤LN_(2</sup><sup>_/_3</sup><sup>_,_0</sup><sup>_._80)</sup><sup>_,and_gcd(</sup><sup>_vs,_1</sup><sup>_g_1</sup><sup>_−vs,_2</sup><sup>_g_0</sup><sup>_, N_)=1(1</sup><sup>_≤s≤R_)</sup><sup>_.PutE_(</sup><sup>_c_˜):=</sup> ( _fc_ ˜( **v** 1) _, . . . , fc_ ˜( **v** _R_ )) _∈_ Z<sup>_R_</sup> _. For_ **w** _∈_ Z<sup>_R_</sup> _, define F_ **w** := _{c_ ˜ _∈ B_<sup>˜︁</sup> : _E_ ( _c_ ˜) = **w** _}_ ( _F_ **w** := _B_<sup>˜︁</sup> _when R_ = 0) _, optionally intersected with {fc_ ˜( _rq,_ 1) _≡_ 0 (mod _q_ ) _} for a prime q ∈_ ( _B, Q_ 0] ( _q_ ∤ 3 _N_ ) _and rq ∈{_ 0 _, . . . , q −_ 1 _}._ 

   - (a) _If F_ **w** _∩ B_<sup>˜︁</sup> core _̸_ = _∅, then Z_ 0( _F_ **w** _\ B_<sup>˜︁</sup> mid) _/Z_ 0( _F_ **w** ) _≤ LN_ (1 _/_ 3 _, −_ 5) ( _and hence Z_ 0( _{c_ ˜ _∈ F_ **w** : _∥c_ ˜ _∥∞ >_<sup><u>5</u></sup> 8<sup>_W}_)</sup><sup>_/Z_0(</sup><sup>_F_</sup><sup>**w**)</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_, −_5))</sup><sup>_._</sup> 

   - (b) _If F_ **w** _∩ B_<sup>˜︁</sup> mid _̸_ = _∅, then_ ⃓⃓ _Z_ 0( _F_ **w** _∩ L_<sup>˜︁</sup> _N_ ) _− N_<sup><u>1</u></sup><sup>_Z_0(</sup><sup>_F_</sup><sup>**w**)⃓⃓</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_, −_5)</sup><sup>_Z_</sup><sup><u>0(</u></sup> _N_<sup>_F_</sup><sup>**w**</sup><sup><u>)</u></sup> _._ (c) _If_ 0 _≤ r ≤ R and U_ := _{c_ ˜ _∈ B_<sup>˜︁</sup> : _fc_ ˜( **v** _s_ ) = _ws_ ( _∀s ≤ r_ ) _}_ ( _optionally intersected with {fc_ ˜( _rq,_ 1) _≡_ 0 (mod _q_ ) _}_ ) _satisfies U ∩ B_<sup>˜︁</sup> core _̸_ = _∅, then every E-measurable function_ Ψ : _U →_ [0 _,_ 1] _obeys_ 



<!-- Start of picture text -->
EPLap( ·|U∩L ˜︁ N ) [Ψ]  − EP0( ·|U )[Ψ] ⃓ ⃓ ≤ 2 LN (1 / 3 , − 5) EP0( ·|U )[Ψ] + 5 LN (1 / 3 , − 5) .<br><!-- End of picture text -->

- (4) Multiplicative Laplace sub-averaging. _Let U_ = ( _c_ ˜<sup>_∗_</sup> + _L_ ) _∩ B_<sup>˜︁</sup> _be a slice by a subgroup L ⊆_ Z<sup>_d_+1</sup> _satisfying Z_ 0( _{c_ ˜ _∈U_ : _∥c_ ˜ _∥∞ >_<sup><u>5</u></sup> 8<sup>_W}_)</sup><sup>_≤ε_tail</sup><sup>_Z_0(</sup><sup>_U_)</sup><sup>_.Let_</sup><sup>**_δ_**</sup><sup>_bearandomvectorsupportedon_</sup> _L ∩_ [ _−_ ∆ _,_ ∆]<sup>_d_+1</sup> _with_ 1 _≤_ ∆ _≤_<sup><u>1</u></sup> 8<sup>_Wandε_lip:=(</sup><sup>_d_+ 1)Λ0∆</sup><sup>_/W≤_</sup> 2<sup><u>1</u></sup><sup>_.Theneveryfunction_</sup> Φ : Z<sup>_d_+1</sup> _→_ [0 _,_ 1] _obeys_ 



<!-- Start of picture text -->
e −ε lip E c ˜ ∼ P0( ·|U )[Φ(˜ c )]  − ε tail ≤ E c ˜ ∼ P0( ·|U ) ,  δ [Φ(˜ c  +  δ )]  ≤ e ε lip E c ˜ ∼ P0( ·|U )[Φ(˜ c )] +  ε tail .<br><!-- End of picture text -->

_Proof. Proof of_ (1) _._ Because 3 _| M_ , we have _ci_ ( _c_ ˜) _≡ h_<sup>¯</sup> _i_ (mod 3), _fc_ ˜( _g_ 0 _, g_ 1) = _f_ **0** ( _g_ 0 _, g_ 1) + 3<sup>∑︁</sup><sup>_d_</sup> _i_ =0<sup>_c_˜</sup><sup>_ig_</sup> 0<sup>_ig_</sup> 1<sup>_d−i_</sup> _≡ f_ **0** ( _g_ 0 _, g_ 1) + 3 _g_ 1<sup>_drN≡_0(mod</sup><sup>_N_),</sup><sup>_cd_(</sup><sup>_c_˜)</sup><sup>_∈_[</sup><sup>_M_+ 1</sup><sup>_,M_+ 6</sup><sup>_W_+ 1]</sup><sup>_⊆_[</sup><sup>_M_+ 1</sup><sup>_,M_(1 +</sup> 

29 

2 _Kξ_<sup>_−_1)](since6</sup><sup>_W≤M/Kξ_and1</sup><sup>_< M/Kξ_),and</sup><sup>_|ci_(</sup><sup>_c_˜)</sup><sup>_| ≤_3</sup><sup>_W_+ 2</sup><sup>_≤_</sup> 5<sup><u>3</u></sup><sup>_MK_</sup> _ξ_<sup>_−_1</sup> for 0 _≤ i < d_ . Since _cd_ ( _c_ ˜) _≡_ 1 (mod 3) and _fc_ ˜( _X,_ 1) mod 3 = _h_ 0( _X_ ) is irreducible of degree _d ≥_ 3 in F3[ _X_ ], Gauss’s lemma implies that _fc_ ˜( _X,_ 1) is irreducible over Q. Also _h_<sup>¯</sup> 0 _̸_ = 0, so _h_ 0 has no root in F3, and 3 _| b_ forces _fc_ ˜( _a, b_ ) _≡ a_<sup>_d̸_</sup> _≡_ 0 (mod 3) for primitive ( _a, b_ ); hence 3 ∤ _fc_ ˜( _a, b_ ). On _Bq_ , 0 _< b/a ≤_<sup><u>1</u></sup> 3<sup>gives</sup> ∑︁ _di_ =0 _−_ 1<sup>_aibd−i<_</sup><sup><u>1</u></sup> 2<sup>_ad_,so</sup><sup>_|_∑︁</sup> _i_<sup>_d_</sup> =0<sup>_−_1</sup><sup>_ci_(˜</sup><sup>_c_)</sup><sup>_aibd−i| ≤_</sup> 10<sup><u>3</u></sup><sup>_MadK_</sup> _ξ_<sup>_−_1,yieldingthestatedArchimedeanbounds.</sup> _Proof of_ (2) _._ Compute _ζ_<sup>ˆ</sup> _∈_ 2<sup>_−P_</sup> Z _∩_ (0 _,_ 1) with _P_ := _⌈_ 8ln<sup>ˆ︁</sup> ( _M_ ) _⌉_ and _|ζ_<sup>ˆ</sup> _− e_<sup>_−α_Lap</sup> _| ≤_ 2<sup>_−P_</sup> _≤ W_<sup>_−_5</sup> (as 8 ln 2 _>_ 5 _._ 54 _>_ 5, truncating<sup>∑︁</sup><sup>_P_</sup> _i_ =0<sup>(</sup><sup>_−α_Lap)</sup><sup>_i/i_!inprecision2</sup><sup>_P_).Define</sup><sup>_π_ˆ(</sup><sup>_R_):=</sup><sup>_ζ_ˆ</sup><sup>_R−ζ_ˆ</sup><sup>_R_+1</sup> ( _W_ cut _≤ R < W_ ), _π_ ˆ( _W_ ) := _ζ_<sup>ˆ</sup><sup>_W_</sup> , _Z_<sup>ˆ</sup> 1 :=<sup>∑︁</sup><sup>_W_</sup> _R_ = _W_ cut<sup>(2</sup><sup>_R_+ 1)</sup><sup>_π_ˆ(</sup><sup>_R_),and</sup><sup>_q_ˆ(</sup><sup>_R_) :=</sup><sup>_Z_ˆ</sup> 1<sup>_−_1(2</sup><sup>_R_+ 1)</sup><sup>_π_ˆ(</sup><sup>_R_).By</sup> telescoping, 



<!-- Start of picture text -->
W<br>S ˆ( a ) := ∑︂ (2 R  + 1)ˆ π ( R ) = (2 a  + 1) ζ ˆ a + 2( ζ ˆ a +1  − ζ ˆ W +1) ( W cut ≤ a ≤ W ) .<br>R = a 1  − ζ ˆ<br><!-- End of picture text -->

Define nonincreasing _S_<sup>˜</sup> ( _a_ ) _∈_ 2<sup>_−_4</sup><sup>_P_</sup> Z by _S_<sup>˜</sup> ( _W_ cut) := 1, _S_<sup>˜</sup> ( _W_ + 1) := 0, and rounding _S_<sup>ˆ</sup> ( _a_ ) _/Z_<sup>ˆ</sup> 1 (evaluated to error 2<sup>_−_5</sup><sup>_P_</sup> ) to the nearest multiple of 2<sup>_−_4</sup><sup>_P_</sup> for _W_ cut _< a ≤ W_ . Draw _U ∈_ 2<sup>_−_4</sup><sup>_P_</sup> Z _∩_ [0 _,_ 1) from 4 _P_ fair bits and locate _Ri ∈{W_ cut _, . . . , W }_ with _S_<sup>˜</sup> ( _Ri_ + 1) _≤ U < S_<sup>˜</sup> ( _Ri_ ) by binary search in _⌈_ log2 _W ⌉_ steps (time (ln _N_ )<sup>_O_(1)</sup> , space _O_ ( _P_ )). Since _ζ_<sup>ˆ</sup><sup>_W_</sup> = (1 + _O_ ( _W_<sup>_−_4</sup> )) _e_<sup>_−_Λ0</sup> _≥ LN_ (1 _/_ 3 _, −_ 32 _._ 1) _≫_ 2<sup>_−P_</sup> , every _R ∈{W_ cut _, . . . , W }_ satisfies _q_ ˆ( _R_ ) _≥ W_<sup>_−_2</sup> _e_<sup>_−_2Λ0</sup> _≫_ 2<sup>1</sup><sup>_−_4</sup><sup>_P_</sup> _W_<sup>2</sup> , so _q_ ˜( _R_ ) := _S_<sup>˜</sup> ( _R_ ) _− S_<sup>˜</sup> ( _R_ + 1) = (1 + _O_ ( _W_<sup>_−_2</sup> ))ˆ _q_ ( _R_ ) pointwise. Given independent _R_ 0 _, . . . , Rd ∼ q_ ˜, set _B_ **R** :=<sup>∏︁</sup><sup>_d_</sup> _i_ =0<sup>[</sup><sup>_−Ri, Ri_].TodrawexactlyfromUnif(</sup><sup>_L_˜︁</sup><sup>_N∩_</sup> _B_ **R** ), apply deterministic (3 _/_ 4)-LLL reduction (Section 2.1) to the standard basis ( _N,_ 0 _, . . . ,_ 0) and ( _−m_<sup>_i_</sup> _N_<sup>mod</sup><sup>_N,_0</sup><sup>_, . . . ,_1</sup><sup>_, . . . ,_0)(1</sup><sup>_≤i≤d_)ofΛ</sup><sup>_d_+1toobtaina(3</sup><sup>_/_4)-LLL-reducedbasisma-</sup> trix _B_ lat = [ **b** 1 _, . . . ,_ **b** _d_ +1] _∈_ Z<sup>(</sup><sup>_d_+1)</sup><sup>_×_(</sup><sup>_d_+1)</sup> with det _B_ lat = _±N_ , and compute _A_ adj := _NB_ lat<sup>_−_1</sup><sup>_∈_</sup> Z<sup>(</sup><sup>_d_+1)</sup><sup>_×_(</sup><sup>_d_+1)</sup> by exact Gaussian elimination in deterministic (ln _N_ )<sup>_O_(1)</sup> time and _O_ ( _d_<sup>3</sup> ln _N_ ) space. By Proposition 2.2(1) (since _g_ 1<sup>_d≥Gd>N/_2),sup</sup> _z∈Pd_ +1<sup>_∥z∥∞≤ηd_+1:=</sup><sup>_⌈_(</sup><sup>_d_+ 1)2(</sup><sup>_d_+2)</sup><sup>_/_2</sup><sup>_G⌉_.Set</sup> _c_ ˜0 := ( _rN ,_ 0 _, . . . ,_ 0) _∈ L_<sup>˜︁</sup> _N_ and _B_ **R**<sup>+:=∏︁</sup> _i_<sup>_d_</sup> =0<sup>[</sup><sup>_−_(</sup><sup>_Ri_+</sup><sup>_ηd_+1)</sup><sup>_,Ri_+</sup><sup>_ηd_+1].Draw</sup><sup>_x∼_Unif(Z</sup><sup>_d_+1</sup><sup>_∩B_</sup> **R**<sup>+),</sup> compute _y_ := _A_ adj( _x − c_ ˜0), _kj_ := _⌊_ (2 _yj_ + _N_ ) _/_ (2 _N_ ) _⌋_ (so _θj_ := _yj/N − kj ∈_ [ _−_ 1 _/_ 2 _,_ 1 _/_ 2)), and _c_ ˜ := ˜ _c_ 0 + _B_ lat _k ∈ L_<sup>˜︁</sup> _N_ (the unique point of _L_<sup>˜︁</sup> _N_ with _x ∈ c_ ˜ + _Pd_ +1), accepting iff _c_ ˜ _∈B_ **R** . 

Every _c_ ˜ _∈ L_<sup>˜︁</sup> _N ∩B_ **R** satisfies _c_ ˜ + _Pd_ +1 _⊆B_ **R**<sup>+and</sup><sup>_|_(</sup><sup>_c_˜ +</sup><sup>_Pd_+1)</sup><sup>_∩_Z</sup><sup>_d_+1</sup><sup>_|_=[Z</sup><sup>_d_+1:Λ</sup><sup>_d_+1]=</sup><sup>_N_,</sup> so accepted samples follow Unif( _L_<sup>˜︁</sup> _N ∩B_ **R** ) exactly. By Proposition 2.2(2) and Lemma 2.8(2), _|L_<sup>˜︁</sup> _N ∩B_ **R** _|_ = _N_<sup><u>1</u></sup> ∏︁ _di_ =0<sup>(2</sup><sup>_Ri_+ 1)(1 +</sup><sup>_O_(</sup><sup>_LN_(2</sup><sup>_/_3</sup><sup>_, −_3</sup><sup>_._8))),andeachproposalacceptswithprobability</sup> 1 _− O_ ( _LN_ (2 _/_ 3 _, −_ 3 _._ 8)) _>_<sup><u>3</u></sup> 4<sup>(givingcappedtimeoutprobability</sup><sup>_≤_(1</sup><sup>_/_4)10(ln</sup><sup>_N_)2+ 11(ln</sup><sup>_N_)2(</sup><sup>_d_+</sup> 1)2<sup>_−_10(ln</sup><sup>_N_)2</sup> _≤ e_<sup>_−_5(ln</sup><sup>_N_)2</sup> ). For every _c_ ˜ _∈ L_<sup>˜︁</sup> _N ∩ B_<sup>˜︁</sup> , telescoping<sup>∑︁</sup><sup>_W_</sup> _R_ = _m_<sup>_π_ˆ(</sup><sup>_R_)=</sup><sup>_ζ_ˆ</sup><sup>_m_andusing(</sup><sup>_d_+</sup> 1) _α_ Lap _W_ cut _≤ LN_ (2 _/_ 3 _, −_ 0 _._ 98) gives Palg( _c_ ˜) = _N Z_<sup>ˆ</sup> 1<sup>_−_(</sup><sup>_d_+1)</sup> (1 + _O_ ( _LN_ (2 _/_ 3 _, −_ 0 _._ 98))) _G_ Lap( _c_ ˜), whence _d_ TV(Palg _,_ PLap) _≤ LN_ (2 _/_ 3 _, −_ 1 _/_ 2). 

> <u>1</u> 1+4 _<u>/α</u>_ Lap For the global tails, under P0 each coordinate obeys E[ _e_ 2<sup>_α_Lap</sup><sup>_|c_˜</sup><sup>_i|_</sup> ] _≤_ 2(1 _−e_<sup>_−_Λ0</sup> ) _/α_ Lap _−_ 1<sup>_<_2</sup><sup>_._1.</sup> Markov’s inequality yields P0( _∥c_ ˜ _∥_ 1 _>_ 0 _._ 24 _W_ ) _≤ e_<sup>_−_0</sup><sup>_._12Λ0</sup> (2 _._ 1)<sup>_d_+1</sup> _≤ LN_ (1 _/_ 3 _, −_ 3 _._ 5) _< LN_ (1 _/_ 3 _, −_ 5 _/_ 2) and P0( _∥c_ ˜ _∥∞ >_<sup><u>1</u></sup> 2<sup>_W_)</sup><sup>_≤_2(</sup><sup>_d_+ 1)</sup><sup>_e−_</sup> 2<sup><u>1</u>Λ0</sup> _≤ LN_ (1 _/_ 3 _, −_ 15). Comparing each _c_ ˜ _∈ L_<sup>˜︁</sup> _N ∩ B_<sup>˜︁</sup> against the _N_ integer points of _c_ ˜ + _Pd_ +1 (on which ( _d_ + 1) _ηd_ +1 _≪_ 0 _._ 01 _W_ and _G_ Lap varies by 1 + _o_ (1) when _∥c_ ˜ _∥∞ ≤ W − ηd_ +1, while _{∥c_ ˜ _∥∞ > W − ηd_ +1 _}_ contributes at most<sup><u>(2</u></sup><sup>_W_+3</sup> _N_<sup>_<u>ηd</u>_</sup><sup><u>+1)</u></sup><sup>_d_+1</sup> _e_<sup>_−_Λ0+</sup><sup>_o_(1)</sup> _≤ LN_ (1 _/_ 3 _, −_ 31)<sup>_Z_</sup><sup><u>0</u></sup> _N_<sup><u>(</u></sup> _B_<sup>˜︁</sup> <u>)</u> since _Z_ 0( _B_<sup>˜︁</sup> ) _≥_ ( _W/_ Λ0)<sup>_d_+1</sup> ) gives _Z_ 0( _L_<sup>˜︁</sup> _N ∩ B_<sup>˜︁</sup> ) = 1+ _No_ <u>(1)</u> _Z_ 0( _B_<sup>˜︁</sup> ), PLap( _∥c_ ˜ _∥_ 1 _>_ 

> <u>14</u><sup>_W_)</sup><sup>_≤_(1 +</sup><sup>_o_(1))P0(</sup><sup>_∥c_˜</sup><sup>_∥_1</sup><sup>_>_0</sup><sup>_._24</sup><sup>_W_) +</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_30)</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_, −_5</sup><sup>_/_2),andPLap(</sup><sup>_∥c_˜</sup><sup>_∥∞>_</sup><sup><u>5</u></sup> 8<sup>_W_)</sup><sup>_≤_</sup> (1 + _o_ (1))P0( _∥c_ ˜ _∥∞ >_ 2<sup><u>1</u></sup><sup>_W_) +</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_30)</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_, −_5).</sup> _Proof of_ (3) _._ Put _n_ := _d_ + 1 _− R ≥ d − J −_ 3. Because **v** 1 _, . . . ,_ **v** _R_ are pairwise non-collinear primitive pairs, _PV_ ( _X, Y_ ) :=<sup>∏︁</sup><sup>_R_</sup> _s_ =1<sup>(</sup><sup>_vs,_2</sup><sup>_X−vs,_1</sup><sup>_Y_)(</sup><sup>_PV_:= 1if</sup><sup>_R_= 0)factorsintopairwisecoprime</sup> 

30 

primitive irreducibles in the UFD Z[ _X, Y_ ]. Hence _{h ∈_ Z<sup>_d_+1</sup> :<sup>∑︁</sup><sup>_d_</sup> _i_ =0<sup>_hiv_</sup> _s,_<sup>_i_</sup> 1<sup>_v_</sup> _s,_<sup>_d−_</sup> 2<sup>_i_</sup> = 0 _∀s ≤ R}_ is the image of Z<sup>_n_</sup> under the linear isomorphism _TV_ sending _u ∈_ Z<sup>_n_</sup> to the coefficient vector of _PV_ ( _X, Y_ )<sup>∑︁</sup><sup>_n_</sup> _j_ =0<sup>_−_1</sup><sup>_ujXjYn−_1</sup><sup>_−j_.Since0</sup><sup>_<vs,_2</sup><sup>_≤_</sup><sup><u>1</u></sup> 3<sup>_vs,_1,wehave</sup><sup>_∥TV_(</sup><sup>_u_)</sup><sup>_∥∞≤∥u∥∞_</sup> ∏︁ _Rs_ =1<sup>(</sup><sup><u>4</u></sup> 3<sup>_vs,_1).</sup> Conversely, if _A_ ( _X, Y_ ) = ( _vs,_ 2 _X−vs,_ 1 _Y_ ) _Q_ ( _X, Y_ ), the recursion _Qj_ = _−vs,_<sup>_−_</sup> 1<sup>1(</sup><sup>_Aj−vs,_2</sup><sup>_Qj−_1) (</sup><sup>_Q−_1:= 0)</sup> gives _|Qj| ≤_ 2 _v_ <u>3</u> _s,_ 1<sup>_∥A∥∞_byinductionon</sup><sup>_j_;iteratinggives</sup><sup>_∥u∥∞≤∥TV_(</sup><sup>_u_)</sup><sup>_∥∞_</sup> ∏︁ _Rs_ =1 2 _v_ <u>3</u> _s,_ 1<sup>.</sup> Set _U_ in := _⌊W/_ (16( _d_ + 1)<sup>∏︁</sup><sup>_R_</sup> _s_ =1<sup>(</sup><sup><u>4</u></sup> 3<sup>_vs,_1))</sup><sup>_⌋≥LN_(2</sup><sup>_/_3</sup><sup>_,_7)and</sup><sup>_U_out:=</sup><sup>_⌊_2</sup><sup>_W_∏︁</sup> _s_<sup>_R_</sup> =1 2 _v_ <u>3</u> _s,_ 1<sup>_⌋_.Noticethat</sup> ∏︁ _Rs_ =1<sup>_vs,_1cancelsintheratio</sup><sup>_U_out</sup><sup>_/U_in</sup><sup>_≤_34(</sup><sup>_d_+ 1)2</sup><sup>_R_,giving</sup><sup>_n_ln(36(</sup><sup>_d_+ 1)2</sup><sup>_R_)</sup><sup>_≤_0</sup><sup>_._45 Λ</sup> 1 _/_ 3<sup>(</sup><sup>_N_).</sup> Define _Lq_ := _{u ∈_ Z<sup>_n_</sup> :<sup>∑︁</sup><sup>_n_</sup> _j_ =0<sup>_−_1</sup><sup>_ujr_</sup> _q_<sup>_j≡_0(mod</sup><sup>_q_1)</sup><sup>_}_,where</sup><sup>_q_1:=</sup><sup>_q_ifthemod-</sup><sup>_q_conditionisimposed</sup> and _PV_ ( _rq,_ 1) _̸ ≡_ 0 (mod _q_ ), and _q_ 1 := 1 otherwise (if _PV_ ( _rq,_ 1) _≡_ 0 (mod _q_ ), the mod- _q_ congruence holds on all of _F_ **w** ). For (a), pick ˜ _c_<sup>_∗_</sup> _∈ F_ **w** _∩B_<sup>˜︁</sup> core. Every _u ∈ Lq∩_ [ _−U_ in _, U_ in]<sup>_n_</sup> obeys _∥c_ ˜<sup>_∗_</sup> + _TV_ ( _u_ ) _∥_ 1 _≤_<sup><u>1</u></sup> 4<sup>_W_+</sup> 16<sup><u>1</u></sup><sup>_W_=</sup> 16<sup><u>5</u></sup><sup>_W_.</sup> Fixing _u_ 1 _, . . . , un−_ 1 and varying _u_ 0 (since _U_ in _≫ q_ 1) yields _Z_ 0( _F_ **w** ) _≥_<sup>1</sup><sup>_−_</sup> _q_<sup>_o_</sup> 1<sup><u>(1)</u></sup> (2 _U_ in + 1)<sup>_n_</sup> _e_<sup>_−_</sup> 16<sup><u>5</u>Λ0</sup> . Meanwhile, _|F_ **w** _| ≤|Lq ∩_ [ _−U_ out _, U_ out]<sup>_n_</sup> _| ≤_<sup>1+</sup> _q_<sup>_o_</sup> 1<sup><u>(1)</u></sup> (2 _U_ out + 1)<sup>_n_</sup> , and _G_ Lap _≤ e_<sup>_−_</sup> 2<sup><u>1</u>Λ0</sup> outside _B_<sup>˜︁</sup> mid. Cancelling _q_ 1<sup>_−_1</sup> and using 163<sup>Λ0</sup><sup>_≥_6 Λ1</sup><sup>_/_3(</sup><sup>_N_)gives</sup> 



<!-- Start of picture text -->
Z 0( F w \ B ˜︁ mid)<br>≤ (︁36( d  + 1)2 R )︁ ne− 163 Λ0 ≤ LN (1 / 3 , − 5 . 5)  < LN (1 / 3 , − 5) .<br>Z 0( F w )<br><!-- End of picture text -->

For (b), choose _c_ ˜<sup>_∗_</sup> _∈ F_ **w** _∩ B_<sup>˜︁</sup> mid. Then we have the lower bound 



<!-- Start of picture text -->
Z 0( F w )  ≥ 1  − o (1) (2 U in + 1) n e − 16 9 Λ0 .<br>q 1<br><!-- End of picture text -->

Since gcd(3 _PV_ ( _g_ 0 _, g_ 1) _, N_ ) = gcd( _q_ 1 _, N_ ) = 1, put Λ _n,q_ := Λ _n ∩ Lq_ , which satisfies [Z<sup>_n_</sup> : Λ _n,q_ ] = _q_ 1 _N_ and [ _Lq_ : Λ _n,q_ ] = _N_ . Thus _c_ ˜<sup>_∗_</sup> + _TV_ ( _u_ ) lies in _F_ **w** _∩ L_<sup>˜︁</sup> _N_ if and only if _u ∈ u_<sup>_∗_</sup> +Λ _n,q_ (for a fixed _u_<sup>_∗_</sup> _∈ Lq_ ) and _c_ ˜<sup>_∗_</sup> + _TV_ ( _u_ ) _∈ B_<sup>˜︁</sup> . Since _q_ 1Λ _n ⊆_ Λ _n,q_ and _g_ 1<sup>_n−_1</sup> _≥ G_<sup>_d−J−_4</sup> _> N/_ 2, Proposition 2.2(1) yields _∥y∥∞_ = _q_ 1<sup>_−_1</sup><sup>_∥q_1</sup><sup>_y∥∞≥_(4</sup><sup>_q_1</sup><sup>_G_)</sup><sup>_−_1forevery</sup><sup>_y∈_Λ</sup><sup>_∗_</sup> _n,q_<sup>_\ {_0</sup><sup>_}_.Fora(3</sup><sup>_/_4)-LLL-reducedbasis(</sup><sup>**b**1</sup><sup>_, . . . ,_</sup><sup>**b**</sup><sup>_n_)</sup> of Λ _n,q_ , the dual vector **b** _n_<sup>_∗/∥_</sup><sup>**b**</sup><sup>_∗_</sup> _n_<sup>_∥_</sup> 2<sup>2</sup><sup>_∈_Λ</sup><sup>_∗_</sup> _n,q_<sup>_\ {_0</sup><sup>_}_gives</sup><sup>_∥_</sup><sup>**b**</sup> _n_<sup>_∗∥_2</sup><sup>_≤_4</sup><sup>_q_1</sup><sup>_G_andhence</sup><sup>_∥_</sup><sup>**b**</sup><sup>_j∥_2</sup><sup>_≤_2(</sup><sup>_n_+3)</sup><sup>_/_2</sup><sup>_q_1</sup><sup>_G_</sup> (by the same induction as in Proposition 2.2(1)). Thus the fundamental parallelepiped _Pn,q_ satisfies 



<!-- Start of picture text -->
R<br>sup ∥TV ( z ) ∥∞ ≤ n 2 ( n +1) / 2 q 1 G ∏︂ (︂ 43 vs, 1 )︂ ≤ LN (2 / 3 ,  4 . 20)  ≪ W.<br>z∈Pn,q s =1<br><!-- End of picture text -->

Tiling _Lq_ by _v_ + _Pn,q_ ( _v ∈ u_<sup>_∗_</sup> + Λ _n,q_ , each containing exactly _N_ points of _Lq_ ), _G_ Lap varies by 1 + _O_ ( _LN_ (2 _/_ 3 _, −_ 3 _._ 7)) on tiles inside _{∥c_ ˜ _∥∞ ≤_ <u>78</u><sup>_W}_,whileallboundarytilesliein</sup><sup>_{∥c_˜</sup><sup>_∥∞>_</sup> <u>34</u><sup>_W}_(where</sup><sup>_G_Lap</sup><sup>_≤e−_</sup> 4<sup><u>3</u>Λ0</sup> and<sup><u>3</u></sup> 4<sup>_−_</sup> 16<sup><u>9</u>=</sup> 163<sup>),contributingatmost</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_5</sup><sup>_._4)</sup><sup>_Z_0(</sup><sup>_F_</sup><sup>**w**)</sup><sup>_/N_and</sup> proving (b). For (c), partition _U_ =<sup>⨆︁</sup> **w**<sup>_′ F_</sup> ( **w** _≤r,_ **w**<sup>_′_</sup> )<sup>,on which Ψ</sup><sup>_≡ψ_(</sup><sup>**w**</sup><sup>_′_)</sup><sup>_∈_[0</sup><sup>_,_1],and call</sup><sup>**w**</sup><sup>_′good_if</sup><sup>_F_</sup> ( **w** _≤r,_ **w**<sup>_′_</sup> )<sup>_∩_</sup> _B_ ˜︁mid _̸_ = _∅_ . Set _ε_ := _LN_ (1 _/_ 3 _, −_ 5). By (a) on _U_ ,<sup>∑︁</sup> **w**<sup>_′_</sup> bad<sup>_Z_0(</sup><sup>_F_</sup> ( **w** _≤r,_ **w**<sup>_′_</sup> )<sup>)</sup><sup>_≤Z_0(</sup><sup>_U\B_˜︁mid)</sup><sup>_≤εZ_0(</sup><sup>_U_).</sup> By (b) on _U_ and on every good _F_ ( **w** _≤r,_ **w** _′_ ), _Z_ 0( _U ∩ L_<sup>˜︁</sup> _N_ ) = (1 + _O_ ( _ε_ )) _Z_ 0( _U_ ) _/N_ , and subtraction gives 



<!-- Start of picture text -->
∑︂ Z 0(︁ F ( w ≤r, w ′ )  ∩ L ˜︁ N )︁ ≤ (1 +  ε ) Z 0 N ( U ) − (1  − ε ) (1  − ε N ) Z 0( U ) ≤ 3 ε Z 0 N ( U ) .<br>w ′ bad<br><!-- End of picture text -->

Summing _ψ_ ( **w**<sup>_′_</sup> ) over good and bad **w**<sup>_′_</sup> and dividing by _Z_ 0( _U ∩ L_<sup>˜︁</sup> _N_ ) yields (c). _Proof of_ (4) _._ For any fixed _δ_ 0 _∈L ∩_ [ _−_ ∆ _,_ ∆]<sup>_d_+1</sup> , whenever _c,_ ˜ ˜ _c_ + _δ_ 0 _∈ B_<sup>˜︁</sup> , the triangle inequality gives _e_<sup>_−ε_lip</sup> _G_ Lap( _c_ ˜) _≤ G_ Lap( _c_ ˜ + _δ_ 0) _≤ e_<sup>_ε_lip</sup> _G_ Lap( _c_ ˜). Put _U_ in := _{c_ ˜ _∈U_ : _∥c_ ˜ _∥∞ ≤_ <u>34</u><sup>_W}_and</sup> 

31 

_U_ in<sup>_′_:=</sup><sup>_{c_˜</sup><sup>_∈U_:</sup><sup>_∥c_˜</sup><sup>_∥∞≤_</sup> 8<sup><u>5</u></sup><sup>_W}_.Since∆</sup><sup>_≤_</sup><sup><u>1</u></sup> 8<sup>_W_,themap</sup><sup>_c_˜</sup><sup>_↦→c_˜ +</sup><sup>_δ_0injects</sup><sup>_U_ininto</sup><sup>_U_withimage</sup> containing _U_ in<sup>_′_.Since0</sup><sup>_≤_Φ</sup><sup>_≤_1,weobtain</sup> 



<!-- Start of picture text -->
∑︂ G Lap(˜ c )Φ(˜ c  +  δ 0)  ≤ e ε lip ∑︂ G Lap(˜ y )Φ(˜ y ) +  Z 0( U \ U in ′ ) ,<br>c ˜ ∈U y ˜ ∈U<br>∑︂ G Lap(˜ c )Φ(˜ c  +  δ 0)  ≥ e −ε lip ∑︂ G Lap(˜ y )Φ(˜ y )  − e −ε lip Z 0( U \ U in ′ ) .<br>c ˜ ∈U y ˜ ∈U<br><!-- End of picture text -->

Dividing by _Z_ 0( _U_ ) and averaging over _δ_ 0 _∼_ **_δ_** proves (4). 

**Lemma 4.3** (Level-0 rational base-( _g_ 0 _, g_ 1) smoothing) **.** _Let N ≥ N_ 0 _have no prime factors ≤ B. Define_ 



<!-- Start of picture text -->
G box := {︁( g 0 , g 1)  ∈ (Z  ∩ [ G,  2 G ])2 : gcd( g 0 , g 1) = gcd( g 0 g 1 ,  3 N ) = 1}︁ ,<br><!-- End of picture text -->

_and for_ ( _g_ 0 _, g_ 1) _∈G_ box _, define P_ 0( _g_ 0 _, g_ 1) := _{q_ 0 _prime_ :<sup><u>1</u></sup> 2<sup>_Q_0</sup><sup>_<q_0</sup><sup>_≤Q_0</sup><sup>_,q_0∤3</sup><sup>_Ng_0</sup><sup>_g_1</sup><sup>_}.Foreach_</sup> _q_ 0 _∈P_ 0( _g_ 0 _, g_ 1) _, put rq_<sup>rat</sup> 0<sup>:=</sup><sup>_g_0</sup><sup>_g_</sup> 1<sup>_−_1</sup> mod _q_ 0 _and za,b_ := ( _ag_ 1 _− bg_ 0) _/q_ 0 _, and define Rq_ 0( _g_ 0 _, g_ 1) _as the set of primitive pairs_ ( _a, b_ ) _∈_ Λ _q_ 0 _,rq_ rat0<sup>_∩Bq_0</sup><sup>_satisfying_gcd(</sup><sup>_ag_1</sup><sup>_−bg_0</sup><sup>_, N_) = 1</sup><sup>_,w_˜︁</sup><sup>_y∗_(</sup><sup>_z_</sup> _a,b_<sup>_,B_)</sup><sup>_, u_0(</sup><sup>_z_</sup> _a,b_<sup>_,B_)(</sup><sup>_za,b_)</sup><sup>_>_</sup> 0 _, and vp_ ( _za,b_ ) _≤_ 1 _for every p ∈P_ ( _y∗_ ( _za,b, B_ )) _. Partition_ [3 _,_ 8] _into M_ bins _equal intervals K_ 1 _, . . . , KM_ bins _of length_ 5 _/M_ bins _, put Nα_ := # _{_ ( _a, b_ ) _∈Rq_ 0( _g_ 0 _, g_ 1) : _a/b ∈ Kα}, and call q_ 0 _∈P_ 0( _g_ 0 _, g_ 1) rationally good _if_ ( _q_ 0 _, rq_<sup>rat</sup> 0<sup>)</sup><sup>_isnon-skewed,q_0</sup><sup>_∈Q/_exc</sup><sup>_,|Rq_</sup> 0<sup>(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_| ≥LN_(1</sup><sup>_/_3</sup><sup>_,_3</sup><sup>_._80)</sup><sup>_,_</sup> _and_ 



<!-- Start of picture text -->
∑︂ NαNβ ≤ LN (1 / 3 , − 0 . 18)  |Rq 0( g 0 , g 1) | 2 .<br>1 ≤α,β≤M bins<br>|α−β|≤ 1<br><!-- End of picture text -->

_Then for_ ( _g_ 0 _, g_ 1) _∼_ Unif( _G_ box) ( _sampled by rejection from_ (Z _∩_ [ _G,_ 2 _G_ ])<sup>2</sup> _with acceptance probability >_ 1 _/_ 4) _, with probability at least_ 9 _/_ 10 _the set Q_ 0( _g_ 0 _, g_ 1) _of rationally good primes satisfies |Q_ 0( _g_ 0 _, g_ 1) _| ≥_ 54<sup>_|P_0(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_|._</sup> 

_Proof. Box density and Markov reduction._ Set _G_ 0 := (Z _∩_ [ _G,_ 2 _G_ ])<sup>2</sup> . By Möbius inversion over 1 _≤ e ≤_ 2 _G_ with 3 ∤ _e_ , 



<!-- Start of picture text -->
# { ( g 0 , g 1)  ∈G 0 : gcd( g 0 , g 1) = gcd( g 0 g 1 ,  3) = 1 }  = 4 9 G 2 ∏︂ (1  − p − 2 ) +  O ( G  ln  G )<br>p̸ =3<br>= 3<br>π 2 G 2 +  O ( G  ln  G ) .<br><!-- End of picture text -->

Deleting pairs with gcd( _g_ 0 _g_ 1 _, N_ ) _>_ 1 removes at most 2 _ω_ ( _N_ )( _G_ + 1)( _G/B_ + 1) _≪ B_<sup>_−_1</sup><sup>_/_2</sup> _G_<sup>2</sup> pairs, so _|G_ box _|_ = ( _π_<sup><u>32</u>+</sup><sup>_o_(1))</sup><sup>_|G_0</sup><sup>_| >_</sup> 4<sup><u>1</u></sup><sup>_|G_0</sup><sup>_|_.PartitionZ</sup><sup>_∩_[</sup><sup>_G,_2</sup><sup>_G_]into</sup><sup>_MG_=</sup><sup>_⌈e_30(ln ln</sup><sup>_N_)2</sup><sup>_⌉_contiguousblocks</sup> _I_<sup>(1)</sup> _, . . . , I_<sup>(</sup><sup>_MG_)</sup> of length _LG_ or _LG_ + 1, where _LG_ := _⌊_ ( _G_ + 1) _/MG⌋_ . Since _|Q_ exc _| ≤ LN_ (1 _/_ 3 _,_ 1 _._ 49) = _o_ ( _Q_ 0 _/_ ln _Q_ 0) and Pr _G_ box[ _E_ ] _≤_ 4 Pr _G_ 0[ _E_ ], Markov’s inequality reduces the lemma to fixing any prime _q_ 0 _∈_ (<sup><u>1</u></sup> 2<sup>_Q_0</sup><sup>_, Q_0]</sup><sup>_\ Q_exc(</sup><sup>_q_0∤3</sup><sup>_N_)andanysub-block</sup><sup>_I_:=</sup><sup>_I_(</sup><sup>_s_0)</sup><sup>_× I_(</sup><sup>_s_1),andproving</sup> 



<!-- Start of picture text -->
1<br>Pr [︁( g 0 , g 1)  ∈G box and ( q 0 | g 0 g 1 or q 0 ∈Q/ 0( g 0 , g 1))]︁ <<br>( g 0 ,g 1) ∼ Unif( I ) 300 .<br><!-- End of picture text -->

_Skewed residues and smoothing variable._ Put _Fq_<sup>ns</sup> 0<sup>:=</sup><sup>_{r∈{_1</sup><sup>_, . . . , q_0</sup><sup>_−_1</sup><sup>_}_:(</sup><sup>_q_0</sup><sup>_, r_)non-skewed</sup><sup>_}_.</sup> Every skewed _r ∈{_ 1 _, . . . , q_ 0 _−_ 1 _}_ obeys _u ≡ vr_ (mod _q_ 0) for some ( _u, v_ ) _∈_ Z<sup>2</sup> _\ {_ (0 _,_ 0) _}_ with _∥_ ( _u, v_ ) _∥_ 2 _<_<sup>_~~√~~_</sup> _<u>q</u>_ 0 _<u>/S</u>_ skew _< q_ 0 (so _q_ 0 ∤ _v_ ), leaving at most 4 _q_ 0 _S_ skew<sup>_−_2skewedresidues.Because</sup><sup>_LG≫q_0,</sup> each _r_ occurs on _I_ with probability<sup>1+</sup> _q_<sup>_o_</sup> 0<sup><u>(1)</u></sup> , so Pr _I_ [ _q_ 0 _| g_ 0 _g_ 1 or _rq_<sup>rat</sup> 0<sup>_∈F/_</sup> _q_<sup>ns</sup> 0<sup>]</sup><sup>_≤_</sup> _q_<sup><u>3</u></sup> 0<sup>+ 5</sup><sup>_S_</sup> skew<sup>_−_2</sup><sup>_<_10</sup><sup>_−_5.By</sup> 

32 

20 _E_<sup>2</sup> the sublattice bound (3.2), each skewed _r_ holds at most 1 + _q_ 0 _<u>q</u>_ <u>0</u> primitive pairs in _Bq_ 0, totaling _≤_ 84 _S_ skew<sup>_−_2</sup><sup>_E_</sup> _q_<sup>2</sup> 0<sup>pairs.</sup> 

Let ( _g_ ¯0 _,_ ¯ _g_ 1) be the lower-left corner of _I_ . For ( _a, b_ ) _∈Bq_ 0, set _z_ ¯ _a,b_ := ( _ag_ ¯1 _− bg_ ¯0) _/q_ 0 _∈_ [<sup><u>1</u></sup> 4<sup>_Eq_0</sup><sup>_G/q_0</sup><sup>_,_2</sup><sup>_Eq_0</sup><sup>_G/q_0],(</sup><sup>_y_¯</sup><sup>_a,b,_¯</sup><sup>_ua,b_):=(</sup><sup>_y∗_(</sup><sup>_z_¯</sup><sup>_a,b, B_)</sup><sup>_, u_0(</sup><sup>_z_¯</sup><sup>_a,b, B_)),and</sup><sup>_νa,b_:=</sup><sup>_ν_(</sup><sup>_z_¯</sup><sup>_a,b_; ¯</sup><sup>_ya,b,_¯</sup><sup>_ua,b_)</sup><sup>_≥_</sup> _LN_ (1 _/_ 3 _, −_ 0 _._ 17) (Lemmas 2.8(4) and 3.5(3)). Across ( _g_ 0 _, g_ 1) _∈I_ , we have _|za,b − z_ ¯ _a,b| ≤_ 6 _MG_<sup>_−_1</sup><sup>_z_¯</sup><sup>_a,b<e−_29</sup><sup>_._5(ln ln</sup><sup>_N_)2 ¯</sup><sup>_za,b_and</sup><sup>_|_ln ˆ︁(</sup><sup>_za,b_)</sup><sup>_−_lnˆ︁(</sup><sup>_z_¯</sup><sup>_a,b_)</sup><sup>_|≤_8</sup><sup>_M_</sup> _G_<sup>_−_1</sup> (since 2<sup>_−P_log</sup> _≪ MG_<sup>_−_1).</sup> Hence _u_ 0( _za,b, B_ ) takes at most 2 values across _I_ , and for each value _ℓ∗_ ( _za,b, B_ ) takes at most 2 values, so _Ca,b_ := _{_ ( _y∗_ ( _za,b, B_ ) _, u_ 0( _za,b, B_ )) : ( _g_ 0 _, g_ 1) _∈I}_ contains _|Ca,b| ≤_ 4 admissible pairs. Moreover, _u_ 0( _·, B_ ) and _ℓ∗_ ( _·, B_ ) have fewer than 10<sup>3</sup> jump thresholds across [<sup><u>1</u></sup> 4<sup>_Eq_0</sup><sup>_G/q_0</sup><sup>_,_2</sup><sup>_Eq_0</sup><sup>_G/q_0],</sup> so ( _y∗_ ( _za,b, B_ ) _, u_ 0( _za,b, B_ )) = ( _y_ ¯ _a,b,_ ¯ _ua,b_ ) identically on _I_ outside a rounding-boundary set of size _O_ ( _MG_<sup>_−_1</sup><sup>_E_</sup> _q_<sup>2</sup> 0<sup>)</sup><sup>_≤e−_29(ln ln</sup><sup>_N_)2</sup><sup>_E_</sup> _q_<sup>2</sup> 0<sup>.</sup> Define _B_ bad- _a_ := _{_ ( _a, b_ ) _∈Bq_ 0 : gcd( _a, b_ ) = 1 _, ∃f ∈ S_ bad _, f | a}_ . Since every _f ∈S_ bad exceeds _LN_ (1 _/_ 3 _,_ 10 _._ 68) and _|S_ bad _| ≤ LN_ (1 _/_ 3 _,_ 1 _._ 48), we have _|B_ bad- _a| ≤ LN_ (1 _/_ 3 _, −_ 9 _._ 1) _Eq_<sup>2</sup> 0<sup>.</sup> Let _Bq_<sup>_∗_</sup> 0<sup>bethesetofnon-rounding-boundaryprimitive</sup> _E_<sup>2</sup> pairs in _Bq_ 0 _\ B_ bad- _a_ with _ab_<sup>_−_1</sup> mod _q_ 0 _∈Fq_<sup>ns</sup> 0<sup>,so</sup><sup>_|B_</sup> _q_<sup>_∗_</sup> 0<sup>_|_=(1</sup><sup>_−O_(</sup><sup>_e−_29(ln ln</sup><sup>_N_)2))</sup> _π_<sup><u>62</u></sup> 32 _<u>q</u>_ <u>0</u><sup>.</sup> Set _Ya,b_ := **1** _q_ 0∤ _g_ 0 _g_ 1 _, ag_ 1 _≡bg_ 0 (mod _q_ 0) _w_ ˜︁ _y_ ¯ _a,b,u_ ¯ _a,b_ ( _za,b_ ) and _W_ rat :=<sup>∑︁</sup> ( _a,b_ ) _∈Bq_<sup>_∗_</sup> 0<sup>_Ya,b_.</sup> _First moment on I._ Fix ( _a, b_ ) _∈Bq_<sup>_∗_</sup> 0<sup>and</sup><sup>_g_0</sup><sup>_∈I_(</sup><sup>_s_0)(</sup><sup>_q_0∤</sup><sup>_g_0).Since</sup><sup>_a≤Eq_</sup> 0<sup>_<q_0,valid</sup><sup>_g_1</sup><sup>_∈I_(</sup><sup>_s_1)</sup> form a progression _g_ 1<sup>min</sup> + _q_ 0 _s_ (0 _≤ s < S_ , _S_ = (1 + _o_ (1)) _LG/q_ 0), sending _za,b_ = _z_<sup>min</sup> + _as_ with modulus _a ≤ LN_ (2 _/_ 3 _,_ 0 _._ 17) _≤ Q_ AP( _y_ ¯ _a,b,_ ¯ _ua,b_ ) free of _S_ bad, span _H ∈_ [<sup><u>1</u></sup> 4<sup>_M_</sup> _G_<sup>_−_1</sup><sup>_z_¯</sup><sup>_a,b,_5</sup><sup>_M_</sup> _G_<sup>_−_1</sup><sup>_z_¯</sup><sup>_a,b_]</sup><sup>_⊆_</sup> [ _X_ 0 _LN_ (1 _/_ 3 _, −_ 1 _/_ 5) _, X_ 0 _e_<sup>_−_29(ln ln</sup><sup>_N_)2</sup> ], and gcd( _z_ 0 _, a_ ) = gcd( _g_ 0 _, a_ ). Using (1 _− p_<sup>_−_9</sup><sup>_/_10</sup> )<sup>_−_1</sup> = (1 + _p_<sup>_−_9</sup><sup>_/_10</sup> )(1 _− p_<sup>_−_9</sup><sup>_/_5</sup> )<sup>_−_1</sup> and _ζ_ (9 _/_ 5) _<_ 1 _._ 9, we bound 



<!-- Start of picture text -->
Pr [︁gcd( g 0 , a )  > B 1 / 4]︁ ≤ B− 1 / 40 ∑︂ d 1 / 10<br>g 0 ∈I ( s 0) (︃ d 1 + L 1 G )︃<br>d|a<br>≤ 2 B − 1 / 40 ∏︂ (︁1 +  p− 9 / 10)︁ ≤ LN (1 / 3 , − 0 . 44)  ≪ νa,b.<br>p|a<br><!-- End of picture text -->

Since _B_<sup>1</sup><sup>_/_4</sup> _≤ y_ ¯ _a,b_<sup>3</sup><sup>_/_10, Lemma 3.5(4)(a) and Lemma 3.5(3) yield E</sup><sup>_I_[</sup><sup>_Ya,b_] = (1+</sup><sup>_O_(</sup><sup>_e−_27(ln ln</sup><sup>_N_)2))</sup><sup>_νa,b/q_0</sup> and _µ_ rat := E _I_ [ _W_ rat] _≥ LN_ (1 _/_ 3 _,_ 3 _._ 82). _Second moment and Chebyshev concentration._ In E _I_ [ _W_ rat<sup>2] =∑︁</sup> **a** 1 _,_ **a** 2 _∈Bq_<sup>_∗_</sup> 0<sup>E</sup><sup>_I_[</sup><sup>_Y_</sup><sup>**a**</sup> 1<sup>_Y_</sup><sup>**a**</sup> 2<sup>],theindicator</sup> **1** _q_ 0∤ _g_ 0 _g_ 1 forces _Y_ **a** 1 _Y_ **a** 2 = 0 unless _a_ 1 _b_ 1<sup>_−_1</sup> _≡ a_ 2 _b_<sup>_−_</sup> 2<sup>1</sup> _≡ r_ (mod _q_ 0) for some _r ∈Fq_<sup>ns</sup> 0<sup>.Thediagonal</sup> **a** 1 = **a** 2 contributes _≤ µ_ rat _≤ LN_ (1 _/_ 3 _, −_ 3 _._ 81) _µ_<sup>2</sup> rat<sup>.</sup> For distinct **a** 1 _,_ **a** 2 _∈_ Λ _q_ 0 _,r ∩Bq_<sup>_∗_</sup> 0<sup>,put</sup><sup>_D_:=</sup><sup>_|a_1</sup><sup>_b_2</sup><sup>_−a_2</sup><sup>_b_1</sup><sup>_|/q_0</sup><sup>_∈_[1</sup><sup>_, LN_(1</sup><sup>_/_3</sup><sup>_,_4</sup><sup>_._01)].Since</sup><sup>_D≤_</sup> _y_ ¯ **a**<sup>0</sup><sup>_._</sup> 1<sup>23</sup> _< y_ ¯ **a**<sup>3</sup><sup>_/_</sup> 1<sup>10</sup> , _D_ has no divisor in _S_ bad and obeys gcd( _z_ 1 _, D_ ) _≤ D ≤ y_ ¯ **a**<sup>3</sup><sup>_/_</sup> 1<sup>10</sup> deterministically. Each fiber _{a_ 2 _g_ 1 _− b_ 2 _g_ 0 = _q_ 0 _z_ 2 _} ∩I_ has the form ( _g_ 0<sup>(0)</sup> + _a_ 2 _t, g_ 1<sup>(0)</sup> + _b_ 2 _t_ ) (0 _≤ t < Tz_ 2), along which _z_ **a** 1 = _z_ 1<sup>(0)</sup> _± Dt_ . Put _T_ min := _⌈LN_ (1 _/_ 3 _, −_ 0 _._ 19) _LG/Eq_ 0 _⌉_ . Because _a_ 2 _, b_ 2 _∈_ (0 _, Eq_ 0], every short fiber with _Tz_ 2 _< T_ min lies inside the two vertical boundary strips _I_ bdry = _I_ bdry<sup>(</sup><sup>_s_0)</sup><sup>_× I_(</sup><sup>_s_1)where</sup><sup>_g_0iswithin</sup> _Eq_ 0 _T_ min of the endpoints of _I_<sup>(</sup><sup>_s_0)</sup> . Applying Lemma 3.5(4)(a) along _g_ 1 _∈ I_<sup>(</sup><sup>_s_1)</sup> gives E _I_ [ **1** _I_ bdry _Y_ **a** 2] _≤ E_<sup>2</sup> 3 _LN_ (1 _/_ 3 _, −_ 0 _._ 19) _ν_ **a** 2 _/q_ 0, contributing _≤_ 3 _LN_ (1 _/_ 3 _, −_ 0 _._ 19) 31 _<u>qq</u>_ <u>00</u><sup>_µ_rat</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_, −_0</sup><sup>_._01)</sup><sup>_µ_</sup> rat<sup>2.Oninterior</sup> fibers _Tz_ 2 _≥ T_ min: 



<!-- Start of picture text -->
E 2<br>• if D ≥ D min := q 0<br>q 0 e− 35(ln ln  N )2, then H = 2 D⌊ ( Tz 2 − 1) / 2 ⌋ satisfies X 0 LN (1 / 3 , − 0 . 195) ≤<br>H ≤ X 0 e − 29(ln ln  N )2 , so Lemma 3.5(4)(a) and (3) yield<br><!-- End of picture text -->



<!-- Start of picture text -->
E I [︁ 1 I\I bdry Y a 1 Y a 2 ]︁ ≤ (︁1 +  O ( e− 27(ln ln  N )2))︁ ν a 1 ν a 2 ;<br>q 0<br><!-- End of picture text -->

33 

• if _D < D_ min (at most _O_ ( _e_<sup>_−_35(ln ln</sup><sup>_N_)2</sup> _Eq_<sup>2</sup> 0<sup>_/q_0)choicesof</sup><sup>**a**1per</sup><sup>**a**2),then6</sup><sup>_D_(</sup><sup>_z_1</sup><sup>_/H_)</sup><sup>_≤_</sup> 9 _z_ 1 _/T_ min _≤ LN_ (1 _/_ 3 _,_ 4 _._ 21) _≪_ ( _y_ ¯ **a** 1 _/_ 2)<sup>3</sup> (cancelling _D_ ), so Lemma 3.5(4)(b) with _u_<sup>_′_</sup> = 2 gives _≤_ (ln _N_ )<sup>4</sup> _ν_ **a** 1 _ν_ **a** 2 _/q_ 0, totaling _≪ e_<sup>_−_34(ln ln</sup><sup>_N_)2</sup> _µ_<sup>2</sup> rat<sup>.</sup> To compare<sup>∑︁</sup> **a** _∈_ Λ _q_ 0 _,r∩Bq_<sup>_∗_</sup> 0<sup>_ν_</sup><sup>**a**against</sup><sup>_µ_ratuniformlyover</sup><sup>_r∈F_</sup> _q_<sup>ns</sup> 0<sup>,partition</sup><sup>_Bq_</sup> 0<sup>into</sup><sup>_M_</sup> _G_<sup>2equal</sup> _E_<sup>2</sup> sub-boxes _S_ of area _AS_ = 32 _Mq_ <u>0</u> _G_<sup><u>2</u>,andbound</sup><sup>**1**gcd(</sup><sup>_a,b_)=1</sup><sup>_≤_∑︁</sup> _e|_ gcd( _a,b_ ) _, e≤E_ 1<sup>_µ_(</sup><sup>_e_) + ∑︁</sup> _e|_ gcd( _a,b_ ) _, e>E_ 1<sup>1</sup> _Eq_ <u>0</u> with _E_ 1 := _⌊LN_ (1 _/_ 3 _,_ 1 _/_ 2) _⌋_ . On each sub-box _S_ , since _MGE_ 1<sup>_≫ρ_0,areacomparisongives</sup> 



<!-- Start of picture text -->
AS<br>∑︂ ∑︂ µ ( e ) = π 62 q 0 (︂1 +  O (︁ LN (1 / 3 , − 0 . 49))︁ )︂<br>a ∈ Λ q 0 ,r∩S e| gcd( a,b )<br>e≤E 1<br><!-- End of picture text -->



<!-- Start of picture text -->
= 1 +  O ( LN (1 / 3 , − 0 . 49)) # { a ∈S : gcd( a, b ) = 1 },<br>q 0<br><!-- End of picture text -->

while _ν_ **a** varies by 1 + _O_ ( _e_<sup>_−_28(ln ln</sup><sup>_N_)2</sup> ) across each _S_ off the _O_ ( _MG_ ) jump-threshold sub-boxes (contributing _≪_ (ln _N_ )<sup>5</sup> _MG_<sup>_−_1</sup><sup>_µ_ratsincemax</sup><sup>_B_</sup> _q_ 0<sup>_ν/_min</sup><sup>_B_</sup> _q_ 0<sup>_ν≤_(ln</sup><sup>_N_)5byLemma3.5(3)).</sup> Summing the _e > E_ 1 tail globally across _Bq_ 0 contributes at most (max _Bq_ 0 _ν_ )<sup>∑︁</sup> _e_<sup>_E_</sup> =<sup>_q_0</sup> _E_ 1+1<sup>_|_Λ</sup><sup>_q_</sup> 0<sup>_,r∩_</sup> ( _e_<sup>_−_1</sup> _Bq_ 0) _| ≪_ (ln _N_ )<sup>5</sup> _LN_ (1 _/_ 3 _, −_ 1 _/_ 2) _µ_ rat by the proof of Lemma 3.6(2). Thus<sup>∑︁</sup> **a** _∈_ Λ _q_ 0 _,r∩Bq_<sup>_∗_</sup> 0<sup>_ν_</sup><sup>**a**</sup><sup>_≤_</sup> (1 + _O_ ( _e_<sup>_−_27(ln ln</sup><sup>_N_)2</sup> )) _µ_ rat for every _r ∈Fq_<sup>ns</sup> 0<sup>.Summingover</sup><sup>_r_yieldsVar</sup><sup>_I_(</sup><sup>_W_rat)</sup><sup>_≤_10</sup><sup>_−_5</sup><sup>_µ_</sup> rat<sup>2,so</sup> Chebyshev’s inequality gives Pr _I_ [ _W_ rat _<_<sup><u>3</u></sup> 4<sup>_µ_rat]</sup><sup>_<_2</sup><sup>_·_10</sup><sup>_−_4.</sup> _Squarefree pruning and slope-bin clustering._ Pairs ( _a, b_ ) _∈Bq_<sup>_∗_</sup> 0<sup>with</sup><sup>_p_2</sup><sup>_| za,b_for some</sup><sup>_p ∈P_(</sup><sup>_y_¯</sup><sup>_a,b_) have</sup> expected count at most<sup>∑︁</sup> ( _a,b_ ) ∑︁ _p∈P_ (¯ _ya,b_ )<sup>(</sup> 2 _pq_ **1** _<u>p</u>_ 0 _<u>|a</u>_<sup>+</sup> 2 _p_ **1**<sup><u>2</u></sup> _<u>pq</u>_ <u>∤0</u> _a_<sup>)</sup><sup>_≪B−_0</sup><sup>_._9</sup><sup>_E_</sup> _qq_<sup>2</sup> 00<sup>_≪_10</sup><sup>_−_8</sup><sup>_µ_rat,exceeding</sup> 8<sup><u>1</u></sup><sup>_µ_rat</sup> with probability _<_ 10<sup>_−_6</sup> . For every ( _g_ 0 _, g_ 1) _∈I ∩G_ box with _q_ 0 ∤ _g_ 0 _g_ 1 and _rq_<sup>rat</sup> 0<sup>_∈F_</sup> _q_<sup>ns</sup> 0<sup>,everyprime</sup> _ℓ | N_ satisfies _ℓ> B > Eq_<sup>2</sup> 0<sup>_/q_0and</sup><sup>_ℓ_∤</sup><sup>_q_0</sup><sup>_g_0</sup><sup>_g_1,removingdeterministicallyatmost</sup><sup>_ω_(</sup><sup>_N_)</sup><sup>_≤_log</sup> 2<sup>_N_</sup> pairs with gcd( _ag_ 1 _− bg_ 0 _, N_ ) _>_ 1 (by (3.2)). Thus _|Rq_ 0( _g_ 0 _, g_ 1) _| ≥_<sup><u>1</u></sup> 2<sup>_µ_rat</sup><sup>_≥LN_(1</sup><sup>_/_3</sup><sup>_,_3</sup><sup>_._80)holdsoff</sup> failure probability _<_ 3 _·_ 10<sup>_−_4</sup> . Finally,<sup>∑︁</sup> _|α−β|≤_ 1<sup>_NαNβ≤_3 ∑︁</sup> _α_<sup>_M_</sup> =1<sup>bins</sup><sup>_N_</sup> _α_<sup>2.Split</sup><sup>_Nα_=</sup><sup>_Nα,_good+</sup><sup>_Nα,_badaccording to (</sup><sup>_a, b_)</sup><sup>_∈B/_bad-</sup><sup>_a_</sup> versus ( _a, b_ ) _∈B_ bad- _a_ , so _Nα_<sup>2</sup><sup>_≤_2</sup><sup>_N_</sup> _α,_<sup>2</sup> good<sup>+ 2</sup><sup>_N_</sup> _α,_<sup>2</sup> bad<sup>.On</sup><sup>_{q_0∤</sup><sup>_g_0</sup><sup>_g_1</sup><sup>_,r_</sup> _q_<sup>rat</sup> 0<sup>_∈F_</sup> _q_<sup>ns</sup> 0<sup>_}_,</sup> 



<!-- Start of picture text -->
E I [︄ Mα ∑︂bins=1 Nα, 2 bad]︄ ≤ 31 E q 2 q 00 ( a,b )∑︂ ∈B bad- a Pr I [ ag 1 ≡ bg 0 (mod q 0)]<br>≤ LN (1 / 3 , − 9 . 0) q 0 ≤ LN (1 / 3 , − 8 . 5) µ 2 rat .<br>(︃ Eq 02 )︃2<br><!-- End of picture text -->

_E_<sup>2</sup> Each slope bin _Kα_ contains at most _q_ 0 _Mq_ bins0<sup>pointsofΛ</sup><sup>_q_0</sup><sup>_,r∩Bq_0forevery</sup><sup>_r∈F_</sup> _q_<sup>ns</sup> 0<sup>.For</sup><sup>_Nα,_good,</sup> every **a** _∈Rq_ 0( _g_ 0 _, g_ 1) obeys 1 _≤_ 4 _u_ cap ∑︁( _y,u_ ) _∈C_ **a**<sup>_w_˜︁</sup><sup>_y,u_(</sup><sup>_z_</sup><sup>**a**)(Lemma3.5(1)),andall</sup><sup>_ν_(</sup><sup>_z_¯</sup><sup>**a**;</sup><sup>_y, u_)</sup> agree within (ln _N_ )<sup>5</sup> (Lemma 3.5(3)). Expanding E _I_ [<sup>∑︁</sup> _α_<sup>_N_</sup> _α,_<sup>2</sup> good<sup>]overthe</sup><sup>_≤_16candidatepairs</sup> (( _y_ 1 _, u_ 1) _,_ ( _y_ 2 _, u_ 2)) _∈C_ **a** 1 _× C_ **a** 2: 

- the diagonal **a** 1 = **a** 2 gives _≤_ (ln _N_ )<sup>8</sup> _µ_ rat _≪ M_ bins<sup>_−_1</sup><sup>_µ_</sup> rat<sup>2;</sup> 

- • for distinct **a** 1 _,_ **a** 2 _∈_ Λ _q_ 0 _,r ∩_ ( _Bq_ 0 _\ B_ bad- _a_ ) in the same bin _Kα_ , boundary fibers _Tz_ 2 _< T_ min (in _I_ bdry) contribute at most 



<!-- Start of picture text -->
E 2<br>16(4 u cap) 2 q 0 ·  3 LN (1 / 3 , − 0 . 19)(ln  N ) 5 µ rat ≤ LN (1 / 3 , − 0 . 01) M bins − 1 µ rat 2 ;<br>q 0 M bins<br><!-- End of picture text -->

34 

- on interior fibers _Tz_ 2 _≥ T_ min, we have 6 _D_ ( _z_ 1 _/H_ ) _≤_ 9 _z_ 1 _/T_ min _≤ LN_ (1 _/_ 3 _,_ 4 _._ 21) _≪_ ( _y_ 1 _/_ 2)<sup>3</sup> , so Lemma 3.5(4)(b) with _u_<sup>_′_</sup> = 2 gives _≤_ (ln _N_ )<sup>3</sup> _ν_ ( _z_ ¯ **a** 1; _y_ 1 _, u_ 1) _·_ 2 _ν_ ( _z_ ¯ **a** 2; _y_ 2 _, u_ 2) _/q_ 0, and summing **a** 1 _E_<sup>2</sup> 

- over the _≤ q_ 0 _Mq_ bins0<sup>binpointsand</sup><sup>**a**2over</sup><sup>_Bq_0contributes</sup><sup>_≤_(ln</sup><sup>_N_)14</sup><sup>_M_</sup> bins<sup>_−_1</sup><sup>_µ_</sup> rat<sup>2.</sup> 

Therefore E _I_ [3<sup>∑︁</sup> _α_<sup>_N_</sup> _α_<sup>2]</sup><sup>_≤_(ln</sup><sup>_N_)15</sup><sup>_M_</sup> bins<sup>_−_1</sup><sup>_µ_</sup> rat<sup>2</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_, −_0</sup><sup>_._185)</sup><sup>_µ_2</sup> rat<sup>(since</sup><sup>_M_bins</sup><sup>_≥LN_(1</sup><sup>_/_3</sup><sup>_,_0</sup><sup>_._19</sup><sup>_−_</sup> _o_ (1))). By Markov’s inequality, Pr _I_ [3<sup>∑︁</sup> _α_<sup>_N_</sup> _α_<sup>2</sup><sup>_>LN_(1</sup><sup>_/_3</sup><sup>_, −_0</sup><sup>_._18)(</sup><sup><u>1</u></sup> 2<sup>_µ_rat)2]</sup><sup>_≤_4</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_0</sup><sup>_._005)</sup><sup>_<_</sup> 10<sup>_−_4</sup> , making the total failure probability _<_ 10<sup>_−_3</sup> _<_ 3001<sup>.</sup> 

**Lemma 4.4** (Local second-moment concentration across all descent levels) **.** _Let N ≥ N_ 0 _have no prime factors ≤ B, fix_ ( _g_ 0 _, g_ 1) _∈G_ box _, and fix a monic irreducible h_ 0 _∈_ F3[ _X_ ] _of odd degree d._ 

- (1) Algebraic nodes (0 _≤ j ≤ J −_ 1). _Fix ι ∈{_ 1 _,_ 2 _}, put ι_<sup>_′_</sup> := 3 _− ι, and fix a prime q ∈ Ij \ Q_ exc _and rq ∈{_ 0 _, . . . , q −_ 1 _} with_ ( _q, rq_ ) _non-skewed. Fix r ∈{_ 0 _, . . . , ⌈J/_ 2 _⌉} and primitive pairs_ **a** 0<sup>_∗, . . . ,_</sup><sup>**a**</sup> _r_<sup>_∗_</sup> _−_ 1<sup>_∈_Z2</sup><sup>_with_</sup><sup>**a**</sup> _t_<sup>_∗∈Bp_</sup> _t_<sup>(</sup><sup>_pt∈Ij_</sup> _t_<sup>_,jt_+1</sup><sup>_≥jt_+ 2</sup><sup>_,andjr−_1+ 2</sup><sup>_≤jwhenr≥_1)</sup> _and_ gcd( _a_<sup>_∗_</sup> _t_<sup>_g_1</sup><sup>_−b∗_</sup> _t_<sup>_g_0</sup><sup>_, N_)=1</sup><sup>_,suchthatq_∤</sup><sup>_R_anc:=∏︁</sup> 0 _≤t_ 1 _<t_ 2 _<r_<sup>_|b_</sup> _t_<sup>_∗_</sup> 1<sup>_a∗_</sup> _t_ 2<sup>_−a∗_</sup> _t_ 1<sup>_b∗_</sup> _t_ 2<sup>_|.Fixintegers_</sup> _yt,_<sup>_∗_</sup> 1<sup>_, y_</sup> _t,_<sup>_∗_</sup> 2<sup>_∈_[1</sup><sup>_, N_](0</sup><sup>_≤t < r_)</sup><sup>_withq_∤</sup><sup>_y_</sup> _t,ι_<sup>_∗′forall_0</sup><sup>_≤t < r,suchthatbothslices_</sup> 



<!-- Start of picture text -->
Uι := {︁ c ˜  ∈ B ˜︁ :  fc ˜( a t∗ ) =  y t,ι ∗ ( ∀t < r ) , fc ˜( rq,  1)  ≡ 0 (mod q )}︁ ,<br>Uι′ := {︁ c ˜  ∈ B ˜︁ :  fc ˜( a t∗ ) =  y t,ι ∗ ′ ( ∀t < r ) }︁<br><!-- End of picture text -->

_have nonempty intersection with B_<sup>˜︁</sup> core _. For_ **a** = ( _a, b_ ) _∈_ Λ _q,rq ∩Bq, let_ ( _y_ 1 _,_ **a** _, u_ 1 _,_ **a** ) _and_ ( _y_ 2 _,_ **a** _, u_ 2 _,_ **a** ) _be tuned to_ ( _Ma_<sup>_d_</sup> _/q, y_ ( _j_ )) _and_ ( _Ma_<sup>_d_</sup> _, y_ ( _j_ )) _, and define_ 

_ν_ 1( **a** ) := _ν_ ( _Ma_<sup>_d_</sup> _/q_ ; _y_ 1 _,_ **a** _, u_ 1 _,_ **a** ) _, ν_ 2( **a** ) := _ν_ ( _Ma_<sup>_d_</sup> ; _y_ 2 _,_ **a** _, u_ 2 _,_ **a** ) _, X_ **a** (˜ _c_<sup>(1)</sup> _,_ ˜ _c_<sup>(2)</sup> ) := _w_ ˜︁ _y_ 1 _,_ **a** _,u_ 1 _,_ **a** (︁ _fc_ ˜( _ι_ )( **a** ) _/q_ )︁˜︁ _wy_ 2 _,_ **a** _,u_ 2 _,_ **a** (︁ _fc_ ˜( _ι′_ )( **a** ))︁ _∈_ [0 _,_ 1] _, and µ_ node( _q_ ) :=<sup>∑︁</sup> **a** _∈_ Λ _q,rq ∩Bq,_ gcd( _a,b_ )=1<sup>_ν_1(</sup><sup>**a**)</sup><sup>_ν_2(</sup><sup>**a**)</sup><sup>_.LetA_clean</sup><sup>_bethesetfromLemma3.6_(4)</sup> ( _with yt_<sup>_∗_</sup> := _yt,_<sup>_∗_</sup> 1<sup>_y_</sup> _t,_<sup>_∗_</sup> 2<sup>)</sup><sup>_,put_</sup> _Z_ ˜︁clean :=<sup>∑︁</sup> **a** _∈A_ clean<sup>_X_</sup><sup>**a**</sup><sup>_,andfor_</sup><sup>**a**</sup><sup>_∈A_clean</sup><sup>_setY_forb(</sup><sup>**a**):=</sup> _R_ anc ∏︁ _rt_ =0 _−_ 1<sup>(∆</sup><sup>_t_(</sup><sup>**a**)</sup><sup>_y_</sup> _t,_<sup>_∗_</sup> 1<sup>_y_</sup> _t,_<sup>_∗_</sup> 2<sup>)</sup><sup>_._</sup> _Let E_ sk( **a** ) _be the event that fc_ ˜( _ι_ )( **a** ) _/q has a prime divisor in P_ bad( **a** _, Y_ forb( **a** ); _y_ 1 _,_ **a** ) _, or fc_ ˜( _ι′_ )( **a** ) _has a prime divisor in P_ bad( **a** _, Y_ forb( **a** ); _y_ 2 _,_ **a** ) _, or_ gcd( _fc_ ˜(1)( **a** ) _, fc_ ˜(2)( **a** )) _has a prime divisor in_ ( _B, y_ ( _j_ )] _. Then µ_ node( _q_ ) _≥ LN_ (1 _/_ 3 _,_ 2 _._ 04) _, and under_ ( _c_ ˜<sup>(</sup><sup>_ι_)</sup> _,_ ˜ _c_<sup>(</sup><sup>_ι′_)</sup> ) _∼_ PLap( _· | Uι∩L_<sup>˜︁</sup> _N_ ) _⊗_ PLap( _· | Uι′ ∩L_<sup>˜︁</sup> _N_ ) ( _as well as under_ P0( _· | Uι_ ) _⊗_ P0( _· | Uι′_ )) _:_ 



<!-- Start of picture text -->
E[ X a ]  ≤ (︁1 +  e− 26(ln ln  N )2 )︁ ν 1( a ) ν 2( a ) ( ∀ a ∈A clean) ,<br>Pr[︂ Z ˜︁clean < 1 2 µ node( q ) ]︂ ≤ e − 25(ln ln  N )2 , E ∑︂ X a 1 E sk( a ) ≤ LN (1 / 3 , − 0 . 4)  µ node( q ) .<br>[︄ a ∈A clean ]︄<br><!-- End of picture text -->

- (2) Level-0 rational roots. _For every q_ 0 _∈Q_ 0( _g_ 0 _, g_ 1) _, put X_ **a**<sup>(0)(</sup><sup>_c_˜(1)) :=</sup><sup>_w_˜︁</sup> _y_ 2 _,_ **a** _,u_ 2 _,_ **a**<sup>(</sup><sup>_f_</sup> _c_ ˜<sup>(1)(</sup><sup>**a**))(</sup><sup>_tunedto_</sup> ( _Ma_<sup>_d_</sup> _, Y_ 2)) _, µ_ root( _q_ 0) :=<sup>∑︁</sup> **a** _∈Rq_ 0 ( _g_ 0 _,g_ 1)<sup>_ν_(</sup><sup>_Mad_;</sup><sup>_y_2</sup><sup>_,_</sup><sup>**a**</sup><sup>_, u_2</sup><sup>_,_</sup><sup>**a**)</sup><sup>_,andE_</sup> sk<sup>(0)(</sup><sup>**a**) :=</sup><sup>_{∃p ∈P_bad(</sup><sup>**a**</sup><sup>_,_1;</sup><sup>_y_2</sup><sup>_,_</sup><sup>**a**) :</sup> _p | fc_ ˜(1)( **a** ) _}. Then µ_ root( _q_ 0) _≥ LN_ (1 _/_ 3 _,_ 2 _._ 80) _, and under c_ ˜<sup>(1)</sup> _∼_ PLap ( _as well as under_ P0) _,_ 



<!-- Start of picture text -->
E[ X a (0)]  ≤ (︁1 +  e− 26(ln ln  N )2 )︁ ν ( Mad ;  y 2 , a , u 2 , a ) ( ∀ a ∈Rq 0( g 0 , g 1)) ,<br>Pr ∑︂ X a (0) < 2 1 µ root( q 0) ≤ e − 25(ln ln  N )2 ,<br>[︄ ]︄<br>a ∈Rq 0 ( g 0 ,g 1)<br>E ∑︂ X a (0) 1 E sk(0) ( a ) ≤ LN (1 / 3 , − 0 . 4)  µ root( q 0) .<br>[︄ ]︄<br>a ∈Rq 0 ( g 0 ,g 1)<br><!-- End of picture text -->

35 

_Proof. Proof of_ (1) _: setup and shift parametrization._ By Lemma 2.8(3), _Ep_ 0 _>_ 8 _Ep_ 1 _> · · · >_ 8 _Eq_ , so _a_<sup>_∗_</sup> 0<sup>_> a_</sup> 1<sup>_∗> · · · > a∗_</sup> _r−_ 1<sup>_>_4</sup><sup>_Eq_.Thus</sup><sup>**a**</sup> 0<sup>_∗, . . . ,_</sup><sup>**a**</sup> _r_<sup>_∗_</sup> _−_ 1<sup>arepairwisedistinctandsatisfyLemma3.6(4).</sup> Across **a** = ( _a, b_ ) _∈Bq_ , _d_ ln(4 _/_ 3) _<_ Υ( _N_ ), so Lemma 3.5(3) shows _ν_ 1( **a** ) _ν_ 2( **a** ) _≥ LN_ (1 _/_ 3 _, −_ 1 _._ 94) and all values of _ν_ 1( **a** ) _ν_ 2( **a** ) agree within (ln _N_ )<sup>10</sup> ; Lemma 3.6(2) then gives _µ_ node( _q_ ) _≥ LN_ (1 _/_ 3 _,_ 2 _._ 04). We work first under P0( _· | Uι_ ) _⊗_ P0( _· | Uι′_ ), putting _U_ **a** ( _c_ ˜) := _w_ ˜︁ _y_ 1 _,_ **a** _,u_ 1 _,_ **a** ( _fc_ ˜( **a** ) _/q_ ) and _V_ **a** ( _c_ ˜) := _w_ ˜︁ _y_ 2 _,_ **a** _,u_ 2 _,_ **a** ( _fc_ ˜( **a** )). Fix distinct **a** 1 _,_ **a** 2 _∈A_ clean, set _n_ := _d − r −_ 1 _≥_ 5 and _P_ anc( _X, Y_ ) :=<sup>∏︁</sup><sup>_r_</sup> _t_ =0<sup>_−_1(</sup><sup>_b_</sup> _t_<sup>_∗X−a∗_</sup> _t_<sup>_Y_),and</sup> shift _fc_ ˜ by 



<!-- Start of picture text -->
n<br>3 P anc( X, Y  )( b 2 X − a 2 Y  ) ∑︂ wsX s ( −Y  ) n−s , w ∼ Unif(︁(Z  ∩ [ −W 0 , W 0]) n +1)︁ ,<br>s =0<br><!-- End of picture text -->

where _K_ sh :=<sup>∏︁</sup> _t<r_<sup>(2</sup><sup>_a_</sup> _t_<sup>_∗_)</sup><sup>_·_(2</sup><sup>_Eq_)</sup><sup>_≤LN_(2</sup><sup>_/_3</sup><sup>_,_0</sup><sup>_._58)and</sup><sup>_W_0:=</sup><sup>_⌊e−_32(ln ln</sup><sup>_N_)2</sup><sup>_W/_((</sup><sup>_d_+ 1)Λ0</sup><sup>_K_sh)</sup><sup>_⌋≥_</sup> _LN_ (2 _/_ 3 _,_ 7 _._ 40). The resulting coefficient shift **_δ_** ( _w_ ) preserves _Uι_ and _Uι′_ , leaves _fc_ ˜( **a** 2) fixed, and obeys _ε_ lip _≤ e_<sup>_−_32(ln ln</sup><sup>_N_)2</sup> . On _Uι_ , _fc_ ˜+ **_δ_** ( _w_ )( **a** 1) _/q_ = _z_ 0 + _ϵm_ 1 _Sn_ ( _w_ ) ( _ϵ ∈{±_ 1 _}_ ), where _z_ 0 := _fc_ ˜( **a** 1) _/q_ = (1 + _O_ ( _Kξ_<sup>_−_1))</sup><sup>_Ma_</sup> 1<sup>_d/q_(Lemma4.2(1))and</sup><sup>_m_1:=3 ∏︁</sup> _t<r_<sup>∆</sup><sup>_t_(</sup><sup>**a**1)</sup><sup>_·_(</sup><sup>_|b_2</sup><sup>_a_1</sup><sup>_−a_2</sup><sup>_b_1</sup><sup>_|/q_)</sup> satisfies ln _m_ 1 _≤_ 0 _._ 51 Λ2 _/_ 3( _N_ ) _<_ 1 _._ 05 Λ2 _/_ 3( _N_ ) _≤_ ln _Q_ AP( _y_ 1 _,_ **a** 1 _, u_ 1 _,_ **a** 1). On _Uι′_ , _m_ 2 := _qm_ 1 satisfies ln _m_ 2 _≤_ 0 _._ 85 Λ2 _/_ 3( _N_ ) _<_ ln _Q_ AP( _y_ 2 _,_ **a** 1 _, u_ 2 _,_ **a** 1). 

Check _g_ AP := gcd( _z_ 0 _, m_ 1). If _q | z_ 0 and _q | m_ 1, then _q |_ ( _z_ 0 + _ϵm_ 1 _Sn_ ( _w_ )) for all _w_ , so _U_ **a** 1( _c_ ˜ + **_δ_** ( _w_ )) _≡_ 0 (as _q > y_ ( _j_ ) _≥ y_ 1 _,_ **a** 1). Otherwise _q_ ∤ _g_ AP and 3 ∤ _z_ 0 (Lemma 4.2(1)), so _g_ AP _≤_ ( _|b_ 2 _a_ 1 _− a_ 2 _b_ 1 _|/q_ )<sup>∏︁</sup> _t<r_<sup>gcd(</sup><sup>_fc_˜(</sup><sup>**a**1)</sup><sup>_,_∆</sup> _t_<sup>_′_(</sup><sup>**a**1)).Foranyprimepower</sup><sup>_pe|_gcd(</sup><sup>_fc_˜(</sup><sup>**a**1)</sup><sup>_,_∆</sup><sup>_′_</sup> _t_<sup>(</sup><sup>**a**1)),usinggcd(</sup><sup>_a∗_</sup> _t_<sup>_, b∗_</sup> _t_<sup>) =</sup> gcd( _a_ 1 _, b_ 1) = 1: if _p_ ∤ _b_<sup>_∗_</sup> _t_<sup>, then</sup><sup>_p_∤</sup><sup>_b_1and</sup><sup>_b_</sup> 1<sup>_dy_</sup> _t,ι_<sup>_∗≡_(</sup><sup>_b_</sup> _t_<sup>_∗_)</sup><sup>_dfc_˜(</sup><sup>**a**1)</sup><sup>_≡_0(mod</sup><sup>_pe_); if</sup><sup>_p | b∗_</sup> _t_<sup>, then</sup><sup>_p_∤</sup><sup>_a∗_</sup> _t_<sup>_a_1and</sup> _a_<sup>_d_</sup> 1<sup>_y_</sup> _t,ι_<sup>_∗≡_(</sup><sup>_a_</sup> _t_<sup>_∗_)</sup><sup>_dfc_˜(</sup><sup>**a**1)</sup><sup>_≡_0(mod</sup><sup>_pe_).In either case</sup><sup>_pe| y_</sup> _t,ι_<sup>_∗_, so gcd(</sup><sup>_fc_˜(</sup><sup>**a**1)</sup><sup>_,_∆</sup> _t_<sup>_′_(</sup><sup>**a**1))</sup><sup>_≤_gcd(</sup><sup>_y_</sup> _t_<sup>_∗,_∆</sup><sup>_′_</sup> _t_<sup>(</sup><sup>**a**1))</sup><sup>_≤_</sup> _E_<sup>2</sup> _E_ gcd (Lemma 3.6(4)(ii)), whence _g_ AP _≤_ 4 _qq_<sup>_E_</sup> gcd<sup>_r≤LN_(1</sup><sup>_/_3</sup><sup>_,_4</sup><sup>_._02)</sup><sup>_≤_min(</sup><sup>_B, y_</sup> 1<sup>3</sup> _,_<sup>_/_</sup> **a**<sup>10</sup> 1<sup>).</sup> The same argument on _Uι′_ shows that either _q | fc_ ˜( **a** 1) (forcing _V_ **a** 1( _c_ ˜ + **_δ_** ( _w_ )) _≡_ 0) or gcd( _fc_ ˜( **a** 1) _, m_ 2) _≤ LN_ (1 _/_ 3 _,_ 4 _._ 02) _≤_ min( _B, y_ 2<sup>3</sup> _,_<sup>_/_</sup> **a**<sup>10</sup> 1<sup>).</sup> _Upper and lower moment bounds._ Apply Proposition 2.4 with _C_ = _a_ 1 (9 _n_ ( _n_ + 1) _a_ 1 _/W_ 0 _≤ LN_ (2 _/_ 3 _, −_ 7)), splitting at _R_ min := _⌊e_<sup>_−_32(ln ln</sup><sup>_N_)2</sup> _W_ 0 _a_<sup>_n_</sup> 1<sup>_⌋_.When (</sup><sup>**a**1</sup><sup>_,_</sup><sup>**a**2) is AP-admissible,</sup><sup>_m_1and</sup><sup>_m_2</sup> have no divisor in _S_ bad, and for all _R ∈_ [ _R_ min _, Rn_ ] we have _H/X_ 0 _∈_ [ _LN_ (1 _/_ 3 _, −_ 0 _._ 16) _, e_<sup>_−_60(ln ln</sup><sup>_N_)2</sup> ] _⊆_ [ _LN_ (1 _/_ 3 _, −_ 1 _/_ 5) _, e_<sup>_−_29(ln ln</sup><sup>_N_)2</sup> ] by Lemma 3.6(4)(i) and _|b_ 2 _a_ 1 _− a_ 2 _b_ 1 _| ≥ Eq_<sup>2</sup><sup>_/M_pair.</sup> Hence Lemma 3.5(4)(a) and (3) give 2 _R_ <u>1+1</u> ∑︁ _Rt_ = _−R_<sup>_w_˜︁</sup><sup>_y_</sup> 1 _,_ **a** 1<sup>_,u_</sup> 1 _,_ **a** 1<sup>(</sup><sup>_z_0+</sup><sup>_m_1</sup><sup>_t_)=(1+</sup><sup>_O_(</sup><sup>_e−_27(ln ln</sup><sup>_N_)2))</sup><sup>_ν_1(</sup><sup>**a**1)</sup> whenever _q_ ∤ _z_ 0, while _R < R_ min contributes at most _q_ ˜︁ _n_ (0)<sup>∑︁</sup> _|t|≤R_ min<sup>_w_˜︁</sup><sup>_≤_3</sup><sup>_e−_32(ln ln</sup><sup>_N_)2</sup><sup>_ν_1(</sup><sup>**a**1).By</sup> Lemma 4.2(3)(a) and (4), 



<!-- Start of picture text -->
E Uι [ U a 1 U a 2]  ≤ (︁1 + 4 e− 27(ln ln  N )2 )︁ ν 1( a 1) E Uι [ U a 2] + 2 LN (1 / 3 , − 5) ,<br>E Uι [ U a 1]  ≤ (︁1 + 4 e− 27(ln ln  N )2 )︁ ν 1( a 1) ,<br><!-- End of picture text -->

and identically for _V_ on _Uι′_ . 

For the matching lower bounds on E _Uι_ [ _U_ **a** 1] and E _Uι′_ [ _V_ **a** 1] (picking an AP-admissible partner **a** 2 _∈A_ clean via Lemma 3.6(4)), we control P0( _q_<sup>2</sup> _| fc_ ˜( **a** 1) _| Uι_ ) and P0( _q | fc_ ˜( **a** 1) _| Uι′_ ). Since _q_ ∤ _R_ anc and _b_ 1 _< q_ , at most one index _t_ 0 _< r_ obeys _q |_ ∆ _t_ 0( **a** 1) (equivalently _b_<sup>_∗_</sup> _t_ 0<sup>_rq≡a∗_</sup> _t_ 0 (mod _q_ )), and _q_<sup>2</sup> _|_ ∆ _t_ 0( **a** 1) holds for at most 1 primitive point **a** 1 _∈Bq_ (since _q_<sup>2</sup> _> Eq_<sup>2).Forall</sup> other **a** 1 _∈A_ clean, put _s_ := _vq_ ( _P_ anc( **a** 1)) _∈{_ 0 _,_ 1 _}_ . Shifting _fc_ ˜ by 3 _q_<sup>1</sup><sup>_−s_</sup> _P_ anc( _X, Y_ ) _w_ 0 _Y_<sup>_d−r_</sup> with _|w_ 0 _| ≤ W_ 0<sup>_′_:=</sup><sup>_⌊W/_(16(</sup><sup>_d_+ 1)Λ0</sup><sup>_q_1</sup><sup>_−s_∏︁</sup> _t<r_<sup>(2</sup><sup>_a∗_</sup> _t_<sup>))</sup><sup>_⌋≥LN_(2</sup><sup>_/_3</sup><sup>_,_7)</sup><sup>_≫q_preserves</sup><sup>_Uι_with</sup><sup>_ε_lip</sup><sup>_≤_</sup> 161 and adds 3( _q_<sup>_−s_</sup> _P_ anc( **a** 1)) _b_<sup>_d_</sup> 1<sup>_−r_</sup> _w_ 0 (coefficient coprime to _q_ ) to _fc_ ˜( **a** 1) _/q_ . Lemma 4.2(3)(a) ( _ε_ tail = _LN_ (1 _/_ 3 _, −_ 5)) and (4) give P0( _q_<sup>2</sup> _| fc_ ˜( **a** 1) _| Uι_ ) _≤ e_<sup>1</sup><sup>_/_16</sup> ( _B_<sup><u>2</u>+</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_5))</sup><sup>_≤_3</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_5).On</sup><sup>_Uι′_,</sup> if _q | P_ anc( **a** 1) then _q |_ ∆ _t_ 0( **a** 1), so ( _b_<sup>_∗_</sup> _t_ 0<sup>)</sup><sup>_dfc_˜(</sup><sup>**a**1)</sup><sup>_≡b_</sup> 1<sup>_dy_</sup> _t_<sup>_∗_</sup> 0 _,ι_<sup>_′̸≡_0(mod</sup><sup>_q_)identicallybyhypothesis</sup> 

36 

_q_ ∤ _yt_<sup>_∗_</sup> 0 _,ι_<sup>_′_;if</sup><sup>_q_∤</sup><sup>_P_anc(</sup><sup>**a**1),shiftingby3</sup><sup>_P_anc(</sup><sup>_X, Y_)</sup><sup>_w_0</sup><sup>_Yd−r_similarlyyieldsP0(</sup><sup>_q|fc_˜(</sup><sup>**a**1)</sup><sup>_|Uι′_)</sup><sup>_≤_</sup> _e_<sup>1</sup><sup>_/_16</sup> ( _B_<sup><u>2</u>+</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_5))</sup><sup>_≤_3</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_5).</sup> 

Because 3 _LN_ (1 _/_ 3 _, −_ 5) _≤ LN_ (1 _/_ 3 _, −_ 4) _νs_ ( **a** 1) _≪ e_<sup>_−_27(ln ln</sup><sup>_N_)2</sup> _νs_ ( **a** 1), outside a subset _Eq ⊆A_ clean of size _|Eq| ≤_ 1 we obtain E[ _X_ **a** 1] = (1 + _O_ ( _e_<sup>_−_27(ln ln</sup><sup>_N_)2</sup> )) _ν_ 1( **a** 1) _ν_ 2( **a** 1). Using _|A_ 0 _\ A_ clean _| ≤ e_<sup>_−_34(ln ln</sup><sup>_N_)2</sup> _|A_ 0 _|_ and (ln _N_ )<sup>10</sup> comparability gives E[ _Z_<sup>˜︁</sup> clean] _≥_ (1 _−_ 12 _e_<sup>_−_27(ln ln</sup><sup>_N_)2</sup> ) _µ_ node( _q_ ) _≥_ (1 _− e_<sup>_−_26(ln ln</sup><sup>_N_)2</sup> ) _µ_ node( _q_ ). Every AP-admissible pair ( **a** 1 _,_ **a** 2) _∈_ ( _A_ clean _\ Eq_ )<sup>2</sup> obeys 



<!-- Start of picture text -->
E[ X a 1 X a 2]  ≤ (︁1 + 25 e− 27(ln ln  N )2 )︁ E[ X a 1] E[ X a 2] ,<br><!-- End of picture text -->

while pairs meeting _Eq_ contribute at most 2E[ _Z_<sup>˜︁</sup> clean] _≤ LN_ (1 _/_ 3 _, −_ 2 _._ 02) _µ_ node( _q_ )<sup>2</sup> . _Non-admissible pairs, Chebyshev bound, and E_ sk _._ By Lemma 3.6(4), the remaining pairs in _A_<sup>2</sup> clean fall into three classes: 

- (i) diagonal **a** 1 = **a** 2: at most E[ _Z_<sup>˜︁</sup> clean] _≤ LN_ (1 _/_ 3 _, −_ 2 _._ 03) _µ_ node( _q_ )<sup>2</sup> ; 

- (ii) pairs with _m_ AP( **a** 1 _,_ **a** 2) divisible by some _f ∈S_ bad: at most<sup>∑︁</sup> **a** 2<sup>E[</sup><sup>_X_</sup><sup>**a**</sup> 2<sup>]</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_,_1</sup><sup>_._50)</sup><sup>_≤_</sup> _LN_ (1 _/_ 3 _, −_ 0 _._ 53) _µ_ node( _q_ )<sup>2</sup> ; 

- (iii) pairs with 0 _< |b_ 2 _a_ 1 _− a_ 2 _b_ 1 _| < Eq_<sup>2</sup><sup>_/M_pair:since</sup><sup>_|b_2</sup><sup>_a_1</sup><sup>_−a_2</sup><sup>_b_1</sup><sup>_| ≥q_, on</sup><sup>_R ≥R_minwe have</sup><sup>_H/z_0</sup><sup>_≥_</sup> _LN_ (1 _/_ 3 _, −_ 4 _._ 05). Put _u_<sup>_′_</sup> := _⌈_ 0 _._ 52 Λ2 _/_ 3( _N_ ) _/_ ln( _ys,_ **a** 1 _/_ 2) _⌉_ + 3, so _u_<sup>_′_</sup> _≤_ 0 _._ 031 Υ( _N_ ) _<_ 2 _us,_ **a** 1. Since ln _q ≤_ (<sup><u>16</u></sup> 9<sup>+ 10</sup><sup>_−_3) ln</sup><sup>_y_(</sup><sup>_j_)(Lemma2.8(3)),wehave(</sup><sup>_ys,_</sup><sup>**a**1</sup><sup>_/_2)3</sup><sup>_≥qB_,so(</sup><sup>_ys,_</sup><sup>**a**1</sup><sup>_/_2)</sup><sup>_u′_+1</sup><sup>_≥_</sup> _qBLN_ (2 _/_ 3 _,_ 0 _._ 52) _≥_ 6 _ms_ ( _z_ 0 _/H_ ). Lemma 3.5(4)(b) gives 

E[ _X_ **a** 1 _X_ **a** 2] _≤ LN_ (1 _/_ 3 _,_ 0 _._ 08) _ν_ 1( **a** 1) _ν_ 2( **a** 1) E[ _X_ **a** 2] _._ 

Using (ln _N_ )<sup>10</sup> comparability and Lemma 3.6(4)(b), these pairs contribute at most _LN_ (1 _/_ 3 _,_ 0 _._ 08 _−_ 0 _._ 14 + 0 _._ 01) _µ_ node( _q_ )<sup>2</sup> = _LN_ (1 _/_ 3 _, −_ 0 _._ 05) _µ_ node( _q_ )<sup>2</sup> . 

Hence Var( _Z_<sup>˜︁</sup> clean) _≤_ 30 _e_<sup>_−_27(ln ln</sup><sup>_N_)2</sup> _µ_ node( _q_ )<sup>2</sup> , and Chebyshev’s inequality yields Pr[ _Z_<sup>˜︁</sup> clean _<_ <u>12</u><sup>_µ_node(</sup><sup>_q_)]</sup><sup>_≤e−_25(ln ln</sup><sup>_N_)2.</sup> 

For _E_ sk( **a** 1), we have _a_ 1 _≥_ 4<sup><u>3</u></sup><sup>_Eq>_</sup> ~~√~~ _y_ ( _j_ ) and _Y_ forb( **a** 1) _≤ N_<sup>(</sup><sup>_r_+1)2+2</sup><sup>_r_</sup> _< N_<sup>_J_2+</sup><sup>_J_</sup> . Conditioned on _c_ ˜<sup>(</sup><sup>_ι_)</sup> , the product _Y_ cross of all primes in ( _B, y_ ( _j_ )] dividing _fc_ ˜( _ι_ )( **a** 1) is _≤ N_ , so _Y_ forb( **a** 1) _Y_ cross _≤ N_<sup>_J_2+2</sup><sup>_J_</sup> . Applying Lemma 3.6(3) along the shift of an AP-admissible partner **a** 2 with _u_<sup>_′_</sup> := _⌈_ 0 _._ 52 Λ2 _/_ 3( _N_ ) _/_ ln( _ys,_ **a** 1 _/_ 2) _⌉_ + 4 _≤_ 0 _._ 031 Υ( _N_ ) (giving ( _ys,_ **a** 1 _/_ 2)<sup>_u′_</sup> _≥ qBLN_ (2 _/_ 3 _,_ 0 _._ 52) _≥_ 6 _ms_ ( _z_ 0 _/H_ )) bounds E[ _X_ **a** 1 **1** _E_ sk( **a** 1)] by _LN_ (1 _/_ 3 _, −_ 0 _._ 80) _ν_ 1( **a** 1) _ν_ 2( **a** 1). _Proof of_ (2) _and transfer to_ PLap _._ For _q_ 0 _∈Q_ 0( _g_ 0 _, g_ 1), _|Rq_ 0( _g_ 0 _, g_ 1) _| ≥ LN_ (1 _/_ 3 _,_ 3 _._ 80) and _ν_ 2( **a** ) _≥ LN_ (1 _/_ 3 _, −_ 0 _._ 47) (Lemmas 2.8(4) and 3.5(3)) give _µ_ root( _q_ 0) _≥ LN_ (1 _/_ 3 _,_ 3 _._ 30) _> LN_ (1 _/_ 3 _,_ 2 _._ 80), with (ln _N_ )<sup>5</sup> comparability across _Bq_ 0. Shifting ˜ _c_<sup>(1)</sup> by 3<sup>∑︁</sup> _s_<sup>_d_</sup> =0<sup>_wsXs_(</sup><sup>_−Y_)</sup><sup>_d−s_(</sup><sup>_m_AP= 3) yields EP</sup> 0<sup>[</sup><sup>_X_</sup> **a**<sup>(0)] =</sup> (1 + _O_ ( _e_<sup>_−_27(ln ln</sup><sup>_N_)2</sup> )) _ν_ 2( **a** ) by Lemma 3.5(4)(a) and EP0[ _X_ **a**<sup>(0)</sup><sup>**1**</sup> _E_ sk<sup>(0)(</sup><sup>**a**)]</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_, −_0</sup><sup>_._90)</sup><sup>_ν_2(</sup><sup>**a**)by</sup> Lemma 3.6(3) ( _u_<sup>_′_</sup> = 1). For distinct **a** 1 _,_ **a** 2 _∈Rq_ 0( _g_ 0 _, g_ 1), the modulus _m_ 2 = 3 _q_ 0( _|b_ 2 _a_ 1 _− a_ 2 _b_ 1 _|/q_ 0) is free of _S_ bad (since _q_ 0 _∈Q/_ exc and _|b_ 2 _a_ 1 _− a_ 2 _b_ 1 _|/q_ 0 _≤ LN_ (1 _/_ 3 _,_ 4 _._ 01) _< y_ 2<sup>3</sup> _,_<sup>_/_</sup> **a**<sup>10</sup> 1<sup>).</sup> Pairs in nonadjacent slope bins _|α − β| ≥_ 2 obey _|b_ 2 _a_ 1 _− a_ 2 _b_ 1 _| ≥_ 645<sup>_E_</sup> _q_<sup>2</sup> 0<sup>_/M_bins,soon</sup><sup>_R≥R_minwehave</sup> _H/X_ 0 _≥ e_<sup>_−_96(ln ln</sup><sup>_N_)2</sup> _M_ bins<sup>_−_1</sup><sup>_≥LN_(1</sup><sup>_/_3</sup><sup>_, −_0</sup><sup>_._195)</sup><sup>_>LN_(1</sup><sup>_/_3</sup><sup>_, −_1</sup><sup>_/_5),givingEP</sup> 0<sup>[</sup><sup>_X_</sup> **a**<sup>(0)</sup> 1<sup>_X_</sup> **a**<sup>(0)</sup> 2<sup>]</sup><sup>_≤_(1+</sup> 8 _e_<sup>_−_27(ln ln</sup><sup>_N_)2</sup> )EP0[ _X_ **a**<sup>(0)</sup> 1<sup>]E</sup> P0<sup>[</sup><sup>_X_</sup> **a**<sup>(0)</sup> 2<sup>]byLemma3.5(4)(a).Distinctpairsinadjacentbins</sup><sup>_|α −β| ≤_1</sup> number at most _LN_ (1 _/_ 3 _, −_ 0 _._ 18) _|Rq_ 0 _|_<sup>2</sup> (Lemma 4.3), and Lemma 3.5(4)(b) with _u_<sup>_′_</sup> = 2 (since ( _y_ 2 _,_ **a** 1 _/_ 2)<sup>3</sup> _≥ LN_ (2 _/_ 3 _,_ 0 _._ 55) _≫_ 6 _m_ 2( _z_ 0 _/H_ )) gives EP0[ _X_ **a**<sup>(0)</sup> 1<sup>_X_</sup> **a**<sup>(0)</sup> 2<sup>]</sup><sup>_≤_(ln</sup><sup>_N_)4</sup><sup>_ν_</sup> 2<sup>(</sup><sup>**a**</sup> 1<sup>)E</sup> P0<sup>[</sup><sup>_X_</sup> **a**<sup>(0)</sup> 2<sup>],totaling</sup> _≤ LN_ (1 _/_ 3 _, −_ 0 _._ 17) _µ_ root( _q_ 0)<sup>2</sup> . 

Finally, in both (1) and (2), Lemma 2.8(3) yields<sup>∏︁</sup> _t<r_<sup>(2</sup><sup>_a_</sup> _t_<sup>_∗_)</sup><sup>_·_(2</sup><sup>_Eq_)2</sup><sup>_≤LN_(2</sup><sup>_/_3</sup><sup>_,_0</sup><sup>_._75)</sup><sup>_<_</sup> _LN_ (2 _/_ 3 _,_ 0 _._ 80), so Lemma 4.2(3)(c) transfers every single-side first moment, second moment, and 

37 

_E_ sk expectation to PLap( _· | Uι ∩ L_<sup>˜︁</sup> _N_ ) and PLap( _· | Uι′ ∩ L_<sup>˜︁</sup> _N_ ) within error _≪ LN_ (1 _/_ 3 _, −_ 3) _ν_ 1 _ν_ 2 _≪ e_<sup>_−_30(ln ln</sup><sup>_N_)2</sup> _ν_ 1 _ν_ 2, preserving every stated inequality. 

Before specifying our descent subroutine, we fix the algebraic evaluation notation for any pair of forms _f_ 1 _, f_ 2 obeying Lemma 4.2(1) with gcd( _c_ 1 _,dc_ 2 _,d, N_ ) = 1. For _ι ∈{_ 1 _,_ 2 _}_ , let _Kι_ := Q( _αι_ ) ( _fι_ ( _αι,_ 1) = 0), _θι_ := _cι,dαι ∈OKι_ , _Aι_ := Z[ _θι_ ] _⊆OKι_ , and _f_<sup>˜</sup> _ι_ ( _X_ ) := _c_<sup>_d_</sup> _ι,d_<sup>_−_1</sup><sup>_fι_(</sup><sup>_X/cι,d,_1)</sup><sup>_∈_Z[</sup><sup>_X_]be</sup> as in Proposition 2.5. Because gcd( _g_ 1 _, N_ ) = 1 and _g_ 1<sup>_df_˜</sup><sup>_ι_(</sup><sup>_cι,dmN_)</sup><sup>_≡cd_</sup> _ι,d_<sup>_−_1</sup><sup>_fι_(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_≡_0(mod</sup><sup>_N_),</sup> sending _θι ↦→ cι,dmN_ mod _N_ defines a ring homomorphism _φι_ : _Aι →_ Z _/N_ Z. For every primitive pair **a** = ( _a, b_ ) _∈_ Z<sup>2</sup> , put 



<!-- Start of picture text -->
γι ( a ) :=  cι,da − bθι ∈ Aι \ { 0 }, so that φι (︁ γι ( a ))︁ ≡ cι,dg 1 − 1 ( ag 1  − bg 0) (mod N ) .<br><!-- End of picture text -->

For any integer _m ≥_ 1, write `FactorPos` ( _m_ ) for the trivial empty factorization if _m_ = 1, and a recursive call to our main procedure `Factor` ( _m_ ) (Definition 6.1) if _m ≥_ 2. 

**Definition 4.5** (Bounded-budget randomized descent tree subroutine `DescentTree` ) **.** Given ( _N, g_ 0 _, g_ 1 _, f_ 1 _, f_ 2) with `ParamsValid` ( _N_ ) holding and gcd( _c_ 1 _,dc_ 2 _,d, N_ ) = 1, and a prime _q_ 0 _∈P_ 0( _g_ 0 _, g_ 1) with _q_ 0 ∤ _c_ 1 _,dc_ 2 _,d_ , define `DescentTree` ( _q_ 0) recursively. Every internal coordinate or Bernoulli uniform draw is capped at _⌈_ 10( _L_<sup>ˆ︁</sup> 1 + 1)<sup>2</sup> _⌉_ attempts, returning `FAIL` on timeout. 

- (1) _Root step_ ( _depth_ 0) _._ Set _rq_<sup>rat</sup> 0<sup>:=</sup><sup>_g_0</sup><sup>_g_</sup> 1<sup>_−_1</sup> mod _q_ 0; if ( _q_ 0 _, rq_<sup>rat</sup> 0<sup>)isskewed(Lemma3.6(2)),output</sup> `FAIL` . Set _T_ try _,_ 0 := _⌈_ 8( _L_<sup>ˆ︁</sup> 1 + 1)<sup>3</sup> _⌈Eq_<sup>2</sup> 0<sup>_/_(31</sup><sup>_q_0)</sup><sup>_⌉/_exp(2</sup><sup>_._75 ˆ︁Λ</sup> 1 _/_ 3<sup>)</sup><sup>_⌉_.Repeatupto</sup><sup>_T_try</sup><sup>_,_0independent</sup> trials: 

   - Draw **a** 0 = ( _a_ 0 _, b_ 0) _∼_ Unif(Λ _q_ 0 _,rq_ rat0<sup>_∩Bq_0) (capped at</sup><sup>_⌈_104(</sup><sup>_L_ˆ︁1+1)3</sup><sup>_⌉_proposals; output</sup><sup>`FAIL`</sup> if exceeded). Check gcd( _a_ 0 _, b_ 0) = 1 (else skip), and compute _g∗_ := gcd( _a_ 0 _g_ 1 _− b_ 0 _g_ 0 _, N_ ) (if 1 _< g∗ < N_ , output `SPLIT` ( _g∗_ ); if _g∗_ = _N_ , skip). 

   - Set _n_ rat := ( _a_ 0 _g_ 1 _− b_ 0 _g_ 0) _/q_ 0, _n_ alg := _f_ 1( **a** 0), and _n_<sup>_′_</sup> alg<sup>:=</sup><sup>_f_2(</sup><sup>**a**0).Check</sup><sup>_n_rat</sup><sup>_, n_alg</sup><sup>_, n′_</sup> alg<sup>_∈_</sup> Z _∩_ [1 _, ⌊_<sup><u>1</u></sup> 2 _~~√~~ N ⌋_ ] (else skip). Run `FactorPos` ( _n_ rat) and `FactorPos` ( _n_ alg), put ( _yr, ur_ ) := ( _y∗_ ( _n_ rat _, B_ ) _, u_ 0( _n_ rat _, B_ )) and ( _ya, ua_ ) := ( _y∗_ ( _Ma_<sup>_d_</sup> 0<sup>_, Y_2)</sup><sup>_, u_0(</sup><sup>_Mad_</sup> 0<sup>_, Y_2)),andcheck</sup><sup>_yr, ya≥_</sup> 2<sup>100</sup> (else skip). Verify _w_ ˜︁ _yr,ur_ ( _n_ rat) _>_ 0 and _vp_ ( _n_ rat) _≤_ 1 for all _p ∈P_ ( _yr_ ) (else skip). Compute _p_ acc := _w_ ˜︁ _ya,ua_ ( _n_ alg) _∈_ [0 _,_ 1] _∩_ Q and flip an exact Bernoulli( _p_ acc) coin; if 1, accept **a** 0 and exit the loop. 

- If no trial accepts, output `FAIL` . Otherwise run `FactorPos` ( _n_<sup>_′_</sup> alg<sup>),recordtherootrelation</sup> _q_ 0 _≡ c_<sup>_−_</sup> 1 _,d_<sup>1</sup><sup>_g_1</sup><sup>_n_</sup> rat<sup>_−_1</sup><sup>_φ_1(</sup><sup>_γ_1(</sup><sup>**a**0))(mod</sup><sup>_N_), and for every prime</sup><sup>_p_1</sup><sup>_∈_(</sup><sup>_B, Y_2] dividing</sup><sup>_n_algwith</sup><sup>_p_1∤</sup><sup>_c_1</sup><sup>_,d_</sup> and _vp_ 1( _n_ alg) odd: check _g∗_ := gcd( _p_ 1 _, N_ ) (if 1 _< g∗ < N_ , output `SPLIT` ( _g∗_ ); if _g∗_ = _N_ , output `FAIL` ), check _p_ 1 ∤ _b_ 0 (else output `FAIL` ), and call `AlgNode` (1 _, p_ 1 _, a_ 0 _b_<sup>_−_</sup> 0<sup>1</sup> mod _p_ 1; [( **a** 0 _, n_ alg _, n_<sup>_′_</sup> alg<sup>)]).</sup> 

- (2) _Algebraic node step_ _`AlgNode`_ ( _ι, q, rq_ ; _H_ ) _._ Here _q ∈ Ij_ (0 _≤ j ≤ J −_ 1) and _H_ = [( **a** _t_<sup>_∗, y_</sup> _t,_<sup>_∗_</sup> 1<sup>_, y_</sup> _t,_<sup>_∗_</sup> 2<sup>)]</sup> _t_<sup>_r_</sup> =0<sup>_−_1</sup> with 1 _≤ r ≤⌈J/_ 2 _⌉_ . Put _ι_<sup>_′_</sup> := 3 _− ι_ . Check _g∗_ := gcd( _q, N_ ) (if 1 _< g∗ < N_ , output `SPLIT` ( _g∗_ ); if _g∗_ = _N_ , output `FAIL` ). Verify that ( _q, rq_ ) is non-skewed, _q_ ∤ _yt,ι_<sup>_∗′_forall0</sup><sup>_≤t<r_,and</sup> _q_ ∤ _|b_<sup>_∗_</sup> _t_ 1<sup>_a∗_</sup> _t_ 2<sup>_−a∗_</sup> _t_ 1<sup>_b∗_</sup> _t_ 2<sup>_|_forall0</sup><sup>_≤t_1</sup><sup>_<t_2</sup><sup>_<r_;ifanycheckfails,output</sup><sup>`FAIL`.Set</sup><sup>_T_try(</sup><sup>_q_):=</sup> _⌈_ 8( _L_<sup>ˆ︁</sup> 1 + 1)<sup>3</sup> _⌈Eq_<sup>2</sup><sup>_/_(31</sup><sup>_q_)</sup><sup>_⌉/_exp(2</sup><sup>_._00 ˆ︁Λ</sup> 1 _/_ 3<sup>)</sup><sup>_⌉_.Repeatupto</sup><sup>_T_try(</sup><sup>_q_)independenttrials:</sup> 

   - Draw **a** = ( _a, b_ ) _∼_ Unif(Λ _q,rq ∩Bq_ ) (capped at _⌈_ 10<sup>4</sup> ( _L_<sup>ˆ︁</sup> 1 + 1)<sup>3</sup> _⌉_ proposals; output `FAIL` if exceeded). Check gcd( _a, b_ ) = 1 (else skip), and compute _g∗_ := gcd( _ag_ 1 _− bg_ 0 _, N_ ) (if 1 _< g∗ < N_ , output `SPLIT` ( _g∗_ ); if _g∗_ = _N_ , skip). 

   - For each 0 _≤ t < r_ : put ∆ _t_ := _|b_<sup>_∗_</sup> _t_<sup>_a −a∗_</sup> _t_<sup>_b|_,check1</sup><sup>_≤_∆</sup><sup>_t≤⌊_</sup><sup><u>1</u></sup> 2 _~~√~~ N ⌋_ and _M_ wed∆ _t ≥ a_<sup>_∗_</sup> _t_<sup>_Eq_</sup> (else skip), compute ∆<sup>_′_</sup> _t_<sup>:=∆</sup><sup>_t/qvq_(∆</sup><sup>_t_),run</sup><sup>`FactorPos`(∆</sup><sup>_′_</sup> _t_<sup>),andcheckfromitsprime</sup> 

38 

   - factorization that gcd(∆<sup>_′_</sup> _t_<sup>_, y_</sup> _t,_<sup>_∗_</sup> 1<sup>_y_</sup> _t,_<sup>_∗_</sup> 2<sup>)</sup><sup>_≤E_gcd,∏︁</sup> _p|_ ∆<sup>_′_</sup> _t_<sup>:</sup><sup>_∃_0</sup><sup>_≤t_1</sup><sup>_<t_2</sup><sup>_<r, p|_(</sup><sup>_b∗_</sup> _t_ 1<sup>_a∗_</sup> _t_ 2<sup>_−a∗_</sup> _t_ 1<sup>_b∗_</sup> _t_ 2<sup>)</sup><sup>_p ≤E_gcd,and</sup> ∏︁ _p|_ ∆<sup>_′_</sup> _t_<sup>:</sup><sup>_p_2</sup><sup>_≤H_0</sup><sup>_, vp_(∆</sup><sup>_′_</sup> _t_<sup>)</sup><sup>_≥_2</sup><sup>_p_min(</sup><sup>_vp_(∆</sup> _t_<sup>_′_)</sup><sup>_, eH_</sup> 0<sup>(</sup><sup>_p_))</sup> _≤ K_ 0 (else skip). 

- Put _Cι_ := _fι_ ( **a** ) _/q_ and _Cι′_ := _fι′_ ( **a** ). Check _Cι, Cι′ ∈_ Z _∩_ [1 _, ⌊_ 2<sup><u>1</u></sup> _~~√~~ N ⌋_ ] and _y_ 1 _,_ **a** _, y_ 2 _,_ **a** _≥_ 2<sup>100</sup> (with ( _ys,_ **a** _, us,_ **a** ) tuned as in Lemma 4.4(1); else skip). Run `FactorPos` ( _Cι_ ) and `FactorPos` ( _Cι′_ ), evaluate 



<!-- Start of picture text -->
p acc := w ˜︁ y 1 , a ,u 1 , a ( Cι ) w ˜︁ y 2 , a ,u 2 , a ( Cι′ )  ∈ [0 ,  1]  ∩ Q ,<br><!-- End of picture text -->

and flip an exact Bernoulli( _p_ acc) coin; if 1, accept **a** and exit the loop. 

If no trial accepts, output `FAIL` . Otherwise record ( _ι,_ **a** ), representing the congruence 1 _≡ cι,dc_<sup>_−_</sup> _ι_<sup>_′_</sup> _,d_<sup>1</sup><sup>_φι_(</sup><sup>_γι_(</sup><sup>**a**))</sup><sup>_−_1</sup><sup>_φι′_(</sup><sup>_γι′_(</sup><sup>**a**))(mod</sup><sup>_N_).</sup> If _j ≤ J −_ 3, then for each _s ∈{ι, ι_<sup>_′_</sup> _}_ and each prime _p_<sup>_′_</sup> _∈_ ( _B, y_ ( _j_ )] dividing _Cs_ with _p_<sup>_′_</sup> ∤ _cs,d_ and _vp′_ ( _Cs_ ) odd: check _g∗_ := gcd( _p_<sup>_′_</sup> _, N_ ) (if 1 _< g∗ < N_ , output `SPLIT` ( _g∗_ ); if _g∗_ = _N_ , output `FAIL` ), check _p_<sup>_′_</sup> ∤ _b_ (else output `FAIL` ), and call `AlgNode` recursively on ( _s, p_<sup>_′_</sup> _, ab_<sup>_−_1</sup> mod _p_<sup>_′_</sup> ; _H ∥_ [( **a** _, f_ 1( **a** ) _, f_ 2( **a** ))]). Propagate any `FAIL` or `SPLIT` immediately. 

**Lemma 4.6** (Path-telescoping global descent readiness) **.** _Let N ≥ N_ 0 _have no prime factors ≤ B, fix_ ( _g_ 0 _, g_ 1) _∈G_ box _satisfying |Q_ 0( _g_ 0 _, g_ 1) _| ≥_<sup><u>4</u></sup> 5<sup>_|P_0(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_|_(</sup><sup>_Lemma4.3_)</sup><sup>_,anddrawc_˜(1)</sup><sup>_,_˜</sup><sup>_c_(2)</sup><sup>_independently_</sup> _from_ Palg ( _Lemma 4.2_ (2)) _. Then:_ 

- (1) Deterministic tree size and cofactor bound. _Every execution of_ _`DescentTree`_ ( _q_ 0) _visits at most_ (log2 _N_ )<sup>_⌈J/_2</sup><sup>_⌉_+1</sup> _≤_ exp((ln ln _N_ )<sup>2</sup> ) _nodes in total, and every integer m passed to_ _`Factor` satisfies_ 2 _≤ m ≤ N_<sup>1</sup><sup>_/_10</sup> _≤⌊_<sup><u>1</u></sup> 2 _~~√~~ N ⌋._ 

- (2) Global descent readiness. _With probability at least_ 9 _/_ 10 _over_ ( _c_ ˜<sup>(1)</sup> _,_ ˜ _c_<sup>(2)</sup> ) _∼_ Palg _⊗_ Palg _, we have_ gcd( _c_ 1 _,dc_ 2 _,d, N_ ) = 1 _,_ gcd( _g_ 1<sup>_d−_1</sup> _f_ ˜ _ι_<sup>_′_(</sup><sup>_cι,dmN_)</sup><sup>_, N_) = 1(</sup><sup>_ι_= 1</sup><sup>_,_2)</sup><sup>_,andthesubset_</sup> 

_Q_ good := {︂ _q_ 0 _∈Q_ 0( _g_ 0 _, g_ 1) : _q_ 0 ∤ _c_ 1 _,dc_ 2 _,d, ω_ Prtree[︁ _`DescentTree`_ ( _q_ 0) _̸_ = _`FAIL`_ ]︁ _≥_ 1 _−_ (ln _N_ ) _−_ 2<sup>}︂</sup> _satisfies |Q_ good _| ≥_<sup><u>3</u></sup> 4<sup>_|P_0(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_|._</sup> 

_Proof. Proof of_ (1) _._ By Lemma 2.8(3), root children lie in<sup>⨆︁</sup><sup>_J_</sup> _j_ 1<sup>_−_</sup> =2<sup>1</sup><sup>_Ij_</sup> 1<sup>,andchildrenof</sup><sup>_q∈Ij_</sup> lie in ( _B, y_ ( _j_ )] =<sup>⨆︁</sup><sup>_J_</sup> _j_<sup>_′−_</sup> =<sup>1</sup> _j_ +2<sup>_Ij′_(emptyfor</sup><sup>_j∈{J−_2</sup><sup>_, J−_1</sup><sup>_}_).Hencerecursiondepthisatmost</sup> _r_ max := _⌊_ ( _J −_ 1) _/_ 2 _⌋_ + 1 _≤⌈J/_ 2 _⌉≤_ 0 _._ 65 ln ln _N_ . Since _CιCι′ ≤ N_ implies _ω_ ( _Cι_ ) + _ω_ ( _Cι′_ ) _≤_ log2 _N_ , the tree visits at most<sup>∑︁</sup><sup>_r_</sup> _r_<sup>max</sup> =0<sup>(log</sup> 2<sup>_N_)</sup><sup>_r≤_(log</sup> 2<sup>_N_)</sup><sup>_⌈J/_2</sup><sup>_⌉_+1</sup><sup>_≤_exp((ln ln</sup><sup>_N_)2)nodes.Everyevaluated</sup> integer obeys 1 _≤ fι_ ( **a** ) _≤_ 2 _MEQ_<sup>_d_</sup> 0<sup>=</sup><sup>_Nδτ/_2+</sup><sup>_o_(1)=</sup><sup>_N_1</sup><sup>_/_12+</sup><sup>_o_(1)</sup><sup>_≤N_1</sup><sup>_/_10,1</sup><sup>_≤n_rat</sup><sup>_≤_4</sup><sup>_EQ_</sup> 0<sup>_G/Q_0</sup><sup>_≤_</sup> _LN_ (2 _/_ 3 _,_ 3) _≤ N_<sup>1</sup><sup>_/_10</sup> , and 1 _≤_ ∆ _t ≤ EQ_<sup>2</sup> 0<sup>_≤LN_(2</sup><sup>_/_3</sup><sup>_,_0</sup><sup>_._35)</sup><sup>_≤N_1</sup><sup>_/_10.</sup> _Proof of_ (2) _: leading-coefficient and derivative coprimality._ Since the total-variation distance _d_ TV(P<sup>_⊗_</sup> alg<sup>2</sup><sup>_,_P</sup> Lap<sup>_⊗_2)isatmost2</sup><sup>_LN_(2</sup><sup>_/_3</sup><sup>_, −_1</sup><sup>_/_2),weworkunderP</sup><sup>_⊗_</sup> Lap<sup>2.ByLemma4.2(2),PLap(</sup><sup>_c_˜(</sup><sup>_ι_)</sup><sup>_∈/_</sup> _B_ ˜︁core) _≤ LN_ (1 _/_ 3 _, −_ 5 _/_ 2) and PLap( _∥c_ ˜( _ι_ ) _∥∞ >_<sup><u>5</u></sup> 8<sup>_W_)</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_, −_5).Put</sup><sup>_U_0:=</sup><sup>_⌊W/_(32(</sup><sup>_d_+1)Λ0</sup><sup>_G_)</sup><sup>_⌋≥_</sup> _LN_ (2 _/_ 3 _,_ 4 _._ 9) _≫ B_ . For any prime _p > B_ with _p_ ∤ _g_ 0 _g_ 1 (including all _p | N_ and all _q_ 0 _∈Q_ 0( _g_ 0 _, g_ 1)), shifting _fc_ ˜ by 3( _g_ 1 _X − g_ 0 _Y_ ) _uX_<sup>_d−_1</sup> with _u ∼_ Unif([ _−U_ 0 _, U_ 0]) preserves _L_<sup>˜︁</sup> _N_ with _ε_ lip _≤_ 16<sup><u>1</u>andadds</sup> 3 _g_ 1 _u_ ( _p_ ∤ 3 _g_ 1) to _cd_ ( _c_ ˜), hitting 0 mod _p_ with probability _≤ p_<sup><u>1</u>+</sup> 2 _U_ 01+1<sup>_<_</sup> _B_<sup><u>2</u>.ApplyingLemma4.2(2)</sup> and (4) on _U_ = _L_<sup>˜︁</sup> _N ∩ B_<sup>˜︁</sup> ( _ε_ tail = _LN_ (1 _/_ 3 _, −_ 5)) gives PLap( _p | cι,d_ ) _≤ e_<sup>1</sup><sup>_/_16</sup> ( _B_<sup><u>2</u>+</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_5))</sup><sup>_≤_</sup> 3 _LN_ (1 _/_ 3 _, −_ 5). Likewise, modulo _N_ we have the congruence 



<!-- Start of picture text -->
∂fι<br>g 1 d− 1 f ˜ ι ′ ( cι,dmN )  ≡ cd ι,d − 2 ∂X ( g 0 , g 1) (mod N ) .<br><!-- End of picture text -->

39 

Shifting _fc_ ˜ by 3( _g_ 1 _X − g_ 0 _Y_ ) _uY_<sup>_d−_1</sup> leaves _cι,d_ unchanged and adds 3 _g_ 1<sup>_du_to</sup> _∂X_<sup>_<u>∂fι</u>_(</sup><sup>_g_0</sup><sup>_, g_1).Hence</sup> PLap(︁ _p_ ∤ _cι,d, p | g_ 1 _d−_ 1 _f_ ˜ _ι_<sup>_′_(</sup><sup>_cι,dmN_)</sup> )︁ _≤_ 3 _LN_ (1 _/_ 3 _, −_ 5). Summing over all _ω_ ( _N_ ) _≤_ log2 _N_ primes _p | N_ and _ι ∈{_ 1 _,_ 2 _}_ shows 



<!-- Start of picture text -->
P ⊗ Lap 2 [︁ ∃ι  : gcd( cι,d, N )  >  1 or gcd(︁ g 1 d− 1 f ˜ ι ′ ( cι,dmN ) , N )︁ >  1]︁ ≤ LN (1 / 3 , − 4 . 9) .<br><!-- End of picture text -->

_Local goodness and backward path telescoping._ Fix _q_ 0 _∈Q_ 0( _g_ 0 _, g_ 1). Call a node _valid_ if it passes all entry checks of Definition 4.5 and its prime _q_ lies outside _Q_ exc, and _locally good_ if _Z_<sup>˜︁</sup> clean _≥_<sup><u>1</u></sup> 2<sup>_µ_node(</sup><sup>_q_)</sup> (or<sup>∑︁</sup> **a** 0 _∈Rq_ 0 ( _g_ 0 _,g_ 1)<sup>_X_</sup> **a**<sup>(0)</sup> 0<sup>_≥_</sup><sup><u>1</u></sup> 2<sup>_µ_root(</sup><sup>_q_0)atdepth0).Because</sup><sup>_|_Λ</sup><sup>_q,rq∩Bq| ≤⌈E_</sup> _q_<sup>2</sup><sup>_/_(31</sup><sup>_q_)</sup><sup>_⌉_(Lemma3.6(2))</sup> and every range guard holds automatically for _N ≥ N_ 0, the pairs passing the deterministic filter of `AlgNode` coincide identically with _A_ alg of Lemma 3.6(4). 

_<u>µ</u>_ <u>node(</u> _<u>q</u>_ <u>)</u> At any locally good valid node, each trial accepts with probability at least 2 _|_ Λ _q,rq ∩Bq|_<sup>_≥L_</sup> 2<sup>_<u>N</u>_</sup> _⌈E_<sup><u>(</u></sup> _q_<sup>12</sup><sup>_<u>/</u>_</sup> _/_<sup>3</sup> (31<sup>_<u>,</u>_2</sup><sup>_._</sup> _q_<sup>00</sup> ) _⌉_<sup><u>)</u>.</sup> Exhausting _T_ try( _q_ ) trials or hitting any internal proposal/coin cap has probability at most _e_<sup>_−_4(ln</sup><sup>_N_)2</sup> . Conditioned on no timeout, each **a** _∈A_ alg is chosen with probability _X_ **a** _/Z_<sup>˜︁</sup> alg _≤ µ_ node2 ( _q_ )<sup>_X_</sup><sup>**a**,</sup> falling inside _A_ alg _\ A_ clean with probability at most<sup>5</sup><sup>_L_</sup> <u>1</u><sup>_<u>N</u>_</sup><sup><u>(1</u></sup><sup>_<u>/</u>_3</sup><sup>_<u>,</u>_1</sup><sup>_._50)</sup> _≤ LN_ (1 _/_ 3 _, −_ 0 _._ 50) (Lemma 3.6(4)). 2<sup>_µ_node(</sup><sup>_q_)</sup> Moreover, if node _t_ picks **a** _t_<sup>_∗∈A_cleanwithouttriggering</sup><sup>_E_sk(</sup><sup>**a**</sup> _t_<sup>_∗_)—andat</sup><sup>_t_=0,no</sup><sup>_p_1</sup><sup>_∈_(</sup><sup>_B, Y_2]</sup> divides gcd( _f_ 1( **a** 0<sup>_∗_)</sup><sup>_, f_2(</sup><sup>**a**</sup> 0<sup>_∗_)),whichforeach</sup><sup>_p_1∤</sup><sup>_b_</sup> 0<sup>_∗_hasconditionalprobability</sup><sup>_≤_3</sup><sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_5)over</sup> _c_ ˜<sup>(2)</sup> by Lemma 4.2(2),(4) using the shift 3( _g_ 1 _X − g_ 0 _Y_ ) _uY_<sup>_d−_1</sup> since _p_ 1 ∤ _q_ 0 _n_ rat = _a_<sup>_∗_</sup> 0<sup>_g_1</sup><sup>_−b∗_</sup> 0<sup>_g_0—then</sup> every candidate child ( _ιt_ +1 _, pt_ +1 _, rt_ +1) (even without filtering on _pt_ +1 ∤ _cιt_ +1 _,d_ ) is valid and satisfies every hypothesis of Lemma 4.4(1). 

Consequently, on _B_<sup>˜︁</sup> core<sup>2</sup><sup>_∩{q_0∤</sup><sup>_c_1</sup><sup>_,dc_2</sup><sup>_,d}_,theevent</sup><sup>`DescentTree`(</sup><sup>_q_0) =</sup><sup>`FAIL`impliesthatforsome</sup> **a** 0<sup>_∗_</sup> **a** _r_<sup>_∗_</sup> _−_ 1 _r ∈{_ 0 _, . . . , r_ max _}_ , along a valid chain _q_ 0 _−→· · · −−−→_ ( _ιr, pr, rr_ ) with each **a** _t_<sup>_∗∈A_clean,node</sup><sup>_r_</sup> either fails local goodness, times out, picks **a** _r_<sup>_∗∈A_alg</sup><sup>_\ A_clean,orpicks</sup><sup>**a**</sup> _r_<sup>_∗∈A_cleanandtriggers</sup> _E_ sk( **a** _r_<sup>_∗_)(orcross-divisibilityat</sup><sup>_r_= 0).Relaxingthechildfilter</sup><sup>_p′_∤</sup><sup>_cs,d_makesthesetof</sup><sup>_≤_log</sup> 2<sup>_N_</sup> candidate children at each step _t_ a deterministic function of ( **a** _t_<sup>_∗, f_1(</sup><sup>**a**</sup> _t_<sup>_∗_)</sup><sup>_, f_2(</sup><sup>**a**</sup> _t_<sup>_∗_)).Conditioned</sup> on ( _f_ 1( **a** _t_<sup>_∗_)</sup><sup>_, f_2(</sup><sup>**a**</sup> _t_<sup>_∗_))</sup><sup>_r_</sup> _t_ =0<sup>_−_1—whichdefinesaslice</sup><sup>_Ur,_1</sup><sup>_× Ur,_2intersecting</sup><sup>_B_˜︁</sup> core<sup>2,notingthat</sup><sup>_pr|y_</sup> _r_<sup>_∗_</sup> _−_ 1 _,ιr_ automatically enforces _fc_ ˜( _rr,_ 1) _≡_ 0 (mod _pr_ )—Lemma 4.4(1),(2) bound the conditional failure probability at node _r_ by _e_<sup>_−_25(ln ln</sup><sup>_N_)2</sup> + _e_<sup>_−_4(ln</sup><sup>_N_)2</sup> + _LN_ (1 _/_ 3 _, −_ 0 _._ 50)+2 _LN_ (1 _/_ 3 _, −_ 0 _._ 4) _≤_ 2 _e_<sup>_−_25(ln ln</sup><sup>_N_)2</sup> . Telescoping backwards over _t_ = _r −_ 1 _, . . . ,_ 0 via the tower property—using candidate-child count _≤_ log2 _N_ , monotonicity of the core-nonemptiness events _{Ut,ι ∩ B_<sup>˜︁</sup> core _̸_ = _∅}_ , and the smoothnesscancelling bound 



<!-- Start of picture text -->
2<br>a t ∗∈A ∑︂ clean µt E[︁ X a t∗ ( f 1( a s ∗ ) , f 2( a s ∗ )) s<t ]︁ ≤ 2(︁1 +  e− 26(ln ln  N )2 )︁ <  3<br><!-- End of picture text -->

from Lemma 4.4—yields 



<!-- Start of picture text -->
EP ⊗ Lap2 [︂ 1 B ˜︁core 2 (︁ 1 q 0 |c 1 ,dc 2 ,d + ω Prtree [ DescentTree ( q 0) =  FAIL ] )︁ ]︂<br>r max<br>≤ 6 LN (1 / 3 , − 5) + ∑︂ (3 log2  N ) r ·  2 e − 25(ln ln  N )2 ≤ e − 23(ln ln  N )2 .<br>r =0<br><!-- End of picture text -->

Since _e_<sup>_−_23(ln ln</sup><sup>_N_)2</sup> _≪_ (ln _N_ )<sup>_−_6</sup> , summing over _q_ 0 _∈Q_ 0( _g_ 0 _, g_ 1) gives EP _⊗_ Lap2<sup>[</sup><sup>**1**</sup> _B_<sup>˜︁</sup> core<sup>2</sup><sup>_|Q_0(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_\Q_good</sup><sup>_|_]</sup><sup>_≤_</sup> (ln _N_ )<sup>_−_4</sup> _|Q_ 0( _g_ 0 _, g_ 1) _|_ . Applying Markov’s inequality and adding the _¬B_<sup>˜︁</sup> core<sup>2, gcd, and</sup><sup>_d_TVprobabilities</sup> yields _|Q_ good _| ≥_ (<sup><u>4</u></sup> 5<sup>_−o_(1))</sup><sup>_|P_0(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_| ≥_</sup> 4<sup><u>3</u></sup><sup>_|P_0(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_|_withprobabilityatleast9</sup><sup>_/_10.</sup> 

40 

## **5 Algebraic Square Certification,** 3 **-Adic Newton Roots, and Fruitfulness** 

This section supplies the three algebraic pillars that convert descended relations into a nontrivial congruence of squares modulo _N_ . First, Lemma 5.1 bounds the enlarged square-obstruction group _VA_<sup>_′_</sup> _ι_<sup>_/_(</sup><sup>_K_</sup> _ι_<sup>_×_)2and eliminates all but a 2-dimensional kernel using random degree-1 quadratic characters</sup> certified by Stark’s lemma, Landau–Page repulsion, and the effective Chebotarev density theorem. Second, Lemma 5.2 extracts exact algebraic square roots deterministically via quadratic 3-adic Newton–Hensel lifting in the unramified extension Z3[ _θι_ ]. Third, Lemma 5.3 proves that hiding each secret root _zm_ until after _Y_ is computed yields an exact splitting probability of 1 _−_ 2<sup>1</sup><sup>_−ω_(</sup><sup>_N_)</sup> _≥_ 1 _/_ 2. 

**Lemma 5.1** (Enlarged obstruction group and Stark–Chebotarev square certification) **.** _Let N ≥ N_ 0 _. For ι ∈{_ 1 _,_ 2 _}, let fι_ = _fc_ ˜( _ι_ ) _satisfy Lemma 4.2_ (1) _with_ gcd( _cι,d, N_ ) = 1 _, and let Kι, θι, Aι, f_<sup>˜</sup> _ι, γι_ ( _a, b_ ) _be as in Section 4, with_ ∆<sup>˜</sup> _ι_ := disc( _f_<sup>˜</sup> _ι_ ) _̸_ = 0 _._ 

- (1) Local length away from _cι,d_ . _For every primitive pair_ ( _a, b_ ) _∈_ Z<sup>2</sup> _and every prime p_ ∤ _cι,d: we have NKι/_ Q( _γι_ ( _a, b_ )) = _c_<sup>_d_</sup> _ι,d_<sup>_−_1</sup><sup>_fι_(</sup><sup>_a, b_)</sup><sup>_;ifp_∤</sup><sup>_fι_(</sup><sup>_a, b_)</sup><sup>_,thenl_p</sup><sup>_,Aι_(</sup><sup>_γι_(</sup><sup>_a, b_)) = 0</sup><sup>_forall_p</sup><sup>_∈_Max(</sup><sup>_Aι_)</sup> _containing p; and if p | fι_ ( _a, b_ ) _, then p_ ∤ _b, l_ p _,Aι_ ( _γι_ ( _a, b_ )) = _vp_ ( _fι_ ( _a, b_ )) _at the unique degree-_ 1 _maximal ideal_ p = ( _p, θι −_ ( _cι,dab_<sup>_−_1</sup> mod _p_ )) _of Aι, and l_ p _′,Aι_ ( _γι_ ( _a, b_ )) = 0 _at every other maximal ideal_ p<sup>_′_</sup> _∋ p of Aι._ 

- (2) Enlarged obstruction group _VA_<sup>_′_</sup> _ι_<sup>.</sup><sup>_Define_</sup> 



<!-- Start of picture text -->
VA ′ ι := {︁ x ∈ Kι× :  l p ,A ι ( x )  ≡ 0 (mod 2) ∀ p  ∈ Max( Aι ) with char( Aι/ p) ∤ cι,d }︁ ,<br>Hι ′ :=  V A ′ ι / ( K ι × )2 .<br><!-- End of picture text -->

_Then Dι_ := dimF2( _Hι_<sup>_′_)</sup><sup>_≤_2</sup><sup>_d_log</sup> 2<sup>(</sup><sup>_|_˜∆</sup><sup>_ι|_+4)+</sup><sup>_d_+</sup><sup>_d_log</sup> 2<sup>_cι,d≤_(ln</sup><sup>_N_)2</sup><sup>_,andeverynontrivialclass_</sup> [ _x_ ] _∈ Hι_<sup>_′\ {_0</sup><sup>_}yieldsaquadraticextensionL_</sup> [ _x_ ]<sup>:=</sup><sup>_Kι_(</sup><sup>_~~√~~_</sup> _<u>x</u>_ <u>)</u> _of degree_ 2 _d over_ Q _with absolute discriminant |_ ∆ _L_ [ _x_ ] _| ≤_ 4<sup>_d_</sup> _cι,d_<sup>_d|_˜∆</sup><sup>_ι|d_+3</sup><sup>_._</sup> 

- (3) Adleman character columns and 3-vector certification. _Define_ 



<!-- Start of picture text -->
I ch( ι ) := {︂( ℓ, s ) :  ℓ prime, 2 1 x ch < ℓ ≤ x ch , ℓ ∤ 2 N  ˜∆ ι,<br>s ∈{ 0 , . . . , ℓ − 1 }, f ˜ ι ( s )  ≡ 0 (mod ℓ ) .<br>}︂<br><!-- End of picture text -->

_For_ ( _ℓ, s_ ) _∈I_ ch( _ι_ ) _, setting_ L := ( _ℓ, θι − s_ ) _OKι, the formula_ 



<!-- Start of picture text -->
χ ¯ ℓ,s ([ x ]) := ∈{± 1 }<br>(︃ xℓ− ordL( ℓx ) mod L )︃<br><!-- End of picture text -->

_defines a group homomorphism χ_ ¯ _ℓ,s_ : _Hι_<sup>_′→{±_1</sup><sup>_}.Foreveryproductx_=∏︁</sup> _ν_<sup>_γι_(</sup><sup>_aν, bν_)</sup><sup>_σν∈_</sup> _VA_<sup>_′_</sup> _ι_<sup>(</sup><sup>_σν∈{±_1</sup><sup>_}_)</sup><sup>_ofprimitivepairswhoseprimedivisorsof|fι_(</sup><sup>_aν, bν_)</sup><sup>_|liein_[1</sup><sup>_, Q_0]</sup><sup>_∪{p_:</sup> _p | cι,d}, each Legendre symbol χℓ,s_ ( _γι_ ( _aν, bν_ )) := (︁ _cι,daνℓ−bν s_ )︁ _lies in {±_ 1 _} and χ_ ¯ _ℓ,s_ ([ _x_ ]) = ∏︁ _ν_<sup>_χℓ,s_(</sup><sup>_γι_(</sup><sup>_aν, bν_))</sup><sup>_._</sup> 

_Sampling L_ ch := 4 _⌈_ ( _L_<sup>ˆ︁</sup> 1 + 1)<sup>2</sup> _⌉_ + 40 _i.i.d. uniform elements_ ( _ℓι,j, sι,j_ ) _∈I_ ch( _ι_ ) ( _ι ∈{_ 1 _,_ 2 _}_ ) _takes expected bit operations ≤ LN_ (1 _/_ 3 _,_ 7) _and deterministic space ≤ LN_ (1 _/_ 3 _,_ 4) ( _capping outer proposals at ⌈_ exp(2Λ<sup>ˆ︁</sup> 1 _/_ 3) _⌉ and Cantor–Zassenhaus splits at ⌈_ 20 _d_ ( _L_<sup>ˆ︁</sup> 1 + 1)<sup>2</sup> _⌉ couples identically to the uncapped sampler off probability ≤ LN_ (1 _/_ 3 _, −_ 1)) _. With probability at least_ 99 _/_ 100 _, the joint kernel E_ 1 _× E_ 2 _⊆ H_ 1<sup>_′× H_</sup> 2<sup>_′ofall_2</sup><sup>_L_ch</sup><sup>_homomorphismssatisfies_dimF</sup> 2<sup>(</sup><sup>_E_1</sup><sup>_× E_2)</sup><sup>_≤_2</sup><sup>_._</sup> 

41 

_Proof. Proof of_ (1) _._ Writing _f_<sup>˜</sup> _ι_ ( _X_ ) =<sup>∏︁</sup><sup>_d_</sup> _k_ =1<sup>(</sup><sup>_X−θι,k_)gives</sup><sup>_N_</sup> _Kι/_ Q<sup>(</sup><sup>_γι_(</sup><sup>_a, b_)) =</sup><sup>_cd_</sup> _ι,d_<sup>_−_1</sup><sup>_fι_(</sup><sup>_a, b_)(bothfor</sup> _b̸_ = 0 and for _b_ = 0 _, a_ = _±_ 1). Fix a prime _p_ ∤ _cι,d_ and p _∈_ Max( _Aι_ ) with _p ∈_ p. If _γι_ ( _a, b_ ) _∈_ p, then gcd( _a, b_ ) = 1 and _p_ ∤ _cι,d_ force _p_ ∤ _b_ , so _θι − s_ 0 _∈_ p where _s_ 0 := _cι,dab_<sup>_−_1</sup> mod _p ∈{_ 0 _, . . . , p −_ 1 _}_ . Hence _f_<sup>˜</sup> _ι_ ( _s_ 0) _≡_ 0 (mod _p_ ) (so _p | fι_ ( _a, b_ )), and p = ( _p, θι − s_ 0) uniquely with _Aι/_ p<sup>_∼_</sup> = F _p_ . Comparing [ _Aι,_ ( _p_ ) : _γι_ ( _a, b_ ) _Aι,_ ( _p_ )] = _p_<sup>_vp_(</sup><sup>_c_</sup> _ι,d_<sup>_d−_1</sup><sup>_fι_(</sup><sup>_a,b_))</sup> = _p_<sup>_vp_(</sup><sup>_fι_(</sup><sup>_a,b_))</sup> with<sup>∏︁</sup> p _∋p_<sup>(#</sup><sup>_Aι/_p)</sup><sup>_l_p</sup><sup>_,Aι_(</sup><sup>_γι_(</sup><sup>_a,b_))proves(1).</sup> _Proof of_ (2) _._ The homomorphism _VA_<sup>_′_</sup> _ι_<sup>_→_∏︁</sup> _p|cι,d_ ∏︁p _∋p_<sup>F2sending</sup><sup>_x↦→_(</sup><sup>_l_p</sup><sup>_,A_</sup> _ι_<sup>(</sup><sup>_x_) mod 2)haskernel</sup> _VAι_ and target dimension at most _d ω_ ( _cι,d_ ) _≤ d_ log2 _cι,d_ . Applying Hadamard’s inequality to the Sylvester matrix of ( _fι_ ( _X,_ 1) _, fι_<sup>_′_(</sup><sup>_X,_1))yields</sup><sup>_|_˜∆</sup><sup>_ι|_=</sup><sup>_c_(</sup> _ι,d_<sup>_d−_1)(</sup><sup>_d−_2)</sup> _|_ disc( _fι_ ( _X,_ 1)) _| ≤ d_<sup>3</sup><sup>_d_</sup> (2 _M_ )<sup>_d_2</sup> . Proposition 2.5(2) therefore gives _Dι ≪ d_<sup>3</sup> ln _M ≍_ (ln _N_ )<sup>5</sup><sup>_/_3</sup> (ln ln _N_ )<sup>_−_2</sup><sup>_/_3</sup> _<_ (ln _N_ )<sup>2</sup> . 

For [ _x_ ] _∈ Hι_<sup>_′\ {_0</sup><sup>_}_,factorthefractionalideal</sup><sup>_xOK_</sup> _ι_<sup>=ab2witha</sup><sup>_⊆OK_</sup> _ι_<sup>asquarefreeintegral</sup> ideal and b a nonzero fractional ideal. By Proposition 2.5(1), every prime ideal P _|_ a divides _cι,d_ ∆<sup>˜</sup> _ιOKι_ , so _NKι/_ Q(a) _≤ c_<sup>_d_</sup> _ι,d_<sup>_|_˜∆</sup><sup>_ι|d_.ByMinkowski’stheorem,pickanonzerointegralidealc</sup><sup>_⊆OK_</sup> _ι_ in the ideal class of b with _NKι/_ Q(c) _≤|_ ∆ _Kι|_<sup>1</sup><sup>_/_2</sup> _≤|_ ∆<sup>˜</sup> _ι|_<sup>1</sup><sup>_/_2</sup> . Write cb<sup>_−_1</sup> = _αOKι_ ( _α ∈ Kι_<sup>_×_)andset</sup> _h_ := _xα_<sup>2</sup> . Then _hOKι_ = (ab<sup>2</sup> )(c<sup>2</sup> b<sup>_−_2</sup> ) = ac<sup>2</sup> _⊆OKι_ , so _h ∈OKι \ {_ 0 _}_ and _L_ [ _x_ ] = _Kι_ ( _~~√~~ h_ ). The order _OKι_ [ _~~√~~ h_ ] _⊆OL_ [ _x_ ] has relative discriminant dividing 4 _hOKι_ = 4ac<sup>2</sup> , so the relative discriminant ideal D _L_ [ _x_ ] _/Kι_ divides 4ac<sup>2</sup> . Thus 



<!-- Start of picture text -->
| ∆ L [ x ] |  =  | ∆ Kι| 2 NKι/ Q(D L [ x ] /Kι )  ≤| ∆ Kι| 2 NKι/ Q(4ac 2 )  ≤ 4 d cι,d d |  ˜∆ ι|d +3 .<br><!-- End of picture text -->

_Proof of_ (3) _._ For ( _ℓ, s_ ) _∈I_ ch( _ι_ ), we have _ℓ>_<sup><u>1</u></sup> 2<sup>_x_ch</sup><sup>_≫_max(</sup><sup>_Q_0</sup><sup>_,_2</sup><sup>_M_)</sup><sup>_> cι,d_and</sup><sup>_ℓ_∤2 ˜∆</sup><sup>_ι_.HenceLis</sup> unramified over _ℓ_ (ordL( _ℓ_ ) = 1) with _OKι/_ L<sup>_∼_</sup> = F _ℓ_ . For every _x ∈ Kι_<sup>_×_,</sup><sup>_x_L:=</sup><sup>_xℓ−_ordL(</sup><sup>_x_)</sup><sup>_∈O_</sup> _K_<sup>_×_</sup> _ι,_ L is multiplicative in _x_ and is a unit square when _x ∈_ ( _Kι_<sup>_×_)2,so</sup><sup>_χ_¯</sup><sup>_ℓ,s_:</sup><sup>_H_</sup> _ι_<sup>_′→{±_1</sup><sup>_}_isawell-defined</sup> homomorphism. On any admissible factor _γι_ ( _aν, bν_ ), _ℓ_ ∤ _c_<sup>_d_</sup> _ι,d_<sup>_−_1</sup><sup>_fι_(</sup><sup>_aν, bν_)givesordL(</sup><sup>_γι_(</sup><sup>_aν, bν_))=0</sup> and _γι_ ( _aν, bν_ ) mod L = _cι,daν − bνs̸ ≡_ 0 (mod _ℓ_ ). Moreover, for [ _x_ ] _∈ Hι_<sup>_′\ {_0</sup><sup>_}_,2</sup><sup>_|_ordL(</sup><sup>_x_)implies</sup> _L_ [ _x_ ] = _Kι_ (<sup>_~~√~~_</sup> _<u>x</u>_ L), so L is unramified in _L_ [ _x_ ] _/Kι_ and _χ_ ¯ _ℓ,s_ ([ _x_ ]) = _−_ 1 if and only if L is inert in _L_ [ _x_ ] _/Kι_ . To sample uniformly from _I_ ch( _ι_ ), draw _ℓ ∼_ Unif((<sup><u>1</u></sup> 2<sup>_x_ch</sup><sup>_, x_ch]</sup><sup>_∩_Z)and</sup><sup>_k∼_Unif(</sup><sup>_{_1</sup><sup>_, . . . , d}_).</sup> Certify _ℓ_ prime deterministically by AKS (Section 2.1) in _O_ ((log2 _x_ ch)<sup>11</sup> ) _≤ LN_ (1 _/_ 3 _,_ 6 _._ 0) time and _O_ ((log2 _x_ ch)<sup>7</sup> ) _≤ LN_ (1 _/_ 3 _,_ 3 _._ 8) space (since _κ_ ch = 158<sup>gives7</sup><sup>_κ_ch=</sup><sup><u>56</u></sup> 15<sup>_<_3</sup><sup>_._8),andverify</sup><sup>_ℓ_∤2</sup><sup>_N_</sup> and gcd( _f_<sup>˜</sup> _ι, f_<sup>˜</sup> _ι_<sup>_′_) = 1inF</sup><sup>_ℓ_[</sup><sup>_X_](equivalently</sup><sup>_ℓ_∤˜∆</sup><sup>_ι_).Compute</sup><sup>_g_(</sup><sup>_X_) := gcd(</sup><sup>_Xℓ−X,f_˜</sup><sup>_ι_(</sup><sup>_X_))</sup><sup>_∈_F</sup><sup>_ℓ_[</sup><sup>_X_]</sup> ( _rℓ_ := deg _g ≤ d_ ) and factor _g_ ( _X_ ) =<sup>∏︁</sup><sup>_r_</sup> _m_<sup>_ℓ_</sup> =1<sup>(</sup><sup>_X−sm_)(0</sup><sup>_≤s_1</sup><sup>_< · · · < sr_</sup> _ℓ_<sup>_< ℓ_)byCantor–Zassenhaus</sup> (taking gcd(( _X_ + _u_ )<sup>(</sup><sup>_ℓ−_1)</sup><sup>_/_2</sup> _−_ 1 _, g_ 1( _X_ )) for _u ∼_ Unif(F _ℓ_ ), which splits any factor of degree _≥_ 2 with probability _≥_<sup>_<u>ℓ</u>_</sup> 2<sup>_−_</sup> _ℓ_<sup><u>3</u></sup><sup>_>_</sup><sup><u>1</u></sup> 3<sup>,verifiedzero-errorbymultiplication).Output(</sup><sup>_ℓ, sk_)if</sup><sup>_k≤rℓ_,using</sup> deterministic workspace _≤ LN_ (1 _/_ 3 _,_ 4). 

By (2), ln _|_ ∆ _L_ [ _x_ ] _| ≤ O_ ( _d_<sup>3</sup> ln _M_ ) _≤_ (ln _N_ )<sup>2</sup> , so 10(2 _d_ )(ln _|_ ∆ _L_ [ _x_ ] _|_ )<sup>2</sup> _≤_ (ln _N_ )<sup>5</sup> _≪_ ln _x_ ch and _c_ St(2 _d_ )! ln _|_ ∆ _L_ [ _x_ ] _|_ = _LN_ (1 _/_ 3 _,_ 3<sup><u>1</u>+</sup><sup>_o_(1))</sup><sup>_≪_</sup> 201<sup>ln</sup><sup>_x_ch(since</sup><sup><u>1</u></sup> 3<sup>_<_</sup> 158<sup>).</sup> Because _d_ is odd, _Kι_ has no quadratic subfield; hence Stark’s lemma and effective Chebotarev (Proposition 2.6(5)) applied to _Kι/Kι_ yield _|I_ ch( _ι_ ) _|_ = (<sup><u>1</u></sup> 2<sup>+</sup><sup>_o_(1)) Li(</sup><sup>_x_ch)(idealsofdegree</sup><sup>_≥_2ordividing2</sup><sup>_N_˜∆</sup><sup>_ι_contribute</sup> _O_ ( _dx_<sup>1</sup> ch<sup>_/_2)).Eachsamplethereforeneedsexpected</sup><sup>_O_(</sup><sup>_d_ln</sup><sup>_x_ch)</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_,_0</sup><sup>_._6)proposals,givingtotal</sup> expected time _≤ LN_ (1 _/_ 3 _,_ 7) and capped timeout probability _≤ LN_ (1 _/_ 3 _, −_ 1). Let _Eι_<sup>_∗⊆H_</sup> _ι_<sup>_′\ {_0</sup><sup>_}_consistofallclasses[</sup><sup>_x_]forwhich</sup><sup>_ζL_</sup> [ _x_ ]<sup>(</sup><sup>_s_)hasarealzero</sup><sup>_β_</sup> [ _x_ ]<sup>_≥_1</sup><sup>_−_</sup> ln20 _x_ ch<sup>.By</sup> Proposition 2.6(5)(i), each [ _x_ ] _∈ Eι_<sup>_∗_producesaquadraticsubfield</sup><sup>_F_</sup> [ _x_ ]<sup>_⊂L_</sup> [ _x_ ]<sup>with</sup><sup>_ζF_</sup> [ _x_ ]<sup>(</sup><sup>_β_</sup> [ _x_ ]<sup>)=0.</sup> Because _d_ is odd, _Kι ∩ F_ [ _x_ ] = Q and _L_ [ _x_ ] = _KιF_ [ _x_ ], so distinct classes [ _x_ ] _∈ Eι_<sup>_∗_determinedistinct</sup> fundamental discriminants _D_ [ _x_ ] = ∆ _F_ [ _x_ ] obeying _|D_ [ _x_ ] _| ≤|_ ∆ _L_ [ _x_ ] _|_<sup>1</sup><sup>_/d_</sup> _≤_ exp((ln _N_ )<sup>2</sup> ) =: _ZQ_ . Since ln20 _x_ ch<sup>_< c_LP</sup><sup>_/_ln</sup><sup>_ZQ_,Landau–Page repulsion(Proposition 2.6(3)) forces</sup><sup>_|E_</sup> _ι_<sup>_∗| ≤_1,so</sup><sup>_E_</sup> _ι_<sup>exc</sup> := _Eι_<sup>_∗∪{_0</sup><sup>_}_</sup> is a subgroup of F2-dimension at most 1. For every [ _x_ ] _∈ Hι_<sup>_′\ E_</sup> _ι_<sup>exc</sup> , any real zero _β_ [ _x_ ] of _ζL_ [ _x_ ] obeys 

42 

<u>20</u> _β_ [ _x_ ] _β_ [ _x_ ] _<_ 1 _−_ ln _x_ ch<sup>,soLi(</sup><sup>_x_</sup> ch<sup>)</sup><sup>_≤_(</sup><sup>_e−_20 +</sup><sup>_o_(1)) Li(</sup><sup>_x_ch).EffectiveChebotarev(Proposition2.6(5)(ii))</sup> on _L_ [ _x_ ] _/Kι_ gives 



<!-- Start of picture text -->
#{︁( ℓ, s )  ∈I ch( ι ) : χ ¯ ℓ,s ([ x ]) =  − 1}︁ ≥ (︂ 14 − e− 19)︂ Li( x ch)  > 3 1 |I ch( ι ) |.<br><!-- End of picture text -->

By a union bound over _ι ∈{_ 1 _,_ 2 _}_ and [ _x_ ] _∈ Hι_<sup>_′\ E_</sup> _ι_<sup>exc</sup> , 



<!-- Start of picture text -->
1<br>Pr[︁ ∃ι, ∃ [ x ]  ∈ Hι′ \ E ι exc :  ∀j ≤ L ch , χ ¯ ℓι,j ,sι,j ([ x ]) = 1]︁ ≤ 2  ·  2 Dι (︂ 23 )︂ L ch ≤ 2(︂ 3281 )︂(ln  N ) 2 (︂ 23 )︂40 < 100 .<br>Off this failure event, E 1  × E 2 ⊆ E 1 exc × E 2 exc has F2-dimension at most 2.<br><!-- End of picture text -->

**Lemma 5.2** (Deterministic 3-adic Newton–Hensel algebraic square root) **.** _Let fι_ = _fc_ ˜( _ι_ ) _satisfy Lemma 4.2_ (1) _, with monic minimal polynomial f_<sup>˜</sup> _ι_ ( _X_ ) _∈_ Z[ _X_ ] _of θι_ ( _odd degree d ≥_ 3) _. Given M_ fac _≥_ 0 _primitive pairs_ ( _aν, bν_ ) _∈_ [1 _, N_ ]<sup>2</sup> (1 _≤ ν ≤ M_ fac) _, set_ 



<!-- Start of picture text -->
M fac<br>Γ :=˜︁ f ˜ ι ′ ( θι )2 ∏︂ ( cι,daν − bνθι )  ∈ Aι = Z[ θι ] ,<br>ν =1<br><!-- End of picture text -->



<!-- Start of picture text -->
B bit := ⌈︁4 d 3 log2(2 dM ) +  M fac(︁log2(2 N ) +  d  log2(2 M ))︁⌉︁ .<br><!-- End of picture text -->

_There is a deterministic algorithm running in O_ ( _d_<sup>3</sup> _B_ bit<sup>2)</sup><sup>_bitoperationsandO_(</sup><sup>_d_2</sup><sup>_B_bit)</sup><sup>_spacethat_</sup> _decides whether_ Γ<sup>˜︁</sup> _∈_ ( _Kι_<sup>_×_)2</sup><sup>_and,ifso,outputsβ_ˆ(</sup><sup>_X_)=∑︁</sup><sup>_d_</sup> _j_ =0<sup>_−_1ˆ</sup><sup>_bjXj∈_Z[</sup><sup>_X_]</sup><sup>_with|_ˆ</sup><sup>_bj|≤_2</sup><sup>_B_bit</sup><sup>_and_</sup> _β_ ˆ( _θι_ )<sup>2</sup> = Γ˜︁ _in_ Z[ _θι_ ] _._ 

_Proof. Integrality and Lagrange coefficient bound._ Suppose Γ<sup>˜︁</sup> = _y_<sup>2</sup> with _y ∈ Kι_<sup>_×_.Then(</sup><sup>_y/_˜</sup><sup>_f_</sup> _ι_<sup>_′_(</sup><sup>_θι_))2</sup><sup>_∈_</sup> _Aι ⊆OKι_ , so _y/f_<sup>˜</sup> _ι_<sup>_′_(</sup><sup>_θι_)</sup><sup>_∈OK_</sup> _ι_<sup>byintegralclosure,and</sup><sup>_y∈f_˜</sup> _ι_<sup>_′_(</sup><sup>_θι_)</sup><sup>_OK_</sup> _ι_<sup>_⊆_Z[</sup><sup>_θι_]byProposition2.5(2).</sup> Write _y_ = _β_ ( _θι_ ) =<sup>∑︁</sup><sup>_d_</sup> _j_ =0<sup>_−_1</sup><sup>_bjθ_</sup> _ι_<sup>_j_(</sup><sup>_bj∈_Z).</sup> Every complex root _θι,s_ of _f_<sup>˜</sup> _ι_ satisfies _|θι,s| ≤_ 1 + max0 _≤i<d |c_<sup>_d_</sup> _ι,d_<sup>_−_1</sup><sup>_−i_</sup> _cι,i| ≤_ (2 _M_ )<sup>_d_</sup> , whence _|f_<sup>˜</sup> _ι_<sup>_′_(</sup><sup>_θι,s_)</sup><sup>_|≤d_(2</sup><sup>_M_)</sup><sup>_d_2,</sup><sup>_|β_(</sup><sup>_θι,s_)</sup><sup>_|≤d_(2</sup><sup>_M_)</sup><sup>_d_2(2</sup><sup>_N_(2</sup><sup>_M_)</sup><sup>_d_)</sup><sup>_M_fac</sup><sup>_/_2,</sup> and _|f_<sup>˜</sup> _ι_<sup>_′_(</sup><sup>_θι,s_)</sup><sup>_|−_1</sup><sup>_≤_(</sup><sup>_d_(2</sup><sup>_M_)</sup><sup>_d_2)</sup><sup>_d−_1(since</sup><sup>_|_˜∆</sup><sup>_ι|_=∏︁</sup> _s_<sup>_d_</sup> =1<sup>_|f_˜</sup> _ι_<sup>_′_(</sup><sup>_θι,s_)</sup><sup>_| ≥_1).Lagrangeinterpolation</sup><sup>_β_(</sup><sup>_X_) =</sup> ∑︁ _ds_ =1<sup>_β_(</sup><sup>_θι,s_) ˜</sup><sup>_f_</sup> _ι_<sup>_′_(</sup><sup>_θι,s_)</sup><sup>_−_1 ∏︁</sup> _t̸_ = _s_<sup>(</sup><sup>_X−θι,t_)thereforeimplies</sup><sup>_|bj| ≤_2</sup><sup>_B_bitforall0</sup><sup>_≤j≤d −_1.</sup> _Initialization in_ F<sup>_×_</sup> 3<sup>_dandquadraticlifting._Because</sup><sup>_f_˜</sup><sup>_ι_(</sup><sup>_X_) mod 3 =</sup><sup>_h_0(</sup><sup>_X_)ismonicirreducibleofodd</sup> degree _d_ over F3, we have Z[ _θι_ ] _/_ 3Z[ _θι_ ]<sup>_∼_</sup> = F3 _d_ , _h_<sup>_′_</sup> 0<sup>(</sup><sup>_θ_¯</sup><sup>_ι_)</sup><sup>_̸_= 0, and</sup><sup>_cι,daν−bν_¯</sup><sup>_θι̸_= 0 for all</sup><sup>_ν_(Lemma 4.2(1)).</sup> Thus _α_ 0 := Γ mod<sup>˜︁</sup> (3 _, h_ 0) lies in F<sup>_×_</sup> 3<sup>_d_.Check</sup><sup>_α_</sup> 0<sup>(3</sup><sup>_d−_1)</sup><sup>_/_2</sup> = 1 in F<sup>_×_</sup> 3<sup>_d_(elseoutput</sup><sup>`NOT_SQUARE`).Since</sup> _d_ is odd, 4 _|_ (3<sup>_d_</sup> + 1), so _β_ 0 := _α_ 0<sup>(3</sup><sup>_d_+1)</sup><sup>_/_4</sup> _∈_ F<sup>_×_</sup> 3<sup>_d_obeys</sup><sup>_β_</sup> 0<sup>2=</sup><sup>_α_0,and</sup><sup>_γ_0:=(2</sup><sup>_β_0)3</sup><sup>_d−_2</sup><sup>_∈_F</sup><sup>_×_</sup> 3<sup>_d_obeys</sup> _γ_ 0(2 _β_ 0) _≡_ 1 (mod 3 _, f_<sup>˜</sup> _ι_ ). 

Let _K ∈_ N be minimal with 3<sup>2</sup><sup>_K_</sup> _>_ 2<sup>_B_bit+2</sup> , compute Γ _K_ ( _X_ ) := Γ mod<sup>˜︁</sup> (3<sup>2</sup><sup>_K_</sup> _, f_<sup>˜</sup> _ι_ ), and iterate for _k_ = 0 _, . . . , K −_ 1: 



<!-- Start of picture text -->
γk +1 :=  γk (2  − 2 βkγk ) mod (3 2 k , f ˜ ι ) , βk +1 := (︁ βk  + (Γ K − βk 2 ) γk +1 )︁ mod (32 k +1 , f ˜ ι ) .<br><!-- End of picture text -->

We verify by induction on _k ≥_ 0 that _βk_<sup>2</sup><sup>_≡_Γ</sup><sup>_K_(mod32</sup><sup>_k,f_˜</sup><sup>_ι_)and2</sup><sup>_βkγk≡_1(mod32max(0</sup><sup>_,k−_1)</sup><sup>_,f_˜</sup><sup>_ι_).</sup> The base _k_ = 0 holds by construction. Given step _k_ , since 2 _·_ 2<sup>max(0</sup><sup>_,k−_1)</sup> = 2<sup>max(1</sup><sup>_,k_)</sup> _≥_ 2<sup>_k_</sup> , we have 1 _−_ 2 _βkγk_ +1 _≡_ (1 _−_ 2 _βkγk_ )<sup>2</sup> _≡_ 0 (mod 3<sup>2</sup><sup>_k_</sup> _, f_<sup>˜</sup> _ι_ ), so 2 _βkγk_ +1 _≡_ 1 (mod 3<sup>2</sup><sup>_k_</sup> _, f_<sup>˜</sup> _ι_ ). Consequently, 



<!-- Start of picture text -->
βk 2 +1 − Γ K ≡ ( β k 2 − Γ K )(1  − 2 βkγk +1) + (Γ K − β k 2)2 γ k 2 +1 ≡ 0 (mod 3 2 k +1 , f ˜ ι ) ,<br><!-- End of picture text -->

and 2 _βk_ +1 _γk_ +1 _≡_ 2 _βkγk_ +1 _≡_ 1 (mod 3<sup>2</sup><sup>_k_</sup> _, f_<sup>˜</sup> _ι_ ), completing the induction. 

43 

_Uniqueness, exact certification, and complexity._ Let _β_<sup>ˆ</sup> ( _X_ ) =<sup>∑︁</sup><sup>_d_</sup> _j_ =0<sup>_−_1ˆ</sup><sup>_bjXj_bethebalancedrepresen-</sup> tative of _βK_ with _|_<sup>ˆ</sup> _bj| ≤_ (3<sup>2</sup><sup>_K_</sup> _−_ 1) _/_ 2. In the unramified local domain Z3[ _X_ ] _/_ ( _f_<sup>˜</sup> _ι_ ) with maximal ideal (3), any true root _β_ ( _θι_ )<sup>2</sup> = Γ<sup>˜︁</sup> satisfies ( _β − β_<sup>ˆ</sup> )( _β_ + _β_<sup>ˆ</sup> ) _≡_ 0 (mod 3<sup>2</sup><sup>_K_</sup> ); since 3 ∤ 2 _β_<sup>ˆ</sup> , this forces _β ≡±β_<sup>ˆ</sup> (mod 3<sup>2</sup><sup>_K_</sup> ), and _|bj|, |_<sup>ˆ</sup> _bj| <_ 2<sup><u>1</u>32</sup><sup>_K_forces</sup><sup>_β_(</sup><sup>_X_)=</sup><sup>_±β_ˆ(</sup><sup>_X_)inZ[</sup><sup>_X_].Finally,computeΓ˜︁(</sup><sup>_X_)</sup> sequentially in Z[ _X_ ] _/_ ( _f_<sup>˜</sup> _ι_ ) and test _|_<sup>ˆ</sup> _bj| ≤_ 2<sup>_B_bit</sup> and _β_<sup>ˆ</sup> ( _X_ )<sup>2</sup> _≡_ Γ<sup>˜︁</sup> ( _X_ ) (mod _f_<sup>˜</sup> _ι_ ), returning _β_<sup>ˆ</sup> ( _X_ ) if true and `NOT_SQUARE` otherwise. Each linear-factor update multiplies _O_ ( _d_ ) coefficients of _O_ ( _B_ bit) bits by _O_ (ln _N_ + _d_ ln _M_ )-bit integers, taking total time _O_ ( _d_<sup>3</sup> _B_ bit<sup>2)andspace</sup><sup>_O_(</sup><sup>_d_2</sup><sup>_B_bit).</sup> 

**Lemma 5.3** (Transcript-symmetric Dixon congruence-of-squares fruitfulness) **.** _Let N ≥_ 15 _be an odd integer with k_ := _ω_ ( _N_ ) _≥_ 2 _distinct prime divisors, put GN_ := (Z _/N_ Z)<sup>_×_</sup> _, and let M_ cap _∈_ N _. Draw z_ 1 _, . . . , zM_ cap _independently from_ Unif( _GN_ ) _, and set wm_ := _zm_<sup>2mod</sup><sup>_N_(1</sup><sup>_≤m ≤M_cap)</sup><sup>_.Let_</sup> _B_ blind _be any randomized procedure taking_ ( _N, w_ 1 _, . . . , wM_ cap) _and an independent random string ω_<sup>_′_</sup> _, returning either_ _`FAIL` or a pair_ ( _T, Y_ ) _with ∅̸_ = _T ⊆{_ 1 _, . . . , M_ cap _} and Y ∈ GN satisfying Y_<sup>2</sup> _≡_<sup>∏︁</sup> _m∈T_<sup>_wm_(mod</sup><sup>_N_)</sup><sup>_.PuttingZ_:=∏︁</sup> _m∈T_<sup>_zm_mod</sup><sup>_N,forevery_(</sup><sup>_w_1</sup><sup>_, . . . , wM_</sup> cap<sup>_, ω′_)</sup><sup>_onwhich_</sup> _B_ blind _outputs_ ( _T, Y_ ) _,_ 



<!-- Start of picture text -->
Pr [︁1  <  gcd( Z − Y, N )  < N w 1 , . . . , wM cap , ω ′ ]︁ = 1  − 2 1 −k ≥ 1<br>z 1 ,...,zM cap 2 .<br><!-- End of picture text -->

_Proof._ Condition on any fixed ( _w_ 1 _, . . . , wM_ cap _, ω_<sup>_′_</sup> ) for which _B_ blind outputs ( _T, Y_ ); then ( _T, Y_ ) is fixed and _T̸_ = _∅_ . Because _x ↦→ x_<sup>2</sup> mod _N_ is a group homomorphism _GN → QN_ with kernel _µ_ 2(Z _/N_ Z) := _{ε ∈ GN_ : _ε_<sup>2</sup> _≡_ 1 (mod _N_ ) _}_ , conditioned on ( _w_ 1 _, . . . , wM_ cap _, ω_<sup>_′_</sup> ) the variables _z_ 1 _, . . . , zM_ cap remain mutually independent, each uniform on its _µ_ 2(Z _/N_ Z)-coset _{x ∈ GN_ : _x_<sup>2</sup> _≡ wm_ (mod _N_ ) _}_ . Pick _m_<sup>_∗_</sup> _∈ T_ and condition further on ( _zm_ ) _m∈T \{m∗}_ . As _zm_<sup>_∗_</sup> traverses its coset uniformly, _ε_ := _ZY_<sup>_−_1</sup> mod _N_ traverses _µ_ 2(Z _/N_ Z) uniformly. 

By the Chinese remainder theorem, _GN_<sup>_∼_</sup> = ∏︁ _ki_ =1<sup>(Z</sup><sup>_/pe_</sup> _i_<sup>_i_Z)</sup><sup>_×_witheach</sup><sup>_pi_odd,so</sup><sup>_µ_2(Z</sup><sup>_/p_</sup> _i_<sup>_ei_Z) =</sup> _{±_ 1 _}_ and _|µ_ 2(Z _/N_ Z) _|_ = 2<sup>_k_</sup> . Whenever _ε ∈ µ_ 2(Z _/N_ Z) _\ {_ 1 _, −_ 1 _}_ (probability 1 _−_ 2<sup>1</sup><sup>_−k_</sup> _≥_ 1 _/_ 2), there exist indices _i, j_ with _ε ≡_ 1 (mod _p_<sup>_e_</sup> _i_<sup>_i_)(giving</sup><sup>_pe_</sup> _i_<sup>_i|_(</sup><sup>_Z−Y_))and</sup><sup>_ε≡−_1(mod</sup><sup>_pe_</sup> _j_<sup>_j_)(giving</sup> _p_<sup>_e_</sup> _j_<sup>_j_∤(</sup><sup>_Z −Y_)since</sup><sup>_pj_isoddand</sup><sup>_pj_∤</sup><sup>_Y_).Thus1</sup><sup>_< p_</sup> _i_<sup>_ei≤_gcd(</sup><sup>_Z −Y, N_)</sup><sup>_< N_.</sup> 

## **6 Complete Algorithm and Proof of Theorem 1.1** 

We now assemble all components into a single uniform zero-error Las Vegas multitape Turing machine _M_ (Definition 6.1) and prove Theorem 1.1 in four steps: zero-error finite termination on all _N ≥_ 2, worst-case deterministic workspace _LN_ [1 _/_ 3 _,_ 40], constant outer-phase success probability _>_ 1 _/_ 3, and strong-induction expected runtime _LN_ [1 _/_ 3 _,_ 105]. 

**Definition 6.1** (The uniform Las Vegas factoring machine _M_ ) **.** Define two mutually recursive zero-error procedures on a uniform probabilistic multitape Turing machine: `Factor` ( _N_ ) (which takes any integer _N ≥_ 2 and returns its sorted certified prime-power factorization) and `SingleSplit` ( _N_ ) (which takes any odd composite non-prime-power integer _N > N_ alg free of prime factors _≤ B_ and returns a certified divisor 1 _< d∗ < N_ ). 

#### **Procedure** **`Factor`** ( _N_ ) **:** 

- (1) If _N ≤ N_ alg = 2<sup>10000</sup> , factor _N_ completely by deterministic trial division up to _N_ , certify each prime factor by AKS, check that the product equals _N_ , and return. 

- (2) Strip off 2<sup>_v_2(</sup><sup>_N_)</sup> . Initialize a worklist _W_ := _{N/_ 2<sup>_v_2(</sup><sup>_N_)</sup> _}_ (if _>_ 1) and a multiset _O_ of certified primes holding _v_ 2( _N_ ) copies of 2. While _W̸_ = _∅_ , pop an element _N_ 1 _∈W_ : 

44 

   - Extract _N_ 1 = _N_ 2<sup>_k_2</sup> deterministically (Section 2.1; _k_ 2 _∈_ N, _N_ 2 _≥_ 3 not a perfect power). Test _N_ 2 by AKS; if prime, insert _k_ 2 copies of _N_ 2 into _O_ and continue. 

   - If _N_ 2 _≤ N_ alg, set _d∗_ := min _{t ≥_ 3 : _t | N_ 2 _}_ . Otherwise compute _B_ = _B_ ( _N_ 2) (Definition 2.7) and trial-divide _N_ 2 by all odd 3 _≤ t ≤_ min( _B, N_ 2 _−_ 2). If a divisor 1 _< d∗ < N_ 2 is found, push _k_ 2 copies of _d∗_ and _k_ 2 copies of _N_ 2 _/d∗_ onto _W_ and continue. 

   - Otherwise invoke _d∗ ←_ `SingleSplit` ( _N_ 2), verify deterministically that 1 _< d∗ < N_ 2 and _d∗ | N_ 2, and push _k_ 2 copies of _d∗_ and _k_ 2 copies of _N_ 2 _/d∗_ onto _W_ . 

- (3) Sort and group _O_ as _p_<sup>_e_</sup> 1<sup>1</sup><sup>_· · · pe_</sup> _k_<sup>_k_,verifyAKSprimalityofeach</sup><sup>_pi_andexactmultiplication</sup> ∏︁ _ki_ =1<sup>_pe_</sup> _i_<sup>_i_=</sup><sup>_N_,andreturn.</sup> 

**Procedure** **`SingleSplit`** ( _N_ ) **:** Compute the parameters of Definition 2.7 and test `ParamsValid` ( _N_ ). If `ParamsValid` ( _N_ ) is false, find and return min _{t ≥_ 3 : _t | N }_ by deterministic trial division. Otherwise, run the randomized outer-phase loop below interleaved step-for-step (1 transition for 1 transition) with a deterministic background thread performing trial division of _N_ by odd integers 3 _,_ 5 _,_ 7 _, . . . , N −_ 2. Whichever thread first finds _d∗ ∈_ (1 _, N_ ) with _d∗ | N_ halts both threads and returns _d∗_ . Each iteration of the outer-phase loop overwrites its phase workspace (capping every elementary uniform-integer draw at _⌈_ 10( _L_<sup>ˆ︁</sup> 1 + 1)<sup>2</sup> _⌉_ attempts and restarting on timeout) and executes five steps: 

- **Step 1.** _Base pair and polynomial setup._ Draw ( _g_ 0 _, g_ 1) _∼_ Unif( _G_ box) (Lemma 4.3; capped at _⌈_ 10<sup>3</sup> ( _L_<sup>ˆ︁</sup> 1 +1)<sup>2</sup> _⌉_ proposals), draw a monic irreducible _h_ 0 _∈_ F3[ _X_ ] of odd degree _d_ (Section 2.1; capped at _⌈_ 20 _d_ ( _L_<sup>ˆ︁</sup> 1 + 1)<sup>2</sup> _⌉_ proposals), and draw _c_ ˜<sup>(1)</sup> _,_ ˜ _c_<sup>(2)</sup> independently from Palg via Lemma 4.2(2) (capping each LLL-box rejection loop at _⌈_ 10( _L_<sup>ˆ︁</sup> 1 + 1)<sup>2</sup> _⌉_ proposals), restarting the phase on any timeout. Set _fι_ := _fc_ ˜( _ι_ ) ( _ι_ = 1 _,_ 2). For _ι ∈{_ 1 _,_ 2 _}_ , compute _g∗_ := gcd( _cι,d, N_ ) and _g∗_<sup>_′_:=gcd(</sup><sup>_g_</sup> 1<sup>_d−_1</sup> _f_ ˜ _ι_<sup>_′_(</sup><sup>_cι,dmN_)</sup><sup>_, N_);ifeitherliesin(1</sup><sup>_, N_),returnit,andif</sup> either equals _N_ , restart the phase. 

- **Step 2.** _Factor base and quadratic characters._ Enumerate all primes _p ≤ B_ by trial division. For each _ι ∈{_ 1 _,_ 2 _}_ and each prime _p ≤ B_ with _p_ ∤ _cι,d_ , enumerate all roots _s ∈{_ 0 _, . . . , p −_ 1 _}_ of _f_ ˜ _ι_ ( _s_ ) _≡_ 0 (mod _p_ ) to build the degree-1 factor base _Fι_ ( _B_ ) ( _|Fι_ ( _B_ ) _| ≤ dπ_ ( _B_ )). Sample 2 _L_ ch character pairs ( _ℓι,j, sι,j_ ) _∈I_ ch( _ι_ ) ( _ι ∈{_ 1 _,_ 2 _}_ , 1 _≤ j ≤ L_ ch) via Lemma 5.1(3) (capped at _⌈_ exp(2Λ<sup>ˆ︁</sup> 1 _/_ 3) _⌉_ proposals and _⌈_ 20 _d_ ( _L_<sup>ˆ︁</sup> 1 + 1)<sup>2</sup> _⌉_ Cantor–Zassenhaus splits; restart on timeout). Set _D_ row := 3 + _π_ ( _B_ ) + _|F_ 1( _B_ ) _|_ + _|F_ 2( _B_ ) _|_ + 2 _L_ ch and _R_ tot := _D_ row + 3. 

- **Step 3.** _Blinded relation collection and descent._ Set _M_ cap := _⌈_ 8 _R_ tot exp(3 _._ 1 Λ<sup>ˆ︁</sup> 1 _/_ 3) _⌉_ . For _m_ = 1 _, . . . , M_ cap (stopping early once _R_ tot relations have been accepted): 

   - (a) Draw _zm ∼_ Unif( _{_ 1 _, . . . , N −_ 1 _}_ ). If _g∗_ := gcd( _zm, N_ ) _>_ 1, return _g∗_ (note 1 _< g∗ < N_ ). Store _zm ∈ GN_ in a sealed array not read until Step 5, and compute _wm_ := _zm_<sup>2mod</sup><sup>_N_.</sup> 

   - (b) _Blind smoothing of wm._ Run Lagrange–Gauss reduction (Proposition 2.3(1)) on _Lwm_ = _{_ ( _x, y_ ) _∈_ Z<sup>2</sup> : _x ≡ wmy_ (mod _N_ ) _}_ to find a shortest nonzero vector ( _x_ 1 _, y_ 1) with _x_ 1 _>_ 0. Compute _g∗_ := gcd( _x_ 1 _, N_ ) and _g∗_<sup>_′_:=gcd(</sup><sup>_y_1</sup><sup>_, N_),returningeitherif</sup> it lies in (1 _, N_ ). Check 2 _≤ x_ 1 _, y_ 1 _≤⌊_<sup><u>1</u></sup> 2 _~~√~~ N ⌋_ and _g∗_ = _g∗_<sup>_′_=1(elsereject</sup><sup>_m_).Call</sup> `Factor` ( _x_ 1) and `Factor` ( _y_ 1), and verify that _x_ 1 =<sup>∏︁</sup> _q_ 0 _∈Am_<sup>_q_0and</sup><sup>_y_1=∏︁</sup> _q_ 0 _∈Bm_<sup>_q_0</sup> for disjoint _r_ 0-element sets _Am, Bm ⊆P_ 0( _g_ 0 _, g_ 1) disjoint from _{p_ : _p | c_ 1 _,dc_ 2 _,d}_ (else reject _m_ ). 

   - (c) _Tree descent and sign assembly._ For each _q_ 0 _∈ Am ∪ Bm_ , run `DescentTree` ( _q_ 0) (Definition 4.5; if `SPLIT` ( _g∗_ ) is returned, verify and return _g∗_ ; if `FAIL` is returned, abort and reject _m_ ). If all 2 _r_ 0 trees succeed, accept _m_ : assign sign _σ_ = +1 to each 

45 

root _q_ 0 _∈ Am_ (contributing _γ_ 1( **a** 0)<sup>+1</sup> ) and _σ_ = _−_ 1 to each root _q_ 0 _∈ Bm_ (contributing _γ_ 1( **a** 0)<sup>_−_1</sup> ). Inductively, at every child `AlgNode` ( _ι, q, rq_ ) entered from a parent whose side- _ι_ factor carried sign _σ_ par _∈{±_ 1 _}_ , apply 1 _≡ cι,dc_<sup>_−_</sup> _ι_<sup>_′_</sup> _,d_<sup>1</sup><sup>_φι_(</sup><sup>_γι_(</sup><sup>**a**))</sup><sup>_−_1</sup><sup>_φι′_(</sup><sup>_γι′_(</sup><sup>**a**))</sup> (mod _N_ ) with exponent _σ_ par: append ( **a** _, −σ_ par) to side _ι_ and ( **a** _,_ + _σ_ par) to side _ι_<sup>_′_</sup> , passing _−σ_ par to recursive children on side _ι_ and + _σ_ par to recursive children on side _ι_<sup>_′_</sup> . Let (( _am,ι,ν, bm,ι,ν_ ) _, σm,ι,ν_ ) _ν_<sup>_M_</sup> =1<sup>_m,ι_</sup> ( _σm,ι,ν ∈{±_ 1 _}_ ) be the resulting list on side _ι_ , representing Γ _m,ι_ :=<sup>∏︁</sup><sup>_M_</sup> _ν_ =1<sup>_m,ιγι_(</sup><sup>_am,ι,ν, bm,ι,ν_)</sup><sup>_σm,ι,ν∈K_</sup> _ι_<sup>_×_.Recordtheselists,theinteger</sup> exponents _em,_ 1 _, em,_ 2 _, em,g,_ ( _um,p_ ) _p≤B ∈_ Z satisfying 



<!-- Start of picture text -->
wm ≡ c e 1 m, ,d 1 ce 2 m, ,d 2 g 1 em,g p um,p φ 1(Γ m, 1)  φ 2(Γ m, 2) (mod N ) , (6.1)<br>(︄∏︂ p≤B )︄<br><!-- End of picture text -->

and the parity vector **v** _m ∈_ F<sup>_D_</sup> 2<sup>row</sup> consisting of ( _em,_ 1 _, em,_ 2 _, em,g_ ) mod 2, ( _um,p_ mod 2) _p≤B_ , (<sup>∑︁</sup><sup>_M_</sup> _ν_ =1<sup>_m,ιl_p</sup><sup>_,A_</sup> _ι_<sup>(</sup><sup>_γι_(</sup><sup>_am,ι,ν, bm,ι,ν_)) mod 2)</sup> p _∈Fι_ ( _B_ )<sup>(readdirectlyviaLemma5.1(1)),</sup> and ( **1**<sup>∏︁</sup> _ν_<sup>_χℓ_</sup> _ι,j_<sup>_,s_</sup> _ι,j_<sup>(</sup><sup>_γι_(</sup><sup>_am,ι,ν,bm,ι,ν_))=</sup><sup>_−_1)</sup><sup>_ι,j_.</sup> 

If fewer than _R_ tot trials are accepted after _m_ = _M_ cap, restart the outer phase. 

**Step 4.** _Linear algebra and_ 3 _-adic square roots._ Let _m_ 1 _< · · · < mR_ tot be the accepted indices. By deterministic F2 Gaussian elimination on the _D_ row _× R_ tot matrix [ **v** _m_ 1 _, . . . ,_ **v** _mR_ tot ] ( _R_ tot = _D_ row + 3), compute 3 linearly independent right-nullspace vectors **x**<sup>(1)</sup> _,_ **x**<sup>(2)</sup> _,_ **x**<sup>(3)</sup> _∈_ F<sup>_R_</sup> 2<sup>tot</sup> . For each nonzero **_λ_** = ( _λ_ 1 _, λ_ 2 _, λ_ 3) _∈_ F<sup>3</sup> 2<sup>_\ {_</sup><sup>**0**</sup><sup>_}_inlexicographicorder,set</sup><sup>**x**:= ∑︁3</sup> _s_ =1<sup>_λs_</sup><sup>**x**(</sup><sup>_s_),</sup> _T_ **x** := _{mr_ : _xr_ = 1 _}̸_ = _∅_ , and 



<!-- Start of picture text -->
Mm,ι<br>Γ˜︁ x ,ι := f ˜ ι ′ ( θι )2 ∏︂ ∏︂ γι ( am,ι,ν, bm,ι,ν ) ( ι  = 1 ,  2) ,<br>m∈T x ν =1<br><!-- End of picture text -->

and invoke Lemma 5.2 on Γ<sup>˜︁</sup> **x** _,_ 1 and Γ<sup>˜︁</sup> **x** _,_ 2. Pick the first **_λ_** for which both return _β_ ˆ1( _X_ ) _, β_ ˆ2( _X_ ) _∈_ Z[ _X_ ] (restart if none succeeds). Putting _E_ ˜︁ _s_ :=<sup>∑︁</sup> _m∈T_ **x**<sup>_em,s∈_2Z</sup> ( _s ∈{_ 1 _,_ 2 _, g}_ ) and _Up_ :=<sup>∑︁</sup> _m∈T_ **x**<sup>_um,p∈_2Z(</sup><sup>_p ≤B_),computein</sup><sup>_GN_</sup> 



<!-- Start of picture text -->
Y :=  cE 1 ˜︁ ,d 1 / 2 c E 2 ˜︁ ,d 2 / 2 g  ˜︁ 1 Eg/ 2 p Up/ 2<br>(︄∏︂ p≤B )︄<br>2<br>× ∏︂ β ˆ ι ( cι,dmN ) f ˜ ι ′ ( cι,dmN ) − 1 ∏︂ ∏︂ (︁ cι,d ( am,ι,ν − bm,ι,νmN ))︁ − 1 mod  N,<br>ι =1(︄ m∈T x ν : σm,ι,ν = − 1 )︄<br><!-- End of picture text -->

and check gcd( _Y, N_ ) = 1 and _Y_<sup>2</sup> _≡_<sup>∏︁</sup> _m∈T_ **x**<sup>_wm_(mod</sup><sup>_N_)(restartifeitherfails).</sup> **Step 5.** _Unsealing and splitting._ Unseal ( _zm_ ) _m∈T_ **x** , compute _Z_ :=<sup>∏︁</sup> _m∈T_ **x**<sup>_zm_mod</sup><sup>_N_and</sup><sup>_d∗_:=</sup> gcd( _Z − Y, N_ ). If 1 _< d∗ < N_ , return _d∗_ ; otherwise restart the outer phase. 

_Proof of Theorem 1.1._ Let _N_ 0 _> N_ alg be the effective threshold of Lemmas 2.8–5.2, enlarged so that all explicit asymptotic inequalities below hold for every _N ≥ N_ 0. 

_Step 1: Zero-error correctness and finite termination on all N ≥_ 2 _._ Every prime factor output by `Factor` ( _N_ ) is certified deterministically by AKS, and<sup>∏︁</sup><sup>_k_</sup> _i_ =1<sup>_pe_</sup> _i_<sup>_i_=</sup><sup>_N_isverifieddirectly,ensuringzero</sup> error. Every call to `SingleSplit` ( _N_ 2) receives an odd composite integer _N_ 2 _> N_ alg, so either the `ParamsValid` ( _N_ 2) fallback or the interleaved background trial-division thread halts deterministically within _C_ 0 _N_ 2(log2 _N_ 2)<sup>2</sup> transitions on _every_ coin tape _ω ∈{_ 0 _,_ 1 _}_<sup>N</sup> . Because every split replaces _N_ 2 

46 

by proper divisors _d∗, N_ 2 _/d∗ ≥_ 3, `Factor` ( _N_ ) calls `SingleSplit` at most log2 _N_ times and halts deterministically within _C_ 1 _N_ (log2 _N_ )<sup>3</sup> transitions for every _N ≥_ 2. 

_Step 2: Deterministic workspace bound SM_ ( _N_ ) _≤ LN_ [1 _<u>/</u>_ 3 _,_ 40] _._ Inside `SingleSplit` ( _N_ 2) for any _N_ 2 _∈_ ( _N_ 0 _, N_ ] (noting _LN_ 2(1 _/_ 3 _, c_ ) _≤ LN_ (1 _/_ 3 _, c_ ) and _⌊_<sup><u>1</u></sup> 2 _~~√~~ N_ 2 _⌋≤⌊_<sup><u>1</u></sup> 2 _~~√~~ N ⌋_ ): 

- Step 1 uses (ln _N_ )<sup>_O_(1)</sup> space; Step 2 uses _O_ ( _dB_ ln _N_ ) + _LN_ (1 _/_ 3 _,_ 4) _≤ LN_ (1 _/_ 3 _,_ 19) space (Lemma 5.1(3)). 

- Step 3 stores at most _R_ tot _≤_ 4 _dB ≤ LN_ (1 _/_ 3 _,_ 18 _._ 1) accepted relations (each holding signed factor lists of length _Mm,ι ≤_ 2 _r_ 0 exp((ln ln _N_ )<sup>2</sup> ) by Lemma 4.6(1), exponents, and **v** _m ∈_ F2<sup>_D_row</sup> ) plus the sealed ( _zm_ ) _m≤M_ cap array of at most _M_ cap log2 _N ≤ LN_ (1 _/_ 3 _,_ 21 _._ 3) bits, totaling _O_ ( _R_ tot<sup>2ln</sup><sup>_N_)</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_,_37)bits.Each</sup><sup>`DescentTree`callusesstackdepth</sup><sup>_≤⌈J/_2</sup><sup>_⌉_with</sup> _O_ (ln _N_ ) bits per frame, overwritten between calls. 

- Step 4 performs Gaussian elimination in _O_ ( _R_ tot<sup>2)</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_,_37)spaceandcallsLemma5.2</sup> with _M_ fac _≤ R_ tot _·_ 2 _r_ 0 exp((ln ln _N_ )<sup>2</sup> ) _≤ LN_ (1 _/_ 3 _,_ 18 _._ 5) (so _B_ bit _≤ LN_ (1 _/_ 3 _,_ 18 _._ 6)) in space _≤ LN_ (1 _/_ 3 _,_ 19). 

- Failed outer phases overwrite the same workspace, and every recursive call `Factor` ( _M_ ) satisfies 2 _≤ M ≤⌊_<sup><u>1</u></sup> 2 _~~√~~ N ⌋_ and reuses a single recursive tape segment. 

Put _C_ sp := max(1 _,_ max2 _≤M ≤N_ 0 _SM_ ( _M_ )) (finite and effective by Step 1). In `Factor` ( _N_ ) for _N > N_ 0, the worklist _W_ and multiset _O_ occupy _O_ ((log2 _N_ )<sup>2</sup> ) bits, and each call to `SingleSplit` ( _N_ 2) overwrites the same tape segment, using at most _C_ sp bits if _N_ 2 _≤ N_ 0 and at most _LN_ (1 _/_ 3 _,_ 37 _._ 4) + max2 _≤M ≤⌊_ <u>12</u> _~~√~~ N ⌋_<sup>_SM_(</sup><sup>_M_)bitsif</sup><sup>_N_0</sup><sup>_< N_2</sup><sup>_≤N_.Consequently,</sup> 



<!-- Start of picture text -->
SM ( N )  ≤ O (︁(log2  N )2)︁ + max(︂ C sp , LN (1 / 3 ,  37 . 4) + max SM ( M ))︂<br>2 ≤M ≤⌊ 2 1 √ N ⌋<br><!-- End of picture text -->

for all _N > N_ 0. Since _C_ sp _≥_ 1, _O_ ((log2 _N_ )<sup>2</sup> ) + _LN_ (1 _/_ 3 _,_ 37 _._ 4) _≤_ <u>12</u><sup>_F_38(</sup><sup>_N_),and</sup><sup>_F_38(</sup><sup><u>1</u></sup> 2 _~~√~~ N_ ) _≤ F_ 38( _N_ )<sup>2</sup><sup>_−_1</sup><sup>_/_3</sup> _≤_ 2<sup><u>1</u></sup><sup>_F_38(</sup><sup>_N_)forall</sup><sup>_N>N_0,stronginductionon</sup><sup>_N≥_2gives</sup><sup>_SM_(</sup><sup>_N_)</sup><sup>_≤C_sp</sup><sup>_F_38(</sup><sup>_N_),</sup> proving _SM_ ( _N_ ) _≤ LN_ [1 _/_ 3 _,_ 38] _≤ LN_ [1 _/_ 3 _,_ 40]. 

_Step 3: Outer-phase success probability for N ≥ N_ 0 _._ Let _N ≥ N_ 0 be odd, composite, not a prime power ( _ω_ ( _N_ ) _≥_ 2), and free of prime factors _≤ B_ ; then `ParamsValid` ( _N_ ) holds by Lemma 2.8. Preemption by the background thread or any gcd _∈_ (1 _, N_ ) split immediately succeeds, so it suffices to lower-bound the probability that the randomized thread finds 1 _< d∗ < N_ . 

By Lemmas 4.2(2), 4.3, and 4.6(2), Step 1 finishes without timeout and produces ( _g_ 0 _, g_ 1 _, f_ 1 _, f_ 2) satisfying gcd( _cι,df_<sup>˜</sup> _ι_<sup>_′_(</sup><sup>_cι,dmN_)</sup><sup>_, N_) = 1and</sup><sup>_|Q_good</sup><sup>_| ≥_</sup><sup><u>3</u></sup> 4<sup>_|P_0(</sup><sup>_g_0</sup><sup>_, g_1)</sup><sup>_|_withprobability</sup><sup>_≥_</sup> 10<sup><u>9</u></sup><sup>_·_</sup> 10<sup><u>9</u></sup><sup>_−o_(1)</sup><sup>_≥_</sup> <u>34</u><sup>.Conditiononsuchatuple.ByLemma5.1(3),Step2finisheswithouttimeoutandyields</sup> dimF2( _E_ 1 _× E_ 2) _≤_ 2 with probability _≥_ 100<sup><u>98</u>;conditiononthiseventaswell.</sup> 

View the _M_ cap independent capped draws _z_ 1 _, . . . , zM_ cap from _{_ 1 _, . . . , N −_ 1 _}_ as pre-sampled (inspected only up to the stopping index of Step 3). All _M_ cap draws succeed without coin timeout with probability _≥_ 1 _− M_ cap2<sup>_−_10(ln</sup><sup>_N_)2</sup> = 1 _− o_ (1). Condition on this event and on the unitindicator vector **u** := ( **1** gcd( _zm,N_ )=1) _m_<sup>_M_</sup> =1<sup>cap,andset</sup><sup>_m_0:= min(</sup><sup>_{m ≤M_cap:</sup><sup>_um_= 0</sup><sup>_} ∪{M_cap + 1</sup><sup>_}_).</sup> Conditioned on **u** , the residues _z_ 1 _, . . . , zm_ 0 _−_ 1 are exact i.i.d. samples from Unif( _GN_ ), independent of all blind-smoothing and descent coins _ω_<sup>_′_</sup> . 

For each 1 _≤ m ≤ m_ 0 _−_ 1, apply Proposition 2.3(2) with _s_ = 1 _∈ QN_ and _Q_ = _Q_ good. By Lemma 2.8(1) and Proposition 2.6(1), _MQ_ = _|Q_ good _| ≥_ 10 ln3 _<u>Q Q</u>_ <u>0</u> 0<sup>_≥_8</sup><sup>_r_0</sup><sup>_≥_16,</sup><sup>_Q_</sup> 0<sup>_r_0</sup> _≤_<sup><u>1</u></sup> 2 _~~√~~ N_ , <u>1</u> _<u>Q</u>_ <u>0 1 2</u><sup>_ω_(</sup><sup>_N_)</sup> _Q_<sup>2</sup> 0<sup>_r_0</sup> _≥_ 8<sup>_N_,</sup> (︁2 _rr_ 00)︁(︁ _M_ 2 _rQ_ 0 )︁ _≥_ ( 4 _r_ 0 ln _Q_ 0<sup>)2</sup><sup>_r_0,and</sup> _|QN |_<sup>=</sup> _φ_ ( _N_ )<sup>=</sup><sup>_N−_1+</sup><sup>_o_(1).</sup> Hence ( _x_ 1 _, y_ 1) factors into disjoint _r_ 0-subsets _Am, Bm ⊆Q_ good (so 2 _≤ x_ 1 _, y_ 1 _≤⌊_<sup><u>1</u></sup> 2 _~~√~~ N ⌋_ ) with probability at least 

47 

> <u>18</u><sup>(4</sup><sup>_r_0 ln</sup><sup>_Q_0)</sup><sup>_−_2</sup><sup>_r_0</sup><sup>_−N−_1</sup><sup>_/_2+</sup><sup>_o_(1)</sup><sup>_≥LN_(1</sup><sup>_/_3</sup><sup>_, −_3</sup><sup>_._05).</sup> Because `Factor` has zero error, its returned factorizations depend solely on _wm_ . Given _Am, Bm ⊆Q_ good, all 2 _r_ 0 calls to `DescentTree` succeed simultaneously with probability at least 1 _−_ 2 _r_ 0(ln _N_ )<sup>_−_2</sup> _≥_<sup><u>3</u></sup> 4<sup>bytheunionbound.Thus,when</sup> _m_ 0 = _M_ cap + 1, each trial _m_ succeeds (or splits _N_ directly) independently with probability _≥_<sup><u>3</u></sup> 4<sup>_LN_(1</sup><sup>_/_3</sup><sup>_, −_3</sup><sup>_._05)</sup><sup>_≥_2 exp(</sup><sup>_−_3</sup><sup>_._1 ˆ︁Λ1</sup><sup>_/_3),givingE[</sup><sup>_S_acc]</sup><sup>_≥_16</sup><sup>_R_totandPr[</sup><sup>_S_acc</sup><sup>_< R_tot</sup><sup>_|_</sup><sup>**u**]</sup><sup>_≤_</sup> 15<sup><u>2</u></sup> <u>16</u> _R_ tot<sup>_<_</sup> 1001<sup>byChebyshev’sinequality.</sup> 

Suppose _R_ tot relations are accepted within _{_ 1 _, . . . , m_ 0 _−_ 1 _}_ without an earlier direct split. For every accepted relation _m_ , every _ι ∈{_ 1 _,_ 2 _}_ , and every prime _p > B_ with _p_ ∤ _cι,d_ , each degree-1 maximal ideal p = ( _p, θι −_ ( _cι,drp_ mod _p_ )) receiving an odd valuation _σ_ par _vp_ ( _C_ ) spawned a child `AlgNode` ( _ι, p, rp_ ) whose accepted pair **a** _∈_ Λ _p,rp ∩Bp_ satisfied _fι_ ( **a** ) = _pCι_ with _P_<sup>+</sup> ( _Cι_ ) _≤ y_ ( _j_ ) _< p_ . By Lemma 5.1(1), this child contributes _−σ_ par _l_ p _,Aι_ ( _γι_ ( **a** )) = _−σ_ par at p and 0 at every other p<sup>_′_</sup> _∋ p_ , leaving even total valuation _σ_ par( _vp_ ( _C_ ) _−_ 1); degree- _>_ 1 ideals over _p_ ∤ _cι,d_ have _l_ p _′,Aι_ ( _γι_ ( **a** )) = 0 identically. Hence Γ _T_ **x** _,ι_ :=<sup>∏︁</sup> _m∈T_ **x**<sup>Γ</sup><sup>_m,ι∈V_</sup> _A_<sup>_′_</sup> _ι_<sup>forevery</sup><sup>**x**=∑︁</sup> _s_<sup>3</sup> =1<sup>_λs_</sup><sup>**x**(</sup><sup>_s_),andthemap</sup><sup>**_λ_**</sup><sup>_↦→_([Γ</sup><sup>_T_</sup> **x**<sup>_,_1]</sup><sup>_,_[Γ</sup><sup>_T_</sup> **x**<sup>_,_2])isan</sup> F2-linear homomorphism F<sup>3</sup> 2<sup>_→E_1</sup><sup>_× E_2.</sup> Since dimF2( _E_ 1 _× E_ 2) _≤_ 2 _<_ 3, some nonzero **_λ_**<sup>_∗_</sup> _∈_ F<sup>3</sup> 2<sup>_\ {_</sup><sup>**0**</sup><sup>_}_mapsto(0</sup><sup>_,_0),givingΓ</sup><sup>_T_</sup> **x**<sup>_,ι∈_(</sup><sup>_K_</sup> _ι_<sup>_×_)2</sup> and hence 



<!-- Start of picture text -->
Γ˜︁ x ,ι = f ˜ ι ′ ( θι ) ∏︂ ∏︂ γι ( am,ι,ν, bm,ι,ν ) Γ T x ,ι ∈ ( Kι × )2 ( ι  = 1 ,  2) .<br>(︄ m∈T x ν : σm,ι,ν = − 1 )︄2<br><!-- End of picture text -->

By Lemma 5.2, Step 4 deterministically returns _β_<sup>ˆ</sup> 1 _, β_<sup>ˆ</sup> 2 _∈_ Z[ _X_ ] with _β_<sup>ˆ</sup> _ι_ ( _θι_ )<sup>2</sup> = Γ<sup>˜︁</sup> **x** _,ι_ . Every factor inverted in _Y_ is coprime to _N_ , so applying _φ_ 1 _, φ_ 2 to (6.1) yields _Y ∈ GN_ with _Y_<sup>2</sup> _≡_<sup>∏︁</sup> _m∈T_ **x**<sup>_wm_</sup> (mod _N_ ). Because Steps 3–4 prior to index _m_ 0 inspect only ( _w_ 1 _, . . . , wm_ 0 _−_ 1) and _ω_<sup>_′_</sup> , Lemma 5.3 gives conditional split probability 1 _−_ 2<sup>1</sup><sup>_−ω_(</sup><sup>_N_)</sup> _≥_<sup><u>1</u></sup> 2<sup>.On the other hand,if</sup><sup>_m_0</sup><sup>_≤M_capand fewer than</sup> _R_ tot relations are accepted before _m_ 0, then trial _m_ 0 immediately returns gcd( _zm_ 0 _, N_ ) _∈_ (1 _, N_ ) with probability 1. Thus, for every **u** , the conditional split probability is at least 10099<sup>_·_</sup> 2<sup><u>1</u>.Overall,each</sup> outer phase splits _N_ independently with probability at least<sup><u>3</u></sup> 4<sup>_·_</sup> 100<sup><u>98</u></sup><sup>_·_</sup> 100<sup><u>99</u></sup><sup>_·_</sup><sup><u>1</u></sup> 2<sup>_−o_(1)</sup><sup>_>_</sup><sup><u>1</u></sup> 3<sup>,terminating</sup> in at most 3 expected phases. 

_Step 4: Strong-induction expected runtime bound_ E _ω_ [ _TM_ ( _N_ ; _ω_ )] _≤ LN_ [1 _/_ 3 _,_ 105] _._ Set _C_ time := max(1 _,_ max2 _≤M ≤N_ 0 E _ω_ [ _TM_ ( _M_ ; _ω_ )]) _< ∞_ (effective by Step 1). We prove 



<!-- Start of picture text -->
E ω [︁ TM ( N ;  ω )]︁ ≤ C time (log2  N )  F 104( N ) ( ∀N ≥ 2)<br><!-- End of picture text -->

by strong induction on _N_ . The base range 2 _≤ N ≤ N_ 0 is immediate. Fix _N > N_ 0 and assume the bound for all 2 _≤ M < N_ . 

In `Factor` ( _N_ ), splitting a composite worklist item _N_ 1 = _N_ 2<sup>_k_2</sup> into _k_ 2 copies of _d∗_ and _k_ 2 copies of _N_ 2 _/d∗_ decreases the nonnegative potential<sup>∑︁</sup> _x∈W_<sup>(Ω(</sup><sup>_x_)</sup><sup>_−_1)</sup><sup>_≤_Ω(</sup><sup>_N_)</sup><sup>_−_1</sup><sup>_<_log</sup> 2<sup>_N_by2</sup><sup>_k_2</sup><sup>_−_1</sup><sup>_≥_1.</sup> Hence `SingleSplit` is called at most Ω( _N_ ) _−_ 1 _<_ log2 _N_ times, and at most 2Ω( _N_ ) _−_ 1 _<_ 2 log2 _N_ worklist items are ever popped. For every worklist item _N_ 2 _≤ N_ , since Λ1 _/_ 3( _N_ 2) _≤_ Λ1 _/_ 3( _N_ ) and _|_ Λ<sup>ˆ︁</sup> 1 _/_ 3 _−_ Λ1 _/_ 3 _| ≤_ 2<sup>_−_20</sup> , we have _B_ ( _N_ 2) _≤ e_<sup>18</sup><sup>_·_2</sup><sup>_−_19</sup> _B_ ( _N_ ) + 2 _≤_ 2 _B_ ( _N_ ). Across all _<_ 2 log2 _N_ worklist items, preprocessing, perfect-power tests, AKS certifications, and trial divisions up to _B_ ( _N_ 2) _≤_ 2 _B_ ( _N_ ) cost at most _LN_ (1 _/_ 3 _,_ 19), and calls to `SingleSplit` ( _N_ 2) with _N_ 2 _≤ N_ 0 cost at most _C_ time. It therefore suffices to show E[ _T_ `SingleSplit` ( _N_ )] _≤_<sup><u>1</u></sup> 2<sup>_C_time</sup><sup>_F_104(</sup><sup>_N_)foreveryvalidinput</sup> _N > N_ 0. 

Uniformly over all tuples ( _g_ 0 _, g_ 1 _, f_ 1 _, f_ 2), one outer phase of `SingleSplit` ( _N_ ) has expected cost: 

- _Steps 1 and 2:_ Step 1 uses (ln _N_ )<sup>_O_(1)</sup> bit operations; enumerating _Fι_ ( _B_ ) uses _O_ ( _dB_<sup>2</sup> (ln _N_ )<sup>2</sup> ) _≤ LN_ (1 _/_ 3 _,_ 36 _._ 5); character sampling in Step 2 uses _≤ LN_ (1 _/_ 3 _,_ 8) (Lemma 5.1(3)); total _≤ LN_ (1 _/_ 3 _,_ 37). 

48 

   - _Step 3_ ( _smooth-ratio calls_ ) _:_ At most _M_ cap _≤ LN_ (1 _/_ 3 _,_ 21 _._ 15) iterations, each calling `Factor` on at most two integers in [2 _, ⌊_<sup><u>1</u></sup> 2 _~~√~~ N ⌋_ ]. By the induction hypothesis and 104 _·_ 2<sup>_−_1</sup><sup>_/_3</sup> = 82 _._ 5448 _. . . <_ 82 _._ 56, each call costs at most _C_ time(log2 _N_ ) _F_ 104(<sup><u>1</u></sup> 2 _~~√~~ N_ ) _≤ C_ time _LN_ (1 _/_ 3 _,_ 82 _._ 56), totaling at most 2 _M_ cap _C_ time _LN_ (1 _/_ 3 _,_ 82 _._ 56) _≤ C_ time _LN_ (1 _/_ 3 _,_ 103 _._ 72). 

   - _Step 3_ ( _descent trees_ ) _:_ At most 2 _r_ 0 _M_ cap calls to `DescentTree` , each visiting at most exp((ln ln _N_ )<sup>2</sup> ) nodes (Lemma 4.6(1)), running at most _T_ try _≤ LN_ (1 _/_ 3 _,_ 2 _._ 05) trials per node, and calling `Factor` on at most _r_ + 3 _≤_ ln ln _N_ integers in [2 _, N_<sup>1</sup><sup>_/_10</sup> ] per trial. By the induction hypothesis and 104 _·_ 10<sup>_−_1</sup><sup>_/_3</sup> _<_ 48 _._ 28, each call costs at most _C_ time _LN_ (1 _/_ 3 _,_ 48 _._ 30), totaling at most _C_ time _LN_ (1 _/_ 3 _,_ 21 _._ 15 + 2 _._ 05 + 48 _._ 30 + 0 _._ 1) = _C_ time _LN_ (1 _/_ 3 _,_ 71 _._ 60). 

- _Steps 4 and 5:_ Gaussian elimination takes _O_ ( _R_ tot<sup>3)</sup><sup>_≤LN_(1</sup><sup>_/_3</sup><sup>_,_55),atmost14invocationsof</sup> Lemma 5.2 take _≤ LN_ (1 _/_ 3 _,_ 38), and evaluating _Y, Z,_ gcd( _Z − Y, N_ ) takes _≤ LN_ (1 _/_ 3 _,_ 19). 

- Multiplying by 2 for step-for-step interleaving with background trial division and by at most 3 expected outer phases (Wald’s identity) yields 



<!-- Start of picture text -->
E<br>[︁ T SingleSplit ( N )]︁ ≤ 6 C time LN (1 / 3 ,  103 . 75)  ≤ 12 C time F 104( N ) ,<br><!-- End of picture text -->

closing the strong induction and proving E _ω_ [ _TM_ ( _N_ ; _ω_ )] _≤ C_ time(log2 _N_ ) _F_ 104( _N_ ) _≤ LN_ [1 _/_ 3 _,_ 104] _≤ LN_ [1 _/_ 3 _,_ 105] for all _N ≥_ 2. 

## **A Proofs of Auxiliary Lattice and Order Propositions** 

This appendix provides complete, self-contained proofs of Propositions 2.2–2.5. 

_Proof of Proposition 2.2. Part_ (1) _._ Consider the homomorphism Z<sup>_n_</sup> _→_ Z _/N_ Z sending ( _h_ 0 _, . . . , hn−_ 1) to<sup>∑︁</sup><sup>_n_</sup> _s_ =0<sup>_−_1</sup><sup>_hsm_</sup> _N_<sup>_s_mod</sup><sup>_N_.Itissurjective(as(</sup><sup>_a,_0</sup><sup>_, . . . ,_0)</sup><sup>_↦→a_mod</sup><sup>_N_)withkernelΛ</sup><sup>_n_,so[Z</sup><sup>_n_: Λ</sup><sup>_n_] =</sup> det(Λ _n_ ) = _N_ . Put _w_ := _N_ <u>1</u><sup>(1</sup><sup>_, mN, . . . , m_</sup> _N_<sup>_n−_1</sup> ) _∈_ R<sup>_n_</sup> . Since _⟨w, h⟩∈_ Z for all _h ∈_ Λ _n_ , we have Z<sup>_n_</sup> + Z _w ⊆_ Λ<sup>_∗_</sup> _n_<sup>.Because</sup><sup>_uw∈_Z</sup><sup>_n⇐⇒N| u_,weobtain</sup> 



<!-- Start of picture text -->
[Z n + Z w : Z n ] =  N = det(Λ ∗ n ) − 1 = [Λ ∗ n : Z n ] ,<br><!-- End of picture text -->

and therefore Λ<sup>_∗_</sup> _n_<sup>= Z</sup><sup>_n_+ Z</sup><sup>_w_.</sup> 

Take any _y ∈_ Λ<sup>_∗_</sup> _n_<sup>_\{_0</sup><sup>_}_.</sup> If _y ∈_ Z<sup>_n_</sup> , then _∥y∥∞ ≥_ 1 _>_ 41 _G_<sup>.</sup> Otherwise _y_ = _z_ + _uw_ with _z ∈_ Z<sup>_n_</sup> and _u ∈{_ 1 _, . . . , N −_ 1 _}_ . Suppose for contradiction that _∥y∥∞ <_ 41 _G_<sup>.Set</sup><sup>_ts_:=</sup><sup>_Nys∈_Z</sup> (0 _≤ s ≤ n −_ 1); then _ts ≡ um_<sup>_s_</sup> _N_<sup>(mod</sup><sup>_N_)and</sup><sup>_|ts|<_</sup> 4 _<u>NG</u>_<sup>_<_</sup><sup>_<u>N</u>_</sup> 2<sup>.Foreach0</sup><sup>_≤s≤n −_2,wehave</sup> _g_ 1 _ts_ +1 _− g_ 0 _ts ≡ um_<sup>_s_</sup> _N_<sup>(</sup><sup>_g_1</sup><sup>_mN −g_0)</sup><sup>_≡_0(mod</sup><sup>_N_)and</sup><sup>_|g_1</sup><sup>_ts_+1</sup><sup>_−g_0</sup><sup>_ts| <_2</sup><sup>_G ·_</sup> 4<sup>_<u>N</u>_</sup> _G_<sup>+ 2</sup><sup>_G ·_</sup> 4<sup>_<u>N</u>_</sup> _G_<sup>=</sup><sup>_N_,forcing</sup> _g_ 1 _ts_ +1 = _g_ 0 _ts_ in Z. Induction yields _g_ 1<sup>_n−_1</sup> _tn−_ 1 = _g_ 0<sup>_n−_1</sup> _t_ 0. Since gcd( _g_ 0<sup>_n−_1</sup> _, g_ 1<sup>_n−_1</sup> ) = 1, we get _g_ 1<sup>_n−_1</sup> _| t_ 0; combined with _|t_ 0 _| < N/_ 2 _< g_ 1<sup>_n−_1</sup> , this forces _t_ 0 = 0 and _u ≡_ 0 (mod _N_ ), a contradiction. Hence _∥y∥∞ ≥_ 41 _G_<sup>.</sup> 

Now let ( **b** 1 _, . . . ,_ **b** _n_ ) be any (3 _/_ 4)-LLL-reduced basis of Λ _n_ , and put **y** _n_ := **b**<sup>_∗_</sup> _n_<sup>_/∥_</sup><sup>**b**</sup><sup>_∗_</sup> _n_<sup>_∥_</sup> 2<sup>2.Since</sup> **b**<sup>_∗_</sup> _n_<sup>isorthogonalto</sup><sup>**b**1</sup><sup>_, . . . ,_</sup><sup>**b**</sup><sup>_n−_1and</sup><sup>_⟨_</sup><sup>**y**</sup><sup>_n,_</sup><sup>**b**</sup><sup>_n⟩_= 1,wehave</sup><sup>**y**</sup><sup>_n∈_Λ</sup><sup>_∗_</sup> _n_<sup>_\ {_0</sup><sup>_}_,so</sup><sup>_∥_</sup><sup>**b**</sup><sup>_∗_</sup> _n_<sup>_∥_2=</sup><sup>_∥_</sup><sup>**y**</sup><sup>_n∥−_</sup> 2<sup>1</sup> _≤ ∥_ **y** _n∥_<sup>_−_</sup> _∞_<sup>1</sup><sup>_≤_4</sup><sup>_G_.Because</sup><sup>_∥_</sup><sup>**b**</sup><sup>_∗_</sup> _m_<sup>_∥_</sup> 2<sup>2</sup><sup>_≤_2</sup><sup>_∥_</sup><sup>**b**</sup><sup>_∗_</sup> _m_ +1<sup>_∥_</sup> 2<sup>2,downwardinductiongives</sup><sup>_∥_</sup><sup>**b**</sup><sup>_∗_</sup> _m_<sup>_∥_</sup> 2<sup>2</sup><sup>_≤_2</sup><sup>_n−m_(4</sup><sup>_G_)2for</sup> 1 _≤ m ≤ n_ . Using _|µj,m| ≤_ 1 _/_ 2, we obtain for every 1 _≤ j ≤ n_ , 



<!-- Start of picture text -->
j− 1<br>∥ b j∥ 2 2 =  ∥ b ∗ j ∥ 2 2 + ∑︂ µ 2 j,m ∥ b m ∗ ∥ 2 2<br>m =1<br>≤ 2 n−j + 1 (4 G ) 2 = (︁2 n− 2 + 2 n−j− 1)︁(4 G )2 ≤ 2 n− 1(4 G )2 ,<br>(︃ 4 (︁2 n − 2 n−j +1)︁ )︃<br><!-- End of picture text -->

49 

so _∥_ **b** _j∥_ 2 _≤_ 2<sup>(</sup><sup>_n_+3)</sup><sup>_/_2</sup> _G_ . Every _z ∈Pn_ satisfies _∥z∥∞ ≤∥z∥_ 2 _≤_<sup><u>1</u></sup> 2 ∑︁ _nj_ =1<sup>_∥_</sup><sup>**b**</sup><sup>_j∥_2</sup><sup>_≤n_2(</sup><sup>_n_+1)</sup><sup>_/_2</sup><sup>_G_,and</sup> Vol _n_ ( _Pn_ ) = det(Λ _n_ ) = _N_ . 

- _Part_ (2) _._ Apply part (1) with _n_ = _d_ 0 (using _g_ 1<sup>_d_0</sup><sup>_−_1</sup> _> N/_ 2) to obtain _Pd_ 0 with Vol _d_ 0( _Pd_ 0) = _N_ and sup _z∈Pd_ 0 _∥z∥∞ ≤ η_ = _d_ 02<sup>(</sup><sup>_d_0+1)</sup><sup>_/_2</sup> _G_ . Since _d_ 0 _≥_ 2 and _G ≥_ 2, we have _η >_ 11 _>_ 1. Note that _Ld_ 0 _,N_ ( _rN_ ) = _c_<sup>(0)</sup> + Λ _d_ 0 with _c_<sup>(0)</sup> := ( _rN ,_ 0 _, . . . ,_ 0), and set _B_ 0<sup>(</sup><sup>_r_)</sup> :=<sup>∏︁</sup><sup>_d_</sup> _i_ =0<sup>0</sup><sup>_−_1[</sup><sup>_Ai −r, Bi_+</sup><sup>_r_].</sup> Tile R<sup>_d_0</sup> by the disjoint translates _c_ + _Pd_ 0 ( _c ∈Ld_ 0 _,N_ ( _rN_ )) and also by the unit cubes _z_ + 

- [ _−_ 1 _/_ 2 _,_ 1 _/_ 2)<sup>_d_0</sup> ( _z ∈_ Z<sup>_d_0</sup> ). Since<sup><u>1</u></sup> 2<sup>_< η_:</sup> 

- every _c ∈Ld_ 0 _,N_ ( _rN_ ) _∩B_ 0 has _c_ + _Pd_ 0 _⊆B_ 0<sup>(+</sup><sup>_η_)</sup> , and every _z ∈_ Z<sup>_d_0</sup> with ( _z_ + [ _−_ 1 _/_ 2 _,_ 1 _/_ 2)<sup>_d_0</sup> ) _∩ B_ 0<sup>(+</sup><sup>_η_)</sup> = _∅_ lies in _B_ 0<sup>(+2</sup><sup>_η_)</sup> , giving _N |Ld_ 0 _,N_ ( _rN_ ) _∩B_ 0 _| ≤_ Vol _d_ 0( _B_ 0<sup>(+</sup><sup>_η_)</sup> ) _≤|_ Z<sup>_d_0</sup> _∩B_ 0<sup>(+2</sup><sup>_η_)</sup> _|_ ; 

- • conversely, (Z<sup>_d_0</sup> _∩B_ 0<sup>(</sup><sup>_−_2</sup><sup>_η_)</sup> ) + [ _−_ 1 _/_ 2 _,_ 1 _/_ 2)<sup>_d_0</sup> _⊆B_ 0<sup>(</sup><sup>_−η_)</sup> , and every _x ∈B_ 0<sup>(</sup><sup>_−η_)</sup> lies in _c_ + _Pd_ 0 for a unique _c ∈Ld_ 0 _,N_ ( _rN_ ) _∩B_ 0, giving _|_ Z<sup>_d_0</sup> _∩B_ 0<sup>(</sup><sup>_−_2</sup><sup>_η_)</sup> _| ≤_ Vol _d_ 0( _B_ 0<sup>(</sup><sup>_−η_)</sup> ) _≤ N |Ld_ 0 _,N_ ( _rN_ ) _∩B_ 0 _|_ . 

- Write _Wi_ := _Bi − Ai ≥ W_ min _≥_ 16 _d_ 0 _η_ . For each coordinate _i_ , _|_ [ _Ai −_ 2 _η, Bi_ +2 _η_ ] _∩_ Z _| ≤ Wi_ +1+4 _η ≤_ ( _Wi_ + 1) _e_<sup>4</sup><sup>_η/W_min</sup> . Setting _x_ := _W_ 4 _d_ min0 _<u>η</u>_<sup>_≤_</sup> 41<sup>,wehave</sup><sup>_ex−_1</sup><sup>_≤x_∑︁</sup> _m_<sup>_∞_</sup> =0<sup>4</sup><sup>_−m_=</sup> <u>43</u><sup>_x_=</sup> 31 _W_ <u>6</u> _d_ min0 _<u>η</u>_<sup>,so</sup> _|_ Z<sup>_d_0</sup> _∩B_ 0<sup>(+2</sup><sup>_η_)</sup> _| ≤ M_ 0(1 + 3<sup>1</sup> _W_<sup><u>6</u></sup><sup>_d_</sup> min<sup><u>0</u></sup><sup>_<u>η</u>_).</sup> Similarly, since _η >_ 1 and _Wi >_ 4 _η_ , _|_ [ _Ai_ + 2 _η, Bi −_ 2 _η_ ] _∩_ Z _| ≥ Wi −_ 4 _η −_ 1 = ( _Wi_ + 1) _−_ (4 _η_ + 2) _≥_ ( _Wi_ + 1)(1 _− W_ <u>6min</u> _<u>η</u>_<sup>),soBernoulli’sinequalityyields</sup> _|_ Z<sup>_d_0</sup> _∩B_ 0<sup>(</sup><sup>_−_2</sup><sup>_η_)</sup> _| ≥ M_ 0(1 _− W_<sup><u>6</u></sup><sup>_d_</sup> min<sup><u>0</u></sup><sup>_<u>η</u>_).Dividingby</sup><sup>_N_gives(2).</sup> 

_Proof of Proposition 2.3. Part_ (1) _._ Order the input basis so _∥w_ 1 _∥_ 2 _≤∥w_ 2 _∥_ 2, and repeat: set _k_ := _⌊⟨w_ 1 _, w_ 2 _⟩/∥w_ 1 _∥_<sup>2</sup> 2<sup>+</sup><sup><u>1</u></sup> 2<sup>_⌋∈_Zand</sup><sup>_w_</sup> 2<sup>_′_:=</sup><sup>_w_2</sup><sup>_−kw_1,so</sup><sup>_|⟨w_1</sup><sup>_, w_</sup> 2<sup>_′⟩| ≤_</sup><sup><u>1</u></sup> 2<sup>_∥w_1</sup><sup>_∥_</sup> 2<sup>2.If</sup><sup>_∥w_</sup> 2<sup>_′∥_2</sup><sup>_≥∥w_1</sup><sup>_∥_2,halt</sup> and return ( _w_ 1 _, w_ 2<sup>_′_);otherwiseswap(</sup><sup>_w_1</sup><sup>_, w_2)</sup><sup>_←_(</sup><sup>_w_</sup> 2<sup>_′, w_1)andcontinue.</sup> Suppose a non-halting step satisfies _∥w_ 2<sup>_′∥_2</sup> 2<sup>_>_</sup><sup><u>1</u></sup> 3<sup>_∥w_1</sup><sup>_∥_</sup> 2<sup>2.Intheimmediatelyfollowingiteration,</sup> _|⟨w_ 2<sup>_′, w_1</sup><sup>_⟩|≤_</sup><sup><u>1</u></sup> 2<sup>_∥w_1</sup><sup>_∥_</sup> 2<sup>2</sup><sup>_<_</sup><sup><u>3</u></sup> 2<sup>_∥w_</sup> 2<sup>_′∥_2</sup> 2<sup>,sothenextroundinginteger</sup><sup>_k′_liesin</sup><sup>_{−_1</sup><sup>_,_0</sup><sup>_,_1</sup><sup>_}_.If</sup><sup>_k′_=0,then</sup> _∥w_ 1 _∥_ 2 _> ∥w_ 2<sup>_′∥_2haltsimmediately;if</sup><sup>_k′_=</sup><sup>_±_1,then</sup><sup>_w_</sup> 1<sup>_′_:=</sup><sup>_w_1</sup><sup>_−k′w_</sup> 2<sup>_′_obeys</sup><sup>_∥w_</sup> 1<sup>_′∥_2</sup> 2<sup>=</sup><sup>_∥w_1</sup><sup>_∥_2</sup> 2<sup>_−_</sup> 2 _|⟨w_ 1 _, w_ 2<sup>_′⟩|_+</sup><sup>_∥w_</sup> 2<sup>_′∥_</sup> 2<sup>2</sup><sup>_≥∥w_</sup> 2<sup>_′∥_</sup> 2<sup>2(since2</sup><sup>_|⟨w_1</sup><sup>_, w_</sup> 2<sup>_′⟩| ≤∥w_1</sup><sup>_∥_</sup> 2<sup>2),whichalsohaltsimmediately.Henceevery</sup> non-final swap shrinks _∥w_ 2<sup>_′∥_2</sup> 2<sup>_≤_</sup><sup><u>1</u></sup> 3<sup>_∥w_1</sup><sup>_∥_</sup> 2<sup>2,cappingtheiterationcountat2 + log</sup> 3<sup>(</sup><sup>_B_</sup> 0<sup>2).Allvectors</sup> remain bounded in norm by _B_ 0, so each step takes _O_ ((ln _B_ 0)<sup>2</sup> ) bit operations and _O_ (ln _B_ 0) space, giving total time _O_ ((ln _B_ 0)<sup>3</sup> ) and space _O_ (ln _B_ 0). 

For any reduced basis ( _v_ 1 _, v_ 2), we have _|⟨v_ 1 _, v_ 2 _⟩| ≤_<sup><u>1</u></sup> 2<sup>_∥v_1</sup><sup>_∥_</sup> 2<sup>2</sup><sup>_≤_</sup> 2<sup><u>1</u></sup><sup>_∥v_1</sup><sup>_∥_2</sup><sup>_∥v_2</sup><sup>_∥_2.BytheAM–GM</sup> inequality, _|x_ 1 _x_ 2 _| ∥v_ 1 _∥_ 2 _∥v_ 2 _∥_ 2 _≤_<sup><u>1</u></sup> 2 (︁ _x_ 12<sup>_∥v_1</sup><sup>_∥_</sup> 2<sup>2+</sup><sup>_x_</sup> 2<sup>2</sup><sup>_∥v_2</sup><sup>_∥_</sup> 2<sup>2</sup> )︁, and therefore 



<!-- Start of picture text -->
∥x 1 v 1 +  x 2 v 2 ∥ 2 2 ≥ x 2 1 ∥v 1 ∥ 2 2 +  x 2 2 ∥v 2 ∥ 2 2 −|x 1 x 2 | ∥v 1 ∥ 2 ∥v 2 ∥ 2 ≥ 1 (︁ x 12 ∥v 1 ∥ 2 2 +  x 2 2 ∥v 2 ∥ 2 2 )︁ .<br>2<br><!-- End of picture text -->

Now take any integers _x_ 1 _, x_ 2 with _x_ 2 _̸_ = 0: 

- if _x_ 1 = 0, then _∥x_ 2 _v_ 2 _∥_ 2 _≥∥v_ 2 _∥_ 2; 

- if _|x_ 1 _| ≥|x_ 2 _| ≥_ 1, then 2 _|⟨v_ 1 _, v_ 2 _⟩| ≤∥v_ 1 _∥_<sup>2</sup> 2<sup>yields</sup><sup>_∥x_1</sup><sup>_v_1+</sup><sup>_x_2</sup><sup>_v_2</sup><sup>_∥_2</sup> 2<sup>_≥x_2</sup> 2<sup>_∥v_2</sup><sup>_∥_2</sup> 2<sup>+</sup><sup>_|x_1</sup><sup>_|_(</sup><sup>_|x_1</sup><sup>_| −_</sup> _|x_ 2 _|_ ) _∥v_ 1 _∥_<sup>2</sup> 2<sup>_≥∥v_2</sup><sup>_∥_2</sup> 2<sup>;</sup> 

- if _|x_ 2 _| > |x_ 1 _| ≥_ 1, then _|x_ 1 _x_ 2 _| − x_<sup>2</sup> 1<sup>_>_0and</sup><sup>_∥v_1</sup><sup>_∥_2</sup> 2<sup>_≤∥v_2</sup><sup>_∥_2</sup> 2<sup>yield</sup><sup>_∥x_1</sup><sup>_v_1 +</sup><sup>_x_2</sup><sup>_v_2</sup><sup>_∥_2</sup> 2<sup>_≥x_2</sup> 2<sup>_∥v_2</sup><sup>_∥_2</sup> 2<sup>_−_</sup> ( _|x_ 1 _x_ 2 _| − x_<sup>2</sup> 1<sup>)</sup><sup>_∥v_1</sup><sup>_∥_2</sup> 2<sup>_≥_(</sup><sup>_x_2</sup> 2<sup>_−|x_1</sup><sup>_x_2</sup><sup>_|_+</sup><sup>_x_2</sup> 1<sup>)</sup><sup>_∥v_2</sup><sup>_∥_2</sup> 2<sup>_≥∥v_2</sup><sup>_∥_2</sup> 2<sup>.</sup> 

Thus every vector in Λ _\_ Z _v_ 1 has norm _≥∥v_ 2 _∥_ 2, while every nonzero vector in Z _v_ 1 has norm _≥∥v_ 1 _∥_ 2. This proves _∥v_ 1 _∥_ 2 = _λ_ 1(Λ) and _∥v_ 2 _∥_ 2 = _λ_ 2(Λ). Finally, det(Λ)<sup>2</sup> = _∥v_ 1 _∥_<sup>2</sup> 2<sup>_∥v_2</sup><sup>_∥_2</sup> 2<sup>_−⟨v_1</sup><sup>_, v_2</sup><sup>_⟩_2</sup><sup>_∈_</sup> [<sup><u>3</u></sup> 4<sup>_∥v_1</sup><sup>_∥_</sup> 2<sup>2</sup><sup>_∥v_2</sup><sup>_∥_2</sup> 2<sup>_,∥v_1</sup><sup>_∥_2</sup> 2<sup>_∥v_2</sup><sup>_∥_2</sup> 2<sup>].</sup> 

_Part_ (2) _._ Because _N_ is odd, _GN /QN_ is an elementary abelian 2-group of order 2<sup>_ω_(</sup><sup>_N_)</sup> . For disjoint _r_ 0-element subsets _A, B ⊆Q_ , (<sup>∏︁</sup> _p∈A_<sup>_p_)(∏︁</sup> _q∈B_<sup>_q_)</sup><sup>_−_1</sup><sup>_∈QN_holdsifandonlyif∏︁</sup> _p∈A⊔B_<sup>_p∈QN_.</sup> Each 2 _r_ 0-element subset _U ⊆Q_ splits into (︁2 _rr_ 00)︁ ordered pairs ( _A, B_ ), so letting _N_ ( _Q, r_ 0) denote 

50 

the number of ordered disjoint pairs ( _A, B_ ) with (<sup>∏︁</sup> _p∈A_<sup>_p_)(∏︁</sup> _q∈B_<sup>_q_)</sup><sup>_−_1mod</sup><sup>_N∈QN_,character</sup> orthogonality on _GN /QN_ gives 



<!-- Start of picture text -->
N ( Q, r 0) 1<br>=<br>∑︂ ∑︂ ∏︂ χ ( p ) .<br>(︁2 rr 00) |GN /QN | χ∈G ˆ︂ N /QN U ⊆Q p∈U<br>|U | =2 r 0<br><!-- End of picture text -->

ˆ︂ The trivial character _χ_ = **1** contributes (︁ _M_ 2 _rQ_ 0 )︁. Fix any nontrivial _χ ∈ GN /QN_ , list ( _χ_ ( _p_ )) _p∈Q_ as _w_ = ( _w_ 1 _, . . . , wMQ_ ) _∈{_ +1 _, −_ 1 _}_<sup>_MQ_</sup> , and put _e_ 2 _r_ 0( _w_ ) :=<sup>∑︁</sup> _|U |_ =2 _r_ 0 ∏︁ _i∈U_<sup>_wi_.Let</sup><sup>_M_+:=#</sup><sup>_{i_:</sup><sup>_wi_=+1</sup><sup>_}_,</sup> _M−_ := _MQ − M_ +, _s_ 1 := _M_ + _− M−_ , _K_ := min( _M_ + _, M−_ ) = ( _MQ −|s_ 1 _|_ ) _/_ 2, and _ϵ_ := +1 if _s_ 1 _≥_ 0 else _−_ 1. In Z[ _Z_ ], 



<!-- Start of picture text -->
MQ<br>∑︂ ek ( w ) Z k = (1 +  Z ) M + (1  − Z ) M− = (1  − Z 2 ) K (1 +  ϵZ ) |s 1 | .<br>k =0<br><!-- End of picture text -->

Extracting the coefficient of _Z_<sup>2</sup><sup>_r_0</sup> (using _ϵ_<sup>2</sup><sup>_r_0</sup><sup>_−_2</sup><sup>_j_</sup> = +1) gives _e_ 2 _r_ 0( _w_ ) =<sup>∑︁</sup><sup>_r_</sup> _j_<sup>0</sup> =0<sup>(</sup><sup>_−_1)</sup><sup>_jaj_with</sup><sup>_aj_:=</sup> (︁ _Kj_ )︁(︁2 _r|_ 0 _s−_ 1 _|_ 2 _j_ )︁ _≥_ 0: 



<!-- Start of picture text -->
• Case 1: |s 1 | ≥ 2 r 0 + 2 r 0 √ MQ. If aj +1 >  0 (0  ≤ j ≤ r 0  − 1), then aj >  0 and<br><!-- End of picture text -->



<!-- Start of picture text -->
aj +1 = K − j (2 r 0  − 2 j )(2 r 0  − 2 j − 1) · 4 r 0 2<br>aj j  + 1 · ( |s 1 | − 2 r 0 + 2 j  + 2)( |s 1 | − 2 r 0 + 2 j  + 1) ≤ M 2 Q ( |s 1 | − 2 r 0) 2 ≤ 1 2 <  1 .<br>Hence aj +1 ≤ aj for all j , and pairing adjacent terms gives e 2 r 0( w ) = ∑︁ ⌊ h ( =0 r 0 − 1) / 2 ⌋ ( a 2 h −<br>a 2 h +1) +  1 2 |r 0 ar 0 ≥ 0.<br>• Case 2: |s 1 | <  2 r 0 + 2 r 0 √ MQ. Since MQ ≥ 16, we have √ MQ ≥ 4, so |s 1 | <  3 r 0 √ MQ . Using<br>(︁ nk )︁ ≤ nk/k !,<br>r 0 K j √ MQ ) 2 r 0 − 2 j 1 (3 r 0) ν<br>|e 2 r 0( w ) | ≤ ∑︂ ≤ MQ r 0 ∑︂ ∑︂ =  MQ r 0 e 3 r 0+1 .<br>j =0 j ! · (3 r (2 0 r 0  − 2 j )! (︃ j∞ =0 j ! )︃(︃ ν∞ =0 ν ! )︃<br>Thus e 2 r 0( w ) ≥−MQ r 0 e 3 r 0+1 for every nontrivial χ , yielding N ( Q, r 0) ≥ (︁2 rr 00)︁( |GN /Q 1 N | (︁ M 2 rQ 0 )︁ −<br>MQ r 0 e 3 r 0+1).<br><!-- End of picture text -->

As _t_ varies uniformly over _GN_ , _z_ = _st_<sup>2</sup> mod _N_ is uniform on _QN_ . For each of the _N_ ( _Q, r_ 0) valid pairs ( _A, B_ ), put _u_ :=<sup>∏︁</sup> _p∈A_<sup>_p_and</sup><sup>_v_:=∏︁</sup> _q∈B_<sup>_q_.Thengcd(</sup><sup>_u, v_) = 1,1</sup><sup>_≤u, v≤Q_</sup> 0<sup>_r_0</sup><sup>_≤_</sup><sup><u>1</u></sup> 2 _~~√~~ N_ , and _zA,B_ := _uv_<sup>_−_1</sup> mod _N ∈ QN_ . The map ( _A, B_ ) _↦→ zA,B_ is injective: if _u_ 1 _v_ 1<sup>_−_1</sup> _≡ u_ 2 _v_ 2<sup>_−_1</sup> (mod _N_ ), then _N |_ ( _u_ 1 _v_ 2 _− u_ 2 _v_ 1) with _|u_ 1 _v_ 2 _− u_ 2 _v_ 1 _| <_<sup><u>1</u></sup> 4<sup>_N_,forcing</sup><sup>_u_1</sup><sup>_v_2=</sup><sup>_u_2</sup><sup>_v_1,hence(</sup><sup>_u_1</sup><sup>_, v_1)=(</sup><sup>_u_2</sup><sup>_, v_2)</sup> and ( _A_ 1 _, B_ 1) = ( _A_ 2 _, B_ 2) by coprimality and unique prime factorization. Moreover, whenever _z_ = _zA,B_ , ( _u, v_ ) _∈ Lz \ {_ <u>(0</u> _<u>,</u>_ 0) _}_ has _∥_ ( _u, v_ ) _∥_ 2 _≤_ ~~√~~ _N/_ 2. Any shortest nonzero vector ( _x_ 1 _, y_ 1) of _Lz_ satisfies _∥_ ( _x_ 1 _, y_ 1) _∥_ 2 _≤_ ~~√~~ _N/_ 2 and _x_ 1 _v − y_ 1 _u ≡_ 0 (mod _N_ ). By Cauchy–Schwarz, _|x_ 1 _v − y_ 1 _u| ≤ ∥_ ( _x_ 1 _, y_ 1) _∥_ 2 _∥_ ( _v, −u_ ) _∥_ 2 _≤ N/_ 2 _< N_ , forcing _x_ 1 _v_ = _y_ 1 _u_ . Since gcd( _u, v_ ) = 1 and _∥_ ( _x_ 1 _, y_ 1) _∥_ 2 _≤ ∥_ ( _u, v_ ) _∥_ 2, normalizing _x_ 1 _>_ 0 gives ( _x_ 1 _, y_ 1) = ( _u, v_ ). Dividing _N_ ( _Q, r_ 0) by _|QN |_ and using _|GN /QN |· |QN |_ = _φ_ ( _N_ ) finishes the proof. _Proof of Proposition 2.4._ Reversing _i ↔ n − i_ swaps ( _a, −b_ ) with ( _−b, a_ ), so we may assume _|b|_ = _C ≥|a| ≥_ 1. For 0 _≤ k ≤ n_ , let _q_ ˜︁ _k_ be the density of<sup>∑︁</sup> _i_<sup>_k_</sup> =0<sup>_Uiai_(</sup><sup>_−b_)</sup><sup>_k−i_and</sup><sup>_qk_(</sup><sup>_z_):=</sup> Pr[<sup>∑︁</sup><sup>_k_</sup> _i_ =0<sup>_wiai_(</sup><sup>_−b_)</sup><sup>_k−i_=</sup><sup>_z_].</sup> First, _q_ ˜︁0 = 2 _W_ <u>1</u> 0<sup>**1**[</sup><sup>_−W_</sup> 0<sup>_,W_</sup> 0<sup>]iseven,nonincreasingon[0</sup><sup>_, ∞_),andboundedby</sup> 2 _W_ <u>1</u> 0<sup>.For</sup><sup>_k≥_</sup> 1, _q_ ˜︁ _k_ ( _x_ ) = 2 _W_ <u>10</u> _|b|_ ∫︁ _−WW_ 0 0<sup>_q_˜︁</sup><sup>_k−_1((</sup><sup>_x −akt_)</sup><sup>_/_(</sup><sup>_−b_))</sup><sup>_dt_iscontinuous.Because(</sup><sup>**1**[</sup><sup>_−s_</sup> 1<sup>_,s_</sup> 1<sup>]</sup><sup>_∗_</sup><sup>**1**[</sup><sup>_−s_</sup> 2<sup>_,s_</sup> 2<sup>])(</sup><sup>_x_)=</sup> 

51 

max(0 _,_ min( _x_ + _s_ 1 _, s_ 2) _−_ max( _x−s_ 1 _, −s_ 2)) is even and nonincreasing on [0 _, ∞_ ), layer-cake integration shows that even unimodal densities are closed under convolution. Thus _q_ ˜︁ _k_ is even, nonincreasing on <u>1</u> [0 _, ∞_ ), supported on [ _−Rk, Rk_ ], and obeys _∥q_ ˜︁ _k∥∞_ = _q_ ˜︁ _k_ (0) _≤ |_<sup><u>1</u></sup> _b|_<sup>_∥q_˜︁</sup><sup>_k−_1</sup><sup>_∥∞≤_</sup> 2 _W_ 0 _C_<sup>_k_.</sup> _<u>εk</u>_ <u>1</u> Second, we prove _|qk_ ( _z_ ) _− q_ ˜︁ _k_ ( _z_ ) _| ≤ W_ 0 _C_<sup>_k_for</sup><sup>_|z| ≤Rk_byinductionon</sup><sup>_k_,startingwith</sup><sup>_ε_0:=</sup> 4 _W_ 0 (as 2 _W_ <u>1</u> 0<sup>_−_</sup> 2 _W_ <u>10+1</u><sup>_≤_</sup> 4 _W_ <u>1</u> 0<sup><u>2</u>).For</sup><sup>_k≥_1and</sup><sup>_|z| ≤Rk_,sincegcd(</sup><sup>_ak, |b|_) = 1,theintegersolutions</sup><sup>_t ∈_</sup> [ _−W_ 0 _, W_ 0] to _a_<sup>_k_</sup> _t ≡ z_ (mod _|b|_ ) form an arithmetic progression _t_ 0 _< t_ 1 _< · · · < tMz−_ 1 of step _|b|_ = _C_ satisfying _t_ 0 + _W_ 0 _≤ C_ , _W_ 0 _− tMz−_ 1 _≤ C_ , and _Mz ≤_<sup><u>2</u></sup><sup>_<u>W</u>_</sup> _C_<sup><u>0+1</u></sup> + 1. Put _g_ ( _t_ ) := _q_ ˜︁ _k−_ 1(( _z − a_<sup>_k_</sup> _t_ ) _/_ ( _−b_ )) and _ek−_ 1 := _qk−_ 1 _− q_ ˜︁ _k−_ 1; then _qk_ ( _z_ ) = 2 _W_ <u>10+1</u> ∑︁ _Mm_ =0 _z−_ 1<sup>(</sup><sup>_g_(</sup><sup>_tm_) +</sup><sup>_ek−_1((</sup><sup>_z−aktm_)</sup><sup>_/_(</sup><sup>_−b_))).Because</sup> _g_ is unimodal with _∥g∥∞ ≤_ 2 _W_ 01 _C_<sup>_k−_1andtotalvariation</sup><sup>_≤_2</sup><sup>_∥g∥∞_on[</sup><sup>_−W_0</sup><sup>_, W_0],comparing</sup> ∫︁ _−WW_ 0 0<sup>_g_(</sup><sup>_t_)</sup><sup>_dt_with</sup><sup>_C_∑︁</sup> _m_<sup>_M_</sup> =0<sup>_z−_1</sup><sup>_g_(</sup><sup>_tm_)across[</sup><sup>_−W_0</sup><sup>_, t_0],[</sup><sup>_tm, tm_+1],and[</sup><sup>_tM_</sup> _z_<sup>_−_1</sup><sup>_, W_0]incurserroratmost</sup> <u>1</u> 5 _<u>∥g∥∞</u>_ 5 _C/_ <u>(4</u> _W_ <u>0)</u> _<u>W</u>_ <u>0</u> _<u>W</u>_ <u>0</u> 5 _C∥g∥∞_ , giving _q_ ˜︁ _k_ ( _z_ ) _−_ 2 _W_ 0 ∑︁ _Mm_ =0 _z−_ 1<sup>_g_(</sup><sup>_tm_)</sup> _≤_ 2 _W_ 0 _≤ W_ 0 _C_<sup>_k_</sup> . Using _C ≤_ 4 _n_<sup>_≤_</sup> 4<sup>,we</sup> also have ( 2 _W_ <u>1</u> 0<sup>_−_</sup> 2 _W_ <u>10+1</u><sup>)</sup><sup>_Mz∥g∥∞≤_3</sup> _W_<sup>_<u>/</u>_</sup><sup><u>(8</u></sup> 0<sup>_W_</sup> _C_<sup>_k_</sup><sup><u>0)</u></sup> and 2 _WM_ 0 _<u>z</u>_ +1 _Wε_ 0 _<u>kC−</u>_<sup>_k_</sup> <u>1</u><sup>_−_1</sup><sup>_≤_(1 +</sup> 2 _WC_ 0<sup>)</sup> _W_<sup>_εk_</sup> 0<sup>_−_</sup> _C_<sup><u>1</u></sup><sup>_k_.Hence</sup><sup>_εk≤_</sup> (1 + 2 _WC_ 0<sup>)</sup><sup>_εk−_1 +</sup> _W_<sup><u>2</u></sup><sup>_<u>C</u>_</sup> 0<sup>.Since(1 +</sup> 2 _WC_ 0<sup>)</sup><sup>_n≤e_1</sup><sup>_/_8</sup><sup>_<_</sup><sup><u>3</u></sup> 2<sup>,inductiongives</sup><sup>_εn≤_</sup><sup><u>3</u></sup> 2<sup>(</sup> 4 _W_ <u>1</u> 0<sup>+</sup><sup><u>2</u></sup> _W_<sup>_<u>nC</u>_</sup> 0<sup>)</sup><sup>_≤_</sup><sup><u>4</u></sup> _W_<sup>_<u>nC</u>_</sup> 0<sup>.</sup> Third, since _q_ ˜︁ _n_ is even and _q_ ˜︁ _n_ ( _Rn_ + 1) = 0, we have _q_ ˜︁ _n_ ( _|z|_ ) =<sup>∑︁</sup><sup>_R_</sup> _R_<sup>_n_</sup> = _|z|_<sup>∆</sup><sup>_q_˜︁</sup><sup>_n_(</sup><sup>_R_)andtherefore</sup> ∑︁ _Rz_ = _n−Rn_<sup>_q_˜︁</sup><sup>_n_(</sup><sup>_z_)</sup><sup>_f_(</sup><sup>_z_) =∑︁</sup> _R_<sup>_Rn_</sup> =0<sup>∆</sup><sup>_q_˜︁</sup><sup>_n_(</sup><sup>_R_) ∑︁</sup><sup>_R_</sup> _z_ = _−R_<sup>_f_(</sup><sup>_z_).Replacing</sup><sup>_qn_(</sup><sup>_z_)by</sup><sup>_q_˜︁</sup><sup>_n_(</sup><sup>_z_)altersE</sup><sup>_w_[</sup><sup>_f_(</sup><sup>_Sn_(</sup><sup>_w_))]by</sup> at most (2 _Rn_ + 1) _W_ 0<sup><u>2</u></sup> <u>4</u><sup>_C_</sup> _<u>n</u>_<sup>_n−_1</sup><sup>_≤_9</sup><sup>_n_</sup><sup><u>(</u></sup><sup>_n_</sup> _W_<sup><u>+</u></sup> 0<sup>1)</sup><sup>_C_</sup> (since _Rn ≤_ ( _n_ + 1) _W_ 0 _C_<sup>_n_</sup> and ( _n_ + 1) _W_ 0 _C_<sup>_n_</sup> _≥_ 8). Taking _f ≡_ 1 gives the second displayed bound. Finally, summation by parts gives for every integer _R_ 0 _≥_ 1 (noting ∆ _q_ ˜︁ _n_ ( _R_ ) = 0 for _R > Rn_ ): 



<!-- Start of picture text -->
R 0 − 1 R 0 − 1<br>R 0<br>∑︂ (2 R  + 1)∆ q ˜︁ n ( R ) = ∑︂ q ˜︁ n ( z )  − (2 R 0  − 1) q ˜︁ n ( R 0)  ≤ (2 R 0  − 1) ∥q ˜︁ n∥∞ ≤<br>W 0 C n .<br>R =0 z = − ( R 0 − 1)<br><!-- End of picture text -->

_Proof of Proposition 2.5. Part_ (1) _._ Because _A_ = Z[ _θ_ ] is a 1-dimensional Noetherian domain, for each p _∈_ Max( _A_ ) and _x, y ∈ A \ {_ 0 _}_ , the quotient _A_ p _/xA_ p has finite length, and multiplication by _x_ gives the short exact sequence 0 _→ A_ p _/yA_ p _→ A_ p _/xyA_ p _→ A_ p _/xA_ p _→_ 0. Thus _l_ p _,A_ ( _xy_ ) = _l_ p _,A_ ( _x_ ) + _l_ p _,A_ ( _y_ ), which extends uniquely to _K_<sup>_×_</sup> = Frac( _A_ )<sup>_×_</sup> via _l_ p _,A_ ( _x/y_ ) := _l_ p _,A_ ( _x_ ) _− l_ p _,A_ ( _y_ ). Since _|_ ∆<sup>˜</sup> _|_ = [ _OK_ : _A_ ]<sup>2</sup> _|_ ∆ _K|_ , every prime _p_ ∤ ∆<sup>˜</sup> obeys _p_ ∤ [ _OK_ : _A_ ], so _A_ ( _p_ ) = _OK,_ ( _p_ ). Every localization _OK,_ P is a discrete valuation ring whose Jordan–Hölder length equals ordP. 

_Part_ (2) _._ Let _σ_ 1 _, . . . , σd_ : _K ↪→_ C be the complex embeddings of _K_ with _σ_ 1 = id, and write _θm_ := _σm_ ( _θ_ ). Dividing monic _f_<sup>˜</sup> ( _X_ ) _∈_ Z[ _X_ ] by _X −θ_ in _A_ [ _X_ ] yields _Q_ ( _X_ ) := _<u>fX</u>_ ˜( _−Xθ_ <u>)</u><sup>=∑︁</sup><sup>_d_</sup> _j_ =0<sup>_−_1</sup><sup>_cj_(</sup><sup>_θ_)</sup><sup>_Xj∈A_[</sup><sup>_X_].</sup> Because _Q_ ( _θ_ 1) = _f_<sup>˜</sup><sup>_′_</sup> ( _θ_ ) and _Q_ ( _θm_ ) = 0 for all _m ≥_ 2, every _y ∈OK_ satisfies 



<!-- Start of picture text -->
d− 1 d d− 1 d<br>∑︂ Tr K/ Q( yθ j )  cj ( θ ) = ∑︂ σm ( y ) ∑︂ θm j cj ( θ ) = ∑︂ σm ( y )  Q ( θm ) = f ˜ ′ ( θ ) y.<br>j =0 m =1 j =0 m =1<br><!-- End of picture text -->

Since _yθ_<sup>_j_</sup> _∈OK_ , each trace Tr _K/_ Q( _yθ_<sup>_j_</sup> ) lies in Z, and _cj_ ( _θ_ ) _∈ A_ ; hence _f_<sup>˜</sup><sup>_′_</sup> ( _θ_ ) _OK ⊆ A_ . Now put _VOK_ := _{x ∈ K_<sup>_×_</sup> : ordP( _x_ ) _≡_ 0 (mod 2) _∀_ P _⊂OK}_ and _S_ ˜∆ := _{_ P _⊂OK_ prime : _S_ ˜∆ P _|_ ∆<sup>˜</sup> _OK}_ . Then _|S_ ˜∆ _| ≤ d ω_ ( _|_ ∆<sup>˜</sup> _|_ ) _≤ d_ log2( _|_ ∆<sup>˜</sup> _|_ + 4). By part (1), the homomorphism _VA →_ F2 sending _x ↦→_ (ordP( _x_ ) mod 2)P _∈S_ ˜∆<sup>haskernel</sup><sup>_VA ∩VOK⊇_(</sup><sup>_K×_)2,sodimF2(</sup><sup>_VA/_(</sup><sup>_K×_)2)</sup><sup>_≤|S_˜∆</sup><sup>_|_+</sup> dimF2( _VOK /_ ( _K_<sup>_×_</sup> )<sup>2</sup> ). Sending _x ∈ VOK_ ( _xOK_ = a<sup>2</sup> ) to [a] _∈_ Cl( _OK_ )[2] yields the exact sequence 1 _−→OK_<sup>_×/_(</sup><sup>_O_</sup> _K_<sup>_×_)2</sup><sup>_−→VO_</sup> _K_<sup>_/_(</sup><sup>_K×_)2</sup><sup>_−→_Cl(</sup><sup>_OK_)[2]</sup><sup>_−→_1</sup><sup>_._</sup> 

By Dirichlet’s unit theorem, dimF2( _OK_<sup>_×/_(</sup><sup>_O_</sup> _K_<sup>_×_)2) =</sup><sup>_r_1 +</sup><sup>_r_2</sup><sup>_≤d_.ByMinkowski’sbound,everyideal</sup> class contains an integral ideal of norm at most _MK_ := ~~√~~ _|_ ∆ _K| ≤_ ~~√~~ _|_ ∆<sup>˜</sup> _|_ . For each _n ∈_ N, the 

52 

number of integral ideals of _OK_ of norm _n_ is at most _τd_ ( _n_ ) (the number of _d_ -tuples of positive integers multiplying to _n_ , as at most _d_ primes lie over each rational prime _p_ ). Induction on _d ≥_ 1 using<sup>∑︁</sup> _m≤X_<sup>_m−_1</sup><sup>_≤_1 + ln</sup><sup>_X_gives∑︁</sup> 1 _≤n≤MK_<sup>_τd_(</sup><sup>_n_)</sup><sup>_≤MK_(1 + ln</sup><sup>_MK_)</sup><sup>_d−_1,sotheclassnumber</sup> _hK_ := _|_ Cl( _OK_ ) _|_ obeys 



<!-- Start of picture text -->
log2  hK ≤ 2 1 log2  |  ˜∆ |  + ( d − 1) log2 (︂1 + 2 1 ln  |  ˜∆ | )︂ ≤ d  log2( | ∆ ˜ |  + 4)<br><!-- End of picture text -->

(since 1 +<sup><u>1</u></sup> 2<sup>ln</sup><sup>_X≤X_+ 4forall</sup><sup>_X≥_1).CombiningtheseestimatesyieldsdimF2(</sup><sup>_VA/_(</sup><sup>_K×_)2)</sup><sup>_≤_</sup> 2 _d_ log2( _|_ ∆<sup>˜</sup> _|_ + 4) + _d_ . 

## **References** 

- [1] M. Agrawal, N. Kayal, and N. Saxena, _PRIMES is in P_ , Ann. of Math. (2) **160** (2004), no. 2, 781–793. 

- [2] M. Agrawal, N. Kayal, and N. Saxena, _Errata: “PRIMES is in P”_ , Ann. of Math. (2) **189** (2019), no. 1, 317–318. 

- [3] J. P. Buhler, H. W. Lenstra, Jr., and C. Pomerance, _Factoring integers with the number field sieve_ , in _The Development of the Number Field Sieve_ (A. K. Lenstra and H. W. Lenstra, Jr., eds.), Lecture Notes in Math., vol. 1554, Springer-Verlag, Berlin, 1993, pp. 50–94. 

- [4] Y. Cai, V. Gupta, Y. Jiang, C. Liaw, A. Mehta, G. Velegkas, and D. Wang, _Cogentic: Multiagent orchestration for automated proof discovery_ , arXiv preprint arXiv:2609.40324 (2026). 

- [5] D. Coppersmith, _Modifications to the number field sieve_ , J. Cryptology **6** (1993), no. 3, 169–180. 

- [6] H. Davenport, _Multiplicative Number Theory_ , 3rd ed. (revised by H. L. Montgomery), Grad. Texts in Math., vol. 74, Springer-Verlag, New York, 2000. 

- [7] J. D. Dixon, _Asymptotically fast factorization of integers_ , Math. Comp. **36** (1981), no. 153, 255–260. 

- [8] D. Harvey and J. van der Hoeven, _Integer multiplication in time O_ ( _n_ log _n_ ), Ann. of Math. (2) **193** (2021), no. 2, 563–617. 

- [9] H. Iwaniec and E. Kowalski, _Analytic Number Theory_ , Amer. Math. Soc. Colloq. Publ., vol. 53, Amer. Math. Soc., Providence, RI, 2004. 

- [10] J. C. Lagarias and A. M. Odlyzko, _Effective versions of the Chebotarev density theorem_ , in _Algebraic Number Fields: L-functions and Galois Properties_ (Proc. Sympos., Univ. Durham, Durham, 1975; A. Fröhlich, ed.), Academic Press, London, 1977, pp. 409–464. 

- [11] A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, _Factoring polynomials with rational coefficients_ , Math. Ann. **261** (1982), no. 4, 515–534. 

- [12] H. W. Lenstra, Jr., and C. Pomerance, _A rigorous time bound for factoring integers_ , J. Amer. Math. Soc. **5** (1992), no. 3, 483–516. 

- [13] H. L. Montgomery and R. C. Vaughan, _The large sieve_ , Mathematika **20** (1973), no. 2, 119–134. 

53 

- [14] H. L. Montgomery and R. C. Vaughan, _Multiplicative Number Theory I: Classical Theory_ , Cambridge Stud. Adv. Math., vol. 97, Cambridge Univ. Press, Cambridge, 2007. 

- [15] H. M. Stark, _Some effective cases of the Brauer–Siegel theorem_ , Invent. Math. **23** (1974), no. 2, 135–152. 

54 

