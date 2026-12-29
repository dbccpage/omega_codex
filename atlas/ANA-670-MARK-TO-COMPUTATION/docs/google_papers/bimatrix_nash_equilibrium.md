# **An Exact Polynomial-Time Algorithm for** <u>15</u><sup>**-ApproximateNashEquilibriainBimatrixGames***</sup> 

#### **Abstract** 

Let _G_ = ( _R, C_ ) be a two-player normal-form (bimatrix) game with rational payoff matrices _R, C ∈_ ([0 _,_ 1] _∩_ Q)<sup>_m×n_</sup> of total binary encoding length _L_ . We construct an explicit deterministic algorithm, MaximinKiteNE, that runs in time poly( _L_ ) and outputs an exact rational <u>15</u><sup>-</sup> approximate Nash equilibrium ( _x, y_ ) _∈_ (∆ _m ∩_ Q<sup>_m_</sup> ) _×_ (∆ _n ∩_ Q<sup>_n_</sup> ) of binary encoding length poly( _L_ ) satisfying _f_ ( _x, y_ ) _≤_<sup><u>1</u></sup> 5<sup>.Thisestablishesanexactpolynomial-time</sup><sup>_r_-approximation</sup> ( _δ_ = 0) at _r_ = <u>15</u><sup>—improvingtheearlier</sup> <u>13</u><sup>+</sup><sup>_δ_barrier(Deligkasetal.[4])andtherecent</sup> bound of approximately 0 _._ 30954 + _δ_ (Li and Li [8])—and immediately yields a polynomial-time approximation scheme at threshold _r_ =<sup><u>1</u></sup> 5<sup>.</sup> 

The algorithm first computes exact zero-sum security values ( _vR, vC_ ) and immediately outputs the minimax strategy profile if max _{vR, vC} ≤_<sup><u>1</u></sup> 5<sup>.Otherwise,afterswappingplayerrolesif</sup> _vC > vR_ , it runs a constant-horizon discrete filter bank of _K_ 1 = 3 _·_ 2<sup>56</sup> exponentially averaged row strategies anchored at weight<sup><u>1</u></sup> 4<sup>toamaximinstrategy,queryingaprimal-dual</sup><sup><u>1</u></sup> 5<sup>-kitelinear</sup> program at each step. If the loop never halted, continuous-time interpolation of its dual witnesses would solve a Volterra integral inequality system on [0 _, S_ 1]. Using Plancherel scale-lag estimates and exact Fundamental Theorem of Calculus identities, we show that any solution to this Volterra system forces an explicit three-variable piecewise-rational functional _H_ ( _z, c_ 1 _, c_ 2) on [<sup><u>1</u></sup> 4<sup>_,_4]3to exceed</sup><sup>_−_2</sup><sup>_−_14,whereas exact rational algebraic certification proves</sup><sup>_H_(</sup><sup>_z, c_1</sup><sup>_, c_2)</sup><sup>_≤−_</sup> 30001 everywhere on [ 4<sup><u>1</u></sup><sup>_,_4]3.</sup> 

## **1 Introduction and Main Result** 

### **1.1 Problem Formulation and Background** 

- For an integer _d ≥_ 1, let [ _d_ ] := _{_ 1 _, . . . , d}_ , let _e_ 1 _, . . . , ed_ denote the standard basis vectors of R<sup>_d_</sup> , and let 



<!-- Start of picture text -->
d<br>∆ d := {︂ z ∈ R d ≥ 0 : ∑︂ zi = 1}︂<br>i =1<br><!-- End of picture text -->

denote the standard probability simplex. Let _G_ = ( _R, C_ ) be a two-player normal-form (bimatrix) game with integers _m, n ≥_ 1 and rational payoff matrices _R, C ∈_ ([0 _,_ 1] _∩_ Q)<sup>_m×n_</sup> . Set _N_ := max _{m, n}_ , and let _L_ denote the total binary encoding length of ( _R, C_ ), where each rational entry is represented in binary as an integer numerator and a positive integer denominator (see Section 2 for exact bit-length conventions). The mixed-strategy simplices of the row and column players are ∆ _m_ and ∆ _n_ , respectively. 

> * This paper was entirely obtained by Cogentic [2], an agentic framework for mathematical discovery, using Gemini 4 as the base model. There was no human interaction other than the initial prompt for Cogentic to generate a full proof. The Cogentic harness was built by Yang Cai, Vineet Gupta, Yanchen Jiang, Christopher Liaw, Aranyak Mehta, Grigoris Velegkas, and Di Wang. 

1 

Table 1: Progress on polynomial-time _ϵ_ -approximate Nash equilibria in [0 _,_ 1]-bimatrix games. 

|Reference|Guarantee _ϵ_|Runtime|Core Technique|
|---|---|---|---|
|Daskalakis et al. [3]|1<br>2 <sup>(exact)</sup><br>|_O_(_mn_)|Pure profile + best-response mixing|
|Daskalakis et al. [3]|3_−_<br>_~~√~~_<br>5<br>2<br>+_δ ≈_0_._382|poly(_L,_1_/δ_)|Best-response LP + mixing|
|Bosse, Byrka, Markakis [1]|1<br>2 <sup>_−_</sup><br>1<br>3<br>_~~√~~_<br>6 <sup>+</sup><sup>_δ ≈_0</sup><sup>_._3639</sup>|poly(_L,_1_/δ_)|Zero-sum (_R −C_) LP + mixing|
|Tsaknakis, Spirakis [13]|0_._3393 +_δ_<br>|poly(_L,_1_/δ_)|Steepest descent on regret _f_(_x, y_)|
|Deligkas et al. [4]|1<br>3 <sup>+</sup><sup>_δ_</sup>|poly(_L,_1_/δ_)|Refined steepest descent on _f_(_x, y_)|
|Li, Li [8]|_≈_0_._30954 +_δ_|poly(_L,_1_/δ_)|Steepest descent + strategy mixing|
|**This paper (Theorem 1.1)**|1<br>5 <sup>= 0</sup><sup>_._2</sup> <sup>**(exact)**</sup>|poly(_L_)|**Anchored multi-scale** <sup>1</sup><br>5<sup>**-kite LP**</sup>|



For a mixed strategy profile ( _x, y_ ) _∈_ ∆ _m ×_ ∆ _n_ , we define the best-response payoffs _M_ 1 _, M_ 2, the individual regrets _f_ 1 _, f_ 2, and the maximum regret _f_ by 



<!-- Start of picture text -->
M 1( y ) := max i∈ [ m ] e i ⊤Ry, M 2( x ) := max j∈ [ n ] x⊤Cej,<br>f 1( x, y ) :=  M 1( y )  − x ⊤ Ry, f 2( x, y ) :=  M 2( x )  − x ⊤ Cy,<br>f ( x, y ) := max{︁ f 1( x, y ) , f 2( x, y )}︁ . (1.1)<br><!-- End of picture text -->

For _ϵ ≥_ 0, a profile ( _x, y_ ) _∈_ ∆ _m ×_ ∆ _n_ is an _ϵ-approximate Nash equilibrium_ ( _ϵ_ -NE) of _G_ if _f_ ( _x, y_ ) _≤ ϵ_ . We distinguish two polynomial-time approximation regimes: 

-  A _polynomial-time approximation scheme (PTAS) at threshold r_ takes a rational game _G_ = ( _R, C_ ) of encoding length _L_ and a rational _δ >_ 0, and outputs an ( _r_ + _δ_ )-NE in time poly( _L,_ 1 _/δ_ ). 

-  An _exact polynomial-time r-approximation_ (corresponding to _δ_ = 0) takes a rational game _G_ = ( _R, C_ ) of encoding length _L_ and outputs an _r_ -NE in time poly( _L_ ). 

Every finite bimatrix game admits an exact Nash equilibrium (0-NE) by Nash’s theorem [10]. For any _ϵ >_ 0, Lipton, Markakis, and Mehta [9] compute an _ϵ_ -NE in quasi-polynomial time _N_<sup>_O_(log</sup><sup>_N/ϵ_2)</sup> by enumerating uniform strategies of support size _O_ (log _N/ϵ_<sup>2</sup> ). On the hardness side, Feder, Nazerzadeh, and Saberi [5] proved that for every constant _c >_ 0, there exist _N × N_ games in which every (<sup><u>1</u></sup> 2<sup>_−c_)-NErequiressupportsizeΩ(log</sup><sup>_N_).Undertheexponential-timehypothesis</sup> for PPAD, Rubinstein [11] established a universal constant _ϵ_<sup>_∗_</sup> _>_ 0 such that computing an _ϵ_<sup>_∗_</sup> -NE requires _N_<sup>Ω(log</sup><sup>_N_)</sup> time. 

Between this unknown hardness threshold _ϵ_<sup>_∗_</sup> and the trivial<sup><u>1</u></sup> 2<sup>guarantee, a sequence of polynomial-</sup> time algorithms steadily reduced the achievable approximation error (Table 1). Early algorithms combined linear programming with best-response mixing to achieve<sup><u>1</u></sup> 2<sup>and</sup><sup><u>3</u></sup><sup>_−_</sup> 2 _~~<u>√</u>~~_ <u>5</u> _≈_ 0 _._ 382 [3], and later<sup><u>1</u></sup> <u>1</u> 2<sup>_−_</sup> 3 _~~√~~_ 6<sup>_≈_0</sup><sup>_._3639[1].Subsequentworkturnedtosteepestdescentonthenon-convexregret</sup> function _f_ ( _x, y_ ), reaching 0 _._ 3393 + _δ_ [13],<sup><u>1</u></sup> 3<sup>+</sup><sup>_δ_[4],and,withadditionalstrategy-mixingsteps,</sup> approximately 0 _._ 30954 + _δ_ [8]. In this paper, we bypass stationary-point descent altogether and achieve an exact<sup><u>1</u></sup> 5<sup>-NEindeterministictimepoly(</sup><sup>_L_)usingaconstantnumberofexactrational</sup> linear programs. 

### **1.2 Main Result** 

Our main theorem gives an explicit deterministic exact polynomial-time<sup><u>1</u></sup> 5<sup>-approximationforall</sup> rational [0 _,_ 1]-bimatrix games. 

2 



<!-- Start of picture text -->
1. Algorithm 2. Volterra 3. 3D Lower<br>MaximinKiteNE if no System Plancherel Bound exact 4. Exact Algebra<br>Zero-sum screen halt Anchored V 1 / 5 & FTC Reduction to [ 1 4 ,  4]3 cert. Upper Bound on H<br>+ T 1 steps ∀ ( z, c 1 , c 2) ∈ [ 1 4 ,  4]3:<br>anchoredof K 1-scale 1 5 -kite1 4 -LP X inequality j + Yj ≤ 4 7 on and [0 , S dual 1] H∃ (( z, cz, c 11 , c, c 22)) ∈≥− [ 1 42 ,  4] − 143: H ((Lems. z, c 1 , c 25.2) ≤− –5.43000)1<br>(Def. 2.4) (Prop. 4.1)<br>(Sec. 2)<br>Contradiction ( − 30001 < − 2 − 14 ) = ⇒ MaximinKiteNE halts with an exact 1 5 -NE (Thm. 1.1)<br><!-- End of picture text -->

Figure 1: Overview of the four-stage proof architecture for Theorem 1.1. 

**Theorem 1.1** (Exact Polynomial-Time<sup><u>1</u></sup> 5<sup>-ApproximateNashEquilibrium)</sup><sup>**.**</sup><sup>_Thereisanexplicit_</sup> _deterministic algorithm_ MaximinKiteNE _that, given any integers m, n ≥_ 1 _and any rational bimatrix game G_ = ( _R, C_ ) _with R, C ∈_ ([0 _,_ 1] _∩_ Q)<sup>_m×n_</sup> _of total binary encoding length L, runs in time_ poly( _L_ ) _and outputs a rational mixed strategy profile_ ( _x_<sup>out</sup> _, y_<sup>out</sup> ) _∈_ (∆ _m ∩_ Q<sup>_m_</sup> ) _×_ (∆ _n ∩_ Q<sup>_n_</sup> ) _of binary encoding length_ poly( _L_ ) _satisfying_ 



<!-- Start of picture text -->
f ( x out , y out )  ≤ 1<br>5 .<br><!-- End of picture text -->

_In particular,_ MaximinKiteNE _is an exact polynomial-time r-approximation (δ_ = 0 _) at the explicit constant r_ =<sup><u>1</u></sup> 5<sup>_._</sup> 

Because every<sup><u>1</u></sup> 5<sup>-NEisa(</sup><sup><u>1</u></sup> 5<sup>+</sup><sup>_δ_)-NEforall</sup><sup>_δ>_0,andpoly(</sup><sup>_L_)</sup><sup>_≤_poly(</sup><sup>_L,_1</sup><sup>_/δ_),Theorem1.1</sup> immediately yields the PTAS formulation as well. 

**Corollary 1.2** (Polynomial-Time Approximation Scheme at Threshold _r_ =<sup><u>1</u></sup> 5<sup>)</sup><sup>**.**</sup><sup>_Attheexplicit_</sup> _threshold r_ =<sup><u>1</u></sup> 5<sup>_,running_MaximinKiteNE</sup><sup>_(ignoringδ)computes,foreveryrationalbimatrixgame_</sup> _G_ = ( _R, C_ ) _with R, C ∈_ ([0 _,_ 1] _∩_ Q)<sup>_m×n_</sup> _of binary encoding length L and every rational δ >_ 0 _, a rational_ ( _r_ + _δ_ ) _-approximate Nash equilibrium in deterministic time_ poly( _L_ ) _≤_ poly( _L,_ 1 _/δ_ ) _._ 

_Remark_ 1.3 (Universal Constants and Polynomiality) _._ The parameters of MaximinKiteNE—the anchoring weight _γ_ 1 =<sup><u>1</u></sup> 4<sup>,thegeometricbase</sup><sup>_ρ_1= 64,thenumberofscales</sup><sup>_K_1= 3</sup><sup>_·_256,thehorizon</sup> exponent _M_ hor = 30, the horizon _S_ 1 = 2<sup>30</sup> _·_ 64<sup>_K_1</sup><sup>_−_1</sup> , the slack _ε_ 0 _,_ 1 = 2<sup>_−_24</sup> , and the iteration cap _T_ 1 = 40 _·_ 2<sup>54</sup> _·_ 64<sup>_K_1</sup><sup>_−_1</sup> + 1—are fixed universal constants independent of _m_ , _n_ , and _L_ . Thus the algorithm solves at most _T_ 1 + 2 = _O_ (1) linear programs of encoding length poly( _L_ ) and keeps all iterate bit lengths uniformly poly( _L_ ) via simplex rounding; its worst-case runtime is strictly deterministic poly( _L_ ) with a polynomial degree independent of _T_ 1. We emphasize transparently, however, that _K_ 1 and _T_ 1 are astronomically large constants chosen to make the asymptotic Plancherel and discretization error bounds elementary and self-contained, rather than optimized for practical computation. Tightening these constants is an interesting open direction. 

### **1.3 Technical Overview** 

Our proof connects linear programming duality, multi-scale Fourier analysis, and exact rational algebra through a four-stage contradiction pipeline (Figure 1). 

**Stage 1: The**<sup><u>1</u></sup> 5<sup>**-kitegeometryandprimal-dualwelfarecap.**</sup> For _s ∈_ (0 _,_<sup><u>1</u></sup> 2<sup>),definethe</sup><sup>_s-kite_</sup> _region_ 



<!-- Start of picture text -->
Ks := {︁( r 1 , r 2)  ∈ R 2 ≥ 0 : (1  − s ) r 1 +  sr 2 ≤ s and sr 1 + (1  − s ) r 2 ≤ s }︁ .<br><!-- End of picture text -->

3 

Any profile ( _x, y_ ) whose regret pair ( _f_ 1( _x, y_ ) _, f_ 2( _x, y_ )) lies in _Ks_ converts into an exact _s_ -NE without solving any linear program (Lemma 2.3(a)). Indeed, if _r_ 1 := _f_ 1( _x, y_ ) _> s_ , mixing the row strategy _x_ toward a row best response _ei_<sup>_∗_</sup> with weight _θ_ := 1 _− s/r_ 1 scales the row regret down to exactly _s_ , while increasing the column regret to at most (1 _− θ_ ) _r_ 2 + _θ_ ; this stays at most _s_ precisely because (1 _− s_ ) _r_ 1 + _sr_ 2 _≤ s_ . The case _r_ 2 _> s_ is symmetric. 

Given any rational row strategy _x_ ˜ _∈_ ∆ _m ∩_ Q<sup>_m_</sup> , we ask via a single linear program whether _some_ column strategy _y ∈_ ∆ _n_ places ( _x, y_ ˜ ) inside _K_ 1 _/_ 5 (Lemma 2.3(b)). If the LP value is at most 5<sup><u>1</u>,</sup> best-response mixing immediately outputs an exact<sup><u>1</u></sup> 5<sup>-NE.IftheLPvalueexceeds</sup><sup><u>1</u></sup> 5<sup>,strongduality</sup> returns a multiplier _λ_<sup>_∗_</sup> _∈_ [<sup><u>1</u></sup> 5<sup>_,_</sup><sup><u>4</u></sup> 5<sup>]andadualrowstrategy</sup><sup>_u∗∈_∆</sup><sup>_m_satisfying</sup> 



<!-- Start of picture text -->
(1  − λ ∗ )( u ∗ − x ˜) ⊤ Rej +  λ ∗ (︁ M 2(˜ x )  − x ˜ ⊤ Cej )︁ > 1 ( ∀j ∈ [ n ]) . (1.2)<br>5<br><!-- End of picture text -->

Before accepting ( _λ_<sup>_∗_</sup> _, u_<sup>_∗_</sup> ), we also test each pure-column profile ( _u_<sup>_∗_</sup> _, ej_ ) against _K_ 1 _/_ 5. If any ( _u_<sup>_∗_</sup> _, ej_ ) enters _K_ 1 _/_ 5, we again halt with a 5<sup><u>1</u>-NE.Otherwise,because</sup><sup>_f_1(</sup><sup>_u∗, ej_)</sup><sup>_≤_1</sup><sup>_−u∗⊤Rej_and</sup> _f_ 2( _u_<sup>_∗_</sup> _, ej_ ) _≤_ 1 _− u_<sup>_∗⊤_</sup> _Cej_ , escaping _K_ 1 _/_ 5 forces a strict _pointwise welfare cap_ on the dual witness _u_<sup>_∗_</sup> : 



<!-- Start of picture text -->
u ∗⊤ ( R  +  C ) ej <  2  − 1 / 5 ( ∀j ∈ [ n ]) .<br>4 / 5 = 4 7<br><!-- End of picture text -->

Thus, whenever the kite LP fails to halt, it returns a response _u_<sup>_∗_</sup> that simultaneously improves row’s payoff against every near-best-response column _ej_ (by (1.2)) and avoids every high-welfare outcome where _R_ + _C ≥_<sup><u>7</u></sup> 4<sup>.</sup> 

**Stage 2: Maximin anchoring and the multi-scale geometric filter bank.** A natural strategy is to move _x_ ˜ toward the dual responses _u_<sup>_∗_</sup> via exponential averaging, turning ( _u_<sup>_∗_</sup> _− x_ ˜)<sup>_⊤_</sup> _Rej_ into a telescoping time derivative. Two obstacles block a naive single-scale average. First, if the row payoffs _u_<sup>_∗⊤_</sup> _Rej_ stay small while _M_ 2( _x_ ˜) stays large, the inequality (1.2) can persist indefinitely. _λ_ <u>(</u> _τ_ <u>)</u> Second, the dual weight _a_ ( _τ_ ) := 1 _−λ_ ( _τ_ )<sup>_∈_[</sup> 4<sup><u>1</u></sup><sup>_,_4]canoscillateovertimeatanarbitrarytimescale,</sup> defeating any fixed decay rate _α_ . 

We overcome both obstacles with two structural mechanisms: 

-  _Zero-sum security screen and_<sup><u>1</u></sup> 4<sup>_-maximinanchoring._Wefirstsolvetwostandardzero-sum</sup> linear programs to obtain the row and column security values ( _vR, vC_ ) together with maximin and minimax strategies (Lemma 2.2). Because payoff entries are nonnegative, the minimax profile ( _x_ min _, y_ min) automatically has regrets _f_ 1 _≤ vR_ and _f_ 2 _≤ vC_ . Hence if max _{vR, vC} ≤_<sup><u>1</u></sup> 5<sup>,</sup> we return ( _x_ min _, y_ min) immediately. Otherwise, swapping player roles when _vC > vR_ yields a normalized game _G_<sup>˜︁</sup> = ( _R,_<sup>˜︁</sup> _C_<sup>˜︁</sup> ) whose row maximin strategy _x_ ˜mm guarantees _rj_ := _x_ ˜<sup>_⊤_</sup> mm<sup>_Re_˜︁</sup><sup>_j≥_</sup> _v_ ˜ _R >_ 5<sup><u>1</u>foreverycolumn</sup><sup>_j_.Anchoringeveryquerystrategyas</sup><sup>_x_˜(</sup><sup>_t_):=</sup> 4<sup><u>1</u></sup><sup>_x_˜mm +</sup><sup><u>3</u></sup> 4<sup>_x_¯(</sup><sup>_t_)injectsthis</sup> guaranteed floor into every dual inequality. 

-  _Multi-scale geometric filter bank._ Rather than tracking a single average, we maintain _K_ 1 = 3 _·_ 2<sup>56</sup> parallel row strategies _x_<sup>(</sup> _k_<sup>_t_)</sup> updated with geometrically separated Euler rates _αk_ = 64<sup>_−_(</sup><sup>_k−_1)</sup> , and set _x_ ¯<sup>(</sup><sup>_t_)</sup> := _K_ <u>11</u> ∑︁ _Kk_ =11<sup>_x_(</sup> _k_<sup>_t_).Exactdenominator-</sup><sup>_D_1(</sup><sup>_m_˜)simplexrounding(Lemma2.1(b))</sup> resets the bit length of every iterate to _O_ ( ˜ _m_ log _L_ ) at each step. 

If MaximinKiteNE runs for _T_ 1 steps without halting, piecewise-constant interpolation of ( _u_<sup>(</sup><sup>_t_)</sup> _, a_<sup>(</sup><sup>_t_)</sup> ) yields a solution to the continuous-time anchored Volterra system _V_ 1 _/_ 5( _K_ 1 _, M_ hor _, ε_ 0 _,_ 1; ˜ _vR_ ) (Definition 2.4) on [0 _, S_ 1], satisfying _Xj_ ( _τ_ ) + _Yj_ ( _τ_ ) _≤_<sup><u>7</u></sup> 4<sup>and</sup> 



<!-- Start of picture text -->
Xj ( τ )  − X ˜︁ j ( τ ) +  a ( τ )(︁ M 2( τ )  − Y ˜︁ j ( τ ))︁ ≥ 1 (︁1 +  a ( τ ))︁ − ε 0 , 1<br>5<br><!-- End of picture text -->

4 

for every _τ ∈_ [0 _, S_ 1] and every _j ∈_ [˜ _n_ ]. 

**Stage 3: Plancherel filter-bank estimates and 3D reduction.** To prove that _V_ 1 _/_ 5 is infeasible, we exploit the spectral geometry of the geometric exponential kernel _k_ 0( _u_ ) = _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_αke−αku_.</sup> Because the decay rates _αk_ = 64<sup>_−_(</sup><sup>_k−_1)</sup> are well separated, the Fourier transform _k_<sup>ˆ</sup> 0( _ξ_ ) = _x_ ( _ξ_ )+ _iy_ ( _ξ_ ) is nearly real and strictly dissipative: _y_ ( _ξ_ )<sup>2</sup> _≤ K_ <u>5</u><sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_))forall</sup><sup>_ξ∈_R(Lemma3.1).Via</sup> Plancherel’s theorem, this frequency-domain dominance translates directly into time-domain adjointshift and scale-weighted convolution bounds across the filtered profiles of _a_ ( _τ_ ) (Lemmas 3.2–3.3): the adversary cannot make the dual weight _a_ ( _τ_ ) fluctuate sharply across scales without paying a quantifiable energy cost. 

In Section 4, we test the Volterra inequality along the column best-response selector _j∗_ ( _s_ ) _∈_ arg max _j Y_<sup>˜︁</sup> _j_ ( _s_ ) against a gate-conditioned multi-scale weighting controlled by a buffered intermediate scale _AK∗_ ( _v_ ) (at _K∗_ =<sup><u>2</u></sup> 3<sup>_K_+</sup><sup>_L_buf).Linearformsin(</sup><sup>_Xj, Yj_)areboundedpointwiseusingthe</sup> welfare cap _Xj_ + _Yj ≤_<sup><u>7</u></sup> 4<sup>.ExactFundamentalTheoremofCalculusidentitiesthencollapsethe</sup> continuous scale profile into boundary values, while fluctuations about the intermediate scale are absorbed into a variance term _E_ var. Consequently, Proposition 4.1 extracts a single threedimensional point ( _z, c_ 1 _, c_ 2) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]3whereanexplicitpiecewise-rationalfunctional</sup><sup>_H_(</sup><sup>_z, c_1</sup><sup>_, c_2)</sup> satisfies _H_ ( _z, c_ 1 _, c_ 2) _≥−_ 2<sup>_−_14</sup> . 

**Stage 4: Exact rational algebraic certification.** In Section 5, we evaluate the integral term in _H_ in closed form (Lemma 5.1) and partition the compact cube [<sup><u>1</u></sup> 4<sup>_,_4]3intothelow-</sup><sup>_z_</sup> regime _z ∈_ [<sup><u>1</u></sup> 4<sup>_,_1](Lemma5.2)andthehigh-</sup><sup>_z_regime</sup><sup>_z∈_[1</sup><sup>_,_4](Lemmas5.3–5.4).Oneachcell</sup> of a finite exact partition, monotonicity and convexity reduce _H_ to explicit univariate rational quadratics and cubics verified solely by exact integer arithmetic (collected in Appendix A), proving _H_ ( _z, c_ 1 _, c_ 2) _≤−_ 30001<sup>_<−_2</sup><sup>_−_14everywhereon[</sup> 4<sup><u>1</u></sup><sup>_,_4]3.ThiscontradictionprovesTheorem5.5and</sup> forces MaximinKiteNE to halt with an exact 5<sup><u>1</u>-NE.</sup> 

## **2 Linear Programming Primitives, the Algorithm, and the Volterra System** 

### **2.1 Encoding Length, Simplex Rounding, and Zero-Sum Security Values** 

Throughout the paper, we write _x_ + := max _{x,_ 0 _}_ for _x ∈_ R, adopt the convention that empty sums equal 0, and write **1** _E_ for the indicator function of a set _E_ . All measurability statements and integrals on subsets of R<sup>_d_</sup> are taken with respect to Lebesgue measure. For any bimatrix game _G_ ˜︁ = ( ˜︁ _R, C_ ˜︁), we write _M_ 1<sup>_G_˜︁</sup><sup>_, M_</sup> 2<sup>_G_˜︁</sup><sup>_, f_</sup> 1<sup>_G_˜︁</sup><sup>_, f_</sup> 2<sup>_G_˜︁</sup><sup>_, fG_˜︁forthebest-responsepayoffsandregretsdefinedin(1.1).</sup> 

For a rational number _α_ represented as _p/q_ with ( _p, q_ ) _∈_ Z _×_ Z _≥_ 1, we define its canonical binary encoding length by 

size( _α_ ) := 1 + _⌈_ log2( _|p|_ + 1) _⌉_ + _⌈_ log2( _q_ + 1) _⌉,_ 

and extend size( _·_ ) additively to rational vectors, matrices, and tuples over all entries. Since _q ≥_ 1 gives _q_ + 1 _≥_ 2, every entry satisfies size( _p/q_ ) _≥_ 2. Given a rational bimatrix game _G_ = ( _R, C_ ) with _R, C ∈_ ([0 _,_ 1] _∩_ Q)<sup>_m×n_</sup> of total binary encoding length _L_ , reducing every entry to lowest terms via the Euclidean algorithm takes deterministic time poly( _L_ ) and yields canonical encoding length _L_ 0 := size( _R_ ) + size( _C_ ) satisfying 4 max _{m, n} ≤_ 4 _mn ≤ L_ 0 _≤_ poly( _L_ ). 

We begin with two elementary analytical and arithmetic tools: quadratic exponential bounds (used to control Euler discretization error) and exact denominator- _D_ simplex rounding (used to keep the bit lengths of all filter-bank iterates uniformly bounded across iterations). 

5 

**Lemma 2.1** (Exponential Inequalities and Exact Denominator- _D_ Simplex Rounding) **.** 

- _(a) Every real x ≥_ 0 _satisfies_ 0 _≤_ 1 _− e_<sup>_−x_</sup> _≤ x and_ 0 _≤ e_<sup>_−x_</sup> _−_ (1 _− x_ ) _≤_<sup><u>1</u></sup> 2<sup>_x_2</sup><sup>_.Moreover,e−x≤_1</sup><sup>_−_</sup><sup><u>1</u></sup> 2<sup>_x_</sup> _for every x ∈_ [0 _,_ 1] _._ 

- _(b) For any integer d ≥_ 1 _, any w ∈_ ∆ _d ∩_ Q<sup>_d_</sup> _of binary encoding length Bw_ := size( _w_ ) _, and any integer D ≥_ 1 _, there is an explicit deterministic algorithm_ Round _D_ ( _w_ ) _running in time_ poly( _d, Bw,_ log( _D_ + 1)) _that outputs x ∈_ ∆ _d ∩ D_<sup><u>1</u>Z</sup><sup>_d_</sup> _≥_ 0<sup>_satisfying_</sup> 



<!-- Start of picture text -->
d<br>∥x − w∥ 1 := ∑︂ |xi − wi| ≤ D d and size( x )  ≤ d (︁1 + 2 ⌈ log2( D  + 1) ⌉ )︁ .<br>i =1<br><!-- End of picture text -->

_Proof._ (a) For _x ≥_ 0, _e_<sup>_x_</sup> =<sup>∑︁</sup><sup>_∞_</sup> _ℓ_ =0<sup>_xℓ/ℓ_!</sup><sup>_≥_1gives0</sup><sup>_<e−x≤_1.Set</sup><sup>_g_1(</sup><sup>_x_):=</sup><sup>_e−x−_(1</sup><sup>_−x_)and</sup> _g_ 2( _x_ ) :=<sup><u>1</u></sup> 2<sup>_x_2</sup><sup>_−g_1(</sup><sup>_x_)on[0</sup><sup>_, ∞_).Then</sup><sup>_g_1(0) = 0and</sup><sup>_g_</sup> 1<sup>_′_(</sup><sup>_x_) = 1</sup><sup>_−e−x≥_0,so</sup><sup>_g_1(</sup><sup>_x_)</sup><sup>_≥_0forall</sup><sup>_x ≥_0,</sup> proving 1 _− e_<sup>_−x_</sup> _≤ x_ and _e_<sup>_−x_</sup> _−_ (1 _− x_ ) _≥_ 0. Next, _g_ 2(0) = 0 and _g_ 2<sup>_′_(</sup><sup>_x_) =</sup><sup>_x −_(1</sup><sup>_−e−x_) =</sup><sup>_g_1(</sup><sup>_x_)</sup><sup>_≥_0,</sup> so _g_ 2( _x_ ) _≥_ 0 for all _x ≥_ 0, proving _e_<sup>_−x_</sup> _−_ (1 _− x_ ) _≤_ <u>12</u><sup>_x_2.</sup> For _x ∈_ [0 _,_ 1], 1 _−_<sup><u>1</u></sup> 2<sup>_x≥_</sup> <u>12</u><sup>,so</sup> _e_<sup>_−x_</sup> _≤_ 1 _− x_ +<sup><u>1</u></sup> 2<sup>_x_2= 1</sup><sup>_−x_(1</sup><sup>_−_</sup><sup><u>1</u></sup> 2<sup>_x_)</sup><sup>_≤_1</sup><sup>_−_</sup><sup><u>1</u></sup> 2<sup>_x_.</sup> 

(b) Write each entry _wi_ ( _i ∈_ [ _d_ ]) as _pi/si_ with ( _pi, si_ ) _∈_ Z _≥_ 0 _×_ Z _≥_ 1. Using exact integer division of _Dpi_ by _si_ , compute _qi_ := _⌊_ ( _Dpi_ ) _/si⌋∈{_ 0 _, . . . , D}_ and the reduced remainder _fi_ := (( _Dpi_ ) mod _si_ ) _/si ∈_ [0 _,_ 1) _∩_ Q in deterministic time poly( _Bw,_ log( _D_ + 1)). Since<sup>∑︁</sup><sup>_d_</sup> _i_ =1<sup>_Dwi_=</sup><sup>_D_is</sup> an integer and 0 _≤ fi <_ 1 for every _i ∈_ [ _d_ ], the quantity 



<!-- Start of picture text -->
d d<br>r :=  D − ∑︂ qi = ∑︂ fi<br>i =1 i =1<br><!-- End of picture text -->

is an integer in _{_ 0 _, . . . , d−_ 1 _}_ . Using _O_ ( _d_<sup>2</sup> ) exact cross-multiplication comparisons among the fractions _fi_ , select the subset _J ⊆_ [ _d_ ] of size _r_ consisting of the _r_ indices with largest _fi_ (breaking ties toward smaller indices), and set _q_ ˆ _i_ := _qi_ + **1** _J_ ( _i_ ). Whenever _i ∈ J_ , we have _r ≥_ 1, so no coordinate has _qi_ = _D_ (otherwise _wi_ = 1 and _r_ = 0); hence _q_ ˆ _i ∈{_ 0 _, . . . , D}_ and<sup>∑︁</sup><sup>_d_</sup> _i_ =1<sup>_q_ˆ</sup><sup>_i_=</sup><sup>_D_.Reduceeach</sup><sup>_q_ˆ</sup><sup>_i/D_tolowest</sup> terms via the Euclidean algorithm and output _x_ := ( _q_ ˆ1 _/D, . . . ,_ ˆ _qd/D_ ) _∈_ ∆ _d ∩ D_<sup><u>1</u>Z</sup><sup>_d_</sup> _≥_ 0<sup>.Each</sup><sup>_i∈/J_</sup> satisfies _|xi − wi|_ = _fi/D <_ 1 _/D_ , and each _i ∈ J_ satisfies _|xi − wi|_ = (1 _− fi_ ) _/D ≤_ 1 _/D_ , so summing over _i ∈_ [ _d_ ] gives _∥x−w∥_ 1 _≤ d/D_ . Since every reduced fraction _q_ ˆ _i/D_ has numerator and denominator in _{_ 0 _, . . . , D}_ (with denominator at least 1), we obtain size( _x_ ) _≤ d_ (1 + 2 _⌈_ log2( _D_ + 1) _⌉_ ). 

Next, we record the standard exact rational zero-sum linear program used in Step 1 of MaximinKiteNE. It computes both players’ security values ( _vR, vC_ ) together with maximin and minimax strategies, and shows that the minimax profile ( _x_ min _, y_ min) immediately bounds each player’s regret by their own security value. 

**Lemma 2.2** (Exact Rational Zero-Sum Security Values and Minimax Regret) **.** _Given integers m, n ≥_ 1 _and reduced rational payoff matrices R, C ∈_ ([0 _,_ 1] _∩_ Q)<sup>_m×n_</sup> _of canonical encoding length L_ 0 := size( _R_ ) + size( _C_ ) _, one can compute in deterministic time_ poly( _L_ 0) _exact rational values vR, vC ∈_ [0 _,_ 1] _∩_ Q _and strategies x_ mm _, x_ min _∈_ ∆ _m ∩_ Q<sup>_m_</sup> _and y_ mm _, y_ min _∈_ ∆ _n ∩_ Q<sup>_n_</sup> _, all of binary encoding length_ poly( _L_ 0) _, such that_ 



<!-- Start of picture text -->
x ⊤ mm Rej ≥ vR ( ∀j ∈ [ n ]) , e ⊤ i Ry min ≤ vR ( ∀i ∈ [ m ]) , (2.1)<br>e ⊤ i Cy mm ≥ vC ( ∀i ∈ [ m ]) , x ⊤ min Cej ≤ vC ( ∀j ∈ [ n ]) . (2.2)<br><!-- End of picture text -->

_In particular, the minimax profile_ ( _x_ min _, y_ min) _satisfies f_ 1<sup>_G_(</sup><sup>_x_min</sup><sup>_, y_min)</sup><sup>_≤vRand f_</sup> 2<sup>_G_(</sup><sup>_x_min</sup><sup>_, y_min)</sup><sup>_≤vC._</sup> 

6 

_Proof._ Consider the primal-dual linear program pair for the zero-sum matrix game _R_ : 



<!-- Start of picture text -->
m m<br>(P R ) : max v s.t. ∑︂ xi = 1 , xi ≥ 0 ( ∀i ∈ [ m ]) , ∑︂ Rijxi ≥ v ( ∀j ∈ [ n ]) ,<br>i =1 i =1<br>n n<br>(D R ) : min w s.t. ∑︂ yj = 1 , yj ≥ 0 ( ∀j ∈ [ n ]) , ∑︂ Rijyj ≤ w ( ∀i ∈ [ m ]) .<br>j =1 j =1<br><!-- End of picture text -->

Since _R ∈_ [0 _,_ 1]<sup>_m×n_</sup> , ( _e_ 1 _,_ 0) is feasible for (P _R_ ) and ( _e_ 1 _,_ 1) is feasible for (D _R_ ). For every primalfeasible ( _x, v_ ) and dual-feasible ( _y, w_ ), 



<!-- Start of picture text -->
m n n<br>w − v = ∑︂ xi (︂ w − ∑︂ Rijyj )︂ + ∑︂ yj (︂∑︂ m Rijxi − v )︂ ≥ 0 .<br>i =1 j =1 j =1 i =1<br><!-- End of picture text -->

Hence both programs are feasible and bounded, with common optimal value _vR ∈_ [0 _,_ 1] _∩_ Q by strong LP duality [12]. Solving the combined rational optimality system (constraints of (P _R_ ) and (D _R_ ) together with _w ≤ v_ ), which has binary encoding length poly( _L_ 0), via Khachiyan’s algorithm [7, 12] yields exact rational ( _x_ mm _, y_ min _, vR_ ) of encoding length poly( _L_ 0) satisfying (2.1) in deterministic time poly( _L_ 0). Applying the same procedure to _C_<sup>_⊤_</sup> _∈_ ([0 _,_ 1] _∩_ Q)<sup>_n×m_</sup> yields exact rational ( _y_ mm _, x_ min _, vC_ ) of encoding length poly( _L_ 0) satisfying (2.2). Finally, because _R, C ∈_ [0 _,_ 1]<sup>_m×n_</sup> and ( _x_ min _, y_ min) _∈_ ∆ _m ×_ ∆ _n_ , we have _x_<sup>_⊤_</sup> min<sup>_Ry_min</sup><sup>_≥_0and</sup><sup>_x⊤_</sup> min<sup>_Cy_min</sup><sup>_≥_0;combiningthesewiththerightinequalities</sup> of (2.1)–(2.2) gives 



<!-- Start of picture text -->
f 1 G ( x min , y min) = max i∈ [ m ] e i ⊤Ry min − x min ⊤ Ry min ≤ vR<br>and f 2 G ( x min , y min) = max j∈ [ n ] x min ⊤ Cej − x min ⊤ Cy min ≤ vC .<br><!-- End of picture text -->

### **2.2 Exact Rational** _r_ **-Kite Best-Response Mixing and Primal-Dual LP** 

We now establish the core algorithmic oracle driving every iteration of MaximinKiteNE. Part (a) shows that any strategy profile whose regret pair falls inside the _s_ -kite region _Ks_ converts directly into an exact _s_ -NE via unilateral best-response mixing, solving zero linear programs. Part (b) uses a single primal-dual LP to test whether a given row strategy _x_ ¯ can be paired with any column strategy to enter _Kr_ : if not, the dual solution ( _λ_<sup>_∗_</sup> _, u_<sup>_∗_</sup> ) either enters _Kr_ against some pure column _ej_ (yielding an exact _r_ -NE) or certifies both strict primal-dual separation and the pointwise welfare cap _u_<sup>_∗⊤_</sup> ( _R_ + _C_ ) _ej <_ 2 _−_ 1 _−r r_<sup>acrossallcolumns</sup><sup>_j∈_[</sup><sup>_n_].</sup> 

**Lemma 2.3** (Exact Rational _r_ -Kite Best-Response Mixing and Primal-Dual Welfare-Cap LP) **.** _Let m, n ≥_ 1 _be integers, let G_ = ( _R, C_ ) _be a rational bimatrix game with R, C ∈_ ([0 _,_ 1] _∩_ Q)<sup>_m×n_</sup> _of canonical encoding length L_ 0 := size( _R_ ) + size( _C_ ) _, and for any s ∈_ (0 _,_<sup><u>1</u></sup> 2<sup>)</sup><sup>_definethes-kiteregion_</sup> 



<!-- Start of picture text -->
Ks := {︁( r 1 , r 2)  ∈ R 2 ≥ 0 : (1  − s ) r 1 +  sr 2 ≤ s and sr 1 + (1  − s ) r 2 ≤ s }︁ .<br><!-- End of picture text -->

> _(a) There is an explicit deterministic algorithm (solving zero linear programs) that, given G_ = ( _R, C_ ) _, any rational s ∈_ (0 _,_ 2<sup><u>1</u>)</sup><sup>_∩_Q</sup><sup>_,andanyrationalprofile_(</sup><sup>_x, y_)</sup><sup>_∈_(∆</sup><sup>_m ∩_Q</sup><sup>_m_)</sup><sup>_×_(∆</sup><sup>_n ∩_Q</sup><sup>_n_)</sup><sup>_ofencoding_</sup> _length B_ := size( _x_ )+ size( _y_ ) _with_ ( _f_ 1( _x, y_ ) _, f_ 2( _x, y_ )) _∈Ks, runs in time_ poly( _L_ 0 _, B,_ size( _s_ )) _and outputs_ ( _x_<sup>out</sup> _, y_<sup>out</sup> ) _∈_ (∆ _m ∩_ Q<sup>_m_</sup> ) _×_ (∆ _n ∩_ Q<sup>_n_</sup> ) _of encoding length_ poly( _L_ 0 _, B,_ size( _s_ )) _satisfying f_ ( _x_<sup>out</sup> _, y_<sup>out</sup> ) _≤ s._ 

> _(b) There is an explicit deterministic algorithm (solving one feasible, bounded rational primal-dual linear program pair) that, given G_ = ( _R, C_ ) _, any rational r ∈_ (0 _,_<sup><u>1</u></sup> 2<sup>)</sup><sup>_∩_Q</sup><sup>_,andanyx_¯</sup><sup>_∈_∆</sup><sup>_m ∩_Q</sup><sup>_m_</sup> _of encoding length B_ := size( _x_ ¯) _, runs in time_ poly( _L_ 0 _, B,_ size( _r_ )) _and produces one of two outcomes:_ 

7 

- _(1) It outputs_ ( _x_<sup>out</sup> _, y_<sup>out</sup> ) _∈_ (∆ _m ∩_ Q<sup>_m_</sup> ) _×_ (∆ _n ∩_ Q<sup>_n_</sup> ) _of encoding length_ poly( _L_ 0 _, B,_ size( _r_ )) _satisfying f_ ( _x_<sup>out</sup> _, y_<sup>out</sup> ) _≤ r._ 

- _(2) It certifies that_ ( _f_ 1( _x, y_ ¯ ) _, f_ 2( _x, y_ ¯ )) _∈K/ r for all y ∈_ ∆ _n, and outputs_ ( _λ_<sup>_∗_</sup> _, u_<sup>_∗_</sup> ) _∈_ ([ _r,_ 1 _− r_ ] _∩_ Q) _×_ (∆ _m ∩_ Q<sup>_m_</sup> ) _of encoding length_ poly( _L_ 0 _, B,_ size( _r_ )) _such that for every j ∈_ [ _n_ ] _,_ 



<!-- Start of picture text -->
(1  − λ ∗ )( u ∗ − x ¯) ⊤ Rej +  λ ∗ (︁ M 2(¯ x )  − x ¯ ⊤ Cej )︁ > r,<br>(︁ f 1( u ∗ , ej ) , f 2( u ∗ , ej ))︁ ∈K/ r,<br>u ∗⊤ Rej +  u ∗⊤ Cej <  2  − r<br>1  − r .<br><!-- End of picture text -->

_Proof._ We first record elementary encoding-length bounds for reduced rational arithmetic. Since every entry of ( _R, C_ ) has encoding length at least 2, we have 1 _≤ m, n ≤ mn <_ 4 _mn ≤ L_ 0. Reducing any rational _p/q_ (( _p, q_ ) _∈_ Z _×_ Z _≥_ 1) by _g_ := gcd( _|p|, q_ ) via the Euclidean algorithm takes time poly(size( _p/q_ )) and does not increase size( _·_ ). For reduced rationals _α_ = _u_ 1 _/v_ 1 and _β_ = _u_ 2 _/v_ 2, let _sℓ_ := _⌈_ log2( _|uℓ|_ + 1) _⌉≥_ 0 and _tℓ_ := _⌈_ log2( _vℓ_ + 1) _⌉≥_ 1, so size( _α_ ) = 1 + _s_ 1 + _t_ 1 and size( _β_ ) = 1 + _s_ 2 + _t_ 2. The reduced form _A/V_ of _α ± β_ = ( _u_ 1 _v_ 2 _± u_ 2 _v_ 1) _/_ ( _v_ 1 _v_ 2) satisfies 



<!-- Start of picture text -->
|A|  + 1  ≤|u 1 |v 2 +  |u 2 |v 1 + 1  ≤ 2( |u 1 |  + 1)( v 2 + 1)( |u 2 |  + 1)( v 1 + 1)  ≤ 2 1+ s 1+ s 2+ t 1+ t 2<br><!-- End of picture text -->

and _V_ + 1 _≤ v_ 1 _v_ 2 + 1 _≤_ ( _v_ 1 + 1)( _v_ 2 + 1) _≤_ 2<sup>_t_1+</sup><sup>_t_2</sup> , giving size( _α ± β_ ) _≤_ 2(size( _α_ ) + size( _β_ )). Similarly, size( _αβ_ ) _<_ size( _α_ ) + size( _β_ ), and when _β̸_ = 0 (so _|u_ 2 _| ≥_ 1), size( _α/β_ ) _<_ size( _α_ ) + size( _β_ ). Moreover, if an integer _Q ≥_ 1 satisfies log2 _Q ≤ κ_ and _γ ∈_ [ _−_ 1 _,_ 1] _∩ Q_<sup>_−_1</sup> Z, then its reduced form _A/V_ satisfies _|A| ≤ V ≤ Q_ ; writing _k_ := _⌈_ log2( _Q_ + 1) _⌉≥_ 1, we have _Q_ + 1 _>_ 2<sup>_k−_1</sup> , hence _Q ≥_ 2<sup>_k−_1</sup> as integers, _κ ≥_ log2 _Q ≥ k −_ 1, and size( _γ_ ) _≤_ 1 + 2 _k ≤_ 2 _κ_ + 3. 

**Proof of (a).** First reduce all entries of _R, C, x, y, s_ to lowest terms in deterministic time poly( _L_ 0 _, B,_ size( _s_ )). Let _QR, QC, Qx, Qy ≥_ 1 be the products of the reduced denominators of _R, C, x, y_ , respectively; since log2 _q < ⌈_ log2( _q_ + 1) _⌉≤_ size( _p/q_ ), we have log2( _QRQC_ ) _≤ L_ 0 and log2( _QxQy_ ) _≤ B_ . Compute the exact reduced rationals 



<!-- Start of picture text -->
ai :=  e ⊤ i Ry ( i ∈ [ m ]) , bj :=  x ⊤ Cej ( j ∈ [ n ]) ,<br>m n<br>uR :=  x ⊤ Ry = ∑︂ xiai, uC :=  x ⊤ Cy = ∑︂ yjbj,<br>i =1 j =1<br><!-- End of picture text -->

reducing each partial sum to lowest terms after every addition. Every partial sum lies in [0 _,_ 1] and is an integer multiple of ( _QRQxQy_ )<sup>_−_1</sup> or ( _QCQxQy_ )<sup>_−_1</sup> , so every intermediate value has encoding length _O_ ( _L_ 0 + _B_ ) and all sums take time poly( _L_ 0 _, B_ ). Using exact cross-multiplication comparisons, find _i_<sup>_∗_</sup> := min arg max _i∈_ [ _m_ ] _ai_ and _j_<sup>_∗_</sup> := min arg max _j∈_ [ _n_ ] _bj_ , and set _r_ 1 := _ai_<sup>_∗_</sup> _− uR_ = _f_ 1( _x, y_ ) _∈_ [0 _,_ 1] _∩_ Q and _r_ 2 := _bj_<sup>_∗_</sup> _− uC_ = _f_ 2( _x, y_ ) _∈_ [0 _,_ 1] _∩_ Q, each of encoding length _O_ ( _L_ 0 + _B_ ). 

By hypothesis, ( _r_ 1 _, r_ 2) _∈Ks_ , so (1 _− s_ ) _r_ 1 + _sr_ 2 _≤ s_ and _sr_ 1 + (1 _− s_ ) _r_ 2 _≤ s_ . We branch into three exhaustive cases via exact rational comparisons: 

-  _Case 1 (r_ 1 _≤ s and r_ 2 _≤ s)._ Output ( _x_<sup>out</sup> _, y_<sup>out</sup> ) := ( _x, y_ ), which has encoding length at most _B_ and satisfies _f_ ( _x, y_ ) = max _{r_ 1 _, r_ 2 _} ≤ s_ . 

-  _Case 2 (r_ 1 _> s)._ Since 0 _< s < r_ 1 _≤_ 1, the reduced rationals 1 _−θ_ := _s/r_ 1 and _θ_ := ( _r_ 1 _−s_ ) _/r_ 1 lie in (0 _,_ 1) with encoding length _O_ ( _L_ 0 + _B_ + size( _s_ )). Compute _x_<sup>out</sup> := (1 _− θ_ ) _x_ + _θei_<sup>_∗_</sup> _∈_ ∆ _m ∩_ Q<sup>_m_</sup> (reduced coordinatewise, of encoding length poly( _L_ 0 _, B,_ size( _s_ ))) and set _y_<sup>out</sup> := _y_ . Because _e_<sup>_⊤_</sup> _i_<sup>_∗Ry_=</sup><sup>_M_1(</sup><sup>_y_),</sup> 

_f_ 1( _x_<sup>out</sup> _, y_ ) = _M_ 1( _y_ ) _−_ (1 _− θ_ ) _x_<sup>_⊤_</sup> _Ry − θM_ 1( _y_ ) = (1 _− θ_ ) _r_ 1 = _s._ 

8 

For every _j ∈_ [ _n_ ], ( _x_<sup>out</sup> )<sup>_⊤_</sup> _Cej ≤_ (1 _−θ_ ) _M_ 2( _x_ )+ _θM_ 2( _ei_<sup>_∗_</sup> ), so _M_ 2( _x_<sup>out</sup> ) _≤_ (1 _−θ_ ) _M_ 2( _x_ )+ _θM_ 2( _ei_<sup>_∗_</sup> ). Since _C ∈_ [0 _,_ 1]<sup>_m×n_</sup> and _y ∈_ ∆ _n_ give _f_ 2( _ei_<sup>_∗_</sup> _, y_ ) = _M_ 2( _ei_<sup>_∗_</sup> ) _− e_<sup>_⊤_</sup> _i_<sup>_∗Cy≤_1,weobtain</sup> 



<!-- Start of picture text -->
f 2( x out , y )  ≤ (1  − θ ) f 2( x, y ) +  θf 2( ei ∗ , y )  ≤ (1  − θ ) r 2 +  θ = sr 2 +  r 1  − s ≤ s,<br>r 1<br><!-- End of picture text -->

where the final inequality rearranges (1 _− s_ ) _r_ 1 + _sr_ 2 _≤ s_ . Thus _f_ ( _x_<sup>out</sup> _, y_<sup>out</sup> ) _≤ s_ . 

-  _Case 3 (r_ 1 _≤ s and r_ 2 _> s)._ Symmetrically, set 1 _− ϕ_ := _s/r_ 2 _∈_ (0 _,_ 1) _∩_ Q, _ϕ_ := ( _r_ 2 _− s_ ) _/r_ 2, _x_<sup>out</sup> := _x_ , and _y_<sup>out</sup> := (1 _− ϕ_ ) _y_ + _ϕej_<sup>_∗_</sup> _∈_ ∆ _n ∩_ Q<sup>_n_</sup> (reduced coordinatewise). Then _f_ 2( _x, y_<sup>out</sup> ) = (1 _− ϕ_ ) _r_ 2 = _s_ , while _M_ 1( _y_<sup>out</sup> ) _≤_ (1 _− ϕ_ ) _M_ 1( _y_ ) + _ϕM_ 1( _ej_<sup>_∗_</sup> ) and _f_ 1( _x, ej_<sup>_∗_</sup> ) _≤_ 1 give 



<!-- Start of picture text -->
f 1( x, y out )  ≤ (1  − ϕ ) r 1 +  ϕ  = sr 1 +  r 2  − s ≤ s,<br>r 2<br><!-- End of picture text -->



<!-- Start of picture text -->
by sr 1 + (1  − s ) r 2 ≤ s . Thus f ( x out , y out )  ≤ s .<br><!-- End of picture text -->

Zero linear programs are solved in part (a). 

**Proof of (b).** Reduce all entries of _R, C,_ ¯ _x, r_ to lowest terms; this takes deterministic time poly( _L_ 0 _, B,_ size( _r_ )). As in part (a), compute the exact reduced rationals _x_ ¯<sup>_⊤_</sup> _Cej_ , _M_ 2( _x_ ¯) = max _j∈_ [ _n_ ] ¯ _x_<sup>_⊤_</sup> _Cej_ , _dj_ := _M_ 2( _x_ ¯) _− x_ ¯<sup>_⊤_</sup> _Cej ∈_ [0 _,_ 1] _∩_ Q ( _j ∈_ [ _n_ ]), and _rij_ := _Rij − x_ ¯<sup>_⊤_</sup> _Rej ∈_ [ _−_ 1 _,_ 1] _∩_ Q ( _i ∈_ [ _m_ ], _j ∈_ [ _n_ ]), each of encoding length _O_ ( _L_ 0 + _B_ ), in time poly( _L_ 0 _, B_ ). Form the rational primal LP (P) in variables ( _y, ξ, t_ ) _∈_ R<sup>_n_</sup> _×_ R _×_ R, 



<!-- Start of picture text -->
n n<br>min t s.t. ∑︂ yj = 1 , yj ≥ 0 ( ∀j ∈ [ n ]) , ξ − ∑︂ rijyj ≥ 0 ( ∀i ∈ [ m ]) ,<br>j =1 j =1<br>n n<br>t − (1  − r ) ξ − r ∑︂ djyj ≥ 0 , t − rξ − (1  − r ) ∑︂ djyj ≥ 0 ,<br>j =1 j =1<br><!-- End of picture text -->

and its rational dual LP (D) in variables ( _s, p, θ_ 1 _, θ_ 2) _∈_ R _×_ R<sup>_m_</sup> _×_ R _×_ R, 



<!-- Start of picture text -->
max s s.t. pi ≥ 0 ( ∀i ∈ [ m ]) , θ 1 , θ 2 ≥ 0 , θ 1 +  θ 2 = 1 ,<br>m m<br>∑︂ pi = (1  − r ) θ 1 +  rθ 2 , ∑︂ pirij + (︁ rθ 1 + (1  − r ) θ 2)︁ dj ≥ s ( ∀j ∈ [ n ]) .<br>i =1 i =1<br><!-- End of picture text -->

Both (P) and (D) have binary encoding length poly( _L_ 0 _, B,_ size( _r_ )). For any primal-feasible ( _y, ξ, t_ ) and dual-feasible ( _s, p, θ_ 1 _, θ_ 2), expanding and applying _θ_ 1 + _θ_ 2 = 1,<sup>∑︁</sup><sup>_m_</sup> _i_ =1<sup>_pi_= (1</sup><sup>_−r_)</sup><sup>_θ_1 +</sup><sup>_rθ_2,and</sup> ∑︁ _nj_ =1<sup>_yj_= 1givestheexactweak-dualityidentity</sup> 



<!-- Start of picture text -->
m n n<br>t − s  = ∑︂ pi (︂ ξ − ∑︂ rijyj )︂ +  θ 1(︂ t − (1  − r ) ξ − r ∑︂ djyj )︂<br>i =1 j =1 j =1<br>n n<br>+  θ 2(︂ t − rξ − (1  − r ) ∑︂ djyj )︂ + ∑︂ yj (︂∑︂ m pirij + (︁ rθ 1 + (1  − r ) θ 2)︁ dj − s )︂ ≥ 0 .<br>j =1 j =1 i =1<br><!-- End of picture text -->

Primal (P) is feasible at _y_ = _e_ 1, _ξ_ = max _i∈_ [ _m_ ] _ri_ 1 _≤_ 1, and _t_ = max _{_ (1 _−r_ ) _ξ_ + _rd_ 1 _, rξ_ +(1 _−r_ ) _d_ 1 _} ≤_ 1. Dual (D) is feasible at _s_ = 0, _θ_ 1 = 1, _θ_ 2 = 0, and _p_ = (1 _− r_ ) _x_ ¯ _≥_ 0, since<sup>∑︁</sup><sup>_m_</sup> _i_ =1<sup>_pi_=1</sup><sup>_−r_and</sup> ∑︁ _mi_ =1<sup>_pirij_+</sup><sup>_rdj_=(1</sup><sup>_−r_)(</sup><sup>_x_¯</sup><sup>_⊤Rej−x_¯</sup><sup>_⊤Rej_) +</sup><sup>_rdj_=</sup><sup>_rdj≥_0forevery</sup><sup>_j∈_[</sup><sup>_n_].ByLPstrong</sup> duality [12], (P) and (D) share a common optimal value in [0 _,_ 1]. Solving the combined rational 

9 

primal-dual optimality system (adding _t ≤ s_ ) via Khachiyan’s algorithm [7, 12] takes deterministic time poly( _L_ 0 _, B,_ size( _r_ )) and returns exact rational optimal solutions ( _y_<sup>_∗_</sup> _, ξ_<sup>_∗_</sup> _, t_<sup>_∗_</sup> ) and ( _s_<sup>_∗_</sup> _, p_<sup>_∗_</sup> _, θ_ 1<sup>_∗, θ_</sup> 2<sup>_∗_)</sup> with _t_<sup>_∗_</sup> = _s_<sup>_∗_</sup> _∈_ [0 _,_ 1] _∩_ Q, each of encoding length poly( _L_ 0 _, B,_ size( _r_ )). 

_Branch 1 (t_<sup>_∗_</sup> _≤ r)._ Since _y_<sup>_∗_</sup> _∈_ ∆ _n ∩_ Q<sup>_n_</sup> , we have 0 _≤ f_ 1( _x, y_ ¯<sup>_∗_</sup> ) = max _i∈_ [ _m_ ] ∑︁ _nj_ =1<sup>_rijy_</sup> _j_<sup>_∗≤ξ∗_and</sup> 0 _≤ f_ 2( _x, y_ ¯<sup>_∗_</sup> ) =<sup>∑︁</sup><sup>_n_</sup> _j_ =1<sup>_djy_</sup> _j_<sup>_∗_.Since</sup><sup>_r,_1</sup><sup>_−r>_0,primalfeasibilitygives(1</sup><sup>_−r_)</sup><sup>_f_1(</sup><sup>_x, y_¯</sup><sup>_∗_) +</sup><sup>_rf_2(</sup><sup>_x, y_¯</sup><sup>_∗_)</sup><sup>_≤_</sup> _t_<sup>_∗_</sup> _≤ r_ and _rf_ 1( _x, y_ ¯<sup>_∗_</sup> ) + (1 _− r_ ) _f_ 2( _x, y_ ¯<sup>_∗_</sup> ) _≤ t_<sup>_∗_</sup> _≤ r_ , so ( _f_ 1( _x, y_ ¯<sup>_∗_</sup> ) _, f_ 2( _x, y_ ¯<sup>_∗_</sup> )) _∈Kr_ . Calling part (a) on ( _G, r,_ (¯ _x, y_<sup>_∗_</sup> )) produces outcome (1) in time poly( _L_ 0 _, B,_ size( _r_ )). 

_Branch 2 (s_<sup>_∗_</sup> = _t_<sup>_∗_</sup> _> r)._ Any _y ∈_ ∆ _n_ extends to a primal-feasible triple ( _y, ξ, t_ ) with _ξ_ = _f_ 1( _x, y_ ¯ ) and _t_ = max _{_ (1 _− r_ ) _f_ 1( _x, y_ ¯ )+ _rf_ 2( _x, y_ ¯ ) _, rf_ 1( _x, y_ ¯ )+(1 _− r_ ) _f_ 2( _x, y_ ¯ ) _}_ , so weak duality gives _t ≥ s_<sup>_∗_</sup> _> r_ , certifying ( _f_ 1(¯ _x, y_ ) _, f_ 2(¯ _x, y_ )) _∈K/ r_ for all _y ∈_ ∆ _n_ . 

Set _λ_<sup>_∗_</sup> := _rθ_ 1<sup>_∗_+ (1</sup><sup>_−r_)</sup><sup>_θ_</sup> 2<sup>_∗∈_Q(reduced).Because</sup><sup>_θ_</sup> 1<sup>_∗, θ_</sup> 2<sup>_∗≥_0,</sup><sup>_θ_</sup> 1<sup>_∗_+</sup><sup>_θ_</sup> 2<sup>_∗_= 1,and0</sup><sup>_< r<_</sup><sup><u>1</u></sup> 2<sup>_<_1</sup><sup>_−r_,</sup> both _λ_<sup>_∗_</sup> and 1 _− λ_<sup>_∗_</sup> = (1 _− r_ ) _θ_ 1<sup>_∗_+</sup><sup>_rθ_</sup> 2<sup>_∗_= ∑︁</sup><sup>_m_</sup> _i_ =1<sup>_p_</sup> _i_<sup>_∗_liein[</sup><sup>_r,_1</sup><sup>_−r_]</sup><sup>_∩_Q;inparticular1</sup><sup>_−λ∗≥r>_0.</sup> Compute _u_<sup>_∗_</sup> := 1 _−_ <u>1</u> _λ_<sup>_<u>∗</u>p∗∈_∆</sup><sup>_m∩_Q</sup><sup>_m_(reducedcoordinatewise),so(</sup><sup>_λ∗, u∗_)hasencodinglength</sup> poly( _L_ 0 _, B,_ size( _r_ )). Since (1 _− λ_<sup>_∗_</sup> ) _u_<sup>_∗_</sup> = _p_<sup>_∗_</sup> and<sup>∑︁</sup><sup>_m_</sup> _i_ =1<sup>_u_</sup> _i_<sup>_∗_= 1,dualfeasibilitygives,forevery</sup><sup>_j∈_[</sup><sup>_n_],</sup> 



<!-- Start of picture text -->
m<br>=<br>(1  − λ ∗ )( u ∗ − x ¯) ⊤ Rej +  λ ∗ (︁ M 2(¯ x )  − x ¯ ⊤ Cej )︁ ∑︂ p ∗ i rij +  λ∗dj ≥ s∗ > r.<br>i =1<br><!-- End of picture text -->

Next, for _j_ = 1 _, . . . , n_ in order, compute the exact reduced rationals _f_ 1( _u_<sup>_∗_</sup> _, ej_ ) = _M_ 1( _ej_ ) _− u_<sup>_∗⊤_</sup> _Rej_ and _f_ 2( _u_<sup>_∗_</sup> _, ej_ ) = _M_ 2( _u_<sup>_∗_</sup> ) _− u_<sup>_∗⊤_</sup> _Cej_ of encoding length _O_ ( _L_ 0 + size( _u_<sup>_∗_</sup> )) in deterministic time poly( _L_ 0 _,_ size( _u_<sup>_∗_</sup> )), and test membership in _Kr_ . If ( _f_ 1( _u_<sup>_∗_</sup> _, ej_ ) _, f_ 2( _u_<sup>_∗_</sup> _, ej_ )) _∈Kr_ for some _j ∈_ [ _n_ ], let _j_ 0 be the smallest such index and invoke part (a) on ( _G, r,_ ( _u_<sup>_∗_</sup> _, ej_ 0)) to return outcome (1) in time poly( _L_ 0 _, B,_ size( _r_ )). 

Otherwise, ( _f_ 1( _u_<sup>_∗_</sup> _, ej_ ) _, f_ 2( _u_<sup>_∗_</sup> _, ej_ )) _∈K/ r_ for every _j ∈_ [ _n_ ]. Fix _j ∈_ [ _n_ ] and write _Xj_ := _u_<sup>_∗⊤_</sup> _Rej ∈_ [0 _,_ 1] and _Yj_ := _u_<sup>_∗⊤_</sup> _Cej ∈_ [0 _,_ 1]. Since 0 _≤ f_ 1( _u_<sup>_∗_</sup> _, ej_ ) _≤_ 1 _− Xj_ , 0 _≤ f_ 2( _u_<sup>_∗_</sup> _, ej_ ) _≤_ 1 _− Yj_ , and _r,_ 1 _− r >_ 0, escaping _Kr_ forces 



<!-- Start of picture text -->
max{︁(1  − r )(1  − Xj ) +  r (1  − Yj ) , r (1  − Xj ) + (1  − r )(1  − Yj )}︁ > r.<br><!-- End of picture text -->

Note that 0 _< r <_<sup><u>1</u></sup> 2<sup>implies0</sup><sup>_<_</sup> 1 _−r r_<sup>_<_1,so1</sup><sup>_−_</sup> 1 _−r r_<sup>_>_0.If(1</sup><sup>_−r_)(1</sup><sup>_−Xj_) +</sup><sup>_r_(1</sup><sup>_−Yj_)</sup><sup>_>r_,</sup> rearranging and dividing by 1 _− r >_ 0 gives _Xj_ + 1 _−r r_<sup>_Yj<_1;adding(1</sup><sup>_−_</sup> 1 _−r r_<sup>)</sup><sup>_Yj≤_1</sup><sup>_−_</sup> 1 _−r r_<sup>(since</sup> _Yj ≤_ 1) yields _Xj_ + _Yj <_ 2 _−_ 1 _−r r_<sup>.Inthesymmetricsecondcase,</sup> 1 _−r r_<sup>_Xj_+</sup><sup>_Yj<_1and</sup><sup>_Xj≤_1</sup> again yield _Xj_ + _Yj <_ 2 _−_ 1 _−r r_<sup>.Outputting(</sup><sup>_λ∗, u∗_)establishesoutcome(2)indeterministictime</sup> poly( _L_ 0 _, B,_ size( _r_ )), having solved only the single primal-dual pair (P)–(D). 

### **2.3 The Algorithm** MaximinKiteNE 

Fix the explicit universal rational parameters 



<!-- Start of picture text -->
γ 1 := 1 ρ 1 := 64 , K 1 := 3  ·  2 56 , M hor := 30 ,<br>4 ,<br>S 1 := 2 M hor ·  64 K 1 − 1 , ε 0 , 1 := 2 − 24 , T 1 := + 1 = 40  ·  2 54 ·  64 K 1 − 1 + 1 , h 1 := S 1 ,<br>⌈︂ 40 ε 0 S, 11 ⌉︂ T 1<br><!-- End of picture text -->

so _h_ 1 _∈_ (0 _,_<sup>_ε_</sup> 40<sup>0</sup><sup>_<u>,</u>_1)</sup><sup>_∩_Q.Foreach</sup><sup>_k∈_[</sup><sup>_K_1]andanyrowdimension</sup><sup>_m_˜</sup><sup>_≥_1,set</sup> 



<!-- Start of picture text -->
αk := 64 − ( k− 1) ∈ (0 ,  1]  ∩ Q , D 1( ˜ m ) := ∈ Z ≥ 1 .<br>⌈︂ 100 ˜ mT 1 ⌉︂<br>ε 0 , 1<br><!-- End of picture text -->

The complete deterministic algorithm MaximinKiteNE is specified below. 

10 

#### **Algorithm** MaximinKiteNE( _R, C_ ) 

**Input:** Rational payoff matrices _R, C ∈_ ([0 _,_ 1] _∩_ Q)<sup>_m×n_</sup> of total binary encoding length _L_ . **Output:** Rational strategy profile ( _x_<sup>out</sup> _, y_<sup>out</sup> ) _∈_ (∆ _m ∩_ Q<sup>_m_</sup> ) _×_ (∆ _n ∩_ Q<sup>_n_</sup> ) with _f_<sup>_G_</sup> ( _x_<sup>out</sup> _, y_<sup>out</sup> ) _≤_ 5<sup><u>1</u>.</sup> 

- **Step 1. Zero-sum security screen.** Reduce all entries of ( _R, C_ ) to lowest terms (canonical encoding length _L_ 0). Invoke Lemma 2.2 on ( _R, C_ ) to compute exact rational ( _x_ mm _, y_ min _, vR_ ) and ( _y_ mm _, x_ min _, vC_ ). If max _{vR, vC} ≤_<sup><u>1</u></sup> 5<sup>,</sup><sup>**return**(</sup><sup>_x_min</sup><sup>_, y_min)andhalt.</sup> 

#### **Step 2. Player-role normalization.** 

   -  If _vR ≥ vC_ : set ( ˜ _m,_ ˜ _n_ ) := ( _m, n_ ), _G_<sup>˜︁</sup> = ( _R,_<sup>˜︁</sup> _C_<sup>˜︁</sup> ) := ( _R, C_ ), _v_ ˜ _R_ := _vR_ , _x_ ˜mm := _x_ mm, and swapped := false. 

   -  If _vC > vR_ : set ( ˜ _m,_ ˜ _n_ ) := ( _n, m_ ), _G_<sup>˜︁</sup> = ( _R,_<sup>˜︁</sup> _C_<sup>˜︁</sup> ) := ( _C_<sup>_⊤_</sup> _, R_<sup>_⊤_</sup> ), _v_ ˜ _R_ := _vC_ , _x_ ˜mm := _y_ mm, and swapped := true. 

- **Step 3. Anchored multi-scale**<sup><u>1</u></sup> 5<sup>**-kitefilter-bankloop.**Initialize</sup><sup>_x_</sup> _k_<sup>(0)</sup> := _e_ 1 _∈_ ∆ _m_ ˜ _∩_ Q<sup>_m_˜</sup> for every _k ∈_ [ _K_ 1]. **For** _t_ = 0 _,_ 1 _, . . . , T_ 1 _−_ 1: 

   - (i) Compute the bank average and<sup><u>1</u></sup> 4<sup>-anchoredquery(reducedcoordinatewise):</sup> 



<!-- Start of picture text -->
K 1<br>x ¯ ( t ) := K 1 1 ∑︂ x ( k t ) , x ˜ ( t ) := 4 1 x ˜mm + 3 4 x ¯( t ) ∈ ∆ m ˜  ∩ Q m  ˜ .<br>k =1<br><!-- End of picture text -->



<!-- Start of picture text -->
(ii) Invoke Lemma 2.3(b) on G ˜︁  = ( R, ˜︁ C ˜︁ ) at r = 1 5 and x ˜( t ). If outcome (1) outputs ( x ˜out ,  ˜ y out),<br>return (˜ y out ,  ˜ x out ) if swapped is true, or (˜ x out ,  ˜ y out ) otherwise, and halt.<br>(iii) Otherwise outcome (2) returns ( λ ( t ) , u ( t ) )  ∈ ([ 1 5 , 4 5 ]  ∩ Q)  ×  (∆ m ˜  ∩ Q m  ˜ ). For each k ∈ [ K 1],<br>update and round via Lemma 2.1(b):<br>wk ( t +1) := (1  − αkh 1) x ( k t ) +  αkh 1 u ( t ) , x ( k t +1) := Round D 1( ˜ m )(︁ wk ( t +1) )︁ .<br><!-- End of picture text -->

### **2.4 Continuous-Time Volterra System and Proof of the Main Theorem** 

To prove that Step 3 of MaximinKiteNE must halt before _t_ = _T_ 1, we abstract the continuous-time limit of a hypothetical non-halting run into a clean integral inequality system. Observe that only two properties of the dual witnesses enter this system: the pointwise welfare cap _Xj_ + _Yj ≤_<sup><u>7</u></sup> 4<sup>from</sup> Lemma 2.3(b), and the<sup><u>1</u></sup> 4<sup>-anchoreddualseparationinequalitywithdiscretizationslack</sup><sup>_ε_0.</sup> 

**Definition 2.4** (Anchored<sup><u>1</u></sup> 5<sup>-KiteVolterraSystem</sup><sup>_V_1</sup><sup>_/_5(</sup><sup>_K, M_hor</sup><sup>_, ε_0;</sup><sup>_vR_))</sup><sup>**.**Let</sup><sup>_K≥_2and</sup><sup>_M_hor</sup><sup>_≥_1</sup> be integers, and let _ε_ 0 _∈_ (0 _,_ 1] and _vR ∈_ [<sup><u>1</u></sup> 5<sup>_,_1]berealnumbers.Withanchoringweight</sup><sup>_γ_:=</sup> 4<sup><u>1</u>and</sup> geometric base _ρ_ := 64, define the decay rates _αk_ := 64<sup>_−_(</sup><sup>_k−_1)</sup> ( _k ∈_ [ _K_ ]), the exponential kernels 



<!-- Start of picture text -->
K K<br>kk ( u ) :=  αke −αku , k 0( u ) := K 1 ∑︂ kk ( u ) , e 0( u ) := K 1 ∑︂ e −αku ( u ≥ 0) ,<br>k =1 k =1<br><!-- End of picture text -->

and the horizon _S_ := 2<sup>_M_hor</sup> _·_ 64<sup>_K−_1</sup> . A _solution_ to _V_ 1 _/_ 5( _K, M_ hor _, ε_ 0; _vR_ ) consists of an integer _n ≥_ 1, real constants _rj ∈_ [ _vR,_ 1] and _cj, pj,_ 0 _, qj,_ 0 _∈_ [0 _,_ 1] ( _j ∈_ [ _n_ ]), and Lebesgue measurable functions 

11 



<!-- Start of picture text -->
a  : [0 , S ]  → [ 4 1 ,  4] and Xj, Yj : [0 , S ]  → [0 ,  1] ( j ∈ [ n ]) such that, defining for τ ∈ [0 , S ] and j ∈ [ n ]<br>X ¯ j ( τ ) :=  e 0( τ ) pj, 0 + k 0( τ − v ) Xj ( v )  dv, Y ¯ j ( τ ) :=  e 0( τ ) qj, 0 + k 0( τ − v ) Yj ( v )  dv,<br>∫︂0 τ ∫︂0 τ<br>X ˜︁ j ( τ ) := 1 4 rj + 3 4 X ¯ j ( τ ) , Y ˜︁ j ( τ ) := 4 1 cj + 3 4 Y ¯ j ( τ ) ,<br><!-- End of picture text -->

and _M_ 2( _τ_ ) := max _i∈_ [ _n_ ] _Y_<sup>˜︁</sup> _i_ ( _τ_ ), every _τ ∈_ [0 _, S_ ] and every _j ∈_ [ _n_ ] satisfy: 

(1) _Xj_ ( _τ_ ) + _Yj_ ( _τ_ ) _≤_ 4<sup><u>7</u>;</sup> 



<!-- Start of picture text -->
(2) Xj ( τ )  − X ˜︁ j ( τ ) +  a ( τ )(︁ M 2( τ )  − Y ˜︁ j ( τ ))︁ ≥ 1 5 (︁1 +  a ( τ ))︁ − ε 0.<br><!-- End of picture text -->

Sections 3–5 establish Theorem 5.5, proving unconditionally that _V_ 1 _/_ 5( _K_ 1 _, M_ hor _, ε_ 0 _,_ 1; _vR_ ) admits no solution for any _vR ∈_ [<sup><u>1</u></sup> 5<sup>_,_1].WenowcompletetheproofofTheorem1.1andCorollary1.2</sup> conditional on Theorem 5.5. 

_Proof of Theorem 1.1 and Corollary 1.2 (conditional on Theorem 5.5)._ We verify soundness upon halting, deterministic polynomial runtime and output size, and unconditional halting of MaximinKiteNE. 

**Correctness upon halting.** If Step 1 halts, Lemma 2.2 ensures that ( _x_ min _, y_ min) _∈_ (∆ _m ∩_ Q<sup>_m_</sup> ) _×_ (∆ _n ∩_ Q<sup>_n_</sup> ) has encoding length poly( _L_ 0) = poly( _L_ ) and satisfies _f_ 1<sup>_G_(</sup><sup>_x_min</sup><sup>_, y_min)</sup><sup>_≤vR≤_</sup><sup><u>1</u></sup> 5<sup>and</sup> _f_ 2<sup>_G_(</sup><sup>_x_min</sup><sup>_, y_min)</sup><sup>_≤vC≤_</sup><sup><u>1</u></sup> 5<sup>,so</sup><sup>_fG_(</sup><sup>_x_min</sup><sup>_, y_min)</sup><sup>_≤_</sup> 5<sup><u>1</u>.</sup> Suppose Step 1 does not halt, so max _{vR, vC} >_<sup><u>1</u></sup> 5<sup>.AfterStep2,thematrices</sup><sup>_R,_˜︁</sup><sup>_C_˜︁liein</sup> ([0 _,_ 1] _∩_ Q)<sup>_m_˜</sup><sup>_×n_˜</sup> with canonical encoding length _L_ 0, _v_ ˜ _R_ = max _{vR, vC} ∈_ (<sup><u>1</u></sup> 5<sup>_,_1],and</sup><sup>_x_˜mm</sup><sup>_∈_∆</sup><sup>_m_˜</sup><sup>_∩_Q</sup><sup>_m_˜</sup> satisfies ˜ _x_<sup>_⊤_</sup> mm<sup>_Re_˜︁</sup><sup>_j≥v_˜</sup><sup>_R_for all</sup><sup>_j∈_[</sup><sup>_n_˜] (by (2.1) if</sup><sup>_vR≥vC_, and by (2.2) via</sup><sup>_y_</sup> mm<sup>_⊤C⊤ej_=</sup><sup>_e⊤_</sup> _j_<sup>_Cy_mm</sup><sup>_≥vC_</sup> if _vC > vR_ ). Moreover, when swapped is true, every (˜ _x,_ ˜ _y_ ) _∈_ ∆ _m_ ˜ _×_ ∆ _n_ ˜ satisfies 



<!-- Start of picture text -->
f 1 G (˜ y,  ˜ x ) = max i∈ [ m ] e i ⊤Rx ˜  − y ˜ ⊤Rx ˜ = max i∈ [˜ n ] x ˜ ⊤Ce ˜︁ i − x ˜ ⊤C ˜︁ y ˜ =  f 2 G ˜︁ (˜ x,  ˜ y )<br><!-- End of picture text -->

and symmetrically _f_ 2<sup>_G_(</sup><sup>_y,_˜˜</sup><sup>_x_)=</sup><sup>_f_</sup> 1<sup>_G_˜︁(</sup><sup>_x,_˜˜</sup><sup>_y_),whence</sup><sup>_fG_(</sup><sup>_y,_˜˜</sup><sup>_x_)=</sup><sup>_fG_˜︁(</sup><sup>_x,_˜˜</sup><sup>_y_).Thus,wheneverStep3(ii)</sup> halts via outcome (1) of Lemma 2.3(b), the returned profile ( _x_<sup>out</sup> _, y_<sup>out</sup> ) satisfies _f_<sup>_G_</sup> ( _x_<sup>out</sup> _, y_<sup>out</sup> ) _≤_<sup><u>1</u></sup> 5<sup>.</sup> 

**Runtime and bit complexity.** Reducing ( _R, C_ ) to lowest terms takes deterministic time poly( _L_ ) and yields 4 max _{m, n} ≤_ 4 _mn ≤ L_ 0 _≤_ poly( _L_ ). Step 1 runs in deterministic time poly( _L_ 0) = poly( _L_ ) and yields _B_ mm := size( _x_ ˜mm) = poly( _L_ ) by Lemma 2.2. In Step 3, all constants _γ_ 1 _, ρ_ 1 _, K_ 1 _, M_ hor _, S_ 1 _, ε_ 0 _,_ 1 _, T_ 1 _, h_ 1 _, αk_ are universal and independent of _m, n, L_ , so log2( _D_ 1( _m_ ˜ ) + 1) = _O_ (1+log _m_ ˜ ) = _O_ (log _L_ ). At _t_ = 0, each _x_<sup>(0)</sup> _k_ = _e_ 1 has common denominator 1 and size( _x_<sup>(0)</sup> _k_<sup>) =</sup><sup>_O_(</sup><sup>_m_˜).</sup> For _t ≥_ 1, Lemma 2.1(b) enforces _x_<sup>(</sup> _k_<sup>_t_)</sup> _∈_ ∆ _m_ ˜ _∩ D_ 11( ˜ _m_ )<sup>Z</sup><sup>_m_</sup> _≥_<sup>˜</sup> 0<sup>with size(</sup><sup>_x_</sup> _k_<sup>(</sup><sup>_t_))</sup><sup>_≤m_˜(1+2</sup><sup>_⌈_log2(</sup><sup>_D_1(</sup><sup>_m_˜)+1)</sup><sup>_⌉_) =</sup> _O_ ( _m_ ˜ log _L_ ). Summing the integer numerators across _k ∈_ [ _K_ 1] and dividing by _K_ 1 _D_ 1( _m_ ˜ ) (or _K_ 1 at _t_ = 0) computes _x_ ¯<sup>(</sup><sup>_t_)</sup> with size( _x_ ¯<sup>(</sup><sup>_t_)</sup> ) = _O_ ( _m_ ˜ log _L_ ), so reducing _x_ ˜<sup>(</sup><sup>_t_)</sup> =<sup><u>1</u></sup> 4<sup>_x_˜mm +</sup><sup><u>3</u></sup> 4<sup>_x_¯(</sup><sup>_t_)coordinatewise</sup> yields size(˜ _x_<sup>(</sup><sup>_t_)</sup> ) = _O_ ( ˜ _m_ ( _B_ mm + log _L_ )) = poly( _L_ ) uniformly across all _t ∈{_ 0 _, . . . , T_ 1 _−_ 1 _}_ . Because size( _x_ ˜<sup>(</sup><sup>_t_)</sup> ) is uniformly poly( _L_ ), each of the at most _T_ 1 = _O_ (1) calls to Lemma 2.3(b) runs in deterministic time poly( _L_ ) and produces either a<sup><u>1</u></sup> 5<sup>-NEofencodinglengthpoly(</sup><sup>_L_)or</sup> a dual witness ( _λ_<sup>(</sup><sup>_t_)</sup> _, u_<sup>(</sup><sup>_t_)</sup> ) of encoding length poly( _L_ ). Since 0 _< αkh_ 1 _≤ h_ 1 _<_<sup>_ε_</sup> 40<sup>0</sup><sup>_<u>,</u>_1</sup> _<_ 1, each _wk_<sup>(</sup><sup>_t_+1)</sup> = (1 _− αkh_ 1) _x_<sup>(</sup> _k_<sup>_t_)+</sup><sup>_αkh_1</sup><sup>_u_(</sup><sup>_t_)isaconvexcombinationin∆</sup><sup>_m_˜</sup><sup>_∩_Q</sup><sup>_m_˜ofencodinglengthpoly(</sup><sup>_L_),</sup> so each of the _K_ 1 _T_ 1 = _O_ (1) calls to Round _D_ 1( ˜ _m_ ) runs in deterministic time poly( _L_ ) and resets the encoding length of _x_<sup>(</sup> _k_<sup>_t_+1)</sup> back to _O_ ( _m_ ˜ log _L_ ). Hence the entire algorithm runs in deterministic time poly( _L_ ) and outputs a profile of encoding length poly( _L_ ) whenever it halts. 

12 

**Unconditional halting via Volterra embedding.** Assume for contradiction that Step 3 executes all _T_ 1 iterations without halting, and abbreviate _D_ := _D_ 1( _m_ ˜ ). For every _t ∈{_ 0 _, . . . , T_ 1 _−_ 1 _}_ and every _j ∈_ [˜ _n_ ], outcome (2) of Lemma 2.3(b) at _r_ =<sup><u>1</u></sup> 5<sup>yields</sup><sup>_λ_(</sup><sup>_t_)</sup><sup>_∈_[</sup> 5<sup><u>1</u></sup><sup>_,_</sup><sup><u>4</u></sup> 5<sup>],</sup><sup>_u_(</sup><sup>_t_)</sup><sup>_∈_∆</sup><sup>_m_˜,</sup> 



<!-- Start of picture text -->
(1  − λ ( t ) )( u ( t ) − x ˜ ( t ) ) ⊤ Re ˜︁ j +  λ ( t )(︁ M 2 G ˜︁ (˜ x ( t ))  − x ˜( t ) ⊤Ce ˜︁ j )︁ > 1 (2.3)<br>5 ,<br><!-- End of picture text -->

and the pointwise welfare cap 



<!-- Start of picture text -->
1 / 5<br>u ( t ) ⊤ Re ˜︁ j +  u ( t ) ⊤ Ce ˜︁ j <  2  − (2.4)<br>1  − 1 / 5 = 7 4 .<br><!-- End of picture text -->

Define piecewise-constant (hence Lebesgue measurable) functions _u_ : [0 _, S_ 1] _→_ ∆ _m_ ˜ and _a_ : [0 _, S_ 1] _→_ [<sup><u>1</u></sup> 4<sup>_,_4]by</sup> 



<!-- Start of picture text -->
λ ( t )<br>u ( τ ) :=  u ( t ) , a ( τ ) := for τ ∈ [ th 1 ,  ( t  + 1) h 1) ( t ∈{ 0 , . . . , T 1  − 1 } ) ,<br>1  − λ ( t )<br><!-- End of picture text -->

and _u_ ( _S_ 1) := _u_<sup>(</sup><sup>_T_1</sup><sup>_−_1)</sup> , _a_ ( _S_ 1) := 1 _−λ_<sup>(</sup> _λ_<sup>_T_(1</sup><sup>_T−_1</sup><sup>_−_1)1);notethat</sup><sup>_λ_(</sup><sup>_t_)</sup><sup>_∈_[</sup> 5<sup><u>1</u></sup><sup>_,_</sup><sup><u>4</u></sup> 5<sup>]ensures</sup><sup>_a_(</sup><sup>_τ_)</sup><sup>_∈_[</sup> 4<sup><u>1</u></sup><sup>_,_4]everywhereon</sup> [0 _, S_ 1]. For _τ ∈_ [0 _, S_ 1] and _k ∈_ [ _K_ 1], define the continuous-time filter trajectories 



<!-- Start of picture text -->
K 1<br>x ct k ( τ ) :=  e−αkτ e 1 + αke −αk ( τ −v ) u ( v )  dv ∈ ∆ m ˜ , x ¯ ct ( τ ) := 1 ∑︂ x ct k ( τ )  ∈ ∆ m ˜ ,<br>∫︂0 τ K 1<br>k =1<br><!-- End of picture text -->

and set _x_ ˜<sup>ct</sup> ( _τ_ ) := _γ_ 1 _x_ ˜mm + (1 _− γ_ 1)¯ _x_<sup>ct</sup> ( _τ_ ). 

Because _u_ ( _v_ ) = _u_<sup>(</sup><sup>_t_)</sup> on [ _th_ 1 _,_ ( _t_ + 1) _h_ 1), exact integration gives 



<!-- Start of picture text -->
x ct k ( τ ) =  e−αk ( τ −th 1) x ct k ( th 1) + (︁1  − e −αk ( τ −th 1))︁ u ( t ) ( τ ∈ [ th 1 ,  ( t  + 1) h 1]) .<br>at τ = ( t  + 1) h 1 and subtracting from wkk ( t +1) = (1  − αkh 1) x ( k t ) +  αkh 1 u ( t ) yields the exact<br><!-- End of picture text -->

Evaluating at _τ_ = ( _t_ + 1) _h_ 1 and subtracting from _wkk_<sup>(</sup><sup>_t_+1)</sup> identity 



<!-- Start of picture text -->
wk ( t +1) − x ct k (( t  + 1) h 1) =  e−αkh 1(︁ x ( k t ) − x k ct( th 1) )︁ + (︁ e −αkh 1 − (1  − αkh 1))︁(︁ u ( t ) − x ( k t ) )︁ .<br><!-- End of picture text -->

Set _Ek_<sup>(</sup><sup>_t_)</sup> := _∥x_<sup>(</sup> _k_<sup>_t_)</sup><sup>_−x_</sup> _k_<sup>ct(</sup><sup>_th_1)</sup><sup>_∥_1.Since 0</sup><sup>_< αkh_1</sup><sup>_≤h_1</sup><sup>_<ε_</sup> 40<sup>0</sup><sup>_<u>,</u>_1</sup><sup>_<_1 and</sup><sup>_∥u_(</sup><sup>_t_)</sup><sup>_−x_</sup> _k_<sup>(</sup><sup>_t_)</sup><sup>_∥_1</sup><sup>_≤_2,Lemma 2.1(a)–</sup> (b) and the triangle inequality give _Ek_<sup>(0)</sup> = 0 and 



<!-- Start of picture text -->
Ek ( t +1) ≤∥x ( k t +1) − wk ( t +1) ∥ 1 +  ∥wk ( t +1) − x ct k (( t  + 1) h 1) ∥ 1 ≤ 1  − 1 Ek ( t ) + ( αkh 1) 2 + m ˜<br>(︂ 2 αkh 1 )︂ D .<br><!-- End of picture text -->

We prove by induction on _t ∈{_ 0 _, . . . , T_ 1 _}_ that _Ek_<sup>(</sup><sup>_t_)</sup> _≤_ 2 _αkh_ 1 +<sup>_<u>t</u>_</sup> _D_<sup>_<u>m</u>_˜.Thebasecase</sup><sup>_t_= 0holdssince</sup> _Ek_<sup>(0)</sup> = 0 _≤_ 2 _αkh_ 1, and if the bound holds at _t_ , then 



<!-- Start of picture text -->
Ek ( t +1) ≤ 1  − 1 2 αkh 1 + t  ˜ m + ( αkh 1) 2 + m ˜ .<br>(︂ 2 αkh 1 )︂(︂ D )︂ D ≤ 2 αkh 1 + ( t  + 1 D ) ˜ m<br><!-- End of picture text -->

Furthermore, for every _t ∈{_ 0 _, . . . , T_ 1 _−_ 1 _}_ and _τ ∈_ [ _th_ 1 _,_ ( _t_ + 1) _h_ 1], Lemma 2.1(a) and _∥u_<sup>(</sup><sup>_t_)</sup> _− x_<sup>ct</sup> _k_<sup>(</sup><sup>_th_1)</sup><sup>_∥_1</sup><sup>_≤_2boundtheintra-stepdriftby</sup> 



<!-- Start of picture text -->
∥x ct k ( τ )  − x ct k ( th 1) ∥ 1 = (︁1  − e −αk ( τ −th 1))︁ ∥u ( t ) − x ct k ( th 1) ∥ 1 ≤ 2 αkh 1 ≤ 2 h 1 .<br><!-- End of picture text -->

13 

Combining this with _Ek_<sup>(</sup><sup>_t_)</sup> _≤_ 2 _h_ 1 +<sup>_<u>mT</u>_˜</sup> _D_<sup><u>1</u></sup> and averaging over _k ∈_ [ _K_ 1] yields, for all _t ∈{_ 0 _, . . . , T_ 1 _−_ 1 _}_ and _τ ∈_ [ _th_ 1 _,_ ( _t_ + 1) _h_ 1], 



<!-- Start of picture text -->
δx ( τ ) :=  ∥x ¯ ( t ) − x ¯ ct ( τ ) ∥ 1 ≤ 4 h 1 + mT ˜ 1 <  4  · ε 0 , 1 (2.5)<br>D 40 + ε 100 0 , 1 = 100 11 ε 0 , 1 .<br><!-- End of picture text -->

Now assemble the Volterra data of Definition 2.4 with dimension _n_ ˜ _≥_ 1 and security parameter _v_ ˜ _R ∈_ (<sup><u>1</u></sup> 5<sup>_,_1]:foreach</sup><sup>_j∈_[˜</sup><sup>_n_]and</sup><sup>_τ∈_[0</sup><sup>_, S_1],set</sup> 



<!-- Start of picture text -->
rj := x ˜ ⊤ mm Re ˜︁ j ∈ [˜ vR,  1] , cj := x ˜ ⊤ mm Ce ˜︁ j ∈ [0 ,  1] ,<br>pj, 0 :=  e ⊤ 1 Re ˜︁ j ∈ [0 ,  1] , qj, 0 :=  e ⊤ 1 Ce ˜︁ j ∈ [0 ,  1] ,<br>Xj ( τ ) :=  u ( τ ) ⊤ Re ˜︁ j ∈ [0 ,  1] , Yj ( τ ) :=  u ( τ ) ⊤ Ce ˜︁ j ∈ [0 ,  1] .<br><!-- End of picture text -->

By linearity of expectation and integration, the filtered and anchored quantities of Definition 2.4 satisfy 



<!-- Start of picture text -->
X ¯ j ( τ ) = x ¯ ct ( τ ) ⊤ Re ˜︁ j, Y ¯ j ( τ ) = x ¯ ct ( τ ) ⊤ Ce ˜︁ j,<br>X ˜︁ j ( τ ) = x ˜ ct ( τ ) ⊤ Re ˜︁ j, Y ˜︁ j ( τ ) = x ˜ ct ( τ ) ⊤ Ce ˜︁ j,<br><!-- End of picture text -->

and _M_ 2( _τ_ ) = _M_ 2<sup>_G_˜︁(</sup><sup>_x_˜ct(</sup><sup>_τ_)).Fixany</sup><sup>_τ∈_[0</sup><sup>_, S_1]andlet</sup><sup>_t ∈{_0</sup><sup>_, . . . , T_1</sup><sup>_−_1</sup><sup>_}_betheuniquestepindex</sup> with _τ ∈_ [ _th_ 1 _,_ ( _t_ + 1) _h_ 1) (or _t_ = _T_ 1 _−_ 1 if _τ_ = _S_ 1), so _u_ ( _τ_ ) = _u_<sup>(</sup><sup>_t_)</sup> , _a_ ( _τ_ ) = 1 _−λ_<sup>(</sup> _λ_<sup>_t_()</sup><sup>_t_),and(2.5)holds.For</sup> every _j ∈_ [˜ _n_ ]: 



<!-- Start of picture text -->
(1) By (2.4), Xj ( τ ) +  Yj ( τ ) =  u ( t ) ⊤ Re ˜︁ j +  u ( t ) ⊤ Ce ˜︁ j < 4 7 .<br><!-- End of picture text -->

(2) Dividing (2.3) by 1 _− λ_<sup>(</sup><sup>_t_)</sup> _>_ 0 and using 1 _−_ <u>1</u> _λ_<sup>(</sup><sup>_t_)= 1 +</sup><sup>_a_(</sup><sup>_τ_)gives</sup> 



<!-- Start of picture text -->
Xj ( τ )  − x ˜ ( t ) ⊤ Re ˜︁ j +  a ( τ )(︁ M 2 G ˜︁ (˜ x ( t ))  − x ˜( t ) ⊤Ce ˜︁ j )︁ > 1 (︁1 +  a ( τ ))︁ .<br>5<br><!-- End of picture text -->

Because _∥x_ ˜<sup>(</sup><sup>_t_)</sup> _− x_ ˜<sup>ct</sup> ( _τ_ ) _∥_ 1 = (1 _− γ_ 1) _δx_ ( _τ_ ) and all entries of _R,_<sup>˜︁</sup> _C_<sup>˜︁</sup> lie in [0 _,_ 1], replacing _x_ ˜<sup>(</sup><sup>_t_)</sup> by _x_ ˜<sup>ct</sup> ( _τ_ ) alters _x_ ˜<sup>(</sup><sup>_t_)</sup><sup>_⊤_</sup> _Re_<sup>˜︁</sup> _j_ , _x_ ˜<sup>(</sup><sup>_t_)</sup><sup>_⊤_</sup> _Ce_<sup>˜︁</sup> _j_ , and _M_ 2<sup>_G_˜︁(</sup><sup>_x_˜(</sup><sup>_t_))eachbyatmost(1</sup><sup>_−γ_1)</sup><sup>_δx_(</sup><sup>_τ_).By(2.5),</sup><sup>_γ_1=</sup><sup><u>1</u></sup> 4<sup>,</sup> and _a_ ( _τ_ ) _≤_ 4, the total shift of the left-hand side is at most 



<!-- Start of picture text -->
(︁1 + 2 a ( τ ))︁(1  − γ 1) δx ( τ )  ≤ 9  · 3<br>4 · 100 11 ε 0 , 1 = 297 400 ε 0 , 1 < ε 0 , 1 ,<br><!-- End of picture text -->



<!-- Start of picture text -->
yielding Xj ( τ )  − X ˜︁ j ( τ ) +  a ( τ )( M 2( τ )  − Y ˜︁ j ( τ ))  > 1 5 (1 +  a ( τ ))  − ε 0 , 1.<br><!-- End of picture text -->

Hence _V_ 1 _/_ 5( _K_ 1 _, M_ hor _, ε_ 0 _,_ 1; ˜ _vR_ ) admits a solution with _v_ ˜ _R ∈_ ( 5<sup><u>1</u></sup><sup>_,_1]</sup><sup>_⊆_[</sup><sup><u>1</u></sup> 5<sup>_,_1],contradicting Theorem 5.5.</sup> Therefore MaximinKiteNE always halts in deterministic time poly( _L_ ) with an exact rational<sup><u>1</u></sup> 5<sup>-NE</sup> of encoding length poly( _L_ ), establishing Theorem 1.1. Finally, since every<sup><u>1</u></sup> 5<sup>-NEisa(</sup><sup><u>1</u></sup> 5<sup>+</sup><sup>_δ_)-NEfor</sup> every _δ >_ 0, Corollary 1.2 follows immediately. 

## **3 Multi-Scale Geometric Kernels and Plancherel Filter-Bank Estimates** 

In Section 4, we reduce the Volterra system of Definition 2.4 to a three-variable inequality by comparing the multi-scale average _k_ 0 = _K_<sup><u>1</u></sup> ∑︁ _Kk_ =1<sup>_kk_againstasinglebufferedintermediatescale</sup><sup>_kK_</sup> _∗_<sup>(</sup><sup>_ρ_= 64,</sup> 

14 

buffer depth _L_ buf ). Because the decay rates _αk_ = _ρ_<sup>_−_(</sup><sup>_k−_1)</sup> are geometrically separated, this filter bank behaves nearly like a self-adjoint, positive-semidefinite operator up to _O_ ( _ρ_<sup>_−L_buf</sup> ), _O_ ( _L_ buf _/K_ ), and _O_ (︁ ~~√~~ (1 + ln _K_ ) _/K_ <u>)</u> error. The three lemmas below make this spectral and convolutional picture precise. 

Lemma 3.1 analyzes the kernel _k_ 0 directly: Part (1) records its normalization and tail mass, while Part (2) shows that the dissipative symbol _D_ ( _ξ_ ) = Re( _k_<sup>ˆ</sup> 0( _ξ_ )) _−|k_<sup>ˆ</sup> 0( _ξ_ ) _|_<sup>2</sup> dominates the antisymmetric frequency components across all _K_ scales. 

**Lemma 3.1** (Multi-Scale Geometric Kernel Fourier Symbol Dominance) **.** _Let K ≥_ 2 _be an integer. For u ≥_ 0 _, define αk_ := 64<sup>_−_(</sup><sup>_k−_1)</sup> _, kk_ ( _u_ ) := _αke_<sup>_−αku_</sup> _(k ∈_ [ _K_ ] _), k_ 0( _u_ ) := _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_kk_(</sup><sup>_u_)</sup><sup>_,and_</sup> _e_ 0( _u_ ) := _K_<sup><u>1</u></sup> ∑︁ _Kk_ =1<sup>_e−αku._</sup> 

_(1)_ ∫︁0 _∞_<sup>_k_0(</sup><sup>_u_)</sup><sup>_du_= 1</sup><sup>_and_</sup> ∫︁0 _∞_<sup>_e_0(</sup><sup>_u_)</sup><sup>_du_=</sup><sup><u>64</u></sup> 63<sup>_K_</sup> _K_<sup>_−_</sup><sup><u>1</u></sup> _<_ 64<sup>_K−_1</sup> _. (2) Assume K ≥_ 10 _and set wk_ := min _{k, K_ + 1 _− k} ≥_ 1 _(k ∈_ [ _K_ ] _). For ξ ∈_ R _, define zk_ ( _ξ_ ) := ∫︁0 _∞_<sup>_kk_(</sup><sup>_u_)</sup><sup>_e−iξu du_=</sup> 1+ _iξ/α_ <u>1</u> _k_<sup>_,k_ˆ0(</sup><sup>_ξ_) :=</sup> _K_<sup><u>1</u></sup> ∑︁ _Kk_ =1<sup>_zk_(</sup><sup>_ξ_) =</sup><sup>_x_(</sup><sup>_ξ_)+</sup><sup>_iy_(</sup><sup>_ξ_)</sup><sup>_withx_(</sup><sup>_ξ_)</sup><sup>_, y_(</sup><sup>_ξ_)</sup><sup>_∈_R</sup><sup>_,_</sup> _and D_ ( _ξ_ ) := Re( _k_<sup>ˆ</sup> 0( _ξ_ )) _−|k_<sup>ˆ</sup> 0( _ξ_ ) _|_<sup>2</sup> = _x_ ( _ξ_ )(︁1 _− x_ ( _ξ_ ))︁ _− y_ ( _ξ_ )<sup>2</sup> _. Then_<sup>∑︁</sup><sup>_K_</sup> _k_ =1 _w_ <u>1</u> _k_<sup>_≤_2(1 + ln</sup><sup>_K_)</sup><sup>_,and_</sup> _for every ξ ∈_ R _,_ 



<!-- Start of picture text -->
y ( ξ ) 2 ≤ K 5 x ( ξ ) (︁1  − x ( ξ ))︁ , |k ˆ0( ξ )  − k ˆ0( ξ ) | 2 = 4 y ( ξ ) 2 ≤ 40 K D ( ξ ) ,<br>D ( ξ )  ≥ 1  − 5 x ( ξ )(︁1  − x ( ξ ))︁ ≥ 1 (︁1  − x ( ξ ))︁ ≥ 0 ,<br>(︂ K )︂ 2 x ( ξ )<br>K<br>∑︂ wk|zk ( ξ )  − zk ( ξ ) | 2 ≤ 56 KD ( ξ ) .<br>k =1<br><!-- End of picture text -->

_Proof._ **Step 1 (Part (1): Normalization and tail mass).** Each _k ∈_ [ _K_ ] satisfies ∫︁0 _∞_<sup>_kk_(</sup><sup>_u_)</sup><sup>_du_= 1</sup> and ∫︁0 _∞_<sup>_e−αku du_= 64</sup><sup>_k−_1.Averaging over</sup><sup>_k∈_[</sup><sup>_K_] gives</sup> <u>∫︁0</u> _∞_<sup>_k_0(</sup><sup>_u_)</sup><sup>_du_= 1 and, since 63</sup><sup>_K≥_126</sup><sup>_>_64</sup> <u>64</u> for _K ≥_ 2, ∫︁0 _∞_<sup>_e_0(</sup><sup>_u_)</sup><sup>_du_=</sup> _K_<sup><u>1</u></sup> ∑︁ _Kk_ =1<sup>64</sup><sup>_k−_1=</sup><sup><u>64</u></sup> 63<sup>_K_</sup> _K_<sup>_−_</sup><sup><u>1</u></sup> _<_ 63 _K_<sup>_·_64</sup><sup>_K−_1</sup><sup>_<_64</sup><sup>_K−_1.</sup> 

**Step 2 (Part (2): Spectral dominance).** Assume _K ≥_ 10. Since _w_ <u>1</u> _k_<sup>=max</sup><sup>_{_</sup> _k_<sup><u>1</u></sup><sup>_,_</sup> _K_ +11 _−k_<sup>_}≤_</sup> _k_ <u>1</u><sup>+</sup> _K_ +11 _−k_<sup>,wehave∑︁</sup> _k_<sup>_K_</sup> =1 _w_ <u>1</u> _k_<sup>_≤_2 ∑︁</sup> _k_<sup>_K_</sup> =1 _k_ <u>1</u><sup>_≤_2</sup> (︁1 + ∫︁1 _K_<sup>_t−_1</sup><sup>_dt_</sup> )︁ = 2(1 + ln _K_ ). Direct integration <u>1</u> 1 _−iξ/αk_ gives _zk_ ( _ξ_ ) = _k_ ˆ0( _ξ_ ) _− k_ ˆ0( _ξ_ ) _|_<sup>2</sup> = 4 _y_ ( _ξ_ )<sup>2</sup> . 1+ _iξ/αk_<sup>=</sup> 1+( _ξ/αk_ )<sup>2,so</sup><sup>_D_(</sup><sup>_ξ_) =</sup><sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_))</sup><sup>_−y_(</sup><sup>_ξ_)2and</sup><sup>_|_</sup> If _ξ_ = 0, then _x_ (0) = 1 and _y_ (0) = _D_ (0) = 0, so all bounds hold as 0 = 0. Assume _ξ̸_ = 0, and set _uk_ := _|ξ|/αk_ = _|ξ|_ 64<sup>_k−_1</sup> _>_ 0 and _rk_ := 1+1 _u_<sup>2</sup> _k_<sup>_∈_(0</sup><sup>_,_1).Becauseallimaginarypartsof</sup><sup>_zk_(</sup><sup>_ξ_)sharethe</sup> sign of _−ξ_ , 



<!-- Start of picture text -->
K K uk 4 u 2 k<br>x ( ξ ) = K 1 ∑︂ k =1 rk ∈ (0 ,  1) , |y ( ξ ) |  = K 1 ∑︂ k =1 1 +  u 2 k , |zk ( ξ )  − zk ( ξ ) | 2 = (1 +  u 2 k )2 .<br>For all u > 0, (1  − u ) 2 ≥ 0 and 1 +  u 2 > max { 1 , u 2 } give 1+ uu 2 ≤ min { 1 2 , u, u− 1 } and (1+4 uu 22 ) 2 ≤<br>min { 1 ,  4 u 2 ,  4 u − 2 } . Since u 1 < · · · < uK , three exhaustive cases arise:<br><!-- End of picture text -->

 _Case A (uK ≤_ 1 _)._ Every _k ∈_ [ _K_ ] satisfies _rk ≥_<sup><u>1</u></sup> 2<sup>,so</sup><sup>_x_(</sup><sup>_ξ_)</sup><sup>_≥_</sup><sup><u>1</u></sup> 2<sup>,while 1</sup><sup>_−x_(</sup><sup>_ξ_) =</sup> _K_<sup><u>1</u></sup> ∑︁ _Kk_ =1 1+ _u_<sup>2</sup> _<u>ku</u>_<sup>2</sup> _k_<sup>_≥_</sup> _u_<sup>2</sup> _<u>K K</u>_ <u>64</u> 2 _K_<sup>;hence</sup><sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_))</sup><sup>_≥u_</sup> 4 _K_<sup>2.Setting</sup><sup>_d_:=</sup><sup>_K −k_,wehave</sup><sup>_|y_(</sup><sup>_ξ_)</sup><sup>_| ≤_</sup><sup>_<u>u</u>_</sup> _K_<sup>_<u>K</u>_</sup> ∑︁ _Kd_ =0 _−_ 1<sup>64</sup><sup>_−d<_</sup> 63 _K_<sup>_uK_,</sup> so _y_ ( _ξ_ )<sup>2</sup> _<_ 39694096 _K_<sup>2</sup><sup>_u_</sup> _K_<sup>2</sup><sup>_≤_</sup> 3969<sup><u>16384</u></sup> _K_<sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_))</sup><sup>_<_</sup> _K_<sup><u>5</u></sup><sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_))(as5</sup><sup>_·_3969 = 19845</sup><sup>_>_16384).</sup> 

15 

Since _wk ≤ d_ + 1 and _u_<sup>2</sup> _k_<sup>=</sup><sup>_u_</sup> _K_<sup>24096</sup><sup>_−d_,theidentity∑︁</sup><sup>_∞_</sup> _d_ =0<sup>(</sup><sup>_d_+ 1)</sup><sup>_rd_= (1</sup><sup>_−r_)</sup><sup>_−_2at</sup><sup>_r_= 4096</sup><sup>_−_1</sup> yields 



<!-- Start of picture text -->
K K− 1<br>∑︂ wk|zk ( ξ )  − zk ( ξ ) | 2 ≤ 4 uK 2 ∑︂ ( d  + 1)4096 −d <  4(︂ 40964095 )︂2 u 2 K <  5 u 2 K ≤ 20 Kx ( ξ ) (︁1  − x ( ξ ))︁ ,<br>k =1 d =0<br>using 4096 4095 < 11 10 and 4( 11 10 )2 = 484 100 <  5.<br><!-- End of picture text -->

-  _Case B (u_ 1 _≥_ 1 _)._ Set _ξ_<sup>˜</sup> := ( _|ξ|_ 64<sup>_K−_1</sup> )<sup>_−_1</sup> _>_ 0 and pair _k_<sup>˜</sup> = _K_ + 1 _− k_ . Then _u_ ˜ _k_ ˜ := _ξ/α_<sup>˜</sup> _k_ ˜ = _uk_<sup>_−_1</sup> satisfies _u_ ˜ _K_ = _u_<sup>_−_</sup> 1<sup>1</sup> _≤_ 1, _wk_ ˜ = _wk_ , and (1+ ˜ _u_<sup>2</sup> _k_ ˜<sup>)</sup><sup>_−_1= 1</sup><sup>_−rk_.Thus</sup><sup>_x_(</sup><sup>_ξ_˜) = 1</sup><sup>_−x_(</sup><sup>_ξ_),</sup><sup>_|y_(</sup><sup>_ξ_˜)</sup><sup>_|_=</sup><sup>_|y_(</sup><sup>_ξ_)</sup><sup>_|_,</sup> and the weighted sum is invariant; Case A for _ξ_<sup>˜</sup> gives the same bounds. 

-  _Case C (u_ 1 _<_ 1 _< uK)._ Let _k∗ ∈_ [ _K −_ 1] be the unique index with _uk∗ ≤_ 1 _< uk∗_ +1, and set _m_ 0 := min _{k∗, K −k∗} ≥_ 1. For _k ≤ k∗_ , _rk ≥_<sup><u>1</u></sup> 2<sup>gives</sup><sup>_x_(</sup><sup>_ξ_)</sup><sup>_≥_</sup> 2<sup>_<u>m</u>_</sup> _K_<sup><u>0</u>; for</sup><sup>_k≥k∗_+1, 1</sup><sup>_−rk>_</sup><sup><u>1</u></sup> 2<sup>gives</sup> 1 _− x_ ( _ξ_ ) _≥_ 2<sup>_<u>m</u>_</sup> _K_<sup><u>0</u>.Sincemax</sup><sup>_{x_(</sup><sup>_ξ_)</sup><sup>_,_1</sup><sup>_−x_(</sup><sup>_ξ_)</sup><sup>_} ≥_</sup><sup><u>1</u></sup> 2<sup>,weget</sup><sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_))</sup><sup>_≥_</sup> 4<sup>_<u>m</u>_</sup> _K_<sup><u>0</u></sup><sup>_≥_</sup> 41 _K_<sup>.Bounding</sup> 1+ _<u>uku</u>_<sup>2</sup> _k_<sup>by</sup> 2<sup><u>1</u>for</sup><sup>_k∈{k∗, k∗_+ 1</sup><sup>_}_,by64</sup><sup>_−_(</sup><sup>_k∗−k_)for</sup><sup>_k≤k∗−_1,andby64</sup><sup>_−_(</sup><sup>_k−k∗−_1)for</sup><sup>_k≥k∗_+ 2</sup> gives _|y_ ( _ξ_ ) _| ≤ K_ <u>1</u><sup>(1 + 2 ∑︁</sup> _d_<sup>_∞_</sup> =1<sup>64</sup><sup>_−d_)=</sup> 6365 _K_<sup>,whence</sup><sup>_y_(</sup><sup>_ξ_)2</sup><sup>_≤_</sup> 39694225 _K_<sup>2</sup><sup>_≤_</sup> 396916900 _K_<sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_))</sup><sup>_<_</sup> _K_ <u>5</u><sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_)).Moreover,checking</sup><sup>_m_0=</sup><sup>_k∗_and</sup><sup>_m_0=</sup><sup>_K −k∗_shows</sup><sup>_wk≤m_0 + 1 +</sup><sup>_|k −k∗|_</sup> for all _k ∈_ [ _K_ ]. Splitting the weighted sum at _k∗_ , _k∗_ + 1, _k ≤ k∗ −_ 1 ( _d_ = _k∗ − k ≥_ 1), and _k ≥ k∗_ + 2 ( _d_ = _k − k∗ −_ 1 _≥_ 1) and using<sup>∑︁</sup><sup>_∞_</sup> _d_ =1<sup>_rd_=</sup> 1 _−r r_<sup>and∑︁</sup> _d_<sup>_∞_</sup> =1<sup>_drd_=</sup> (1 _−rr_ )<sup>2at</sup><sup>_r_= 4096</sup><sup>_−_1</sup> yields 



<!-- Start of picture text -->
K ∞<br>∑︂ wk|zk ( ξ )  − zk ( ξ ) | 2 ≤ (2 m 0 + 3) + 4 ∑︂(2 m 0 + 3 + 2 d )4096 −d<br>k =1 d =1<br>= 2 m 0 + 3 + 4(2 m 0 + 3) + 8  ·  4096<br>4095 4095 2<br><  3 m 0 + 4  ≤ 7 m 0 ≤ 28 Kx ( ξ )(︁1  − x ( ξ ))︁ ,<br><!-- End of picture text -->



<!-- Start of picture text -->
8 12<br>as 4095 <  1, 4095 + 32768 4095 2 <  1, and m 0 ≥ 1.<br><!-- End of picture text -->

Across all _ξ ∈_ R and _K ≥_ 10, we therefore have _y_ ( _ξ_ )<sup>2</sup> _≤ K_ <u>5</u><sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_))and∑︁</sup> _k_<sup>_K_</sup> =1<sup>_wk|_</sup> _zk_ ( _ξ_ ) _− zk_ ( _ξ_ ) _|_<sup>2</sup> _≤_ 28 _Kx_ ( _ξ_ )(1 _− x_ ( _ξ_ )). Hence _D_ ( _ξ_ ) _≥_ (1 _− K_<sup><u>5</u>)</sup><sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_))</sup><sup>_≥_</sup> 2<sup><u>1</u></sup><sup>_x_(</sup><sup>_ξ_)(1</sup><sup>_−x_(</sup><sup>_ξ_))</sup><sup>_≥_0,so</sup> _x_ ( _ξ_ )(1 _− x_ ( _ξ_ )) _≤_ 2 _D_ ( _ξ_ ), which yields 4 _y_ ( _ξ_ )<sup>2</sup> _≤_<sup><u>40</u></sup> _K_<sup>_D_(</sup><sup>_ξ_) and ∑︁</sup> _k_<sup>_K_</sup> =1<sup>_wk|_</sup> _zk_ ( _ξ_ ) _− zk_ ( _ξ_ ) _|_<sup>2</sup> _≤_ 56 _KD_ ( _ξ_ ). 

Lemma 3.2 converts the spectral dominance of Lemma 3.1(2) into time-domain regularity and adjoint-shift bounds on the causal and anticausal filtered trajectories _Ak_ and _Bk_ of the dual weight _a_ : [0 _, S_ ] _→_ [ 4<sup><u>1</u></sup><sup>_,_4].</sup> 

**Lemma 3.2** (Plancherel Adjoint-Shift and Filter-Bank Regularity Bounds) **.** _Let K ≥_ 10 _and M ≥_ 4 _be integers, and set αk_ := 64<sup>_−_(</sup><sup>_k−_1)</sup> _, kk_ ( _u_ ) := _αke_<sup>_−αku_</sup> _(k ∈_ [ _K_ ] _, u ≥_ 0 _), and S_ := 2<sup>_M_</sup> _·_ 64<sup>_K−_1</sup> _. For any Lebesgue measurable function a_ : [0 _, S_ ] _→_ [<sup><u>1</u></sup> 4<sup>_,_4]</sup><sup>_,writeµa_:=</sup> _S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_a_(</sup><sup>_u_)</sup><sup>_du∈_[</sup> 4<sup><u>1</u></sup><sup>_,_4]</sup><sup>_anddefine,_</sup> _for k ∈_ [ _K_ ] _and v ∈_ [0 _, S_ ] _,_ 



<!-- Start of picture text -->
Ak ( v ) :=  e −αkv µa  + kk ( v − u ) a ( u )  du, Bk ( v ) := kk ( u − v ) a ( u )  du.<br>∫︂0 v ∫︂ vS<br><!-- End of picture text -->

_Then:_ 

- _(1) For every k ∈_ [ _K_ ] _, Ak_ : [0 _, S_ ] _→_ [<sup><u>1</u></sup> 4<sup>_,_4]</sup><sup>_is_4</sup><sup>_αk-Lipschitzandabsolutelycontinuouson_[0</sup><sup>_, S_]</sup><sup>_with_</sup> _A_<sup>_′_</sup> _k_<sup>(</sup><sup>_v_) =</sup><sup>_αk_(</sup><sup>_a_(</sup><sup>_v_)</sup><sup>_−Ak_(</sup><sup>_v_))</sup><sup>_foralmosteveryv∈_[0</sup><sup>_, S_]</sup><sup>_,and_</sup> _S_ <u>1</u> ∫︁ _S_ 0<sup>_Ak_(</sup><sup>_v_)</sup><sup>_dv −µa_⃓⃓</sup><sup>_≤_4</sup><sup>_·_2</sup><sup>_−M._</sup> 

16 

_(2) K_ <u>1</u> ∑︁ _Kk_ =1 _S_ <u>1</u> ∫︁0 _S_<sup>_|Bk_(</sup><sup>_v_)</sup><sup>_−Ak_(</sup><sup>_v_)</sup><sup>_| dv≤_22</sup> ~~√~~ <u>1+ln</u> _K_ _<u>K</u>_ + 4 _·_ 2<sup>_−M_</sup> _. Proof._ **Setup (Zero-mean extension and Fourier representation).** Define _a_ ˜ : R _→_ R by _a_ ˜( _u_ ) := _a_ ( _u_ ) _−µa_ on [0 _, S_ ] and ˜ _a_ ( _u_ ) := 0 elsewhere. Then _|a_ ˜ _| ≤_<sup><u>15</u></sup> 4<sup>_<_4 on [0</sup><sup>_, S_], so ˜</sup><sup>_a ∈L_1(R)</sup><sup>_∩L_2(R)</sup> with _∥a_ ˜ _∥_<sup>2</sup> _L_<sup>2</sup> (R)<sup>_≤_16</sup><sup>_S_and</sup> ∫︁ _−∞∞_<sup>_a_˜(</sup><sup>_u_)</sup><sup>_du_= 0.Also</sup><sup>_α_</sup> _k_<sup>_−_1</sup> = 64<sup>_k−_1</sup> _≤_ 64<sup>_K−_1</sup> = 2<sup>_−M_</sup> _S_ for every _k ∈_ [ _K_ ]. Extend _kk_ ( _u_ ) := 0 for _u <_ 0 and set _kk_<sup>_−_(</sup><sup>_u_):=</sup><sup>_kk_(</sup><sup>_−u_);bothhaveunit</sup><sup>_L_1norm.ByYoung’s</sup> convolution inequality [6], ( _Kka_ ˜)( _v_ ) := ∫︁ _−∞∞_<sup>_kk_(</sup><sup>_v −u_)</sup><sup>_a_˜(</sup><sup>_u_)</sup><sup>_du_and(</sup><sup>_K_</sup> _k_<sup>_∗a_˜)(</sup><sup>_v_) :=</sup> ∫︁ _−∞∞_<sup>_kk_(</sup><sup>_u −v_)</sup><sup>_a_˜(</sup><sup>_u_)</sup><sup>_du_</sup> lie in _L_<sup>1</sup> (R) _∩ L_<sup>2</sup> (R). Under _g_ ˆ( _ξ_ ) := ∫︁ _−∞∞_<sup>_g_(</sup><sup>_u_)</sup><sup>_e−iξu du_,wehave</sup><sup>_k_ˆ︁</sup><sup>_k_(</sup><sup>_ξ_) =</sup><sup>_zk_(</sup><sup>_ξ_)and</sup> _k_<sup>ˆ︂</sup> _k_<sup>_−_(</sup><sup>_ξ_) =</sup> _zk_ ( _ξ_ ), so the _L_<sup>1</sup> convolution theorem and Plancherel’s theorem [6] give 



<!-- Start of picture text -->
K ˆ︃ ka ˜( ξ ) =  zk ( ξ ) ˆ︁ a ˜( ξ ) , K ˆ︃ k ∗a ˜( ξ ) = zk ( ξ ) ˆ a ˜( ︁ ξ ) , ∥g∥ 2 L 2 (R) = 2 1 π ∫︂ −∞∞ |g ˆ( ξ ) | 2 dξ<br><!-- End of picture text -->

for every _g ∈ L_<sup>1</sup> (R) _∩ L_<sup>2</sup> (R). 

**Step 1 (Part (1): Regularity and mean conservation).** Fix _k ∈_ [ _K_ ]. Since ∫︁0 _v_<sup>_kk_(</sup><sup>_v −u_)</sup><sup>_du_=</sup> 1 _− e_<sup>_−αkv_</sup> , _Ak_ ( _v_ ) is a convex combination of values in [<sup><u>1</u></sup> 4<sup>_,_4],so</sup><sup>_Ak_(</sup><sup>_v_)</sup><sup>_∈_[</sup><sup><u>1</u></sup> 4<sup>_,_4]and</sup><sup>_Ak_(</sup><sup>_v_)=</sup> _µa_ + ( _Kka_ ˜)( _v_ ) on [0 _, S_ ]. Writing _Ak_ ( _v_ ) = _e_<sup>_−αkv_(︁</sup> _µa_ + ∫︁0 _v_<sup>_αkeαkua_(</sup><sup>_u_)</sup><sup>_du_</sup> )︁, the Lebesgue Fundamental Theorem of Calculus and product rule [6] imply that _Ak_ is absolutely continuous on [0 _, S_ ] with _A_<sup>_′_</sup> _k_<sup>(</sup><sup>_v_) =</sup><sup>_αk_(</sup><sup>_a_(</sup><sup>_v_)</sup><sup>_−Ak_(</sup><sup>_v_)) a.e.;hence</sup><sup>_|A′_</sup> _k_<sup>(</sup><sup>_v_)</sup><sup>_| ≤_</sup><sup><u>15</u></sup> 4<sup>_αk≤_4</sup><sup>_αk_a.e.,so</sup><sup>_Ak_is 4</sup><sup>_αk_-Lipschitz.By Fubini’s</sup> theorem, ∫︁ _−∞∞_<sup>(</sup><sup>_Kka_˜)(</sup><sup>_v_)</sup><sup>_dv_= 0.Since (</sup><sup>_Kka_˜)(</sup><sup>_v_) = 0 for</sup><sup>_v≤_0 and</sup><sup>_|_(</sup><sup>_Kka_˜)(</sup><sup>_v_)</sup><sup>_| ≤_4</sup> ∫︁0 _S_<sup>_αke−αk_(</sup><sup>_v−u_)</sup><sup>_du ≤_</sup> 4 _e_<sup>_−αk_(</sup><sup>_v−S_)</sup> for _v > S_ , 



<!-- Start of picture text -->
1 1 4<br>S ∫︂0 S (︁ Ak ( v )  − µa )︁ dv ⃓ ⃓ = S ∫︂ S∞ ( Kka ˜)( v )  dv ⃓ ⃓ ≤ S 1 ∫︂ S∞ 4 e −αk ( v−S ) dv = αkS ≤ 4  ·  2 −M .<br><!-- End of picture text -->

**Step 2 (Part (2): Adjoint-shift bound).** On [0 _, S_ ], ∫︁ _vS_<sup>_kk_(</sup><sup>_u −v_)</sup><sup>_du_=1</sup><sup>_−e−αk_(</sup><sup>_S−v_)gives</sup> _Bk_ ( _v_ ) = _µa_ (1 _− e_<sup>_−αk_(</sup><sup>_S−v_)</sup> ) + ( _Kk_<sup>_∗a_˜)(</sup><sup>_v_),so</sup><sup>_|Bk_(</sup><sup>_v_)</sup><sup>_−Ak_(</sup><sup>_v_)</sup><sup>_|≤|_(</sup><sup>_K_</sup> _k_<sup>_∗a_˜)(</sup><sup>_v_)</sup><sup>_−_(</sup><sup>_Kka_˜)(</sup><sup>_v_)</sup><sup>_|_+ 4</sup><sup>_e−αk_(</sup><sup>_S−v_)</sup> (as _µa ≤_ 4). The tail averages to at most _αk_ <u>4</u> _S_<sup>_≤_4</sup><sup>_·_2</sup><sup>_−M_.ByLemma3.1(2)(</sup><sup>_K≥_10),</sup><sup>_D_(</sup><sup>_ξ_)=</sup> _x_ ( _ξ_ )(1 _− x_ ( _ξ_ )) _− y_ ( _ξ_ )<sup>2</sup> satisfies 0 _≤ D_ ( _ξ_ ) _≤ x_ ( _ξ_ )(1 _− x_ ( _ξ_ )) _≤_<sup><u>1</u></sup> 4<sup>,whencePlancherel’stheoremgives</sup> _D_ ( _a_ ) := 2 _πS_ <u>1</u> ∫︁ _−∞∞_<sup>_D_(</sup><sup>_ξ_)</sup><sup>_|_ˆ︁</sup><sup>_a_˜(</sup><sup>_ξ_)</sup><sup>_|_2</sup><sup>_dξ≤_</sup> 41 _S_<sup>_∥a_˜</sup><sup>_∥_2</sup> _L_<sup>2</sup> (R)<sup>_≤_4.ApplyingCauchy–Schwarzon[0</sup><sup>_, S_],factoring</sup> 1 = _wk_<sup>_−_1</sup><sup>_/_2</sup> _· wk_<sup>1</sup><sup>_/_2</sup> for Cauchy–Schwarz on R<sup>_K_</sup> , and invoking Plancherel’s theorem and Lemma 3.1(2), 



<!-- Start of picture text -->
K K<br>1 1 1<br>K ∑︂ S ∫︂0 S ( Kk ∗a ˜)( v )  − ( Kka ˜)( v )⃓⃓ dv ≤ K 1 (︂∑︂ K wk )︂1 / 2(︂ S 1 ∑︂ wk∥Kk ∗a ˜  −Kka ˜ ∥ 2 L 2 (R))︂1 / 2<br>k =1 k =1 k =1<br>≤ 1 √ 2(1 + ln  K ) √ 56 KD ( a )<br>K<br>1 + ln  K 1 + ln  K<br>≤ √ 448 √ K <  22 √ K ,<br><!-- End of picture text -->

since 448 _<_ 484 = 22<sup>2</sup> . Adding 4 _·_ 2<sup>_−M_</sup> yields (2). 

Finally, Lemma 3.3 builds a time-domain convolution calculus for arbitrary nonnegative scale weights _m_ = _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_wkkk_:convolving</sup><sup>_m_with</sup><sup>_k_0collapseseachoff-diagonalpair</sup><sup>_ki∗kj_onto</sup> the slower scale _k_ max( _i,j_ ) up to _L_<sup>1</sup> error _O_ ((1 + _∥w∥∞_ ) _/K_ ), which Section 4 uses to decouple the row-payoff kernel _KX_ . 

17 

**Lemma 3.3** (Scale-Weighted Exponential Convolution Bound) **.** _Let K ≥_ 2 _and ρ ≥_ 4 _be integers, and define αk_ := _ρ_<sup>_−_(</sup><sup>_k−_1)</sup> _, kk_ ( _u_ ) := _αke_<sup>_−αku_</sup> _(k ∈_ [ _K_ ] _), k_ 0( _u_ ) := _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_kk_(</sup><sup>_u_)</sup><sup>_,ande_0(</sup><sup>_u_):=</sup> _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_e−αkuforu≥_0</sup><sup>_._</sup> _For any real weights w_ 1 _, . . . , wK ≥_ 0 _with K_ <u>1</u> ∑︁ _Kk_ =1<sup>_wk_=1</sup><sup>_,write_</sup> _∥w∥∞_ := max _k∈_ [ _K_ ] _wk, m_ ( _u_ ) := _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_wkkk_(</sup><sup>_u_)</sup><sup>_,em_(</sup><sup>_u_):=</sup> _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_wke−αku,_(</sup><sup>_m∗k_0)(</sup><sup>_u_):=</sup> ∫︁0 _u_<sup>_m_(</sup><sup>_u −v_)</sup><sup>_k_0(</sup><sup>_v_)</sup><sup>_dv(u≥_0</sup><sup>_),Wk−_1:=</sup> _K_ <u>1</u> ∑︁ _ki_ =1 _−_ 1<sup>_wi(withW_0:=0</sup><sup>_),α_</sup> _k_<sup>(</sup><sup>_w_)</sup> := _wk_ (︁1 _−_<sup>_<u>k</u>_</sup> _K_<sup>_−_</sup><sup><u>1</u></sup> )︁ _− Wk−_ 1 _, and βk_<sup>(</sup><sup>_w_)</sup> := 1 _− Wk−_ 1 _−_<sup>_<u>k</u>_</sup> _K_<sup>_−_</sup><sup><u>1</u></sup><sup>_wk(k∈_[</sup><sup>_K_]</sup><sup>_).Thenem_(</sup><sup>_u_)</sup><sup>_∈_(0</sup><sup>_,_1]</sup><sup>_and_</sup> ∫︁0 _u_<sup>_m_(</sup><sup>_v_)</sup><sup>_dv_= 1</sup><sup>_−em_(</sup><sup>_u_)</sup><sup>_∈_[0</sup><sup>_,_1]</sup> _for all u ≥_ 0 _,_ ∫︁0 _∞_<sup>_em_(</sup><sup>_u_)</sup><sup>_du ≤∥w∥∞ρK−_1</sup><sup>_(inparticular_</sup> ∫︁0 _∞_<sup>_e_0(</sup><sup>_u_)</sup><sup>_du < ρK−_1</sup><sup>_),andtheresidual_</sup> 



<!-- Start of picture text -->
K<br>Ew ( u ) := K 1 ∑︂(︂ Wk− 1 + k − K 1 wk )︂ kk ( u )  − ( m ∗ k 0)( u )<br>k =1<br><!-- End of picture text -->

_satisfies_ ∫︁0 _∞_<sup>_|Ew_(</sup><sup>_u_)</sup><sup>_| du ≤_1+2</sup> _K_<sup>_<u>∥w∥∞</u>_</sup> _, with_ 



<!-- Start of picture text -->
K<br>m ( u )  − ( m ∗ k 0)( u ) = K 1 ∑︂ αk ( w ) kk ( u ) +  Ew ( u ) ,<br>k =1<br>K<br>(1 +  γ 0) k 0( u )  − ( m ∗ k 0)( u ) = K 1 ∑︂(︁ βk ( w ) +  γ 0)︁ kk ( u ) +  Ew ( u )<br>k =1<br><!-- End of picture text -->

_for all γ_ 0 _∈_ R _and u ≥_ 0 _._ 

_Proof._ For each _k ∈_ [ _K_ ] and _u ≥_ 0, ∫︁0 _u_<sup>_kk_(</sup><sup>_v_)</sup><sup>_dv_= 1</sup><sup>_−e−αku_and</sup> ∫︁0 _∞_<sup>_e−αku du_=</sup><sup>_ρk−_1.Averaging over</sup> _k ∈_ [ _K_ ] gives ∫︁0 _u_<sup>_k_0(</sup><sup>_v_)</sup><sup>_dv_= 1</sup><sup>_−e_0(</sup><sup>_u_)and,since</sup><sup>_ρ ≥_4and</sup><sup>_K≥_2,</sup> ∫︁0 _∞_<sup>_e_0(</sup><sup>_u_)</sup><sup>_du_=</sup><sup>_<u>ρK</u>_</sup> _K_<sup>_−_1</sup> ∑︁ _Kr_ =0 _−_ 1<sup>_ρ−r<_</sup> 34 _K_<sup>_ρK−_1</sup><sup>_<ρK−_1.Weightingby</sup><sup>_wk≥_0with</sup> _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_wk_=1yields</sup><sup>_∥w∥∞≥_1,</sup><sup>_em_(</sup><sup>_u_)</sup><sup>_∈_(0</sup><sup>_,_1],</sup> <u>∫︁0</u> _u_<sup>_m_(</sup><sup>_v_)</sup><sup>_dv_= 1</sup><sup>_−em_(</sup><sup>_u_)</sup><sup>_∈_[0</sup><sup>_,_1],and</sup> ∫︁0 _∞_<sup>_em_(</sup><sup>_u_)</sup><sup>_du ≤∥w∥∞_</sup> ∫︁0 _∞_<sup>_e_0(</sup><sup>_u_)</sup><sup>_du < ∥w∥∞ρK−_1.</sup> For _i, j ∈_ [ _K_ ], ( _kk ∗ kk_ )( _u_ ) = _αk_<sup>2</sup><sup>_ue−αku≥_0integratesto1on[0</sup><sup>_, ∞_).For</sup><sup>_i̸_=</sup><sup>_j_,set</sup><sup>_r_:=</sup> min( _i, j_ ) _< s_ := max( _i, j_ ); by commutativity of convolution on [0 _, ∞_ ) and direct integration, 



<!-- Start of picture text -->
( ki∗kj )( u ) = αre −αr ( u−t ) αse −αst dt  = αrαs (︁ e −αsu −e −αru )︁ =  ks ( u )+ αs (︁ ks ( u ) −kr ( u ))︁ ,<br>∫︂0 u αr − αs αr − αs<br>2 αs 2<br>so<br>∫︁0 ∞ |ks ( u )  − ( ki ∗ kj )( u ) | du ≤ αr−αs = ρ s−r − 1 . Splitting off-diagonal pairs into i < j and j < i<br>gives K 1 2 ∑︁ i̸ = j wik max( i,j )( u ) = K 1 ∑︁ Kk =1 ( Wk− 1 + k K − 1 wk ) kk ( u ), whence<br><!-- End of picture text -->



<!-- Start of picture text -->
K<br>Ew ( u ) =  − K 12 ∑︂ wk ( kk ∗ kk )( u ) + K 12 ∑︂ wi (︁ k max( i,j )( u )  − ( ki ∗ kj )( u ))︁ .<br>k =1 i,j∈ [ K ]<br>i̸ = j<br><!-- End of picture text -->

For each _i ∈_ [ _K_ ] and _d ≥_ 1, at most two indices _j ∈_ [ _K_ ] have _|i − j|_ = _d_ , and _ρ_<sup>_d_</sup> _−_ 1 _≥_<sup><u>3</u></sup> 4<sup>_ρd_gives</sup> _ρ_<sup>_d_</sup> <u>2</u> _−_ 1<sup>_≤_</sup><sup><u>8</u></sup> 3<sup>_ρ−d_for</sup><sup>_ρ ≥_4.Integrating</sup><sup>_|Ew|_over[0</sup><sup>_, ∞_)yields</sup> 



<!-- Start of picture text -->
K ∞ 8<br>∫︂0 ∞ |Ew ( u ) | du ≤ K 1 + ∥w K ∥ 2 ∞ ∑︂ i =1 2 ∑︂ d =1 3 ρ−d = K 1 + 3( 16 ρ − ∥w 1) ∥∞ K < 1 + 2 K ∥w∥∞ ,<br><!-- End of picture text -->

<u>16</u> as 3( _ρ−_ 1)<sup>_≤_</sup><sup><u>16</u></sup> 9<sup>_<_2.Substituting</sup><sup>_Ew_into</sup><sup>_m −_(</sup><sup>_m ∗k_0)and(1 +</sup><sup>_γ_0)</sup><sup>_k_0</sup><sup>_−_(</sup><sup>_m ∗k_0)givesboth</sup> identities. 

18 

## **4 Gate-Conditioned Multi-Scale Volterra-to-3D Reduction** 

We now reduce any solution of the anchored<sup><u>1</u></sup> 5<sup>-kiteVolterrasystem</sup><sup>_V_1</sup><sup>_/_5(</sup><sup>_K, M_hor</sup><sup>_, ε_0;</sup><sup>_vR_)(Defini-</sup> tion 2.4) to a point ( _z, c_ 1 _, c_ 2) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]3whereanexplicitpiecewise-rationalfunctional</sup><sup>_H_(</sup><sup>_z, c_1</sup><sup>_, c_2)</sup> is nearly nonnegative. We split the _K_ scales at _K_ 0 :=<sup><u>2</u></sup> 3<sup>_K_intoafast</sup><sup>_head_[</sup><sup>_K_0]andaslow</sup><sup>_tail_</sup> _{K_ 0 +1 _, . . . , K}_ , separated by a buffered _gate scale K∗_ := _K_ 0 + _L_ buf . At each time _s_ , we evaluate the Volterra inequality at an active column _j∗_ ( _s_ ) attaining the column-payoff envelope _M_ 2( _s_ ) = _Y_<sup>˜︁</sup> _j∗_ ( _s_ )( _s_ ), weight the head by a gate function _f_ ( _AK∗_ ( _s_ )), and weight the tail by an inverse-square density _w_ ( _u_ ). Integrating over time, applying the Plancherel and scale-convolution bounds of Section 3 to decouple forward and adjoint convolutions, and maximizing over _X_ + _Y ≤_<sup><u>7</u></sup> 4<sup>reducesthetrajectory</sup> to a time-averaged one-dimensional functional; exact applications of the Fundamental Theorem of Calculus (FTC) then collapse the scale profile to ( _z, c_ 1 _, c_ 2) = ( _AK∗_ ( _v_ ) _, c_ 1( _v_ ) _, c_ 2( _v_ )) up to a head-variance term _E_ var, setting up the exact certification _H ≤−_ 30001<sup>inSection5.</sup> Define the gate function _f_ : [<sup><u>1</u></sup> 4<sup>_,_4]</sup><sup>_→_R(distinctfromtheregret</sup><sup>_f_(</sup><sup>_x, y_)ofSections1–2)and</sup> _λK,_ Λ : [<sup><u>1</u></sup> 4<sup>_,_4]2</sup><sup>_→_Rby</sup> 



<!-- Start of picture text -->
⎧⎪1 , z ∈ [︁ 41 ,  1 ]︁ ,<br>⎪<br>⎪ 4 z  + 1<br>f ( z ) := , z ∈ (1 ,  2] , (4.1)<br>⎨ 5<br>⎪<br>⎪⎪⎩ 95 , z ∈ (2 ,  4] ,<br>λK ( z, y ) := f ( z ) 1 , 8 z − 7 1 + min{︁1 , 4( y − z )+ , (4.2)<br>128 min { ( 8 )+}︂( }︁ )<br>Λ( z, y ) := 1 8 f ( z ) + 3( y  + f ( z ) z ) + ( y  + f ( z ) z 32  − 2 f ( z ))+ + 4( y − f ( z ) z )+<br>− 1<br>(4.3)<br>8 ( y − z )+  − 1 5 f ( z ) z  +  λK ( z, y ) .<br><!-- End of picture text -->

For _f_ 0 _∈_ [1 _,_ 2] and ( _c_ 1 _, c_ 2) _∈_ [ 4<sup><u>1</u></sup><sup>_,_4]2,define</sup><sup>_J_,</sup><sup>_J_mid,and</sup><sup>_F_by</sup> 



<!-- Start of picture text -->
J ( f 0; c 1 , c 2) := 3 + 3 (4.4)<br>16 ∫0︂ 2 / 3(︂ c 2 + f 0 c 21  − 2 f 0 2 f 0(1  − c 1) u )︂+ du,<br>J mid( f 0; c 1 , c 2) := ( c 2 + f 0 c 1  − 2 f 0)+ + 2( c 2  − f 0)+ + ( c 2  − f 0 c 1)+ , (4.5)<br>64<br>+ − 4( c 2 − f 0 c 1)2 +<br>F ( f 0; c 1 , c 2) := 1 8 f 0 c 1  − 1 8 c 2 + 3( c 2 +  f 0 c 1)2 + ( c 2 +  f 0 64 c 1 f  − 0 2 f 0)2<br>+  J ( f 0; c 1 , c 2) + 1 + − 1 1 − 1 2 , (4.6)<br>16 ( c 2  − c 1)2 10 f 0 c 2 10 c 2<br>for ( z, c 1 , c 2))  ∈ [ 1 4 ,  4]3,3,, define E var and H by<br>⎧⎪⎪min 5 5 − 1 , z ∈ [︁ 14 , 3 4 ]︁ and c 1 +  c 2 ≤ 2 ,<br>⎪⎪ { 1536 , 162 (︂ c 1 +2  c 2 4 )︂3+}︂<br>⎪ 5<br>E var( z ; c 1 , c 2) := ⎨⎪ 1536 , z ∈ [︁ 14 , 7 8 ]︁ and (︁ z > 4 3 or c 1 +  c 2 >  2 )︁ ,<br>⎪<br>⎪<br>⎪⎪⎩ 56144 f ( z ) , z ∈ (︁ 87 ,  4 ]︁ ,<br>(4.7)<br>H ( z, c 1 , c 2) :=  F (︁ f ( z ); c 1 , c 2)︁ − Λ( z, c 2)( c 1  − z )  − ( z − c 2) +  E var( z ; c 1 , c 2) . (4.8)<br>(︂ 18 − 80 1 c 2 )︂<br><!-- End of picture text -->

and for ( _z, c_ 1 _, c_ 2)) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]3,3,,define</sup><sup>_E_varand</sup><sup>_H_by</sup> 

19 

Proposition 4.1 connects the continuous-time Volterra system to the algebraic certification in Section 5: Part (1) provides the piecewise-linear upper bound _J ≤ J_ mid, and Part (2) converts any Volterra solution into a quantitative lower bound on _H_ at some point of [<sup><u>1</u></sup> 4<sup>_,_4]3.</sup> 

**Proposition 4.1** (Gate-Conditioned Multi-Scale Volterra-to-3D Exact FTC Reduction) **.** 

- _(1) For all f_ 0 _∈_ [1 _,_ 2] _and_ ( _c_ 1 _, c_ 2) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]2</sup><sup>_,J_(</sup><sup>_f_0;</sup><sup>_c_1</sup><sup>_, c_2)</sup><sup>_≤J_mid(</sup><sup>_f_0;</sup><sup>_c_1</sup><sup>_, c_2)</sup><sup>_._</sup> 

- _(2) Let K ∈_ 3Z _≥_ 10 _, L_ buf _≥_ 1 _, and M_ hor _≥_ 10 _be integers satisfying_ 12 _L_ buf _< K, and let ε_ 0 _∈_ (0 _,_ 1] _and vR ∈_ [<sup><u>1</u></sup> 5<sup>_,_1]</sup><sup>_.Iftheanchored_</sup><sup><u>1</u></sup> 5<sup>_-kiteVolterrasystemV_1</sup><sup>_/_5(</sup><sup>_K, M_hor</sup><sup>_, ε_0;</sup><sup>_vR_)</sup><sup>_ofDefinition2.4_</sup> _admits a solution, then there exists_ ( _z, c_ 1 _, c_ 2) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]3</sup><sup>_satisfying_</sup> 



<!-- Start of picture text -->
1 + ln  K<br>H ( z, c 1 , c 2)  ≥− 6 ε 0 + 360  ·  2 −M hor + 450  ·  64 −L buf + 600 + 800 L buf + 600 .<br>(︂ K √ K )<br><!-- End of picture text -->

_Proof._ Empty sums equal 0, **1** _E_ denotes the indicator of _E_ , and all measurability statements and integrals use Lebesgue measure. 

**Proof of (1).** Fix _f_ 0 _∈_ [1 _,_ 2] and ( _c_ 1 _, c_ 2) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]2.Thefunction</sup><sup>_D_</sup> _f_<sup>const</sup> 0 ( _u_ ; _c_ 1 _, c_ 2) :=<sup>_c_</sup><sup><u>2+</u></sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_c_</sup> 2<sup><u>1</u></sup><sup>_−_2</sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup> + <u>32</u><sup>_f_0(1</sup><sup>_−c_1)</sup><sup>_u_isaffineon[0</sup><sup>_,_</sup><sup><u>2</u></sup> 3<sup>]withvalues</sup><sup>_A_:=</sup><sup>_c_</sup><sup><u>2+</u></sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup> 2<sup>_c_</sup><sup><u>1</u></sup><sup>_−_2</sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup> at _u_ = 0, _M∗_ :=<sup>_c_</sup><sup><u>2</u></sup><sup>_−_</sup> 2<sup>_<u>f</u>_</sup><sup><u>0</u></sup> at _u_ =<sup><u>1</u></sup> 3<sup>,and</sup> _B_ :=<sup>_c_</sup><sup><u>2</u></sup><sup>_−f_</sup><sup><u>0</u></sup><sup>_c_</sup><sup><u>1</u></sup> at _u_ =<sup><u>2</u></sup> 2 3<sup>.Byconvexityof</sup><sup>_y↦→y_+appliedon[0</sup><sup>_,_</sup> 3<sup><u>1</u>]and[</sup><sup><u>1</u></sup> 3<sup>_,_</sup><sup><u>2</u></sup> 3<sup>]separately,</sup> 



<!-- Start of picture text -->
J ( f 0; c 1 , c 2) = 3 Df const 0 ( u ; c 1 , c 2)+  du  + 3 Df const 0 ( u ; c 1 , c 2)+  du<br>16 ∫︂01 / 3 16 ∫︂1 / 23 / 3<br>≤ 16 3 · 1 6 ( A + + 2 M∗ + +  B +) =  J mid( f 0; c 1 , c 2) .<br><!-- End of picture text -->

**Step 1: Regularity estimates and the active-column selector.** We now prove (2). Define the tail density _w_ ( _u_ ) := <u>3</u> 3<sup>_,_1],whichissmoothandstrictlyincreasingwith</sup><sup>_w_(</sup><sup><u>2</u></sup> 3<sup>) =</sup> 4<sup><u>3</u>,</sup> 16(1 _−_ 4<sup><u>3</u></sup><sup>_u_)2on[</sup><sup><u>2</u></sup> _w_ (1) = 3, ∫︁21 _/_ 3<sup>_w_(</sup><sup>_u_)</sup><sup>_du_=</sup> [︁ 4(1 _−_ <u>1</u><sup><u>3</u></sup> 4<sup>_u_)</sup> ]︁12 _/_ 3<sup>=</sup> 2<sup><u>1</u>, and 0</sup><sup>_< w′_(</sup><sup>_u_) =</sup> 32(1 _−_ <u>9</u><sup><u>3</u></sup> 4<sup>_u_)3</sup><sup>_≤_18.Define</sup><sup>_θ_: [</sup> 4<sup><u>1</u></sup><sup>_,_4]</sup><sup>_→_[0</sup><sup>_,_</sup><sup><u>1</u></sup> 2<sup>]</sup> by _θ_ ( _z_ ) := 0 on [<sup><u>1</u></sup> 4<sup>_,_</sup> 4<sup><u>3</u>],</sup><sup>_θ_(</sup><sup>_z_) := 4(</sup><sup>_z −_</sup><sup><u>3</u></sup> 4<sup>)on(</sup><sup><u>3</u></sup> 4<sup>_,_</sup><sup><u>7</u></sup> 8<sup>],and</sup><sup>_θ_(</sup><sup>_z_) :=</sup> 2<sup><u>1</u>on(</sup><sup><u>7</u></sup> 8<sup>_,_4];set</sup><sup>_ψ_(</sup><sup>_y_) :=</sup> 4<sup><u>1</u></sup><sup>_−_</sup> 40<sup><u>1</u></sup><sup>_y_and</sup> 



<!-- Start of picture text -->
Ψ ′ sm ( z ; f 0 , y ) := 1 8 f 0 + 3( y  + f 0 z ) + ( y  + f 0 z 32  − 2 f 0)+ + 4( y − f 0 z )+ − 1 8 ( y − z )+  − 1 5 f 0 z,<br><!-- End of picture text -->

- so Λ( _z, y_ ) = Ψ<sup>_′_</sup> sm<sup>(</sup><sup>_z_;</sup><sup>_f_(</sup><sup>_z_)</sup><sup>_, y_) +</sup><sup>_λK_(</sup><sup>_z, y_).On[</sup><sup><u>1</u></sup> 4<sup>_,_4](resp.[</sup><sup><u>1</u></sup> 4<sup>_,_4]2),werecordfourbounds:</sup>  _f ∈_ [1 _,_<sup><u>9</u></sup> 5<sup>]is</sup><sup><u>4</u></sup> 5<sup>-Lipschitz,so</sup><sup>_|f_(</sup><sup>_z_1)</sup><sup>_z_1</sup><sup>_−f_(</sup><sup>_z_2)</sup><sup>_z_2</sup><sup>_| ≤_(4</sup><sup>_·_</sup><sup><u>4</u></sup> 5<sup>+</sup><sup><u>9</u></sup> 5<sup>)</sup><sup>_|z_1</sup><sup>_−z_2</sup><sup>_|_= 5</sup><sup>_|z_1</sup><sup>_−z_2</sup><sup>_|_.</sup>  _θ_ is 4-Lipschitz; off _{_<sup><u>3</u></sup> 4<sup>_,_</sup><sup><u>7</u></sup> 8<sup>_,_1</sup><sup>_,_2</sup><sup>_}_,(</sup><sup>_θf_)</sup><sup>_′_(</sup><sup>_z_)equals4on(</sup> 4<sup><u>3</u></sup><sup>_,_</sup><sup><u>7</u></sup> 8<sup>),</sup><sup><u>2</u></sup> 5<sup>on(1</sup><sup>_,_2),and0elsewhere,so</sup> _θf ∈_ [0 _,_ 10<sup><u>9</u>]is4-Lipschitz.</sup> 

-  _ψ ∈_ [ 20<sup><u>3</u></sup><sup>_,_</sup> 160<sup><u>39</u>]satisfies</sup><sup>_|ψ_(</sup><sup>_y_)</sup><sup>_| ≤_</sup><sup><u>1</u></sup> 4<sup>andis</sup> 401<sup>-Lipschitz.</sup> 

-  Since _y_ + _f_ ( _z_ ) _z ≤_<sup><u>56</u></sup> 5<sup>,(</sup><sup>_y_+</sup><sup>_f_(</sup><sup>_z_)</sup><sup>_z −_2</sup><sup>_f_(</sup><sup>_z_))+</sup><sup>_≤_</sup><sup><u>38</u></sup> 5<sup>,(</sup><sup>_y −f_(</sup><sup>_z_)</sup><sup>_z_)+</sup><sup>_≤_</sup><sup><u>15</u></sup> 4<sup>,and(</sup><sup>_y −z_)+</sup><sup>_≤_</sup><sup><u>15</u></sup> 4<sup>,wehave</sup> _|_ Ψ<sup>_′_</sup> sm<sup>(</sup><sup>_z_;</sup><sup>_f_(</sup><sup>_z_)</sup><sup>_, y_)</sup><sup>_| ≤_</sup> 40<sup><u>9</u>+3(56</sup><sup>_<u>/</u>_5)+</sup> 32<sup>38</sup><sup>_<u>/</u>_5+15</sup> +<sup><u>15</u></sup> 32<sup>+</sup><sup><u>36</u></sup> 25<sup>=</sup><sup><u>389</u></sup> 100<sup>_<_4 and 0</sup><sup>_≤λK_(</sup><sup>_z, y_)</sup><sup>_≤_9</sup> 128<sup>_<u>/</u>_5</sup><sup>_·_2 =</sup> 3209<sup>_<_1,</sup> giving _|_ Λ( _z, y_ ) _| ≤_ 5. Factoring _λK_ ( _z, y_ ) =<sup>_<u>f</u>_</sup> 128<sup><u>(</u></sup><sup>_z_</sup><sup><u>)</u></sup><sup>_m_1(</sup><sup>_z_)</sup><sup>_m_2(</sup><sup>_z, y_) with</sup><sup>_m_1(</sup><sup>_z_) := min</sup><sup>_{_1</sup><sup>_,_8(</sup><sup>_z −_</sup><sup><u>7</u></sup> 8<sup>)+</sup><sup>_} ∈_</sup> [0 _,_ 1] (8-Lipschitz) and _m_ 2( _z, y_ ) := 1 + min _{_ 1 _,_ 4( _y − z_ )+ _} ∈_ [1 _,_ 2] (4-Lipschitz in each argument), and using that _u ↦→ u_ + is 1-Lipschitz, we obtain _|_ Ψ<sup>_′_</sup> sm<sup>(</sup><sup>_z_1;</sup><sup>_f_(</sup><sup>_z_1)</sup><sup>_, y_1)</sup><sup>_−_Ψ</sup><sup>_′_</sup> sm<sup>(</sup><sup>_z_2;</sup><sup>_f_(</sup><sup>_z_2)</sup><sup>_, y_2)</sup><sup>_|≤_</sup> <u>10140</u><sup>_|z_1</sup><sup>_−z_2</sup><sup>_|_+</sup><sup><u>3</u></sup> 8<sup>_|y_1</sup><sup>_−y_2</sup><sup>_|_and</sup><sup>_|λK_(</sup><sup>_z_1</sup><sup>_, y_1)</sup><sup>_−λK_(</sup><sup>_z_2</sup><sup>_, y_2)</sup><sup>_| ≤_</sup> 160<sup><u>47</u></sup><sup>_|z_1</sup><sup>_−z_2</sup><sup>_|_+</sup> 1609<sup>_|y_1</sup><sup>_−y_2</sup><sup>_|_.Adding yields</sup> _|_ Λ( _z_ 1 _, y_ 1) _−_ Λ( _z_ 2 _, y_ 2) _| ≤_ 4( _|z_ 1 _− z_ 2 _|_ + _|y_ 1 _− y_ 2 _|_ ). 

20 

Let ( _n,_ ( _rj, cj, pj,_ 0 _, qj,_ 0) _j∈_ [ _n_ ] _, a,_ ( _Xj, Yj_ ) _j∈_ [ _n_ ]) solve _V_ 1 _/_ 5( _K, M_ hor _, ε_ 0; _vR_ ) on [0 _, S_ ], where _S_ := 2<sup>_M_hor</sup> _·_ 64<sup>_K−_1</sup> , _αk_ := 64<sup>_−_(</sup><sup>_k−_1)</sup> , _kk_ ( _u_ ) := _αke_<sup>_−αku_</sup> , _k_ 0 := _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_kk_,and</sup><sup>_e_0(</sup><sup>_u_):=</sup> _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_e−αku_.</sup> Since _αk ∈_ (0 _,_ 1], we have _e_ 0( _τ_ ) _∈_ (0 _,_ 1], _−e_<sup>_′_</sup> 0<sup>(</sup><sup>_τ_)=</sup><sup>_k_0(</sup><sup>_τ_)</sup><sup>_≤_1,and</sup> ∫︁0 _τ_<sup>_k_0=1</sup><sup>_−e_0(</sup><sup>_τ_),so</sup> _X_ ¯ _j, Y_ ¯ _j, X_ ˜︁ _j, Y_<sup>˜︁</sup> _j, M_ 2 take values in [0 _,_ 1]. Because _k_ 0 is nonnegative and nonincreasing, for 0 _≤ τ_ 1 _< τ_ 2 _≤ S_ , 



<!-- Start of picture text -->
|Y ¯ j ( τ 2) − Y ¯ j ( τ 1) | ≤|e 0( τ 2) − e 0( τ 1) | + k 0( τ 2  − v )  dv + (︁ k 0( τ 1  − v ) − k 0( τ 2  − v ))︁ dv ≤ 3( τ 2  − τ 1) ,<br>∫︂ τ 1 τ 2 ∫︂0 τ 1<br><!-- End of picture text -->

and likewise for _X_<sup>¯</sup> _j_ ; hence _X_<sup>¯</sup> _j, Y_<sup>¯</sup> _j, X_<sup>˜︁</sup> _j, Y_<sup>˜︁</sup> _j, M_ 2 are continuous on [0 _, S_ ]. Set _j∗_ ( _s_ ) := min _{j ∈_ [ _n_ ] : _Y_ ˜︁ _j_ ( _s_ ) = _M_ 2( _s_ ) _}_ . Then _Y_ ˜︁ _j∗_ ( _s_ )( _s_ ) = _M_ 2( _s_ ), each level set _Ej_ := _{s ∈_ [0 _, S_ ] : _j∗_ ( _s_ ) = _j}_ is Borel measurable, and _Xj∗_ ( _s_ )( _τ_ ) =<sup>∑︁</sup><sup>_n_</sup> _j_ =1<sup>**1**</sup><sup>_E_</sup> _j_<sup>(</sup><sup>_s_)</sup><sup>_Xj_(</sup><sup>_τ_),</sup><sup>_Yj_</sup> _∗_<sup>(</sup><sup>_s_)(</sup><sup>_τ_)=∑︁</sup><sup>_n_</sup> _j_ =1<sup>**1**</sup><sup>_E_</sup> _j_<sup>(</sup><sup>_s_)</sup><sup>_Yj_(</sup><sup>_τ_),andallindexed</sup> quantities are measurable. 

**Step 2: Scale partition, buffered filters, and telescoping bounds.** Set _K_ 0 :=<sup><u>2</u></sup> 3<sup>_K∈_</sup> Z _≥_ 20 and _K∗_ := _K_ 0 + _L_ buf . Since _L_ buf _≥_ 1 and 12 _L_ buf _< K_ , we have _K_ 0 + 1 _≤ K∗_ and _K∗_ + _L_ buf = _K_ 0 + 2 _L_ buf _< K_ , so _{K∗_ + _L_ buf _, . . . , K}_ is nonempty. For _k ∈{K_ 0 + 1 _, . . . , K}_ , define _wk_ := _K_ ∫︁( _k/Kk−_ 1) _/K_<sup>_w_(</sup><sup>_u_)</sup><sup>_du_=</sup> 16(1 _−_ 4<sup><u>3</u></sup> _K_<sup>_<u>k</u>_)(1</sup> <u>3</u><sup>_−_3(</sup> 4<sup>_k_</sup> _K_<sup>_−_1)</sup> )<sup>_∈_(</sup> 4<sup><u>3</u></sup><sup>_,_3),so</sup> _K_ <u>1</u> ∑︁ _rk_ = _K_ 0+1<sup>_wk_=</sup> 4(1 _−_ <u>14</u><sup><u>3</u></sup> _K_<sup>_<u>r</u>_)</sup><sup>_−_</sup> 2<sup><u>1</u>for</sup> _r ∈{K_ 0 _, . . . , K}_ and _K_ <u>1</u> ∑︁ _Kk_ = _K_ 0+1<sup>_wk_=</sup> 2<sup><u>1</u>.</sup> Set _µa_ := _S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_a_(</sup><sup>_u_)</sup><sup>_du ∈_[</sup> 4<sup><u>1</u></sup><sup>_,_4]andlet</sup><sup>_Ak, Bk_bethescalefiltersofLemma3.2.Since</sup><sup>_K≥_30</sup> and _M_ hor _≥_ 10, Lemma 3.2(1)–(2) apply and _αrS_ = 2<sup>_M_hor</sup> _·_ 64<sup>_K−r_</sup> _≥_ 2<sup>_M_hor</sup> for all _r ∈_ [ _K_ ]. Define _cv_ : (0 _,_ 1] _→_ [<sup><u>1</u></sup> 4<sup>_,_4]by</sup><sup>_cv_(</sup><sup>_u_) :=</sup><sup>_Ar_(</sup><sup>_v_)on(</sup><sup>_<u>r</u>_</sup> _K_<sup>_−_</sup><sup><u>1</u></sup><sup>_,_</sup> _K_<sup>_<u>r</u>_],andset</sup> 



<!-- Start of picture text -->
K 0 K<br>c 1( v ) := 3 2 ∫︂02 / 3 cv ( u )  du  = K 1 0 ∑︂ k =1 Ak ( v ) , c 2( v ) := 2 ∫︂2 / 13 w ( u ) cv ( u )  du  = K 2 k =∑︂ K 0+1 wkAk ( v ) ,<br>K K<br>1<br>W buf := ∑︂ wk >  0 , c buf 2 ( v ) := ∑︂ wkAk ( v ) .<br>W buf<br>k = K∗ + L buf k = K∗ + L buf<br><!-- End of picture text -->

With _W_ miss := _K_ <u>2</u> ∑︁ _Kk_ = _∗K_ + _L_ 0+1buf _−_ 1 _wk_ = 1 _− K_<sup><u>2</u></sup><sup>_W_buf</sup><sup>_<_12</sup><sup>_L_</sup> _K_<sup><u>buf</u></sup> (2 _L_ buf _−_ 1 summands _<_ 3), we have _|c_ 2( _v_ ) _− c_<sup>buf</sup> 2 ( _v_ ) _| ≤_ 4 _W_ miss _≤_<sup>48</sup><sup>_L_</sup> _K_<sup><u>buf</u></sup> , and _c_<sup>buf</sup> 2 is (4 _·_ 64<sup>_−L_buf</sup> _αK∗_ )-Lipschitz on [0 _, S_ ]. Define _gk_ ( _v_ ) := <u>34</u><sup>_f_(</sup><sup>_AK∗_(</sup><sup>_v_))for</sup><sup>_k∈_[</sup><sup>_K_0]and</sup><sup>_gk_(</sup><sup>_v_):=</sup><sup>_wk_for</sup><sup>_k∈{K_0+ 1</sup><sup>_, . . . , K}_.Usinguniformpartitions</sup> _vi_ := _iS/N_ grid (0 _≤ i ≤ N_ grid, for integers _N_ grid _≥_ 1), we establish three telescoping bounds: (a) _Gate vs. head._ Let _H_ : [<sup><u>1</u></sup> 4<sup>_,_4]2</sup><sup>_→_[</sup><sup>_−MH, MH_]satisfy</sup><sup>_|H_(</sup><sup>_z_1</sup><sup>_, y_1)</sup><sup>_−H_(</sup><sup>_z_2</sup><sup>_, y_2)</sup><sup>_|≤LH_(</sup><sup>_|z_1</sup><sup>_−_</sup> _z_ 2 _|_ + _|y_ 1 _− y_ 2 _|_ ). Write _g_ 1 := _AK∗_ , _g_ 2 := _c_<sup>buf</sup> 2 , and _H_<sup>˜︁</sup> ( _z, y_ ) := ∫︁1 _z/_ 4<sup>_H_(</sup><sup>_t, y_)</sup><sup>_dt_,so</sup><sup>_|H_˜︁</sup><sup>_|≤_</sup> 4 _MH_ and _|H_<sup>˜︁</sup> ( _z, y_ 1) _− H_<sup>˜︁</sup> ( _z, y_ 2) _| ≤_ 4 _LH |y_ 1 _− y_ 2 _|_ . Telescoping via the chain rule and FTC [6], _H_ ˜︁ ( _g_ 1( _vi_ ) _, g_ 2( _vi_ )) _−H_ ˜︁ ( _g_ 1( _vi−_ 1) _, g_ 2( _vi−_ 1)) = ∫︁ _vvii−_ 1<sup>_H_(</sup><sup>_g_1(</sup><sup>_v_)</sup><sup>_, g_2(</sup><sup>_vi−_1))</sup><sup>_g_</sup> 1<sup>_′_(</sup><sup>_v_)</sup><sup>_dv_+[</sup><sup>_H_˜︁(</sup><sup>_g_1(</sup><sup>_vi_)</sup><sup>_, g_2(</sup><sup>_vi_))</sup><sup>_−_</sup> _H_ ˜︁ ( _g_ 1( _vi_ ) _, g_ 2( _vi−_ 1))], bounding the step variation by 16 _LH ·_ 64<sup>_−L_</sup> buf _αK∗_ ( _vi − vi−_ 1), summing over _i ∈_ [ _N_ grid], letting _N_ grid _→∞_ , and dividing by _αK∗S ≥_ 2<sup>_M_hor</sup> gives _| S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_H_(</sup><sup>_g_1</sup><sup>_, g_2)(</sup><sup>_a−AK∗_)</sup><sup>_| ≤_</sup> 8 _MH_ 2<sup>_−M_hor</sup> + 16 _LH ·_ 64<sup>_−L_buf</sup> . For _k ∈_ [ _K_ 0], _αK∗/αk ≤_ 64<sup>_−L_buf</sup> ; telescoping _H_ ( _g_ 1 _, g_ 2) _Ak_ on ( _vi_ ) (boundary _≤_ 8 _MH_ , step variation _≤_ 32 _LH αK∗_ ( _vi − vi−_ 1)), letting _N_ grid _→∞_ , and dividing by _αkS ≥_ 2<sup>_M_hor</sup> gives _| S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_H_(</sup><sup>_g_1</sup><sup>_, g_2)(</sup><sup>_a −Ak_)</sup><sup>_| ≤_8</sup><sup>_MH_2</sup><sup>_−M_hor + 32</sup><sup>_LH ·_64</sup><sup>_−L_buf.Subtractingyields,</sup> for every _k ∈_ [ _K_ 0], 



<!-- Start of picture text -->
1<br>S ∫︂0 S H (︁ AK∗ ( v ) , c 2 buf ( v ))︁(︁ Ak ( v )  − AK∗ ( v ))︁ dv ⃓ ⃓ ≤ 16 MH 2 −M hor + 48 LH ·  64 −L buf .<br><!-- End of picture text -->

21 

- (b) _Far tail vs. gate._ Let _ϕ_ : [<sup><u>1</u></sup> 4<sup>_,_4]</sup><sup>_→_[</sup><sup>_−Mϕ, Mϕ_]be</sup><sup>_Lϕ_-Lipschitzand</sup><sup>_k∈{K∗_+</sup><sup>_L_buf</sup><sup>_, . . . , K}_,so</sup> _αk/αK∗ ≤_ 64<sup>_−L_buf</sup> . With _ϕ_<sup>˜︁</sup> ( _y_ ) := ∫︁1 _y/_ 4<sup>_ϕ_(</sup><sup>_t_)</sup><sup>_dt_,FTCgives</sup><sup>_|_</sup> _S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_ϕ_(</sup><sup>_Ak_)(</sup><sup>_a −Ak_)</sup><sup>_|≤_4</sup><sup>_Mϕ_2</sup><sup>_−M_hor,</sup> while telescoping _ϕ_ ( _Ak_ ) _AK∗_ (boundary _≤_ 8 _Mϕ_ , step variation _≤_ 16 _Lϕαk_ ( _vi − vi−_ 1)) gives _| S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_ϕ_(</sup><sup>_Ak_)(</sup><sup>_a −AK∗_)</sup><sup>_| ≤_8</sup><sup>_Mϕ_2</sup><sup>_−M_hor+ 16</sup><sup>_Lϕ ·_64</sup><sup>_−L_buf.Subtractingyields</sup><sup>_|_</sup> _S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_ϕ_(</sup><sup>_Ak_)(</sup><sup>_AK∗−_</sup> _Ak_ ) _| ≤_ 12 _Mϕ_ 2<sup>_−M_hor</sup> + 16 _Lϕ ·_ 64<sup>_−L_buf</sup> . 

- (c) _Weighted moments._ For _k > K_ 0, _gk_ = _wk ∈_ (<sup><u>3</u></sup> 4<sup>_,_3)isconstant,soLemma3.2(1)gives</sup> _| S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_gk_(</sup><sup>_a −Ak_)</sup><sup>_|≤_12</sup><sup>_·_2</sup><sup>_−M_horand(</sup><sup>_A_</sup> _k_<sup>2)</sup><sup>_′_=2</sup><sup>_αk_(</sup><sup>_aAk −A_2</sup> _k_<sup>)a.e.gives</sup><sup>_|_</sup> _S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_gk_(</sup><sup>_aAk −A_</sup> _k_<sup>2)</sup><sup>_|≤_</sup> 24 _·_ 2<sup>_−M_hor</sup> . For _k ∈_ [ _K_ 0], _gk_ =<sup><u>3</u></sup> 4<sup>_f_(</sup><sup>_AK∗_)</sup><sup>_∈_[</sup><sup><u>3</u></sup> 4<sup>_,_</sup><sup><u>3</u></sup> 2<sup>]is3</sup><sup>_αK∗_-Lipschitzand</sup><sup>_αK∗/αk≤_64</sup><sup>_−L_buf;</sup> telescoping _gkAk_ (boundary _≤_ 12, step variation _≤_ 12 _αK∗_ ( _vi − vi−_ 1)) and<sup><u>1</u></sup> 2<sup>_gkA_</sup> _k_<sup>2(boundary</sup> _≤_ 24, step variation _≤_ 24 _αK∗_ ( _vi − vi−_ 1)) yields, for every _k ∈_ [ _K_ ], 



<!-- Start of picture text -->
1 1<br>S ∫︂0 S gk ( a−Ak ) ⃓ ⃓ ≤ 12 · 2 −M hor +12 · 64 −L buf , S ∫︂0 S gk ( aAk −A 2 k ) ⃓ ⃓ ≤ 24 · 2 −M hor +24 · 64 −L buf .<br><!-- End of picture text -->

**Step 3: Gate-conditioned Volterra integration and kernel decoupling.** Note _gk_ ( _s_ ) _∈_ [<sup><u>3</u></sup> 4<sup>_,_3]and</sup><sup>_g_¯tot(</sup><sup>_s_):=</sup> _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_gk_(</sup><sup>_s_)=</sup> <u>12</u><sup>_f_(</sup><sup>_AK∗_(</sup><sup>_s_))+</sup><sup><u>1</u></sup> 2<sup>_∈_[1</sup><sup>_,_</sup> 5<sup><u>7</u>]</sup><sup>_⊂_[1</sup><sup>_,_</sup> 2<sup><u>3</u>].</sup> Define _W_ ( _s, τ_ ) := _a_ ( _s_ ) _K_<sup><u>1</u></sup> ∑︁ _Kk_ =1<sup>_gk_(</sup><sup>_s_)</sup><sup>_kk_(</sup><sup>_s −τ_)</sup><sup>_≥_0for0</sup><sup>_≤τ≤s≤S_,so</sup> ∫︁0 _s_<sup>_W_(</sup><sup>_s, τ_)</sup><sup>_dτ≤a_(</sup><sup>_s_)</sup><sup>_g_¯tot(</sup><sup>_s_)</sup><sup>_≤_6.Eval-</sup> uate condition (2) of Definition 2.4 at ( _τ, j∗_ ( _s_ )), use _rj∗_ ( _s_ ) _≥ vR ≥_ 5<sup><u>1</u>so</sup><sup><u>1</u></sup> 4<sup>_rj_</sup> _∗_<sup>(</sup><sup>_s_) +</sup> 5<sup><u>1</u></sup><sup>_≥_</sup> 4<sup><u>1</u>,multiplyby</sup> _W_ ( _s, τ_ ), integrate over 0 _≤ τ ≤ s ≤ S_ , and divide by _S_ to obtain 



<!-- Start of picture text -->
IX +  IM 2 − IY ≥ I lin +  I quad  − 6 ε 0 , (4.9)<br><!-- End of picture text -->

where 



<!-- Start of picture text -->
IX := S 1 ∫︂0 S ∫︂0 s W ( s, τ )(︂ Xj∗ ( s )( τ )  − 3 4 X ¯ j∗ ( s )( τ ))︂ dτ ds,<br>IY := S 1 ∫︂0 S ∫︂0 s W ( s, τ )  a ( τ )(︂ 14 cj∗ ( s ) + 3 4 Y ¯ j∗ ( s )( τ ))︂ dτ ds,<br>IM 2 := 1 W ( s, τ )  a ( τ ) M 2( τ )  dτ ds,<br>S ∫︂0 S ∫︂0 s<br><!-- End of picture text -->

_I_ lin := 41 _S_ ∫︁0 _S_ ∫︁0 _s_<sup>_W_(</sup><sup>_s, τ_)</sup><sup>_dτ ds_,and</sup><sup>_I_quad:=</sup> 51 _S_ ∫︁0 _S_ ∫︁0 _s_<sup>_W_(</sup><sup>_s, τ_)</sup><sup>_a_(</sup><sup>_τ_)</sup><sup>_dτ ds_.Wehave</sup> _S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_e−αks ds≤_</sup> 2<sup>_−M_hor</sup> , and Lemma 3.1(1) gives _S_ <u>1</u> ∫︁0 _S_<sup>_e_0(</sup><sup>_s_)</sup><sup>_ds≤_2</sup><sup>_−M_hor.</sup> Using ∫︁0 _s_<sup>_kk_(</sup><sup>_s−τ_)</sup><sup>_dτ_=1</sup><sup>_−e−αks_,</sup> <u>∫︁0</u> _s_<sup>_kk_(</sup><sup>_s −τ_)</sup><sup>_a_(</sup><sup>_τ_)</sup><sup>_dτ_=</sup><sup>_Ak_(</sup><sup>_s_)</sup><sup>_−e−αksµa_,andStep2(c)(with</sup> 4<sup><u>1</u></sup><sup>_agk≤_3,</sup><sup><u>1</u></sup> 5<sup>_agkµa≤_</sup><sup><u>48</u></sup> 5<sup>,</sup><sup><u>48</u></sup> 5<sup>+</sup><sup><u>24</u></sup> 5<sup>_<_15,</sup> <u>245</u><sup>_<_5)yields</sup> 



<!-- Start of picture text -->
K<br>I lin ≥ 4 1 S ∫︂0 S K 1 ∑︂ gk ( v ) Ak ( v )  dv − 6  ·  2 −M hor − 3  ·  64 −L buf ,<br>k =1<br>K<br>1<br>I quad ≥ 5 1 S ∫︂0 S K ∑︂ gk ( v ) Ak ( v ) 2 dv − 15  ·  2 −M hor − 5  ·  64 −L buf .<br>k =1<br><!-- End of picture text -->

In _IM_ 2 = _S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_a_(</sup><sup>_τ_)</sup><sup>_M_2(</sup><sup>_τ_)</sup> (︁ _K_ <u>1</u> ∑︁ _Kk_ =1 ∫︁ _τS_<sup>_a_(</sup><sup>_s_)</sup><sup>_gk_(</sup><sup>_s_)</sup><sup>_kk_(</sup><sup>_s−τ_)</sup><sup>_ds_</sup> )︁ _dτ_ , replacing _gk_ ( _s_ ) by _gk_ ( _τ_ ) adds at most 48 _·_ 64<sup>_−L_buf</sup> (as _gk_ is 3 _αK∗_ -Lipschitz for _k ∈_ [ _K_ 0] and constant for _k > K_ 0, with _a_ ( _τ_ ) _M_ 2( _τ_ <u>)</u> _≤_ 4), <u>1+ln</u> _<u>K</u>_ and replacing _Bk_ ( _τ_ ) by _Ak_ ( _τ_ ) via Lemma 3.2(2) (with _aM_ 2 _gk ≤_ 12) adds at most 264 ~~√~~ _K_ + 48 _·_ 2<sup>_−M_hor</sup> . Renaming _τ ↦→ s_ , substituting _M_ 2( _s_ ) =<sup><u>1</u></sup> 4<sup>_cj_</sup> _∗_<sup>(</sup><sup>_s_)+</sup><sup><u>3</u></sup> 4<sup>_Y_¯</sup><sup>_j_</sup> _∗_<sup>(</sup><sup>_s_)(</sup><sup>_s_),andcombiningwith</sup> 

22 

_IX − IY_ cancels the _cj∗_ ( _s_ ) terms up to 41 _S_ ∫︁0 _S_<sup>_a_(</sup><sup>_s_)</sup><sup>_cj∗_(</sup><sup>_s_)</sup> _K_ <u>1</u> ∑︁ _Kk_ =1<sup>_gk_(</sup><sup>_s_)</sup><sup>_e−αksµa ds≤_12</sup><sup>_·_2</sup><sup>_−M_hor;the</sup> initial terms in _IX_ and _−IY_ are nonpositive and dropped, while the _qj∗_ ( _s_ ) _,_ 0 term in _IM_ 2 is at most <u>34</u><sup>_·_4(4</sup><sup>_·_</sup><sup><u>3</u></sup> 2<sup>)</sup> _S_<sup><u>1</u></sup> ∫︁0 _S_<sup>_e_0</sup><sup>_≤_18</sup><sup>_·_2</sup><sup>_−M_hor.Tonelli’stheorem[6]gives</sup> 



<!-- Start of picture text -->
IX +  IM 2 − IY ≤ 1 (︁ KX ( s, v ) Xj∗ ( s )( v ) +  KY  ( s, v ) Yj∗ ( s )( v ))︁ dv ds<br>S ∫︂0 S ∫︂0 s<br>1 + ln  K<br>+ 78  ·  2 −M hor + 48  ·  64 −L buf + 264 √ K ,<br><!-- End of picture text -->

where, with _Ik,r_ ( _s, v_ ) := ∫︁ _vs_<sup>_kk_(</sup><sup>_s −τ_)</sup><sup>_a_(</sup><sup>_τ_)</sup><sup>_kr_(</sup><sup>_τ−v_)</sup><sup>_dτ_,</sup> 



<!-- Start of picture text -->
K K<br>1 1<br>KX ( s, v ) :=  a ( s ) K ∑︂ gk ( s ) kk ( s − v )  − 3 4 K ∑︂ gk ( s )( kk ∗ k 0)( s − v ) ,<br>[︄ k =1 k =1 ]︄<br>K K K<br>KY  ( s, v ) := 3 4 a ( s ) K ∑︂ gk ( s ) Ak ( s ))︂ k 0( s − v )  − K 12 ∑︂ ∑︂ gk ( s ) Ik,r ( s, v ) .<br>[︄(︂ 1 k =1 k =1 r =1 ]︄<br><!-- End of picture text -->

_Decoupling KX ._ Applying Lemma 3.3 ( _ρ_ = 64) to _w_ ˜ _k_<sup>(</sup><sup>_s_)</sup> := _gk_ ( _s_ ) _/g_ ¯tot( _s_ ) ( _∥w_ ˜<sup>(</sup><sup>_s_)</sup> _∥∞ ≤_ 3) and multiplying by _g_ ¯tot( _s_ ) _≤_<sup><u>3</u></sup> 2<sup>yields</sup><sup>_KX_(</sup><sup>_s, v_) =</sup><sup>_a_(</sup><sup>_s_)</sup> _K_<sup><u>1</u></sup> ∑︁ _Kr_ =1<sup>_ηr_(</sup><sup>_s_)</sup><sup>_kr_(</sup><sup>_s −v_) +</sup><sup><u>3</u></sup> 4<sup>_a_(</sup><sup>_s_)</sup><sup>_EX_(</sup><sup>_s, s −v_)with</sup> ∫︁0 _∞_<sup>_|EX_(</sup><sup>_s, u_)</sup><sup>_| du ≤_</sup> 2<sup><u>21</u></sup> _K_<sup>(contributing</sup><sup>_≤_</sup> 2<sup><u>63</u></sup> _K_<sup>_<_</sup><sup><u>32</u></sup> _K_<sup>), where</sup><sup>_ηr_(</sup><sup>_s_) :=</sup><sup>_gr_(</sup><sup>_s_)</sup><sup>_−_</sup><sup><u>3</u></sup> 4<sup>(</sup> _K_<sup><u>1</u></sup> ∑︁ _rk−_ =11<sup>_gk_(</sup><sup>_s_)+</sup><sup>_<u>r</u>_</sup> _K_<sup>_−_</sup><sup><u>1</u></sup><sup>_gr_(</sup><sup>_s_)).</sup> For _r ∈_ [ _K_ 0], _ηr_ ( _s_ ) =<sup><u>3</u></sup> 4<sup>_f_(</sup><sup>_AK∗_(</sup><sup>_s_))(1</sup><sup>_−_3(</sup> 2<sup>_r_</sup> _K_<sup>_−_1))</sup><sup>_≥_0is3</sup><sup>_αK∗_-Lipschitz,soshifting</sup><sup>_ηr_(</sup><sup>_s_)to</sup><sup>_ηr_(</sup><sup>_v_)adds</sup> at most 12 _·_ 64<sup>_−L_buf</sup> . For _r > K_ 0, writing _tr_ := 1 _−_ 43 _Kr_<sup>_∈_[</sup><sup><u>1</u></sup> 4<sup>_,_</sup><sup><u>1</u></sup> 2<sup>)and</sup><sup>_tr−_1:=</sup><sup>_tr_+</sup> 43 _K_<sup>gives</sup> _ηr_ ( _s_ ) = 16<sup><u>3</u>(</sup> _t_<sup><u>1</u></sup> _r_<sup>_−_</sup> _tr_ <u>1</u> _−_ 1<sup>)</sup><sup>_−_</sup> 8<sup><u>3</u>(</sup><sup>_f_(</sup><sup>_AK∗_(</sup><sup>_s_))</sup><sup>_−_1)</sup><sup>_≤_</sup> 49 _K_<sup>(contributing</sup><sup>_≤_</sup> _K_<sup><u>9</u>).Thus,with</sup><sup>_η_ˆ︁</sup><sup>_r_(</sup><sup>_v_) :=</sup><sup>_ηr_(</sup><sup>_v_)</sup><sup>**1**</sup><sup>_r≤K_0,</sup> _KX_ ( _s, v_ ) _≤ a_ ( _s_ ) _K_<sup><u>1</u></sup> ∑︁ _Kr_ =1<sup>_η_ˆ︁</sup><sup>_r_(</sup><sup>_v_)</sup><sup>_kr_(</sup><sup>_s −v_) +</sup><sup>_E_1(</sup><sup>_s, v_)with</sup> _S_<sup><u>1</u></sup> ∫︁0 _S_ ∫︁0 _s_<sup>_|E_1</sup><sup>_| ≤_</sup><sup><u>41</u></sup> _K_<sup>+ 12</sup><sup>_·_64</sup><sup>_−L_buf.</sup> _Decoupling KY ._ In the ( _k, r_ )-sum: (i) for _k < r_ , _kr_ ( _τ − v_ ) _≥ kr_ ( _s − v_ ) on [ _v, s_ ] gives _Ik,r_ ( _s, v_ ) _≥ kr_ ( _s − v_ )( _Ak_ ( _s_ ) _− e_<sup>_−αks_</sup> _µa −_ 4 _e_<sup>_−αk_(</sup><sup>_s−v_)</sup> ), canceling _Ak_ ( _s_ ) _kr_ ( _s − v_ ) up to _e_<sup>_−αks_</sup> _µa_ ( _≤_ 36 _·_ 2<sup>_−M_hor</sup> ) and a cross-tail ( _K_<sup><u>362</u></sup> ∑︁ _k<r αrα_ + _<u>rαk</u>_<sup>_<_</sup> 6336 _K_<sup>_<_</sup> _K_ <u>1</u><sup>);(ii)for</sup><sup>_k_=</sup><sup>_r_,dropping</sup><sup>_−Ir,r≤_0</sup> leaves average _≤_ <u>36</u> _K_<sup>;(iii)for</sup><sup>_k>r_,</sup><sup>_kk_(</sup><sup>_s−τ_)</sup><sup>_≥kk_(</sup><sup>_s−v_)on[</sup><sup>_v, s_]gives</sup><sup>_Ik,r_(</sup><sup>_s, v_)</sup><sup>_≥kk_(</sup><sup>_s−_</sup> _v_ )( _Br_ ( _v_ ) _−_ 4 _e_<sup>_−αr_(</sup><sup>_s−v_)</sup> ), which after relabeling ( _k, r_ ) _↦→_ ( _r, j_ ) contributes _−gr_ ( _s_ ) _kr_ ( _s−v_ ) _K_<sup><u>1</u></sup> ∑︁ _rj_ =1 _−_ 1<sup>_Bj_(</sup><sup>_v_)</sup> up to a cross-tail ( _< K_ <u>1</u><sup>).</sup> Thus _KY_ ( _s, v_ ) _≤_ <u>34</u><sup>_a_(</sup><sup>_s_)</sup> _K_<sup><u>1</u></sup> <u>∑</u> _Kr_ ︁ =1<sup>_kr_(</sup><sup>_s−v_)</sup><sup>_B_˜︁</sup><sup>_r_(</sup><sup>_s, v_)+</sup><sup>_E_2(</sup><sup>_s, v_),with</sup> _B_ ˜︁ _r_ ( _s, v_ ) := _K_<sup><u>1</u></sup> ∑︁ _Kk_ = _r_ +1<sup>_gk_(</sup><sup>_s_)</sup><sup>_Ak_(</sup><sup>_s_)</sup><sup>_−gr_(</sup><sup>_s_)</sup> _K_<sup><u>1</u></sup> ∑︁ _rj_ =1 _−_ 1<sup>_Bj_(</sup><sup>_v_) and</sup> _S_<sup><u>1</u></sup> ∫︁0 _S_ ∫︁0 _s_<sup>_|E_2</sup><sup>_| ≤_36</sup><sup>_·_2</sup><sup>_−M_hor +</sup><sup><u>38</u></sup> _K_<sup>.Shifting</sup> _B_ ˜︁ _r_ ( _s, v_ ) to _B_ ˆ︁ _r_ ( _v_ ) := _K_<sup><u>1</u></sup> ∑︁ _Kk_ = _r_ +1<sup>_gk_(</sup><sup>_v_)</sup><sup>_Ak_(</sup><sup>_v_)</sup><sup>_−gr_(</sup><sup>_v_)</sup> _K_<sup><u>1</u></sup> ∑︁ _rj_ =1 _−_ 1<sup>_Aj_(</sup><sup>_v_)(integrating</sup><sup>_s ∈_[</sup><sup>_v, S_]first)adds:</sup> <u>36 1</u> _<_ 63 _K_<sup>_<_</sup> _K_<sup>from</sup><sup>_|Ak_(</sup><sup>_s_)</sup><sup>_−Ak_(</sup><sup>_v_)</sup><sup>_|≤_4</sup><sup>_αk_(</sup><sup>_s −v_)</sup><sup><u>(</u></sup><sup>_k>r_);atmost72</sup><sup>_αK∗/αr≤_72</sup><sup>_·_64</sup><sup>_−L_buffrom</sup> _|g•_ ( _s_ ) _− g•_ ( _v_ ) _|_ (zero for _r > K_ 0); and at most 198 ~~√~~ <u>1+ln</u> _K_ _<u>K</u>_ +36 _·_ 2<sup>_−M_hor</sup> from replacing _Bj_ ( _v_ ) by _Aj_ ( _v_ ) via Lemma 3.2(2) (since<sup><u>3</u></sup> 4<sup>_Br_(</sup><sup>_v_)</sup><sup>_gr_(</sup><sup>_v_)</sup><sup>_≤_9).Hence</sup><sup>_KY_(</sup><sup>_s, v_)</sup><sup>_≤_</sup><sup><u>3</u></sup> <u>4</u><sup>_a_</sup><sup><u>(</u></sup><sup>_s_)</sup> _K_<sup><u>1</u></sup> ∑︁ _Kr_ =1<sup>_kr_(</sup><sup>_s−v_)</sup><sup>_B_ˆ︁</sup><sup>_r_(</sup><sup>_v_)+</sup><sup>_E_3(</sup><sup>_s, v_)</sup> <u>1+ln</u> _<u>K</u>_ with _S_<sup><u>1</u></sup> ∫︁0 _S_ ∫︁0 _s_<sup>_|E_3</sup><sup>_| ≤_72</sup><sup>_·_2</sup><sup>_−M_hor+ 72</sup><sup>_·_64</sup><sup>_−L_buf+</sup><sup><u>39</u></sup> _K_<sup>+ 198</sup> ~~√~~ _K_ . **Step 4: Box maximization, discretization, and the 1D functional** _J_ **.** For _f_ 0 _∈_ [1 _,_ 2] and measurable _c_ : (0 _,_ 1] _→_ [<sup><u>1</u></sup> 4<sup>_,_4],setΦ</sup><sup>_f_0(</sup><sup>_u_):=</sup><sup><u>3</u></sup> 4<sup>_f_0on(0</sup><sup>_,_</sup><sup><u>2</u></sup> 3<sup>]andΦ</sup><sup>_f_0(</sup><sup>_u_):=</sup><sup>_w_(</sup><sup>_u_)on(</sup><sup><u>2</u></sup> 3<sup>_,_1],</sup><sup>_η_¯</sup><sup>_f_0(</sup><sup>_u_):=</sup> <u>34</u><sup>_f_0(1</sup><sup>_−_</sup><sup><u>3</u></sup> 2<sup>_u_)</sup><sup>**1**(0</sup><sup>_,_2</sup><sup>_/_3](</sup><sup>_u_),</sup><sup>_Uc_(</sup><sup>_u_):=</sup> ∫︁0 _u_<sup>_c_,</sup><sup>_Vc,f_0(</sup><sup>_u_):=</sup> ∫︁ _u_ 1<sup>Φ</sup><sup>_f_0</sup><sup>_c_,</sup><sup>_Bc,f_0(</sup><sup>_u_):=</sup><sup>_Vc,f_0(</sup><sup>_u_)</sup><sup>_−_Φ</sup><sup>_f_0(</sup><sup>_u_)</sup><sup>_Uc_(</sup><sup>_u_),</sup> Φbox( _x, y_ ) := max _{x_ + +<sup><u>3</u></sup> 4<sup>_y_+</sup><sup>_,_</sup> 4<sup><u>3</u></sup><sup>_x_+ +</sup><sup>_y_+</sup><sup>_}_,and</sup> 



<!-- Start of picture text -->
Gf 0[ c ] := ∫︂01 c ( u ) Φbox(︂ η ¯ f 0( u ) , 3 4 Bc,f 0( u ) )︂ du − 1 4 ∫︂01 Φ f 0( u ) c ( u )  du − 1 5 ∫︂01 Φ f 0( u ) c ( u ) 2 du.<br><!-- End of picture text -->

23 

For _z ∈_ [<sup><u>1</u></sup> 4<sup>_,_4],with</sup><sup>_c_1:=</sup> 2<sup><u>3</u></sup> ∫︁02 _/_ 3 _c_ and _c_ 2 := 2 ∫︁21 _/_ 3<sup>_wc_,define</sup> 



<!-- Start of picture text -->
3<br>J  [ c ; z ] :=  Gf ( z )[ c ]  − ∫︂02 / 3 4 f ( z ) (︂ 12 − 3 2 u )︂(︁ c ( u )  − z )︁ du  +  θ ( z ) 9 f 32 ( z ) ∫︂02 / 3(︂ 31 − u )︂(︁ c ( u )  − z )︁ du<br>− Λ( z, c 2)( c 1  − z )  − w ( u ) ψ (︁ c ( u ))︁(︁ z − c ( u ))︁ du.<br>∫︂2 / 13<br><!-- End of picture text -->

By continuity of _A_ 1 _, . . . , AK, f, θ, ψ,_ Λ _,_ Φbox, the map _v ↦→J_ [ _cv_ ; _AK∗_ ( _v_ )] is continuous on [0 _, S_ ]. Checking the extreme points of _{_ ( _X, Y_ ) _∈_ [0 _,_ 1]<sup>2</sup> : _X_ + _Y ≤_ <u>74</u><sup>_}_showsmax</sup><sup>_{xX_+</sup><sup>_yY }_=</sup> Φbox( _x, y_ ) (1-Lipschitz in each argument). Applying this pointwise to ( _Xj∗_ ( _s_ )( _v_ ) _, Yj∗_ ( _s_ )( _v_ )) (using _Xj∗, Yj∗ ∈_ [0 _,_ 1] on _|E_ 1 _|_ + _|E_ 3 _|_ ), integrating _s ∈_ [ _v, S_ ] via Tonelli’s theorem to produce _Br_ ( _v_ ), and replacing _Br_ ( _v_ ) by _Ar_ ( _v_ ) via Lemma 3.2(2) (since 0 _≤_ Φbox( _η_ ˆ︁ _r_ ( _v_ ) _,_ 4<sup><u>3</u></sup><sup>_B_ˆ︁</sup><sup>_r_(</sup><sup>_v_))</sup><sup>_≤_6,adding</sup> _≤_ 132 ~~√~~ <u>1+ln</u> _K_ _<u>K</u>_ + 24 _·_ 2<sup>_−M_hor</sup> ) decouples _s_ and _v_ . With _fv_ := _f_ ( _AK∗_ ( _v_ )), _K_ <u>1</u> ∑︁ _Kr_ =1<sup>_gr_(</sup><sup>_v_)</sup><sup>_Ar_(</sup><sup>_v_)</sup><sup>_p_=</sup> ∫︁01<sup>Φ</sup><sup>_fvc_</sup> _v_<sup>_p_holdsidenticallyfor</sup><sup>_p∈{_1</sup><sup>_,_2</sup><sup>_}_.For</sup><sup>_u∈_(</sup><sup>_<u>r</u>_</sup> _K_<sup>_−_</sup><sup><u>1</u></sup><sup>_,_</sup> _K_<sup>_<u>r</u>_],wehave</sup><sup>_|η_ˆ︁</sup><sup>_r_(</sup><sup>_v_)</sup><sup>_−η_¯</sup><sup>_fv_(</sup><sup>_u_)</sup><sup>_|≤_</sup> 4081 _K_<sup>_<_</sup> 49 _K_<sup>,</sup> _|Vcv,fv_ ( _u_ ) _− K_<sup><u>1</u></sup> ∑︁ _Kk_ = _r_ +1<sup>_gk_(</sup><sup>_v_)</sup><sup>_Ak_(</sup><sup>_v_)</sup><sup>_|≤_</sup> <u>12</u> _K_<sup>,and</sup><sup>_|_Φ</sup><sup>_fv_(</sup><sup>_u_)</sup><sup>_Ucv_(</sup><sup>_u_)</sup><sup>_−gr_(</sup><sup>_v_)</sup> _K_<sup><u>1</u></sup> ∑︁ _rj_ =1 _−_ 1<sup>_Aj_(</sup><sup>_v_)</sup><sup>_|≤_</sup> <u>84</u> _K_<sup>(since</sup> _|w_ ( _u_ ) _− wr| ≤_<sup><u>18</u></sup> _K_<sup>for</sup><sup>_r>K_0),so</sup><sup>_|_</sup><sup><u>3</u></sup> 4<sup>_B_ˆ︁</sup><sup>_r_(</sup><sup>_v_)</sup><sup>_−_</sup><sup><u>3</u></sup> 4<sup>_Bcv,fv_(</sup><sup>_u_)</sup><sup>_|≤_</sup><sup><u>72</u></sup> _K_<sup>andmultiplyingby</sup><sup>_cv_(</sup><sup>_u_)</sup><sup>_≤_4adds</sup> _≤_ 4( 4<sup><u>9</u></sup> _K_<sup>+</sup><sup><u>72</u></sup> _K_<sup>) =</sup><sup><u>297</u></sup> _K_<sup>_<_</sup><sup><u>300</u></sup> _K_<sup>.Combining(4.9)withallboundsfromSteps3–4yields</sup> 1 1 + ln _K . Gf_ ( _AK∗_ ( _v_ ))[ _cv_ ] _dv ≥−_ 6 _ε_ 0 _−_ 195 _·_ 2<sup>_−M_hor</sup> _−_ 140 _·_ 64<sup>_−L_buf</sup> _−_<sup>380</sup> _S_ ∫︂0 _S K_<sup>_−_594</sup> ~~<u>√</u>~~ _K_ 

For the four remaining terms in _J_ [ _cv_ ; _AK∗_ ( _v_ )]: (i) with _Hr_<sup>(1)(</sup><sup>_z_):=</sup><sup><u>3</u></sup> 4<sup>_f_(</sup><sup>_z_)(</sup><sup><u>1</u></sup> 2<sup>_−_3(2</sup> 4<sup>_r_</sup> _K_<sup>_−_1)</sup> ) ( _|Hr_<sup>(1)</sup><sup>_|≤_</sup> <u>2740</u><sup>_<_1,</sup> 103<sup>-Lipschitz),Step2(a)(</sup><sup>_MH_=</sup><sup>_LH_=1)and</sup><sup>_K_0</sup><sup>_/K_=</sup><sup><u>2</u></sup> 3<sup>boundthefirstby</sup><sup>_<_11</sup><sup>_·_</sup> 2<sup>_−M_hor</sup> + 32 _·_ 64<sup>_−L_buf</sup> ; (ii) with _Hr_<sup>(2)(</sup><sup>_z_):=</sup><sup>_θ_(</sup><sup>_z_)9</sup><sup>_<u>f</u>_</sup> 32<sup><u>(</u></sup><sup>_z_</sup><sup><u>)</u>(</sup><sup><u>1</u></sup> 3<sup>_−_</sup><sup><u>2</u></sup> 2<sup>_<u>r</u>_</sup> _K_<sup>_−_</sup><sup><u>1</u>)(</sup><sup>_|H_</sup> _r_<sup>(2)</sup><sup>_|≤_</sup> 32027<sup>_<_1,</sup><sup><u>3</u></sup> 8<sup>-Lipschitz),</sup> Step 2(a) bounds the second by _<_ 11 _·_ 2<sup>_−M_hor</sup> + 32 _·_ 64<sup>_−L_buf</sup> ; (iii) replacing _c_ 2( _v_ ) by _c_<sup>buf</sup> 2 ( _v_ ) in Λ( _AK∗_ ( _v_ ) _, c_ 2( _v_ ))( _c_ 1( _v_ ) _− AK∗_ ( _v_ )) adds _≤_<sup><u>768</u></sup> _K_<sup>_L_</sup><sup><u>buf</u></sup> and Step 2(a) ( _MH_ = 5 _, LH_ = 4) bounds the remainder by 80 _·_ 2<sup>_−M_hor</sup> + 192 _·_ 64<sup>_−L_buf</sup> ; and (iv) in _K_ <u>1</u> ∑︁ _Kk_ = _K_ 0+1<sup>_wkψ_(</sup><sup>_Ak_(</sup><sup>_v_))(</sup><sup>_AK_</sup> _∗_<sup>(</sup><sup>_v_)</sup><sup>_−Ak_(</sup><sup>_v_)),the</sup> 2 _L_ buf _−_ 1 buffer indices contribute _<_<sup><u>6</u></sup><sup>_L_</sup> _K_<sup><u>buf</u></sup> and Step 2(b) ( _Mϕ_ =<sup><u>1</u></sup> 4<sup>_, Lϕ_=</sup> 401<sup>,totalweight</sup><sup>_≤_</sup> 2<sup><u>1</u>)</sup> bounds the rest by _<_ 2 _·_ 2<sup>_−M_hor</sup> + 64<sup>_−L_buf</sup> . Summing gives 



<!-- Start of picture text -->
1<br>J [︁ cv ; AK∗ ( v )]︁ dv ≥− 6 ε 0 + 299  ·  2 −M hor + 397  ·  64 −L buf + 380 + 774 L buf<br>S ∫︂0 S (︂ K (4.10)<br>1 + ln  K<br>+ 594 ≥−E tot ,<br>√ K )<br>1+ln  K<br>where E tot := 6 ε 0 + 360  ·  2 −M hor + 450  ·  64 −L buf + 600+800 K L buf + 600 √ K .<br><!-- End of picture text -->

**Step 5: Exact FTC elimination on the tail and head.** Fix _z ∈_ [<sup><u>1</u></sup> 4<sup>_,_4]andmeasurable</sup> _c_ : (0 _,_ 1] _→_ [<sup><u>1</u></sup> 4<sup>_,_4].Write</sup><sup>_f_0:=</sup><sup>_f_(</sup><sup>_z_)</sup><sup>_∈_[1</sup><sup>_,_</sup><sup><u>9</u></sup> 5<sup>],</sup><sup>_U_:=</sup><sup>_Uc_,</sup><sup>_V_:=</sup><sup>_Vc,f_0,</sup><sup>_B_:=</sup><sup>_Bc,f_0,</sup><sup>_c_1:=</sup> 2<sup><u>3</u></sup> ∫︁02 _/_ 3 _c_ , _c_ 2 := 2 <u>∫︁21</u> _/_ 3<sup>_wc_,</sup><sup>_S_0:=</sup><sup>_U_(</sup> 3<sup><u>2</u>) =</sup><sup><u>2</u></sup> 3<sup>_c_1,and</sup><sup>_T_tail:=</sup><sup>_V_(</sup><sup><u>2</u></sup> 3<sup>) =</sup> 2<sup><u>1</u></sup><sup>_c_2.</sup> On [<sup><u>2</u></sup> 3<sup>_,_1],</sup><sup>_B_tail(</sup><sup>_u_) :=</sup><sup>_V_(</sup><sup>_u_)</sup><sup>_−w_(</sup><sup>_u_)</sup><sup>_U_(</sup><sup>_u_)has</sup><sup>_B_</sup> tail<sup>_′_=</sup><sup>_−_2</sup><sup>_wc −w′U≤−_</sup><sup><u>3</u></sup> 8<sup>_<_0a.e.,so</sup><sup>_B_tailisstrictly</sup> decreasing with _B_ tail(<sup><u>2</u></sup> 3<sup>) =</sup> 2<sup><u>1</u>(</sup><sup>_c_2</sup><sup>_−c_1)and</sup><sup>_B_tail(1)</sup><sup>_<_0.If</sup><sup>_c_2</sup><sup>_> c_1,let</sup><sup>_t_1</sup><sup>_∈_(</sup><sup><u>2</u></sup> 3<sup>_,_1)beitsuniquezero;</sup> since ( _UV_ )<sup>_′_</sup> = _cB_ tail a.e. and _T_ tail _−V_ ( _t_ 1) = ∫︁2 _t/_ 13<sup>_wc ≥_</sup> 4<sup><u>3</u>(</sup><sup>_U_(</sup><sup>_t_1)</sup><sup>_−S_0) (so</sup><sup><u>3</u></sup> 4<sup>_U_(</sup><sup>_t_1)+</sup><sup>_V_(</sup><sup>_t_1)</sup><sup>_≤_</sup><sup><u>3</u></sup> 4<sup>_S_0+</sup><sup>_T_tail),</sup> FTC and AM–GM yield 



<!-- Start of picture text -->
c ( u )  · 3 T tail  − 3 = 1 + ,<br>∫︂2 / 13 4 B tail( u )+  du  = 3 4 U ( t 1) V  ( t 1)  − 3 4 S 0 T tail ≤ 1 4 (︂ 4 S 0 )︂2 16 ( c 2  − c 1)2<br><!-- End of picture text -->

24 

which holds trivially when _c_ 2 _≤ c_ 1. By Cauchy–Schwarz with <u>∫︁21</u> _/_ 3<sup>_w_=</sup> 2<sup><u>1</u>,</sup> ∫︁21 _/_ 3<sup>_wc_2</sup><sup>_≥_</sup> 2<sup><u>1</u></sup><sup>_c_</sup> 2<sup>2,giving</sup> _−_<sup><u>1</u></sup> 5 ∫︁21 _/_ 3<sup>_wc_2</sup><sup>_≤−_</sup> 10<sup><u>1</u></sup><sup>_c_</sup> 2<sup>2and</sup><sup>_−_</sup> ∫︁21 _/_ 3<sup>_w_(</sup><sup>_u_)</sup><sup>_ψ_(</sup><sup>_c_(</sup><sup>_u_))(</sup><sup>_z −c_(</sup><sup>_u_))</sup><sup>_du ≤−_(</sup><sup><u>1</u></sup> 8<sup>_−_</sup> 80<sup><u>1</u></sup><sup>_c_2)(</sup><sup>_z −c_2).</sup> On (0 _,_<sup><u>2</u></sup> 3<sup>],</sup><sup>_η_¯</sup><sup>_f_0</sup><sup>_≥_0givesΦbox(</sup><sup>_η_¯</sup><sup>_f_0</sup><sup>_,_</sup> 4<sup><u>3</u></sup><sup>_B_)=</sup><sup>_η_¯</sup><sup>_f_0+</sup> 16<sup><u>9</u></sup><sup>_B_+ +</sup> 4<sup><u>1</u>(</sup><sup><u>3</u></sup> 4<sup>_B_+</sup><sup>_−η_¯</sup><sup>_f_0)+.First,since</sup> ∫︁02 _/_ 3(<sup><u>1</u></sup> 2<sup>_−_</sup> 23<sup>_u_)</sup><sup>_du_= 0 and ¯</sup><sup>_ηf_0(</sup><sup>_u_)</sup><sup>_−_</sup> 4<sup><u>3</u></sup><sup>_f_0(</sup><sup><u>1</u></sup> 2<sup>_−_</sup><sup><u>3</u></sup> 2<sup>_u_) =</sup><sup><u>3</u></sup> 8<sup>_f_0, we have</sup> ∫︁02 _/_ 3 _cη_ ¯ _f_ 0 _−_ ∫︁02 _/_ 3 43<sup>_f_0(</sup><sup><u>1</u></sup> 2<sup>_−_</sup><sup><u>3</u></sup> 2<sup>_u_)(</sup><sup>_c−z_)</sup><sup>_du−_</sup><sup><u>1</u></sup> 4 ∫︁01<sup>Φ</sup><sup>_f_0</sup><sup>_c_=</sup> <u>18</u><sup>_f_0</sup><sup>_c_1</sup><sup>_−_</sup> 8<sup><u>1</u></sup><sup>_c_2.Second,</sup><sup>_B_(</sup><sup>_u_)=</sup><sup>_c_</sup><sup><u>2+</u></sup> 2<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_c_</sup><sup><u>1</u></sup> _−_<sup><u>3</u></sup> 2<sup>_f_0</sup><sup>_U_(</sup><sup>_u_)with</sup><sup>_B_(0)</sup><sup>_>_0,soFTCon</sup><sup>_−_</sup> 163 _f_ 0<sup>_B_(</sup><sup>_u_)</sup> +<sup>2yields</sup> 169 ∫︁02 _/_ 3 _c_ ( _u_ ) _B_ ( _u_ )+ _du_ = 3( _c_ 2+ _f_ 0 _c_ 1)<sup>2</sup> 64 _−f_ 30( _c_ 2 _−f_ 0 _c_ 1)<sup>2</sup> <u>+</u> . Third, with _D_ ( _u_ ) :=<sup>_c_</sup><sup><u>2+</u></sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_c_</sup> 2<sup><u>1</u></sup><sup>_−_2</sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup> +<sup><u>3</u></sup> 2<sup>_f_0(</sup><sup>_u −U_(</sup><sup>_u_)) =</sup> _B_ ( _u_ ) _−_<sup><u>4</u></sup> 3<sup>_η_¯</sup><sup>_f_0(</sup><sup>_u_),checking</sup><sup>_B≤_0and</sup><sup>_B>_0gives(</sup> 4<sup><u>3</u></sup><sup>_B_+</sup><sup>_−η_¯</sup><sup>_f_0)+=</sup><sup><u>3</u></sup> 4<sup>_D_+;substituting</sup><sup>_c_(</sup><sup>_u_)=</sup> 1 _−_ 32 _f_ 0<sup>_D′_(</sup><sup>_u_)a.e.andapplyingFTCto</sup> 2<sup><u>1</u></sup><sup>_D_(</sup><sup>_u_)</sup> +<sup>2gives</sup> 



<!-- Start of picture text -->
1 + − ( c 2 − f 0 c 1)2 +<br>4 ∫︂02 / 3 c ( u )(︂ 34 B ( u )+  − η ¯ f 0( u ) )︂+ du  = 16 3 ∫︂02 / 3 D ( u )+  du  + ( c 2 +  f 0 c 1  − 2 f 64 0) f 2 0 .<br><!-- End of picture text -->

Adding the last two boundary terms reproduces the exact rational term in _F_ ( _f_ 0; _c_ 1 _, c_ 2). 

**Step 6: Head-variance absorption and conclusion.** Set _δ_ ( _t_ ) := _c_ 1 _− c_ ( _t_ ) on (0 _,_<sup><u>2</u></sup> 3<sup>]and</sup> _I_ 2 := ∫︁02 _/_ 3 _δ_<sup>2</sup> , so ∫︁02 _/_ 3 _δ_ = 0, _−_<sup><u>1</u></sup> 5 ∫︁02 _/_ 3 <u>34</u><sup>_f_0</sup><sup>_c_2=</sup><sup>_−_</sup> 10<sup><u>1</u></sup><sup>_f_0</sup><sup>_c_</sup> 1<sup>2</sup><sup>_−_3</sup> 20<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_I_2, and</sup><sup>_D_(</sup><sup>_u_) =</sup><sup>_D_</sup> _f_<sup>const</sup> 0 ( _u_ ; _c_ 1 _, c_ 2)+<sup><u>3</u></sup> 2<sup>_f_0</sup> ∫︁0 _u_<sup>_δ_.</sup> Put _E_ := _{u ∈_ [0 _,_<sup><u>2</u></sup> 3<sup>] :</sup><sup>_D_(</sup><sup>_u_)</sup><sup>_>_0</sup><sup>_}_,</sup><sup>_g_(</sup><sup>_t_) :=</sup> ∫︁ _t_ 2 _/_ 3 **1** _E_ ( _u_ ) _du_ , _g_ ¯ :=<sup><u>3</u></sup> 2 ∫︁02 _/_ 3 _g_ , _h_<sup>˜</sup> ( _t_ ) := ( _g_ ( _t_ ) _−g_ ¯) _−θ_ ( _z_ )(<sup><u>1</u></sup> 3<sup>_−t_),</sup> and _W_ 2 := ∫︁02 _/_ 3 _h_ ˜<sup>2</sup> . By Fubini’s theorem, ∫︁02 _/_ 3 _δ_ = 0, and ∫︁02 _/_ 3(<sup><u>1</u></sup> 3<sup>_−t_)</sup><sup>_dt_= 0,Cauchy–Schwarzand</sup> AM–GM yield 



<!-- Start of picture text -->
3 D ( u )+  du  +  θ ( z ) 9 f 0 c ( t )  − z )︁ dt − 3 f 0<br>16 ∫︂02 / 3 32 ∫︂02 / 3(︂ 13 − t )︂(︁ 20 I 2<br>≤ J ( f 0; c 1 , c 2) + 9 f 0 √ I 2 W 2  − 3 f 0<br>32 20 I 2 ≤ J ( f 0; c 1 , c 2) + 135 1024 f 0 W 2 .<br><!-- End of picture text -->

Subtracting _θ_ ( _z_ )(<sup><u>1</u></sup> 3<sup>_−t_) centers</sup><sup>_g′_(</sup><sup>_t_) =</sup><sup>_−_</sup><sup>**1**</sup><sup>_E_(</sup><sup>_t_)</sup><sup>_∈{−_1</sup><sup>_,_0</sup><sup>_}_:since</sup><sup>_θ_(</sup><sup>_z_)</sup><sup>_∈_[0</sup><sup>_,_</sup> 2<sup><u>1</u>],</sup><sup>_|h_˜</sup><sup>_′_(</sup><sup>_t_)</sup><sup>_|_=</sup><sup>_|θ_(</sup><sup>_z_)</sup><sup>_−_</sup><sup>**1**</sup><sup>_E_(</sup><sup>_t_)</sup><sup>_| ≤_</sup> 1 _−θ_ ( _z_ ) a.e. and <u>∫︁02</u> _/_ 3 _h_ ˜ = 0, so _W_ 2 =<sup><u>3</u></sup> 4 ∫︁02 _/_ 3 ∫︁02 _/_ 3( _h_<sup>˜</sup> ( _s_ ) _−h_<sup>˜</sup> ( _t_ ))<sup>2</sup> _ds dt ≤_<sup><u>3</u></sup> 4<sup>(1</sup><sup>_−θ_(</sup><sup>_z_))2</sup><sup>_·_</sup> 243<sup><u>8</u>=</sup> 81<sup><u>2</u>(1</sup><sup>_−θ_(</sup><sup>_z_))2</sup> and<sup>135</sup> 1024<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_W_2</sup><sup>_≤_</sup> 15365 _<u>f</u>_ <u>0</u><sup>(1</sup><sup>_−θ_(</sup><sup>_z_))2.Thisequals5</sup> 6144<sup>_<u>f</u>_</sup><sup><u>(</u></sup><sup>_z_</sup><sup><u>)</u>for</sup><sup>_z∈_(</sup><sup><u>7</u></sup> 8<sup>_,_4](</sup><sup>_θ_(</sup><sup>_z_) =</sup> 2<sup><u>1</u>)andisatmost</sup> 15365<sup>for</sup> _z ∈_ [<sup><u>1</u></sup> 4<sup>_,_</sup><sup><u>7</u></sup> 8<sup>](</sup><sup>_f_0= 1).When</sup><sup>_z∈_[</sup> 4<sup><u>1</u></sup><sup>_,_</sup><sup><u>3</u></sup> 4<sup>]and</sup><sup>_c_1 +</sup><sup>_c_2</sup><sup>_≤_2,wehave</sup><sup>_θ_(</sup><sup>_z_) = 0,</sup><sup>_f_0= 1,</sup><sup>_m_12:=</sup><sup>_<u>c</u>_</sup><sup><u>1+</u></sup> 2<sup>_<u>c</u>_</sup><sup><u>2</u></sup> _∈_ [<sup><u>1</u></sup> 4<sup>_,_1],</sup> and _U_ ( _u_ ) _≥_<sup>_<u>u</u>_</sup> 4<sup>,so</sup><sup>_D_(</sup><sup>_u_)</sup><sup>_≤m_12</sup><sup>_−_1 +</sup><sup><u>9</u></sup> 8<sup>_u_and</sup><sup>_E⊆_[</sup><sup>_t∗,_</sup><sup><u>2</u></sup> 3<sup>]with</sup><sup>_t∗_:=</sup><sup><u>8</u></sup> 9<sup>(1</sup><sup>_−m_12)</sup><sup>_∈_[0</sup><sup>_,_</sup> 3<sup><u>2</u>].Hence</sup> _g_ ( _t_ ) = _g_ (0) on [0 _, t∗_ ], 0 _≤ g_ (0) _− g_ ( _t_ ) _≤ t − t∗_ on [ _t∗,_<sup><u>2</u></sup> 3<sup>],and</sup><sup>_W_2</sup><sup>_≤_</sup> ∫︁02 _/_ 3( _g_ ( _t_ ) _− g_ (0))<sup>2</sup> _dt ≤_ ∫︁ _t_ 2 _∗/_ 3<sup>(</sup><sup>_t −_</sup> _t∗_ )<sup>2</sup> _dt_ =<sup><u>1</u></sup> 3<sup>(</sup><sup><u>2</u></sup> 3<sup>_−t∗_)3=</sup> 2187<sup><u>512</u>(</sup><sup>_m_12</sup><sup>_−_</sup> 4<sup><u>1</u>)3, giving</sup> 1024<sup><u>135</u></sup><sup>_W_2</sup><sup>_≤_</sup> 1625<sup>(</sup><sup>_m_12</sup><sup>_−_</sup> 4<sup><u>1</u>)</sup> +<sup>3.Thus135</sup> 1024<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_W_2</sup><sup>_≤E_var(</sup><sup>_z_;</sup><sup>_c_1</sup><sup>_, c_2)</sup> in all cases, and summing Steps 5–6 establishes _J_ [ _c_ ; _z_ ] _≤H_ ( _z, c_ 1 _, c_ 2). By (4.10) and the continuity of _v ↦→J_ [ _cv_ ; _AK∗_ ( _v_ )] on [0 _, S_ ], there exists _v_ 0 _∈_ [0 _, S_ ] satisfying _J_ [ _cv_ 0; _AK∗_ ( _v_ 0)] _≥−E_ tot. Setting ( _z, c_ 1 _, c_ 2) := ( _AK∗_ ( _v_ 0) _, c_ 1( _v_ 0) _, c_ 2( _v_ 0)) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]3yields</sup><sup>_H_(</sup><sup>_z, c_1</sup><sup>_, c_2)</sup><sup>_≥_</sup> _J_ [ _cv_ 0; _z_ ] _≥−E_ tot, completing the proof. 

## **5 Exact Algebraic Certification and Volterra Infeasibility** 

This section certifies _H_ ( _z, c_ 1 _, c_ 2) _≤−_ 30001<sup>on [</sup> 4<sup><u>1</u></sup><sup>_,_4]3by elementary exact rational algebra and deduces</sup> that the anchored<sup><u>1</u></sup> 5<sup>-kite Volterra system</sup><sup>_V_1</sup><sup>_/_5(</sup><sup>_K_1</sup><sup>_, M_hor</sup><sup>_, ε_0</sup><sup>_,_1;</sup><sup>_vR_) of Definition 2.4 has no solution for</sup> any _vR ∈_ [<sup><u>1</u></sup> 5<sup>_,_1].Our strategy decomposes</sup><sup>_H_into a two-variable diagonal slice and a one-dimensional</sup> fiber excess. First, upper-bounding _J_ by _J_ mid (Proposition 4.1(1)) splits _H_ ( _z, c_ 1 _, c_ 2) into the diagonal slice _G_ mid( _z, c_ 2), a piecewise-quadratic kinked excess _h_ comb( _c_ 1), and the variance term _E_ var( _z_ ; _c_ 1 _, c_ 2). On the low-gate region _z ∈_ [<sup><u>1</u></sup> 4<sup>_,_1](where</sup><sup>_f_(</sup><sup>_z_)=1),quadratictermscanceldirectlyandexact</sup> 

25 

square completions certify _H ≤−_ 30001<sup>.Onthehigh-gateregion</sup><sup>_z∈_[1</sup><sup>_,_4],wecertifynegative</sup> bounds on _G_ mid( _z, c_ 2) across four ( _z, c_ 2)-regimes and then bound _h_ comb( _c_ 1) on the right ( _c_ 1 _≥ z_ ) and left ( _c_ 1 _< z_ ) fibers. All structural reductions are proved below; the exhaustive per-subcase and per-subinterval rational evaluations are tabulated in Appendix A for direct hand verification. Recall _f, λK,_ Λ _, J, J_ mid _, F, E_ var _, H_ from (4.1)–(4.8). The function _f_ is continuous on [<sup><u>1</u></sup> 4<sup>_,_4]with</sup> _f_ ( _z_ ) = 1 on [<sup><u>1</u></sup> 4<sup>_,_1],</sup><sup>_f_(</sup><sup>_z_)=</sup><sup><u>4</u></sup><sup>_<u>z</u>_</sup> 5<sup><u>+1</u></sup> on [1 _,_ 2], _f_ ( _z_ ) =<sup><u>9</u></sup> 5<sup>on[2</sup><sup>_,_4],and</sup><sup>_f_(</sup><sup>_z_)</sup><sup>_∈_[1</sup><sup>_,_</sup><sup><u>9</u></sup> 5<sup>]</sup><sup>_⊂_[1</sup><sup>_,_2]everywhere.</sup> For _f_ 0 _∈_ [1 _,_ 2] and ( _c_ 1 _, c_ 2) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]2,define</sup><sup>_F_up(</sup><sup>_f_0;</sup><sup>_c_1</sup><sup>_, c_2)byreplacing</sup><sup>_J_with</sup><sup>_J_midin(4.6),andfor</sup> ( _z, c_ 2) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]2definethediagonalslices</sup> 



<!-- Start of picture text -->
−<br>G ( z, c 2) :=  F (︁ f ( z ); z, c 2)︁ ( z − c 2) ,<br>(︂ 18 − 80 1 c 2 )︂<br>−<br>G mid( z, c 2) :=  F up(︁ f ( z ); z, c 2)︁ ( z − c 2) .<br>(︂ 18 − 80 1 c 2 )︂<br><!-- End of picture text -->

### **5.1 Exact Decomposition and Auxiliary Inequalities** 

Lemma 5.1 establishes the shared algebraic toolkit: the closed form of _J_ , the diagonal-plus-fiber decomposition (5.1) together with the exact curvature table (5.2), and two auxiliary one-dimensional inequalities that control positive-curvature windows and kink jumps along left fibers. 

**Lemma 5.1** (Closed Form of _J_ , Excess Decomposition, and Auxiliary Bounds) **.** 



<!-- Start of picture text -->
(1) Fix f 0 ∈ [1 ,  2] and ( c 1 , c 2)  ∈ [ 1 4 ,  4]2 , and set A  := c 2+ f 0 c 2 1 − 2 f 0 and B := c 2 − 2 f 0 c 1 . Then<br>⎧<br>⎪⎪0 , A ≤ 0 and B ≤ 0 ,<br>⎪<br>⎪<br>⎪⎪ c 216 −f 0 , A ≥ 0 and B ≥ 0 ,<br>J ( f 0; c 1 , c 2) =<br>⎨ ( c 2+ f 0 c 1 − 2 f 0) 2<br>⎪⎪⎪ 64 f 0( c 1 − 1) , A >  0  > B ( forcing c 1 >  1) ,<br>⎪<br>⎪⎪ ( c 2 −f 0 c 1) 2 A <  0  < B ( forcing c 1 <  1) .<br>⎩ 64 f 0(1 −c 1) ,<br><!-- End of picture text -->

_Moreover, J_ ( _f_ 0; _c_ 1 _, c_ 2) = _J_ mid( _f_ 0; _c_ 1 _, c_ 2) _whenever AB ≥_ 0 _. (2) Fix_ ( _z, c_ 2) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]2</sup><sup>_withf_0:=</sup><sup>_f_(</sup><sup>_z_)</sup><sup>_∈_[1</sup><sup>_,_</sup><sup><u>9</u></sup> 5<sup>]</sup><sup>_,anddefine_Ψsm</sup><sup>_, K_kink</sup><sup>_, h_comb: R</sup><sup>_→_R</sup><sup>_by_</sup> 



<!-- Start of picture text -->
+ − 4( c 2 − f 0 t )2 +<br>Ψsm( t ) := 1 8 f 0 t  + 3( c 2 +  f 0 t )2 + ( c 2 +  f 64 0 t − f 0 2 f 0)2 + 16 1 ( c 2  − t ) + 2 − 10 1 f 0 t 2 ,<br>K kink( t ) := ( c 2 + f 0 t − 2 f 0)+ + ( c 2  − f 0 t )+ ,<br>64<br>h comb( t ) := Ψsm( t )  − Ψsm( z )  − Ψ ′ sm ( z )( t − z ) +  K kink( t )  − K kink( z )  − λK ( z, c 2)( t − z ) .<br>Then Ψsm ∈ C 1 (R) with Λ( z, c 2) = Ψ ′ sm ( z ) +  λK ( z, c 2) , and for every c 1 ∈ [ 1 4 ,  4] ,<br><!-- End of picture text -->

_H_ ( _z, c_ 1 _, c_ 2) _≤ G_ mid( _z, c_ 2) + _h_ comb( _c_ 1) + _E_ var( _z_ ; _c_ 1 _, c_ 2) _._ (5.1) 

_With a_ 1 := 2 _− f_<sup>_<u>c</u>_</sup><sup><u>2</u></sup> 0<sup>_,a_2:=</sup> _f_<sup>_<u>c</u>_</sup><sup><u>2</u></sup> 0<sup>_∈_(0</sup><sup>_, c_2]</sup><sup>_,a_min:=min</sup><sup>_{a_1</sup><sup>_, a_2</sup><sup>_}_=1</sup><sup>_−_</sup><sup>_<u>|c</u>_2</sup> _f_<sup>_−_</sup> 0<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_<u>|</u>_</sup> _≤_ 1 _, and a_ max := max _{a_ 1 _, a_ 2 _}_ = 1 +<sup>_<u>|c</u>_2</sup> _f_<sup>_−_</sup> 0<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_<u>|</u>_</sup> _≥_ 1 _, the derivative K_ kink<sup>_′_(</sup><sup>_t_)</sup><sup>_equals−_</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_on_(</sup><sup>_−∞, a_min)</sup><sup>_,_0</sup><sup>_on_</sup> ( _a_ min _, a_ max) ( _when c_ 2 _̸_ = _f_ 0) _, and_ 64<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_on_(</sup><sup>_a_max</sup><sup>_, ∞_)</sup><sup>_.Settingα_1(</sup><sup>_f_0) :=8</sup><sup>_<u>f</u>_</sup> 40<sup><u>0</u></sup><sup>_−_5</sup> _>_ 0 _and α_ 2( _f_ 0) := 

26 



<!-- Start of picture text -->
37 f 1600 − 20 >  0 , on R  \ {a 1 , a 2 , c 2 } we have<br><!-- End of picture text -->



<!-- Start of picture text -->
⎧ − 3<br>⎪⎪ 40 f 0 , t > c 2 , t > a 1 ,<br>⎪<br>⎪⎪ − 17<br>⎪⎪ 160 f 0 , t > c 2 , t < a 1 ,<br>⎪<br>⎪ 5 − 3 f 0<br>Ψ ′′ sm ( t ) =  − 160 17 f 0 + 32 1 f 0 1 t>a 1  − 1 8 f 0 1 t<a 2 + 8 1 1 t<c 2 = ⎨⎪⎪ 2040 − 16017 f , 0 , aa 22 < t < c< t < c 22 ,, t < at > a 11 ,, (5.2)<br>⎪<br>⎪<br>⎪<br>⎪⎪ −α 1( f 0) , t < a 2 , t > a 1 ,<br>⎪<br>⎪⎩ −α 2( f 0) , t < a 2 , t < a 1 .<br><!-- End of picture text -->



<!-- Start of picture text -->
(3) For every f 0 ∈ [1 , 5 3 ] and z := 5 f 0 4 − 1 ∈ [1 , 11 6 ] ,<br><!-- End of picture text -->



<!-- Start of picture text -->
− f 0 < − 7 <  0 . (5.3)<br>128 + (5  − 3 f 40 0)( f f 0 0  − 1) z 4000 f 0<br><!-- End of picture text -->

_(4) Fix f_ 0 _∈_ [1 _,_<sup><u>9</u></sup> 5<sup>]</sup><sup>_,s_0</sup><sup>_∈_[0</sup><sup>_,_27</sup><sup>_<u>f</u>_</sup> 320<sup><u>0</u></sup><sup>_−_20</sup> ] _, and g ≥_ 0 _, and write αi_ := _αi_ ( _f_ 0) _(i ∈{_ 1 _,_ 2 _}). Let yg_ : [0 _, ∞_ ) _→_ R _be continuous with yg_ (0) = 0 _, yg_<sup>_′_(</sup><sup>_x_)=</sup><sup>_s_0+</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_−α_1</sup><sup>_xon_(0</sup><sup>_, g_)</sup><sup>_,andy_</sup> _g_<sup>_′_(</sup><sup>_x_)=</sup> _s_ 0 + 32<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_−α_1</sup><sup>_g −α_2(</sup><sup>_x −g_)</sup><sup>_on_(</sup><sup>_g, ∞_)</sup><sup>_.Define_</sup> 



<!-- Start of picture text -->
M ( r ) := s 0 + f 0 r − α 1 ( s 0 + 32 f 0 − α 1 r )︁2+ ( r ≥ 0) .<br>(︂ 64 )︂ 2 r 2 + 2 α 2<br><!-- End of picture text -->

_Then M is nonincreasing on_ [0 _, ∞_ ) _and yg_ ( _x_ ) _is nondecreasing in s_ 0 _for every x ≥_ 0 _. Consequently, for every g_ 0 _∈_ [0 _, g_ ] _,_ 



<!-- Start of picture text -->
s 0 + 64 f 0 )︁2<br>sup yg ( x )  ≤ max , M ( g 0) , (5.4)<br>x≥ 0 2 α 1<br>{︄ ( }︄<br><!-- End of picture text -->

_and for every g ≥_ 0 _,_ 



<!-- Start of picture text -->
sup yg ( x )  ≤ M (0) = ( s 0 + 32 f 0 )︁2 = 80 s 0 + f 0 . (5.5)<br>x≥ 0 2 α 2 37 f 0  − 20 (︂ 32 )︂2<br><!-- End of picture text -->

_Proof._ (1) Substituting _t_ =<sup><u>3</u></sup> 2<sup>_u ∈_[0</sup><sup>_,_1]in(4.4)andnoting</sup><sup>_B −A_=</sup><sup>_f_0(1</sup><sup>_−c_1)and</sup><sup>_A_+</sup><sup>_B_=</sup><sup>_c_2</sup><sup>_−f_0</sup> yields _J_ ( _f_ 0; _c_ 1 _, c_ 2) =<sup><u>1</u></sup> 8 ∫︁01<sup>(</sup><sup>_A_+ (</sup><sup>_B −A_)</sup><sup>_t_)+</sup><sup>_dt_.If</sup><sup>_A, B≤_0,theintegrandvanishesand</sup><sup>_c_2</sup><sup>_−f_0</sup><sup>_≤_0,</sup> so _J_ = _J_ mid = 0. If _A, B ≥_ 0, the integrand is nonnegative and _c_ 2 _− f_ 0 _≥_ 0, so _J_ =<sup>_<u>A</u>_</sup> 16<sup><u>+</u></sup><sup>_<u>B</u>_</sup> =<sup>_c_</sup><sup><u>2</u></sup> 16<sup>_−f_</sup><sup><u>0</u></sup> = 2 _A_ <u>+2(</u> _c_ 2 _−f_ <u>0)+2</u> _B_ 64 = _J_ mid. If _A >_ 0 _> B_ , then _A − B_ = _f_ 0( _c_ 1 _−_ 1) _>_ 0 ( _c_ 1 _>_ 1) and the integrand is positive on [0 _, A−AB_<sup>), giving</sup><sup>_J_=</sup> 16( _AA−_<sup>2</sup> _B_ )<sup>=</sup><sup><u>(</u></sup><sup>_c_2</sup> 64<sup><u>+</u></sup> _f_<sup>_<u>f</u>_</sup> 0<sup><u>0</u></sup> (<sup>_c_</sup> _c_<sup>1</sup> 1<sup>_−_</sup> _−_<sup>2</sup> 1)<sup>_<u>f</u>_</sup><sup><u>0)2</u></sup> . If _A <_ 0 _< B_ , then _B −A_ = _f_ 0(1 _−c_ 1) _>_ 0 ( _c_ 1 _<_ 1) and the integrand is positive on ( _B_<sup>_−_</sup> _−_<sup>_<u>A</u>_</sup> _A_<sup>_,_1],giving</sup><sup>_J_=</sup> 16( _BB−_<sup>2</sup> _A_ )<sup>=</sup> 64<sup><u>(</u></sup><sup>_c_2</sup> _f_<sup>_−_</sup> 0(1<sup>_<u>f</u>_</sup><sup><u>0</u></sup> _−_<sup>_c_1</sup> _c_<sup><u>)</u></sup> 1<sup>2</sup> )<sup>.</sup> (2) Since _y ↦→ y_ +<sup>2is</sup><sup>_C_1(R)withderivative2</sup><sup>_y_+,differentiatingΨsmyieldsΨ</sup> sm<sup>_′_(</sup><sup>_t_)=</sup><sup><u>1</u></sup> 8<sup>_f_0+</sup> 3( _c_ 2+ _<u>f</u>_ <u>0</u> _t_ <u>)+(</u> _c_ 2+ _<u>f</u>_ <u>0</u> _t_ 32 _−_ 2 _<u>f</u>_ <u>0)++4(</u> _c_ 2 _−f_ <u>0</u> _t_ <u>)+</u> _−_ 8<sup><u>1</u>(</sup><sup>_c_2</sup><sup>_−t_)+</sup><sup>_−_</sup><sup><u>1</u></sup> 5<sup>_f_0</sup><sup>_t_, so Λ(</sup><sup>_z, c_2) = Ψ</sup> sm<sup>_′_(</sup><sup>_z_)+</sup><sup>_λK_(</sup><sup>_z, c_2).Differentiating</sup> Ψ<sup>_′_</sup> sm<sup>off</sup><sup>_{a_1</sup><sup>_, a_2</sup><sup>_, c_2</sup><sup>_}_andnoting</sup><sup>_a_2=</sup> _f_<sup>_<u>c</u>_</sup><sup><u>2</u></sup> 0<sup>_≤c_2gives(5.2).Writing</sup><sup>_K_kink(</sup><sup>_t_) =</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u>((</sup><sup>_t −a_1)+ + (</sup><sup>_a_2</sup><sup>_−t_)+)</sup> yields the three slopes of _K_ kink<sup>_′_.ByProposition4.1(1),</sup><sup>_F_(</sup><sup>_f_0;</sup><sup>_c_1</sup><sup>_, c_2)</sup><sup>_≤F_up(</sup><sup>_f_0;</sup><sup>_c_1</sup><sup>_, c_2) = Ψsm(</sup><sup>_c_1) +</sup> _K_ kink( _c_ 1) +<sup><u>(</u></sup><sup>_c_2</sup><sup>_−_</sup> 32<sup>_<u>f</u>_</sup><sup><u>0)+</u></sup> _−_<sup><u>1</u></sup> 8<sup>_c_2</sup><sup>_−_</sup> 10<sup><u>1</u></sup><sup>_c_</sup> 2<sup>2;subtractingtheexactidentityat</sup><sup>_c_1=</sup><sup>_z_proves(5.1).</sup> 

27 

(3) Putting _z_ =<sup>5</sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup> 4<sup>_−_1</sup> over the denominator 640 _f_ 0 gives<sup>_<u>Q</u>_</sup> 640<sup><u>(</u></sup><sup>_<u>f</u>_</sup> _f_<sup><u>0</u></sup> 0<sup><u>)</u>with</sup><sup>_Q_(</sup><sup>_f_0) :=</sup><sup>_−_60</sup><sup>_f_</sup> 0<sup>3+ 167</sup><sup>_f_</sup> 0<sup>2</sup><sup>_−_</sup> 132 _f_ 0 + 20. Writing _f_ 0 = 3<sup><u>4</u>+</sup><sup>_t_(</sup><sup>_t ∈_[</sup><sup>_−_</sup><sup><u>1</u></sup> 3<sup>_,_</sup><sup><u>1</u></sup> 3<sup>])andusing73 + 60</sup><sup>_t ≥_53,</sup> 



<!-- Start of picture text -->
Q =  − 4 t  + 10 − 536<br>(︂ 43 +  t )︂ 3 − 20 3 t − 73 t 2  − 60 t 3 ≤− 53 (︂ 159 )︂2 477 ≤− 536 477 < − 28 25 ,<br><!-- End of picture text -->

as 536 _·_ 25 = 13400 _>_ 13356 = 28 _·_ 477. Dividing by 640 _f_ 0 _>_ 0 gives (5.3). (4) Since _yg_<sup>_′_(</sup><sup>_ξ_)hasslope+1in</sup><sup>_s_0off</sup><sup>_{g}_,</sup><sup>_yg_(</sup><sup>_x_)=</sup> ∫︁0 _x_<sup>_y_</sup> _g_<sup>_′_isnondecreasingin</sup><sup>_s_0.Next,</sup><sup>_M∈_</sup> _C_<sup>1</sup> ([0 _, ∞_ )). Where _s_ 0 + 32<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_−α_1</sup><sup>_r≤_0,wehave</sup><sup>_M′_(</sup><sup>_r_)=</sup><sup>_s_0+</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_−α_1</sup><sup>_r≤−_</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_<_0.</sup> Where _s_ 0 + 32<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_−α_1</sup><sup>_r>_0,using</sup><sup>_α_2</sup><sup>_−α_1=</sup> 32<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_>_0and</sup><sup>_r≥_0gives</sup> 



<!-- Start of picture text -->
f 0<br>M ′ ( r ) = ( α 2  − α 1)( s 0 + 64 f 0 − α 1 r )  − α 1 64 ≤ f 0 s 0  − 27 f 0  − 20 ≤ 0 .<br>α 2 32 α 2 (︂ 320 )︂<br><!-- End of picture text -->

Hence _M_ is nonincreasing on [0 _, ∞_ ). Because max[0 _,g_ ] _yg ≤_<sup><u>(</u></sup><sup>_s_</sup><sup><u>0+</u></sup> 2<sup>_<u>f</u>_</sup> _α_<sup><u>0</u></sup> 1<sup>_<u>/</u>_64)2</sup> and sup _x≥g yg_ ( _x_ ) = _M_ ( _g_ ) _≤ M_ ( _g_ 0) for _g_ 0 _∈_ [0 _, g_ ], (5.4) holds. Finally, 0 _< s_ 0 + 64<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_≤_</sup><sup>_<u>α</u>_</sup> 2<sup><u>1</u>gives</sup><sup>_s_</sup> _s_<sup><u>0</u></sup> 0<sup><u>+</u></sup> +<sup>_<u>f</u>_</sup> _f_<sup><u>0</u></sup> 0<sup>_<u>/</u>_</sup> _/_<sup>32</sup> 64<sup>_≥_1 +</sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup> _α_<sup>_<u>/</u>_</sup> 1<sup>32</sup> =<sup>_<u>α</u>_</sup> _α_<sup><u>2</u></sup> 1<sup>_>_1,so</sup> (<sup>_s_</sup> _s_<sup><u>0</u></sup> 0<sup><u>+</u></sup> +<sup>_<u>f</u>_</sup> _f_<sup><u>0</u></sup> 0<sup>_<u>/</u>_</sup> _/_<sup>32</sup> 64<sup>)2</sup><sup>_>_</sup> _α_<sup>_<u>α</u>_</sup> 1<sup><u>2</u>,proving</sup><sup><u>(</u></sup><sup>_s_</sup><sup><u>0+</u></sup> 2<sup>_<u>f</u>_</sup> _α_<sup><u>0</u></sup> 1<sup>_<u>/</u>_64)2</sup> _< M_ (0) and (5.5). 

### **5.2 Certification on the Low-Gate Region** _z ∈_ [<sup><u>1</u></sup> 4<sup>_,_1]</sup> 

On _z ∈_ [<sup><u>1</u></sup> 4<sup>_,_1],</sup><sup>_f_(</sup><sup>_z_) = 1cancelsthe(</sup><sup>_c_2</sup><sup>_−c_1)</sup> +<sup>2termsin</sup><sup>_F_identically,reducing</sup><sup>_H_toexactnegative-</sup> definite quadratics in ( _z, c_ 2 _, d_ ) ( _d_ := _c_ 1 _− z_ ) plus _J_ (1; _c_ 1 _, c_ 2), _−λKd_ , and _E_ var. Splitting at _z_ =<sup><u>7</u></sup> 8 (where _λK_ activates and _E_ var drops fourfold) and _c_ 2 = 1 (where _J_ changes sign regime) certifies every subcase via exact square completions. 

**Lemma 5.2** (Exact Certification on _z ∈_ [<sup><u>1</u></sup> 4<sup>_,_1])</sup><sup>**.**</sup><sup>_Forevery_(</sup><sup>_z, c_1</sup><sup>_, c_2)</sup><sup>_∈_[</sup><sup><u>1</u></sup> 4<sup>_,_1]</sup><sup>_×_[</sup><sup><u>1</u></sup> 4<sup>_,_4]2</sup><sup>_,wehave_</sup> _H_ ( _z, c_ 1 _, c_ 2) _≤−_ 30001<sup>_._</sup> 

_Proof._ Set _d_ := _c_ 1 _− z_ . Since _f_ 0 = 1, Ψ<sup>_′_</sup> sm<sup>(</sup><sup>_z_)=</sup><sup><u>1</u></sup> 8<sup>+3(</sup><sup>_c_2+</sup><sup>_z_</sup><sup><u>)+(</u></sup> 32<sup>_c_2+</sup><sup>_z−_2)+</sup> _−_<sup><u>1</u></sup> 5<sup>_z_.Weestablishthe</sup> structural reduction in each case and compile all 19 exhaustive subcase evaluations in Table 2 (Appendix A), each satisfying _H ≤−_ 30001<sup>.</sup> **Case 1:** _z ∈_ [<sup><u>1</u></sup> 4<sup>_,_</sup><sup><u>7</u></sup> 8<sup>]</sup><sup>**and**</sup><sup>_c_2</sup><sup>_∈_[</sup> 4<sup><u>1</u></sup><sup>_,_1]</sup><sup>**.**Here</sup><sup>_λK_= 0and</sup><sup>_z_+</sup><sup>_c_2</sup><sup>_<_2,soexactexpansionof(4.8)yields</sup> 



<!-- Start of picture text -->
+<br>H ( z, c 1 , c 2) =  − 17 2 − 17 +  J (1; c 1 , c 2) +  E var( z ; c 1 , c 2) , (5.6)<br>320 ( z − c 2)2  − 80 1 c 2 320 d 2 + ( c 1 +  c 64 2  − 2)2<br><!-- End of picture text -->

and completing the square in _c_ 2 gives 



<!-- Start of picture text -->
− 17 − 17<br>2 =  − 21 c 2  − 17 (5.7)<br>320 ( z − c 2)2  − 80 1 c 2 320 (︂ 21 z )︂2 1680 z 2 ≤− 1680 17 z 2 .<br><!-- End of picture text -->

 _Subcase 1(a) (c_ 1 + _c_ 2 _≤_ 2 _, c_ 1 _≥ c_ 2 _):_ Here _J_ = 0 and ( _c_ 1 + _c_ 2 _−_ 2)+ = 0. For _z >_<sup><u>3</u></sup> 4<sup>,</sup><sup>_c_2</sup><sup>_≥_</sup><sup><u>5</u></sup> 8<sup>,or</sup> _b_ :=<sup>_<u>c</u>_</sup><sup><u>1</u></sup><sup>_−_</sup> 2<sup>_<u>c</u>_</sup><sup><u>2</u></sup> _≥_ 5<sup><u>1</u>(using(</sup><sup>_z −c_2)2 +</sup><sup>_d_2</sup><sup>_≥_2</sup><sup>_b_2),(5.6)–(5.7)yieldrows1a.1–1a.3ofTable2.When</sup> _z ≤_<sup><u>3</u></sup> 4<sup>,</sup><sup>_c_2</sup><sup>_<_</sup><sup><u>5</u></sup> 8<sup>,and</sup><sup>_b ∈_[0</sup><sup>_,_</sup><sup><u>1</u></sup> 5<sup>),put</sup><sup>_a_0:=</sup><sup>_c_2</sup><sup>_−_</sup> 4<sup><u>1</u></sup><sup>_∈_[0</sup><sup>_,_</sup> 8<sup><u>3</u>).Convexityof</sup><sup>_y↦→y_3withweights(</sup> 4<sup><u>3</u></sup><sup>_,_</sup><sup><u>1</u></sup> 4<sup>)</sup> gives ( _a_ 0 + _b_ )<sup>3</sup> _≤_<sup><u>16</u></sup> 9<sup>_a_</sup> 0<sup>3+ 16</sup><sup>_b_3,whence</sup> 1625<sup>_·_16</sup><sup>_b_3</sup><sup>_≤_</sup> 81<sup><u>4</u>((</sup><sup>_z −c_2)2 +</sup><sup>_d_2)</sup><sup>_≤_</sup> 320<sup><u>17</u>((</sup><sup>_z −c_2)2 +</sup><sup>_d_2)and</sup> 1625<sup>_·_</sup><sup><u>16</u></sup> 9<sup>_a_</sup> 0<sup>3</sup><sup>_≤_</sup> 2435<sup>_a_</sup> 0<sup>2.Thus</sup><sup>_H ≤g_1(</sup><sup>_c_2) :=</sup><sup>_−_</sup> 80<sup><u>1</u></sup><sup>_c_</sup> 2<sup>2+</sup> 243<sup><u>5</u>(</sup><sup>_c_2</sup><sup>_−_</sup> 4<sup><u>1</u>)2, which is convex (</sup><sup>_g_</sup> 1<sup>_′′_=</sup> 243<sup><u>10</u></sup><sup>_−_</sup> 40<sup><u>1</u></sup><sup>_>_0)</sup> and maximized at an endpoint of [<sup><u>1</u></sup> 4<sup>_,_</sup><sup><u>5</u></sup> 8<sup>](row1a.4).</sup> 

28 

-  _Subcase 1(b) (c_ 1 _< c_ 2 _):_ Here _J_ = 64(1<sup><u>(</u></sup><sup>_c_2</sup><sup>_−_</sup> _−_<sup>_c_1</sup> _c_<sup><u>)</u></sup> 1<sup>2</sup> )<sup>.If</sup><sup>_z>_</sup> 4<sup><u>3</u>and</sup><sup>_c_2</sup><sup>_<_</sup> 107<sup>,then1</sup><sup>_−c_1</sup><sup>_>_</sup> 103<sup>and</sup> _|d| > c_ 2 _− c_ 1, so _J −_ 320<sup><u>17</u></sup><sup>_d_2</sup><sup>_<_(</sup> 96<sup><u>5</u></sup><sup>_−_</sup> 320<sup><u>17</u>)</sup><sup>_d_2</sup><sup>_<_0(row1b.1).Otherwise(</sup><sup>_z≤_</sup> 4<sup><u>3</u>or</sup><sup>_c_2</sup><sup>_≥_</sup> 107<sup>),we</sup> have _E_ var _≤_ 1401<sup>_c_</sup> 2<sup>2:if</sup><sup>_c_2</sup><sup>_≥_</sup> 107<sup>thisuses</sup> 15365<sup>_<_</sup> 20007<sup>=</sup> 1401<sup>(</sup> 10<sup><u>7</u>)2;if</sup><sup>_z≤_</sup> 4<sup><u>3</u>and</sup><sup>_c_2</sup><sup>_<_</sup> 107<sup>,ituses</sup> <u>5</u> _−_<sup><u>1</u></sup> <u>5 9 1</u> 

- 162<sup>(</sup><sup>_<u>c</u>_</sup><sup><u>1+</u></sup> 2<sup>_<u>c</u>_</sup><sup><u>2</u></sup> 4<sup>)</sup> +<sup>3</sup><sup>_≤_</sup> 162<sup>_·_</sup> 20<sup><u>9</u></sup><sup>_·_</sup> 196<sup><u>81</u></sup><sup>_c_</sup> 2<sup>2=</sup> 1568<sup>_c_</sup> 2<sup>2</sup><sup>_<_</sup> 140<sup>_c_</sup> 2<sup>2.Setting</sup><sup>_u_:=</sup><sup>_c_2</sup><sup>_−c_1</sup><sup>_>_0,</sup><sup>_s_:= 1</sup><sup>_−c_2</sup><sup>_∈_[0</sup><sup>_,_</sup> 4<sup><u>3</u>],</sup> and _A_ 0( _s_ ) := 14<sup><u>3</u>(16(1</sup><sup>_−s_)2</sup><sup>_−_1)</sup><sup>_≥_0(using(</sup><sup>_z −c_2)2 +</sup><sup>_d_2</sup><sup>_≥_</sup> 2<sup><u>1</u></sup><sup>_u_2and</sup> 801<sup>_−_</sup> 1401<sup>=</sup> 5603<sup>)yields</sup> 



<!-- Start of picture text -->
u 2 3<br>H ( z, c 1 , c 2)  ≤ 64( s  +  u ) − 640 17 u 2  − 560 (1  − s )2<br>3<br>=  − .<br>8960 − 17 u 3 + (17 s − 640( 10) u s 2  +  +  u  A ) 0( s ) u  +  sA 0( s )<br><!-- End of picture text -->

The numerator is manifestly nonnegative for _s ≥_<sup><u>10</u></sup> 17<sup>,andfor</sup><sup>_s ∈_[0</sup><sup>_,_</sup> 17<sup><u>10</u>]thequadratic17</sup><sup>_u_2 +</sup> (17 _s −_ 10) _u_ + _A_ 0( _s_ ) has negative discriminant since 68 _A_ 0( _s_ ) _−_ (10 _−_ 17 _s_ )<sup>2</sup> =<sup><u>830</u></sup><sup>_−_</sup><sup><u>884</u></sup> 7<sup>_<u>s−</u>_</sup><sup><u>391</u></sup><sup>_<u>s</u>_2</sup> _≥_ <u>2970119</u><sup>_>_0(row1b.2).</sup> 



<!-- Start of picture text -->
 Subcase 1(c) (c 1 +  c 2 > 2 ): Here c 1 > 2  − c 2 ≥ 1 ≥ c 2, so J = ( c 64( 1+ c c 1 2 − − 1) 2)2 ≤ c 1+ 64 c 2 − 2 . Setting<br>a 0 := 1  − z ≥ 0, b 0 := 1  − c 2 ≥ 0, and  t  :=  c 1 +  c 2  − 2  >  0 gives  d 2 + ( z − c 2) 2 ≥ t 2 + 2 b 2 0 , whence<br>− 3 − 19 − 17 5<br>H ( z, c 1 , c 2)  ≤ b 0  − 2 (5.8)<br>(︂ 80 t 2 + 64 t )︂ 160 (︂ 19 )︂2 1520 + 1536 ≤− 97280 613 .<br><!-- End of picture text -->

**Case 2:** _z ∈_ [<sup><u>1</u></sup> 4<sup>_,_</sup><sup><u>7</u></sup> 8<sup>]</sup><sup>**and**</sup><sup>_c_2</sup><sup>_∈_(1</sup><sup>_,_4]</sup><sup>**.**Here</sup><sup>_λK_=0and</sup><sup>_E_var</sup><sup>_≤_</sup> 15365<sup>.Define</sup><sup>_F_(+</sup><sup>_,_+)(</sup><sup>_c_1</sup><sup>_, c_2):=</sup> _−_ 80<sup><u>3</u></sup><sup>_c_</sup> 1<sup>2+</sup> 8<sup><u>1</u></sup><sup>_c_1</sup><sup>_c_2</sup><sup>_−_</sup> 80<sup><u>3</u></sup><sup>_c_</sup> 2<sup>2</sup><sup>_−_</sup> 16<sup><u>1</u></sup><sup>_c_1 +</sup><sup><u>1</u></sup> 8<sup>(</sup><sup>_c_1</sup><sup>_−c_2).ByLemma5.1(1)and</sup><sup>_c_2</sup><sup>_>_1,exactsimplificationgives</sup> 



<!-- Start of picture text -->
⎧⎪0 , c 1 ∈ [2  − c 2 , c 2] ,<br>⎪ ( c 1 −c 2) 2<br>F (1; c 1 , c 2)  − F (+ , +)( c 1 , c 2) = ⎨ 64( c 1 − 1) ≤ c 1 64 −c 2 , c 1 > c 2 , (5.9)<br>⎪<br>⎪ c 1(2 −c 1 −c 2) 2<br>⎩ 64(1 −c 1) ≤ min{︁ 2561 , 2 −c 64 1 −c 2 }︁ , c 1 <  2  − c 2 ,<br><!-- End of picture text -->

and along the diagonal _c_ 1 = _z_ (for all ( _z, c_ 2) _∈_ [<sup><u>1</u></sup> 4<sup>_,_1]</sup><sup>_×_(1</sup><sup>_,_4]),</sup> 



<!-- Start of picture text -->
F (+ , +)( z, c 2)  − (︂ 18 − 80 1 c 2 )︂( z − c 2) =  − 20 1 (︂ c 2  − 11 8 z )︂2 − z (80 1280  − 73 z ) . (5.10)<br><!-- End of picture text -->

The convex quadratic _−_<sup>_z_</sup><sup><u>(80</u></sup> 1280<sup>_−_73</sup><sup>_z_</sup><sup><u>)</u></sup> attains its maximum at endpoints ( _−_ 81920<sup><u>903</u>on[</sup> 4<sup><u>1</u></sup><sup>_,_</sup><sup><u>7</u></sup> 8<sup>],</sup><sup>_−_</sup> 12807<sup>on</sup> [<sup><u>7</u></sup> 8<sup>_,_1]).</sup> 

-  _Subcase 2(a) (z_ + _c_ 2 _≥_ 2 _):_ Here Λ = _∂c_ 1 _F_ (+ _,_ +)( _z, c_ 2) and (5.9) gives _F − F_ (+ _,_ +) _≤_<sup>_<u>|</u>_</sup> 64<sup>_d|_,sothe</sup> fiber excess is at most _−_ 80<sup><u>3</u></sup><sup>_d_2 +</sup><sup>_<u>|</u>_</sup> 64<sup>_d|≤_</sup> 30725<sup>(row2a).</sup> 

-  _Subcase 2(b) (z_ + _c_ 2 _<_ 2 _):_ Here _F_ (+ _,_ +)( _c_ 1 _, c_ 2) _− F_ (+ _,_ +)( _z, c_ 2) _−_ Λ _d_ = _−_ 80<sup><u>3</u></sup><sup>_d_2</sup><sup>_−_</sup><sup><u>2</u></sup><sup>_−_</sup> 32<sup>_<u>z−c</u>_</sup><sup><u>2</u></sup> _d_ . By (5.9), the fiber excess is at most 2561<sup>for</sup><sup>_d ≥_0andatmost</sup> 2561<sup>+</sup> 7685<sup>(1</sup><sup>_−z_)2for</sup><sup>_d ≤_0.Using</sup><sup>_c_2</sup><sup>_>_1</sup> and 2561<sup>+</sup> 15365<sup>=</sup> 153611<sup>,</sup> _H_ ( _z, c_ 1 _, c_ 2) _≤−_ 20<sup>1</sup> (︂1 _−_<sup>11</sup> 8<sup>_z_</sup> )︂2+<sup>_−z_</sup><sup><u>(80</u></sup> 1280<sup>_−_73</sup><sup>_z_</sup><sup><u>)</u></sup> + 7685<sup>(1</sup><sup>_−z_)2 +</sup> 153611<sup>_._</sup> 

On [ 11<sup><u>8</u></sup><sup>_,_</sup> 8<sup><u>7</u>]webound(1</sup><sup>_−z_)2</sup><sup>_≤_(</sup> 11<sup><u>3</u>)2;on[</sup><sup><u>1</u></sup> 4<sup>_,_</sup> 11<sup><u>8</u>]thefirstthreetermsformaquadratic</sup><sup>_g_2(</sup><sup>_z_)</sup> with _g_ 2<sup>_′_(</sup><sup>_z_) =</sup> 1920<sup><u>119</u>(1</sup><sup>_−z_)</sup><sup>_>_0,maximizedat</sup> 118<sup>(rows2b.1–2b.2).</sup> 

29 

**Case 3:** _z ∈_ (<sup><u>7</u></sup> 8<sup>_,_1]</sup><sup>**and**</sup><sup>_c_2</sup><sup>_∈_[</sup> 4<sup><u>1</u></sup><sup>_,_4]</sup><sup>**.**Here</sup><sup>_E_var=</sup> 61445<sup>_<_</sup> 100009<sup>and0</sup><sup>_≤λK_(</sup><sup>_z, c_2)</sup><sup>_≤_</sup> 641<sup>(with</sup> _λK ≤_ 1281<sup>when</sup><sup>_c_2</sup><sup>_≤z_).</sup> 

-  _Subcase 3(a) (c_ 2 _∈_ [<sup><u>1</u></sup> 4<sup>_,_1]</sup><sup>_):_Equation(5.6)acquiresonly</sup><sup>_−λKd_,and(5.7)gives</sup><sup>_−_</sup> 320<sup><u>17</u>(</sup><sup>_z −c_2)2</sup><sup>_−_</sup> <u>1 1</u> 

- 80<sup>_c_</sup> 2<sup>2</sup><sup>_< −_</sup> 15360<sup><u>119</u>.For</sup><sup>_d ≥_0,</sup><sup>_−λKd ≤_0,covering</sup><sup>_c_1</sup><sup>_≥c_2(</sup><sup>_J_= 0),</sup><sup>_c_1</sup><sup>_< c_2(</sup><sup>_J≤_</sup><sup>_<u>c</u>_</sup><sup><u>2</u></sup> 64<sup>_−c_</sup><sup><u>1</u></sup> _<_ 512<sup>),and</sup> _c_ 1 + _c_ 2 _>_ 2 (via (5.8)). For _d <_ 0, _J ≤_<sup><u>(</u></sup><sup>_c_2</sup><sup>_−z_</sup> 64<sup><u>)++</u></sup><sup>_<u>|d|</u>_</sup> , and completing the square in _|d|_ handles both _c_ 2 _≤ z_ and _c_ 2 _∈_ ( _z,_ 1] (rows 3a.1–3a.4). 

-  _Subcase 3(b) (c_ 2 _∈_ (1 _,_ 4] _, z_ + _c_ 2 _<_ 2 _):_ For _d ≥_ 0, _−λKd ≤_ 0 combines with Subcase 2(b) (row 3b.1). For _d <_ 0, we have _c_ 1 _< z <_ 2 _− c_ 2 _<_ 1 _< c_ 2, Ψ<sup>_′′_</sup> sm<sup>=</sup><sup>_−_</sup> 160<sup><u>17</u>on(</sup><sup>_−∞,_2</sup><sup>_−c_2),and</sup> _−∂t_ [︁ 64(1( _c_ 2 _−−t_ <u>)</u> _t_ 2) ]︁ =<sup><u>(1</u></sup><sup>_−_</sup> 64(1<sup>_t_</sup><sup><u>)2</u></sup><sup>_−_</sup> _−_<sup><u>(</u></sup><sup>_c_</sup> _t_<sup>2</sup> )<sup>_−_21)2</sup> _∈_ (0 _,_ 64<sup><u>1</u>)on[</sup> 4<sup><u>1</u></sup><sup>_, z_].Hence</sup><sup>_J_(1;</sup><sup>_c_1</sup><sup>_, c_2)</sup><sup>_−J_(1;</sup><sup>_z, c_2)</sup><sup>_−λKd≤_</sup><sup>_<u>|</u>_</sup> 32<sup>_d|_</sup> and _H ≤ G_ ( _z, c_ 2) + 10885<sup>+</sup> 61445<sup>.Setting</sup><sup>_w_:=2</sup><sup>_−z −c_2</sup><sup>_∈_(0</sup><sup>_,_1</sup><sup>_−z_)andusing</sup> 64(1 _<u>zw−</u>_<sup>2</sup> _z_ )<sup>_<_</sup><sup>_<u>zw</u>_</sup> 64 in (5.9)–(5.10) yields 



<!-- Start of picture text -->
G ( z, c 2)  < q ( z ) +  w − w , q ( z ) :=  − z (80  − 73 z ) − 1 .<br>(︂ 64  − 32071 z 20 ) 1280 20 (︂ 198 z − 2 )︂2<br>On [ 15 16 ,  1), 64  − 71 z <  0 and q′ ( z ) = 3(11 80 − 12 z ) <  0; on ( 7 8 , 15 16 ], convexity bounds − z (80 1280 − 73 z ) at<br>15 3<br><<br>16 while w < 1 8 and 64 320 − 71 z 512 (rows 3b.2–3b.3).<br><!-- End of picture text -->

-  _Subcase 3(c) (c_ 2 _∈_ (1 _,_ 4] _, z_ + _c_ 2 _≥_ 2 _):_ Here _G_ mid = _G_ = _−_<sup>_z_</sup><sup><u>(80</u></sup> 1280<sup>_−_73</sup><sup>_z_</sup><sup><u>)</u></sup> _−_ 20<sup><u>1</u>(</sup><sup>_c_2</sup><sup>_−_</sup><sup><u>11</u></sup> 8<sup>_z_)2,and(5.1)</sup> applies. For _c_ 1 _≥ z_ , Ψ<sup>_′′_</sup> sm<sup>=</sup><sup>_−_</sup> 40<sup><u>3</u>and</sup><sup>_K_</sup> kink<sup>_′−λK≤_</sup> 641<sup>give</sup><sup>_h_comb</sup><sup>_≤_</sup> 30725<sup>.For</sup><sup>_c_1</sup><sup>_<z_,set</sup> _u_ := _z−c_ 1 _>_ 0, _h_<sup>˜</sup> ( _u_ ) := _h_ comb( _z−u_ ), and _u_ 0 := _z_ + _c_ 2 _−_ 2 _≥_ 0. On (0 _, u_ 0), _h_<sup>˜</sup><sup>_′_</sup> ( _u_ ) _≤_ 64<sup><u>1</u></sup><sup>_−_</sup> 40<sup><u>3</u></sup><sup>_u_(same</sup> 30725<sup>bound);on(</sup><sup>_u_0</sup><sup>_, ∞_),</sup><sup>_h_˜</sup><sup>_′′_=</sup><sup>_−_</sup> 160<sup><u>17</u>and</sup><sup>_h_˜</sup><sup>_′_(</sup><sup>_u_</sup> 0<sup>+)</sup><sup>_≤_</sup> 321<sup>_−_</sup> 40<sup><u>3</u></sup><sup>_u_0givesup</sup><sup>_u≥u_</sup> 0<sup>_h_˜(</sup><sup>_u_)</sup><sup>_≤R_0(</sup><sup>_u_0):=</sup> _<u>u</u>_ 640<sup>_−_</sup> 803<sup>_u_</sup> 0<sup>2+</sup><sup><u>80</u></sup> 17<sup>(</sup> 32<sup><u>1</u></sup><sup>_−_</sup> 403<sup>_u_0)</sup> +<sup>2.If</sup><sup>_u_0</sup><sup>_≥_</sup> 125<sup>,</sup><sup>_R_0(</sup><sup>_u_0)</sup><sup>_≤_</sup> 30725<sup>(row3c.1).If</sup><sup>_u_0</sup><sup>_∈_[0</sup><sup>_,_</sup> 12<sup><u>5</u>),then</sup> _R_ 0( _u_ 0) _≤_ 10885<sup>_−_</sup> 10887<sup>_u_0(whichalsodominatesthe(0</sup><sup>_, u_0)bound</sup> 30725<sup>,since</sup> 10885<sup>_−_</sup> 10887<sup>_·_</sup> 12<sup><u>5</u>=</sup> <u>25 5 7 7 7</u> 

- 13056<sup>_>_</sup> 3072<sup>),andmaximizing</sup><sup>_−_</sup> 20<sup><u>1</u>((</sup><sup><u>19</u></sup> 8<sup>_z−_2)</sup><sup>_−u_0)2</sup><sup>_−_</sup> 1088<sup>_u_0</sup><sup>_≤−_</sup> 1088<sup>(</sup><sup><u>19</u></sup> 8<sup>_z−_2) + 5(</sup> 1088<sup>)2</sup> 

- (with 5( 10887<sup>)2</sup><sup>_<_</sup> 100003<sup>)yieldsastrictlyconvexupperboundin</sup><sup>_z_evaluatedat</sup><sup>_z∈{_</sup><sup><u>7</u></sup> 8<sup>_,_1</sup><sup>_}_</sup> (row 3c.2). 

### **5.3 Diagonal and Full Certification on the High-Gate Region** _z ∈_ [1 _,_ 4] 

On _z ∈_ [1 _,_ 4] with _f_ 0 := _f_ ( _z_ ), we always have _f_ 0(2 _− z_ ) _≤ f_ 0 _≤ z ≤ f_ 0 _z_ : on [1 _,_ 2] ( _f_ 0 =<sup><u>4</u></sup><sup>_<u>z</u>_</sup> 5<sup><u>+1</u>)this</sup> follows from _z − f_ 0 =<sup>_<u>z−</u>_</sup> 5<sup><u>1</u></sup> _≥_ 0 and _z − f_ 0(2 _− z_ ) =<sup>2(</sup><sup>_z−_1)(</sup> 5<sup>2</sup><sup>_z_</sup><sup><u>+1)</u></sup> _≥_ 0, and on [2 _,_ 4] ( _f_ 0 =<sup><u>9</u></sup> 5<sup>)itis</sup> immediate. These breakpoints partition _c_ 2 _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]into</sup><sup>_RegimeI_(</sup><sup>_c_2</sup><sup>_≤f_0(2</sup><sup>_−z_),nonemptyonlyfor</sup> _z ∈_ [1 _,_ 2]), _Regime IIa-low_ ( _c_ 2 _∈_ ( _f_ 0(2 _− z_ ) _, f_ 0]), _Regimes IIa-high and IIb_ ( _c_ 2 _∈_ [ _f_ 0 _, z_ ] and [ _z, f_ 0 _z_ ]), and _Regime III_ ( _c_ 2 _≥ f_ 0 _z_ ). 

Lemma 5.3 certifies exact negative bounds on _G_ mid( _z, c_ 2) across all four regimes by eliminating _c_ 2 into low-degree univariate polynomials and verifying monotonicity or convexity. 



<!-- Start of picture text -->
Lemma 5.3 (Exact Diagonal Bounds on z ∈ [1 ,  4]) . Let ( z, c 2)  ∈ [1 ,  4]  ×  [ 1 4 ,  4] and f 0 :=  f ( z ) .<br>(1) (Regime I: z ∈ [1 ,  2], c 2 ≤ f 0(2  − z )). G mid =  G ≤− 150 1 , and on [1 , 28 25 ] , G mid ≤− 5000 43 .<br>(2) (Regime III: c 2 ≥ f 0 z ). With g III( z ) := ( 1280 201 − 10 1 f 0) z 2  − 2 − 16 f 0 z,<br>G mid( z, c 2) =  G ( z, c 2) =  − 1 c 2  − 11 +  g III( z ) ,<br>20 (︂ 8 z )︂2<br><!-- End of picture text -->

_where g_ III( _z_ ) _is at most −_ 200000739<sup>_on_[1</sup><sup>_,_2]</sup><sup>_,−_</sup> 4096<sup><u>19</u></sup><sup>_on_[</sup> 4<sup><u>5</u></sup><sup>_,_2]</sup><sup>_,−_</sup> 3200000<sup><u>18967</u></sup><sup>_on_[</sup><sup><u>13</u></sup> 10<sup>_,_2]</sup><sup>_,−_</sup> 800000<sup><u>8351</u></sup><sup>_on_</sup> [<sup><u>7</u></sup> 5<sup>_,_2]</sup><sup>_,−_</sup> 100<sup><u>7</u></sup><sup>_on_[</sup><sup><u>11</u></sup> 6<sup>_,_2]</sup><sup>_,and−_</sup> 10<sup><u>1</u></sup><sup>_on_[2</sup><sup>_,_4]</sup><sup>_.Alongc_2=</sup><sup>_f_0</sup><sup>_z,G_mid(</sup><sup>_z, f_0</sup><sup>_z_)</sup><sup>_≤−_</sup> 10007<sup>_on_[1</sup><sup>_,_</sup><sup><u>21</u></sup> 16<sup>]</sup><sup>_and_</sup> _≤−_ 32000<sup><u>249</u></sup><sup>_on_[1</sup><sup>_,_</sup> 20<sup><u>23</u>]</sup><sup>_._</sup> 

30 

- _(3)_ (Regime IIa-low: _c_ 2 _∈_ ( _f_ 0(2 _− z_ ) _, f_ 0]). _G_ mid( _z, c_ 2) _is at most −_ 250<sup><u>1</u></sup><sup>_on_[1</sup><sup>_,_2]</sup><sup>_,−_</sup> 5000<sup><u>29</u></sup><sup>_on_[1</sup><sup>_,_</sup><sup><u>4</u></sup> 3<sup>]</sup><sup>_,_</sup> _−_ 125<sup><u>1</u></sup><sup>_on_[1</sup><sup>_,_</sup><sup><u>6</u></sup> 5<sup>]</sup><sup>_∪_[</sup><sup><u>11</u></sup> 6<sup>_,_2]</sup><sup>_,and−_</sup> 200<sup><u>3</u></sup><sup>_on_[2</sup><sup>_,_4]</sup><sup>_._</sup> 

- _(4)_ (Regimes IIa-high and IIb: _c_ 2 _∈_ [ _f_ 0 _, f_ 0 _z_ ]). _G_ mid( _z, c_ 2) _is at most −_ 10007<sup>_on_[1</sup><sup>_,_</sup><sup><u>11</u></sup> 6<sup>]</sup><sup>_,−_</sup> 32000<sup><u>249</u></sup><sup>_on_</sup> [1 _,_<sup><u>23</u></sup> 20<sup>]</sup><sup>_,−_</sup> 8000<sup><u>61</u></sup><sup>_on_[</sup> 2<sup><u>3</u></sup><sup>_,_</sup><sup><u>11</u></sup> 6<sup>]</sup><sup>_,−_</sup> 100<sup><u>1</u></sup><sup>_on_[</sup><sup><u>11</u></sup> 6<sup>_,_2]</sup><sup>_,and−_</sup> 50<sup><u>1</u></sup><sup>_on_[2</sup><sup>_,_4]</sup><sup>_.Forc_2</sup><sup>_∈_[</sup><sup>_z, f_0</sup><sup>_z_]</sup><sup>_,G_mid</sup><sup>_isatmost_</sup> _−_ <u>9</u> 1250<sup>_on_[</sup><sup><u>21</u></sup> 16<sup>_,_</sup><sup><u>11</u></sup> 8<sup>]</sup><sup>_and−_</sup> 8000<sup><u>61</u></sup><sup>_on_[</sup><sup><u>11</u></sup> 8<sup>_,_</sup> 2<sup><u>3</u>]</sup><sup>_._</sup> 

_Proof._ We derive the _c_ 2-elimination and monotonicity/concavity structure in each regime; Table 3 in Appendix A records every exact subinterval evaluation. 

_(1) Regime I._ Here _J_ mid = _J_ = 0, and maximizing the concave quadratic _G_ ( _z, c_ 2) = _−_<sup>3(12</sup> 320<sup>_<u>f</u>_</sup><sup><u>0</u></sup> _f_<sup>_−_</sup> 0<sup>5)</sup> _c_<sup>2</sup> 2<sup>+</sup> 16017<sup>_zc_2+</sup><sup><u>1</u></sup> 8<sup>(</sup><sup>_f_0</sup><sup>_−_1)</sup><sup>_z−_</sup> 320<sup><u>17</u></sup><sup>_f_0</sup><sup>_z_2 over</sup><sup>_c_2 gives</sup><sup>_G_(</sup><sup>_z, c_2)</sup><sup>_≤_</sup><sup><u>1</u></sup> 8<sup>(</sup><sup>_f_0</sup><sup>_−_1)</sup><sup>_z−_17</sup> 240(12<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_z_2(9</sup> _f_ 0<sup>_<u>f</u>_</sup><sup><u>0</u></sup> _−_<sup>_−_</sup> 5)<sup>8).Setting</sup><sup>_t_:=</sup><sup>_z−_1</sup><sup>_∈_[0</sup><sup>_,_1]</sup> and multiplying by 240(35 + 48 _t_ ) _>_ 0 yields _R_ I( _t_ ) :=<sup><u>1</u></sup> 5<sup>(</sup><sup>_−_425</sup><sup>_−_50</sup><sup>_t_+ 287</sup><sup>_t_2</sup><sup>_−_2536</sup><sup>_t_3</sup><sup>_−_2448</sup><sup>_t_4).</sup> Checking 5( _R_ I( _t_ ) + 240 _κ_ (35 + 48 _t_ )) _<_ 0 at _κ ∈{_ 150<sup><u>1</u></sup><sup>_,_</sup> 500043<sup>_}_givesrowsI.1–I.2ofTable3.</sup> _(2) Regime III._ Here _J_ mid = _J_ =<sup>_c_</sup><sup><u>2</u></sup> 16<sup>_−f_</sup><sup><u>0</u>,andcompletingthesquarein</sup><sup>_c_2givesthestated</sup> identity. On [1 _,_ 2], 6400 _g_ III( _z_ ) = _z_ ( _−_ 512 _z_<sup>2</sup> + 1197 _z −_ 720) has derivative _−_ 1536 _z_<sup>2</sup> + 2394 _z −_ 720 (vertex<sup><u>399</u></sup> 512<sup>_<_1,value</sup><sup>_−_</sup><sup><u>1476</u></sup> 25 _<_ 0 at _z_ =<sup><u>6</u></sup> 5<sup>),so</sup><sup>_g_IIIstrictlydecreaseson[</sup><sup><u>6</u></sup> 5<sup>_,_2].On[1</sup><sup>_,_</sup> 4<sup><u>5</u>],writing</sup> _z_ =<sup><u>23</u></sup> 20<sup>+</sup><sup>_u_(</sup><sup>_u∈_[</sup><sup>_−_</sup> 20<sup><u>3</u></sup><sup>_,_</sup> 10<sup><u>1</u>])yields6400</sup><sup>_g_III=</sup><sup>_−_</sup><sup><u>47311</u></sup> 2000<sup>+</sup><sup><u>87</u></sup> 50<sup>_u −_</sup><sup><u>2847</u></sup> 5<sup>_u_2</sup><sup>_−_512</sup><sup>_u_3with</sup><sup><u>2847</u></sup> 5 + 512 _u >_ 490. On [2 _,_ 4], _g_ III( _z_ ) = _−_ 6400<sup><u>147</u></sup><sup>_z_2</sup><sup>_−_</sup> 801<sup>_z_decreases.</sup> Along _c_ 2 = _f_ 0 _z_ for _z_ = <u>54</u><sup>+</sup><sup>_u∈_[1</sup><sup>_,_</sup><sup><u>21</u></sup> 16<sup>],</sup> 32000 _G_ mid( _z, f_ 0 _z_ ) = _−_ 225 _−_ 60 _u −_ 4144 _u_<sup>2</sup> _−_ 4672 _u_<sup>3</sup> _−_ 1024 _u_<sup>4</sup> _≤−_ 225 _−_ 60 _u −_ 3000 _u_<sup>2</sup> (since 4144 + 4672 _u_ + 1024 _u_<sup>2</sup> _≥_ 3040 _>_ 3000 on [ _−_<sup><u>1</u></sup> 4<sup>_,_</sup> 16<sup><u>1</u>]),yieldingrowsIII.1–III.8.</sup> _(3) Regime IIa-low._ Maximizing the concave _c_ 2-quadratic _G_ mid( _z, c_ 2) = _−_<sup>9</sup> 80<sup>_<u>f</u>_</sup><sup><u>0</u></sup> _f_<sup>_−_</sup> 0<sup>5</sup><sup>_c_</sup> 2<sup>2+ (</sup><sup><u>11</u></sup> 80<sup>_z−_</sup> 643<sup>)</sup><sup>_c_2+(</sup> 64<sup><u>5</u></sup><sup>_f_0</sup><sup>_−_</sup> 8<sup><u>1</u>)</sup><sup>_z−_</sup> 803<sup>_f_0</sup><sup>_z_2+</sup> 32<sup>_<u>f</u>_</sup><sup><u>0</u>givesitsvertex</sup><sup>_G_</sup> IIa<sup>_∗_(</sup><sup>_z_).</sup> On [1 _,_ 2] ( _s_ := _z −_<sup><u>3</u></sup> 2<sup>_∈_[</sup><sup>_−_</sup><sup><u>1</u></sup> 2<sup>_,_</sup><sup><u>1</u></sup> 2<sup>]),</sup> _P_ ( _z_ ) := 102400(9 _z −_ 4) _G_<sup>_∗_</sup> IIa<sup>(</sup><sup>_z_) =</sup><sup>_−_4117+396</sup><sup>_s−_32624</sup><sup>_s_2</sup><sup>_−_64192</sup><sup>_s_3</sup><sup>_−_27648</sup><sup>_s_4, with 32624+64192</sup><sup>_s_+</sup> 27648 _s_<sup>2</sup> _≥_ 7440. For the sharper subintervals, _H_ 1( _s_ ) := _P_ (<sup><u>3</u></sup> 2<sup>+</sup><sup>_s_) +</sup> 500029<sup>_·_102400(</sup><sup><u>19</u></sup> 2<sup>+ 9</sup><sup>_s_)and</sup> _H_ 2( _s_ ) := _P_ (<sup><u>3</u></sup> 2<sup>+</sup><sup>_s_) +</sup> 1251<sup>_·_102400(</sup><sup><u>19</u></sup> 2<sup>+ 9</sup><sup>_s_)satisfy</sup><sup>_H_</sup> 1<sup>_′′′_=</sup><sup>_H_</sup> 2<sup>_′′′_=</sup><sup>_−_385152</sup><sup>_−_663552</sup><sup>_s <_0on[</sup><sup>_−_</sup><sup><u>1</u></sup> 2<sup>_,_0]</sup> (making _H_ 1<sup>_′, H_</sup> 2<sup>_′_concave,hencepositiveon[</sup><sup>_−_</sup><sup><u>1</u></sup> 2<sup>_, −_</sup><sup><u>1</u></sup> 6<sup>]fromendpoints),while</sup><sup>_H_</sup> 2<sup>_′<_0on[</sup><sup><u>1</u></sup> 3<sup>_,_</sup> 2<sup><u>1</u>].On</sup> [2 _,_ 4], 1433600 _G_<sup>_∗_</sup> IIa<sup>(</sup><sup>_z_) =</sup><sup>_−_9648</sup><sup>_z_2</sup><sup>_−_37000</sup><sup>_z_+ 90765decreases(rowsIIaL.1–IIaL.5).</sup> _(4) Regimes IIa-high and IIb._ Adding<sup>_c_</sup><sup><u>2</u></sup> 32<sup>_−f_</sup><sup><u>0</u></sup> on _c_ 2 _∈_ [ _f_ 0 _, z_ ] keeps _G_ mid concave in _c_ 2. For _z ∈_ [1 _,_ 2] ( _s_ := _z −_<sup><u>3</u></sup> 2<sup>),8000</sup><sup>_G_mid(</sup><sup>_z, f_0)=</sup><sup>_−_</sup><sup><u>123</u></sup> 2<sup>_−_31</sup><sup>_s −_336</sup><sup>_s_2</sup><sup>_−_240</sup><sup>_s_3and</sup><sup>_∂c_2</sup><sup>_G_mid(</sup><sup>_z, f_0)=</sup><sup><u>103</u></sup> 1600<sup>_−_</sup><sup><u>68</u></sup><sup>_<u>z</u>_.Thus</sup> _G_ mid _≤ G_ mid( _z, f_ 0) on [<sup><u>103</u></sup> 68<sup>_,_2],whileon[1</sup><sup>_,_</sup><sup><u>103</u></sup> 68<sup>]concavityand</sup><sup>_c_2</sup><sup>_−f_0</sup><sup>_≤_</sup><sup>_<u>z−</u>_</sup> 5<sup><u>1</u></sup> give 8000 _G_ mid( _z, c_ 2) _≤ T_ ( _s_ ) := _−_ 61 _−_ 64 _s−_ 404 _s_<sup>2</sup> _−_ 240 _s_<sup>3</sup> and 8000 _G_ mid( _z, z_ ) = _T_ ( _s_ ) _−_ 4(9 _− f_<sup><u>5</u></sup> 0<sup>)(</sup><sup>_z−_1)2.On</sup><sup>_c_2</sup><sup>_∈_[</sup><sup>_z, f_0</sup><sup>_z_] (IIb),</sup> adding 161<sup>(</sup><sup>_c_2</sup><sup>_−z_)2yields leading coefficient5</sup> 80<sup>_−_4</sup> _f_<sup>_<u>f</u>_</sup> 0<sup><u>0</u>and boundary slope</sup><sup>_∂c_2</sup><sup>_G_mid(</sup><sup>_z, z_) =</sup><sup><u>(</u></sup> 80(4<sup>43</sup><sup>_−_</sup> _z_<sup>28</sup> +1)<sup>_z_</sup><sup><u>)</u></sup><sup>_z−_</sup> 64<sup><u>1</u>,</sup> which decreases on [1 _,_ 2] since _dzd_ <u>434</u> _<u>zz−</u>_ +128 _<u>z</u>_<sup>2</sup> =<sup>_−_</sup><sup><u>112</u></sup> (4<sup>_<u>z</u>_</sup> _z_<sup>2</sup><sup>_−_</sup> +1)<sup><u>562</u></sup><sup>_<u>z</u>_</sup><sup><u>+43</u></sup> _<_ 0. Hence _G_ mid( _z, c_ 2) is convex in _c_ 2 on [1 _,_<sup><u>21</u></sup> 16<sup>](boundedbymax</sup><sup>_{G_mid(</sup><sup>_z, z_)</sup><sup>_,G_mid(</sup><sup>_z, f_0</sup><sup>_z_)</sup><sup>_}_),concavewithnegativeslopeon[</sup><sup><u>11</u></sup> 8<sup>_,_2]</sup> (bounded by _G_ mid( _z, z_ )), and concave with slope _≤_ 12801<sup>and</sup><sup>_c_2</sup><sup>_−z≤_</sup><sup><u>33</u></sup> 80<sup>on[</sup><sup><u>21</u></sup> 16<sup>_,_</sup><sup><u>11</u></sup> 8<sup>].On[2</sup><sup>_,_4]</sup> ( _f_ 0 =<sup><u>9</u></sup> 5<sup>),theIIa-highvertexgives1433600</sup><sup>_G_mid</sup><sup>_≤−_9648</sup><sup>_z_2 + 2600</sup><sup>_z_+ 1125,andIIbisconcavewith</sup> _∂c_ 2 _G_ mid( _z, z_ ) = _−_ 720<sup><u>13</u></sup><sup>_z −_</sup> 64<sup><u>1</u></sup><sup>_<_0(rowsIIab.1–IIab.8).</sup> 

We now certify _H ≤−_ 30001<sup>on</sup><sup>_z∈_[1</sup><sup>_,_4].Here</sup><sup>_E_var=</sup> 61445 _<u>f</u>_ <u>0</u><sup>and</sup><sup>_λK_(</sup><sup>_z, c_2) =</sup> 128 _<u>f</u>_ <u>0</u><sup>(1 + min</sup><sup>_{_1</sup><sup>_,_4(</sup><sup>_c_2</sup><sup>_−_</sup> _z_ )+ _}_ ). For _z ∈_ [<sup><u>11</u></sup> 6<sup>_,_4](</sup><sup>_f_0</sup><sup>_≥_</sup><sup><u>5</u></sup> 3<sup>),Ψ</sup> sm<sup>_′′≤_0globallyoffkinks;for</sup><sup>_z∈_[1</sup><sup>_,_</sup><sup><u>11</u></sup> 6<sup>],Lemma5.1(3)–(4)controls</sup> the positive-curvature windows inside ( _a_ 2 _, c_ 2) across all four regimes. 

**Lemma 5.4** (Exact Certification on _z ∈_ [1 _,_ 4]) **.** _For every_ ( _z, c_ 1 _, c_ 2) _∈_ [1 _,_ 4] _×_ [<sup><u>1</u></sup> 4<sup>_,_4]2</sup><sup>_,wehave_</sup> _H_ ( _z, c_ 1 _, c_ 2) _≤−_ 30001<sup>_._</sup> 

_Proof._ Set _f_ 0 := _f_ ( _z_ ) _∈_ [1 _,_ 5<sup><u>9</u>],</sup><sup>_dR_:=(</sup><sup>_c_2</sup><sup>_−z_)+,</sup><sup>_β_:=5</sup><sup>_−_</sup> 40<sup>3</sup><sup>_<u>f</u>_</sup><sup><u>0</u>,and</sup><sup>_γR_:=3</sup> 40<sup>_<u>f</u>_</sup><sup><u>0</u>.Weapply(5.1)and</sup> Lemma 5.1(2), writing _h_<sup>˜</sup> ( _u_ ) := _h_ comb( _z − u_ ) ( _u_ := _z − c_ 1 _>_ 0) on the left fiber _c_ 1 _< z_ , where _h_<sup>˜</sup> (0) = 0, 

31 

_h_ ˜<sup>_′_</sup> ( _u_ ) = Ψ<sup>_′_</sup> sm<sup>(</sup><sup>_z_)</sup><sup>_−_Ψ</sup><sup>_′_</sup> sm<sup>(</sup><sup>_z −u_) +</sup><sup>_λK−K_</sup> kink<sup>_′_(</sup><sup>_z −u_)off</sup><sup>_{z −a_min</sup><sup>_, z −a_max</sup><sup>_}_,and</sup><sup>_h_˜</sup><sup>_′′_(</sup><sup>_u_) = Ψ</sup> sm<sup>_′′_(</sup><sup>_z −u_)</sup> off _{z − a_ 1 _, z − a_ 2 _, z − c_ 2 _}_ . First, define _r_ 1( _f_ 0) := 8 _ff_ 00<sup>2</sup> _−_ 5<sup>and</sup><sup>_r_2(</sup><sup>_f_0) :=</sup> 37 _ff_ 00<sup>2</sup> _−_ 20<sup>.Strictconvexity(</sup><sup>_r_</sup> 1<sup>_′′>_0,</sup><sup>_r_</sup> 2<sup>_′′>_0withglobal</sup> minimum _r_ 2(<sup><u>40</u></sup> 37<sup>) =</sup> 136980<sup>)gives</sup><sup>_r_1(</sup><sup>_f_0)</sup><sup>_≤_</sup><sup><u>1</u></sup> 3<sup>on[1</sup><sup>_,_</sup><sup><u>5</u></sup> 3<sup>]andtheendpointbounds</sup> 

<u>3 49 1 81</u> _r_ 2( _f_ 0) _≤_ 17<sup><u>1</u></sup><sup>_,_</sup> 50<sup>_,_</sup> 795<sup>_,_</sup> 15<sup>_,_</sup> 1165 on [︁1 _,_<sup><u>17</u></sup> 15 ]︁ _,_ [︁1 _,_<sup><u>19</u></sup> 15 ]︁ _,_ [︁1 _,_<sup><u>7</u></sup> 5 ]︁ _,_ [︁1 _,_<sup><u>5</u></sup> 3 ]︁ _,_ [︁1 _,_<sup><u>9</u></sup> 5 ]︁ _,_ respectively. (5.11) Second, we establish three unified right-fiber ( _c_ 1 _≥ z_ ) bounds for _z ∈_ [1 _,_<sup><u>11</u></sup> 6<sup>](</sup><sup>_β≥_0):</sup> 



<!-- Start of picture text -->
(R1) dR = 0 (c 2 ≤ z): For all t > z ≥ c 2, Ψ ′′ sm ≤−γR and K kink ′ − λK ≤ 128 f 0 , giving<br>5 f 0<br>sup h comb( c 1)  ≤ ( f 0 / 128)2 = (5.12)<br>c 1 ≥z 2 γR 12288 .<br><!-- End of picture text -->

- (R2) _dR ∈_ (0 _,_<sup><u>1</u></sup> 4<sup>)</sup><sup>_:_Put</sup><sup>_sK_:=</sup> 128 _<u>f</u>_ <u>0</u><sup>(1</sup><sup>_−_4</sup><sup>_dR_)</sup><sup>_>_0.On(</sup><sup>_z,_max</sup><sup>_{z, a_max</sup><sup>_}_)(emptyoutsideRegimeIII),</sup> _h_ comb decreases with _K_ kink<sup>_′_=0andΨ</sup> sm<sup>_′′_=</sup><sup>_−α_1</sup><sup>_<_0.On(max</sup><sup>_{z, a_max</sup><sup>_}, c_2)(length</sup><sup>_≤dR_),</sup> _h_<sup>_′_</sup> comb<sup>_≤sK_attheleftendpointand</sup><sup>_h_</sup> comb<sup>_′′_=</sup><sup>_β_;on(</sup><sup>_c_2</sup><sup>_, ∞_),</sup><sup>_h_</sup> comb<sup>_′′_=</sup><sup>_−γR_.Hence</sup> 



<!-- Start of picture text -->
5 f 0<br>sup h comb( c 1)  ≤ sKdR + β R + ( sK + βdR )2 = d 2 R .<br>c 1 ≥z 2 d 2 2 γR 12288 (1 − 4 dR )2+ 384 5 dR (1 − 4 dR )+ 5  − 48 f 3 0 f 0<br>(5.13)<br><!-- End of picture text -->

- (R3) _dR ≥_<sup><u>1</u></sup> 4<sup>_:_Here</sup><sup>_λK_=</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_≥K_</sup> kink<sup>_′_,so</sup><sup>_h_comb(</sup><sup>_c_1)</sup><sup>_≤h_sm(</sup><sup>_c_1) := Ψsm(</sup><sup>_c_1)</sup><sup>_−_Ψsm(</sup><sup>_z_)</sup><sup>_−_Ψ</sup> sm<sup>_′_(</sup><sup>_z_)(</sup><sup>_c_1</sup><sup>_−z_).</sup> In Regime IIb, _h_<sup>_′′_</sup> sm<sup>=</sup><sup>_β_on(</sup><sup>_z, c_2)(length</sup><sup>_dR≤_(</sup><sup>_f_0</sup><sup>_−_1)</sup><sup>_z_)and</sup><sup>_−γR_on(</sup><sup>_c_2</sup><sup>_, ∞_).InRegimeIII,</sup> setting _p_ := _fc_ <u>20</u><sup>_−z>_0and</sup><sup>_q_:=(</sup><sup>_f_0</sup><sup>_−_1)(</sup><sup>_z_+</sup><sup>_p_)gives</sup><sup>_h_sm</sup><sup>_≤_0on[</sup><sup>_z, a_max],</sup><sup>_h_sm(</sup><sup>_c_2)=</sup> _−_<sup>_<u>α</u>_</sup> 2<sup><u>1</u></sup><sup>_p_2</sup><sup>_−α_1</sup><sup>_pq_+</sup><sup>_<u>β</u>_</sup> 2<sup>_q_2,and</sup><sup>_h_</sup> sm<sup>_′_(</sup><sup>_c_2) =</sup><sup>_βq −α_1</sup><sup>_p_;since</sup><sup>_β_(</sup><sup>_f_0</sup><sup>_−_1)</sup><sup>_≤_</sup> 1201<sup>_< α_1,both</sup><sup>_h_sm(</sup><sup>_c_2)and</sup> _h_<sup>_′_</sup> sm<sup>(</sup><sup>_c_2)+decreasein</sup><sup>_p ≥_0.Evaluatingat</sup><sup>_p_= 0(with</sup><sup>_<u>β</u>_</sup> 2<sup>+</sup> 2<sup>_<u>β</u>_</sup> _γ_<sup>2</sup> _R_<sup>=5</sup> 48<sup>_−_3</sup> _f_<sup>_<u>f</u>_</sup> 0<sup><u>0</u>)yields</sup> 



<!-- Start of picture text -->
sup h comb( c 1)  ≤ 5  − 3 f 0 ( f 0  − 1) 2 z 2 . (5.14)<br>c 1 ≥z 48 f 0<br><!-- End of picture text -->

- **Case 1:** _z ∈_ [<sup><u>11</u></sup> 6<sup>_,_4]</sup><sup>**.**Here</sup><sup>_f_0</sup><sup>_∈_[</sup><sup><u>5</u></sup> 3<sup>_,_</sup><sup><u>9</u></sup> 5<sup>],</sup><sup>_E_var</sup><sup>_≤_</sup> 20483<sup>_<_</sup> 100000147<sup>,andΨ</sup> sm<sup>_′′≤_0off</sup><sup>_{a_1</sup><sup>_, a_2</sup><sup>_, c_2</sup><sup>_}_.For</sup> _c_ 1 _≥ z_ , _h_ comb _≤_ 0 if _dR ≥_<sup><u>1</u></sup> 4<sup>,whilefor</sup><sup>_dR∈_[0</sup><sup>_,_</sup><sup><u>1</u></sup> 4<sup>)theriseson(</sup><sup>_z, z_+</sup><sup>_dR_)(slope</sup><sup>_≤_</sup> 128 _<u>f</u>_ <u>0</u><sup>(1</sup><sup>_−_4</sup><sup>_dR_))and</sup> ( _z_ + _dR, ∞_ ) (Ψ<sup>_′′_</sup> sm<sup>_≤−γR_)sumto</sup><sup>_≤_</sup> 2048 _<u>f</u>_ <u>0</u><sup>+</sup> 122885 _<u>f</u>_ <u>0</u><sup>=</sup> 1228811 _<u>f</u>_ <u>0</u><sup>.For</sup><sup>_c_1</sup><sup>_< z_,combiningΨ</sup> sm<sup>_′′≤_0withthe</sup> kink locations yields four exhaustive subcases (evaluated in Table 4 using Lemma 5.3): 

- (1a) _Regime I: uc_ := _z − c_ 2 _≥_<sup><u>14</u></sup> 9<sup>givesmax[0</sup><sup>_,u_</sup> _c_<sup>] ˜</sup><sup>_h ≤_</sup> 174085 _<u>f</u>_ <u>0</u><sup>and</sup><sup>_h_˜</sup><sup>_′_(</sup><sup>_uc_)</sup><sup>_< −_</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u>,so</sup><sup>_h_˜</sup><sup>_′<_0past</sup><sup>_uc_even</sup> after the +<sup>_<u>f</u>_</sup><sup><u>0</u></sup> 64<sup>jumpat</sup><sup>_um_:=</sup><sup>_z −a_2.</sup> 

- (1b) _IIa-low, c_ 2 _≤ a_ max _:_ With 0 _< uM_ := _z − a_ max _≤ uc ≤ um_ and _uc ≥_<sup><u>1</u></sup> 6<sup>,</sup><sup>_h_˜(</sup><sup>_uM_)</sup><sup>_<_0and</sup> _h_ ˜<sup>_′_</sup> ( _u_<sup>+</sup> _M_<sup>)=</sup> 128 _<u>f</u>_ <u>0</u><sup>_−_</sup> 40<sup><u>3</u></sup><sup>_f_0</sup><sup>_uM_.If</sup><sup>_uM≥_</sup> 485<sup>,</sup><sup>_h_˜risesonlypast</sup><sup>_um_by</sup><sup>_≤_</sup> 2565<sup>_r_2(</sup><sup>_f_0);if</sup><sup>_uM<_</sup> 485<sup>,then</sup> _uc − uM >_ 16<sup><u>1</u>,giving</sup><sup>_h_˜</sup><sup>_′_(</sup><sup>_uc_)</sup><sup>_≤_</sup> 25603 _<u>f</u>_ <u>0</u><sup>,</sup><sup>_h_˜</sup><sup>_′_(</sup><sup>_u_</sup> _m_<sup>+)</sup><sup>_≤_</sup> 2560<sup>43</sup><sup>_<u>f</u>_</sup><sup><u>0</u>,andthreequadraticrises(with</sup><sup>_h_˜</sup><sup>_′′≤−_</sup> 96<sup><u>5</u></sup> on ( _uc, um_ )). 

- (1c) _IIa-low, c_ 2 _> a_ max _:_ Here _um ≥ uM > uc ≥_<sup><u>1</u></sup> 6<sup>forces</sup><sup>_h_˜(</sup><sup>_uc_)</sup><sup>_<_0,</sup><sup>_h_˜</sup><sup>_′_(</sup><sup>_uc_)</sup><sup>_≤−_13</sup> 640<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_< −_</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u>,</sup><sup>_h_˜</sup><sup>_≤_0 on</sup> [0 _, um_ ], and _h_<sup>˜</sup><sup>_′_</sup> ( _u_<sup>+</sup> _m_<sup>)</sup><sup>_<_</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u>(evenat</sup><sup>_c_2=</sup><sup>_f_0,where</sup><sup>_uM_=</sup><sup>_um_jumpsby+</sup> 32<sup>_<u>f</u>_</sup><sup><u>0</u>),adding</sup><sup>_≤_</sup> 2565<sup>_r_2(</sup><sup>_f_0).</sup> 

- (1d) _c_ 2 _> f_ 0 _:_ Setting _u_ 1 := ( _z − a_ max)+ and _g_ := _z − a_ min _− u_ 1 _>_ 0 gives _h_<sup>˜</sup> _≤_ 0 on [0 _, u_ 1] and _h_ ˜<sup>_′_</sup> ( _u_<sup>+</sup> 1<sup>)</sup><sup>_≤_</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u>,so(5.5)(</sup><sup>_s_0= 0)boundssup ˜</sup><sup>_h ≤_</sup> 64<sup><u>5</u></sup><sup>_r_2(</sup><sup>_f_0).</sup> 

32 

**Case 2:** _z ∈_ [1 _,_<sup><u>11</u></sup> 6<sup>]</sup><sup>**.**Here</sup><sup>_f_0=</sup><sup><u>4</u></sup><sup>_<u>z</u>_</sup> 5<sup><u>+1</u></sup> _∈_ [1 _,_<sup><u>5</u></sup> 3<sup>]and</sup><sup>_E_var=</sup> 61445 _<u>f</u>_ <u>0</u><sup>_<_</sup> 100000136<sup>.Weanalyzethefour</sup> ( _z, c_ 2)-regimes; exact evaluations appear in Tables 5–7. _Subcase 2(a) (Regime I)._ For _c_ 1 _≥ z_ , (5.12) gives row 2a.R. For _c_ 1 _< z_ , set _uc_ := _z − c_ 2 _≥_ 2( _z−_ 1)(5 2 _z_ <u>+1)</u> and _δ_ := _c_ 2(1 _− f_<sup><u>1</u></sup> 0<sup>)</sup><sup>_≤_</sup><sup><u>4</u></sup> 5<sup>(</sup><sup>_z−_1)(so</sup><sup>_z−a_min=</sup><sup>_uc_+</sup><sup>_δ_,with</sup><sup>_h_˜</sup><sup>_′′_=</sup><sup>_−_</sup> 160<sup><u>17</u></sup><sup>_f_0on(0</sup><sup>_, uc_),</sup> 20 _−_ 16017 _<u>f</u>_ <u>0</u> on ( _uc, uc_ + _δ_ ), jump + 64<sup>_<u>f</u>_</sup><sup><u>0</u>at</sup><sup>_uc_+</sup><sup>_δ_,and</sup><sup>_−α_2on(</sup><sup>_uc_+</sup><sup>_δ, ∞_)).On[</sup><sup><u>28</u></sup> 25<sup>_,_</sup><sup><u>11</u></sup> 6<sup>],</sup><sup>_uc>_</sup> 200<sup><u>31</u>forces</sup> _h_ ˜( _uc_ ) _<_ 0 and _h_ ˜<sup>_′_</sup> _<_ 0 across ( _uc, uc_ + _δ_ ) (both for _f_ 0 _≥_<sup><u>20</u></sup> 17<sup>andfor</sup><sup>_f_0</sup><sup>_<_</sup> 17<sup><u>20</u>,where</sup><sup>_δ<_</sup> 173<sup>and</sup> _h_ ˜<sup>_′′_</sup> _<_ 1603<sup>),leavingonlythetailrise</sup> 2565<sup>_r_2(</sup><sup>_f_0)(whichalsodominatesthe(0</sup><sup>_, uc_)hump</sup><sup>_≤_</sup> 174085 _<u>f</u>_ <u>0</u><sup>,since</sup> 68 _f_ 0 _>_ 37 _f_ 0 _−_ 20; by (5.11), row 2a.L1). On [1 _,_ 25<sup><u>28</u>],</sup><sup>_uc≥_</sup> 5<sup><u>6</u>(</sup><sup>_z −_1)and</sup><sup>_δ≤_</sup><sup><u>4</u></sup> 5<sup>(</sup><sup>_z −_1)</sup><sup>_≤_</sup> 12512<sup>keep</sup> _h_ ˜<sup>_′_</sup> _≤_ 128 _<u>f</u>_ <u>0</u><sup>on(</sup><sup>_uc, uc_+</sup><sup>_δ_)and</sup><sup>_h_˜</sup><sup>_′_((</sup><sup>_uc_+</sup><sup>_δ_)+)</sup><sup>_≤_</sup> 128<sup>3</sup><sup>_<u>f</u>_</sup><sup><u>0</u>(row2a.L2).</sup> _Subcase 2(b) (Strict Regime III: c_ 2 _> f_ 0 _z)._ Use _G_ mid = _−_ 20<sup><u>1</u>(</sup><sup>_c_2</sup><sup>_−_</sup><sup><u>11</u></sup> 8<sup>_z_)2 +</sup><sup>_g_III(</sup><sup>_z_).For</sup><sup>_c_1</sup><sup>_≥z_</sup> with _dR ≥_<sup><u>1</u></sup> 4<sup>,apply(5.14)acrossfivesubintervalsof[1</sup><sup>_,_</sup><sup><u>11</u></sup> 6<sup>],bounding5</sup> 48<sup>_−_3</sup> _f_<sup>_<u>f</u>_</sup> 0<sup><u>0</u></sup> at the left endpoint and ( _f_ 0 _−_ 1)<sup>2</sup> _z_<sup>2</sup> at the right endpoint on the first four, and using AM–GM (5 _−_ 3 _f_ 0)( _f_ 0 _−_ 1)<sup>2</sup> _≤_ 243<sup><u>32</u></sup> (with<sup>_<u>z</u>_</sup> _f_ 0<sup>2=</sup> 45 _zz_ +1<sup>2increasingon[1</sup><sup>_,_2])on[</sup> 5<sup><u>7</u></sup><sup>_,_</sup><sup><u>11</u></sup> 6<sup>](rows2b.R1–2b.R5).For</sup><sup>_c_1</sup><sup>_≥z_with</sup><sup>_dR∈_(0</sup><sup>_,_</sup> 4<sup><u>1</u>),</sup> ( _f_ 0 _−_ 1) _z < dR <_<sup><u>1</u></sup> 4<sup>forces</sup><sup>_z<_</sup><sup><u>5</u></sup> 4<sup>(</sup><sup>_f_0</sup><sup>_<_</sup><sup><u>6</u></sup> 5<sup>)and</sup><sup><u>11</u></sup> 8<sup>_z−c_2</sup><sup>_≥_</sup> 8<sup><u>3</u></sup><sup>_−dR>_0;bounding(5.13)gives</sup> _−_ 20<sup><u>1</u>(</sup><sup>_c_2</sup><sup>_−_</sup><sup><u>11</u></sup> 8<sup>_z_)2+</sup><sup>_h_comb</sup><sup>_≤qR_(</sup><sup>_dR_) :=</sup><sup>_−_</sup> 1920<sup><u>101</u></sup><sup>_d_</sup> _R_<sup>2+</sup> 3840<sup><u>179</u></sup><sup>_dR−_</sup> 1024067<sup>, which is concave with</sup><sup>_q_</sup> _R_<sup>_′_(</sup><sup><u>1</u></sup> 4<sup>) =</sup> 640<sup><u>13</u></sup><sup>_>_0</sup> (row 2b.R6). For _c_ 1 _< z_ , set _u_ 0 := _z − a_ min = _z_ + _f_<sup>_<u>c</u>_</sup><sup><u>2</u></sup> 0<sup>_−_2</sup><sup>_>_2(</sup><sup>_z −_1).Lemma5.1(4)applieswith</sup> = <u>5 5</u> _s_ 0 = 0 and _g_ = _u_ 0; write _R_ ( _r_ ; _f_ 0) := _M_ ( _r_ )⃓⃓ _s_ 0=0 and note<sup><u>(</u></sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup> 2<sup>_<u>/</u>_</sup> _α_<sup>64</sup> 1<sup><u>)2</u></sup> 1024<sup>_r_1(</sup><sup>_f_0)</sup><sup>_≤_</sup> 3072<sup>.For</sup><sup>_u_0</sup><sup>_≥_</sup> 3<sup><u>1</u>,</sup> _R_ ( _u_ 0; _f_ 0) _≤ R_ (<sup><u>1</u></sup> 3<sup>; 1)=</sup> 8161<sup>_<_</sup> 30725<sup>(since</sup><sup>_R_(</sup><sup><u>1</u></sup> 3<sup>;</sup><sup>_f_0)=(</sup> 144<sup><u>1</u></sup><sup>_−_</sup> 288017<sup>_f_0)+</sup> <u>( 24</u><sup><u>1</u></sup> 2<sup>_−_</sup> _α_ 2480<sup><u>17</u></sup> ( _f_ 0<sup>_f_</sup> )<sup>0)2</sup> <u>+</u> decreases on [1 _,_<sup><u>5</u></sup> 3<sup>];row2b.L0).For</sup><sup>_u_0</sup><sup>_∈_(0</sup><sup>_,_</sup> 3<sup><u>1</u>),wehave</sup><sup>_t_:=</sup><sup>_z−_1</sup><sup>_<_</sup><sup>_<u>u</u>_</sup> 2<sup><u>0</u></sup><sup>_<_</sup><sup><u>1</u></sup> 6<sup>(</sup><sup>_f_0</sup><sup>_∈_[1</sup><sup>_,_</sup> 15<sup><u>17</u>))and</sup><sup><u>11</u></sup> 8<sup>_z−c_2=</sup> <u>38</u><sup>_−u_0 +</sup><sup>_t_(</sup><sup><u>63</u></sup> 40<sup>_−_</sup><sup><u>4</u></sup> 5<sup>_u_0) +</sup><sup><u>4</u></sup> 5<sup>_t_2</sup><sup>_≥_</sup><sup><u>3</u></sup> 8<sup>_−u_0</sup><sup>_>_0.Splitting</sup><sup>_u_0at</sup> 101<sup>_,_</sup><sup><u>1</u></sup> 5<sup>_,_</sup> 25<sup><u>7</u>andusingthat</sup><sup>_R_(</sup><sup>_ra_;</sup><sup>_f_0)decreases</sup> <u>9 9 19</u> _·_ <u>350</u> in _f_ 0 _∈_ [1 _,_<sup><u>17</u></sup> 15<sup>]ateachleftendpoint(</sup><sup>_∂f_0</sup><sup>_R_(</sup> 10<sup><u>1</u>;</sup><sup>_f_0) =</sup> 16000<sup>+</sup><sup><u>(9</u></sup><sup>_<u>f</u>_</sup> 8000(37<sup><u>0+10)(333</u></sup> _f_ 0 _−_<sup>_<u>f</u>_</sup><sup><u>0</u></sup> 20)<sup>_−_7302</sup><sup><u>)</u></sup> _<_ 16000<sup>_−_</sup> 8000 _·_ 484<sup>_<_0;</sup> at _ra ∈{_<sup><u>1</u></sup> 5<sup>_,_</sup> 25<sup><u>7</u></sup><sup>_}_thepositivenumeratorsdecreasewhile37</sup><sup>_f_0</sup><sup>_−_20increases)yieldsrows2b.L1–2b.L4.</sup> _Subcase 2(c) (Regimes IIa-high and IIb)._ Set _uc_ := ( _z − c_ 2)+, _uM_ := _z − f_<sup>_<u>c</u>_</sup><sup><u>2</u></sup> 0<sup>,</sup><sup>_dL_:=</sup><sup>_uM−uc∈_</sup> [0 _, z_ (1 _− f_<sup><u>1</u></sup> 0<sup>)],and</sup><sup>_g_:= 2(</sup> _f_<sup>_<u>c</u>_</sup><sup><u>2</u></sup> 0<sup>_−_1)</sup><sup>_≥_0.For</sup><sup>_c_1</sup><sup>_≥z_,(R1)–(R3)yieldTable6(A),rows2c.R1–2c.R4</sup> (on [1 _,_<sup><u>3</u></sup> 2<sup>]with</sup><sup>_dR≥_</sup><sup><u>1</u></sup> 4<sup>,(5.3)gives</sup><sup><u>(5</u></sup><sup>_−_3</sup><sup>_<u>f</u>_</sup> 48<sup><u>0)(</u></sup> _f_<sup>_<u>f</u>_</sup> 0<sup><u>0</u></sup><sup>_−_1)</sup><sup>_z_</sup> _<_ 768<sup>5</sup><sup>_<u>f</u>_</sup><sup><u>0</u>and(</sup><sup>_f_0</sup><sup>_−_1)</sup><sup>_z≤_</sup><sup><u>3</u></sup> 5<sup>).For</sup><sup>_c_1</sup><sup>_< z_:</sup> 

-  If _dR_ = 0, (5.3) keeps _h_<sup>˜</sup><sup>_′_</sup> _≤−_ 128<sup>_<u>f</u>_</sup><sup><u>0</u>+</sup><sup>_βdL<_0on(0</sup><sup>_, uM_),so(5.5)(</sup><sup>_s_0=0)givessup ˜</sup><sup>_h≤_</sup> 645<sup>_r_2</sup> (row 2c.L0). 

-  If _dR ∈_ (0 _,_ 16<sup><u>1</u>],then</sup><sup>_uc_=0,</sup><sup>_h_˜</sup><sup>_′_(0+)</sup><sup>_≤−_</sup> 512<sup>3</sup><sup>_<u>f</u>_</sup><sup><u>0</u>,and(5.3)gives</sup><sup>_h_˜</sup><sup>_′_(</sup><sup>_u_</sup> _M_<sup>_−_)</sup><sup>_<_</sup> 512 _<u>f</u>_ <u>0</u><sup>;hence</sup><sup>_h_˜(</sup><sup>_uM_)=</sup> _h_ ˜<sup>_′_</sup> <u>(0</u><sup>+</sup> <u>)+˜2</u> _h_<sup>_′_</sup> <u>(</u> _u_<sup>_−_</sup> _<u>M</u>_<sup><u>)</u></sup> _dL ≤_ 0 and (5.5) at _s_ 0 = 512 _<u>f</u>_ <u>0</u><sup>_<_27</sup><sup>_<u>f</u>_</sup> 320<sup><u>0</u></sup><sup>_−_20</sup> gives sup _h_<sup>˜</sup> _≤_ 163841445<sup>_r_2(</sup><sup>_f_0)(rows2c.L1–</sup> 2c.L2). 

-  If _dR ∈_ ( 16<sup><u>1</u></sup><sup>_,_(</sup><sup>_f_0</sup><sup>_−_1)</sup><sup>_z_], then</sup><sup>_c_2</sup><sup>_∈_(</sup><sup>_z, f_0</sup><sup>_z_],</sup><sup>_uc_= 0,</sup><sup>_uM_=</sup><sup>_dL< z_(1</sup><sup>_−_</sup> _f_<sup><u>1</u></sup> 0<sup>)</sup><sup>_−_</sup> 161 _f_ 0<sup>(increasing on [1</sup><sup>_,_2],</sup> derivative 1 _−_ 203 _f_ 0<sup>2</sup><sup>_>_0),and</sup><sup>_g_=2(</sup><sup>_z−_1</sup> 5<sup><u>)+</u></sup> _f_ 0<sup>10</sup><sup>_dR_</sup> _>_<sup>5+16</sup> 40<sup><u>(</u></sup> _f_<sup>_z_</sup> 0<sup>_−_1)</sup> . With _s_ 0 := _βdL ≤_<sup><u>(5</u></sup><sup>_−_3</sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup> 40<sup><u>)(</u></sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_−_1)</sup> _fz_ 0<sup>_−_</sup> 5640 _−_ 3 _ff_ 00<sup>(whereeachfactorinthefirsttermincreaseson[1</sup><sup>_,_</sup> 12<sup><u>17</u>]and(5</sup><sup>_−_3</sup><sup>_f_0)(</sup><sup>_f_0</sup><sup>_−_1)</sup><sup>_≤_</sup><sup><u>1</u></sup> 3<sup>on</sup> [<sup><u>11</u></sup> 8<sup>_,_</sup><sup><u>3</u></sup> 2<sup>]),convexityon[0</sup><sup>_, uM_]givesmax[0</sup><sup>_,u_</sup> _M_<sup>] ˜</sup><sup>_h ≤_</sup> 2<sup><u>1</u></sup><sup>_s_0</sup><sup>_dL_and</sup><sup>_h_˜</sup><sup>_′_(</sup><sup>_u_</sup> _M_<sup>_−_)+</sup><sup>_≤s_0.Oneachsubinterval</sup> [ _za, zb_ ] of Table 6(B), set _c_ 0 :=<sup>5+16</sup> 40<sup><u>(</u></sup><sup>_za−_1)</sup> and apply (5.4) at _g_ 0 = _f_<sup>_<u>c</u>_</sup><sup><u>0</u></sup> 0<sup>with</sup><sup>_s_¯0</sup><sup>_∈_[</sup><sup>_s_0</sup><sup>_,_27</sup><sup>_<u>f</u>_</sup> 320<sup>_<u>a−</u>_20</sup> ]: 



<!-- Start of picture text -->
0 8 f 0  − 5 ( s ¯0  − c 5 0 + 32 f 0 + 8 c f 0 0 )︁2+<br>M ( g 0) = c f 0 s ¯ 0 0 + 64 c 0 − 80 c 2 f 0 2 + 2 α 2( f 0) .<br><!-- End of picture text -->

On rows (i)–(v),<sup>8</sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_−_5</sup> is minimized at an endpoint (derivative<sup>10</sup><sup>_−_8</sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup> ) and the slope inside _f_ 0<sup>2</sup> _f_ 0<sup>3</sup> ( _·_ )<sup>2</sup> +<sup>isstrictlyconvexin</sup><sup>_f_0,hencemaximizedat</sup><sup>_{fa, fb}_.Onrow(vi)([</sup><sup><u>3</u></sup> 2<sup>_,_</sup><sup><u>11</u></sup> 6<sup>],</sup><sup>_c_0=</sup><sup><u>13</u></sup> 40<sup>),using</sup> 

33 

_s_ ¯0( _f_ 0) := 40011<sup>(5</sup><sup>_−_3</sup><sup>_f_0)(</sup><sup>_f_0</sup><sup>_−_1),weboundthefirsttwotermsof</sup><sup>_M_(</sup><sup>_g_0)by</sup><sup><u>(</u></sup><sup>_s_¯0(</sup><sup>_<u>f</u>_</sup> 2<sup><u>0</u></sup> _α_<sup><u>)+</u></sup> 1(<sup>_<u>f</u>_</sup> _f_<sup><u>0</u></sup> 0<sup>_<u>/</u>_</sup> )<sup>64)2</sup> and note that _ϕ_ 6( _f_ 0) := _s_ ¯0( _f_ 0) + 32<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_−_13</sup> 1600<sup><u>(8</u></sup><sup>_<u>f</u>_</sup><sup><u>0</u></sup> _f_<sup>_−_</sup> 0<sup>5)</sup> is strictly concave ( _ϕ_<sup>_′′_</sup> 6<sup>=</sup><sup>_−_</sup> 200<sup><u>33</u>+</sup> 16013 _f_ 0<sup>3</sup><sup>_<_0)with</sup> _ϕ_<sup>_′_</sup> 6<sup>(</sup><sup><u>7</u></sup> 5<sup>) =</sup><sup>_−_</sup> 392000187<sup>_<_0,hencemaximizedat</sup><sup><u>7</u></sup> 5<sup>.</sup> 

_Subcase 2(d) (Strict Regime IIa-low: c_ 2 _∈_ ( _f_ 0(2 _− z_ ) _, f_ 0) _, z ∈_ (1 _,_<sup><u>11</u></sup> 6<sup>]</sup><sup>_)._</sup> Here _λK_ = 128 _<u>f</u>_ <u>0</u><sup>,</sup> _uc_ := _z − c_ 2 _>_<sup>_<u>z−</u>_</sup> 5<sup><u>1</u>,0</sup><sup>_< uM_:=</sup><sup>_z_+</sup> _f_<sup>_<u>c</u>_</sup><sup><u>2</u></sup> 0<sup>_−_2</sup><sup>_< um_:=</sup><sup>_z −_</sup> _f_<sup>_<u>c</u>_</sup><sup><u>2</u></sup> 0<sup>,and</sup><sup>_um −uM_=</sup> _f_<sup><u>2</u></sup> 0<sup>(</sup><sup>_uc −_</sup><sup>_<u>z−</u>_</sup> 5<sup><u>1</u>).For</sup><sup>_c_1</sup><sup>_≥z_,</sup> (5.12) gives row 2d.R of Table 7. For _c_ 1 _< z_ , (5.3) implies _h_<sup>˜</sup><sup>_′_</sup> = _−_ 128<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_−_</sup> 40<sup><u>3</u></sup><sup>_f_0</sup><sup>_u_on(0</sup><sup>_,_min</sup><sup>_{uc, uM}_)</sup> and _h_<sup>˜</sup><sup>_′_</sup> _< −_ 40<sup><u>3</u></sup><sup>_f_0</sup><sup>_uc −_</sup> 40007 _f_ 0<sup>on(</sup><sup>_uc, uM_),so</sup><sup>_h_˜strictlydecreaseson[0</sup><sup>_, uM_]with</sup><sup>_h_˜</sup><sup>_≤_0there.</sup> 

-  _c_ 2 _≤ a_ max _(uM ≤ uc, i.e., c_ 2 _≤ f_ 20 _<u>f</u>_ +10<sup>_):_Here</sup><sup>_h_˜(</sup><sup>_uM_)=</sup><sup>_−_</sup> 128<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_uM−_</sup> 803<sup>_f_0</sup><sup>_u_</sup> _M_<sup>2and</sup><sup>_h_˜</sup><sup>_′_(</sup><sup>_u_+</sup> _M_<sup>)=</sup> 128 _<u>f</u>_ <u>0</u><sup>_−_</sup> 40<sup><u>3</u></sup><sup>_f_0</sup><sup>_uM_.For</sup><sup>_uM≥_</sup> 485<sup>,</sup><sup>_h_˜</sup><sup>_′_(</sup><sup>_u_</sup> _M_<sup>+)</sup><sup>_≤_0and</sup><sup>_h_˜(</sup><sup>_uM_)</sup><sup>_≤−_</sup> 40965<sup>_f_0;splittingat</sup><sup>_f_0=</sup><sup><u>20</u></sup> 17<sup>(using</sup> <u>6</u> 

- _um − uc ≤_<sup>2(</sup> _f_<sup>_<u>f</u>_</sup> 0<sup><u>0</u></sup> +1<sup>_−_1)</sup> _<_ 37<sup>when</sup><sup>_f_0</sup><sup>_<_</sup><sup><u>20</u></sup> 17<sup>)givesrows2d.A1–2d.A2.For</sup><sup>_uM∈_(0</sup><sup>_,_</sup> 48<sup><u>5</u>),wehave</sup> _uc > z − f_ 0(<sup><u>101</u></sup> 48<sup>_−z_)=</sup> <u>45</u><sup>_z_2</sup><sup>_−_</sup><sup><u>29</u></sup> 60<sup>_z−_</sup><sup><u>101</u></sup> 240<sup>(increasingon[1</sup><sup>_,_2]),max[</sup><sup>_u_</sup> _M_<sup>_,u_</sup> _c_<sup>] ˜</sup><sup>_h≤_</sup> 174085 _<u>f</u>_ <u>0</u><sup>,and</sup> _h_ ˜<sup>_′_</sup> ( _uc_ ) _≤ f_ 0( 128<sup><u>1</u></sup><sup>_−_</sup> 40<sup><u>3</u></sup><sup>_uc_)(since</sup> 16017<sup>_>_</sup> 40<sup><u>3</u>);splitting</sup><sup>_z_at</sup><sup><u>6</u></sup> 5<sup>_,_</sup><sup><u>83</u></sup> 68<sup>_,_</sup><sup><u>4</u></sup> 3<sup>givesrows2d.A3–2d.A6.</sup> 

-  _c_ 2 _> a_ max _(uc < uM ):_ Here _h_<sup>˜</sup><sup>_′_</sup> ( _u_<sup>+</sup> _M_<sup>)</sup><sup>_<_</sup> 64<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_−_</sup> 40<sup><u>3</u></sup><sup>_f_0</sup><sup>_uc_.For</sup><sup>_uc≥_</sup> 245<sup>,</sup><sup>_h_˜</sup><sup>_′_(</sup><sup>_u_</sup> _M_<sup>+)</sup><sup>_<_0and</sup><sup>_h_˜(</sup><sup>_uM_)</sup><sup>_<_</sup> _h_ ˜( _uc_ ) _≤−_ 30725<sup>_f_0;splittingat</sup><sup>_f_0=</sup> <u>2017</u><sup>givesrows2d.B1–2d.B2.</sup> For _uc ∈_ (<sup>_<u>z−</u>_</sup> 5<sup><u>1</u></sup><sup>_,_</sup> 24<sup><u>5</u>),put</sup> _w_ := _uc −_<sup>_<u>z−</u>_</sup> 5<sup><u>1</u></sup> _∈_ (0 _,_ 24<sup><u>5</u>)(so</sup><sup>_um−uM_=</sup> <u>2</u> _fw_ 0<sup>).On[</sup> 3<sup><u>4</u></sup><sup>_,_</sup><sup><u>11</u></sup> 6<sup>],</sup><sup>_uM>z_+5(</sup><sup>_z_</sup> 4<sup>_−_</sup> _z_ +1<sup>5</sup><sup>_<u>/</u>_24)</sup> _−_ 2 _≥_ <u>101456</u> bounds _h_<sup>˜</sup> ( _uM_ ) negative, concavity on ( _uM , um_ ) gives rise _≤ h_<sup>˜</sup><sup>_′_</sup> ( _u_<sup>+</sup> _M_<sup>)+(</sup><sup>_um−uM_)</sup><sup>_≤_2(</sup> 64<sup><u>1</u></sup><sup>_−_</sup> 3(200 _z−_ 1) _−_ 40<sup><u>3</u></sup><sup>_w_)+</sup><sup>_w≤_</sup><sup><u>20</u></sup> 3<sup>(</sup> 64<sup><u>1</u></sup><sup>_−_3(</sup> 200<sup>_z−_1))</sup> +<sup>2,and(</sup><sup>_um, ∞_)adds</sup><sup>_≤_80</sup><sup>_r_2(</sup><sup>_f_0)(</sup> 32<sup><u>1</u></sup><sup>_−_3(</sup> 200<sup>_z−_1))2(rows2d.B3–</sup> 2d.B4). On (1 _,_<sup><u>4</u></sup> 3<sup>],</sup><sup>_h_˜(</sup><sup>_uM_)</sup><sup>_< −_</sup> 128<sup>_<u>f</u>_</sup><sup><u>0</u></sup><sup>_w_and</sup><sup>_h_˜</sup><sup>_′′<_</sup> 1603<sup>on(</sup><sup>_uM, um_)yieldtheconvexupperbound</sup> _qM_ ( _u_ ) := _h_<sup>˜</sup> ( _uM_ ) + _f_ 0( 64<sup><u>1</u></sup><sup>_−_</sup> 40<sup><u>3</u></sup><sup>_uc_)(</sup><sup>_u −uM_) +</sup> 3203<sup>(</sup><sup>_u −uM_)2with</sup><sup>_qM_(</sup><sup>_uM_)</sup><sup>_<_0and</sup><sup>_qM_(</sup><sup>_um_)</sup><sup>_<_</sup> 1283<sup>_w−_</sup> 809<sup>_w_2</sup><sup>_≤_</sup> 40965<sup>(row2d.B5).</sup> For _u > um_ , putting _Az_ := 321<sup>_−_3(</sup> 200<sup>_z−_1)</sup> _≥_ 80021<sup>gives</sup> _h_ ˜<sup>_′_</sup> ( _u_<sup>+</sup> _m_<sup>)</sup><sup>_< f_0(</sup><sup>_Az−_</sup> 80<sup><u>3</u></sup><sup>_w_)(positive)and,via</sup><sup><u>6400</u></sup> 1369<sup>_≤_80</sup><sup>_r_2(</sup><sup>_f_0)</sup><sup>_<_</sup><sup><u>24</u></sup> 5<sup>,</sup> _h_ ˜<sup>_′_</sup> <u>(</u> _u_<sup>+</sup> _m_<sup><u>)2</u></sup> <u>+</u> 49 

- _h_ ˜( _um_ ) + _z_<sup>+</sup> _w −_<sup>9</sup> 1 _−_<sup>3</sup> _w_<sup>2</sup> _<_<sup>24</sup> _z_<sup>+</sup> 2 _α_ 2( _f_ 0)<sup>_<_24</sup> 5<sup>_A_2</sup> (︂ 1283<sup>_−_</sup> 1369<sup>6400</sup><sup>_·_</sup> 40<sup>3</sup><sup>_·_</sup> 800<sup>21</sup> )︂ 80 (︂ 50 )︂ 5<sup>_A_2</sup> 100000<sup>_._</sup> 

Splitting (1 _,_<sup><u>4</u></sup> 3<sup>]at</sup><sup>_z_=</sup> 5<sup><u>6</u>givesrows2d.B6–2d.B7.</sup> 

### **5.4 Unconditional Infeasibility of the Anchored Volterra System** 

We now combine Lemmas 5.2 and 5.4 with the multi-scale reduction of Proposition 4.1(2). Choosing the universal parameters so that the total reduction error _E_ stays strictly below 2<sup>_−_14</sup> = 163841<sup>_<_</sup> 30001 rules out any solution of _V_ 1 _/_ 5 uniformly over _vR ∈_ [<sup><u>1</u></sup> 5<sup>_,_1].</sup> 

**Theorem 5.5** (Unconditional Infeasibility of _V_ 1 _/_ 5) **.** _Set the universal parameters_ 



<!-- Start of picture text -->
K 1 := 3  ·  2 56 , M hor := 30 , S 1 := 2 30 ·  64 K 1 − 1 , ε 0 , 1 := 2 − 24 ,<br><!-- End of picture text -->

_with anchoring weight γ_ 1 =<sup><u>1</u></sup> 4<sup>_andbaseρ_1=64</sup><sup>_asinDefinition2.4.ForeveryvR∈_[</sup><sup><u>1</u></sup> 5<sup>_,_1]</sup><sup>_,the_</sup> _anchored_<sup><u>1</u></sup> 5<sup>_-kiteVolterrasystemV_1</sup><sup>_/_5(</sup><sup>_K_1</sup><sup>_, M_hor</sup><sup>_, ε_0</sup><sup>_,_1;</sup><sup>_vR_)</sup><sup>_admitsnosolution._</sup> 

_Proof._ Set _L_ buf := 20 and verify every hypothesis of Proposition 4.1(2): _K_ 1 = 3 _·_ 2<sup>56</sup> _∈_ 3Z _≥_ 10, _L_ buf = 20 _≥_ 1, _M_ hor = 30 _≥_ 10, 12 _L_ buf = 240 _< K_ 1, _S_ 1 = 2<sup>_M_hor</sup> _·_ 64<sup>_K_1</sup><sup>_−_1</sup> , _ε_ 0 _,_ 1 = 2<sup>_−_24</sup> _∈_ (0 _,_ 1], and _vR ∈_ [<sup><u>1</u></sup> 5<sup>_,_1].</sup> 

34 

Suppose for contradiction that _V_ 1 _/_ 5( _K_ 1 _, M_ hor _, ε_ 0 _,_ 1; _vR_ ) admits a solution for some _vR ∈_ [ 5<sup><u>1</u></sup><sup>_,_1].</sup> By Definition 2.4, Proposition 4.1(2) yields ( _z, c_ 1 _, c_ 2) _∈_ [<sup><u>1</u></sup> 4<sup>_,_4]3suchthat</sup><sup>_H_(</sup><sup>_z, c_1</sup><sup>_, c_2)</sup><sup>_≥−E_,where</sup> 



<!-- Start of picture text -->
1 + ln  K 1<br>E := 6 ε 0 , 1 + 360  ·  2 −M hor + 450  ·  64 −L buf + 600 + 800 L buf + 600 .<br>K 1 √ K 1<br><!-- End of picture text -->

Since _e_ =<sup>∑︁</sup><sup>_∞_</sup> _r_ =0 _r_ <u>1!</u><sup>_>_</sup> 2<sup><u>5</u></sup><sup>_>_2and</sup><sup>_e_2</sup><sup>_>_</sup><sup><u>25</u></sup> 4<sup>_>_3,wehaveln 2</sup><sup>_<_1andln 3</sup><sup>_<_2.Hence1 + ln</sup><sup>_K_1=</sup> <u>2</u><sup>6</sup> <u>1+ln</u> _<u>K</u>_ <u>1</u> 1 + ln 3 + 56 ln 2 _<_ 59 _<_ 2<sup>6</sup> and<sup><u>1+ln</u></sup> _K_ 1<sup>_<u>K</u>_</sup><sup><u>1</u></sup> _<_ 2<sup>56=2</sup><sup>_−_50,giving600</sup> ~~√~~ _K_ 1 _<_ 600 _·_ 2<sup>_−_25</sup> _<_ 2<sup>_−_15</sup> . Together with 6 _·_ 2<sup>_−_24</sup> _<_ 2<sup>_−_21</sup> , 360 _·_ 2<sup>_−_30</sup> _<_ 2<sup>_−_21</sup> , 450 _·_ 64<sup>_−_20</sup> _<_ 2<sup>_−_111</sup> , and<sup><u>16600</u></sup> 3 _·_ 2<sup>56</sup><sup>_<_</sup><sup><u>3</u></sup> 3<sup>_·_</sup> _·_<sup><u>2</u></sup> 2<sup>1356= 2</sup><sup>_−_43,we</sup> obtain 



<!-- Start of picture text -->
1 1<br>E <  2 − 21 + 2 − 21 + 2 − 111 + 2 − 43 + 2 − 15 <  2 − 14 =<br>16384 < 3000 .<br><!-- End of picture text -->

Thus _H_ ( _z, c_ 1 _, c_ 2) _> −_ 30001<sup>,contradictingLemma5.2(when</sup><sup>_z∈_[</sup> 4<sup><u>1</u></sup><sup>_,_1])andLemma5.4(when</sup> _z ∈_ [1 _,_ 4]). 

## **A Exact Rational Certificate Tables** 

This appendix compiles every per-subcase and per-subinterval exact rational evaluation referenced in Lemmas 5.2, 5.3, and 5.4. Every inequality reduces to exact integer arithmetic; note that the certification target is _−_ 30001<sup>=</sup><sup>_−_</sup><sup><u>33</u></sup> 10<sup>_<u>.</u>_5</sup> <u>3</u><sup>=</sup><sup>_−_</sup> 2<sup><u>66</u></sup> _·_ 10<sup>_<u>.</u>_</sup> <u>6</u><sup>5,soanybound</sup><sup>_≤−_</sup> 10<sup><u>345</u>or</sup><sup>_≤−_</sup> 2 _·_ <u>6710</u><sup>5strictlycertifies</sup> _H < −_ <u>1</u> 3000<sup>.</sup> 

35 

Table 2: Exact rational certification of Lemma 5.2 on _z ∈_ <u>[</u><sup><u>1</u></sup> <u>4</u><sup>_,_1]</sup><sup><u>(all</u>19exhaustivesubcases).</sup> 

|ID|Domain / Subcase|Exact Bound Reduction|Bound on _H_|
|---|---|---|---|
|1a.1|_z ∈_( <sup>3</sup><br>4<sup>_,_</sup> <sup>7</sup><br>8<sup>],</sup> <sup>_c_2</sup> <sup>_≤_1,</sup> <sup>_c_1 +</sup><sup>_c_2</sup> <sup>_≤_2,</sup><br>_c_1 _≥c_2|_−_<br>17<br>1680<sup>(</sup> <sup>3</sup><br>4<sup>)2 +</sup><br>5<br>1536|_−_<br>131<br>53760|
|1a.2|_z ≤_<sup>3</sup><br>4<sup>,</sup> <sup>_c_2</sup> <sup>_∈_[</sup> <sup>5</sup><br>8<sup>_,_ 1],</sup> <sup>_c_1 +</sup><sup>_c_2</sup> <sup>_≤_2,</sup><br>_c_1 _≥c_2|_−_<sup>1</sup><br>80<sup>(</sup> <sup>5</sup><br>8<sup>)2 +</sup><br>5<br>1536|_−_<br>5<br>3072|
|1a.3|_z ≤_<sup>3</sup><br>4<sup>,</sup> <sup>_c_2</sup> <sup>_<_</sup> <sup>5</sup><br>8<sup>,</sup> <sup>_b_ =</sup> <sup>_c_1</sup><sup>_−c_2</sup><br>2<br>_≥_<sup>1</sup><br>5|_−_<sup>17</sup><br>320 <sup>_·_</sup><br>2<br>25 <sup>_−_</sup><br>1<br>80 <sup>_·_</sup><br>1<br>16 <sup>+</sup><br>5<br>1536|_−_<br>341<br>192000|
|1a.4|_z ≤_<sup>3</sup><br>4<sup>,</sup> <sup>_c_2</sup> <sup>_<_</sup> <sup>5</sup><br>8<sup>,</sup> <sup>_b ∈_[0</sup><sup>_,_</sup> <sup>1</sup><br>5<sup>)</sup>|max_{g_1( <sup>1</sup><br>4<sup>)</sup><sup>_, g_1(</sup> <sup>5</sup><br>8<sup>)</sup><sup>_}_ = max</sup><sup>_{−_</sup><br>1<br>1280<sup>_, −_</sup><br>55<br>27648<sup>_}_</sup>|_−_<br>1<br>1280|
|1b.1|_z ∈_( <sup>3</sup><br>4<sup>_,_</sup> <sup>7</sup><br>8<sup>],</sup> <sup>_c_2</sup> <sup>_<_</sup><br>7<br>10<sup>,</sup> <sup>_c_1</sup> <sup>_< c_2</sup>|_J −_<br>17<br>320<sup>_d_2</sup> <sup>_<_ 0;</sup> <sup>_−_</sup><br>51<br>8960 <sup>+</sup><br>5<br>1536|_−_<br>131<br>53760|
|1b.2|_z ≤_<sup>7</sup><br>8<sup>,</sup> <sup>_c_2</sup> <sup>_≤_1,</sup> <sup>_c_1</sup> <sup>_< c_2 (else)</sup>|_E_var _≤_<br>1<br>140<sup>_c_2</sup><br>2<sup>;</sup><br>68_A_0(_s_)_−_(10_−_17_s_)<sup>2</sup> _≥_<sup>2970</sup><br>119 <sup>_>_ 0</sup>|_−_<br>3<br>8960|
|1c|_z ≤_1, _c_2 _≤_1, _c_1+_c_2 _>_2<br>(_d ≥_0 if _z >_ <sup>7</sup><br>8<sup>)</sup>|5<br>3072 <sup>_−_</sup><br>17<br>1520 <sup>+</sup><br>5<br>1536 <sup>via (5.8)</sup>|_−_<br>613<br>97280|
|2a|_z ≤_<sup>7</sup><br>8<sup>,</sup> <sup>_c_2</sup> <sup>_>_ 1,</sup> <sup>_z_ +</sup><sup>_c_2</sup> <sup>_≥_2</sup>|_−_<br>903<br>81920 <sup>+</sup><br>5<br>3072 <sup>+</sup><br>5<br>1536|_−_<br>503<br>81920|
|2b.1|_z ∈_[ <sup>8</sup><br>11<sup>_,_</sup> <sup>7</sup><br>8<sup>],</sup> <sup>_c_2</sup> <sup>_>_ 1,</sup> <sup>_z_ +</sup><sup>_c_2</sup> <sup>_<_ 2</sup>|_−_<br>903<br>81920 <sup>+</sup><br>1<br>2048 <sup>+</sup><br>11<br>1536<br>(<br>5<br>768<sup>(</sup> <sup>3</sup><br>11<sup>)2 =</sup><br>15<br>30976 <sup>_<_</sup><br>1<br>2048<sup>)</sup>|_−_<br>829<br>245760|
|2b.2|_z ∈_[ <sup>1</sup><br>4<sup>_,_</sup> <sup>8</sup><br>11<sup>],</sup> <sup>_c_2</sup> <sup>_>_ 1,</sup> <sup>_z_ +</sup><sup>_c_2</sup> <sup>_<_ 2</sup>|_g_2( <sup>8</sup><br>11<sup>) +</sup><br>11<br>1536 <sup>=</sup><sup>_−_</sup><br>2293<br>154880 <sup>+</sup><br>11<br>1536|_−_<br>7103<br>929280|
|3a.1|_z ∈_( <sup>7</sup><br>8<sup>_,_ 1],</sup> <sup>_c_2</sup> <sup>_≤_1,</sup> <sup>_d ≥_0,</sup><br>_c_1 _≥c_2, _c_1+_c_2 _≤_2|_−_<br>119<br>15360 <sup>+</sup><br>5<br>6144|_−_<br>213<br>30720|
|3a.2|_z ∈_( <sup>7</sup><br>8<sup>_,_ 1],</sup> <sup>_c_2</sup> <sup>_≤_1,</sup> <sup>_d ≥_0,</sup><br>_c_1 _< c_2|_−_<br>49<br>5120 <sup>+</sup><br>1<br>512 <sup>+</sup><br>5<br>6144|_−_<br>209<br>30720|
|3a.3|_z ∈_( <sup>7</sup><br>8<sup>_,_ 1],</sup> <sup>_c_2</sup> <sup>_≤z_,</sup> <sup>_d <_ 0</sup>|_−_<br>119<br>15360 <sup>+</sup><br>45<br>17408 <sup>+</sup><br>5<br>6144 <sup>_<_</sup> <sup>_−_77+26+9</sup><br>10000|_−_<br>42<br>10000|
|3a.4|_z ∈_( <sup>7</sup><br>8<sup>_,_ 1],</sup> <sup>_c_2</sup> <sup>_∈_(</sup><sup>_z,_ 1],</sup> <sup>_d <_ 0</sup>|_−_<br>49<br>5120 <sup>+</sup><br>1<br>512 <sup>+</sup><br>5<br>1088 <sup>+</sup><br>5<br>6144 <sup>_<_</sup> <sup>_−_95+20+46+9</sup><br>10000|_−_<br>1<br>500|
|3b.1|_z ∈_( <sup>7</sup><br>8<sup>_,_ 1],</sup> <sup>_c_2</sup> <sup>_>_ 1,</sup> <sup>_z_ +</sup><sup>_c_2</sup> <sup>_<_ 2,</sup><br>_d ≥_0|_−_<br>7<br>1280 <sup>+</sup><br>1<br>256 <sup>+</sup><br>5<br>6144|_−_<br>23<br>30720|
|3b.2|_z ∈_[ <sup>15</sup><br>16<sup>_,_ 1),</sup> <sup>_c_2</sup> <sup>_>_ 1,</sup> <sup>_z_ +</sup><sup>_c_2</sup> <sup>_<_ 2,</sup><br>_d <_0|_q_( <sup>15</sup><br>16<sup>) +</sup><br>5<br>1088 <sup>+</sup><br>5<br>6144 <sup>=</sup><br>_−_<br>113<br>10240 <sup>+</sup><br>5<br>1088 <sup>+</sup><br>5<br>6144 <sup>_<_</sup> <sup>_−_110+46+9</sup><br>10000|_−_<br>55<br>10000|
|3b.3|_z ∈_( <sup>7</sup><br>8<sup>_,_</sup> <sup>15</sup><br>16<sup>],</sup> <sup>_c_2</sup> <sup>_>_ 1,</sup> <sup>_z_ +</sup><sup>_c_2</sup> <sup>_<_ 2,</sup><br>_d <_0|_−_<sup>555</sup><sup>_−_48</sup><br>65536 <sup>+</sup><br>5<br>1088 <sup>+</sup><br>5<br>6144 <sup>_<_</sup> <sup>_−_77+46+9</sup><br>10000|_−_<br>22<br>10000|
|3c.1|_z ∈_( <sup>7</sup><br>8<sup>_,_ 1],</sup> <sup>_c_2</sup> <sup>_>_ 1,</sup> <sup>_z_ +</sup><sup>_c_2</sup> <sup>_≥_2;</sup><br>_c_1 _≥z_ or _u_0 _≥_<br>5<br>12|_−_<br>7<br>1280 <sup>+</sup><br>5<br>3072 <sup>+</sup><br>5<br>6144|_−_<br>31<br>10240|
|3c.2|_z ∈_( <sup>7</sup><br>8<sup>_,_ 1],</sup> <sup>_c_2</sup> <sup>_>_ 1,</sup> <sup>_z_ +</sup><sup>_c_2</sup> <sup>_≥_2;</sup><br>_c_1 _< z_, _u_0 _<_<br>5<br>12|Convex endpoints _z ∈{_ <sup>7</sup><br>8<sup>_,_ 1</sup><sup>_}_:</sup><br>_−_110+0+46+9+3<br>10000<br>vs. <sup>_−_54+22+9+3</sup><br>10000|_−_<br>1<br>500|



36 

Table 3: Exact rational verification of Lemma 5.3 <u>(diagonal</u> bounds on _G_ mid( _z, c_ 2) for _z ∈_ [1 _,_ 4]). 

|ID|Regime & _z_-Interval|Exact Certificate|Certifie|id Bound|
|---|---|---|---|---|
|I.1|I, [1_,_2]|5(_R_I+ <sup>8</sup><br>5<sup>(35 + 48</sup><sup>_t_))</sup><sup>_≤−_145 +</sup> <sup>334</sup><br>3 <sup>+</sup> <sup>287</sup><br>9<br>=_−_<sup>16</sup><br>9 <sup>on</sup><br>[0_,_ <sup>1</sup><br>3<sup>];</sup> <sup>_≤−_145 + 334</sup><sup>_t −_830</sup><sup>_t_2</sup> <sup>_< −_111 on [</sup> <sup>1</sup><br>3<sup>_,_ 1]</sup>||_−_<br>1<br>150|
|I.2|I, [1_,_ <sup>28</sup><br>25<sup>]</sup>|5(_R_I+ <sup>258</sup><br>125<sup>(35 + 48</sup><sup>_t_))</sup><sup>_≤−_319</sup><br>5 <sup>+</sup> <sup>33402+2583</sup><br>625<br>=<br>_−_<sup>778</sup><br>125 <sup>_<_ 0 on</sup> <sup>_t ∈_[0</sup><sup>_,_</sup> <sup>3</sup><br>25<sup>]</sup>||_−_<br>43<br>5000|
|III.1|III (_g_III), [1_,_ <sup>5</sup><br>4<sup>]</sup>|_z_ = <sup>23</sup><br>20 <sup>+</sup><sup>_u_: 6400</sup><sup>_g_III</sup> <sup>_≤−_47311</sup><br>2000 <sup>+</sup> <sup>(87</sup><sup>_/_50)2</sup><br>1960<br>_< −_<sup>47296</sup><br>2000||_−_<br>739<br>200000|
|III.2|III (_g_III), [ <sup>5</sup><br>4<sup>_,_ 2]</sup>|Strictly decreasing on [ <sup>6</sup><br>5<sup>_,_ 2];</sup><br>_g_III( <sup>5</sup><br>4<sup>) =</sup><sup>_−_</sup><br>19<br>4096 <sup>_< −_</sup><br>739<br>200000||_−_<br>19<br>4096|
|III.3|III (_g_III), [ <sup>13</sup><br>10<sup>_,_ 2]</sup>|Decreasing; evaluated at _z_ = <sup>13</sup><br>10||_−_<br>18967<br>3200000|
|III.4|III (_g_III), [ <sup>7</sup><br>5<sup>_,_ 2]</sup>|Decreasing; evaluated at _z_ = <sup>7</sup><br>5||_−_<br>8351<br>800000|
|III.5|III (_g_III), [ <sup>11</sup><br>6 <sup>_,_ 2]</sup>|Decreasing; _g_III( <sup>11</sup><br>6 <sup>) =</sup><sup>_−_</sup><br>9757<br>138240 <sup>_< −_</sup><br>7<br>100<br>(975700_>_967680)||_−_<br>7<br>100|
|III.6|III (_g_III), [2_,_4]|_−_<sup>147</sup><br>6400<sup>_z_2</sup><sup>_−_</sup><br>1<br>80<sup>_z ≤g_III(2) =</sup><sup>_−_187</sup><br>1600 <sup>_< −_1</sup><br>10||_−_<sup>1</sup><br>10|
|III.7|_c_2 =_f_0_z_, [1_,_ <sup>21</sup><br>16<sup>]</sup>|_z_ = <sup>5</sup><br>4 <sup>+</sup><sup>_u_:</sup><br>32000_G_mid _≤−_3000(_u_+<br>1<br>100<sup>)2</sup><sup>_−_2247</sup><br>10<br>_< −_224||_−_<br>7<br>1000|
|III.8|_c_2 =_f_0_z_, [1_,_ <sup>23</sup><br>20<sup>]</sup>|_u ∈_[_−_<sup>1</sup><br>4<sup>_, −_1</sup><br>10<sup>]:</sup><br>_−_225_−_60_u −_3000_u_<sup>2</sup> _≤−_225 + 6_−_30 =_−_249||_−_<br>249<br>32000|
|IIaL.1|IIa-low, [1_,_2]|_s ∈_[_−_<sup>1</sup><br>2<sup>_,_ 0]:</sup> <sup>_P < −_4111, 102400(9</sup><sup>_z −_4)</sup><sup>_≤_972800;</sup><br>_s ∈_[0_,_ <sup>1</sup><br>2<sup>]:</sup> <sup>_−_1129</sup><br>5<br>+ <sup>20412</sup><br>5<br>_s −_32624_s_<sup>2</sup> _<_0<br>(∆=_−_<sup>320000176</sup><br>25<br>_<_0)||_−_<br>1<br>250|
|IIaL.2|IIa-low, [1_,_ <sup>4</sup><br>3<sup>]</sup>|_H_<sup>_′_</sup><br>1<sup>(</sup><sup>_−_1</sup><br>2<sup>) =</sup> <sup>101132</sup><br>25<br>_>_0, _H_<sup>_′_</sup><br>1<sup>(</sup><sup>_−_1</sup><br>6<sup>) =</sup> <sup>883396</sup><br>75<br>_>_0,<br>_H_1(_−_<sup>1</sup><br>6<sup>) =</sup><sup>_−_41857</sup><br>675<br>_<_0||_−_<br>29<br>5000|
|IIaL.3|IIa-low, [1_,_ <sup>6</sup><br>5<sup>]</sup>|_H_<sup>_′_</sup><br>2 <sup>_> H′_</sup><br>1 <sup>_>_ 0 on [</sup><sup>_−_1</sup><br>2<sup>_, −_3</sup><br>10<sup>];</sup><br>_H_2(_−_<sup>3</sup><br>10<sup>) =</sup><sup>_−_57603</sup><br>625<br>_<_0||_−_<br>1<br>125|
|IIaL.4|IIa-low, [ <sup>11</sup><br>6 <sup>_,_ 2]</sup>|_H_<sup>_′_</sup><br>2<sup>(</sup><sup>_s_)</sup><sup>_≤H′_</sup><br>2<sup>(</sup> <sup>1</sup><br>3<sup>) =</sup><sup>_−_592108</sup><br>15<br>_<_0;<br>_H_2( <sup>1</sup><br>3<sup>) =</sup><sup>_−_2395</sup><br>27<br>_<_0||_−_<br>1<br>125|
|IIaL.5|IIa-low, [2_,_4]|1433600_G_<sup>_∗_</sup><br>IIa<sup>(</sup><sup>_z_) =</sup><sup>_−_9648</sup><sup>_z_2</sup><sup>_−_37000</sup><sup>_z_ + 90765</sup><sup>_≤_</sup><br>_−_21827||_−_<br>3<br>200|
|IIab.1|IIa-high, [1_,_ <sup>11</sup><br>6 <sup>]</sup>|_s ∈_[_−_<sup>1</sup><br>2<sup>_,_</sup> <sup>1</sup><br>68<sup>]:</sup> <sup>_T_(</sup><sup>_s_)</sup><sup>_≤−_61 +</sup> <sup>256</sup><br>71 <sup>_< −_56;</sup> <sup>_z ≥_103</sup><br>68 <sup>:</sup><br>8000_G_mid(_z, f_0)_≤−_<sup>123</sup><br>2<br>_< −_61||_−_<br>7<br>1000|
|IIab.2|IIa-high, [1_,_ <sup>23</sup><br>20<sup>]</sup>|_T _<sup>_′_</sup>(_s_)_>_0 on [_−_<sup>1</sup><br>2<sup>_, −_7</sup><br>20<sup>];</sup> <sup>_T_(</sup><sup>_−_7</sup><br>20<sup>) =</sup><sup>_−_389</sup><br>5<br>_< −_64<br>(_G_mid _< −_<br>1<br>125<sup>)</sup>||_−_<br>249<br>32000|
|IIab.3|IIa-high, [ <sup>3</sup><br>2<sup>_,_</sup> <sup>11</sup><br>6 <sup>]</sup>|_s ∈_[0_,_ <sup>1</sup><br>68<sup>]:</sup> <sup>_T_(</sup><sup>_s_)</sup><sup>_≤−_61;</sup> <sup>_z ≥_103</sup><br>68 <sup>:</sup><br>8000_G_mid(_z, f_0)_≤−_<sup>123</sup><br>2<br>_< −_61||_−_<br>61<br>8000|
|IIab.4|IIa-high & IIb, [ <sup>11</sup><br>6 <sup>_,_ 2]</sup>|8000_G_mid(_z, f_0)_≤−_<sup>2125</sup><br>18<br>_< −_80 (_G_mid _≤−_<br>17<br>1152<sup>);</sup><br>IIb _≤G_mid(_z, z_)||_−_<br>1<br>100|
|IIab.5|IIb, [1_,_ <sup>21</sup><br>16<sup>]</sup>|Convex in _c_2; max_{G_mid(_z, z_)_, G_mid(_z, f_0_z_)_}_<br>(rows IIab.1–2, III.7–8)|_−_<br>7<br>1000|<sup>/</sup> <sup>_−_</sup><br>249<br>32000|
|IIab.6|IIb, [ <sup>21</sup><br>16<sup>_,_</sup> <sup>11</sup><br>8 <sup>]</sup>|_T_(_s_)_≤−_<sup>3751</sup><br>64 <sup>, drop</sup><br>_≥_<sup>125</sup><br>64 <sup>_⇒G_mid(</sup><sup>_z, z_)</sup><sup>_≤−_</sup><br>969<br>128000<sup>;</sup><br>+<br>1<br>1280 <sup>_·_</sup> <sup>33</sup><br>80 <sup>_⇒−_</sup><br>3711<br>512000||_−_<br>9<br>1250|
|IIab.7|IIb, [ <sup>11</sup><br>8 <sup>_,_</sup> <sup>3</sup><br>2<sup>]</sup>|<br> <br><br>_T_(_s_)_≤−_61 + <sup>512</sup><br>187<sup>, drop</sup> <sup>_≥_603</sup><br>208 <sup>_>_</sup> <sup>512</sup><br>187<sup>;</sup><br>_∂c_2_G_mid(_z, z_)_≤_<br>99<br>8320 <sup>_−_</sup><br>1<br>64 <sup>_<_ 0</sup>||_−_<br>61<br>8000|
|IIab.8|IIa-high & IIb, [2_,_4]|1433600_G_mid _≤−_9648_z_<sup>2 </sup>+2600_z_+1125_≤−_32267;<br>IIb _≤G_mid(_z, z_)||_−_<sup>1</sup><br>50|



37 

|Tabl|e 4: Exact rational certii|fication of Lemma 5.4, Case 1 (_z ∈_[<sup>11</sup><br>6 <sup>_,_ 4],</sup> <sup>_f_0</sup> <sup>_∈_</sup>|<sup>[5</sup><br>3<sup>_,_</sup> <sup>9</sup><br>5<sup>],</sup> <sup>_E_va</sup>|<sup>r</sup> <sup>_<_</sup> <sup>147</sup><br>10<sup>5</sup> <sup>).</sup>|
|---|---|---|---|---|
|ID|Subcase|Fiber Excess Bound on _h_comb(_c_1)<br>10<sup>5</sup>_G_mid|10<sup>5</sup>_h_comb|10<sup>5</sup>_H_|
|1R|_c_1 _≥z_, all regimes|11_f_0<br>12288 <sup>_≤_</sup><br>33<br>20480<br>_< −_666<br>|_<_162|_< −_357|
|1a|_c_1 _< z_, Regime I|5_f_0<br>17408 <sup>_≤_</sup><br>9<br>17408<br>_< −_666|_<_52|_< −_467|
|1b|_c_1 _< z_, IIa-low, _c_2 _≤a_max|_uM ≥_<br>5<br>48<sup>:</sup><br>5<br>256<sup>_r_2</sup> <sup>_≤_</sup><br>81<br>59648<sup>;</sup> <sup>_uM <_</sup><br>5<br>48<sup>:</sup><br>9<br>17408 <sup>+</sup> <sup>27(9</sup><sup>_/_5)2</sup><br>2048000 <sup>+</sup><br>1849<br>81920<sup>_r_2</sup><br>_≤−_800|_<_217|_< −_436|
|1c|_c_1 _< z_, IIa-low, _c_2 _> a_max|5<br>256<sup>_r_2(</sup><sup>_f_0)</sup><sup>_≤_</sup><br>81<br>59648<br>_≤−_800|_<_136|_< −_517|
|1d|_c_1 _< z_, _c_2 _> f_0|5<br>64<sup>_r_2(</sup><sup>_f_0)</sup><sup>_≤_</sup><br>81<br>14912<br>_≤−_800|_<_544|_< −_109|



Table 5: Exact rational certification of Lemma 5.4, Subcases 2(a) (Regime I) and 2(b) (Regime III) on _z ∈_ <u>[1</u> _,_<sup><u>11</u></sup> <u>6</u><sup><u>].</u></sup> 

|ID|Subcase / Interval|Key Exact Quantities|_G_-term|_h_-term|_E_var|Bound on _H_|
|---|---|---|---|---|---|---|
|2a.R|Reg. I, _c_1 _≥z_|_h ≤_<br>5_f_0<br>12288 <sup>_≤_</sup><br>25<br>36864|_−_<sup>666</sup><br>10<sup>5</sup>|68<br>10<sup>5</sup>|136<br>10<sup>5</sup>|_−_<sup>462</sup><br>10<sup>5</sup>|
|2a.L1|Reg. I, _c_1 _< z_, [ <sup>28</sup><br>25<sup>_,_</sup> <sup>11</sup><br>6 <sup>]</sup>|_uc ≥_<br>486<br>3125 <sup>_>_</sup><br>31<br>200<sup>;</sup> <sup>_h ≤_</sup><br>5<br>256<sup>_r_2</sup> <sup>_≤_</sup><br>1<br>768|_−_<sup>666</sup><br>10<sup>5</sup>|131<br>10<sup>5</sup>|136<br>10<sup>5</sup>|_−_<sup>399</sup><br>10<sup>5</sup>|
|2a.L2|Reg. I, _c_1 _< z_, [1_,_ <sup>28</sup><br>25<sup>]</sup>|max[0_,uc_+_δ_] <sup>˜</sup>_h <_ <sup>137</sup><br>125<sup>(</sup><br>5<br>17408 <sup>+</sup><br>3<br>4000<sup>)</sup><sup>_<_</sup><br>114<br>10<sup>5</sup> <sup>; tail</sup> <sup>_≤_</sup><br>45<br>17408 <sup>_<_</sup> <sup>259</sup><br>10<sup>5</sup>|_−_<sup>860</sup><br>10<sup>5</sup>|373<br>10<sup>5</sup>|90<br>10<sup>5</sup>|_−_<sup>397</sup><br>10<sup>5</sup>|
|2b.R1|Reg. III, _dR ≥_<sup>1</sup><br>4<sup>, [1</sup><sup>_,_</sup> <sup>11</sup><br>10<sup>]</sup>|_h ≤_<br>121<br>375000<sup>,</sup> <sup>_E_var</sup> <sup>_≤_</sup><br>9<br>10240|_−_<sup>369</sup><br>10<sup>5</sup>|33<br>10<sup>5</sup>|88<br>10<sup>5</sup>|_−_<sup>248</sup><br>10<sup>5</sup>|
|2b.R2|Reg. III, _dR ≥_<sup>1</sup><br>4<sup>, [</sup> <sup>11</sup><br>10<sup>_,_</sup> <sup>5</sup><br>4<sup>]</sup>|_h ≤_<br>11<br>5184<sup>,</sup> <sup>_E_var</sup> <sup>_≤_</sup><br>1<br>1024|_−_<sup>369</sup><br>10<sup>5</sup>|213<br>10<sup>5</sup>|98<br>10<sup>5</sup>|_−_<sup>58</sup><br>10<sup>5</sup>|
|2b.R3|Reg. III, _dR ≥_<sup>1</sup><br>4<sup>, [</sup> <sup>5</sup><br>4<sup>_,_</sup> <sup>13</sup><br>10<sup>]</sup>|_h ≤_<br>1183<br>500000<sup>,</sup> <sup>_E_var</sup> <sup>_≤_</sup><br>31<br>30720|_−_<sup>463</sup><br>10<sup>5</sup>|237<br>10<sup>5</sup>|101<br>10<sup>5</sup>|_−_<sup>125</sup><br>10<sup>5</sup>|
|2b.R4|Reg. III, _dR ≥_<sup>1</sup><br>4<sup>, [</sup> <sup>13</sup><br>10<sup>_,_</sup> <sup>7</sup><br>5<sup>]</sup>|_h ≤_<br>6272<br>1453125<sup>,</sup> <sup>_E_var</sup> <sup>_≤_</sup><br>11<br>10240|_−_<sup>592</sup><br>10<sup>5</sup>|432<br>10<sup>5</sup>|108<br>10<sup>5</sup>|_−_<sup>52</sup><br>10<sup>5</sup>|
|2b.R5|Reg. III, _dR ≥_<sup>1</sup><br>4<sup>, [</sup> <sup>7</sup><br>5<sup>_,_</sup> <sup>11</sup><br>6 <sup>]</sup>|AM–GM: _h ≤_<br>121<br>21870<sup>,</sup> <sup>_g_III</sup> <sup>_≤−_</sup><br>8351<br>800000|_−_<sup>1043</sup><br>10<sup>5</sup>|554<br>10<sup>5</sup>|136<br>10<sup>5</sup>|_−_<sup>353</sup><br>10<sup>5</sup>|
|2b.R6|Reg. III, _dR ∈_(0_,_ <sup>1</sup><br>4<sup>)</sup>|_qR_(_dR_)_≤qR_( <sup>1</sup><br>4<sup>) =</sup><br>7<br>3840 <sup>_<_</sup><br>366<br>2_·_10<sup>5</sup>|_−_<sup>739</sup><br>2_·_10<sup>5</sup>|366<br>2_·_10<sup>5</sup>|196<br>2_·_10<sup>5</sup>|_−_<sup>177</sup><br>2_·_10<sup>5</sup>|
|2b.L0|Reg. III, _c_1 _< z_, _u_0 _≥_<sup>1</sup><br>3|_R_( <sup>1</sup><br>3<sup>; 1) =</sup><br>1<br>816 <sup>_<_</sup><br>5<br>3072 <sup>_<_</sup><br>326<br>2_·_10<sup>5</sup>|_−_<sup>739</sup><br>2_·_10<sup>5</sup>|326<br>2_·_10<sup>5</sup>|272<br>2_·_10<sup>5</sup>|_−_<sup>141</sup><br>2_·_10<sup>5</sup>|
|2b.L1|Reg. III, _u_0 _∈_(0_,_ <sup>1</sup><br>10<sup>]</sup>|_−_<sup>1</sup><br>20<sup>(</sup> <sup>3</sup><br>8 <sup>_−u_0)2</sup> <sup>_≤−_</sup><br>121<br>32000<sup>;</sup><br>_R_(0;_f_0)_≤_<br>5<br>1088|_−_<sup>747</sup><br>10<sup>5</sup>|460<br>10<sup>5</sup>|93<br>10<sup>5</sup>|_−_<sup>194</sup><br>10<sup>5</sup>|
|2b.L2|Reg. III, _u_0 _∈_[ <sup>1</sup><br>10<sup>_,_</sup> <sup>1</sup><br>5<sup>]</sup>|_−_<sup>1</sup><br>20<sup>(</sup> <sup>3</sup><br>8 <sup>_−u_0)2</sup> <sup>_≤−_</sup><br>49<br>32000<sup>;</sup><br>_R_( <sup>1</sup><br>10<sup>; 1) =</sup><br>209<br>54400|_−_<sup>522</sup><br>10<sup>5</sup>|385<br>10<sup>5</sup>|93<br>10<sup>5</sup>|_−_<sup>44</sup><br>10<sup>5</sup>|
|2b.L3|Reg. III, _u_0 _∈_[ <sup>1</sup><br>5<sup>_,_</sup> <sup>7</sup><br>25<sup>]</sup>|_−_<sup>1</sup><br>20<sup>(</sup> <sup>3</sup><br>8 <sup>_−u_0)2</sup> <sup>_≤−_</sup><br>361<br>800000<sup>;</sup><br>_R_( <sup>1</sup><br>5<sup>; 1) =</sup><br>39<br>13600|_−_<sup>829</sup><br>2_·_10<sup>5</sup>|574<br>2_·_10<sup>5</sup>|186<br>2_·_10<sup>5</sup>|_−_<br>69<br>2_·_10<sup>5</sup>|
|2b.L4|Reg. III, _u_0 _∈_[ <sup>7</sup><br>25<sup>_,_</sup> <sup>1</sup><br>3<sup>)</sup>|_R_( <sup>7</sup><br>25<sup>; 1) =</sup><br>41<br>21250 <sup>_<_</sup> <sup>193</sup><br>10<sup>5</sup>|_−_<sup>369</sup><br>10<sup>5</sup>|193<br>10<sup>5</sup>|93<br>10<sup>5</sup>|_−_<sup>83</sup><br>10<sup>5</sup>|



_Note:_ In row 2b.R6, the _h_ -term is _qR_ (<sup><u>1</u></sup> 4<sup>)(whichalreadycombines</sup><sup>_h_comband</sup><sup>_−_</sup> 20<sup><u>1</u>(</sup><sup>_c_2</sup><sup>_−_</sup><sup><u>11</u></sup> 8<sup>_z_)2).Inrows2b.L1–2b.L3,the</sup> _−_ <u>369</u> _−_ <u>378</u> _G_ -term sums _g_ III _≤−_ 2<sup><u>739</u></sup> _·_ 10<sup>5andthe</sup><sup>_−_</sup> 20<sup><u>1</u>(</sup><sup><u>3</u></sup> 8<sup>_−u_0)2penalty:</sup> 10<sup>5</sup> ,<sup>_−_</sup><sup><u>369</u></sup> 10<sup>_−_5</sup><sup><u>153</u></sup> , and<sup>_−_</sup><sup><u>739</u></sup> 2 _·_ 10<sup>_−_590</sup> . 

38 

Table 6: Exact rational certification of Lemma 5.4, Subcase 2(c) (Regimes IIa-high and IIb on _z ∈_ [1 _,_<sup><u>11</u></sup> 6<sup>]).</sup> 

|**(A) R**|**ight fiber **|**(**_c_1|_≥z_**) a**|**nd lef**|**t fiber (**_c_1 _< z_**) with** _dR ≤_<br>1<br>16||||||
|---|---|---|---|---|---|---|---|---|---|---|
|ID|Subcase /|Inte|rval||Key Exact Quantities|10<sup>5</sup>_G_mid|10<sup>5</sup>_h_|10<sup>5</sup>_E_var|10|<sup>5</sup>_H_|
|2c.R1|_c_1 _≥z_, _dR_|= 0|||_h ≤_<br>5_f_0<br>12288 <sup>_≤_</sup><br>25<br>36864|_≤−_700|_<_68|_<_136|_< −_|496|
|2c.R2|_c_1 _≥z_, _dR _|_∈_(|0_,_ <sup>1</sup><br>4<sup>)</sup>||(5.13): _<_ <sup>68+82+261</sup><br>10<sup>5</sup><br>= <sup>411</sup><br>10<sup>5</sup>|_≤−_700|_<_411|_<_136|_< −_|153|
|2c.R3|_c_1 _≥z_, _dR _|_≥_<sup>1</sup><br>4|<sup>, [1</sup><sup>_,_</sup> <sup>3</sup><br>2<sup>]</sup>||_h <_<br>7<br>1280<sup>,</sup> <sup>_E_var</sup> <sup>_≤_</sup><br>7<br>6144<sup>;</sup><br>_−_<br>7<br>1000 <sup>+</sup><br>7<br>1280 <sup>+</sup><br>7<br>6144 <sup>=</sup><sup>_−_</sup><br>301<br>768000|_≤−_700|_<_547|_<_114|_< _|_−_39|
|2c.R4|_c_1 _≥z_, _dR _|_≥_<sup>1</sup><br>4|<sup>, [</sup> <sup>3</sup><br>2<sup>_,_</sup> <sup>11</sup><br>6|<sup>]</sup>|_G_mid _≤−_<br>61<br>8000<sup>;</sup> <sup>_h ≤_</sup><br>121<br>21870|_< −_762|_<_554|_<_136|_< _|_−_72|
|2c.L0|_c_1 _< z_, _dR_|= 0|||5<br>64<sup>_r_2(</sup><sup>_f_0)</sup><sup>_≤_</sup><br>1<br>192|_≤−_700|_<_521|_<_136|_< _|_−_43|
|2c.L1|_c_1 _< z_, _dR _|_∈_(|0_,_ <sup>1</sup><br>16<sup>], [</sup>|<sup>1</sup><sup>_,_</sup> <sup>3</sup><br>2<sup>]</sup>|1445<br>16384<sup>_r_2</sup> <sup>_≤_</sup><br>14161<br>2605056<sup>;</sup> <sup>_E_var</sup> <sup>_≤_</sup><br>7<br>6144|_≤−_700|_<_544|_<_114|_< _|_−_42|
|2c.L2|_c_1 _< z_, _dR _|_∈_(|0_,_ <sup>1</sup><br>16<sup>], [</sup>|<sup>3</sup><br>2<sup>_,_</sup> <sup>11</sup><br>6 <sup>]</sup>|1445<br>16384<sup>_r_2</sup> <sup>_≤_</sup><br>289<br>49152<sup>;</sup> <sup>_G_mid</sup> <sup>_≤−_</sup><br>61<br>8000|_< −_762|_<_588|_<_136|_< _|_−_38|
|**(B**|**) Left fibe**|**ir (**|_c_1 _< z_**)**|**,** _dR ∈_|( <sup>1</sup><br>16<sup>_,_ (</sup><sup>_f_0</sup><sup>_−_1)</sup><sup>_z_]</sup> <sup>**via** (5.4)</sup> <sup>**at**</sup> <sup>_g_0 =</sup>|<sup>_c_0</sup><sup>_/f_0</sup> <sup>**(units of** 1</sup>|<sup>0</sup><sup>_−_5</sup><sup>**)**</sup>||||
|ID|[_za, zb_]|_c_0|_dL <_|¯_s_0|min <sup>8</sup><sup>_f_0</sup><sup>_−_5</sup><br>_f_<sup>2</sup><br>0<br>1<br>2<sup>_s_0</sup><sup>_dL_</sup><br>(¯_s_0+_fb/_64)<sup>2</sup><br>2_α_1(_fa_)|_M_(_g_0)|_E_var|_G_mid|_H <_||
|(i)|[1_,_ <sup>23</sup><br>20<sup>]</sup>|1<br>8|151<br>2000|151<br>40000|3<br>_<_15<br>_<_330|_<_185 + 364 = 549|_<_92|_< −_778|_−_122||
|(ii)|[ <sup>23</sup><br>20<sup>_,_</sup> <sup>5</sup><br>4<sup>]</sup><br>|37<br>200|5<br>32|7<br>1280|_>_ <sup>63</sup><br>20<br>_<_43<br>_<_320|_<_247 + 239 = 486|_<_98|_≤−_700|_−_73||
|(iii|) [ <sup>5</sup><br>4<sup>_,_</sup> <sup>21</sup><br>16<sup>]</sup>|9<br>40|17<br>80|17<br>2560|115<br>36<br>_<_71<br>_<_320|_<_275 + 179 = 454|_<_102|_≤−_700|_−_73||
|(iv|) [ <sup>21</sup><br>16<sup>_,_</sup> <sup>11</sup><br>8 <sup>]</sup>|1<br>4|7<br>26|3<br>400|540<br>169<br>_<_101<br>_<_314|_<_292 + 152 = 444|_<_106|_≤−_720|_−_69||
|(v)|[ <sup>11</sup><br>8 <sup>_,_</sup> <sup>3</sup><br>2<sup>]</sup>|11<br>40|43<br>112|9<br>1120|155<br>49<br>_<_155<br>_<_334|_<_301 + 131 = 432|_<_114|_< −_762|_−_61||
|(vi|) [ <sup>3</sup><br>2<sup>_,_</sup> <sup>11</sup><br>6 <sup>]</sup>|13<br>40|—|¯_s_0(_f_0)|—<br>_<_200<br>_<_307|_<_307 + 70 = 377|_<_136|_< −_762|_−_49||



_Notes for (B):_ In rows (i)–(v), the endpoint upper bounds on the convex slope _s_ ¯0 _−_<sup>_c_</sup> 5<sup><u>0</u>+</sup><sup>_<u>f</u>_</sup> 32<sup><u>0</u>+</sup> 8 _cf_ <u>00</u><sup>are</sup> 10<sup><u>2784</u>,</sup> 10<sup><u>2534</u>,</sup> 10<sup><u>2334</u>,</sup> 10<sup><u>2234</u>,and</sup> 10214<sup>4;thetwosummandsin</sup><sup>_M_(</sup><sup>_g_0)are</sup><sup>_c_</sup> _f_<sup><u>0</u></sup> _a_<sup>_s_¯0</sup> + 64<sup>_c_</sup><sup><u>0</u></sup><sup>_−_</sup> 80<sup>_c_</sup> <u>0</u><sup>2min8</sup><sup>_<u>f</u>_</sup> _f_<sup><u>0</u></sup> 0<sup>2</sup><sup>_−_5</sup> and (slope)<sup>2</sup> _/_ (2 _α_ 2( _fa_ )). In row (vi), _s_ ¯0( _f_ 0) = 40011<sup>(5</sup><sup>_−_3</sup><sup>_f_0)(</sup><sup>_f_0</sup><sup>_−_1)</sup><sup>_≤_</sup> 125011<sup>,</sup><sup>_s_¯0(</sup><sup>_f_0) +</sup><sup>_<u>f</u>_</sup> 64<sup><u>0</u></sup><sup>_≤_</sup> 84480025969<sup>_<_</sup> 10<sup><u>3084</u>,2</sup><sup>_α_1(</sup><sup>_f_0)</sup><sup>_≥_</sup> 10031<sup>,</sup><sup>_ϕ_6(</sup><sup>_f_0)</sup><sup>_≤ϕ_6(</sup><sup><u>7</u></sup> 5<sup>) =</sup> 5600009278<sup>_<_</sup> 10<sup><u>1664</u>,and</sup> 2 _α_ 2( _f_ 0) _≥_ 400<sup><u>159</u>,and</sup> 2<sup><u>1</u></sup><sup>_s_0</sup><sup>_dL≤_</sup> 8000121<sup>(5</sup><sup>_−_3</sup><sup>_f_0)(</sup><sup>_f_0</sup><sup>_−_1)2</sup><sup>_≤_</sup> 60750121<sup>_<_</sup> 10<sup><u>2005</u>byAM–GM.Ineveryrow,thetabulatedupperboundon</sup> <u>(</u> _s_ <u>0+</u> _<u>f</u>_ <u>0</u> _<u>/</u>_ 64)<sup>2</sup> 2 _α_ 1( _f_ 0) (using _s_ ¯0( _f_ 0) in row (vi)) is strictly smaller than the tabulated upper bound on _M_ ( _g_ 0), so (5.4) bounds sup _u≥_ 0 _h_<sup>˜</sup> ( _u_ ) by the sum of the 2<sup><u>1</u></sup><sup>_s_0</sup><sup>_dL_and</sup><sup>_M_(</sup><sup>_g_0)upperbounds.</sup> 

39 

Table 7: Exact rational certification of Lemma 5.4, Subcase 2(d) (Strict Regime IIa-low on _z ∈_ (1 _,_<sup><u>11</u></sup> 6<sup>];</sup> numeric columns in units of 10<sup>_−_5</sup> <u>).</u> 

|ID|Subcase / Interval|Key Exact Quantities|10<sup>5</sup>_G_mid|10<sup>5</sup>_h_|10<sup>5</sup>_E_var|10<sup>5</sup>_H_|
|---|---|---|---|---|---|---|
|2d.R|_c_1 _≥z_, (1_,_ <sup>11</sup><br>6 <sup>]</sup>|_h ≤_<br>5_f_0<br>12288 <sup>_≤_</sup><br>25<br>36864|_≤−_400|_<_68|_<_136|_< −_196|
|2d.A1|_c_2 _≤a_max, _uM ≥_<br>5<br>48<sup>,</sup> <sup>_f_0</sup> <sup>_≥_20</sup><br>17|˜_h_(_uM_)_≤−_<br>5<br>4096<sup>_f_0; tail</sup><br>_≤_<br>5<br>256<sup>_r_2</sup> <sup>_≤_</sup><br>_f_0<br>1024 <sup>_⇒_sup ˜</sup><sup>_h_ = 0</sup>|_≤−_400|0|_<_136|_< −_264|
|2d.A2|_c_2 _≤a_max, _uM ≥_<br>5<br>48<sup>,</sup> <sup>_f_0</sup> <sup>_<_</sup> <sup>20</sup><br>17|max[_uM ,um_] <sup>˜</sup>_h < −_<br>5<br>4096 <sup>+</sup><br>3<br>320<sup>(</sup> <sup>6</sup><br>37<sup>)2</sup> <sup>_<_</sup><br>_−_<sup>97</sup><br>10<sup>5</sup> <sup>; ˜</sup><sup>_h′_(</sup><sup>_u_+</sup><br>_m_<sup>)</sup><sup>_<_</sup> <sup>215</sup><br>10<sup>4</sup> <sup>adds</sup> <sup>_<_</sup> <sup>218</sup><br>10<sup>5</sup>|_≤−_580|_<_121|_<_96|_< −_363|
|2d.A3|_c_2 _≤a_max, _uM <_<br>5<br>48<sup>, [</sup> <sup>4</sup><br>3<sup>_,_</sup> <sup>11</sup><br>6 <sup>]</sup>|_uc >_ <sup>257</sup><br>720 <sup>_>_</sup> <sup>1</sup><br>3 <sup>_⇒_˜</sup><sup>_h′_(</sup><sup>_uc_)</sup><sup>_<_</sup><br>_−_<sup>_f_0</sup><br>64<sup>_,_ ˜</sup><sup>_h′_(</sup><sup>_u_+</sup><br>_m_<sup>)</sup><sup>_<_ 0; max</sup><sup>_≤_</sup><br>5_f_0<br>17408|_≤−_400|_<_48|_<_136|_< −_216|
|2d.A4|_c_2 _≤a_max, _uM <_<br>5<br>48<sup>, [</sup> <sup>83</sup><br>68<sup>_,_</sup> <sup>4</sup><br>3<sup>]</sup>|_uc >_ <sup>157</sup><br>867 <sup>_>_</sup><br>9<br>50 <sup>_⇒_˜</sup><sup>_h′_(</sup><sup>_uc_)</sup><sup>_<_</sup><br>0_,_ <sup>˜</sup>_h_<sup>_′_</sup>(_u_<sup>+</sup><br>_m_<sup>)</sup><sup>_<_</sup> <sup>_f_0</sup><br>64<sup>; rise</sup> <sup>_<_</sup><br>48<br>10<sup>5</sup> <sup>+</sup> <sup>131</sup><br>10<sup>5</sup>|_≤−_580|_<_179|_<_104|_< −_297|
|2d.A5|_c_2 _≤a_max, _uM <_<br>5<br>48<sup>, [</sup> <sup>6</sup><br>5<sup>_,_</sup> <sup>83</sup><br>68<sup>)</sup>|_uc >_<br>907<br>6000 <sup>_>_</sup><br>3<br>20 <sup>_⇒_˜</sup><sup>_h′_(</sup><sup>_u−_</sup><br>_m_<sup>)</sup><sup>_<_</sup><br>_−_2803<br>2960000 <sup>_<_ 0; rise</sup> <sup>_<_</sup><br>48<br>10<sup>5</sup> <sup>+</sup> <sup>131</sup><br>10<sup>5</sup>|_≤−_580|_<_179|_<_96|_< −_305|
|2d.A6|_c_2 _≤a_max, _uM <_<br>5<br>48<sup>, (1</sup><sup>_,_</sup> <sup>6</sup><br>5<sup>)</sup>|_um −uc <_<br>4<br>27<sup>: max[</sup><sup>_u_</sup>_M _<sup>_,um_] ˜</sup><sup>_h <_</sup><br>29<br>87040 <sup>+</sup><br>29<br>21600 <sup>+</sup><br>1<br>4860 <sup>_<_</sup> <sup>190</sup><br>10<sup>5</sup> <sup>;</sup><br>˜_h_<sup>_′_</sup>(_u_<sup>+</sup><br>_m_<sup>)</sup><sup>_<_</sup><br>3<br>100 <sup>adds</sup> <sup>_<_</sup><br>72<br>17000 <sup>_<_</sup> <sup>424</sup><br>10<sup>5</sup>|_≤−_800|_<_614|_<_95|_< −_91|
|2d.B1|_c_2 _> a_max, _uc ≥_<br>5<br>24<sup>,</sup> <sup>_f_0</sup> <sup>_≥_20</sup><br>17|˜_h_(_uM_)_≤−_<br>5<br>3072<sup>_f_0; tail</sup><br>_≤_<br>_f_0<br>1024 <sup>_⇒_sup ˜</sup><sup>_h_ = 0</sup>|_≤−_400|0|_<_136|_< −_264|
|2d.B2|_c_2 _> a_max, _uc ≥_<br>5<br>24<sup>,</sup> <sup>_f_0</sup> <sup>_<_</sup> <sup>20</sup><br>17|max[_uM ,um_] <sup>˜</sup>_h < −_<br>5<br>3072 <sup>+</sup><br>3<br>8000 <sup>_<_</sup><br>_−_<sup>124</sup><br>10<sup>5</sup> <sup>; ˜</sup><sup>_h′_(</sup><sup>_u_+</sup><br>_m_<sup>)</sup><sup>_<_</sup> <sup>222</sup><br>10<sup>4</sup> <sup>adds</sup> <sup>_<_</sup> <sup>232</sup><br>10<sup>5</sup>|_≤−_580|_<_108|_<_96|_< −_376|
|2d.B3|_c_2 _> a_max, _uc <_<br>5<br>24<sup>, [</sup> <sup>4</sup><br>3<sup>_,_</sup> <sup>3</sup><br>2<sup>]</sup>|_−_<sup>˜</sup>_h_<sup>_′ _</sup>_≥_<br>91<br>12000 <sup>on (0</sup><sup>_, uM_)</sup><sup>_⇒_˜</sup><sup>_h_(</sup><sup>_uM_)</sup><sup>_<_</sup><br>_−_<br>9191<br>5472000 <sup>_< −_167</sup><br>10<sup>5</sup> <sup>; rises</sup> <sup>_≤_</sup><br>289<br>384000<br>(_<_76) and _≤_<br>21609<br>6360000 <sup>(</sup><sup>_<_ 340)</sup>|_≤−_400|_<_249|_<_114|_< −_37|
|2d.B4|_c_2 _> a_max, _uc <_<br>5<br>24<sup>, [</sup> <sup>3</sup><br>2<sup>_,_</sup> <sup>11</sup><br>6 <sup>]</sup>|_−_<sup>˜</sup>_h_<sup>_′ _</sup>_≥_<br>7<br>640 <sup>on</sup><br>(0_, uM_)_⇒_<sup>˜</sup>_h_(_uM_)_< −_<br>707<br>291840 <sup>_< −_242</sup><br>10<sup>5</sup> <sup>;</sup><br>rises _≤_<br>169<br>384000 <sup>(</sup><sup>_<_ 45) and</sup> <sup>_≤_</sup><br>361<br>120000<br>(_<_301)|_≤−_400|_<_104|_<_136|_< −_160|
|2d.B5|_c_2 _> a_max, _uc <_<br>5<br>24<sup>, (1</sup><sup>_,_</sup> <sup>4</sup><br>3<sup>],</sup> <sup>_u ≤um_</sup>|max[0_,um_] <sup>˜</sup>_h ≤_<br>max_{_0_,_<br>3<br>128<sup>_w −_</sup><br>9<br>80<sup>_w_2</sup><sup>_} ≤_</sup><br>5<br>4096|_≤−_580|_<_123|_<_104|_< −_353|
|2d.B6|_c_2 _> a_max, _uc <_<br>5<br>24<sup>, (1</sup><sup>_,_</sup> <sup>6</sup><br>5<sup>],</sup> <sup>_u > um_</sup>|24<br>5 <sup>_A_2</sup><br>_z _<sup>_<_</sup><br>3<br>640 <sup>_<_</sup> <sup>469</sup><br>10<sup>5</sup> <sup>; +</sup><sup>_w_-max</sup> <sup>_<_</sup><br>49<br>10<sup>5</sup>|_≤−_800|_<_518|_<_95|_< −_187|
|2d.B7|_c_2 _> a_max, _uc <_<br>5<br>24<sup>, [</sup> <sup>6</sup><br>5<sup>_,_</sup> <sup>4</sup><br>3<sup>],</sup> <sup>_u > um _</sup>|<sup>_Az ≤_</sup><br>113<br>4000 <sup>_⇒_24</sup><br>5 <sup>_A_2</sup><br>_z_ <sup>=</sup> <sup>38307</sup><br>10<sup>7</sup><br>_<_ <sup>384</sup><br>10<sup>5</sup> <sup>;</sup><br>+_w_-max _<_<br>49<br>10<sup>5</sup>|_≤−_580|_<_433|_<_104|_< −_43|



40 

## **References** 

- [1] H. Bosse, J. Byrka, and E. Markakis, _New algorithms for approximate Nash equilibria in bimatrix games_ , Theoretical Computer Science **411** (2010), 164–173. 

- [2] Y. Cai, V. Gupta, Y. Jiang, C. Liaw, A. Mehta, G. Velegkas, and D. Wang, _Cogentic: Multi-agent orchestration for automated proof discovery_ , arXiv preprint arXiv:2609.40324 (2026). 

- [3] C. Daskalakis, A. Mehta, and C. H. Papadimitriou, _A note on approximate Nash equilibria_ , Theoretical Computer Science **410** (2009), 1581–1588. 

- [4] A. Deligkas, M. Fasoulakis, and E. Markakis, _A polynomial-time algorithm for_ 1 _/_ 3 _-approximate Nash equilibria in bimatrix games_ , ACM Transactions on Algorithms **19** (2023), Article 31 (preliminary version in ESA 2022). 

- [5] T. Feder, H. Nazerzadeh, and A. Saberi, _Approximating Nash equilibria using small-support strategies_ , Games and Economic Behavior **61** (2007), 259–271. 

- [6] G. B. Folland, _Real Analysis: Modern Techniques and Their Applications_ , 2nd ed., John Wiley & Sons, New York, 1999. 

- [7] L. G. Khachiyan, _A polynomial algorithm in linear programming_ , Doklady Akademii Nauk SSSR **244** (1979), 1093–1096 (English translation: Soviet Mathematics Doklady **20** (1979), 191–194). 

- [8] D. Li and H. Li, _A simple algorithm breaking the_ 1 _/_ 3 _barrier for approximate Nash equilibria in bimatrix games_ , arXiv preprint arXiv:2610.05317 (2026). 

- [9] R. J. Lipton, E. Markakis, and A. Mehta, _Playing large games using simple strategies_ , in Proceedings of the 4th ACM Conference on Electronic Commerce (EC), 2003, pp. 36–41. 

- [10] J. F. Nash, _Non-cooperative games_ , Annals of Mathematics **54** (1951), 286–295. 

- [11] A. Rubinstein, _Settling the complexity of computing approximate two-player Nash equilibria_ , in Proceedings of the 57th Annual IEEE Symposium on Foundations of Computer Science (FOCS), 2016, pp. 258–265. 

- [12] A. Schrijver, _Theory of Linear and Integer Programming_ , John Wiley & Sons, Chichester, 1986. 

- [13] H. Tsaknakis and P. G. Spirakis, _An optimization approach for approximate Nash equilibria_ , Internet Mathematics **5** (2008), 365–382. 

41 

