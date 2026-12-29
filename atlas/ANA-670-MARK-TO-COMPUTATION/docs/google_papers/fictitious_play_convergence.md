# Polynomial Dimension Dependence for Fictitious Play Convergence<sup>*</sup> 

### November 24, 2026 

##### **Abstract** 

How slowly can simultaneous discrete-time Fictitious Play (FP) converge in a finite twoplayer zero-sum game of size _N_ ? While Robinson (1951) and Shapiro (1958) established an _O_ ( _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_N−_2)</sup> ) upper bound on the empirical duality gap, Karlin (1959) conjectured a universal _O_ ( _T_<sup>_−_1</sup><sup>_/_2</sup> ) rate. Daskalakis and Pan (2014) refuted the strong form of Karlin’s conjecture by showing that when best-response ties are broken adversarially at each round, simultaneous FP on the _n × n_ identity matrix _In_ can converge at the slow rate Ω( _T_<sup>_−_1</sup><sup>_/n_</sup> ); however, their lower bound relies crucially on adversarial tie-breaking, and Abernethy, Lai, and Wibisono (2021) proved that fixed lexicographic tie-breaking restores the _O_ ( _T_<sup>_−_1</sup><sup>_/_2</sup> ) rate on _In_ and all diagonal games with positive diagonal entries. Recently, Wang (2025) refuted the weak form of Karlin’s conjecture (under any tie-breaking rule) by constructing a 10 _×_ 10 game ( _N_ = 20) that couples three copies of Rock-Paper-Scissors to achieve a duality gap of Ω( _T_<sup>_−_1</sup><sup>_/_3</sup> ). However, whether tie-free simultaneous FP can converge at rates slower than Ω( _T_<sup>_−_1</sup><sup>_/_3</sup> )—and how the convergence exponent _α_ ( _N_ ) in Ω( _T_<sup>_−α_(</sup><sup>_N_)</sup> ) scales with the game size _N_ —remained open; in particular, iterating a three-copy block construction across _d_ levels would require exponential game size _Nd_ = Ω(3<sup>_d_</sup> ). 

In this paper, we resolve the polynomial dimension dependence problem for simultaneous FP under fixed lexicographic tie-breaking. For every integer _d ≥_ 1, we construct an explicit rational skew-symmetric game _Ad ∈_ [ _−_ 1 _,_ 1]<sup>_nd×nd_</sup> of quadratic size _Nd_ = 2 _nd_ = 4 _d_<sup>2</sup> + 14 _d −_ 10 = Θ( _d_<sup>2</sup> ) (with _N_ 1 = 8) such that simultaneous FP initialized at ( _X_ 0 _, Y_ 0) = (0 _,_ 0) is strictly tie-free at every round _t ≥_ 2 and satisfies Gap _Ad_ (¯ _xT ,_ ¯ _yT_ ) _≥ κdT_<sup>_−_1</sup><sup>_/_(</sup><sup>_d_+1)</sup> for all _T ≥ T_ 0( _d_ ), giving _αd_ = Θ( _Nd_<sup>_−_1</sup><sup>_/_2</sup> ). Our key innovation is a _single-copy run-and-reset gadget_ that embeds a single copy of the level-( _ℓ −_ 1) game _Mℓ−_ 1 into _Mℓ_ bordered by only _mℓ_ = 4 _ℓ_ +5 pure helper strategies, resetting the inner cumulative utilities in place via division-free linear algebra in a descending binomial polynomial basis. In concurrent and independent work, Abernethy, Lazarsfeld, and Wibisono (2026) also obtain games with duality gap Ω( _T_<sup>_−α_(</sup><sup>_N_)</sup> ) for _α_ ( _N_ ) = Θ( _N_<sup>_−_1</sup><sup>_/_2</sup> ). 

## **1 Introduction** 

In a finite two-player zero-sum matrix game _A ∈_ [ _−_ 1 _,_ 1]<sup>_n×m_</sup> of total size _N_ = _n_ + _m_ , simultaneous discrete-time Fictitious Play (FP), introduced by Brown [3, 4], is the canonical learning dynamic in which both players maintain cumulative action counts ( _Xt, Yt_ ) _∈_ Z<sup>_n_</sup> _≥_ 0<sup>_×_Z</sup><sup>_m_</sup> _≥_ 0<sup>and,ateachround</sup> _t ≥_ 1, simultaneously play the lexicographically first pure best response to the opponent’s historical empirical distribution. Robinson [8] proved that the empirical strategies (¯ _xT ,_ ¯ _yT_ ) = _T_ <u>1</u><sup>(</sup><sup>_XT , YT_)</sup> converge to Nash equilibrium as _T →∞_ , and Shapiro [9] proved that the empirical duality gap 

Gap _A_ (¯ _xT ,_ ¯ _yT_ ) := max _i∈_ [ _n_ ]<sup>(</sup><sup>_Ay_¯</sup><sup>_T_)</sup><sup>_i −_</sup> _j_<sup>min</sup> _∈_ [ _m_ ]<sup>(</sup><sup>_A⊤x_¯</sup><sup>_T_)</sup><sup>_j_</sup> 

> * The main result was entirely obtained by Cogentic [5], an agentic framework for mathematical discovery, using Gemini 4 as the base model. 

1 

|**Result**|**Tie-Breaking**|**Gap Rate**|**Game Size** _N_|**Exponent** _α_(_N_)|
|---|---|---|---|---|
|Shapiro [9] (Upper bound)|Arbitrary|_O_(_T _<sup>_−_1</sup><sup>_/_(</sup><sup>_N−_2)</sup>)|_N_|_≥_<br>1<br>_N−_2|
|Daskalakis–Pan [6] (_In_)|Adversarial ties|Ω(_T _<sup>_−_1</sup><sup>_/n_</sup>)<br>|2_n_|Θ(_N _<sup>_−_1</sup>) (with ties)|
|Abernethy et al. [1] (Diagonal)|Lexicographic|_O_(_T _<sup>_−_1</sup><sup>_/_2</sup>)|2_n_|1<br>2 <sup>(upper bound)</sup>|
|Wang [10] (3-copy RPS, _d_= 2)|Strictly tie-free|Ω(_T _<sup>_−_1</sup><sup>_/_3</sup>)|20 (10_×_10)|Fixed (_α_= <sup>1</sup><br>3<sup>)</sup>|
|Abernethy et al. [2] (concurrent)|Strictly tie-free|Θ(_T _<sup>_−_1</sup><sup>_/_(</sup><sup>_d_+1)</sup>)|2_d_<sup>2 </sup>+ 8_d −_2|Θ(_N _<sup>_−_1</sup><sup>_/_2</sup>)|
|**Theorem 1 (This paper)**|**Strictly tie-free**|**Ω**(**T**<sup>_−_</sup><sup>**1**</sup><sup>_/_(</sup><sup>**d**+</sup><sup>**1**)</sup>)|**4d**<sup>**2** </sup>+**14d**_−_**10**|**Θ**(**N**<sup>_−_</sup><sup>**1**</sup><sup>_/_</sup><sup>**2**</sup>)|



Table 1: Comparison of upper and lower bounds on the convergence rate Gap _A_ (¯ _xT ,_ ¯ _yT_ ) = Θ( _T_<sup>_−α_(</sup><sup>_N_)</sup> ) of simultaneous discrete-time Fictitious Play in games of total size _N_ = _n_ + _m_ . 

<u>1</u> (where [ _k_ ] := _{_ 1 _, . . . , k}_ ) satisfies Gap _A_ (¯ _xT ,_ ¯ _yT_ ) = _O_ ( _T_<sup>_−_</sup> _N −_ 2 ) under arbitrary tie-breaking. While Shapiro’s bound matches _O_ ( _T_<sup>_−_1</sup><sup>_/_2</sup> ) for 2 _×_ 2 games ( _N_ = 4), it degrades exponentially with the game size _N_ , and Karlin [7] famously conjectured that simultaneous FP converges at the dimensionindependent rate _O_ ( _T_<sup>_−_1</sup><sup>_/_2</sup> ) in every finite zero-sum game. Over the past decade, two lines of work have clarified the role of tie-breaking and dimension in Karlin’s conjecture (Table 1): 

-  **Adversarial vs. Fixed Tie-Breaking on Diagonal Games:** Daskalakis and Pan [6] refuted the _strong_ form of Karlin’s conjecture by showing that on the _n × n_ identity matrix _In_ ( _N_ = 2 _n_ ), breaking best-response ties adversarially via an adaptive, time-varying schedule can slow simultaneous FP to Ω( _T_<sup>_−_1</sup><sup>_/n_</sup> ). However, their lower bound relies crucially on ties, and Abernethy, Lai, and Wibisono [1] proved that fixed lexicographic tie-breaking restores the tight Θ( _T_<sup>_−_1</sup><sup>_/_2</sup> ) rate on _In_ and the _O_ ( _T_<sup>_−_1</sup><sup>_/_2</sup> ) upper bound on all diagonal games with positive diagonal entries. 

-  **Refuting the Weak Conjecture for** _d_ = 2 **via Three Coupled Copies of Rock-PaperScissors (RPS):** Recently, Wang [10] refuted the _weak_ form of Karlin’s conjecture by constructing a 10 _×_ 10 skew-symmetric game ( _N_ = 20) in which simultaneous FP is strictly tie-free after round 1 and has duality gap Ω( _T_<sup>_−_1</sup><sup>_/_3</sup> ) ( _d_ = 2), embedding three copies of the 3 _×_ 3 RPS payoff matrix _A_ rps into a 9 _×_ 9 block-circulant core game with an entrywise negative symmetric 3 _×_ 3 coupling block _B_ . Extending Wang’s three-copy block-circulant framework recursively across _d_ levels—coupling three copies of the level-( _ℓ −_ 1) game at each level _ℓ_ for rate Ω( _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_d_+1)</sup> )—requires games of size _Nd_ = Θ(3<sup>_d_</sup> ), corresponding to an exponent _α_ ( _N_ ) = Θ(1 _/_ log _N_ ) in Gap = Ω( _T_<sup>_−α_(</sup><sup>_N_)</sup> ). 

We study the following question: 

_How slowly can tie-free simultaneous Fictitious Play converge in a game of total size N ? Specifically, is there a constant δ >_ 0 _such that, for infinitely many N , some game A of total size N on which simultaneous FP is tie-free after round_ 1 _has_ Gap _A_ (¯ _xT ,_ ¯ _yT_ ) = Ω( _T_<sup>_−α_(</sup><sup>_N_)</sup> ) _with exponent α_ ( _N_ ) = _O_ ( _N_<sup>_−δ_</sup> ) _?_ 

### **1.1 Main Result** 

We answer this question affirmatively, with _δ_ = <u>12</u><sup>,byconstructingafamilyofrationalskew-</sup> symmetric games of quadratic size _Nd_ = Θ( _d_<sup>2</sup> ) whose simultaneous FP trajectory is strictly tie-free after the first round and achieves the Ω( _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_d_+1)</sup> ) lower bound for all _d ≥_ 1 and all _T ≥ T_ 0( _d_ ). Since _d_ +11<sup>=Θ(</sup><sup>_N_</sup> _d_<sup>_−_1</sup><sup>_/_2</sup> ), this shows that for infinitely many _N_ there are games of total size _N_ in 

2 

which tie-free simultaneous FP has duality gap Ω( _T_<sup>_−_Θ(1</sup><sup>_/_</sup> _~~√~~ N_ )). We do not claim that this rate is the slowest possible: whether the exponent can be reduced from Θ( _N_<sup>_−_1</sup><sup>_/_2</sup> ) to the Θ(1 _/N_ ) of Shapiro’s upper bound _O_ ( _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_N−_2)</sup> ) remains open. 

**Theorem 1** (Polynomial Dimension Lower Bound for Simultaneous Fictitious Play) **.** _For every integer d ≥_ 1 _, there exists an explicit rational skew-symmetric payoff matrix Ad ∈_ [ _−_ 1 _,_ 1]<sup>_nd×nd_</sup> _(A_<sup>_⊤_</sup> _d_<sup>=</sup><sup>_−Ad)ofdimension_</sup> 



<!-- Start of picture text -->
d<br>nd = 4 + ∑︂(4 ℓ + 5) = 2 d 2 + 7 d − 5 ,<br>ℓ =2<br><!-- End of picture text -->

_and total strategy count_ 



<!-- Start of picture text -->
Nd := 2 nd = 4 d 2 + 14 d − 10 ( with 2( d  + 1) 2 ≤ Nd ≤ 9 2 ( d  + 1)2 and Nd ≤ 18 d 2) ,<br><!-- End of picture text -->

_such that simultaneous discrete-time Fictitious Play on Ad initialized at_ ( _X_ 0 _, Y_ 0) = (0 _,_ 0) _with fixed lexicographic tie-breaking satisfies:_ 

_1._ **_Strict Tie-Freeness:_** _After the deterministic initialization step i_ 1 = _j_ 1 = 1 _at round t_ = 1 _, at every round t ≥_ 2 _both players’ best-response sets are singletons equal to the same action i_<sup>_∗_</sup> _t_<sup>_∈_[</sup><sup>_nd_]</sup><sup>_:_</sup> 

argmax( _AdYt−_ 1) _i_ = argmin( _A_<sup>_⊤_</sup> _d_<sup>_Xt−_1)</sup><sup>_j_=</sup><sup>_{i_</sup> _t_<sup>_∗}._</sup> _i∈_ [ _nd_ ] _j∈_ [ _nd_ ] _In particular, both players uniquely play it_ = _jt_ = _i_<sup>_∗_</sup> _t_<sup>_andnotieseveroccuratanyround_</sup> _t ≥_ 2 _._ 

_2._ **_All-Time Polynomial Duality Gap Lower Bound:_** _There exist explicit constants κd >_ 0 _(with κ_<sup>_d_</sup> _d_<sup>+1</sup> _∈_ Q _>_ 0 _) and T_ 0( _d_ ) _∈_ Z _≥_ 1 _such that for every integer round T ≥ T_ 0( _d_ ) _,_ 



<!-- Start of picture text -->
1<br>Gap Ad (¯ xT ,  ¯ yT  )  ≥ κd T − d +1 (︂ equivalently, (︁Gap Ad (¯ xT ,  ¯ yT  ))︁ d +1 T ≥ κdd +1)︂ .<br><!-- End of picture text -->

_Consequently, with δ_ := 2<sup><u>1</u></sup><sup>_>_0</sup><sup>_,thegamesizesatisfiesNd_=Θ(</sup><sup>_d_1</sup><sup>_/δ_)</sup><sup>_andtheconvergence_</sup> _exponent αd_ := _d_ +11<sup>_satisfies_</sup> 



<!-- Start of picture text -->
1 1 3<br>2 √ 2 N d − 1 / 2 ≤ αd = d  + 1 ≤ √ 2 N d − 1 / 2 , so αd = Θ( Nd −δ ) .<br><!-- End of picture text -->

**Concurrent and independent work.** In concurrent and independent work, Abernethy, Lazarsfeld, and Wibisono [2] also answer the question above with _δ_ =<sup><u>1</u></sup> 2<sup>.Foreveryinteger</sup><sup>_k≥_2,they</sup> construct a skew-symmetric game with ( _k_ + 1)<sup>2</sup> _−_ 5 strategies per player in which, after both players play a prescribed common first action, every best response is unique and the duality gap is Θ( _T_<sup>_−_1</sup><sup>_/k_</sup> ). Like ours, their construction starts from Rock-Paper-Scissors and builds each level from a single copy of the previous one, adding 2 _k_ + 3 strategies when passing from rate _T_<sup>_−_1</sup><sup>_/k_</sup> to rate _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_k_+1)</sup> . For the rate _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_d_+1)</sup> (that is, _k_ = _d_ + 1), their games have ( _d_ + 2)<sup>2</sup> _−_ 5 = _d_<sup>2</sup> + 4 _d −_ 1 strategies per player, fewer than the _nd_ = 2 _d_<sup>2</sup> +7 _d −_ 5 of Theorem 1 for every _d ≥_ 2 (the two counts agree at _d_ = 1), and their bound on the gap is tight up to constant factors, whereas Theorem 1 gives a lower bound. They also give a 7 _×_ 7 game with gap Θ( _T_<sup>_−_1</sup><sup>_/_3</sup> ); using its six non-setup actions as the starting game of their recursion gives ( _k_ + 1)<sup>2</sup> _−_ 9 strategies per player for _k ≥_ 3. 

3 

## **2 Preliminaries and the Base Rock-Paper-Scissors Game** 

### **2.1 Skew-Symmetric Fictitious Play and the Single-Action Bootstrap** 

For _k ≥_ 1, write [ _k_ ] := _{_ 1 _, . . . , k}_ , let _e_ 1 _, . . . , ek ∈_ Q<sup>_k_</sup> be the standard unit basis, let **1** _k ∈_ Q<sup>_k_</sup> be the all-ones vector, let 0 _p×q ∈_ Q<sup>_p×q_</sup> be the zero matrix, let **1** [ _P_ ] _∈{_ 0 _,_ 1 _}_ denote the indicator of _P_ , and let ∆ _k_ := _{z ∈_ Q<sup>_k_</sup> _≥_ 0<sup>:</sup><sup>**1**</sup> _k_<sup>_⊤z_= 1</sup><sup>_}_.Write</sup><sup>_Bi,_:and</sup><sup>_B_:</sup><sup>_,j_forrow</sup><sup>_i_andcolumn</sup><sup>_j_ofamatrix</sup><sup>_B_(for</sup> core utility basis matrices _U_ whose rows are indexed by [ _n_ ], we write _U_ 0 _,_ : := _e_ 1<sup>_⊤U_for the Strategy-1</sup> row), and use the entrywise norms _∥v∥_ 1 :=<sup>∑︁</sup> _i_<sup>_|vi|_,</sup><sup>_∥v∥∞_:= max</sup><sup>_i |vi|_,</sup><sup>_∥B∥_max:= max</sup><sup>_i,j |Bi,j|_,and</sup> _∥B∥_ 1 :=<sup>∑︁</sup> _i,j_<sup>_|Bi,j|_.</sup> 

**Definition 1** (Two-Player Simultaneous FP) **.** Given a payoff matrix _A ∈_ Q<sup>_n×m_</sup> , simultaneous discrete-time Fictitious Play initializes ( _X_ 0 _, Y_ 0) := (0 _,_ 0) _∈_ Q<sup>_n_</sup> _×_ Q<sup>_m_</sup> and, for each round _t ≥_ 1, selects 



<!-- Start of picture text -->
it := min argmax( AYt− 1) i, jt := min argmin( A ⊤ Xt− 1) j,<br>i∈ [ n ] j∈ [ m ]<br><!-- End of picture text -->

and updates _Xt_ := _Xt−_ 1 + _eit_ , _Yt_ := _Yt−_ 1 + _ejt_ . For _T ≥_ 1, the empirical strategies _x_ ¯ _T_ := _T_<sup><u>1</u></sup><sup>_XT∈_∆</sup><sup>_n_</sup> and _y_ ¯ _T_ := _T_<sup><u>1</u></sup><sup>_YT∈_∆</sup><sup>_m_haveempiricaldualitygap</sup> 



<!-- Start of picture text -->
Gap A (¯ xT ,  ¯ yT  ) := max max .<br>i∈ [ n ] ( Ay ¯ T  ) i − j min ∈ [ m ] ( A⊤x ¯ T  ) j = T 1 (︂ i∈ [ n ] ( AYT  ) i − j min ∈ [ m ] ( A⊤XT  ) j )︂<br><!-- End of picture text -->

Following Wang [10], we construct our lower-bound instances as _skew-symmetric_ games ( _M_<sup>_⊤_</sup> = _−M_ ). In a skew-symmetric game, both players face identical optimization problems at every round: since _−_ ( _M_<sup>_⊤_</sup> _X_ ) _j_ = ( _MX_ ) _j_ , minimizing ( _M_<sup>_⊤_</sup> _X_ ) _j_ is equivalent to maximizing ( _MX_ ) _j_ . Under identical tie-breaking, both players therefore choose the same action _it_ = _jt_ at every round, so their cumulative counts coincide ( _Xt_ = _Yt_ ) and simultaneous FP reduces to a single-player dynamic that tracks the cumulative utility vector _Ut_<sup>_◦_=</sup><sup>_U_0+</sup><sup>_MX_</sup> _t_<sup>_◦_.</sup> **Definition 2** (Skew-Symmetric Single-Player FP) **.** Given a skew-symmetric matrix _M ∈_ Q<sup>_n×n_</sup> ( _M_<sup>_⊤_</sup> = _−M_ ) and an initial utility vector _U_ 0 _∈_ Q<sup>_n_</sup> , single-player FP ( _i_<sup>_◦_</sup> _t_<sup>_, X_</sup> _t_<sup>_◦, U_</sup> _t_<sup>_◦_)</sup><sup>_t≥_0initializes</sup> _X_ 0<sup>_◦_:= 0</sup><sup>_∈_Q</sup><sup>_n_,</sup><sup>_U_</sup> 0<sup>_◦_:=</sup><sup>_U_0,andfor</sup><sup>_t ≥_1sets</sup> 



<!-- Start of picture text -->
i ◦ t := min argmax ( Ut ◦ − 1 ) i, Xt ◦ :=  X t ◦ − 1 +  ei◦ t , Ut ◦ :=  U 0 +  MX t ◦ =  U t ◦ − 1 +  Mei◦ t .<br>i∈ [ n ]<br><!-- End of picture text -->

**Lemma 1** (Skew-Symmetric Single-Player Reduction) **.** _Let M ∈_ Q<sup>_n×n_</sup> _be skew-symmetric (M_<sup>_⊤_</sup> = _−M ). Under simultaneous FP on M initialized at_ ( _X_ 0 _, Y_ 0) = (0 _,_ 0) _, let_ ( _i_<sup>_◦_</sup> _t_<sup>_, X_</sup> _t_<sup>_◦, U_</sup> _t_<sup>_◦_)</sup><sup>_be single-player_</sup> _FP on M with U_ 0 = 0 _. For all t ≥_ 0 _, Xt_ = _Yt_ = _Xt_<sup>_◦,MYt_=</sup><sup>_−M⊤Xt_=</sup><sup>_U_</sup> _t_<sup>_◦,it_=</sup><sup>_jt_=</sup><sup>_i◦_</sup> _t_<sup>_(t≥_1</sup><sup>_),_</sup> _and_ Gap _M_ (¯ _xT ,_ ¯ _yT_ ) = _T_<sup><u>2</u>max</sup><sup>_i∈_[</sup><sup>_n_](</sup><sup>_U_</sup> _T_<sup>_◦_)</sup><sup>_iforT≥_1</sup><sup>_._</sup> _Proof._ We induct on _t ≥_ 0. At _t_ = 0, _X_ 0 = _Y_ 0 = _X_ 0<sup>_◦_=0and</sup><sup>_MY_0=</sup><sup>_−M⊤X_0=</sup><sup>_U_</sup> 0<sup>_◦_=0.</sup> If _Xt−_ 1 = _Yt−_ 1 = _Xt_<sup>_◦_</sup> _−_ 1<sup>,then</sup><sup>_MYt−_1=</sup><sup>_MX_</sup> _t_<sup>_◦_</sup> _−_ 1<sup>=</sup><sup>_U_</sup> _t_<sup>_◦_</sup> _−_ 1<sup>and</sup><sup>_M⊤Xt−_1=</sup><sup>_−MXt−_1=</sup><sup>_−U_</sup> _t_<sup>_◦_</sup> _−_ 1<sup>,so</sup> argmin _j∈_ [ _n_ ]( _M_<sup>_⊤_</sup> _Xt−_ 1) _j_ = argmax _j∈_ [ _n_ ]( _Ut_<sup>_◦_</sup> _−_ 1<sup>)</sup><sup>_j_,giving</sup><sup>_it_=</sup><sup>_jt_=</sup><sup>_i_</sup> _t_<sup>_◦_and</sup><sup>_Xt_=</sup><sup>_Yt_=</sup><sup>_X_</sup> _t_<sup>_◦_</sup> _−_ 1<sup>+</sup><sup>_ei◦_</sup> _t_<sup>=</sup><sup>_X_</sup> _t_<sup>_◦_.</sup> For _T ≥_ 1, min _j∈_ [ _n_ ]( _M_<sup>_⊤_</sup> _XT_ ) _j_ = _−_ max _i∈_ [ _n_ ]( _UT_<sup>_◦_)</sup><sup>_i_,soGap</sup> _M_<sup>(¯</sup><sup>_xT ,_¯</sup><sup>_yT_) =</sup> _T_<sup><u>2</u>max</sup><sup>_i∈_[</sup><sup>_n_](</sup><sup>_U_</sup> _T_<sup>_◦_)</sup><sup>_i_.</sup> 

Lemma 1 shows that Gap _M_ (¯ _xT ,_ ¯ _yT_ ) = _T_ <u>2</u><sup>max</sup><sup>_i∈_[</sup><sup>_n_](</sup><sup>_U_</sup> _T_<sup>_◦_)</sup><sup>_i_,soestablishingadualitygaplower</sup> bound of Ω( _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_d_+1)</sup> ) is equivalent to ensuring that the maximum cumulative utility max _i∈_ [ _n_ ]( _UT_<sup>_◦_)</sup><sup>_i_</sup> grows at the sublinear polynomial rate Θ( _T_<sup>_d/_(</sup><sup>_d_+1)</sup> ). A second key property of skew-symmetric FP is that, because the diagonal entries of _M_ vanish ( _Mk,k_ = 0), playing the current best response _it_<sup>_◦_</sup> 

4 

leaves its own utility ( _Ut_<sup>_◦_)</sup><sup>_i◦_</sup> _t_<sup>unchanged;consequently,themaximumutilitymax</sup><sup>_i∈_[</sup><sup>_n_](</sup><sup>_U_</sup> _t_<sup>_◦_)</sup><sup>_i_isnon-</sup> decreasing in _t_ and stays constant throughout any contiguous interval in which a single strategy is played. 

**Lemma 2** (Single-Player Utility Monotonicity) **.** _Let M ∈_ Q<sup>_n×n_</sup> _be skew-symmetric (M_<sup>_⊤_</sup> = _−M ). For every U_ 0 _∈_ Q<sup>_n_</sup> _and every round t ≥_ 1 _, we have Mk,k_ = 0 _for all k ∈_ [ _n_ ] _and_ 



<!-- Start of picture text -->
( Ut ◦ ) i◦ t = ( U t ◦ − 1 ) i◦ t = max t− 1 ) i ≤ max t ) i,<br>i∈ [ n ] ( U ◦ i∈ [ n ] ( U ◦<br><!-- End of picture text -->

_with equality_ max _i∈_ [ _n_ ]( _Ut_<sup>_◦_)</sup><sup>_i_=max</sup> _i∈_ [ _n_ ]<sup>(</sup><sup>_U_</sup> _t_<sup>_◦_</sup> _−_ 1<sup>)</sup><sup>_iwheneveri◦_</sup> _t_ +1<sup>=</sup><sup>_i◦_</sup> _t_<sup>_.Consequently,_max</sup> _i∈_ [ _n_ ]<sup>(</sup><sup>_U_</sup> _t_<sup>_◦_</sup> 1<sup>)</sup><sup>_i≤_</sup> max _i∈_ [ _n_ ]( _Ut_<sup>_◦_</sup> 2<sup>)</sup><sup>_iforall_0</sup><sup>_≤t_1</sup><sup>_≤t_2</sup><sup>_._</sup> = _Proof._ Skew-symmetry _Mk,k_ = _−Mk,k_ implies _Mk,k_ = 0, so ( _Ut_<sup>_◦_)</sup><sup>_i◦_</sup> _t_ = ( _Ut_<sup>_◦_</sup> _−_ 1<sup>)</sup><sup>_i◦_</sup> _t_<sup>+</sup><sup>_Mi◦_</sup> _t_<sup>_,i◦_</sup> _t_ max _i∈_ [ _n_ ]( _Ut_<sup>_◦_</sup> _−_ 1<sup>)</sup><sup>_i≤_max</sup> _i∈_ [ _n_ ]<sup>(</sup><sup>_U_</sup> _t_<sup>_◦_)</sup><sup>_i_.</sup> If _i_<sup>_◦_</sup> _t_ +1<sup>=</sup><sup>_i◦_</sup> _t_<sup>,thenmax</sup> _i∈_ [ _n_ ]<sup>(</sup><sup>_U_</sup> _t_<sup>_◦_)</sup><sup>_i_=(</sup><sup>_U_</sup> _t_<sup>_◦_)</sup><sup>_i◦_</sup> _t_ +1<sup>=(</sup><sup>_U_</sup> _t_<sup>_◦_)</sup><sup>_i◦_</sup> _t_ = max _i∈_ [ _n_ ]( _Ut_<sup>_◦_</sup> _−_ 1<sup>)</sup><sup>_i_.</sup> 

When designing a periodic trajectory on a core game _M ∈_ Q<sup>_n×n_</sup> , it is convenient to initialize single-player FP at a non-zero starting utility vector _U_ 0 _∈_ Q<sup>_n_</sup> and to break ties lexicographically on the rational lattice _D_ <u>1</u><sup>Z</sup><sup>_n_(where</sup><sup>_DM∈_Z</sup><sup>_n×n_and</sup><sup>_DU_0</sup><sup>_∈_Z</sup><sup>_n_).</sup> Both caveats are removed simultaneously by bordering _M_ with a single _bootstrap strategy_ (Strategy 1) that is played only at round _t_ = 1 [10]. At round _t_ = 1, playing Strategy 1 initializes the _n_ core strategies (indexed as 2 _, . . . , n_ + 1 in the bordered matrix) to _U_<sup>ˆ</sup> 0 = _U_ 0 + Γ **1** _n_ + _δ_ pert _v_ pert, where Γ **1** _n_ lifts all core utilities above 1 so Strategy 1 is never played again, and _δ_ pert _v_ pert = 4 _Dn_ <u>1</u><sup>(</sup><sup>_n, n −_1</sup><sup>_, . . . ,_1)</sup><sup>_⊤_issmallerthan</sup> the lattice spacing _D_<sup><u>1</u>, turning every lexicographic tie in</sup><sup>_M_into a strict inequality without reversing</sup> any strict inequality. 

**Definition 3** (Augmented Bootstrap Game ( _M_ aug _, A_ )) **.** Given _n ≥_ 1, a skew-symmetric matrix _M ∈_ Q<sup>_n×n_</sup> ( _M_<sup>_⊤_</sup> = _−M_ ), an initial utility vector _U_ 0 _∈_ Q<sup>_n_</sup> , and a common denominator _D ∈_ Z _≥_ 1 satisfying _DM ∈_ Z<sup>_n×n_</sup> and _DU_ 0 _∈_ Z<sup>_n_</sup> , define 



<!-- Start of picture text -->
1<br>Γ := 2 + max (︁0 , − ( U 0) i , δ pert := v pert := ( n, n − 1 , . . . ,  1) ⊤ ∈ Z n ,<br>⌊︂ i∈ [ n ] max )︁ ⌋︂ 4 Dn ,<br>U ˆ0 :=  U 0 + Γ 1 n  +  δ pert v pert ≥ 1 n, M aug := −U ˆ 0 ⊤ , A  := 1 M aug ,<br>(︃ U ˆ00 M )︃ ∥M aug ∥ max<br><!-- End of picture text -->

with _A ∈_ [ _−_ 1 _,_ 1]<sup>(</sup><sup>_n_+1)</sup><sup>_×_(</sup><sup>_n_+1)</sup> indexed by [ _n_ + 1] = _{_ 1 _, . . . , n_ + 1 _}_ (bootstrap strategy 1 and core strategies 1 + _i_ for _i ∈_ [ _n_ ]). 

The following lemma shows that at every round _t ≥_ 2 both players of simultaneous FP on _A_ have a unique best response, so once round _t_ = 1 is fixed, the tie-breaking rule plays no further role. 

**Lemma 3** (Single-Action Bootstrap Trajectory and Strict Tie-Freeness) **.** _In the setting of Definition 3, let_ ( _i_<sup>_◦_</sup> _t_<sup>_, X_</sup> _t_<sup>_◦, U_</sup> _t_<sup>_◦_)</sup><sup>_t≥_0</sup><sup>_besingle-playerFPonMinitializedatU_0</sup><sup>_.UndersimultaneousFPonA_</sup> _initialized at_ ( _X_ 0 _, Y_ 0) = (0 _,_ 0) _, round t_ = 1 _plays i_ 1 = _j_ 1 = 1 _(X_ 1 = _Y_ 1 = _e_ 1 _), and for every round t ≥_ 2 _(t_ = _τ_ + 2 _with τ ≥_ 0 _),_ 



<!-- Start of picture text -->
argmax( AYτ +1) i = argmin( A ⊤ Xτ +1) j =  { 1 +  i ◦ τ +1 }, Xτ +1 =  Yτ +1 = ,<br>i∈ [ n +1] j∈ [ n +1] (︃ X 1 τ ◦ )<br>−U ˆ 0 ⊤X τ ◦ T − 1 ) i<br>M aug Xτ +1 =  M aug Yτ +1 = (︁ Uτ ◦ +Γ 1 n + δ pert v pert )︁ , Gap A (¯ xT ,  ¯ yT  )  ≥ 2 max T ∥M i∈ aug [ n ]( ∥ U max ◦ ( T ≥ 1) .<br><!-- End of picture text -->

5 

_Proof._ For each _i ∈_ [ _n_ ], _−_ ( _U_ 0) _i <_ Γ _−_ 1 and _δ_ pert( _v_ pert) _i_ = _<u>n</u>_ 4+1 _Dn−i >_ 0, so _U_<sup>ˆ</sup> 0 _>_ **1** _n >_ 0 and _∥M_ aug _∥_ max _≥_ 1. By Lemma 1, _Xs_ = _Ys_ and argmax _i∈_ [ _n_ +1]( _AYs−_ 1) _i_ = argmin _j∈_ [ _n_ +1]( _A_<sup>_⊤_</sup> _Xs−_ 1) _j_ = argmax _i∈_ [ _n_ +1]( _M_ aug _Xs−_ 1) _i_ for all _s ≥_ 1. At _t_ = 1, _M_ aug _X_ 0 = 0 selects _i_ 1 = _j_ 1 = 1, giving _X_ 1 = _Y_ 1 = _e_ 1 = (︁ _X_ 10<sup>_◦_</sup> )︁. Inductively, for _τ ≥_ 0 with _Xτ_ +1 = _Yτ_ +1 = (︁ _X_ 1 _τ_<sup>_◦_</sup> )︁, we have ( _M_ aug _Yτ_ +1)1 = _−U_<sup>ˆ</sup> 0<sup>_⊤X_</sup> _τ_<sup>_◦≤−τ≤_0 and (</sup><sup>_M_aug</sup><sup>_Yτ_+1)1+</sup><sup>_i_= (</sup><sup>_U_</sup> _τ_<sup>_◦_)</sup><sup>_i_+Γ+</sup><sup>_δ_pert(</sup><sup>_v_pert)</sup><sup>_i_for</sup><sup>_i ∈_[</sup><sup>_n_] (recall from Definition 2</sup> that _MXτ_<sup>_◦_=</sup><sup>_U_</sup> _τ_<sup>_◦−U_0).ByLemma2,max</sup> _i∈_ [ _n_ ]<sup>(</sup><sup>_M_aug</sup><sup>_Yτ_+1)1+</sup><sup>_i>_max</sup> _i∈_ [ _n_ ]<sup>(</sup><sup>_U_0)</sup><sup>_i_+ Γ</sup><sup>_>_1</sup><sup>_>_0</sup><sup>_≥_</sup> ( _M_ aug _Yτ_ +1)1, so strategy 1 is strictly suboptimal. For _p_ := _i_<sup>_◦_</sup> _τ_ +1<sup>= min argmax</sup> _i∈_ [ _n_ ]<sup>(</sup><sup>_U_</sup> _τ_<sup>_◦_)</sup><sup>_i_andany</sup><sup>_i ∈_[</sup><sup>_n_]</sup><sup>_\ {p}_,</sup> 



<!-- Start of picture text -->
( M aug Yτ +1)1+ p − ( M aug Yτ +1)1+ i = (︁( Uτ ◦ ) p − ( U τ ◦ ) i )︁ + i 4  − Dn p >  0 ,<br><!-- End of picture text -->

since if ( _Uτ_<sup>_◦_)</sup><sup>_i_=(</sup><sup>_U_</sup> _τ_<sup>_◦_)</sup><sup>_p_then</sup><sup>_p<i_bylexicographicminimalityof</sup><sup>_p_,whileif(</sup><sup>_U_</sup> _τ_<sup>_◦_)</sup><sup>_i<_(</sup><sup>_U_</sup> _τ_<sup>_◦_)</sup><sup>_p_then</sup> _DUτ_<sup>_◦_=</sup><sup>_DU_0+(</sup><sup>_DM_)</sup><sup>_X_</sup> _τ_<sup>_◦∈_Z</sup><sup>_n_implies (</sup><sup>_U_</sup> _τ_<sup>_◦_)</sup><sup>_p−_(</sup><sup>_U_</sup> _τ_<sup>_◦_)</sup><sup>_i≥_</sup> _D_<sup><u>1</u></sup><sup>_>_</sup> 4<sup>_<u>n</u>_</sup> _Dn_<sup>_−_</sup><sup><u>1</u></sup><sup>_≥_</sup><sup>_<u>|</u>_</sup> 4<sup>_i_</sup> _Dn_<sup>_−p|_.Thus 1+</sup><sup>_i_</sup> _τ_<sup>_◦_</sup> +1<sup>is the strictly</sup> unique maximizer at round _t_ = _τ_ +2. Finally, since ( _M_ aug _XT_ )1+ _i >_ ( _UT_<sup>_◦_</sup> _−_ 1<sup>)</sup><sup>_i_, Lemma 1 at</sup><sup>_τ_=</sup><sup>_T −_1</sup> gives Gap _A_ (¯ _xT ,_ ¯ _yT_ ) = _T ∥M_ aug2 _∥_ max<sup>max</sup><sup>_i∈_[</sup><sup>_n_+1](</sup><sup>_M_aug</sup><sup>_XT_)</sup><sup>_i≥_</sup> _T ∥M_ aug2 _∥_ max<sup>max</sup><sup>_i∈_[</sup><sup>_n_](</sup><sup>_U_</sup> _T_<sup>_◦_</sup> _−_ 1<sup>)</sup><sup>_i_.</sup> 

### **2.2 Warm-Up: The Base Rock-Paper-Scissors Game (** _d_ = 1 **) and Binomial Basis** 

Our recursive construction builds upon the periodic outward-spiraling trajectory of single-player FP on the 3 _×_ 3 Rock-Paper-Scissors (RPS) game under lexicographic tie-breaking, which Wang [10, Section 3, Fact 2] established for the unscaled matrix _A_ rps displayed below. At the base level _d_ = 1 ( _n_<sup>_◦_</sup> 1<sup>= 3),considerthescaledRPSmatrix</sup> 



<!-- Start of picture text -->
M 1 := 2 1 A rps := 1 2 ⎛ 01 − 01 − 11⎞<br>− 1 1 0<br>⎝ ⎠ .<br><!-- End of picture text -->

Replacing _A_ rps by _M_ 1 halves every utility vector and does not change which strategy is played at any round, so the trajectory below is [10, Fact 2] with all utilities halved (Wang’s _U_ 9 _k_ 2 = (2 _k, −_ 4 _k,_ 2 _k_ )<sup>_⊤_</sup> becomes ( _k, −_ 2 _k, k_ )<sup>_⊤_</sup> ). Starting from _X_ 0<sup>_◦_=</sup><sup>_U_</sup> 0<sup>_◦_= 0, an initial 9-step cycle (</sup><sup>_k_= 0, playing Strategies</sup> 1 _,_ 2 _,_ 3 for 1 _,_ 3 _,_ 5 steps) reaches _U_ 9<sup>_◦_= (1</sup><sup>_, −_2</sup><sup>_,_1)</sup><sup>_⊤_.More generally, at round 9</sup><sup>_k_2(</sup><sup>_k≥_1), single-player</sup> FP on _M_ 1 is at the utility vector _U_ 9<sup>_◦_</sup> _k_<sup>2=(</sup><sup>_k,−_2</sup><sup>_k,k_)</sup><sup>_⊤_,andbylexicographictie-breakingbetween</sup> Strategies 1 and 3, FP plays Strategies 1 _→_ 2 _→_ 3 for exact integer durations 6 _k_ +1 _,_ 6 _k_ +3 _,_ 6 _k_ +5: 



<!-- Start of picture text -->
1 , . . . ,  1 −→ 2 , . . . ,  2 −→ 3 , . . . ,  3 .<br>⏞ ⏟⏟ ⏞ ⏞ ⏟⏟ ⏞ ⏞ ⏟⏟ ⏞<br>6 k +1 steps 6 k +3 steps 6 k +5 steps<br><!-- End of picture text -->

Indeed, while Strategy 1 plays (adding column 2<sup><u>1</u>(0</sup><sup>_,_1</sup><sup>_, −_1)</sup><sup>_⊤_ateachstep),itsownutilityremains</sup> fixed at _k_ , Strategy 3’s utility decreases by<sup><u>1</u></sup> 2<sup>perstep,andStrategy2’sutilityincreasesfrom</sup> _−_ 2 _k_ by + 2<sup><u>1</u>perstep,overtakingStrategy1atutility</sup><sup>_k_+</sup><sup><u>1</u></sup> 2<sup>after6</sup><sup>_k_+ 1steps(reaching</sup><sup>_U◦_=</sup> ( _k, k_ +<sup><u>1</u></sup> 2<sup>_,−_2</sup><sup>_k −_</sup><sup><u>1</u></sup> 2<sup>)</sup><sup>_⊤_).Strategy2thenplaysfor6</sup><sup>_k_+ 3stepsuntilStrategy3risesfrom</sup><sup>_−_2</sup><sup>_k −_</sup><sup><u>1</u></sup> 2 to _k_ + 1 (reaching _U_<sup>_◦_</sup> = ( _−_ 2 _k −_<sup><u>3</u></sup> 2<sup>_,k_+</sup><sup><u>1</u></sup> 2<sup>_,k_+ 1)</sup><sup>_⊤_),andfinallyStrategy3playsfor6</sup><sup>_k_+ 5steps</sup> until Strategy 1 rises from _−_ 2 _k −_<sup><u>3</u></sup> 2<sup>to</sup><sup>_k_+ 1,completingcycle</sup><sup>_k_at</sup> 

_U_ 9(<sup>_◦_</sup> _k_ +1)<sup>2=</sup> (︁ _k_ +1 _, −_ 2( _k_ +1) _, k_ +1)︁ _⊤_ after ∆ _tk_ = (6 _k_ +1)+(6 _k_ +3)+(6 _k_ +5) = 18 _k_ +9 steps. 

Summing ∆ _tk_ = 18 _k_ + 9 = 9( _k_ + 1)<sup>2</sup> _−_ 9 _k_<sup>2</sup> over cycles _k_ = 0 _, . . . , K −_ 1 shows that cycle _K_ starts at _U_ 9<sup>_◦_</sup> _K_<sup>2=(</sup><sup>_K, −_2</sup><sup>_K, K_)</sup><sup>_⊤_atround9</sup><sup>_K_2=Θ(</sup><sup>_K_2)withmaximumutility</sup><sup>_K_=Θ(</sup><sup>_T_1</sup><sup>_/_2),giving</sup> 

6 

Gap(¯ _xT ,_ ¯ _yT_ ) = Θ(︁max _i∈_ [3]( _UT_<sup>_◦_)</sup><sup>_i/T_</sup> )︁ = Θ( _T_<sup>_−_1</sup><sup>_/_2</sup> ). (In Subsection 5.1, to ensure Strategy 1 is already the strictly unique maximizer at the start of macro-cycle _K ≥_ 1, we index the start of macro-cycle _K_ two steps into Phase 1 at _t_ start( _K_ ) = 9 _K_<sup>2</sup> +2, where _U_<sup>(1)</sup> ( _K_ ) := _U_ 9<sup>_◦_</sup> _K_<sup>2</sup> +2<sup>= (</sup><sup>_K,−_2</sup><sup>_K_+1</sup><sup>_,K−_1)</sup><sup>_⊤_;</sup> see Lemmas 17 and 18.) 

Two structural properties of this _d_ = 1 trajectory generalize to every level _ℓ ≥_ 1: 

1. **Polynomial Trajectory Parameterization in the Descending Binomial Basis:** At level _d_ = 1, the utility vector _U_<sup>(1)</sup> ( _k_ ) at the start of cycle _k_ is a degree-1 polynomial in _k_ , the per-cycle step counts are degree-1 polynomials in _k_ , and the cumulative action counts are degree-2 polynomials in _k_ . More generally, at level _ℓ_ , the macro-cycle utilities and step counts are degree- _ℓ_ polynomials in _k_ and the cumulative action counts are degree-( _ℓ_ + 1) polynomials in _k_ . Instead of the monomial basis ( _k_<sup>_ℓ_</sup> _, . . . , k,_ 1)<sup>_⊤_</sup> (which Wang [10, Section 2] introduces for the quadratic case _ℓ_ = 2, and in which discrete summation produces fractional coefficients, for example<sup>∑︁</sup><sup>_K_</sup> _j_ =0<sup>_−_1</sup><sup>_j_2=</sup><sup><u>1</u></sup> 3<sup>_K_3</sup><sup>_−_</sup> 2<sup><u>1</u></sup><sup>_K_2 +</sup><sup><u>1</u></sup> 6<sup>_K_),werepresentallpolynomialsinthe</sup> _−_ = 

_descending binomial basis⃗k∗,ℓ_ defined below. Because (︁ _k_ + _ℓ−ℓ−r r_ )︁ (︁ _k−ℓ_ 1+ _−rℓ−r_ )︁ (︁ _k_ + _ℓ−ℓ−_ ( _r_ (+1) _r_ +1))︁ (for 0 _≤ r < ℓ_ ) by Pascal’s identity, unit shifts _k ↦→ k ±_ 1 and indefinite sums<sup>∑︁</sup><sup>_K_</sup> _k_ =<sup>_−_</sup> _K_<sup>1</sup> 0 _⃗_<sup>_k∗,ℓ_(for</sup> integers _K ≥ K_ 0 _≥_ 0) are represented by exact _integer_ matrices. 

2. **Shift-Invariant Subgame Replay:** Adding a scalar multiple ∆ **1** _n_ (∆ _∈_ Q) to a utility vector _U ∈_ Q<sup>_n_</sup> shifts all _n_ coordinates equally and therefore does not change argmax _i∈_ [ _n_ ] _Ui_ . Consequently, if a level-( _ℓ−_ 1) game _Mℓ−_ 1 _∈_ Q<sup>_n×n_</sup> has macro-cycle utility states _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _k_ ), and single-player FP on _Mℓ−_ 1 is initialized at the uniformly shifted state ∆ **1** _n_ + _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ init) (for a starting cycle index _K_ init and integer offset _B_ 0 with _k_ + _B_ 0 _> K_ init), then FP replays the exact trajectory of _Mℓ−_ 1 from cycle _K_ init through cycle _k_ + _B_ 0 _−_ 1, taking<sup>∑︁</sup><sup>_k_</sup> _r_ =<sup>+</sup> _K_<sup>_B_0</sup> init<sup>_−_1Θ(</sup><sup>_rℓ−_1) = Θ(</sup><sup>_kℓ_)</sup> steps and advancing the utility vector to ∆ **1** _n_ + _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _k_ + _B_ 0). For RPS, Wang [10, Section 3] calls a matrix _Q ∈_ Q<sup>3</sup><sup>_×_3</sup> _admissible_ if, for every integer _k ≥_ 1, the play-count vector of FP at round **1**<sup>_⊤_</sup> 3<sup>_Q_(</sup><sup>_k_2</sup><sup>_, k,_1)</sup><sup>_⊤_equals</sup><sup>_Q_(</sup><sup>_k_2</sup><sup>_, k,_1)</sup><sup>_⊤_(the polynomial parameterization of item 1), and</sup> observes that FP initialized at the utility vector reached at round **1**<sup>_⊤_</sup> 3<sup>_Q_(</sup><sup>_k_2</sup><sup>_, k,_1)</sup><sup>_⊤_replaysthe</sup> RPS trajectory from that round on; the uniform shift ∆ **1** _n_ appears in [10, Section 4.1]. 

**Definition 4** (Descending Binomial Basis and Unit Shift Matrices) **.** Fix an integer _ℓ ≥_ 0. All vectors and matrices in this definition are indexed from 0 (unlike strategy coordinates, which are indexed by [ _n_ ]): their entries, rows, and columns are numbered 0 _,_ 1 _, . . . , ℓ_ . In particular, _e_ ˜0 _, . . . ,_ ˜ _eℓ_ denote the standard unit vectors of Q<sup>_ℓ_+1</sup> in this indexing, so _e_ ˜ _i_ has a 1 in position _i_ and 0 elsewhere. _The binomial basis._ For each row index _r ∈{_ 0 _,_ 1 _, . . . , ℓ}_ and each _k ∈_ Z, let 



<!-- Start of picture text -->
ℓ−r<br>1<br>b ( r ℓ )( k ) := (︃ k  + ℓ − ℓ −r r )︃ = ( ℓ − r )! ∏︂( k  +  j ) .<br>j =1<br><!-- End of picture text -->

Here the binomial coefficient means the product on the right, so _b_<sup>(</sup> _r_<sup>_ℓ_)(</sup><sup>_k_)isdefinedforeveryinteger</sup> _k_ , including negative ones. Each _br_<sup>(</sup><sup>_ℓ_)</sup> is an integer-valued polynomial in _k_ of degree _ℓ − r_ , and the last one is the empty product _b_<sup>(</sup> _ℓ_<sup>_ℓ_)(</sup><sup>_k_)</sup><sup>_≡_1.Listingthesevaluesfromthehighestdegreedowntothe</sup> lowest (hence “descending”) gives the column vector 



<!-- Start of picture text -->
k∗,ℓ := (︁ b ( 0 ℓ )( k ) , b 1 ( ℓ )( k ) , . . . , b ( ℓ ℓ )( k ) )︁ ⊤ ∈ Z ℓ +1 .<br>For example, ⃗k∗, 2 = (︁ ( k +1)(2 k +2) , k  + 1 , 1)︁ ⊤ .<br><!-- End of picture text -->

7 

_The shift matrices._ Let _Jℓ_ +1 _∈{_ 0 _,_ 1 _}_<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> be the matrix with ones on the superdiagonal and zeros elsewhere, i.e., ( _Jℓ_ +1) _r,c_ := **1** [ _c_ = _r_ + 1] for 0 _≤ r, c ≤ ℓ_ . We use it to build two upper-triangular matrices: 

-  the _backward unit shift C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>:=</sup><sup>_Iℓ_+1</sup><sup>_−Jℓ_+1,with ones on the diagonal,</sup><sup>_−_1 on the superdiag-</sup> onal, and zeros elsewhere; 

-  the _forward unit shift Cb_<sup>(</sup><sup>_ℓ_)</sup> :=<sup>∑︁</sup><sup>_ℓ_</sup> _j_ =0<sup>_J_</sup> _ℓ_<sup>_j_</sup> +1<sup>,withonesonandabovethediagonalandzeros</sup> below it, i.e., ( _Cb_<sup>(</sup><sup>_ℓ_))</sup><sup>_r,c_=</sup><sup>**1**[</sup><sup>_r≤c_].</sup> 

Since _J_<sup>_ℓ_+1</sup> _C_<sup>(</sup><sup>_ℓ_)</sup> _ℓ_ +1<sup>= 0, these two matrices are inverses of each other,</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup> (︁ _b_ )︁ _−_ 1 (hence the subscript inv). 

_Remark_ 1 _._ The names reflect how these matrices act on _⃗k∗,ℓ_ : for every _k ∈_ Z, 



<!-- Start of picture text -->
C ( ℓ ) −−−−−→ C ( ℓ ) −−−−−→<br>b k∗,ℓ = k  + 1 ∗,ℓ, inv ,b⃗ k∗,ℓ = k − 1 ∗,ℓ,<br><!-- End of picture text -->

which follow from Pascal’s rule (Lemma 7). 

## **3 High-Level Overview and Proof of Theorem 1** 

Fix an integer _d ≥_ 1. To prove Theorem 1, we must construct a skew-symmetric game _Ad ∈_ [ _−_ 1 _,_ 1]<sup>_nd×nd_</sup> with _nd_ = 2 _d_<sup>2</sup> + 7 _d −_ 5 strategies per player such that simultaneous Fictitious Play initialized at ( _X_ 0 _, Y_ 0) = (0 _,_ 0) is strictly tie-free after round 1 and has duality gap Gap _Ad_ (¯ _xT ,_ ¯ _yT_ ) = Ω( _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_d_+1)</sup> ). By the single-action bootstrap reduction (Definition 3 and Lemma 3), it suffices to construct a skew-symmetric _core game Md ∈_ Q<sup>_n_</sup> _d_<sup>_◦×n◦_</sup> _d_ with one fewer strategy, _n_<sup>_◦_</sup> _d_<sup>=</sup><sup>_nd −_1=2</sup><sup>_d_2 + 7</sup><sup>_d −_6,</sup> together with an initial utility vector _U_ 0<sup>(</sup><sup>_d_)</sup> _∈_ Q<sup>_n◦_</sup> _d_ , such that the maximum cumulative utility of single-player FP on _Md_ started from _U_ 0<sup>(</sup><sup>_d_)</sup> grows at least as fast as _t_<sup>_d/_(</sup><sup>_d_+1)</sup> : 



<!-- Start of picture text -->
d<br>max t ) i = Ω (︁ t d +1 )︁ .<br>i∈ [ n ◦ d ]( U ◦<br><!-- End of picture text -->

Indeed, given such a pair ( _Md, U_ 0<sup>(</sup><sup>_d_))andacommondenominator</sup><sup>_Dd∈_Z</sup><sup>_≥_1oftheirentries(which</sup> calibrates the tie-breaking perturbation), Definition 3 borders _Md_ with a single bootstrap strategy to produce _Ad_ . At round _t_ = 1, both players play the bootstrap strategy, which sets the utilities of the core strategies to _U_ 0<sup>(</sup><sup>_d_),uptoauniformliftΓ</sup><sup>**1**andatinytie-breakingperturbation</sup><sup>_δ_pert</sup><sup>_v_pert.</sup> From round _t_ = 2 on, simultaneous FP on _Ad_ tracks single-player FP on _Md_ without ties, and Lemma 3 gives Gap _Ad_ (¯ _xT ,_ ¯ _yT_ ) = Ω(︁max _i_ ( _UT_<sup>_◦_</sup> _−_ 1<sup>)</sup><sup>_i/T_</sup> )︁ = Ω( _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_d_+1)</sup> ). 

**The inductive sequence of core games** _M_ 1 _, M_ 2 _, . . . , Md_ **.** Since the gap is governed by max _i_ ( _UT_<sup>_◦_</sup> _−_ 1<sup>)</sup><sup>_i/T_, slow convergence means fast utility growth:we want the maximum utility to grow</sup> as close to linearly as possible. We obtain _Md_ as the last of a sequence of skew-symmetric core games _M_ 1 _, M_ 2 _, . . . , Md_ , built one level _ℓ_ = 1 _,_ 2 _, . . . , d_ at a time. At level _ℓ_ , the maximum utility grows like _t_<sup>_ℓ/_(</sup><sup>_ℓ_+1)</sup> , so the gap decays like _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_ℓ_+1)</sup> : 

>  **Base level (** _ℓ_ = 1 **):** The base game _M_ 1 _∈_ Q<sup>3</sup><sup>_×_3</sup> ( _n_<sup>_◦_</sup> 1<sup>=3)isthescaledRock-Paper-Scissors</sup> game of Subsection 2.2. Single-player FP on _M_ 1 spirals outward: for each _k ≥_ 1, cycle _k_ starts at round 9 _k_<sup>2</sup> , takes ∆ _tk_ = 18 _k_ + 9 = Θ( _k_ ) steps, and raises the maximum utility by exactly 1 = Θ( _k_<sup>0</sup> ). Hence cycle _K_ starts at round _tK_ = 9 _K_<sup>2</sup> with maximum utility _K_ =<sup>_~~√~~_</sup> _tK/_ 3, giving Gap = Θ( _T_<sup>_−_1</sup><sup>_/_2</sup> ). 

8 

-  **Inductive step (** _ℓ−_ 1 _→ ℓ_ **for** _ℓ_ = 2 _, . . . , d_ **):** Suppose we have built the level-( _ℓ−_ 1) core game _Mℓ−_ 1 _∈_ Q<sup>_n_</sup> _ℓ_<sup>_◦_</sup> _−_ 1<sup>_×n◦_</sup> _ℓ−_ 1, and its single-player FP trajectory runs through macro-cycles _k ≥ k_ 0( _ℓ−_ 1), where macro-cycle _k_ takes Θ( _k_<sup>_ℓ−_1</sup> ) steps and raises the maximum utility by Θ( _k_<sup>_ℓ−_2</sup> ). (So the maximum utility reaches Θ( _K_<sup>_ℓ−_1</sup> ) after Θ( _K_<sup>_ℓ_</sup> ) steps, and Gap = Θ( _T_<sup>_−_1</sup><sup>_/ℓ_</sup> ).) To build _Mℓ_ , we take a _single copy_ of _Mℓ−_ 1, whose _n_ := _n_<sup>_◦_</sup> _ℓ−_ 1<sup>strategieswecallthe</sup><sup>_innerstrategies_,andadd</sup> _mℓ_ := 4 _ℓ_ + 5 new _helper strategies_ , so that 



<!-- Start of picture text -->
ℓ<br>n ◦ ℓ =  n◦ ℓ− 1 + (4 ℓ + 5) = 3 + ∑︂(4 r  + 5) = 2 ℓ 2 + 7 ℓ − 6 .<br>r =2<br><!-- End of picture text -->

We choose the helper payoffs so that single-player FP on _Mℓ_ runs through **macro-cycles** _k ≥ k_ 0( _ℓ_ ), for a starting threshold _k_ 0( _ℓ_ ) _∈_ Z _≥_ 1, where macro-cycle _k_ takes ∆ _tk_ = Θ( _k_<sup>_ℓ_</sup> ) steps and raises the maximum utility by Θ( _k_<sup>_ℓ−_1</sup> ). 

Each macro-cycle consists of a _run_ followed by a _reset_ (Subsection 3.1). In the run, macrocycle _k_ replays the trajectory of _Mℓ−_ 1 from its beginning up to its macro-cycle _k_ + _O_ (1); this takes Θ( _k_<sup>_ℓ_</sup> ) steps and raises the maximum utility by Θ( _k_<sup>_ℓ−_1</sup> ). In the reset, the helpers return the inner utilities to their configuration at the start of the run, shifted up uniformly so that the utility just gained is kept; this takes another Θ( _k_<sup>_ℓ_</sup> ) steps. A uniform shift does not change which inner strategy is the best response, so the next macro-cycle again replays _Mℓ−_ 1 from its beginning, now on top of the banked utility. 

In short, _Mℓ_ restarts _Mℓ−_ 1 over and over, with longer and longer runs, and adds up the gains. Restarting pays off because _Mℓ−_ 1 gains utility fastest at the start of a run: its maximum utility grows like the concave function _t_<sup>(</sup><sup>_ℓ−_1)</sup><sup>_/ℓ_</sup> . Summing over _k_ 0( _ℓ_ ) _≤ k < K_ , macro-cycle _K_ starts at round 



<!-- Start of picture text -->
K− 1 K− 1<br>tK = ∑︂ ∆ tk = ∑︂ Θ( k ℓ ) = Θ( K ℓ +1 )<br>k = k 0( ℓ ) k = k 0( ℓ )<br><!-- End of picture text -->

with maximum utility<sup>∑︁</sup><sup>_K_</sup> _k_ =<sup>_−_</sup> _k_<sup>1</sup> 0( _ℓ_ )<sup>Θ(</sup><sup>_kℓ−_1) = Θ(</sup><sup>_Kℓ_) = Θ</sup> (︁ _t_<sup>_ℓ/_</sup> _K_<sup>(</sup><sup>_ℓ_+1)</sup> )︁, far more than the Θ(︁ _t_<sup>(</sup> _K_<sup>_ℓ−_1)</sup><sup>_/ℓ_</sup> )︁ that a single uninterrupted run of _Mℓ−_ 1 would reach in the same time. Passing from level _ℓ −_ 1 to level _ℓ_ therefore speeds up the utility growth from _t_<sup>(</sup><sup>_ℓ−_1)</sup><sup>_/ℓ_</sup> to _t_<sup>_ℓ/_(</sup><sup>_ℓ_+1)</sup> , closer to linear, which slows the convergence of the gap from Θ( _T_<sup>_−_1</sup><sup>_/ℓ_</sup> ) to Θ( _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_ℓ_+1)</sup> ). 

Subsection 3.1 explains how bordering _Mℓ−_ 1 with _mℓ_ = 4 _ℓ_ + 5 helpers produces this macrocycle trajectory. Subsection 3.2 states two milestone lemmas about _Md_ (Lemmas 4 and 5, proved in Sections 4–6) and derives Theorem 1 from them in a few lines. 

### **3.1 Intuition: How the Recursive Single-Copy Gadget Works** 

Fix a level _ℓ ≥_ 2. This subsection explains how the level- _ℓ_ core game _Mℓ_ is built from a single copy of the level-( _ℓ −_ 1) game _Mℓ−_ 1 and _mℓ_ = 4 _ℓ_ + 5 helper strategies. Subsection 3.1.1 describes the run-and-reset idea and the block structure of _Mℓ_ , Subsection 3.1.2 the two phases of a macro-cycle, Subsection 3.1.3 the equations that the helper payoffs must satisfy, and Subsection 3.1.4 how six blocks of helpers satisfy them. 

**Notation.** Two games appear at once: the game _Mℓ_ that we are building and the copy of _Mℓ−_ 1 inside it. On game quantities such as _Mℓ_ , _B_<sup>(</sup><sup>_ℓ_)</sup> , _L_<sup>(</sup><sup>_ℓ_)</sup> , and _U_<sup>(</sup><sup>_ℓ−_1)</sup> , the subscript or superscript is the level. We write _n_ := _n_<sup>_◦_</sup> _ℓ−_ 1<sup>forthenumberofstrategiesof</sup><sup>_Mℓ−_1,whichbecomethe</sup><sup>_inner_strategies</sup> of _Mℓ_ . To keep the two games apart, _in this subsection k always indexes macro-cycles of Mℓ, and_ 

9 

|**Symbol**|**Meaning**|
|---|---|
|_Macro-cycle indices (labe_|_ls, not numbers of rounds)_|
|_k_|index of a macro-cycle of _Mℓ_|
|_K_|index of a macro-cycle of the inner game _Mℓ−_1|
|_k_0(_ℓ_)|index of the first macro-cycle of_Mℓ_(a fixed integer for each level<br>_ℓ_)|
|_K_init =_k_0(_ℓ−_1)<br>_B_0|index of the first macro-cycle of _Mℓ−_1<br>offset, fixed at the outset: macro-cycle _k_ of _Mℓ_runs _Mℓ−_1 up to<br>the start of its macro-cycle _k_+_B_0|
|_Numbers of rounds_||
|_τ_<br>_τA_(_k_)<br>∆_tk_|rounds since the start of the current macro-cycle of _Mℓ_<br>length of Phase A of macro-cycle _k_, **1**<sup>_⊤_</sup><br>_n _<sup>_q_(</sup><sup>_k_)</sup><br>length of macro-cycle _k_, _τA_(_k_) +**1**<sup>_⊤_</sup><br>_mℓ_<sup>_y_(</sup><sup>_k_)</sup>|
|_Utilities_||
|_U_ <sup>(</sup><sup>_ℓ−_1)</sup>(_K_)_∈_Q<sup>_n_</sup><br>|utility vector of FP on _Mℓ−_1 at the start of its macro-cycle _K_|
|_u_init =_U_ <sup>(</sup><sup>_ℓ−_1)</sup>(_K_init)<br>_U _<sup>_◦,_(</sup><sup>_ℓ−_1)</sup><br>_τ_<br>_u_(_τ_)_∈_Q<sup>_n_</sup>, _w_(_τ_)_∈_Q<sup>_mℓ_</sup>|starting utility vector of _Mℓ−_1<br>utility vector after _τ_ rounds of FP on _Mℓ−_1 started from _u_init<br>inner and helper utilities of _Mℓ_after _τ_ rounds of the current<br>macro-cycle|
|∆_ℓ_(_k_)<br>_δℓ_(_k_)<br>_u_end(_k_)<br>_E_(_k_)_∈_Q<sup>_mℓ_</sup>|baseline at the start of macro-cycle _k_: _u_(0) = ∆_ℓ_(_k_)**1**_n_+_u_init<br>∆_ℓ_(_k_+ 1)_−_∆_ℓ_(_k_): gain of the maximum utility in macro-cycle _k_<br>inner utilities at the end of Phase A, without the shift ∆_ℓ_(_k_)**1**_n_<br>thresholds at which the helpers take over during Phase B|
|_Play counts, payoffs, and_<br>_q_(_k_)_∈_Z<sup>_n_</sup><br>_≥_0<br>_y_(_k_)_∈_Z<sup>_mℓ_</sup><br>_≥_1<br>_B_<sup>(</sup><sup>_ℓ_)</sup>, _L_<sup>(</sup><sup>_ℓ_)</sup><br>_Qb_, _Y_ <sup>(</sup><sup>_ℓ_)</sup>|_coefficients_<br>number of times each inner strategy is played during Phase A<br>number of times each helper is played during Phase B<br>payoffs between inner strategies and helpers, and among helpers<br>coefficient matrices of _q_(_k_) and _y_(_k_) in the binomial basis_⃗k∗,ℓ_|



Table 2: Notation for a macro-cycle of the level- _ℓ_ game _Mℓ_ , used in Subsection 3.1. 

_K indexes macro-cycles of Mℓ−_ 1. These are indices, not numbers of rounds. Time is measured in rounds (steps) of single-player FP, and macro-cycles get longer as their index grows: macro-cycle _K_ of _Mℓ−_ 1 lasts Θ( _K_<sup>_ℓ−_1</sup> ) rounds, and macro-cycle _k_ of _Mℓ_ lasts Θ( _k_<sup>_ℓ_</sup> ) rounds. Recall that the macro-cycles of _Mℓ_ are numbered from _k_ 0( _ℓ_ ); in particular, the first macro-cycle of _Mℓ−_ 1 has index _K_ init := _k_ 0( _ℓ −_ 1). For _K ≥ K_ init, we write _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ ) _∈_ Q<sup>_n_</sup> for the utility vector of single-player FP on _Mℓ−_ 1 at the start of its macro-cycle _K_ , and _U_ 1<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ ) for its first coordinate, the utility of Strategy 1. Table 2 collects the notation introduced below. 

#### **3.1.1 Run and reset with a single copy** 

We want _Mℓ_ to grow its maximum utility faster than _Mℓ−_ 1, so that the gap decays as _T_<sup>_−_1</sup><sup>_/_(</sup><sup>_ℓ_+1)</sup> instead of _T_<sup>_−_1</sup><sup>_/ℓ_</sup> . By the induction hypothesis, at the start of each macro-cycle _K ≥ K_ init of _Mℓ−_ 1, Strategy 1 is the unique maximizer of _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ ), with utility _U_ 1<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ ) = Θ( _K_<sup>_ℓ−_1</sup> ). Running _Mℓ−_ 1 from the start of its macro-cycle _K_ init to the start of its macro-cycle _K_ , that is, through its macrocycles _K_ init _, . . . , K −_ 1, takes Θ( _K_<sup>_ℓ_</sup> ) rounds and moves its utility vector from _u_ init := _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ init) to _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ ), whose coordinates have spread apart by Θ( _K_<sup>_ℓ−_1</sup> ). 

As explained at the start of this section, macro-cycle _k_ of _Mℓ runs_ the inner copy of _Mℓ−_ 1 from 

10 

**Phase B: Sequential Cascade through** _mℓ_ = 4 _ℓ_ + 5 **Helper Strategies (** ∆ _X_ helper = _y_ ( _k_ ) _,_ **1**<sup>_⊤_</sup> _y_ ( _k_ ) = Θ( _k_<sup>_ℓ_</sup> ) **)** 

|**Phase A: Inner Run on** _Mℓ−_1<br>Run _Mℓ−_1 from _K_init to _k_+_B_0 (+2_e_1)<br>(∆_X_inner =_q_(_k_)_, τA_(_k_) = Θ(_k_<sup>_ℓ_</sup>))|handoff|Row 0<br>(1)|Block _A_1<br>(_ℓ_+ 1)|Block _B_<br>(_ℓ_)|Block _A_2<br>(_ℓ_+ 1)|Block _A_3<br>(_ℓ_+ 1)|Row last<br>(1)|
|---|---|---|---|---|---|---|---|



**In-Place Reset Complete:** _u_ (∆ _tk_ ) = ∆ _ℓ_ ( _k_ + 1) **1** _n_ + _u_ init, advance to macro-cycle _k_ + 1 

Figure 1: Architecture of a level- _ℓ_ macro-cycle _k_ in _Mℓ_ . Phase A runs the single embedded copy of _Mℓ−_ 1 from the start of its macro-cycle _K_ init to the start of its macro-cycle _k_ + _B_ 0 (plus 2 steps of Strategy 1) for _τA_ ( _k_ ) = Θ( _k_<sup>_ℓ_</sup> ) steps. Phase B sweeps sequentially through _mℓ_ = 4 _ℓ_ + 5 helpers partitioned into six blocks for **1**<sup>_⊤_</sup> _y_ ( _k_ ) = Θ( _k_<sup>_ℓ_</sup> ) steps, injecting _B_<sup>(</sup><sup>_ℓ_)</sup> _y_ ( _k_ ) to reset the inner utilities in place to ∆ _ℓ_ ( _k_ + 1) **1** _n_ + _u_ init. 

the start of its macro-cycle _K_ init to the start of its macro-cycle _K_ = _k_ + _B_ 0, for an integer offset _B_ 0 _≥_ 1 that we fix at the outset (Section 5 takes _B_ 0 := _K_ init + 20); this run takes Θ( _k_<sup>_ℓ_</sup> ) rounds. Macro-cycle _k_ then _resets_ the inner copy: the relative utilities of the _n_ inner strategies return from _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _k_ + _B_ 0) to _u_ init, while all _n_ of them are shifted up by a common amount so that the utility gained is kept. The next macro-cycle of _Mℓ_ then runs _Mℓ−_ 1 afresh, one macro-cycle further. 

The difficulty is the reset. For _d_ = 2 ( _ℓ_ = 2), Wang [10] avoided resetting a single RPS subgame in place: Wang’s game embeds three disjoint copies of _A_ rps in a 9 _×_ 9 block-circulant matrix and rotates active play from Copy 1 to Copy 2 to Copy 3, using off-diagonal payoffs during Copies 2 and 3 to cancel Copy 1’s utility drift. Tripling the subgame at every level _ℓ_ = 2 _, . . . , d_ , however, would multiply the number of strategies by 3 per level, giving _Nd_ = Ω(3<sup>_d_</sup> ). 

Instead, we reset a _single_ copy in place. We embed _Mℓ−_ 1 as the top-left _n × n_ block of _Mℓ_ and border it with _mℓ_ = 4 _ℓ_ + 5 helper strategies: 



<!-- Start of picture text -->
Mℓ− 1 B ( ℓ )<br>Mℓ = ∈ Q n ℓ ◦×n◦ ℓ , n ◦ ℓ =  n  +  mℓ =  n◦ ℓ− 1 + (4 ℓ + 5) . (1)<br>(︃ − ( B ( ℓ ) ) ⊤ L ( ℓ ) − ( L ( ℓ ) ) ⊤ )︃<br><!-- End of picture text -->

Here _B_<sup>(</sup><sup>_ℓ_)</sup> _∈_ Q<sup>_n×mℓ_</sup> couples the _n_ inner strategies to the _mℓ_ helpers, and _L_<sup>(</sup><sup>_ℓ_)</sup> _∈_ Q _≥_<sup>_m_</sup> 0<sup>_ℓ×mℓ_</sup> is strictly lower-triangular ( _L_<sup>(</sup> _q,r_<sup>_ℓ_)= 0 for</sup><sup>_q≤r_) with strictly positive subdiagonal entries</sup><sup>_L_(</sup> _j_<sup>_ℓ_</sup> +1<sup>)</sup> _,j_<sup>_>_0.We index</sup> the helpers by _j_ = 0 _,_ 1 _, . . . , mℓ −_ 1; helper _j_ is strategy _rj_ := _n_ + 1 + _j_ of _Mℓ_ . Reading off the columns of (1), one step of play changes the utilities as follows (the utility of the strategy being played never changes, since the diagonal of _Mℓ_ is zero): 

-  playing inner strategy _i_ adds column _i_ of _Mℓ−_ 1 to the inner utilities and _−_ ( _Bi,_<sup>(</sup><sup>_ℓ_</sup> :<sup>))</sup><sup>_⊤_to the helper</sup> utilities; 

-  playing helper _j_ adds _B_ :<sup>(</sup> _,j_<sup>_ℓ_)totheinnerutilities,raiseseachlaterhelper</sup><sup>_q> j_by</sup><sup>_L_(</sup> _q,j_<sup>_ℓ_)</sup><sup>_≥_0,and</sup> lowers each earlier helper _q < j_ by _L_<sup>(</sup> _j,q_<sup>_ℓ_)</sup><sup>_≥_0.</sup> 

#### **3.1.2 The two phases of a macro-cycle** 

Write the utility vector of _Mℓ_ after _τ_ steps of macro-cycle _k_ as (︁ _wu_ (( _ττ_ )) )︁, where _u_ ( _τ_ ) _∈_ Q<sup>_n_</sup> collects the inner utilities and _w_ ( _τ_ ) _∈_ Q<sup>_mℓ_</sup> the helper utilities. Each macro-cycle has two phases (Figure 1); Table 3 lists the target states at the phase boundaries. 

11 

|**Snapshot in Macro-Cycle** _k_|**Step** _τ_ **in Cycle** _k_|**Play Increment** ∆_X_<sup>_◦_</sup>(_τ_)|**Utility State** _U _<sup>_◦_</sup>(_τ_) =<br>(︁_u_(_τ_)<br>_w_(_τ_)<br>)|
|---|---|---|---|
|Start of Macro-Cycle _k_|_τ_ = 0|(︁0<br>0<br>)|(<br>∆_ℓ_(_k_)**1**_n_+_u_init<br>_E_(_k−_1)_−_(_L_<sup>(</sup><sup>_ℓ_)</sup>)<sup>_⊤_</sup>_y_(_k−_1)<br>)|
|End of Phase A (Handoff to Helper 0)|_τ_ =_τA_(_k_)|(︁_q_(_k_)<br>0<br>)︁|(︁∆_ℓ_(_k_)**1**_n_+_u_end(_k_)<br>_E_(_k_)_−L_<sup>(</sup><sup>_ℓ_)</sup>_y_(_k_)<br>)︁|
|End of Phase B (Start of Cycle _k_+ 1)|_τ_ = ∆_tk_|(︁_q_(_k_)<br>_y_(_k_)<br>)|(︁∆_ℓ_(_k_+1)**1**_n_+_u_init<br>_E_(_k_)_−_(_L_<sup>(</sup><sup>_ℓ_)</sup>)<sup>_⊤_</sup>_y_(_k_)<br>)|



Table 3: Target phased evolution of the inner utilities _u_ ( _τ_ ) _∈_ Q<sup>_n_</sup> , helper utilities _w_ ( _τ_ ) _∈_ Q<sup>_mℓ_</sup> , and cumulative play increment ∆ _X_<sup>_◦_</sup> ( _τ_ ) across macro-cycle _k_ of _Mℓ_ , where _q_ ( _k_ ) _∈_ Z<sup>_n_</sup> _≥_ 0<sup>isthePhase-A</sup> inner play vector, _y_ ( _k_ ) _∈_ Z<sup>_m_</sup> _≥_ 1<sup>_ℓ_isthePhase-Bhelperplayvector,∆</sup><sup>_tk_:=</sup><sup>_τA_(</sup><sup>_k_) +</sup><sup>**1**</sup> _m_<sup>_⊤_</sup> _ℓ_<sup>_y_(</sup><sup>_k_),and</sup> _E_ ( _k_ ) _∈_ Q<sup>_mℓ_</sup> is the helper threshold vector of (2). 

**Phase A: run the inner game (** _τA_ ( _k_ ) = Θ( _k_<sup>_ℓ_</sup> ) **steps).** Macro-cycle _k_ starts from the inner state _u_ (0) = ∆ _ℓ_ ( _k_ ) **1** _n_ + _u_ init: the starting state _u_ init of _Mℓ−_ 1, shifted up by a scalar baseline ∆ _ℓ_ ( _k_ ) = Θ( _k_<sup>_ℓ_</sup> ) that holds the utility banked in earlier macro-cycles. All helper utilities start strictly below the inner maximum _u_ 1(0) and stay below the inner maximum throughout Phase A (the delicate case, Helper 0, is discussed in Subsection 3.1.4). Let _Uτ_<sup>_◦,_(</sup><sup>_ℓ−_1)</sup> be the utility vector after _τ_ steps of single-player FP on _Mℓ−_ 1 started from _u_ init. During Phase A, FP on _Mℓ_ plays, at every step, the same inner strategy as FP on _Mℓ−_ 1, so that 



<!-- Start of picture text -->
u ( τ ) = ∆ ℓ ( k ) 1 n  +  Uτ ◦, ( ℓ− 1) .<br><!-- End of picture text -->

This holds at _τ_ = 0, and it carries over from step _τ_ to step _τ_ + 1 for three reasons: adding ∆ _ℓ_ ( _k_ ) to every inner utility changes neither the inner maximizer nor how ties are broken, since the inner strategies keep their indices 1 _, . . . , n_ (Subsection 2.2); no helper competes, since the helpers stay below the inner maximum; and playing inner strategy _i_ adds column _i_ of _Mℓ−_ 1 to _u_ , exactly as in _Mℓ−_ 1. In this sense, Phase A replays the trajectory of _Mℓ−_ 1, shifted up by ∆ _ℓ_ ( _k_ ), from the start of its macro-cycle _K_ init to the start of its macro-cycle _k_ + _B_ 0. It then plays Strategy 1 for 2 more steps, which keeps Strategy 1 the unique inner maximizer and holds the inner maximum fixed; this gives Helper 0 the margin it needs to take over exactly at the end of Phase A and not earlier. Let _q_ ( _k_ ) _∈_ Z<sup>_n_</sup> _≥_ 0<sup>counttheinnerplaysduringPhaseA.ThenPhaseAlasts</sup><sup>_τA_(</sup><sup>_k_)=</sup><sup>**1**</sup> _n_<sup>_⊤q_(</sup><sup>_k_)=Θ(</sup><sup>_kℓ_)</sup> steps and adds _Mℓ−_ 1 _q_ ( _k_ ) to the inner utilities: 



<!-- Start of picture text -->
u (︁ τA ( k ))︁ = ∆ ℓ ( k ) 1 n  +  u end( k ) , u end( k ) :=  u init +  Mℓ− 1 q ( k ) =  U ( ℓ− 1) ( k  +  B 0) + 2 Mℓ− 1 e 1 .<br><!-- End of picture text -->

**Phase B: reset through the helper cascade (1**<sup>_⊤_</sup> _y_ ( _k_ ) = Θ( _k_<sup>_ℓ_</sup> ) **steps).** At step _τ_ = _τA_ ( _k_ ), Helper 0 overtakes the inner maximum _u_ 1( _τA_ ( _k_ )) by a small margin _ϵ_ 0 _>_ 0. Play then passes through the helpers _j_ = 0 _,_ 1 _, . . . , mℓ −_ 1 in order, helper _j_ playing for a prescribed number _yj_ ( _k_ ) _≥_ 1 of steps. Write _y_ ( _k_ ) := (︁ _y_ 0( _k_ ) _, . . . , ymℓ−_ 1( _k_ ))︁ _⊤ ∈_ Z _m≥_ 1 _ℓ_<sup>,soPhaseBlasts</sup><sup>**1**</sup> _m_<sup>_⊤_</sup> _ℓ_<sup>_y_(</sup><sup>_k_)=Θ(</sup><sup>_kℓ_)steps.</sup> These plays add _B_<sup>(</sup><sup>_ℓ_)</sup> _y_ ( _k_ ) to the inner utilities, which cancels the Phase-A drift _Mℓ−_ 1 _q_ ( _k_ ) up to a uniform shift _δℓ_ ( _k_ ) := ∆ _ℓ_ ( _k_ + 1) _−_ ∆ _ℓ_ ( _k_ ) = Θ( _k_<sup>_ℓ−_1</sup> ). So at the end of the macro-cycle, _τ_ = ∆ _tk_ := _τA_ ( _k_ ) + **1**<sup>_⊤_</sup> _mℓ_<sup>_y_(</sup><sup>_k_),theinnerutilitiesare</sup> 



<!-- Start of picture text -->
u (∆ tk ) = ∆ ℓ ( k  + 1) 1 n  +  u init ,<br><!-- End of picture text -->

exactly the starting state of macro-cycle _k_ + 1. 

12 

#### **3.1.3 Conditions on the helper payoffs** 

Table 3 records the target state (︁ _wu_ (( _ττ_ )) )︁ at the three phase boundaries _τ_ = 0, _τ_ = _τA_ ( _k_ ), and _τ_ = ∆ _tk_ (mirroring the phased trajectory table for _d_ = 2 in [10]). We now explain how the block structure (1) produces this evolution, and derive the equations that ( _B_<sup>(</sup><sup>_ℓ_)</sup> _, y_ ( _k_ ) _, L_<sup>(</sup><sup>_ℓ_)</sup> ) must satisfy. 

**What is given and what we design.** When we construct _Mℓ_ , the following are available: 

-  _from the induction hypothesis:_ the game _Mℓ−_ 1, the index _K_ init = _k_ 0( _ℓ −_ 1) of its first macrocycle, and its trajectory at the start of each macro-cycle _K ≥ K_ init, namely the utility vector _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ ) and the cumulative play counts, both polynomials in _K_ ; 

-  _fixed at the outset:_ the offset _B_ 0, which sets how far each run of _Mℓ−_ 1 goes. 

These determine the inner side of every macro-cycle: the inner play counts _q_ ( _k_ ), the length _τA_ ( _k_ ) of Phase A, the inner utility vectors _u_ init and _u_ end( _k_ ), and, as shown in Condition (I) below, the gain _δℓ_ ( _k_ ) of the maximum utility in macro-cycle _k_ , hence also the baselines ∆ _ℓ_ ( _k_ ) up to an additive constant. What remains to be designed is the helper side: the payoffs _B_<sup>(</sup><sup>_ℓ_)</sup> and _L_<sup>(</sup><sup>_ℓ_)</sup> , the helper durations _y_ ( _k_ ), the staircase steps _ϵr_ (and with them the thresholds _E_ ( _k_ )), and the index _k_ 0( _ℓ_ ) of the first macro-cycle of _Mℓ_ . 

**The helper cascade.** The helpers take over one after another at a slowly rising staircase of thresholds _E_ 0( _k_ ) _< E_ 1( _k_ ) _< · · · < Emℓ−_ 1( _k_ ). It climbs from just above the inner maximum _u_ 1( _τA_ ( _k_ )) at the end of Phase A to just below the inner maximum _u_ 1(∆ _tk_ ) = _u_ 1( _τA_ ( _k_ )) + 1 at the start of the next macro-cycle: 



<!-- Start of picture text -->
j mℓ<br>Ej ( k ) :=  u 1(︁ τA ( k ))︁ +  ϵ 0 + ∑︂ ϵr (︂ ϵr >  0 , ∑︂ ϵr = 1)︂ . (2)<br>r =1 r =0<br><!-- End of picture text -->

In particular, the maximum utility rises by exactly 1 during Phase B. Suppose that at the end of Phase A the helper utilities are _w_ ( _τA_ ( _k_ )) = _E_ ( _k_ ) _− L_<sup>(</sup><sup>_ℓ_)</sup> _y_ ( _k_ ). Then the cascade runs as follows. 

-  _Handoff to Helper_ 0 _._ Row 0 of _L_<sup>(</sup><sup>_ℓ_)</sup> is zero, so Helper 0 sits at _E_ 0( _k_ ) = _u_ 1( _τA_ ( _k_ )) + _ϵ_ 0, above every inner strategy. Every later helper _j ≥_ 1 sits at _Ej_ ( _k_ ) _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> _y_ ( _k_ )) _j ≤ Ej_ ( _k_ ) _− L_<sup>(</sup><sup>_ℓ_)</sup> _j,j−_ 1<sup>_yj−_1(</sup><sup>_k_),whichisbelow</sup><sup>_E_0(</sup><sup>_k_)becausethestaircasesteps</sup><sup>_ϵr_aresmallcomparedwith</sup> 

- the subdiagonal entries of _L_<sup>(</sup><sup>_ℓ_)</sup> . So Helper 0 takes over as the unique maximizer. 

-  _Handoff from helper j to helper j_ + 1 _._ Once helpers 0 _, . . . , j −_ 1 have played, helper _j_ has gained<sup>∑︁</sup><sup>_j_</sup> _q_<sup>_−_</sup> =0<sup>1</sup><sup>_L_(</sup> _j,q_<sup>_ℓ_)</sup><sup>_yq_(</sup><sup>_k_)=(</sup><sup>_L_(</sup><sup>_ℓ_)</sup><sup>_y_(</sup><sup>_k_))</sup><sup>_j_andreached</sup><sup>_Ej_(</sup><sup>_k_).Whilehelper</sup><sup>_j_plays,itsownutility</sup> stays at _Ej_ ( _k_ ), the earlier helpers drop, and helper _j_ + 1 climbs by _L_<sup>(</sup> _j_<sup>_ℓ_</sup> +1<sup>)</sup> _,j_<sup>_>_0perstep;after</sup> _yj_ ( _k_ ) steps it reaches _Ej_ +1( _k_ ) = _Ej_ ( _k_ ) + _ϵj_ +1 and takes over. (The airlock of Subsection 3.1.4 keeps the inner strategies out of the way.) 

-  _End of the cascade._ In total, Phase B changes the helper utilities by ( _L_<sup>(</sup><sup>_ℓ_)</sup> _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> ) _y_ ( _k_ ), so the helpers end macro-cycle _k_ at 

_w_ (∆ _tk_ ) = (︁ _E_ ( _k_ ) _− L_<sup>(</sup><sup>_ℓ_)</sup> _y_ ( _k_ ))︁ + (︁ _L_<sup>(</sup><sup>_ℓ_)</sup> _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_)︁</sup> _y_ ( _k_ ) = _E_ ( _k_ ) _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _y_ ( _k_ ) _._ 

This is the starting formula _w_ (0) = _E_ ( _k −_ 1) _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _y_ ( _k −_ 1) with _k_ in place of _k −_ 1, as needed to start macro-cycle _k_ + 1. 

13 

**Condition (I): the inner reset equation.** The vector _u_ init = _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ init) is fixed, the same in every macro-cycle, while _u_ (0) = ∆ _ℓ_ ( _k_ ) **1** _n_ + _u_ init is the actual inner state when macro-cycle _k_ starts: _u_ init raised in every coordinate by the baseline ∆ _ℓ_ ( _k_ ), which grows with _k_ . Since the two differ by a constant vector, they lead to the same inner play. Over macro-cycle _k_ , the inner utilities change by _Mℓ−_ 1 _q_ ( _k_ ) in Phase A and by _B_<sup>(</sup><sup>_ℓ_)</sup> _y_ ( _k_ ) in Phase B, so 



<!-- Start of picture text -->
u (∆ tk ) = ∆ ℓ ( k ) 1 n  +  u init +  Mℓ− 1 q ( k ) +  B ( ℓ ) y ( k ) .<br><!-- End of picture text -->

For macro-cycle _k_ + 1 to start from the same vector _u_ init, raised to the new baseline, we need _u_ (∆ _tk_ ) = ∆ _ℓ_ ( _k_ + 1) **1** _n_ + _u_ init. The vector _u_ init cancels, and the condition becomes 



<!-- Start of picture text -->
B ( ℓ ) y ( k ) =  δℓ ( k ) 1 n − Mℓ− 1 q ( k ) , (3)<br><!-- End of picture text -->

where _δℓ_ ( _k_ ) = ∆ _ℓ_ ( _k_ + 1) _−_ ∆ _ℓ_ ( _k_ ). In words, the helpers must exactly undo the Phase-A drift _Mℓ−_ 1 _q_ ( _k_ ) = _u_ end( _k_ ) _− u_ init, which changes the relative inner utilities, and on top of that raise every inner utility by the same amount _δℓ_ ( _k_ ). This amount is the total gain of the maximum utility over the macro-cycle. Strategy 1 is the inner maximizer at both the start and the end of Phase A, so in Phase A the maximum rises from ∆ _ℓ_ ( _k_ )+ _u_ init _,_ 1 to ∆ _ℓ_ ( _k_ )+ _u_ end _,_ 1( _k_ ), where the subscript 1 denotes the first coordinate; in Phase B the helper staircase raises it by exactly 1. Hence 



<!-- Start of picture text -->
δℓ ( k ) =  u end , 1( k )  − u init , 1 + 1 =  U 1 ( ℓ− 1) ( k  +  B 0)  − U 1 ( ℓ− 1) ( K init) + 1 ,<br><!-- End of picture text -->

since the two extra steps of Strategy 1 do not change its own utility. In particular, _δℓ_ ( _k_ ) is determined by _Mℓ−_ 1 and _B_ 0; it is not a design choice. 

- **Condition (II): the helper shift-transpose equation.** While Condition (I) concerns a single macro-cycle, Condition (II) links consecutive ones: it makes the helper cascade repeat. Follow a helper _j_ from its turn in the cascade of macro-cycle _k −_ 1, where it plays at utility _Ej_ ( _k −_ 1), to its turn in the cascade of macro-cycle _k_ , where it must play at utility _Ej_ ( _k_ ). In between, its utility changes three times:  after its turn in macro-cycle _k −_ 1, each later helper _q > j_ lowers it by _L_<sup>(</sup> _q,j_<sup>_ℓ_)perround,atotal</sup> of<sup>∑︁</sup> _q>j_<sup>_L_(</sup> _q,j_<sup>_ℓ_)</sup><sup>_yq_(</sup><sup>_k −_1) =</sup> (︁( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _y_ ( _k −_ 1))︁ _j_<sup>;</sup> 

   -  in Phase A of macro-cycle _k_ , each round of inner strategy _i_ changes it by _−Bi,j_<sup>(</sup><sup>_ℓ_),atotalof</sup> _−_ (︁( _B_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _q_ ( _k_ ))︁ _j_<sup>;</sup> 

   -  in Phase B of macro-cycle _k_ , before its turn, each earlier helper _q < j_ raises it by _L_<sup>(</sup> _j,q_<sup>_ℓ_)per</sup> round, a total of<sup>∑︁</sup> _q<j_<sup>_L_(</sup> _j,q_<sup>_ℓ_)</sup><sup>_yq_(</sup><sup>_k_) =</sup> (︁ _L_<sup>(</sup><sup>_ℓ_)</sup> _y_ ( _k_ ))︁ _j_<sup>.</sup> 

(The sums are matrix products because _L_<sup>(</sup><sup>_ℓ_)</sup> is strictly lower-triangular: row _j_ is nonzero only in columns _q < j_ , and column _j_ only in rows _q > j_ .) These changes must add up to _Ej_ ( _k_ ) _− Ej_ ( _k −_ 1). Writing this for all helpers at once gives 



<!-- Start of picture text -->
L ( ℓ ) y ( k )  − ( L ( ℓ ) ) ⊤ y ( k − 1) = ( B ( ℓ ) ) ⊤ q ( k ) + (︁ E ( k )  − E ( k − 1))︁ . (4)<br><!-- End of picture text -->

Equivalently, the helper state at the end of Phase A, _w_ ( _τA_ ( _k_ )) = _w_ (0) _−_ ( _B_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _q_ ( _k_ ) with _w_ (0) = _E_ ( _k −_ 1) _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _y_ ( _k −_ 1) left over from the previous cascade, must equal the entry state _E_ ( _k_ ) _− L_<sup>(</sup><sup>_ℓ_)</sup> _y_ ( _k_ ) that the cascade requires. Since every threshold _Ej_ ( _k_ ) is _u_ 1( _τA_ ( _k_ )) plus a constant, the last term is uniform: _E_ ( _k_ ) _− E_ ( _k −_ 1) = _δℓ_ ( _k_ ) **1** _mℓ_ , the gain of the maximum utility from one cascade to the next. The name refers to the left-hand side, which pairs _L_<sup>(</sup><sup>_ℓ_)</sup> in macro-cycle _k_ with its transpose in macro-cycle _k −_ 1. 

14 

**From all** _k_ **to finitely many equations.** Conditions (3) and (4) must hold for every macro-cycle _k ≥ k_ 0( _ℓ_ ), that is, infinitely many equations. In them, _q_ ( _k_ ) and _δℓ_ ( _k_ ) are known, while _y_ ( _k_ ), _B_<sup>(</sup><sup>_ℓ_)</sup> , and _L_<sup>(</sup><sup>_ℓ_)</sup> are to be designed. We reduce the conditions to finitely many equations by viewing every quantity as a polynomial in _k_ . The inner play counts _q_ ( _k_ ) are polynomials of degree _ℓ_ , because the cumulative play counts of _Mℓ−_ 1 at the start of its macro-cycle _K_ are polynomials of degree _ℓ_ in _K_ . The gain _δℓ_ ( _k_ ) has degree _ℓ −_ 1, and so does every entry of _E_ ( _k_ ) _− E_ ( _k −_ 1) = _δℓ_ ( _k_ ) **1** _mℓ_ . We choose the helper durations _y_ ( _k_ ) to be polynomials of degree at most _ℓ_ as well. Each polynomial of degree at most _ℓ_ is a unique combination of the _ℓ_ + 1 entries of the descending binomial basis _⃗k∗,ℓ_ of Definition 4, so we write _q_ ( _k_ ) = _Qb⃗k∗,ℓ_ , _δℓ_ ( _k_ ) = ∆<sup>˜︁</sup> _b_<sup>_⊤_</sup> _⃗_<sup>_k∗,ℓ_,and</sup><sup>_y_(</sup><sup>_k_)=</sup><sup>_Y_(</sup><sup>_ℓ_)</sup><sup>_⃗k∗,ℓ_.Heretheknown</sup> matrix _Qb ∈_ Z<sup>_n×_(</sup><sup>_ℓ_+1)</sup> has the coefficients of _qi_ ( _k_ ) in row _i_ , the known vector ∆<sup>˜︁</sup> _b ∈_ Z<sup>_ℓ_+1</sup> has the coefficients of _δℓ_ ( _k_ ), and the matrix _Y_<sup>(</sup><sup>_ℓ_)</sup> _∈_ Z<sup>_mℓ×_(</sup><sup>_ℓ_+1)</sup> , which we design, has the coefficients of the helper durations. The right-hand side of (3) then has the known coefficient matrix 



<!-- Start of picture text -->
RHS1 ,b =  1 n ∆ ˜︁ b ⊤ − Mℓ− 1 Qb, that is, RHS1 ,b⃗k∗,ℓ =  δℓ ( k ) 1 n − Mℓ− 1 q ( k ) ,<br><!-- End of picture text -->

and the right-hand side of (4) has the coefficient matrix _W_ defined by _W⃗k∗,ℓ_ := ( _B_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _q_ ( _k_ ) + ( _E_ ( _k_ ) _− E_ ( _k −_ 1)), which is known once _B_<sup>(</sup><sup>_ℓ_)</sup> is chosen. On the left-hand sides, _B_<sup>(</sup><sup>_ℓ_)</sup> _y_ ( _k_ ) = _B_<sup>(</sup><sup>_ℓ_)</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup><sup>_⃗_</sup> _k∗,ℓ_ , and the shifted term _y_ ( _k−_ 1) is handled by the identity _−−−−−→k −_ 1 _∗,ℓ_ = _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b⃗_<sup>_k∗,ℓ_(Lemma 7),</sup> which gives _y_ ( _k −_ 1) = _Y_<sup>(</sup><sup>_ℓ_)</sup> _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b⃗_<sup>_k∗,ℓ_.Sincetwopolynomialsagreeforall</sup><sup>_k_exactlywhentheirco-</sup> efficients agree, (3) and (4) hold for every _k_ if and only if 



<!-- Start of picture text -->
B ( ℓ ) Y ( ℓ ) = RHS1 ,b and L ( ℓ ) Y ( ℓ ) − ( L ( ℓ ) ) ⊤ Y ( ℓ ) C inv ( ℓ ) ,b =  W.<br><!-- End of picture text -->

These are ( _n_ + _mℓ_ )( _ℓ_ + 1) scalar equations in the unknowns _B_<sup>(</sup><sup>_ℓ_)</sup> , _L_<sup>(</sup><sup>_ℓ_)</sup> , and _Y_<sup>(</sup><sup>_ℓ_)</sup> . 

#### **3.1.4 The six helper blocks** 

The known matrices _Qb_ and RHS1 _,b_ depend on the trajectory of _Mℓ−_ 1 in a complicated way, but the construction never needs their fine structure. They are computed explicitly from the polynomials that describe the trajectory of _Mℓ−_ 1 at the start of its macro-cycles (Definition 10), and the helper design below works for any such matrices satisfying a few invariants (Definition 9). The level- _ℓ_ game satisfies the same invariants again, which closes the induction (Lemma 25). 

Solving the two equations is still delicate, for three reasons: 

- (a) the inner reset (3) must produce RHS1 _,b_ , whose entries have arbitrary signs; 

- (b) keeping the Phase-B cascade in order requires _L_<sup>(</sup><sup>_ℓ_)</sup> _≥_ 0 and positive step counts _y_ ( _k_ ) _≥_ **1** _mℓ_ ; 

- (c) no strategy may take over too early: the helpers must stay below max _i∈_ [ _n_ ] _ui_ ( _τ_ ) during Phase A, and the inner strategies must stay below the active threshold _Ej_ ( _k_ ) during Phase B. 

We therefore split the _mℓ_ = 4 _ℓ_ + 5 helpers into six blocks _{_ 0 _, A_ 1 _, B, A_ 2 _, A_ 3 _,_ last _}_ , played in this order (Figure 1), which address these issues separately: roughly, the airlock handles (c), Block _B_ handles (a), and Blocks _A_ 1 _, A_ 2 _, A_ 3 handle (b). 

**The airlock: Row** 0 **and Row** last **(one helper each).** Row 0 is Helper 0, with coupling column _B_ :<sup>(</sup> _,_<sup>_ℓ_</sup> 0<sup>)=</sup><sup>_−_2</sup><sup>**1**</sup><sup>_n_.ItplaysfirstinPhaseB,for</sup><sup>_y_0(</sup><sup>_k_)=Θ(</sup><sup>_kℓ_)steps,andpushesall</sup><sup>_n_inner</sup> utilities down by 2 _y_ 0( _k_ ) = Θ( _k_<sup>_ℓ_</sup> ), so that no inner strategy can wake up while the other helpers play. Symmetrically, Row last is Helper _mℓ −_ 1, with _B_ :<sup>(</sup> _,_<sup>_ℓ_</sup> last<sup>)=+2</sup><sup>**1**</sup><sup>_n_andthesameleadingduration.It</sup> 

15 

plays last and lifts the inner utilities back up, so that Strategy 1 overtakes _Emℓ−_ 1( _k_ ) exactly at the final step _τ_ = ∆ _tk_ . The same coupling also governs Helper 0 during Phase A: since _−_ ( _B_ :<sup>(</sup> _,_<sup>_ℓ_</sup> 0<sup>))</sup><sup>_⊤_= 2</sup><sup>**1**</sup> _n_<sup>_⊤_,</sup> every inner step raises Helper 0 by 2, so _w_ 0( _τ_ ) = _E_ 0( _k_ ) _−_ 2( _τA_ ( _k_ ) _− τ_ ). Helper 0 therefore stays strictly below max _i∈_ [ _n_ ] _ui_ ( _τ_ ) during Phase A (this is where the two extra steps of Strategy 1 are used) and catches up with _u_ 1( _τA_ ( _k_ )) exactly at the handoff. 

**The inner reset: Block** _B_ **(** _ℓ_ **helpers).** While Row 0 holds the inner utilities down, the _ℓ_ helpers of Block _B_ play for the sub-leading binomial durations _b_<sup>(</sup> 1<sup>_ℓ_)(</sup><sup>_k_)</sup><sup>_, . . . , b_(</sup> _ℓ_<sup>_ℓ_)(</sup><sup>_k_) =</sup><sup>_O_(</sup><sup>_kℓ−_1),much</sup> shorter than _y_ 0( _k_ ). Their coupling columns are, up to a correction that balances the airlock, columns 1 _, . . . , ℓ_ of RHS1 _,b_ : the helper that plays _br_<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_)roundssuppliesthecoefficientof</sup><sup>_b_(</sup> _r_<sup>_ℓ_)(</sup><sup>_k_)</sup> in (3), whatever RHS1 _,b_ is (Lemma 21). 

**Positive-cone routing: Blocks** _A_ 1 _, A_ 2 _, A_ 3 **(** _ℓ_ +1 **helpers each).** These blocks have zero inner coupling ( _B_ :<sup>(</sup> _,A_<sup>_ℓ_)</sup> _i_<sup>= 0), so they do not disturb the inner reset (3).They supply the degrees of freedom</sup> needed to solve the helper shift-transpose equation (4) with an entrywise nonnegative, strictly lowertriangular _L_<sup>(</sup><sup>_ℓ_)</sup> and positive step counts _y_ ( _k_ ) _≥_ **1** _mℓ_ . Multiplying _L_<sup>(</sup><sup>_ℓ_)</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup><sup>_W_</sup> on the left by ( _Y_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> and transposing compresses it into an ( _ℓ_ + 1) _×_ ( _ℓ_ + 1) linear equation for _P_ := ( _Y_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _L_<sup>(</sup><sup>_ℓ_)</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> : 



<!-- Start of picture text -->
Tℓ ( P ) :=  P ⊤ − ( C inv ( ℓ ) ,b ) ⊤P = ( P ⊤ − P ) +  J ℓ ⊤ +1 P =  W ⊤Y ( ℓ ) . (5)<br><!-- End of picture text -->

Section 4 solves (5) over Z without division, by sweeping along anti-diagonals (Definition 7 and Lemmas 13–16). Because _Tℓ_ is not onto, the column sums of _Y_<sup>(</sup><sup>_ℓ_)</sup> , on which the right-hand side depends, are tuned so that the right-hand side lies in its image (Lemma 16). The compressed solution _P_ is then lifted back to entrywise positive blocks _L_<sup>(</sup><sup>_ℓ_)</sup> _Ai,Aj_<sup>_>_0usingapositive-conestep-</sup> count basis (Definition 6 and Lemmas 11–12). 

### **3.2 Key Milestone Lemmas and Proof of Theorem 1** 

To state the formal properties of the core games _M_ 1 _, . . . , Md_ used in the proof of Theorem 1, we express the cumulative action counts and utilities of _Mℓ_ at the start of each macro-cycle _K ≥ k_ 0( _ℓ_ ) in the degree-( _ℓ_ +1) descending binomial basis _⃗K∗,ℓ_ +1 = (︁ _b_<sup>(</sup> 0<sup>_ℓ_+1)</sup> ( _K_ ) _, . . . , b_<sup>(</sup> _ℓ_<sup>_ℓ_</sup> +1<sup>+1)(</sup><sup>_K_)</sup> )︁ _⊤_ of Definition 4. Specifically, at each level _ℓ ∈{_ 1 _, . . . , d}_ , our recursive construction (Section 5) produces the skewsymmetric matrix _Mℓ ∈_ Q<sup>_n_</sup> _ℓ_<sup>_◦×n◦_</sup> _ℓ_ of dimension _n_<sup>_◦_</sup> _ℓ_<sup>=3 + ∑︁</sup> _r_<sup>_ℓ_</sup> =2<sup>(4</sup><sup>_r_+ 5)=2</sup><sup>_ℓ_2+ 7</sup><sup>_ℓ−_6,astarting</sup> cycle threshold _k_ 0( _ℓ_ ) _∈_ Z _≥_ 1, a common denominator _Dℓ ∈_ Z _≥_ 1, and two coefficient matrices _X_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_, U_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_∈_Q</sup><sup>_n_</sup> _ℓ_<sup>_◦×_(</sup><sup>_ℓ_+2)</sup> (with 0-indexed columns 0 _,_ 1 _, . . . , ℓ_ + 1) such that under single-player FP on _Mℓ_ initialized at _U_ 0<sup>(</sup><sup>_ℓ_)</sup> := _U_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b−−−−−→k_ 0( _ℓ_ ) _∗,ℓ_ +1, macro-cycle _K ≥ k_ 0( _ℓ_ ) begins at single-player round _tK_ := **1**<sup>_⊤_</sup> _n_<sup>_◦_</sup> _ℓ_<sup>_X_</sup> _t_<sup>_◦_</sup> _K_<sup>withcumulativeactioncountsandutilitiesgivenby</sup> 



<!-- Start of picture text -->
Xt ◦ K =  X cum ( ℓ ) ,b (︁ K∗,ℓ +1  − −−−−−→k 0( ℓ ) ∗,ℓ +1)︁ and Ut ◦ K =  U ( ℓ )( K ) :=  U cum ( ℓ ) ,b⃗ K∗,ℓ +1 .<br><!-- End of picture text -->

Because the 0-th coordinate of _⃗K∗,ℓ_ +1 is the highest-degree binomial coefficient _b_ 0<sup>(</sup><sup>_ℓ_+1)</sup> ( _K_ ) = (︁ _Kℓ_ ++1 _ℓ_ +1)︁ = Θ( _K_<sup>_ℓ_+1</sup> ), the 0-th column _X_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b,_ : _,_ 0<sup>givestheleadingdegree-(</sup><sup>_ℓ_+ 1)coefficientsofthe</sup> cumulative action counts, and its column sum **1**<sup>_⊤_</sup> _n_<sup>_◦_</sup> _ℓ_<sup>_X_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b,_ : _,_ 0<sup>istheleadingcoefficientoftheelapsed</sup> time _tK_ . 

We now state our two milestone lemmas at level _ℓ_ = _d_ (proved in Subsection 6.3 once Sections 4– 6 are established) and deduce Theorem 1 from them. 

16 

**Lemma 4** (Common Denominator Divisibility and Two-Player Strict Tie-Freeness) **.** _For every integer d ≥_ 1 _and ℓ ∈{_ 1 _, . . . , d}, the recursive construction of Section 5 defines a skew-symmetric matrix Mℓ ∈_ Q<sup>_n_</sup> _ℓ_<sup>_◦×n◦_</sup> _ℓ of dimension n_<sup>_◦_</sup> _ℓ_<sup>= 3+∑︁</sup> _r_<sup>_ℓ_</sup> =2<sup>(4</sup><sup>_r_+5)</sup><sup>_, polynomial basis matrices X_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_, U_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_∈_</sup> Q<sup>_n◦_</sup> _ℓ_<sup>_×_(</sup><sup>_ℓ_+2)</sup> _(with_ 0 _-indexed columns_ 0 _, . . . , ℓ_ + 1 _), a cycle threshold k_ 0( _ℓ_ ) _∈_ Z _≥_ 1 _, and a common denominator Dℓ ∈_ Z _≥_ 1 _such that:_ 

- _(i)_ **_Denominator clearing and leading step-count positivity:_ 1**<sup>_⊤_</sup> _n_<sup>_◦_</sup> _ℓ_<sup>_X_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b,_ : _,_ 0<sup>_≥_18</sup><sup>_,DℓMℓ∈_</sup> Z<sup>_n_</sup> _ℓ_<sup>_◦×n◦_</sup> _ℓ , and DℓU_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_∈_Z</sup><sup>_n_</sup> _ℓ_<sup>_◦×_(</sup><sup>_ℓ_+2)</sup> _. In particular, at level ℓ_ = _d, DdMd ∈_ Z<sup>_n_</sup> _d_<sup>_◦×n◦_</sup> _d and DdU_ 0<sup>(</sup><sup>_d_)</sup> _∈_ Z<sup>_n◦_</sup> _d for U_ 0<sup>(</sup><sup>_d_)</sup> := _U_ cum<sup>(</sup><sup>_d_)</sup> _,b−−−−−→k_ 0( _d_ ) _∗,d_ +1 _._ 

- _(ii)_ **_Two-player strict tie-freeness:_** _Under simultaneous FP on the augmented game Ad_ := _∥Md,_ aug _∥_<sup>_−_</sup> max<sup>1</sup><sup>_Md,_aug</sup><sup>_∈_[</sup><sup>_−_1</sup><sup>_,_1]</sup><sup>_nd×nd(nd_:=</sup><sup>_n_</sup> _d_<sup>_◦_+1</sup><sup>_)ofDefinition3appliedto_(</sup><sup>_Md, U_</sup> 0<sup>(</sup><sup>_d_)</sup><sup>_, Dd_)</sup><sup>_and_</sup> _initialized at_ ( _X_ 0 _, Y_ 0) = (0 _,_ 0) _, round t_ = 1 _plays i_ 1 = _j_ 1 = 1 _, and for all t ≥_ 2 _,_ 



<!-- Start of picture text -->
1<br>argmax( AdYt− 1) i = argmin( A ⊤ d Xt− 1) j = {︁1 +  i ◦ t− 1}︁ and Xt− 1 =  Yt− 1 = X ◦ ,<br>i∈ [ nd ] j∈ [ nd ] (︃ t− 2)︃<br><!-- End of picture text -->

_where_ ( _i_<sup>_◦_</sup> _τ_<sup>_, X_</sup> _τ_<sup>_◦, U_</sup> _τ_<sup>_◦_)</sup><sup>_τ≥_0</sup><sup>_issingle-playerFPonMdinitializedatU_</sup> 0<sup>(</sup><sup>_d_)</sup><sup>_._</sup> 

In the augmented two-player game _Ad_ , after the bootstrap step at _t_ = 1, macro-cycle _K ≥ k_ 0( _d_ ) of _Md_ begins at two-player round _TK_ := 1 + _tK_ = 1 + **1**<sup>_⊤_</sup> _n_<sup>_◦_</sup> _d_<sup>_X_</sup> cum<sup>(</sup><sup>_d_)</sup> _,b_<sup>(</sup><sup>_⃗K∗,d_+1</sup><sup>_−_</sup> _−−−−−→k_ 0( _d_ ) _∗,d_ +1), whose leading term as a polynomial in _K_ is _c_ time _b_<sup>(</sup> 0<sup>_d_+1)</sup> ( _K_ ) = _c_ time(︁ _Kd_ ++1 _d_ +1)︁ = Θ( _K_<sup>_d_+1</sup> ) with _c_ time := **1**<sup>_⊤_</sup> _n_<sup>_◦_</sup> _d_<sup>_X_</sup> cum<sup>(</sup><sup>_d_)</sup> _,b,_ : _,_ 0<sup>_≥_18.Meanwhile,atround</sup><sup>_TK_,Strategy2of</sup><sup>_Ad_(whichcorrespondsto</sup> Strategy 1 of the core game _Md_ ) has unnormalized cumulative utility ( _Md,_ aug _XTK_ )2 _> U_ 1<sup>(</sup><sup>_d_)(</sup><sup>_K_)=</sup> _U_ cum<sup>(</sup><sup>_d_)</sup> _,b,_ 0 _,_ : _⃗_<sup>_K∗,d_+1,whoseleadingnon-zerotermis</sup><sup>_b_</sup> 1<sup>(</sup><sup>_d_+1)</sup> ( _K_ ) = _b_<sup>(</sup> 0<sup>_d_)(</sup><sup>_K_)=</sup> (︁ _Kd_ + _d_ )︁ = Θ( _K_<sup>_d_</sup> ). Our second milestone lemma makes these two polynomial bounds explicit for all _K ≥ K_ min( _d_ ). 

**Lemma 5** (Macro-Cycle Elapsed-Time Upper Bound and Utility Lower Bound) **.** _For every integer d ≥_ 1 _, set c_ time := **1**<sup>_⊤_</sup> _n_<sup>_◦_</sup> _d_<sup>_X_</sup> cum<sup>(</sup><sup>_d_)</sup> _,b,_ : _,_ 0<sup>_≥_18</sup><sup>_,K_min(</sup><sup>_d_):=max(</sup><sup>_k_0(</sup><sup>_d_)</sup><sup>_, d_+2)</sup><sup>_,andTK_:=1+</sup> **1**<sup>_⊤_</sup> _n_<sup>_◦_</sup> _d_<sup>_X_</sup> cum<sup>(</sup><sup>_d_)</sup> _,b_ (︁ _K∗,d_ +1 _− −−−−−→k_ 0( _d_ ) _∗,d_ +1)︁ _for K ≥ k_ 0( _d_ ) _. Then_ ( _TK_ ) _K≥k_ 0( _d_ ) _is strictly increasing (_ ∆ _TK_ := _TK_ +1 _− TK ≥_ 1 _), and for all K ≥ K_ min( _d_ ) _,_ 



<!-- Start of picture text -->
TK +1 ≤ 2 c time b ( 0 d +1) ( K  + 1) and ( Md, aug XTK )2 ≥ 2 1 b 0 ( d )( K ) . (6)<br><!-- End of picture text -->

Interpolating between consecutive macro-cycle start rounds _TK ≤ T < TK_ +1 via utility monotonicity (Lemma 2) immediately yields the all-time polynomial duality gap lower bound and completes the proof of Theorem 1. 

**Lemma 6** (All-Time Polynomial Duality Gap Lower Bound) **.** _For every integer d ≥_ 1 _, set T_ 0( _d_ ) := _<u>d</u> TK_ min( _d_ )+1 _and κd_ := (︁2<sup>_d_</sup> _· d_ ! _· ∥Md,_ aug _∥_ max _·_ (2 _c_ time) _d_ +1<sup>)︁</sup><sup>_−_1</sup> _>_ 0 _. Under simultaneous FP on Ad initialized at_ ( _X_ 0 _, Y_ 0) = (0 _,_ 0) _, for every integer round T ≥ T_ 0( _d_ ) _,_ 



<!-- Start of picture text -->
1<br>Gap Ad (¯ xT ,  ¯ yT  )  ≥ κd T − d +1 .<br><!-- End of picture text -->

_Proof._ By Lemma 5, ( _TK_ ) _K≥k_ 0( _d_ ) is strictly increasing. Given _T ≥ T_ 0( _d_ ) = _TK_ min( _d_ )+1, let _K ≥ K_ min( _d_ )+1 _> d_ +2 be the unique integer with _TK ≤ T < TK_ +1. Since _K_ +1+ _j ≤ K_ + _d_ +2 _<_ 2 _K_ for 1 _≤ j ≤ d_ + 1, Definition 4 gives _b_<sup>(</sup> 0<sup>_d_+1)</sup> ( _K_ + 1) = (︁ _Kd_ ++1 _d_ +2)︁ =<sup>∏︁</sup><sup>_d_</sup> _j_ =1<sup>+1</sup> _K_ <u>+</u> _j_ 1+ _<u>j</u> ≤_ (2 _K_ )<sup>_d_+1</sup> and 

17 

_b_<sup>(</sup> 0<sup>_d_)(</sup><sup>_K_)=</sup> (︁ _Kd_ + _d_ )︁ =<sup>∏︁</sup><sup>_d_</sup> _j_ =1 _Kj_ <u>+</u> _<u>j</u> >_<sup>_<u>K</u>_</sup> _d_ !<sup>_d_.ThusLemma5gives</sup><sup>_T<TK_+1</sup><sup>_≤_2</sup><sup>_c_time(2</sup><sup>_K_)</sup><sup>_d_+1andhence</sup> _K >_<sup><u>1</u></sup> 2<sup>(</sup><sup>_T/_(2</sup><sup>_c_time))1</sup><sup>_/_(</sup><sup>_d_+1).Byutilitymonotonicityon</sup><sup>_Md,_aug(Lemma2)andLemma5,</sup> 



<!-- Start of picture text -->
d<br>1 T d +1<br>max 2 b 0 ( d )( K )  > Kd ,<br>i∈ [ nd ] ( Md, aug XT  ) i ≥ ( Md, aug XTK )2 ≥ 1 2  · d ! > 2 d +1 · d ! (︃ 2 c time )︃<br><!-- End of picture text -->

where the first step uses max _i∈_ [ _nd_ ]( _Md,_ aug _XT_ ) _i ≥_ max _i∈_ [ _nd_ ]( _Md,_ aug _XTK_ ) _i ≥_ ( _Md,_ aug _XTK_ )2. Applying Lemma 1 to _Ad_ = _∥Md,_ aug _∥_<sup>_−_</sup> max<sup>1</sup><sup>_Md,_augthengives</sup> 



<!-- Start of picture text -->
2 1<br>max d +1 .<br>Gap Ad (¯ xT ,  ¯ yT  ) = T ∥Md, aug ∥ max i∈ [ nd ] ( Md, aug XT  ) i ≥ κd T −<br><!-- End of picture text -->

_Proof of Theorem 1._ For _d_ = 1, _n_ 1 = _n_<sup>_◦_</sup> 1<sup>+1 = 4 and</sup><sup>_N_1= 2</sup><sup>_n_1= 8.For</sup><sup>_d ≥_2, summing</sup><sup>_mℓ_= 4</sup><sup>_ℓ_+5</sup> from _ℓ_ = 2 to _d_ gives _nd_ = 4 +<sup>∑︁</sup><sup>_d_</sup> _ℓ_ =2<sup>(4</sup><sup>_ℓ_+ 5) = 2</sup><sup>_d_2 + 7</sup><sup>_d −_5and</sup><sup>_Nd_= 2</sup><sup>_nd_= 4</sup><sup>_d_2 + 14</sup><sup>_d −_10.For</sup> every _d ≥_ 1, direct verification confirms 2( _d_ + 1)<sup>2</sup> _≤ Nd ≤_<sup><u>9</u></sup> 2<sup>(</sup><sup>_d_+ 1)2</sup><sup>_≤_18</sup><sup>_d_2,sowith</sup><sup>_δ_:=</sup><sup><u>1</u></sup> 2<sup>_>_0we</sup> have _Nd_ = Θ( _d_<sup>1</sup><sup>_/δ_</sup> ) and 2 _~~√~~_ <u>1</u> 2<sup>_N_</sup> _d_<sup>_−_1</sup><sup>_/_2</sup> _≤ αd_ = _d_ +11<sup>_≤_</sup> _~~√~~_ <u>32</u><sup>_N_</sup> _d_<sup>_−_1</sup><sup>_/_2</sup> , giving _αd_ = Θ( _Nd_<sup>_−δ_).Claims1and2</sup> follow immediately from Lemmas 4 and 6. 

## **4 Linear-Algebraic Toolkit for the Helper Cascade** 

### **4.1 Binomial Shift, Evaluation, and Indefinite Summation Identities** 

To maintain exact integer arithmetic across all levels, we first establish the shift, affine evaluation, indefinite summation, and leading-term dominance identities for the descending binomial basis _⃗k∗,ℓ_ of Definition 4. 

**Lemma 7** (Degree Nesting and Pascal Unit Shift Identities) **.** _For every integer ℓ ≥_ 0 _and all k ∈_ Z _, we have_ (0( _ℓ_ +1) _×_ 1 _| Iℓ_ +1) _⃗k∗,ℓ_ +1 = _⃗k∗,ℓ, C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_C_</sup> _b_<sup>(</sup><sup>_ℓ_)</sup> = _Cb_<sup>(</sup><sup>_ℓ_)</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup><sup>_Iℓ_+1</sup><sup>_,_</sup> _−−−−−→k −_ 1 _∗,ℓ_ = _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b⃗_<sup>_k∗,ℓ,_</sup> _and −−−−−→ k_ + 1 _∗,ℓ_ = _Cb_<sup>(</sup> _⃗_<sup>_ℓ_)</sup><sup>_k∗,ℓ._</sup> 

_Proof._ For 0 _≤ r ≤ ℓ_ , ( _ℓ_ + 1) _−_ ( _r_ + 1) = _ℓ − r_ gives _b_<sup>(</sup> _r_<sup>_ℓ_</sup> +1<sup>+1)(</sup><sup>_k_) =</sup><sup>_b_(</sup> _r_<sup>_ℓ_)(</sup><sup>_k_),so(0</sup> ( _ℓ_ +1) _×_ 1<sup>_| I_</sup> _ℓ_ +1<sup>)</sup><sup>_⃗k_</sup> _∗,ℓ_ +1<sup>=</sup> _k∗,ℓ_ . For 0 _≤ r ≤ ℓ −_ 1 ( _d_ := _ℓ − r ≥_ 1), factoring out<sup>∏︁</sup><sup>_d_</sup> _j_ =1<sup>_−_1(</sup><sup>_k_+</sup><sup>_j_)yields</sup><sup>_b_</sup> _r_<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_)</sup><sup>_−b_(</sup> _r_<sup>_ℓ_)(</sup><sup>_k−_</sup> <u>(</u> _k_ <u>+</u> _d_ <u>)</u> _−k −−−−−→_ 1) = _d_ ! ∏︁ _dj_ =1 _−_ 1<sup>(</sup><sup>_k_+</sup><sup>_j_)=</sup><sup>_b_</sup> _r_<sup>(</sup><sup>_ℓ_</sup> +1<sup>)(</sup><sup>_k_),while</sup><sup>_b_</sup> _ℓ_<sup>(</sup><sup>_ℓ_)(</sup><sup>_k−_1)=1=</sup><sup>_b_(</sup> _ℓ_<sup>_ℓ_)(</sup><sup>_k_),so</sup> _k −_ 1 _∗,ℓ_ = ( _Iℓ_ +1 _− Jℓ_ +1) _⃗k∗,ℓ_ = _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b⃗_<sup>_k∗,ℓ_.</sup> Since (( _Jℓ_ +1)<sup>_j_</sup> ) _r,c_ = **1** [ _c_ = _r_ + _j_ ], we have _Jℓ_<sup>_ℓ_</sup> +1<sup>+1=0,andtelescop-</sup> ing ( _Iℓ_ +1 _− Jℓ_ +1)<sup>∑︁</sup><sup>_ℓ_</sup> _j_ =0<sup>_J_</sup> _ℓ_<sup>_j_</sup> +1<sup>=</sup><sup>_Iℓ_+1</sup><sup>_−J_</sup> _ℓ_<sup>_ℓ_</sup> +1<sup>+1=</sup><sup>_Iℓ_+1gives</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_C_</sup> _b_<sup>(</sup><sup>_ℓ_)</sup> = _Cb_<sup>(</sup><sup>_ℓ_)</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup><sup>_Iℓ_+1and</sup> _−−−−−→k_ + 1 _∗,ℓ_ = _Cb_<sup>(</sup><sup>_ℓ_)</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b−−−−−→k_ + 1 _∗,ℓ_ = _Cb_<sup>(</sup> _⃗_<sup>_ℓ_)</sup><sup>_k∗,ℓ_.</sup> 

**Definition 5** (Affine Shift, Constant Evaluation, and Indefinite Summation Matrices) **.** For any integer _ℓ ≥_ 0, _S ∈_ Z _≥_ 1, and _K_ 0 _∈_ Z _≥_ 0, define the 0-indexed integer matrices _S_ 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_S_)</sup><sup>_, S_</sup> 0<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_K_0)</sup><sup>_∈_</sup> Z<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> (0 _≤ r, c ≤ ℓ_ ) and _S_ sum<sup>(</sup><sup>_ℓ_)</sup><sup>_∈_Z(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+2)by</sup> 



<!-- Start of picture text -->
−−−→<br>(︁ S 1 ( ℓ ,b )( S ) )︁ r,c := (︃ S  +  cc − − rr − 1)︃ 1 [ r ≤ c ] , S 0 ( ℓ ,b )( K 0) := K 0  ∗,ℓ e ˜ ℓ ⊤, S sum ( ℓ ) := (︁ C inv ( ℓ ) ,b − e ˜ ℓ )︁ .<br><!-- End of picture text -->

**Lemma 8** (Affine Substitution and Constant Evaluation Identities) **.** _For every integer ℓ ≥_ 0 _, all k ∈_ Z _, and all integers S ≥_ 1 _and K_ 0 _≥_ 0 _, we have S_ 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_S_)=(</sup><sup>_C_</sup> _b_<sup>(</sup><sup>_ℓ_))</sup><sup>_S_=∑︁</sup><sup>_ℓ_</sup> _j_ =0 (︁ _S_ + _jj−_ 1)︁ _Jℓ_<sup>_j_</sup> +1<sup>_,_</sup> _−−−−−→k_ + _S∗,ℓ_ = _S_ 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_S_)</sup><sup>_⃗k∗,ℓ,and_</sup> _−−−→K_ 0 _∗,ℓ_ = _S_ 0<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_K_0)</sup><sup>_⃗k∗,ℓ._</sup> 

18 

_Proof._ Iterating _−−−−−→k_ + 1 _∗,ℓ_ = _Cb_<sup>(</sup> _⃗_<sup>_ℓ_)</sup><sup>_k∗,ℓ_(Lemma7)</sup><sup>_S_timesgives</sup> _−−−−−→k_ + _S∗,ℓ_ = ( _Cb_<sup>(</sup><sup>_ℓ_))</sup><sup>_S⃗k∗,ℓ_.</sup> Since (( _Jℓ_ +1)<sup>_j_</sup> ) _r,c_ = **1** [ _c − r_ = _j_ ], _S_ 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_S_)=∑︁</sup> _j_<sup>_ℓ_</sup> =0 (︁ _S_ + _jj−_ 1)︁ _Jℓ_<sup>_j_</sup> +1<sup>.</sup> We prove _S_ 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_S_)=(</sup><sup>_C_</sup> _b_<sup>(</sup><sup>_ℓ_))</sup><sup>_S_byin-</sup> duction on _S ≥_ 1: at _S_ = 1, _S_ 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(1)=</sup><sup>_C_</sup> _b_<sup>(</sup><sup>_ℓ_);for</sup><sup>_S≥_1and</sup><sup>_r≤c_(</sup><sup>_d_:=</sup><sup>_c −r_),entry(</sup><sup>_r, c_)of</sup> _S_ 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_S_+ 1)(</sup><sup>_Iℓ_+1</sup><sup>_−Jℓ_+1)is1 = (</sup><sup>_S_</sup> 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_S_))</sup><sup>_r,r_for</sup><sup>_d_= 0and</sup> (︁ _S_ + _d d_ )︁ _−_ (︁ _S_ + _d−d−_ 1 1)︁ = (︁ _S_ + _dd−_ 1)︁ = ( _S_ 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_S_))</sup><sup>_r,c_</sup> for _d ≥_ 1, so _S_ 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_S_+1)=</sup><sup>_S_</sup> 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_S_)</sup><sup>_C_</sup> _b_<sup>(</sup><sup>_ℓ_)</sup> = ( _Cb_<sup>(</sup><sup>_ℓ_))</sup><sup>_S_+1.</sup> Finally, _e_ ˜<sup>_⊤_</sup> _ℓ⃗_<sup>_k∗,ℓ_=</sup><sup>_b_(</sup> _ℓ_<sup>_ℓ_)(</sup><sup>_k_)=1gives</sup> _S_<sup>(</sup><sup>_ℓ_)</sup> _−−−→ −−−→_ 0 _,b_<sup>(</sup><sup>_K_0)</sup><sup>_⃗k∗,ℓ_=</sup> _K_ 0 _∗,ℓ_ (˜ _eℓ_<sup>_⊤_</sup> _⃗_<sup>_k∗,ℓ_) =</sup> _K_ 0 _∗,ℓ_ . **Lemma 9** (Exact Integral Indefinite Summation) **.** _For every integer ℓ ≥_ 0 _, S_ sum<sup>(</sup><sup>_ℓ_)(</sup><sup>_C_</sup> _b_<sup>(</sup><sup>_ℓ_+1)</sup> _− Iℓ_ +2) = (0( _ℓ_ +1) _×_ 1 _| Iℓ_ +1) _, and for all integers K ≥ k_ 0 _≥_ 0 _,_ 



<!-- Start of picture text -->
K− 1<br>−−→<br>∑︂ j∗,ℓ =  S sum ( ℓ ) (︁ K∗,ℓ +1  − k 0  ∗,ℓ +1)︁ .<br>j = k 0<br><!-- End of picture text -->

_Proof._ Since _S_ sum<sup>(</sup><sup>_ℓ_)= (</sup><sup>_I_</sup> _ℓ_ +1<sup>_|_0</sup> ( _ℓ_ +1) _×_ 1<sup>)</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_+1)</sup> _,b_<sup>and</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_+1)</sup> _,b_<sup>_C_</sup> _b_<sup>(</sup><sup>_ℓ_+1)</sup> = _Iℓ_ +2, we have _S_ sum<sup>(</sup><sup>_ℓ_)(</sup><sup>_C_</sup> _b_<sup>(</sup><sup>_ℓ_+1)</sup> _−Iℓ_ +2) = ( _Iℓ_ +1 _|_ 0( _ℓ_ +1) _×_ 1)( _Iℓ_ +2 _− C_ inv<sup>(</sup><sup>_ℓ_+1)</sup> _,b_<sup>)=(</sup><sup>_Iℓ_+1</sup><sup>_|_0(</sup><sup>_ℓ_+1)</sup><sup>_×_1)</sup><sup>_Jℓ_+2=(0(</sup><sup>_ℓ_+1)</sup><sup>_×_1</sup><sup>_|Iℓ_+1).Multiplyingby</sup><sup>_⃗j∗,ℓ_+1</sup> and applying Lemma 7 gives _S_ sum<sup>(</sup><sup>_ℓ_)(</sup> _−−−−−→j_ + 1 _∗,ℓ_ +1 _−⃗j∗,ℓ_ +1) = (0( _ℓ_ +1) _×_ 1 _| Iℓ_ +1) _⃗j∗,ℓ_ +1 = _⃗j∗,ℓ_ , and summing over _j_ = _k_ 0 _, . . . , K −_ 1 telescopes. **Lemma 10** (Binomial Ratio Bound and Leading-Term Dominance) **.** _For every integer ℓ ≥_ 1 _and k ≥_ 1 _, b_<sup>(</sup> 0<sup>_ℓ_)(</sup><sup>_k_)</sup><sup>_>_</sup><sup>_<u>k</u>_</sup> _ℓ_<sup>_ℓ_</sup> !<sup>_>_0</sup><sup>_and_0</sup><sup>_<b_</sup> _r_<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_)</sup><sup>_<_</sup> _kℓ_<sup>_b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_)</sup><sup>_forall_1</sup><sup>_≤r≤ℓ.Consequently,forany_</sup> <u>∑</u> _ℓr_ ︁ <u>=1</u><sup>_<u>|cr|</u>_</sup> _c_ = ( _c_ 0 _, . . . , cℓ_ )<sup>_⊤_</sup> _∈_ Q<sup>_ℓ_+1</sup> _with c_ 0 _>_ 0 _and any integer k ≥_ max (︁1 _,_ 2 _ℓ c_ 0 )︁ _(or k_ = 0 _when_ ∑︁ _ℓr_ =1<sup>_|cr|_= 0</sup><sup>_),_</sup> 



<!-- Start of picture text -->
12 c 0 b 0 ( ℓ )( k )  ≤ c⊤⃗k∗,ℓ ≤ 3 2 c 0 b 0 ( ℓ )( k ) .<br><!-- End of picture text -->

_k_ <u>+</u> _<u>j k</u>_<sup>_ℓ_</sup> _b_<sup>(</sup> <u>0</u><sup>_ℓ_)(</sup><sup>_k_</sup><sup><u>)</u></sup> _Proof._ For _ℓ ≥_ 1 and _k ≥_ 1, _b_<sup>(</sup> 0<sup>_ℓ_)(</sup><sup>_k_)=∏︁</sup><sup>_ℓ_</sup> _j_ =1 _j > ℓ_ !<sup>_>_0,andfor1</sup><sup>_≤r≤ℓ_,</sup> _b_<sup>(</sup> _r_<sup>_ℓ_)(</sup><sup>_k_)=</sup> _k_ <u>+</u> _<u>j k</u>_ <u>+</u> _<u>ℓ k ℓ</u>_ <u>∑</u> _ℓr_ ︁ <u>=1</u><sup>_<u>|cr|</u>_</sup> ∏︁ _ℓj_ = _ℓ−r_ +1 _j ≥ ℓ > ℓ_<sup>,giving0</sup><sup>_<b_</sup> _r_<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_)</sup><sup>_<_</sup> _k_<sup>_b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_).</sup> For _k ≥_ max (︁1 _,_ 2 _ℓ c_ 0 )︁, we have ∑︁ _ℓr_ =1<sup>_crb_</sup> _r_<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_)</sup> _≤ kℓ_<sup>_b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_) ∑︁</sup><sup>_ℓ_</sup> _r_ =1<sup>_|cr|≤_</sup> <u>12</u><sup>_c_0</sup><sup>_b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_),whilefor</sup><sup>_k_=0with∑︁</sup><sup>_ℓ_</sup> _r_ =1<sup>_|cr|_=0,</sup> _c_<sup>_⊤⃗_</sup> 0 _∗,ℓ_ = _c_ 0 _b_ 0<sup>(</sup><sup>_ℓ_)(0).</sup> 

### **4.2 Positive-Cone Duration Basis and Dual Inverse** 

To lift compressed ( _ℓ_ + 1) _×_ ( _ℓ_ + 1) interaction matrices _Pij_ to entrywise positive helper transition blocks _L_<sup>(</sup><sup>_ℓ_)</sup> _Ai,Aj_<sup>=</sup><sup>_UAiPijU_</sup> _Aj_<sup>_⊤>_0whilekeepingeveryhelper’sleading-degreestepcountpositive,we</sup> assign each Type A helper block _Ai_ ( _i ∈{_ 1 _,_ 2 _,_ 3 _}_ ) a step-count matrix proportional to _Y_ basis( _ℓ, M_ ). Because column 0 of _U_ basis( _ℓ, M_ ) = ( _Y_ basis( _ℓ, M_ )<sup>_⊤_</sup> )<sup>_−_1</sup> is the strictly positive vector _ℓ_ +11<sup>**1**</sup><sup>_ℓ_+1while</sup> columns 1 _, . . . , ℓ_ scale as _O_ ( _M_<sup>_−_1</sup> ), any vector _v_ with _v_ 0 _>_ 0 or matrix _P_ with _P_ 0 _,_ 0 _>_ 0 lifts to an entrywise positive vector _U_ basis _v >_ 0 or matrix _U_ basis _PU_ basis<sup>_⊤>_0once</sup><sup>_M_issufficientlylarge.</sup> 

**Definition 6** (Cone Basis Matrix and Dual Inverse) **.** For every integer _ℓ ≥_ 1 and rational _M ≥_ 1, define the 0-indexed matrices _Y_ basis( _ℓ, M_ ) _, U_ basis( _ℓ, M_ ) _∈_ Q<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> and _Hℓ ∈_ Q<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×ℓ_</sup> by 



<!-- Start of picture text -->
Y basis( ℓ, M ) := 1 −MIM 1 ℓ ⊤ , U basis( ℓ, M ) := (︁ ℓ +11 1 ℓ +1 M 1 Hℓ )︁ , Hℓ := − ℓ 1 +11 1 ℓ 1 ℓ ⊤ .<br>(︃ 1 ℓ ℓ )︃ (︃ Iℓ − ℓ +1 1 ℓ ⊤ )︃<br><!-- End of picture text -->

19 

**Lemma 11** (Exact Dual Inverse and Column-Sum Identities for _Y_ basis( _ℓ, M_ )) **.** _For every integer ℓ ≥_ 1 _and rational M ≥_ 1 _, writing Y_ basis := _Y_ basis( _ℓ, M_ ) _and U_ basis := _U_ basis( _ℓ, M_ ) _, we have_ 



<!-- Start of picture text -->
Y basis ⊤ U basis =  U basis ⊤ Y basis =  U basis Y basis ⊤ =  Y basis U basis ⊤ =  Iℓ +1 ,<br>together with 1 ⊤ ℓ +1 Y basis = ( ℓ + 1)˜ e 0 ⊤ and ∥Hℓ∥ max = ℓ +1 ℓ <  1 .<br><!-- End of picture text -->

_Proof._ In 2 _×_ 2 block form, the four blocks of _Y_ basis<sup>_⊤U_basisevaluate to</sup> _ℓ_ +11<sup>(</sup><sup>**1**</sup> _ℓ_<sup>_⊤_</sup><sup>**1**</sup><sup>_ℓ_+1) = 1,</sup> _M_ <u>1</u> (︁ **1**<sup>_⊤_</sup> _ℓ_<sup>(</sup><sup>_Iℓ−_</sup> _ℓ_ +11<sup>**1**</sup><sup>_ℓ_</sup><sup>**1**</sup> _ℓ_<sup>_⊤_)</sup><sup>_−_</sup> _ℓ_ +11<sup>**1**</sup> _ℓ_<sup>_⊤_</sup> )︁ = 0, _ℓM_ +1<sup>(</sup><sup>**1**</sup><sup>_ℓ−_</sup><sup>**1**</sup><sup>_ℓ_) = 0,and(</sup><sup>_Iℓ−_</sup> _ℓ_ +11<sup>**1**</sup><sup>_ℓ_</sup><sup>**1**</sup> _ℓ_<sup>_⊤_) +</sup> _ℓ_ +11<sup>**1**</sup><sup>_ℓ_</sup><sup>**1**</sup> _ℓ_<sup>_⊤_=</sup><sup>_Iℓ_.Thus</sup><sup>_Y_</sup> basis<sup>_⊤U_basis=</sup> _Iℓ_ +1, so all four products equal _Iℓ_ +1. Column 0 of _Y_ basis sums to _ℓ_ + 1 while columns 1 _, . . . , ℓ_ sum to _M − M_ = 0, and each entry of _Hℓ_ is _ℓ_ +1 _<u>ℓ</u>_<sup>or</sup><sup>_−_</sup> _ℓ_ +1<sup><u>1</u>.</sup> 

**Lemma 12** (Linear and Quadratic Positive-Cone Lifting via _U_ basis( _ℓ, M_ )) **.** _For every integer ℓ ≥_ 1 _and rational M ≥_ 1 _, writing U_ basis := _U_ basis( _ℓ, M_ ) _:_ 

_1. If v_ = ( _v_ 0 _, . . . , vℓ_ )<sup>_⊤_</sup> _∈_ Q<sup>_ℓ_+1</sup> _has v_ 0 _>_ 0 _and M ≥_<sup>2(</sup><sup>_ℓ_+1)</sup><sup><u>∑</u></sup> _v_ 0 _<u>r</u>_<sup>_ℓ_︁</sup> <u>=1</u><sup>_<u>|vr|</u>_</sup> _, then_ ( _U_ basis _v_ ) _a ≥_ 2( _ℓv_ +1)0<sup>_>_0</sup> _for all_ 0 _≤ a ≤ ℓ. 2. If P ∈_ Q<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> _has P_ 0 _,_ 0 _>_ 0 _and M ≥_ 2( _ℓ_ +1)<sup>2</sup> <u>(</u> _<u>∥PP</u>_ 0 _,∥_ 01 _−|P_ 0 _<u>,</u>_ 0 _<u>|</u>_ <u>)</u> _, then_ ( _U_ basis _PU_ basis<sup>_⊤_)</sup><sup>_a,b≥_</sup> _P_ 0 _<u>,</u>_ 0 2( _ℓ_ +1)<sup>2</sup><sup>_>_0</sup><sup>_forall_0</sup><sup>_≤a, b ≤ℓ._</sup> 

_Proof._ 1. Since ( _U_ basis) _a,_ 0 = _ℓ_ +11<sup>and</sup><sup>_|_(</sup><sup>_U_basis)</sup><sup>_a,r|≤_</sup> _M_ ( _ℓℓ_ +1)<sup>_<_</sup> _M_ <u>1</u><sup>for</sup><sup>_r≥_1,wehave(</sup><sup>_U_basis</sup><sup>_v_)</sup><sup>_a≥_</sup> _ℓv_ +10<sup>_−_</sup> _M_<sup><u>1</u></sup> ∑︁ _ℓr_ =1<sup>_|vr| ≥_</sup> 2( _ℓv_ +1)0<sup>_>_0.</sup> 2. Since _|_ ( _U_ basis) _i,c| <_ 1 for all _c_ and _|_ ( _U_ basis) _i,c| < M_ <u>1</u><sup>for</sup><sup>_c ≥_1,wehave(</sup><sup>_U_basis)</sup><sup>_a,_0(</sup><sup>_U_basis)</sup><sup>_b,_0=</sup> ( _ℓ_ +1)1<sup>2and</sup><sup>_|_(</sup><sup>_U_basis)</sup><sup>_a,r_(</sup><sup>_U_basis)</sup><sup>_b,s|<_</sup> _M_ <u>1</u><sup>for(</sup><sup>_r, s_)</sup><sup>_̸_=(0</sup><sup>_,_0),giving(</sup><sup>_U_basis</sup><sup>_PU_</sup> basis<sup>_⊤_)</sup><sup>_a,b≥_</sup> ( _ℓP_ +1)0 _<u>,</u>_ 0<sup>2</sup><sup>_−_</sup> _<u>∥P ∥</u>_ 1 _−|P_ 0 _<u>,</u>_ 0 _<u>|</u> P_ 0 _<u>,</u>_ 0 _M ≥_ 2( _ℓ_ +1)<sup>2</sup><sup>_>_0.</sup> 

### **4.3 The Pascal Shift-Transpose Operator and Division-Free Preimage Solver** 

In entries ( _b, a_ ) along anti-diagonal _m_ = _a_ + _b_ , the equation _Tℓ_ ( _P_ ) = ( _P_<sup>_⊤_</sup> _− P_ ) + _Jℓ_<sup>_⊤_</sup> +1<sup>_P_=</sup><sup>_Z_</sup> reads _Pa,b − Pb,a_ + _Pb−_ 1 _,a_ = _Zb,a_ (with _P−_ 1 _,a_ := 0). Summing the transpose-symmetric equations at ( _a_ +1 _, b_ ) and ( _b, a_ +1) on anti-diagonal _m_ +1 cancels _P_<sup>_⊤_</sup> _−P_ to give _Pa,b_ + _Pb−_ 1 _,a_ +1 = _Za_ +1 _,b_ + _Zb,a_ +1; adding _Pa_ +1 _,b−_ 1 _− Pb−_ 1 _,a_ +1 = _Zb−_ 1 _,a_ +1 _− Pb−_ 2 _,a_ +1 =: _Da_<sup>(</sup><sup>_m_</sup> +1<sup>)thenyieldsthetwo-termrecurrence</sup> _Pa,b_ + _Pa_ +1 _,b−_ 1 = _Za_ +1 _,b_ + _Zb,a_ +1 + _Da_<sup>(</sup><sup>_m_</sup> +1<sup>)=: RHS</sup> _a_<sup>(</sup><sup>_m_)</sup> along anti-diagonal _m_ . **Definition 7** (Shift-Transpose Operator _Tℓ_ and Division-Free Preimage Map _Sℓ_ ) **.** For _ℓ ≥_ 2, define _Tℓ_ ( _P_ ) := _P_<sup>_⊤_</sup> _−_ ( _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>)</sup><sup>_⊤P_=(</sup><sup>_P ⊤−P_) +</sup><sup>_J_</sup> _ℓ_<sup>_⊤_</sup> +1<sup>_P_onQ(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)(0-indexed0</sup><sup>_≤r, c≤ℓ_).</sup> Given _Z ∈_ Q<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> and _ϕ_ = ( _ϕ_ 0 _, . . . , ϕℓ_ )<sup>_⊤_</sup> _∈_ Q<sup>_ℓ_+1</sup> (with _ϕk_ = 0 for _k < ⌈ℓ/_ 2 _⌉_ ), define _P_ = _Sℓ_ ( _Z, ϕ_ ) _∈_ Q<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> inductively over anti-diagonals _m_ = 0 _,_ 1 _, . . . ,_ 2 _ℓ_ ( _a_ + _b_ = _m_ , _a_ min := max(0 _, m − ℓ_ ), _a_ max := min( _ℓ, m_ )), setting _Da_<sup>(</sup><sup>_m_)</sup> := _Zm−a,a − Pm−a−_ 1 _,a_ ( _P−_ 1 _,a_ := 0) and RHS _a_<sup>(</sup><sup>_m_)</sup> := _Za_ +1 _,m−a_ + _Zm−a,a_ +1 + _Da_<sup>(</sup><sup>_m_</sup> +1<sup>):</sup> 

-  **Odd** _m_ = 2 _k −_ 1 **(** 1 _≤ k ≤ ℓ_ **):** Anchor _Pk−_ 1 _,k_ := _Zk,k_ ; sweep down _Pa,m−a_ := RHS _a_<sup>(</sup><sup>_m_)</sup> _− Pa_ +1 _,m−a−_ 1 ( _a_ = _k −_ 2 _, . . . , a_ min) and up _Pa,m−a_ := RHS<sup>(</sup> _a_<sup>_m_</sup> _−_<sup>)</sup> 1<sup>_−Pa−_1</sup><sup>_,m−a_+1(</sup><sup>_a_=</sup><sup>_k, . . . , a_max).</sup> 

-  **Even** _m_ = 2 _k < ℓ_ **:** Anchor _Pm,_ 0 := _Zm_ +1 _,_ 0 + _Z_ 0 _,m_ +1; sweep down for _a_ = _m −_ 1 _, . . . ,_ 0. 

-  **Even** _m_ = 2 _k ≥ ℓ_ **:** Anchor _Pk,k_ := _ϕk_ ; sweep down ( _a_ = _k −_ 1 _, . . . , a_ min) and up ( _a_ = _k_ + 1 _, . . . , a_ max). 

20 

Write _Sℓ_ ( _Z_ ) := _Sℓ_ ( _Z,_ 0) and _Rℓ_ ( _Z_ ) := _Tℓ_ ( _Sℓ_ ( _Z_ )) _− Z_ . 

**Lemma 13** (Anti-Diagonal Preimage Residual Identity) **.** _For any ℓ ≥_ 2 _, Z ∈_ Q<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> _, and ϕ ∈_ Q<sup>_ℓ_+1</sup> _, the matrix P_ = _Sℓ_ ( _Z, ϕ_ ) _satisfies_ ( _Tℓ_ ( _P_ ) _− Z_ )0 _,_ 0 = _−Z_ 0 _,_ 0 _,_ ( _Tℓ_ ( _P_ ) _− Z_ )2 _r,_ 0 = _P_ 2 _r−_ 1 _,_ 0 _−_ ( _Z_ 2 _r,_ 0 + _Z_ 0 _,_ 2 _r_ ) _for_ 1 _≤ r ≤⌊ℓ/_ 2 _⌋, and_ 



<!-- Start of picture text -->
(︁ Tℓ ( P )  − Z )︁ i,j = 0 ∀ ( i, j ) ∈/ {︁(2 r,  0) : 0  ≤ r ≤⌊ℓ/ 2 ⌋ }︁ .<br><!-- End of picture text -->

_Proof._ For ( _b, a_ ) on anti-diagonal _m_ = _a_ + _b_ , ( _Tℓ_ ( _P_ ) _− Z_ ) _b,a_ = ( _Pa,b − Pb,a_ ) _− Da_<sup>(</sup><sup>_m_)</sup> . We induct on _m_ = 0 _, . . . ,_ 2 _ℓ_ to show: (i) _m Pa,b − Pb,a_ = _Da_<sup>(</sup><sup>_m_)</sup> unless _a_ = 0 and _m_ = 2 _r_ is even; and (ii) _m Pa,b_ + _Pb−_ 1 _,a_ +1 = _Za_ +1 _,b_ + _Zb,a_ +1 for _a < ℓ, b ≥_ 1. For _m_ = 0, ( _Tℓ_ ( _P_ ) _− Z_ )0 _,_ 0 = _−Z_ 0 _,_ 0. For _m ≥_ 1, (ii) _m−_ 1 gives _Da_<sup>(</sup><sup>_m_)</sup> + _Db_<sup>(</sup><sup>_m_)</sup> = 0 for _a, b ≥_ 1, and subtracting _Pb−_ 1 _,a_ +1 + _Pb,a_ = RHS<sup>(</sup> _b_<sup>_m_</sup> _−_ 1<sup>)from</sup> _Pa,b_ + _Pa_ +1 _,b−_ 1 = RHS _a_<sup>(</sup><sup>_m_)</sup> gives 



<!-- Start of picture text -->
( Pa,b − Pb,a ) + ( Pa +1 ,b− 1  − Pb− 1 ,a +1) =  Da ( m +1 ) − D b ( m ) . (7)<br><!-- End of picture text -->

For odd _m_ = 2 _k −_ 1, _Pk−_ 1 _,k_ = _Zk,k_ gives _Pk,k−_ 1 _− Pk−_ 1 _,k_ = _Dk_<sup>(</sup><sup>_m_)</sup> (and _D_ 0<sup>(</sup><sup>_m_)</sup> + _Dm_<sup>(</sup><sup>_m_)</sup> = 0 when = _m ≤ ℓ_ ), so inducting outward via (7) proves (i) _m_ for all ( _a, b_ ). For even _m_ = 2 _k_ , _Dk_<sup>(2</sup><sup>_k_)</sup> _Zk,k − Pk−_ 1 _,k_ = 0 = _Pk,k − Pk,k_ gives (i)2 _k_ for _a, b ≥_ 1; when 2 _k ≤ ℓ_ , ( _a, b_ ) = (0 _,_ 2 _k_ ) in (7) gives _P_ 2 _k,_ 0 _− P_ 0 _,_ 2 _k_ = _D_ 2<sup>(2</sup> _k_<sup>_k_)</sup> = _Z_ 0 _,_ 2 _k_ , leaving ( _Tℓ_ ( _P_ ) _− Z_ )2 _k,_ 0 = _−Z_ 0 _,_ 2 _k − D_ 0<sup>(2</sup><sup>_k_)</sup> = _P_ 2 _k−_ 1 _,_ 0 _−_ ( _Z_ 2 _k,_ 0 + _Z_ 0 _,_ 2 _k_ ). Finally, _Pa_ +1 _,b−_ 1 = _Pb−_ 1 _,a_ +1 + _Da_<sup>(</sup><sup>_m_</sup> +1<sup>)from(i)</sup><sup>_m_yields(ii)</sup><sup>_m_.</sup> 

**Lemma 14** (Division-Free Integrality and Norm Bound for _Sℓ_ ) **.** _For any ℓ ≥_ 2 _, if Z ∈_ Z<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> _and ϕ ∈_ Z<sup>_ℓ_+1</sup> _, then Sℓ_ ( _Z, ϕ_ ) _∈_ Z<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> _. Moreover, for all Z ∈_ Q<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> _and ϕ ∈_ Q<sup>_ℓ_+1</sup> _, ∥Sℓ_ ( _Z, ϕ_ ) _∥_ max _≤_ (4 _ℓ_ + 4)<sup>2</sup><sup>_ℓ_+1</sup> ( _∥ϕ∥∞_ + _∥Z∥_ max) _._ 

_Proof._ Integrality is immediate since Definition 7 uses only addition and subtraction. With _B_ := _∥ϕ∥∞_ + _∥Z∥_ max and _Mm_ := max _a_ + _b_ = _m |Pa,b|_ ( _M−_ 1 := 0), we have _|Da_<sup>(</sup><sup>_m_</sup> +1<sup>)</sup><sup>_|≤B_+</sup><sup>_Mm−_1and</sup> _|_ RHS _a_<sup>(</sup><sup>_m_)</sup> _| ≤_ 3 _B_ + _Mm−_ 1. Each anti-diagonal has anchor _≤_ 2 _B_ and at most _ℓ_ sweep steps, so _Mm ≤_ 2 _B_ + _ℓ_ (3 _B_ + _Mm−_ 1) _≤_ (4 _ℓ_ + 4)<sup>_m_+1</sup> _B_ by induction on _m ≤_ 2 _ℓ_ . **Lemma 15** (Kernel Uniqueness and Left-Inverse Recovery for _Tℓ_ ) **.** _Let ℓ ≥_ 2 _. If D ∈_ Q<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> _satisfies_ ( _Tℓ_ ( _D_ )) _i,j_ = 0 _outside {_ (2 _r,_ 0) : 0 _≤ r ≤⌊ℓ/_ 2 _⌋} and Dk,k_ = 0 _for ⌈ℓ/_ 2 _⌉≤ k ≤ ℓ, then D_ = 0 _. Consequently, for every A ∈_ Q<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> _and ϕA_ := ( _Ak,k_ **1** [ _k ≥⌈ℓ/_ 2 _⌉_ ])<sup>_ℓ_</sup> _k_ =0<sup>_,wehave_</sup> _Sℓ_ (︁ _Tℓ_ ( _A_ ) _, ϕA_ )︁ = _A._ 

_Proof._ We induct on _m_ = _a_ + _b ∈{_ 0 _, . . . ,_ 2 _ℓ}_ . Assuming _D_ = 0 on anti-diagonals _< m_ : (1) for _a ≥_ 1, ( _Tℓ_ ( _D_ )) _b,a_ = _Da,b − Db,a_ + _Db−_ 1 _,a_ = 0 gives _Da,b_ = _Db,a_ ; (2) for _a < ℓ, b ≥_ 1, 0 = ( _Tℓ_ ( _D_ )) _a_ +1 _,b_ +( _Tℓ_ ( _D_ )) _b,a_ +1 = _Da,b_ + _Db−_ 1 _,a_ +1 = _Da,b_ + _Da_ +1 _,b−_ 1; and (3) the anchor on anti-diagonal _m_ vanishes ( _Dk−_ 1 _,k_ = ( _Tℓ_ ( _D_ )) _k,k_ = 0 for _m_ = 2 _k −_ 1; _Dm,_ 0 = ( _Tℓ_ ( _D_ )) _m_ +1 _,_ 0 + ( _Tℓ_ ( _D_ ))0 _,m_ +1 = 0 for _m_ = 2 _k < ℓ_ ; and _Dk,k_ = 0 for _m_ = 2 _k ≥ ℓ_ ). Thus _D_ = 0 on anti-diagonal _m_ . Applying this to _D_ := _Sℓ_ ( _Tℓ_ ( _A_ ) _, ϕA_ ) _− A_ via Lemma 13 yields _Sℓ_ ( _Tℓ_ ( _A_ ) _, ϕA_ ) = _A_ . 

**Lemma 16** (Unit-Pivot Triangular Solvability of the Cokernel Functional _Rℓ_ ) **.** _Let ℓ ≥_ 2 _. For any r_ 2 = (0 _,_ 1 _, r_ 2 _,_ 2 _, . . . , r_ 2 _,ℓ_ )<sup>_⊤_</sup> _∈_ Q<sup>_ℓ_+1</sup> _and_ 1 _≤ r ≤⌊ℓ/_ 2 _⌋, the linear functional s ↦→Rℓ_ ( _r_ 2 _s_<sup>_⊤_</sup> )2 _r,_ 0 _on s_ = ( _s_ 0 _, . . . , sℓ_ )<sup>_⊤_</sup> _∈_ Q<sup>_ℓ_+1</sup> _satisfies_ 



<!-- Start of picture text -->
2 r− 2<br>Rℓ ( r 2 s ⊤ )2 r, 0 =  s 2 r− 1 + ∑︂ sj Rℓ (︁ r 2 e ˜ ⊤ j )︁2 r, 0 .<br>j =0<br><!-- End of picture text -->

21 

_Proof._ For _Z_ = _r_ 2 _e_ ˜<sup>_⊤_</sup> _j_<sup>and</sup><sup>_P_:=</sup><sup>_Sℓ_(</sup><sup>_Z,_0),</sup><sup>_r_2</sup><sup>_,_0=0implies</sup><sup>_Z_issupportedon</sup><sup>_a≥_1</sup><sup>_, b_=</sup><sup>_j_(anti-</sup> diagonals _≥ j_ +1), and for _j ≥_ 2 _r −_ 1 _≥_ 1, Lemma 13 gives _Rℓ_ ( _Z_ )2 _r,_ 0 = _P_ 2 _r−_ 1 _,_ 0. Since anti-diagonal _m_ of _P_ depends only on anti-diagonals _≤ m_ + 1 of _Z_ : for _j ≥_ 2 _r_ , _Z_ = 0 on anti-diagonals _≤_ 2 _r_ , so _P_ 2 _r−_ 1 _,_ 0 = 0; for _j_ = 2 _r −_ 1, _Z_ = 0 on anti-diagonals _≤_ 2 _r −_ 1 (so _P_ = 0 on anti-diagonals _≤_ 2 _r −_ 2 and _Da_<sup>(2</sup><sup>_r−_1)</sup> = 0) and on anti-diagonal 2 _r_ the unique nonzero entry is _Z_ 1 _,_ 2 _r−_ 1 = 1, which sweeps up odd anti-diagonal 2 _r −_ 1 to _P_ 2 _r−_ 1 _,_ 0 = 1. 

## **5 Base Game** _M_ 1 **and Stage-by-Stage Construction of** _Mℓ_ 

We now construct the core skew-symmetric games _Mℓ ∈_ Q<sup>_n_</sup> _ℓ_<sup>_◦×n◦_</sup> _ℓ_ inductively for _ℓ_ = 1 _, . . . , d_ , together with their cumulative action-count and utility basis matrices _X_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_, U_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_∈_Q</sup><sup>_n_</sup> _ℓ_<sup>_◦×_(</sup><sup>_ℓ_+2)</sup> (whose rows are 1-indexed by _i ∈_ [ _n_<sup>_◦_</sup> _ℓ_<sup>] with</sup><sup>_U_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b,_ 0 _,_ :<sup>:=</sup><sup>_e_</sup> 1<sup>_⊤U_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>, and whose columns are 0-indexed</sup> by 0 _≤ c ≤ ℓ_ + 1). Rather than stating the entire recursive construction as a single monolithic block, we present each stage alongside the lemma establishing its algebraic properties. 

### **5.1 The Base Game** _M_ 1 =<sup><u>1</u></sup> 2<sup>_A_rps</sup><sup>**anditsModulo-2Lattice**</sup><sup>_L_1</sup> 

At the base level _ℓ_ = 1, we use the scaled Rock-Paper-Scissors matrix _M_ 1 = <u>12</u><sup>_A_rps.</sup> Starting from _U_ 9 _K_ 2 = ( _K, −_ 2 _K, K_ )<sup>_⊤_</sup> , single-player FP cycles through strategies 1 _→_ 2 _→_ 3 for durations 6 _K_ + 1 _,_ 6 _K_ + 3 _,_ 6 _K_ + 5 to reach 9( _K_ + 1)<sup>2</sup> . We index the start of macro-cycle _K ≥_ 1 at round _t_ start( _K_ ) = 9 _K_<sup>2</sup> +2 (2 steps into Phase 1), where Strategy 1 is already the strictly unique maximizer. **Definition 8** (Base Game _M_ 1 and Cumulative Basis Matrices) **.** At level _ℓ_ = 1, set _n_<sup>_◦_</sup> 1<sup>:=3,</sup> _k_ 0(1) := 1, _D_ 1 := 2, and define 



<!-- Start of picture text -->
M 1 := 1 ⎛ 01 − 01 − 11⎞ X (1) ⎛66 −− 119 37⎞ U (1) ⎛00 − 12 − 31⎞<br>2 A rps := 1 2 cum ,b := cum ,b :=<br>− 1 1 0 6 − 7 1 0 1 − 2<br>⎝ ⎠ , ⎝ ⎠ , ⎝ ⎠ .<br><!-- End of picture text -->

**Lemma 17** (Base Game Three-Phase Cycle 9 _K_<sup>2</sup> _→_ 9( _K_ + 1)<sup>2</sup> ) **.** _Under single-player FP on M_ 1 _initialized at U_ 0 = 0 _∈_ Q<sup>3</sup> _, for every integer K ≥_ 1 _we have X_ 9 _K_ 2 = (3 _K_<sup>2</sup> _−_ 2 _K,_ 3 _K_<sup>2</sup> _,_ 3 _K_<sup>2</sup> + 2 _K_ )<sup>_⊤_</sup> _and U_ 9 _K_ 2 = _M_ 1 _X_ 9 _K_ 2 = ( _K, −_ 2 _K, K_ )<sup>_⊤_</sup> _, and between_ 9 _K_<sup>2</sup> _and_ 9( _K_ + 1)<sup>2</sup> _the dynamic plays Strategy_ 1 _for_ 6 _K_ + 1 _steps, Strategy_ 2 _for_ 6 _K_ + 3 _steps, and Strategy_ 3 _for_ 6 _K_ + 5 _steps._ 

_Proof._ We induct on _K ≥_ 1. For _K_ = 1, direct evaluation from _X_ 0 = _U_ 0 = 0 gives: Round 1 plays _i_ 1 = 1 by tie-breaking ( _U_ 1 = (0 _,_ 1 _/_ 2 _, −_ 1 _/_ 2)<sup>_⊤_</sup> ); Rounds 2–4 play _i_ 2 = _i_ 3 = _i_ 4 = 2 ( _U_ 3 = ( _−_ 1 _,_ 1 _/_ 2 _,_ 1 _/_ 2)<sup>_⊤_</sup> broken lexicographically via 2 _<_ 3, reaching _X_ 4 = (1 _,_ 3 _,_ 0)<sup>_⊤_</sup> , _U_ 4 = ( _−_ 3 _/_ 2 _,_ 1 _/_ 2 _,_ 1)<sup>_⊤_</sup> ); and Rounds 5–9 play _i_ 5 = _· · ·_ = _i_ 9 = 3, reaching _X_ 9 = (1 _,_ 3 _,_ 5)<sup>_⊤_</sup> and _U_ 9 = (1 _, −_ 2 _,_ 1)<sup>_⊤_</sup> . 

For the step 9 _K_<sup>2</sup> _→_ 9( _K_ +1)<sup>2</sup> : (i) in Phase 1 (0 _≤ τ ≤_ 6 _K_ +1), adding _M_ 1 _e_ 1 = (0 _,_ 1 _/_ 2 _, −_ 1 _/_ 2)<sup>_⊤_</sup> per step gives _U_ 9 _K_ 2+ _τ_ = ( _K, −_ 2 _K_ + _τ/_ 2 _, K − τ/_ 2)<sup>_⊤_</sup> , so Strategy 1 wins the _{_ 1 _,_ 3 _}_ tie at _τ_ = 0, is the strictly unique maximizer for 1 _≤ τ ≤_ 6 _K −_ 1, and wins the _{_ 1 _,_ 2 _}_ tie at _τ_ = 6 _K_ , reaching _U_ 9 _K_ 2+6 _K_ +1 = ( _K, K_ + 1 _/_ 2 _, −_ 2 _K −_ 1 _/_ 2)<sup>_⊤_</sup> ; (ii) in Phase 2 (0 _≤ s ≤_ 6 _K_ + 3), adding _M_ 1 _e_ 2 = ( _−_ 1 _/_ 2 _,_ 0 _,_ 1 _/_ 2)<sup>_⊤_</sup> gives _U_ 9 _K_ 2+6 _K_ +1+ _s_ = ( _K − s/_ 2 _, K_ + 1 _/_ 2 _, −_ 2 _K −_ 1 _/_ 2 + _s/_ 2)<sup>_⊤_</sup> , where Strategy 2 is strictly unique for 0 _≤ s ≤_ 6 _K_ + 1 and wins the _{_ 2 _,_ 3 _}_ tie at _s_ = 6 _K_ + 2; (iii) in Phase 3 (0 _≤ s ≤_ 6 _K_ + 5), adding _M_ 1 _e_ 3 = (1 _/_ 2 _, −_ 1 _/_ 2 _,_ 0)<sup>_⊤_</sup> gives _U_ 9 _K_ 2+12 _K_ +4+ _s_ = ( _−_ 2 _K −_ 3 _/_ 2 + _s/_ 2 _, K_ + 1 _/_ 2 _− s/_ 2 _, K_ + 1)<sup>_⊤_</sup> , where Strategy 3 is strictly unique for 0 _≤ s ≤_ 6 _K_ + 4, reaching _X_ 9( _K_ +1)2 = _X_ 9 _K_ 2 + (6 _K_ + 1 _,_ 6 _K_ + 3 _,_ 6 _K_ + 5)<sup>_⊤_</sup> and _U_ 9( _K_ +1)2 = ( _K_ + 1 _, −_ 2( _K_ + 1) _, K_ + 1)<sup>_⊤_</sup> . 

22 

**Lemma 18** (Base Game Start-of-Cycle Basis Form and +2 Handover Steps) **.** _Under single-player FP on M_ 1 _initialized at U_ 0 = 0 _, for every K ≥_ 1 _and t_ start( _K_ ) := 9 _K_<sup>2</sup> + 2 _,_ 



<!-- Start of picture text -->
Xt start( K ) =  X cum (1) ,b⃗ K∗, 2 , Ut start( K ) =  M 1 Xt start( K ) =  U cum (1) ,b⃗ K∗, 2 = ( K, − 2 K  + 1 , K − 1) ⊤.<br><!-- End of picture text -->

_Moreover, for t ∈{t_ start( _K_ ) _,_ 9 _K_<sup>2</sup> + 3 _, t_ end( _K_ ) _} where t_ end( _K_ ) := 9 _K_<sup>2</sup> + 4 _, Strategy_ 1 _is the strictly unique maximizer of Ut, reaching Xt_ end( _K_ ) = _Xt_ start( _K_ ) + 2 _e_ 1 _and Ut_ end( _K_ ) = ( _K, −_ 2 _K_ + 2 _, K −_ 2)<sup>_⊤_</sup> _._ 

_Proof._ Since _K ≥_ 1 implies 6 _K −_ 1 _≥_ 5, the steps _τ ∈{_ 2 _,_ 3 _,_ 4 _}_ of Phase 1 in Lemma 17 all lie in _{_ 1 _, . . . ,_ 6 _K −_ 1 _}_ , where Strategy 1 is the strictly unique maximizer of _U_ 9 _K_ 2+ _τ_ . Evaluating Phase 1 at _τ_ = 2 and _τ_ = 4 gives _Xt_ start( _K_ ) = (3 _K_<sup>2</sup> _−_ 2 _K_ + 2 _,_ 3 _K_<sup>2</sup> _,_ 3 _K_<sup>2</sup> + 2 _K_ )<sup>_⊤_</sup> , _Ut_ start( _K_ ) = ( _K, −_ 2 _K_ + 1 _, K −_ 1)<sup>_⊤_</sup> , _Xt_ end( _K_ ) = _Xt_ start( _K_ ) + 2 _e_ 1, and _Ut_ end( _K_ ) = ( _K, −_ 2 _K_ + 2 _, K −_ 2)<sup>_⊤_</sup> . Finally, since _b_<sup>(2)</sup> 1<sup>(</sup><sup>_K_)</sup><sup>_−b_(2)</sup> 2<sup>(</sup><sup>_K_)=</sup><sup>_K_and2</sup><sup>_b_(2)</sup> 0<sup>(</sup><sup>_K_)</sup><sup>_−_3</sup><sup>_b_</sup> 1<sup>(2)(</sup><sup>_K_) +</sup><sup>_b_(2)</sup> 2<sup>(</sup><sup>_K_)=</sup><sup>_K_2,directmultiplicationgives</sup> _X_ cum<sup>(1)</sup> _,b⃗_<sup>_K∗,_2=</sup><sup>_Xt_</sup> start<sup>(</sup><sup>_K_)and</sup><sup>_U_</sup> cum<sup>(1)</sup> _,b⃗_<sup>_K∗,_2=</sup><sup>_Ut_</sup> start<sup>(</sup><sup>_K_).</sup> 

**Lemma 19** (Base Modulo-2 Lattice Invariant _L_ 1) **.** _We have M_ 1<sup>_⊤_=</sup><sup>_−M_1</sup><sup>_,U_</sup> cum<sup>(1)</sup> _,b_<sup>=</sup><sup>_M_1</sup><sup>_X_</sup> cum<sup>(1)</sup> _,b_<sup>_,_</sup> _X_ cum<sup>(1)</sup> _,b,_ : _,_ 0<sup>=(6</sup><sup>_,_6</sup><sup>_,_6)</sup><sup>_⊤∈_Z</sup> _≥_<sup>3</sup> 0<sup>_with_</sup><sup>**1**</sup> 3<sup>_⊤X_</sup> cum<sup>(1)</sup> _,b,_ : _,_ 0<sup>=18</sup><sup>_,U_</sup> cum<sup>(1)</sup> _,b,_ : _,_ 0<sup>=0</sup><sup>_,andU_</sup> cum<sup>(1)</sup> _,b,_ 0 _,_ :<sup>=(0</sup><sup>_,_1</sup><sup>_, −_1)</sup><sup>_∈_</sup> Z<sup>1</sup><sup>_×_3</sup> _. Moreover, for the modulo-_ 2 _sublattice L_ 1 := _{x ∈_ Z<sup>3</sup> : _x_ 1 _≡ x_ 2 _≡ x_ 3 (mod 2) _}, both_ 2 _e_ 1 _and every column of X_ cum<sup>(1)</sup> _,b_<sup>_lieinL_1</sup><sup>_,andu⊤M_1</sup><sup>_v∈_Z</sup><sup>_forallu, v∈L_1</sup><sup>_._</sup> 

_Proof._ Direct inspection verifies the matrix identities. Modulo 2, the columns of _X_ cum<sup>(1)</sup> _,b_<sup>are</sup> (0 _,_ 0 _,_ 0)<sup>_⊤_</sup> _,_ (1 _,_ 1 _,_ 1)<sup>_⊤_</sup> _,_ (1 _,_ 1 _,_ 1)<sup>_⊤_</sup> _∈L_ 1, and 2 _e_ 1 = (2 _,_ 0 _,_ 0)<sup>_⊤_</sup> _∈L_ 1. For any _v ∈L_ 1, _v_ 1 _≡ v_ 2 _≡ v_ 3 (mod 2) implies that _v_ 3 _− v_ 2 _, v_ 1 _− v_ 3 _, v_ 2 _− v_ 1 are even, so _M_ 1 _v_ =<sup><u>1</u></sup> 2<sup>(</sup><sup>_v_3</sup><sup>_−v_2</sup><sup>_, v_1</sup><sup>_−v_3</sup><sup>_, v_2</sup><sup>_−v_1)</sup><sup>_⊤∈_Z3</sup> and _u_<sup>_⊤_</sup> _M_ 1 _v ∈_ Z for all _u, v ∈L_ 1. 

### **5.2 Core Level Invariants and Stage 1: Phase A Matrices and Target Shift** 

To construct level _ℓ ≥_ 2 from level _ℓ −_ 1 (with _n_ := _n_<sup>_◦_</sup> _ℓ−_ 1<sup>and</sup><sup>_m_:=</sup><sup>_mℓ_:= 4</sup><sup>_ℓ_+ 5),wefirststatethe</sup> inductive algebraic invariants satisfied by level _ℓ −_ 1 (established for _ℓ −_ 1 = 1 by Lemma 19). **Definition 9** (Core Level Invariants) **.** Level _ℓ−_ 1 _≥_ 1 satisfies the _core level invariants_ with integral sublattice _Lℓ−_ 1 _⊂_ Z<sup>_n_</sup> if: (i) _Mℓ_<sup>_⊤_</sup> _−_ 1<sup>=</sup><sup>_−Mℓ−_1,both2</sup><sup>_e_1andeverycolumnof</sup><sup>_X_</sup> cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b_<sup>liein</sup><sup>_Lℓ−_1,and</sup> _u_<sup>_⊤_</sup> _Mℓ−_ 1 _v ∈_ Z for all _u, v ∈Lℓ−_ 1; (ii) _k_ 0( _ℓ −_ 1) _, Dℓ−_ 1 _∈_ Z _≥_ 1 and _X_ cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b,_ : _,_ 0<sup>_∈_Z</sup> _≥_<sup>_n_</sup> 0<sup>with</sup><sup>**1**</sup> _n_<sup>_⊤X_</sup> cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b,_ : _,_ 0<sup>_≥_</sup> 18; and (iii) _U_ cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b,_ : _,_ 0<sup>= 0,</sup><sup>_U_</sup> cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b,_ 0 _,_ :<sup>_∈_Z1</sup><sup>_×_(</sup><sup>_ℓ_+1)starts with (0</sup><sup>_,_1), and</sup><sup>_U_</sup> cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b_<sup>_−Mℓ−_1</sup><sup>_X_</sup> cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b_<sup>vanishes</sup> in columns 0 _, . . . , ℓ −_ 1. 

In Stage 1 of the level- _ℓ_ construction, we define the polynomial basis matrices for Phase A (which runs _Mℓ−_ 1 from cycle _K_ init = _k_ 0( _ℓ −_ 1) to _k_ + _B_ 0 plus 2 steps of Strategy 1), along with the uniform inner utility shift ∆<sup>_⊤_</sup> _b⃗_<sup>_k∗,ℓ_andthetargetinnerresetmatrixRHS1</sup><sup>_,b_.</sup> 

**Definition 10** (Stage 1: Phase A Matrices and Target Shift Vectors) **.** Given level _ℓ −_ 1 _≥_ 1 ( _n_ = _n_<sup>_◦_</sup> _ℓ−_ 1<sup>),set</sup><sup>_K_init:=</sup><sup>_k_0(</sup><sup>_ℓ−_1),</sup><sup>_B_0:=</sup><sup>_K_init + 20,</sup><sup>_S_0</sup><sup>_,b_:=</sup><sup>_S_</sup> 0<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_K_init),and</sup><sup>_S_1</sup><sup>_,b_:=</sup><sup>_S_</sup> 1<sup>(</sup><sup>_ℓ_</sup> _,b_<sup>)(</sup><sup>_B_0).Define</sup> _Q_ 0 _,b, Q_ 1 _,b, Qb, U_ 0 _,b, U_ 1 _,b,_ RHS1 _,b ∈_ Q<sup>_n×_(</sup><sup>_ℓ_+1)</sup> , ∆<sup>˜︁</sup> _b,_ ∆ _b, µb, r_ 2 _,b, τA,b ∈_ Q<sup>_ℓ_+1</sup> , and _Z_ 0 _,b ∈_ Q<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> 

23 



<!-- Start of picture text -->
(writing U 1 ,b, 0 , : :=  e ⊤ 1 U 1 ,b and U 0 ,b, 0 , : :=  e⊤ 1 U 0 ,b ) by<br>Q 0 ,b :=  X cum ( ℓ− 1) ,b S 0 ,b, Q 1 ,b :=  X cum ( ℓ− 1) ,b S 1 ,b  + 2 e 1 e ˜ ℓ ⊤, Qb :=  Q 1 ,b − Q 0 ,b,<br>U 0 ,b :=  U cum ( ℓ− 1) ,b S 0 ,b, U 1 ,b :=  U cum ( ℓ− 1) ,b S 1 ,b  + 2 Mℓ− 1 e 1 e ˜ ℓ ⊤,<br>∆˜︁ b := ( U 1 ,b, 0 , :  − U 0 ,b, 0 , : Cb ( ℓ )) ⊤ + ˜ eℓ, µb :=  U 1 ⊤ ,b, 0 , : , RHS1 ,b :=  1 n ∆ ˜︁ b ⊤ +  U 0 ,bC b ( ℓ ) − U 1 ,b,<br>∆ b,r := (︁( C inv ( ℓ ) ,b ) ⊤ ∆˜︁ b )︁ r +1 (0  ≤ r < ℓ ) , ∆ b,ℓ := 0 , r 2 ,b :=  Jℓ ⊤ +1 (∆ b +  µb ) ,<br>τA,b :=  Qb ⊤ 1 n, Z 0 ,b :=  Q ⊤ b RHS1 ,b.<br><!-- End of picture text -->

**Lemma 20** (Phase A Lattice Membership, Leading Duration, and Shift Identity) **.** _Assume level ℓ −_ 1 _≥_ 1 _satisfies Definition 9. Then every column of Q_ 0 _,b, Q_ 1 _,b, Qb lies in Lℓ−_ 1 _, τA,b ∈_ Z<sup>_ℓ_+1</sup> _with τA,b,_ 0 = **1** _n_<sup>_⊤X_</sup> cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b,_ : _,_ 0<sup>_≥_18</sup><sup>_,U_0</sup><sup>_,bC_</sup> _b_<sup>(</sup><sup>_ℓ_)</sup> = _U_ 0 _,b, U_ 1 _,b − U_ 0 _,b_ = _Mℓ−_ 1 _Qb, and_ RHS1 _,b_ = **1** _n_ ∆<sup>˜︁</sup> _b_<sup>_⊤−Mℓ−_1</sup><sup>_Qb._</sup> _Moreover,_ ∆<sup>˜︁</sup> _b,_ ∆ _b, µb, r_ 2 _,b ∈_ Z<sup>_ℓ_+1</sup> _and Z_ 0 _,b ∈_ Z<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> _with_ ∆<sup>˜︁</sup> _b,_ 0 = _µb,_ 0 = _r_ 2 _,b,_ 0 = _Z_ 0 _,b,_ 0 _,_ 0 = 0 _,_ ∆˜︁ _b,_ 1 = ∆ _b,_ 0 = _µb,_ 1 = _r_ 2 _,b,_ 1 = 1 _, and_ 



<!-- Start of picture text -->
(︁ C inv ( ℓ ) ,b )︁ ⊤ (∆ b  +  µb ) + ˜ eℓ = ∆ b  +  U 0 ⊤,b, 0 , : . (8)<br><!-- End of picture text -->

_Proof._ Since _S_ 0 _,b, S_ 1 _,b_ are integer matrices and 2 _e_ 1 and every column of _X_ cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b_<sup>liein</sup><sup>_Lℓ−_1,every</sup> column of _Q_ 0 _,b, Q_ 1 _,b, Qb_ lies in _Lℓ−_ 1 and _Qb,_ : _,_ 0 = _X_ cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b,_ : _,_ 0<sup>_∈_Z</sup> _≥_<sup>_n_</sup> 0<sup>hassum</sup><sup>_τA,b,_0</sup><sup>_≥_18.Since</sup><sup>_S_0</sup><sup>_,b_</sup> is supported in column _ℓ_ where row _ℓ_ of _Cb_<sup>(</sup><sup>_ℓ_)</sup> _− Iℓ_ +1 is zero, _U_ 0 _,bCb_<sup>(</sup><sup>_ℓ_)</sup> = _U_ 0 _,b_ . Because _U_ cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b_<sup>_−_</sup> _Mℓ−_ 1 _X_<sup>(</sup><sup>_ℓ−_1)</sup> cum _,b_<sup>vanishesincolumns0</sup><sup>_, . . . , ℓ−_1whilerow</sup><sup>_ℓ_of</sup><sup>_S_1</sup><sup>_,b −S_0</sup><sup>_,b_iszero,</sup><sup>_U_1</sup><sup>_,b −U_0</sup><sup>_,b_=</sup><sup>_Mℓ−_1</sup><sup>_Qb_</sup> and RHS1 _,b_ = **1** _n_ ∆<sup>˜︁</sup> _b_<sup>_⊤−Mℓ−_1</sup><sup>_Qb_.Since(</sup><sup>_Mℓ−_1)1</sup><sup>_,_1=0and</sup><sup>_U_</sup> cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b,_ 0 _,_ :<sup>_∈_Z1</sup><sup>_×_(</sup><sup>_ℓ_+1)startswith(0</sup><sup>_,_1),</sup> _µb_ = _U_ 1<sup>_⊤_</sup> _,b,_ 0 _,_ :<sup>_∈_Z</sup><sup>_ℓ_+1 starts with (0</sup><sup>_,_1) while</sup><sup>_U_</sup> 0<sup>_⊤_</sup> _,b,_ 0 _,_ :<sup>is supported in coordinate</sup><sup>_ℓ≥_2, giving the leading</sup> entries of ∆<sup>˜︁</sup> _b,_ ∆ _b, µb, r_ 2 _,b_ . Using _Jℓ_<sup>_⊤_</sup> +1<sup>∆</sup><sup>_b_=(</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>)</sup><sup>_⊤_∆˜︁</sup><sup>_b_=(</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>)</sup><sup>_⊤µb −U_</sup> 0<sup>_⊤_</sup> _,b,_ 0 _,_ :<sup>+ ˜</sup><sup>_eℓ_and</sup><sup>_J_</sup> _ℓ_<sup>_⊤_</sup> +1<sup>∆</sup><sup>_b_=</sup> ∆ _b −_ ( _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>)</sup><sup>_⊤_∆</sup><sup>_b_yields(8).Finally,forany</sup><sup>_uM∈Lℓ−_1,</sup><sup>_u_</sup> _M_<sup>_⊤_RHS1</sup><sup>_,b_=(</sup><sup>_u⊤_</sup> _M_<sup>**1**</sup><sup>_n_)∆˜︁</sup> _b_<sup>_⊤−u_</sup> _M_<sup>_⊤Mℓ−_1</sup><sup>_Qb∈_</sup> Z<sup>1</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> , so _Z_ 0 _,b_ = _Q_<sup>_⊤_</sup> _b_<sup>RHS1</sup><sup>_,b∈_Z(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)with</sup><sup>_Z_0</sup><sup>_,b,_0</sup><sup>_,_0=</sup><sup>_−Q⊤_</sup> _b,_ : _,_ 0<sup>_Mℓ−_1</sup><sup>_Qb,_:</sup><sup>_,_0= 0.</sup> 

### **5.3 Stage 2: Cokernel-Canceling Column Sums** _s_ **and Coupling Matrix** _B_<sup>(</sup><sup>_ℓ_)</sup> 

At level _ℓ ≥_ 2, we partition the _m_ = 4 _ℓ_ + 5 helper indices _j ∈{_ 0 _, . . . ,_ 4 _ℓ_ + 4 _}_ into six blocks _{_ 0 _, A_ 1 _, B_ idx _, A_ 2 _, A_ 3 _,_ last _}_ as summarized in Table 4. In Stage 2, we choose the helper column-sum vector _s ∈_ Z<sup>_ℓ_+1</sup> via the triangular formula of Lemma 16 so that _Z_ full = _Z_ 0 _,b_ + _r_ 2 _,bs_<sup>_⊤_</sup> lies in the image of _Tℓ_ , and we define the coupling matrix _B_<sup>(</sup><sup>_ℓ_)</sup> so that _B_<sup>(</sup><sup>_ℓ_)</sup> _Y_ trial = RHS1 _,b_ . 

**Definition 11** (Stage 2: Cokernel-Canceling Column Sums _s_ and Coupling Matrix _B_<sup>(</sup><sup>_ℓ_)</sup> ) **.** Set _cA_ 1 := _cA_ 3 := 200, and define _η_ 0 _,_ Φ _, s_ 0 _,_ target _, cA_ 2 _, s_ 0 by 



<!-- Start of picture text -->
η 0 := 2 + 1000( ℓ + 1) , Φ := 2 τA,b, 0 η 0 ,<br>(︃⌊︃ |Z 0 ,b, 12 , 0 τ  + A,b, Z 00 ,b, 0 , 1 | ⌋︃ )︃<br>s 0 , target := 7 2 Φ  − ( Z 0 ,b, 1 , 0 +  Z 0 ,b, 0 , 1) , cA 2 := 2 + 1 ,<br>(︃⌊︃ s 0 , target  − 2 η 02(  −ℓ (+ 1) ℓ + 1)( cA 1 +  cA 3) ⌋︃ )︃<br><!-- End of picture text -->

_s_ 0 := 2 _η_ 0 + ( _ℓ_ + 1)( _cA_ 1 + _cA_ 2 + _cA_ 3) _._ 

Set _s_ 2 _r_ := 401 for 1 _≤ r ≤⌊ℓ/_ 2 _⌋_ (and _sℓ_ := 401 if _ℓ_ is odd). For _r_ = 1 _, . . . , ⌊ℓ/_ 2 _⌋_ sequentially, define _s_<sup>(</sup><sup>_r−_1)</sup> _∈_ Q<sup>_ℓ_+1</sup> by _s_<sup>(</sup> _j_<sup>_r−_1)</sup> := _sj_ **1** [ _j <_ 2 _r−_ 1 or _j_ is even], and set _s_ 2 _r−_ 1 := _−Rℓ_ (︁ _Z_ 0 _,b_ + _r_ 2 _,b_ ( _s_<sup>(</sup><sup>_r−_1)</sup> )<sup>_⊤_)︁</sup> 2 _r,_ 0<sup>.</sup> 

24 

|**Block**|**Indices** _j_|**Size**|**Coupling** _B_<sup>(</sup><sup>_ℓ_)</sup><br>:_,_block|**Basis** _Y_ <sup>(</sup><sup>_ℓ_)</sup><br>block_,_:|**Role in Phase B**|
|---|---|---|---|---|---|
|Row 0|_{_0_}_|1|_−_2**1**_n_|(_η_0_, y_0_,_1_, . . . , y_0_,ℓ_)|Entry trigger & uniform inner<br>suppression|
|Block _A_1<br>|_{_1_, . . . , ℓ_+ 1_}_<br>|_ℓ_+ 1|0|200_Y_basis(_ℓ, M_)|Positive-cone<br>bridge<br>from<br>Row 0 to _B_idx_, A_2_, A_3|
|Block _B_ (_B_idx)|_{ℓ_+ 1 +_r}_<sup>_ℓ_</sup><br>_r_=1|_ℓ_|RHS1_,b,_:_,r −_2(_y_last_,r −y_0_,r_)**1**_n_|_YB_ = (0_ℓ×_1 _| Iℓ_)|Exact degree-(_ℓ−r_) inner util-<br>ity reset (1_≤r ≤ℓ_)|
|Block _A_2|_{_2_ℓ_+ 2_, . . . ,_3_ℓ_+ 2_} _|_ℓ_+ 1|0|_cA_2_Y_basis(_ℓ, M_)|Preimage solver block (_P_21 =<br>_Sℓ_(_Z_rem_, ϕ_))|
|Block _A_3|_{_3_ℓ_+ 3_, . . . ,_4_ℓ_+ 3_} _|_ℓ_+ 1|0|200_Y_basis(_ℓ, M_)|Residual<br>absorber<br>(_P_31<br>=<br>_S_1_−P_21_, P_32 =_S_3_−P_31)|
|Row last|_{_4_ℓ_+ 4_}_|1|+2**1**_n_|(_η_0_, y_last_,_1_, . . . , y_last_,ℓ_)|Exit<br>ramp<br>restoring<br>inner<br>strategies|



Table 4: Partition of the _mℓ_ = 4 _ℓ_ + 5 helper strategies _j ∈{_ 0 _, . . . ,_ 4 _ℓ_ + 4 _}_ at level _ℓ ≥_ 2 into six functional blocks. 

For 1 _≤ r ≤ ℓ_ , set _y_ 0 _,r_ := _⌊_ ( _sr −_ 1) _/_ 2 _⌋_ and _y_ last _,r_ := ( _sr −_ 1) _− y_ 0 _,r_ . Partition _{_ 0 _, . . . , m −_ 1 _}_ as in Table 4, and define _B_<sup>(</sup><sup>_ℓ_)</sup> _∈_ Q<sup>_n×m_</sup> , _W ∈_ Q<sup>_m×_(</sup><sup>_ℓ_+1)</sup> , and _cB ∈_ Q by 



<!-- Start of picture text -->
B ( ℓ ) B ( ℓ ) B ( ℓ )<br>: , 0 :=  − 2 1 n, : , last := +2 1 n, : ,j := 0 ( j ∈ A 1  ∪ A 2  ∪ A 3) ,<br>B ( ℓ )<br>: ,ℓ +1+ r := RHS1 ,b, : ,r − 2( y last ,r − y 0 ,r ) 1 n (1  ≤ r ≤ ℓ ) ,<br>W := ( B ( ℓ ) ) ⊤ Qb  +  1 mr 2 ⊤ ,b , cB := 2(︁ ⌊∥B : ( ,B ℓ ) idx ∥ max ⌋ + 1 )︁ ⌊τA,b, 0 ⌋ + 100 .<br><!-- End of picture text -->

**Lemma 21** (Integrality of _s, W_ , Cokernel Vanishing, and Exact Inner Coupling) **.** _Assume level ℓ −_ 1 _≥_ 1 _satisfies Definition 9. Then cA_ 2 _∈_ Z _≥_ 2 _, s ∈_ Z<sup>_ℓ_+1</sup> _, W ∈_ Z<sup>_m×_(</sup><sup>_ℓ_+1)</sup> _, and Z_ full := _Z_ 0 _,b_ + _r_ 2 _,bs_<sup>_⊤_</sup> _∈_ Z<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> _satisfies Tℓ_ ( _Sℓ_ ( _Z_ full _,_ 0)) = _Z_ full _. Moreover, for any M_ trial _≥_ 1 _, the matrix Y_ trial _∈_ Q<sup>_m×_(</sup><sup>_ℓ_+1)</sup> _with rows Y_ trial _,_ 0 _,_ : := ( _η_ 0 _, y_ 0 _,_ 1 _, . . . , y_ 0 _,ℓ_ ) _, Y_ trial _,B_ idx _,_ : := _YB_ := (0 _ℓ×_ 1 _| Iℓ_ ) _, Y_ trial _,_ last _,_ : := ( _η_ 0 _, y_ last _,_ 1 _, . . . , y_ last _,ℓ_ ) _, and Y_ trial _,Ai,_ : := _cAiY_ basis( _ℓ, M_ trial) _(i ∈{_ 1 _,_ 2 _,_ 3 _}) satisfies_ **1** _m_<sup>_⊤Y_trial=</sup><sup>_s⊤and_</sup> _B_<sup>(</sup><sup>_ℓ_)</sup> _Y_ trial = RHS1 _,b._ 

_Proof._ Since _s_ 0 _,_ target _≥_ 2<sup><u>7</u>Φ</sup><sup>_−_Φ =</sup><sup><u>5</u></sup> 2<sup>Φ</sup><sup>_>_2</sup><sup>_η_0+400(</sup><sup>_ℓ_+1), we have</sup><sup>_cA_2</sup><sup>_∈_Z</sup><sup>_≥_2.Since</sup><sup>_Z_0</sup><sup>_,b∈_Z(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> and _r_ 2 _,b ∈_ Z<sup>_ℓ_+1</sup> with ( _r_ 2 _,b,_ 0 _, r_ 2 _,b,_ 1) = (0 _,_ 1) by Lemma 20, Lemma 14 gives _s ∈_ Z<sup>_ℓ_+1</sup> , so _y_ 0 _,r, y_ last _,r ∈_ Z and _W_ = ( _B_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _Qb_ + **1** _mr_ 2<sup>_⊤_</sup> _,b_<sup>_∈_Z</sup><sup>_m×_(</sup><sup>_ℓ_+1)by the lattice bilinear invariant on</sup><sup>_Qb_.By Lemma 16 and</sup> linearity of _Rℓ_ , for each 1 _≤ r ≤⌊ℓ/_ 2 _⌋_ we have _Rℓ_ ( _Z_ full)2 _r,_ 0 = _Rℓ_ ( _Z_ 0 _,b_ + _r_ 2 _,b_ ( _s_<sup>(</sup><sup>_r−_1)</sup> )<sup>_⊤_</sup> )2 _r,_ 0 + _s_ 2 _r−_ 1 = 0, while _Z_ full _,_ 0 _,_ 0 = _Z_ 0 _,b,_ 0 _,_ 0 = 0, so _Tℓ_ ( _Sℓ_ ( _Z_ full _,_ 0)) = _Z_ full by Lemma 13. Finally, summing the rows of _Y_ trial via **1**<sup>_⊤_</sup> _ℓ_ +1<sup>_Y_basis(</sup><sup>_ℓ, M_trial)=(</sup><sup>_ℓ_+ 1)˜</sup><sup>_e_</sup> 0<sup>_⊤_(Lemma11)gives</sup><sup>**1**</sup> _m_<sup>_⊤Y_trial=</sup><sup>_s⊤_;incolumn0,</sup> ( _B_<sup>(</sup><sup>_ℓ_)</sup> _Y_ trial): _,_ 0 = _−_ 2 _η_ 0 **1** _n_ + 2 _η_ 0 **1** _n_ = 0 = RHS1 _,b,_ : _,_ 0 (as ∆<sup>˜︁</sup> _b,_ 0 = 0 and _Mℓ−_ 1 _Qb,_ : _,_ 0 = _U_ cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b,_ : _,_ 0<sup>= 0),and</sup> in column 1 _≤ r ≤ ℓ_ , ( _B_<sup>(</sup><sup>_ℓ_)</sup> _Y_ trial): _,r_ = _−_ 2 _y_ 0 _,r_ **1** _n_ + _B_ :<sup>(</sup> _,ℓ_<sup>_ℓ_)</sup> +1+ _r_<sup>+ 2</sup><sup>_y_last</sup><sup>_,r_</sup><sup>**1**</sup><sup>_n_= RHS1</sup><sup>_,b,_:</sup><sup>_,r_.</sup> 

### **5.4 Stage 3: Two-Stage Cone Solver** SolveL **for** ( _Y_<sup>(</sup><sup>_ℓ_)</sup> _, L_<sup>(</sup><sup>_ℓ_)</sup> ) 

In Stage 3, we solve the helper shift-transpose equation _L_<sup>(</sup><sup>_ℓ_)</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup><sup>_W_.Wefirst</sup> fix the boundary blocks _L_ fixed on Row 0, Block _B_ idx, and Row last, and then solve the remaining equations on ( _A_ 1 _, A_ 2 _, A_ 3) via the preimage map _Sℓ_ ( _Z_ rem _, ϕ_ ) and dual inverses _UAi_ . Because the unperturbed contractions in SolveL(1 _,_ 0) are independent of _M_ trial, running SolveL(1 _,_ 0) first determines the cone width _M_ and subdiagonal perturbation _ϵ_ sub = _M_<sup>_−_3</sup> needed for SolveL( _M, ϵ_ sub). 

25 

**Definition 12** (Stage 3: Two-Stage Cone Solver SolveL for ( _Y_<sup>(</sup><sup>_ℓ_)</sup> _, L_<sup>(</sup><sup>_ℓ_)</sup> )) **.** Let _L_<sup>(0)</sup> _BB_<sup>_∈{_0</sup><sup>_,_1</sup><sup>_}ℓ×ℓ_have</sup> 1 on its first subdiagonal and 0 elsewhere, let _YB_ := (0 _ℓ×_ 1 _| Iℓ_ ), and set 



<!-- Start of picture text -->
RHS B :=  WB idx , :  − (︁ L (0) BB YB − ( L (0) BB ) ⊤YBC inv ( ℓ ) ,b )︁ +  cB 1 ℓe ˜ ⊤ 0 C inv ( ℓ ) ,b ∈ Q ℓ× ( ℓ +1) .<br><!-- End of picture text -->

For any _M_ trial _≥_ 1 and _ϵ_ trial _≥_ 0, define SolveL( _M_ trial _, ϵ_ trial) by forming _Y_ trial as in Lemma 21, setting _UAi_ := _cAi_ <u>1</u><sup>_U_basis(</sup><sup>_ℓ, M_trial),defining</sup><sup>_L_fixed</sup><sup>_∈_Q</sup><sup>_m×m_(withallunspecifiedblocks0)by</sup> 



<!-- Start of picture text -->
L fixed ,A 1 , 0 :=  −UA 1( Cb ( ℓ )) ⊤W ⊤ 0 , : , L fixed , last ,A 3 :=  W last , : UA ⊤ 3 ,<br>L fixed ,B idx ,A 1 := RHS BUA ⊤ 1 , L fixed ,A 2 ,B idx :=  cBUA 2 , : , 0 1 ℓ ⊤,<br>L fixed ,B idx ,B idx :=  L (0) BB , L fixed ,Ai,Ai :=  ϵ trial Jℓ ⊤ +1 ( i ∈{ 1 ,  2 ,  3 } ) ,<br><!-- End of picture text -->

and defining _L_ out _∈_ Q<sup>_m×m_</sup> (agreeing with _L_ fixed outside ( _A_ 2 _, A_ 1) _,_ ( _A_ 3 _, A_ 1) _,_ ( _A_ 3 _, A_ 2)) via 



<!-- Start of picture text -->
P fixed :=  Y trial ⊤ L fixed Y trial , W rem :=  W − (︁ L fixed Y trial  − L ⊤ fixed Y trial C inv ( ℓ ) ,b )︁ ,<br>S 1 :=  − ( Cb ( ℓ )) ⊤W ⊤ rem ,A 1 , : Y trial ,A 1 , : , S 3 :=  Y trial ⊤ ,A 3 , : W rem ,A 3 , : ,<br>Z rem :=  W rem ⊤ ,A 1 , : Y trial ,A 1 , : +  W ⊤ rem ,A 2 , : Y trial ,A 2 , : + ( C inv ( ℓ ) ,b ) ⊤S 3 ,<br>ϕk :=  − ( P fixed ,k,k  +  S 3 ,k,k ) 1 [ k ≥⌈ℓ/ 2 ⌉ ] (0  ≤ k ≤ ℓ ) ,<br>P 21 :=  Sℓ ( Z rem , ϕ ) , P 31 :=  S 1  − P 21 , P 32 :=  S 3  − P 31 ,<br>L out ,Ai,Aj :=  UAiPijUAj ⊤ (︁( i, j )  ∈{ (2 ,  1) ,  (3 ,  1) ,  (3 ,  2) } )︁ .<br><!-- End of picture text -->

First run SolveL(1 _,_ 0) to obtain _P_ 21<sup>(0)</sup><sup>_, P_</sup> 31<sup>(0)</sup><sup>_, P_</sup> 32<sup>(0).Thenset</sup> 



<!-- Start of picture text -->
C 0 := ⌊︁max(︁ cB, ∥P 21 (0) ∥ 1 , ∥P 31  (0) ∥ 1 , ∥P 32  (0) ∥ 1 , ∥W ∥ 1 , ∥ RHS B∥ 1 )︁⌋︁ + 1 ,<br>C max :=  C 0 + (4 ℓ + 4) 2 ℓ +2 ( ℓ + 1) 2 ( cA 2 1 +  c 2 A 2 +  c 2 A 3 ) , M := 100( ℓ + 1) 4 C max , ϵ sub :=  M − 3 ,<br><!-- End of picture text -->

and run SolveL( _M, ϵ_ sub) to obtain _Y_<sup>(</sup><sup>_ℓ_)</sup> := _Y_ trial and _L_<sup>(</sup><sup>_ℓ_)</sup> := _L_ out. 

**Lemma 22** ( _M_ trial-Independence and Integrality of Unperturbed Contractions) **.** _Assume level ℓ −_ 1 _≥_ 1 _satisfies Definition 9. Then_ RHS _B ∈_ Z<sup>_ℓ×_(</sup><sup>_ℓ_+1)</sup> _, and in_ SolveL( _M_ trial _,_ 0) _, the matrices P_ fixed<sup>(0)</sup><sup>_, S_</sup> 1<sup>(0)</sup><sup>_, S_</sup> 3<sup>(0)</sup><sup>_, Z_</sup> rem<sup>(0)</sup><sup>_, P_</sup> 21<sup>(0)</sup><sup>_, P_</sup> 31<sup>(0)</sup><sup>_, P_</sup> 32<sup>(0)</sup><sup>_∈_Z(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup><sup>_areindependentofM_trial</sup><sup>_,soC_max</sup><sup>_, M∈_Z</sup><sup>_>_0</sup> _and Y_<sup>(</sup><sup>_ℓ_)</sup> _∈_ Z<sup>_m×_(</sup><sup>_ℓ_+1)</sup> _._ 

_Proof._ Since _W ∈_ Z<sup>_m×_(</sup><sup>_ℓ_+1)</sup> by Lemma 21 and _cB ∈_ Z, we have RHS _B ∈_ Z<sup>_ℓ×_(</sup><sup>_ℓ_+1)</sup> . In SolveL( _M_ trial _,_ 0), since _WAi,_ : = **1** _ℓ_ +1 _r_ 2<sup>_⊤_</sup> _,b_<sup>,</sup><sup>_Y_</sup> trial<sup>_⊤_</sup> _,Ai,_ :<sup>_UAi_=</sup><sup>_Iℓ_+1,and</sup><sup>**1**</sup> _ℓ_<sup>_⊤_</sup> +1<sup>_Y_trial</sup><sup>_,A_</sup> _i_<sup>_,_:=</sup><sup>_cAi_(</sup><sup>_ℓ_+1)˜</sup><sup>_e_</sup> 0<sup>_⊤_</sup> (Lemma 11), block contraction gives the _M_ trial-independent integer expressions 



<!-- Start of picture text -->
P fixed (0) =  − ( C b ( ℓ )) ⊤W ⊤ 0 , : Y trial , 0 , : +  Y trial ⊤ , last , : W last , : +  Y B ⊤ (︁ L (0) BB YB + RHS B )︁ +  cBe ˜0 1 ⊤ ℓ YB,<br>W rem (0) ⊤ ,A 1 , : Y trial ,A 1 , : =  cA 1( ℓ + 1) r 2 ,be ˜ 0 ⊤ +  Y trial ⊤ , 0 , : W 0 , : C b ( ℓ ) + ( C inv ( ℓ ) ,b ) ⊤Y B ⊤ RHS B,<br>W rem (0) ⊤ ,A 2 , : Y trial ,A 2 , : =  cA 2( ℓ + 1) r 2 ,be ˜ 0 ⊤ − cBY B ⊤ 1 ℓe ˜ ⊤ 0 ,<br>S 3 (0) =  cA 3( ℓ + 1)˜ e 0 r 2 ⊤ ,b +  W ⊤ last , : Y trial , last , : C inv ( ℓ ) ,b .<br>Thus P fixed (0) , S 1 (0) , S 3 (0) , Z rem (0) ∈ Z( ℓ +1) × ( ℓ +1), and Lemma 14 gives P  (0) 21 , P 31  (0) , P 32  (0) ∈ Z( ℓ +1) × ( ℓ +1), so<br>C max , M ∈ Z > 0 and Y ( ℓ ) ∈ Z m× ( ℓ +1) .<br><!-- End of picture text -->

26 

**Lemma 23** (Helper Shift-Transpose Solution and Perturbation Invariance of _P_ full) **.** _Assume level ℓ −_ 1 _≥_ 1 _satisfies Definition 9. Then_ ( _Y_<sup>(</sup><sup>_ℓ_)</sup> _, L_<sup>(</sup><sup>_ℓ_)</sup> ) _satisfies the helper shift-transpose equation L_<sup>(</sup><sup>_ℓ_)</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup><sup>_W,andthecompressedquadraticformP_full:= (</sup><sup>_Y_(</sup><sup>_ℓ_))</sup><sup>_⊤L_(</sup><sup>_ℓ_)</sup><sup>_Y_(</sup><sup>_ℓ_)</sup><sup>_satis-_</sup> _fies the exact_ ( _M, ϵ_ sub) _-invariance_ 



<!-- Start of picture text -->
P full =  P fixed +  S 3 +  P 21 =  Sℓ ( Z full ,  0) =  P fixed (0) +  S 3 (0) +  P 21 (0) ∈ Z( ℓ +1) × ( ℓ +1) .<br><!-- End of picture text -->

_In particular, with_ ∆ _P_ fixed := _P_ fixed _− P_ fixed<sup>(0)</sup><sup>_,_∆</sup><sup>_S_1:=</sup><sup>_S_1</sup><sup>_−S_</sup> 1<sup>(0)</sup><sup>_,and_∆</sup><sup>_S_3:=</sup><sup>_S_3</sup><sup>_−S_</sup> 3<sup>(0)</sup><sup>_,wehave_</sup> _P_ 21 _− P_ 21<sup>(0)=</sup><sup>_−_∆</sup><sup>_P_fixed</sup><sup>_−_∆</sup><sup>_S_3</sup><sup>_,P_31</sup><sup>_−P_</sup> 31<sup>(0)= ∆</sup><sup>_S_1 +∆</sup><sup>_P_fixed +∆</sup><sup>_S_3</sup><sup>_,andP_32</sup><sup>_−P_</sup> 32<sup>(0)=</sup><sup>_−_∆</sup><sup>_S_1</sup><sup>_−_∆</sup><sup>_P_fixed</sup><sup>_._</sup> _Proof._ Since _UAi_<sup>_⊤Y_</sup> _A_<sup>(</sup><sup>_ℓ_</sup> _i_<sup>)</sup> _,_ :<sup>=</sup><sup>_Iℓ_+1,</sup><sup>_L_fixedsatisfiesRow0,Rowlast,andBlock</sup><sup>_B_idxof</sup><sup>_L_(</sup><sup>_ℓ_)</sup><sup>_Y_(</sup><sup>_ℓ_)</sup><sup>_−_</sup> ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup><sup>_W_,so</sup><sup>_W_remvanishesoutside</sup><sup>_A_1</sup><sup>_∪A_2</sup><sup>_∪A_3.Writing</sup><sup>_L_added:=</sup><sup>_L_(</sup><sup>_ℓ_)</sup><sup>_−L_fixed,the</sup> definitions _P_ 31 = _S_ 1 _− P_ 21 and _P_ 32 = _S_ 3 _− P_ 31 satisfy the _A_ 1 equation _−UA_ 1( _P_ 21<sup>_⊤_+</sup><sup>_P ⊤_</sup> 31<sup>)</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup> _W_ rem _,A_ 1 _,_ : and the _A_ 3 equation _UA_ 3( _P_ 31 + _P_ 32) = _W_ rem _,A_ 3 _,_ :, and reduce the _A_ 2 equation _UA_ 2( _P_ 21 _− P_ 32<sup>_⊤C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>)=</sup><sup>_W_rem</sup><sup>_,A_2</sup><sup>_,_:(uponmultiplyingby(</sup><sup>_Y_</sup> _A_<sup>(</sup><sup>_ℓ_</sup> 2<sup>)</sup> _,_ :<sup>)</sup><sup>_⊤_andtransposing)to</sup><sup>_Tℓ_(</sup><sup>_P_21)=</sup><sup>_Z_rem.Next,</sup> expanding _Tℓ_ ( _P_ fixed) and _Tℓ_ ( _S_ 3) gives 



<!-- Start of picture text -->
W ⊤ Y ( ℓ ) − W rem ⊤ Y ( ℓ ) =  Tℓ ( P fixed) and W rem ⊤ Y ( ℓ ) =  Z rem +  Tℓ ( S 3) ,<br><!-- End of picture text -->

so _Z_ rem + _Tℓ_ ( _P_ fixed + _S_ 3) = _W_<sup>_⊤_</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> = _Q_<sup>_⊤_</sup> _b_<sup>_B_(</sup><sup>_ℓ_)</sup><sup>_Y_(</sup><sup>_ℓ_)+</sup><sup>_r_2</sup><sup>_,b_</sup><sup>**1**</sup> _m_<sup>_⊤Y_(</sup><sup>_ℓ_)=</sup><sup>_Z_0</sup><sup>_,b_+</sup><sup>_r_2</sup><sup>_,bs⊤_=</sup><sup>_Z_fullby Lemma 21.</sup> Since _Tℓ_ ( _Sℓ_ ( _Z_ full _,_ 0)) = _Z_ full (Lemma 21), applying left-inverse recovery (Lemma 15) to _A_ := _Sℓ_ ( _Z_ full _,_ 0) _− P_ fixed _− S_ 3 (which has _Tℓ_ ( _A_ ) = _Z_ rem and diagonal _Ak,k_ = _ϕk_ for _k ≥⌈ℓ/_ 2 _⌉_ ) gives _P_ 21 = _Sℓ_ ( _Z_ rem _, ϕ_ ) = _A_ , so _Tℓ_ ( _P_ 21) = _Z_ rem and _P_ full = _P_ fixed + _S_ 3 + _P_ 21 = _Sℓ_ ( _Z_ full _,_ 0) _∈_ Z<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> . **Lemma 24** (Diagonal Dominance of _Pij_ and Positivity of Active Helper Blocks of _L_<sup>(</sup><sup>_ℓ_)</sup> ) **.** _Assume level ℓ −_ 1 _≥_ 1 _satisfies Definition 9. Then L_<sup>(</sup> _i,j_<sup>_ℓ_)=0</sup><sup>_fori≤j,L_(</sup> _i,j_<sup>_ℓ_)</sup><sup>_≥_0</sup><sup>_fori>j,thesevenactive_</sup> _off-diagonal blocks L_<sup>(</sup> _A_<sup>_ℓ_</sup> 1<sup>)</sup> _,_ 0<sup>_,L_(</sup> last<sup>_ℓ_)</sup> _,A_ 3<sup>_,L_</sup> _B_<sup>(</sup><sup>_ℓ_</sup> idx<sup>)</sup> _,A_ 1<sup>_,L_(</sup> _A_<sup>_ℓ_</sup> 2<sup>)</sup> _,B_ idx<sup>_,L_(</sup> _A_<sup>_ℓ_</sup> 2<sup>)</sup> _,A_ 1<sup>_,L_(</sup> _A_<sup>_ℓ_</sup> 3<sup>)</sup> _,A_ 1<sup>_,L_(</sup> _A_<sup>_ℓ_</sup> 3<sup>)</sup> _,A_ 2<sup>_areentrywisestrictly_</sup> _positive, and L_<sup>(</sup> _j_<sup>_ℓ_</sup> +1<sup>)</sup> _,j_<sup>_>_0</sup><sup>_forall_0</sup><sup>_≤j≤m −_2</sup><sup>_._</sup> _Proof._ By Definition 11, Φ = 2 _τA,b,_ 0 _η_ 0 _≥_ 72000( _ℓ_ + 1), and Π := _P_ full _,_ 0 _,_ 0 = _Sℓ_ ( _Z_ full _,_ 0)0 _,_ 0 = _Z_ 0 _,b,_ 1 _,_ 0+ _Z_ 0 _,b,_ 0 _,_ 1+ _s_ 0 _∈_ [<sup><u>7</u></sup> 2<sup>Φ</sup><sup>_,_</sup><sup><u>7</u></sup> 2<sup>Φ+2(</sup><sup>_ℓ_+1)]</sup><sup>_⊂_[3</sup><sup>_._4Φ</sup><sup>_,_3</sup><sup>_._6Φ].The contraction formulas of Lemma 22 give</sup> _P_ fixed<sup>(0)</sup> _,_ 0 _,_ 0<sup>= 2Φand</sup><sup>_S_</sup> 1<sup>(0)</sup> _,_ 0 _,_ 0<sup>=</sup><sup>_S_</sup> 3<sup>(0)</sup> _,_ 0 _,_ 0<sup>= Φ,so</sup><sup>_P_</sup> 21<sup>(0)</sup> _,_ 0 _,_ 0<sup>=</sup><sup>_P_</sup> 32<sup>(0)</sup> _,_ 0 _,_ 0<sup>= Π</sup><sup>_−_3Φ</sup><sup>_≥_0</sup><sup>_._4Φand</sup><sup>_P_</sup> 31<sup>(0)</sup> _,_ 0 _,_ 0<sup>= 4Φ</sup><sup>_−_Π</sup><sup>_≥_</sup> 0 _._ 4Φ. Turning on _ϵ_ sub = _M_<sup>_−_3</sup> adds ∆ _PAi_ := _ϵ_ sub( _YA_<sup>(</sup><sup>_ℓ_</sup> _i_<sup>)</sup> _,_ :<sup>)</sup><sup>_⊤J_</sup> _ℓ_<sup>_⊤_</sup> +1<sup>_Y_</sup> _A_<sup>(</sup><sup>_ℓ_</sup> _i_<sup>)</sup> _,_ :<sup>(</sup><sup>_∥_∆</sup><sup>_PAi∥_max</sup><sup>_≤ℓc_</sup> _Ai_<sup>2</sup><sup>_M−_1), shifting</sup> ∆ _P_ fixed =<sup>∑︁</sup> _i_<sup>3</sup> =1<sup>∆</sup><sup>_PAi_,∆</sup><sup>_S_3=</sup><sup>_−_∆</sup><sup>_PA_3 + ∆</sup><sup>_P ⊤_</sup> _A_ 3<sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>,and∆</sup><sup>_S_1= (</sup><sup>_C_</sup> _b_<sup>(</sup><sup>_ℓ_))</sup><sup>_⊤Tℓ_(∆</sup><sup>_PA_1).ByLemma23,</sup> _<u>A</u>_ <u>1</u><sup>+</sup><sup>_c_2</sup> _<u>A</u>_ <u>2</u><sup>+</sup><sup>_c_2</sup> _<u>A</u>_ <u>3</u><sup><u>)</u></sup> <u>1</u> this shifts _P_ 21 _, P_ 31 _, P_ 32 entrywise by at most<sup>4</sup><sup>_ℓ_</sup><sup><u>(</u></sup><sup>_ℓ_+1)(</sup><sup>_c_2</sup> _M <_ ( _ℓ_ +1)<sup>2,keeping</sup><sup>_Pij,_0</sup><sup>_,_0</sup><sup>_≥_0</sup><sup>_._3Φ</sup> and _∥Pij∥_ 1 _≤ C_ max. Since _−_ ( _Cb_<sup>(</sup><sup>_ℓ_))</sup><sup>_⊤W ⊤_</sup> 0 _,_ :<sup>and</sup><sup>_W_</sup> last<sup>_⊤_</sup> _,_ :<sup>have0-thentry2</sup><sup>_τA,b,_0</sup><sup>_≥_36,eachrowof</sup> RHS _B_ has 0-th entry _WB_ idx _,r,_ 0 + _cB ≥_<sup><u>1</u></sup> 2<sup>_cB≥_50,and</sup><sup>_M_=100(</sup><sup>_ℓ_+ 1)4</sup><sup>_C_max,Lemma12implies</sup> that all seven active off-diagonal blocks of _L_<sup>(</sup><sup>_ℓ_)</sup> are strictly positive, while _L_<sup>(</sup> _B_<sup>_ℓ_</sup> idx<sup>)</sup> _,B_ idx<sup>=</sup><sup>_L_</sup> _BB_<sup>(0)and</sup> _L_<sup>(</sup> _A_<sup>_ℓ_</sup> _i_<sup>)</sup> _,Ai_<sup>=</sup><sup>_ϵ_sub</sup><sup>_J_</sup> _ℓ_<sup>_⊤_</sup> +1<sup>havepositivefirstsubdiagonals,giving</sup><sup>_L_(</sup> _j_<sup>_ℓ_</sup> +1<sup>)</sup> _,j_<sup>_>_0forall0</sup><sup>_≤j≤m −_2.</sup> 

### **5.5 Stage 4: Level-** _ℓ_ **Core Assembly** _Mℓ_ **and Top-Level Augmentation** _Ad_ 

In Stage 4, we assemble the core game _Mℓ_ , the staircase threshold matrix _Eb_ , the cumulative basis matrices _X_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>and</sup><sup>_U_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>,the common denominator</sup><sup>_Dℓ_,and the cycle threshold</sup><sup>_k_0(</sup><sup>_ℓ_),and prove</sup> that level _ℓ_ satisfies the core level invariants of Definition 9. At the target level _ℓ_ = _d_ , we apply the bootstrap augmentation of Definition 3 to obtain _Ad_ . 

27 

**Definition 13** (Stage 4: Level- _ℓ_ Core Assembly and Top-Level Augmentation _Ad_ ) **.** Set _n_<sup>_◦_</sup> _ℓ_<sup>:=</sup><sup>_n_+</sup><sup>_m_,</sup> define _Mℓ ∈_ Q<sup>_n_</sup> _ℓ_<sup>_◦×n◦_</sup> _ℓ_ by (1), and define _ϵ_ min _, ϵ_ 0 _, . . . , ϵm ∈_ Q and _Eb ∈_ Q<sup>_m×_(</sup><sup>_ℓ_+1)</sup> by 



<!-- Start of picture text -->
ϵ min := 1 ≤ min t≤m− 1 min(1 , L t,t ( ℓ ) − 1 ) , ϵr := ϵ 2 min m (1  ≤ r ≤ m − 1) ,<br>m− 1<br>ϵ 0 :=  ϵm := 1 2 (︂1  − ∑︂ ϵr )︂ , Eb,j, : := (∆ b  +  µb ) ⊤ + (︂ ϵ 0 +  j ϵ 2 min m )︂ e ˜ ⊤ ℓ (0  ≤ j ≤ m − 1) .<br>r =1<br><!-- End of picture text -->

Define the level- _ℓ_ cumulative basis matrices, common denominator _Dℓ_ , and cycle threshold _k_ 0( _ℓ_ ) by 



<!-- Start of picture text -->
0 n× 1 1 n ∆ ⊤ b +  U 0 ,b<br>X cum ( ℓ ) ,b := (︃ YQ ( b ℓ ) )︃ S sum ( ℓ ) + (︃ Q 00 ,bm 1 ×ℓ 1+1)︃ e ˜ ⊤ ℓ +1 , U cum ( ℓ ) ,b := (︄0 m× 1 (︁ Eb − ( L ( ℓ ) ) ⊤ Y ( ℓ ))︁ C inv ( ℓ ) ,b )︄ ,<br>Dℓ :=  Dℓ− 1  ·  4 mℓ ( cA 1 cA 2 cA 3( ℓ + 1) M ) 6 ,<br>.<br>k 0( ℓ ) := 4 ℓ 2 M + 4 ℓ 2 ⌊∥Y ( ℓ ) ∥ max ⌋ + 1000 ℓ 2 + 400 ℓ 2(︁ ⌊∥ ∆ b∥ 1 +  ∥U 1 ,b∥ 1 +  ∥U 0 ,b∥ 1 +  ∥W ∥ 1 ⌋ + 1)︁<br>Finally, at target level d ≥ 1, set nd := n ◦ d + 1 and U 0 ( d ) := U cum ( d ) ,b−−−−−→k 0( d ) ∗,d +1, and let ( Md, aug , Ad )<br>be the augmented bootstrap game of Definition 3 applied to ( Md, U 0 ( d ) , Dd ).<br><!-- End of picture text -->

**Lemma 25** (Closure of the Core Level Invariants at Level _ℓ_ ) **.** _For every integer ℓ ≥_ 2 _, the levelℓ objects of Definitions 10–13 satisfy the core level invariants of Definition 9 with the recursive integral lattice Lℓ_ := _Lℓ−_ 1 _⊕ Y_<sup>(</sup><sup>_ℓ_)</sup> (Z<sup>_ℓ_+1</sup> ) _⊂_ Z<sup>_n_</sup> _ℓ_<sup>_◦_</sup> _. Consequently, Lemmas 20–24 hold unconditionally for every ℓ ≥_ 2 _._ 

_Proof._ We induct on _ℓ ≥_ 2, with Lemma 19 providing the base case _ℓ −_ 1 = 1. Assume Definition 9 at level _ℓ −_ 1. Since _S_<sup>(</sup><sup>_ℓ_)</sup> sum<sup>isintegraland2</sup><sup>_e_</sup> 1<sup>andeverycolumnof</sup><sup>_Q_</sup> _b_<sup>_, Q_</sup> 0 _,b_<sup>liein</sup><sup>_L_</sup> _ℓ−_ 1<sup>,both2</sup><sup>_e_</sup> 1 and every column of _X_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>liein</sup><sup>_Lℓ_.Forany</sup><sup>_u_=(</sup><sup>_u_</sup> _M_<sup>_⊤, a⊤_(</sup><sup>_Y_(</sup><sup>_ℓ_))</sup><sup>_⊤_)</sup><sup>_⊤, v_=(</sup><sup>_v_</sup> _M_<sup>_⊤, b⊤_(</sup><sup>_Y_(</sup><sup>_ℓ_))</sup><sup>_⊤_)</sup><sup>_⊤∈Lℓ_</sup> ( _uM , vM ∈Lℓ−_ 1, _a, b ∈_ Z<sup>_ℓ_+1</sup> ), Lemmas 20–23 give 



<!-- Start of picture text -->
u ⊤ Mℓv =  u ⊤ M Mℓ− 1 vM + ( u⊤ M RHS1 ,b ) b − a⊤ ( v M ⊤ RHS1 ,b ) ⊤ +  a⊤ ( P full − P ⊤ full ) b ∈ Z .<br><!-- End of picture text -->

In columns 0 _≤ c ≤ ℓ_ , _S_ sum<sup>(</sup><sup>_ℓ_)equals</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>and</sup><sup>_e_˜</sup> _ℓ_<sup>_⊤_</sup> +1<sup>iszero,so</sup><sup>_X_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>equals</sup> (︁ _YQ_<sup>(</sup> _b_<sup>_ℓ_)</sup> _CC_ inv<sup>((</sup><sup>_ℓℓ_))</sup> _,b_ )︁. In the top inv _,b n_ rows, ( _Mℓ−_ 1 _Qb_ + _B_<sup>(</sup><sup>_ℓ_)</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> ) _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup><sup>**1**</sup><sup>_n_˜︁∆</sup> _b_<sup>_⊤C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup><sup>**1**</sup><sup>_n_∆</sup> _b_<sup>_⊤Jℓ_+1,matching(0</sup><sup>_n×_1</sup><sup>_|_</sup><sup>**1**</sup><sup>_n_∆</sup><sup>_⊤_</sup> _b_<sup>+</sup><sup>_U_0</sup><sup>_,b_)in</sup> columns 0 _≤ c ≤ ℓ_ . In the bottom _m_ rows, using _L_<sup>(</sup><sup>_ℓ_)</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> _−_ ( _B_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _Qb_ = **1** _mr_ 2<sup>_⊤_</sup> _,b_<sup>+ (</sup><sup>_L_(</sup><sup>_ℓ_))</sup><sup>_⊤Y_(</sup><sup>_ℓ_)</sup><sup>_C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>,</sup> _r_ 2<sup>_⊤_</sup> _,b_<sup>= (∆</sup><sup>_b_+</sup><sup>_µb_)</sup><sup>_⊤Jℓ_+1,</sup><sup>_Iℓ_+1</sup><sup>_−C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup><sup>_Jℓ_+1,and</sup><sup>_e_˜</sup> _ℓ_<sup>_⊤C_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_Jℓ_+1= 0,weobtain</sup> 



<!-- Start of picture text -->
(︁ − ( B ( ℓ ) ) ⊤ Qb  + ( L ( ℓ ) − ( L ( ℓ ) ) ⊤ ) Y ( ℓ ))︁ C inv ( ℓ ) ,b = (︁ 1 m (∆ b  +  µb ) ⊤ − ( L ( ℓ ) ) ⊤ Y ( ℓ ))︁ Jℓ +1 C inv ( ℓ ) ,b<br>= (︁ Eb − ( L ( ℓ ) ) ⊤ Y ( ℓ ))︁ C inv ( ℓ ) ,b Jℓ +1 ,<br><!-- End of picture text -->

matching the bottom _m_ rows of _U_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>incolumns0</sup><sup>_≤c≤ℓ_.Finally,</sup><sup>_X_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b,_ : _,_ 0<sup>=</sup> (︁ _QYb,_<sup>(</sup><sup>_ℓ_</sup> : _,_<sup>)</sup> 0 )︁ _∈_ Z _n≥_<sup>_◦_</sup> _ℓ_ 0 : _,_ 0 has sum _τA,b,_ 0 + _s_ 0 _≥_ 18, _U_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b,_ : _,_ 0<sup>=0,and</sup><sup>_U_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b,_ 0 _,_ :<sup>=(0</sup><sup>_,_(∆</sup><sup>_b_+</sup><sup>_U_</sup> 0<sup>_⊤_</sup> _,b,_ 0 _,_ :<sup>)</sup><sup>_⊤_)</sup><sup>_∈_Z1</sup><sup>_×_(</sup><sup>_ℓ_+2)startswith</sup> (0 _,_ 1). 

28 

## **6 Inductive Trajectory Analysis and Proofs of the Milestone Lemmas** 

### **6.1 Phase A Execution and Absence of Premature Helper Takeovers** 

We now analyze the single-player FP trajectory on _Mℓ_ across each macro-cycle _k ≥ k_ 0( _ℓ_ ) by inducting on _ℓ ≥_ 1. Along with the macro-cycle trajectory specification, we propagate the inductive _ceiling invariant_ that in each macro-cycle _k ≥ k_ 0( _ℓ_ ) of duration ∆ _tk_ := **1**<sup>_⊤_</sup> _n_<sup>_◦_</sup> _ℓ_<sup>_X_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>(</sup> _−−−−−→k_ + 1 _∗,ℓ_ +1 _− k∗,ℓ_ +1), starting at round _τ_ start( _k_ ) from _U_<sup>(</sup><sup>_ℓ_)</sup> ( _k_ ) := _U_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b⃗_<sup>_k∗,ℓ_+1,</sup> 



<!-- Start of picture text -->
U 1 ( ℓ )( k  + 1)  − U 1 ( ℓ )( k ) + 2  ≤ 2∆ tk,<br>(9)<br>U 1 ( ℓ )( k  + 1)  − max (︁ Uτ ◦ start , ( ℓ ) ( k )+ s )︁ i ≤ 2(∆ tk − s ) + 1 (0  ≤ s ≤ ∆ tk ) .<br>i∈ [ n ◦ ℓ ]<br><!-- End of picture text -->

Throughout Subsections 6.1–6.2, fix _ℓ ≥_ 2 and _k ≥ k_ 0( _ℓ_ ), write ∆ _ℓ_ ( _k_ ) := ∆<sup>_⊤_</sup> _b⃗_<sup>_k∗,ℓ_,</sup><sup>_E_(</sup><sup>_k′_):=</sup><sup>_Eb⃗k_</sup> _∗_<sup>_′_</sup> _,ℓ_<sup>,</sup> and _y_ ( _k_<sup>_′_</sup> ) := _Y_<sup>(</sup><sup>_ℓ_)</sup><sup>_⃗_</sup> _k∗_<sup>_′_</sup> _,ℓ_<sup>,andlet</sup><sup>_u_(</sup><sup>_τ_)</sup><sup>_∈_Q</sup><sup>_n_and</sup><sup>_w_(</sup><sup>_τ_)</sup><sup>_∈_Q</sup><sup>_m_denotetheinnerandhelperutility</sup> subvectors after _τ_ steps of single-player FP on _Mℓ_ initialized at _U_<sup>(</sup><sup>_ℓ_)</sup> ( _k_ ). **Lemma 26** (Helper Step-Count Positivity in Cycles _k −_ 1 and _k_ ) **.** _For every ℓ ≥_ 2 _, k ≥ k_ 0( _ℓ_ ) _, and k_<sup>_′_</sup> _∈{k −_ 1 _, k}, every helper_ 0 _≤ j ≤ m −_ 1 _has yj_ ( _k_<sup>_′_</sup> ) _∈_ Z _≥_ 1 _, and the airlock helpers satisfy y_ 0( _k_<sup>_′_</sup> ) _, y_ last( _k_<sup>_′_</sup> ) _≥_<sup><u>1</u></sup> 2<sup>_η_0</sup><sup>_b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k′_)</sup><sup>_._</sup> 

_Proof._ For _j_ = _ℓ_ + 1 + _r ∈ B_ idx (1 _≤ r ≤ ℓ_ ), _yj_ ( _k_<sup>_′_</sup> ) = _br_<sup>(</sup><sup>_ℓ_)(</sup><sup>_k′_)</sup><sup>_∈_Z</sup> _≥_ 1<sup>since</sup><sup>_k′≥_1.For</sup><sup>_j∈/B_</sup> idx<sup>,</sup> _Yj,_<sup>(</sup><sup>_ℓ_</sup> 0<sup>)</sup><sup>_≥_1(since</sup><sup>_η_0</sup><sup>_≥_10,</sup><sup>_cA_1=</sup><sup>_cA_3=200,and</sup><sup>_cA_2</sup><sup>_≥_2)and</sup><sup>_k′≥k_0(</sup><sup>_ℓ_)</sup><sup>_−_1</sup><sup>_≥_2</sup><sup>_ℓ_2</sup><sup>_∥Y_(</sup><sup>_ℓ_)</sup><sup>_∥_max</sup><sup>_≥_</sup> <u>∑</u> _ℓr_ ︁ =1<sup>_|Y_</sup> _<u>j,</u>_<sup>(</sup><sup>_ℓ_</sup> _r_<sup>)</sup><sup>_|_</sup> 2 _ℓ Y_<sup>(</sup><sup>_ℓ_)</sup> , so Lemma 10 gives _yj_ ( _k_<sup>_′_</sup> ) _≥_ 2<sup><u>1</u></sup><sup>_Y_</sup> _j,_<sup>(</sup><sup>_ℓ_</sup> 0<sup>)</sup><sup>_b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k′_)</sup><sup>_>_0.Since</sup><sup>_y_(</sup><sup>_k′_)</sup><sup>_∈_Z</sup><sup>_m_byLemma22,we</sup> _j,_ 0 have _yj_ ( _k_<sup>_′_</sup> ) _≥_ 1, and _y_ 0( _k_<sup>_′_</sup> ) _, y_ last( _k_<sup>_′_</sup> ) _≥_<sup><u>1</u></sup> 2<sup>_η_0</sup><sup>_b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k′_).</sup> 

**Lemma 27** (Initial Macro-Cycle Utilities and Phase A Handover Identity) **.** _Assume level ℓ −_ 1 _satisfies the macro-cycle trajectory specification. At τ_ = 0 _, U_<sup>(</sup><sup>_ℓ_)</sup> ( _k_ ) _splits into u_ (0) = ∆ _ℓ_ ( _k_ ) **1** _n_ + _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ init) _and w_ (0) = _E_ ( _k −_ 1) _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _y_ ( _k −_ 1) _, with strictly unique maximizer Strategy_ 1 _. Moreover, if only inner strategies play during_ 0 _≤ τ < τA_ ( _k_ ) := _τA,b_<sup>_⊤_</sup> _⃗_<sup>_k∗,ℓ,theinnersubgameexecutes_</sup> _cycles K_ init _, . . . , k_ + _B_ 0 _−_ 1 _of Mℓ−_ 1 _plus_ 2 _steps of Strategy_ 1 _(playing Strategy_ 1 _uniquely for τ ∈{_ 0 _,_ 1 _,_ 2 _}), reaching inner play Qb⃗k∗,ℓ ∈_ Z<sup>_n_</sup> _≥_ 0<sup>_and_</sup> 



<!-- Start of picture text -->
u (︁ τA ( k ))︁ = ∆ ℓ ( k ) 1 n  +  U 1 ,b⃗k∗,ℓ, w (︁ τA ( k ))︁ =  w (0)  − ( B ( ℓ ) ) ⊤ Qb⃗k∗,ℓ =  E ( k )  − L ( ℓ ) y ( k ) . (10)<br><!-- End of picture text -->

_Proof._ By Definition 13 and (0 _| Iℓ_ +1) _⃗k∗,ℓ_ +1 = _⃗k∗,ℓ_ , _u_ (0) = ∆ _ℓ_ ( _k_ ) **1** _n_ + _U_ 0 _,b⃗k∗,ℓ_ = ∆ _ℓ_ ( _k_ ) **1** _n_ + _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ init) and _w_ (0) = _E_ ( _k−_ 1) _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _y_ ( _k−_ 1). Multiplying (8) by _⃗k∗,ℓ_ gives (∆ _b_ + _µb_ )<sup>_⊤−−−−−→_</sup> _k −_ 1 _∗,ℓ_ + 1 = _u_ 1(0), so for every 0 _≤ j ≤ m −_ 1, 



<!-- Start of picture text -->
j m<br>wj (0)  ≤ Ej ( k − 1) =  u 1(0)  − 1 +  ϵ 0 + ∑︂ ϵr =  u 1(0)  − ∑︂ ϵr < u 1(0) (11)<br>r =1 r = j +1<br><!-- End of picture text -->

since ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _≥_ 0, _y_ ( _k −_ 1) _≥_ **1** _m_ , and _ϵr >_ 0; thus Strategy 1 is the unique maximizer at _τ_ = 0. When only inner strategies play for 0 _≤ τ < τA_ ( _k_ ), ( _u_ ( _τ_ ) _, w_ ( _τ_ )) = (∆ _ℓ_ ( _k_ ) **1** _n_ + _Uτ_<sup>_◦,_(</sup><sup>_ℓ−_1)</sup> _, w_ (0) _−_ ( _B_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _Xτ_<sup>_◦,_(</sup><sup>_ℓ−_1)</sup> ) tracks single-player FP on _Mℓ−_ 1 from _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ init), which by the level-( _ℓ −_ 1) 

29 

induction hypothesis runs _t_ sub := **1**<sup>_⊤_</sup> _n_<sup>_X_</sup> cum<sup>(</sup><sup>_ℓ−_1)</sup> _,b_<sup>(</sup> _−−−−−−−→k_ + _B_ 0 _∗,ℓ − −−−−−→K_ init _∗,ℓ_ ) steps to cycle _k_ + _B_ 0 plus 2 steps of Strategy 1 ( _τA_ ( _k_ ) = _t_ sub + 2), reaching _Xτ_<sup>_◦_</sup> _A_<sup>_,_(</sup> (<sup>_ℓ_</sup> _k_<sup>_−_</sup> )<sup>1)</sup> = _Qb⃗k∗,ℓ_ and _u_ ( _τA_ ( _k_ )) = ∆ _ℓ_ ( _k_ ) **1** _n_ + _U_ 1 _,b⃗k∗,ℓ_ . Finally, subtracting ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _Y_<sup>(</sup><sup>_ℓ_)</sup> _C_ inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup><sup>_L_(</sup><sup>_ℓ_)</sup><sup>_Y_(</sup><sup>_ℓ_)</sup><sup>_−_(</sup><sup>_B_(</sup><sup>_ℓ_))</sup><sup>_⊤Qb −_</sup><sup>**1**</sup><sup>_mr_</sup> 2<sup>_⊤_</sup> _,b_<sup>(Lemma23)from</sup><sup>_EbC_</sup> inv<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>=</sup> _Eb −_ **1** _mr_ 2<sup>_⊤_</sup> _,b_<sup>and multiplying by</sup><sup>_⃗k∗,ℓ_gives</sup><sup>_w_(0) =</sup><sup>_E_(</sup><sup>_k_)</sup><sup>_−L_(</sup><sup>_ℓ_)</sup><sup>_y_(</sup><sup>_k_)+(</sup><sup>_B_(</sup><sup>_ℓ_))</sup><sup>_⊤Qb⃗k∗,ℓ_,proving(10).</sup> 

**Lemma 28** (Absence of Premature Helper Takeovers During Phase A) **.** _Assume level ℓ−_ 1 _satisfies the macro-cycle trajectory specification and ceiling invariant_ (9) _. Then for all_ 0 _≤ τ < τA_ ( _k_ ) _and all_ 0 _≤ j ≤ m −_ 1 _, wj_ ( _τ_ ) _<_ max _i∈_ [ _n_ ] _ui_ ( _τ_ ) _, so Phase A executes uninterruptedly as in Lemma 27, and at τ_ = _τA_ ( _k_ ) _helper r_ 0 := _n_ + 1 _takes over as the strictly unique maximizer of the full utility vector at w_ 0( _τA_ ( _k_ )) = _E_ 0( _k_ ) _._ 

_Proof._ We check _wj_ ( _τ_ ) _<_ max _i∈_ [ _n_ ] _ui_ ( _τ_ ) for 0 _≤ τ < τA_ ( _k_ ) across the four helper groups: 

-  **Row** last **and Blocks** _A_ 1 _, A_ 2 _, A_ 3 **:** By (11) and Lemma 2, _w_ last( _τ_ ) = _Em−_ 1( _k −_ 1) _−_ 2 _τ < u_ 1(0) _≤_ max _i∈_ [ _n_ ] _ui_ ( _τ_ ), and for _j ∈ A_ 1 _∪ A_ 2 _∪ A_ 3, _wj_ ( _τ_ ) = _wj_ (0) _≤ Ej_ ( _k −_ 1) _< u_ 1(0) _≤_ max _i∈_ [ _n_ ] _ui_ ( _τ_ ). 

-  **Block** _B_ idx **:** Since ( _L_<sup>(</sup> _A_<sup>_ℓ_</sup> 2<sup>)</sup> _,B_ idx<sup>)</sup><sup>_⊤Y_</sup> _A_<sup>(</sup><sup>_ℓ_</sup> 2<sup>)</sup> _,_ :<sup>=</sup><sup>_cB_</sup><sup>**1**</sup><sup>_ℓe_˜</sup> 0<sup>_⊤_and</sup><sup>_b_(</sup> 0<sup>_ℓ_)(</sup><sup>_k −_1)</sup><sup>_≥_(1</sup><sup>_−_</sup> _k_<sup>_<u>ℓ</u>_)</sup><sup>_b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_)</sup><sup>_≥_</sup><sup><u>3</u></sup> 4<sup>_b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_),we</sup> have (( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> _y_ ( _k −_ 1)) _j ≥_<sup><u>3</u></sup> 4<sup>_cBb_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_).Conversely, 4</sup><sup>_τ_</sup> _A,b_<sup>_⊤_=</sup><sup>_W_last</sup><sup>_,_:</sup><sup>_−W_0</sup><sup>_,_:gives</sup><sup>_∥τA,b∥_1</sup><sup>_≤∥W∥_1</sup><sup>_≤_</sup> _<u>k</u>_ 

- 400 _ℓ_<sup>2,so</sup><sup>_τA_(</sup><sup>_k_)</sup><sup>_≤_</sup> 2<sup><u>3</u></sup><sup>_τA,b,_0</sup><sup>_b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_)(Lemma10)and</sup><sup>_−_((</sup><sup>_B_(</sup><sup>_ℓ_))</sup><sup>_⊤X_</sup> _τ_<sup>_◦,_(</sup><sup>_ℓ−_1)</sup> ) _j ≤∥B_ :<sup>(</sup> _,B_<sup>_ℓ_)</sup> idx<sup>_∥_max</sup><sup>_τA_(</sup><sup>_k_)</sup><sup>_<_</sup> 43<sup>_cBb_(</sup> 0<sup>_ℓ_)(</sup><sup>_k_)</sup><sup>_≤_((</sup><sup>_L_(</sup><sup>_ℓ_))</sup><sup>_⊤y_(</sup><sup>_k −_1))</sup><sup>_j_,giving</sup><sup>_wj_(</sup><sup>_τ_)</sup><sup>_< Ej_(</sup><sup>_k −_1)</sup><sup>_< u_1(0)</sup><sup>_≤_max</sup><sup>_i∈_[</sup><sup>_n_]</sup><sup>_ui_(</sup><sup>_τ_).</sup> 

-  **Row** 0 **:** By (10), _w_ 0( _τ_ ) = _E_ 0( _k_ ) _−_ 2( _τA_ ( _k_ ) _−τ_ ) = _u_ 1( _τA_ ( _k_ ))+ _ϵ_ 0 _−_ 2( _τA_ ( _k_ ) _−τ_ ) with _ϵ_ 0 _<_<sup><u>1</u></sup> 2<sup>.For</sup> _τ ∈{t_ sub _, t_ sub + 1 _}_ , max _i∈_ [ _n_ ] _ui_ ( _τ_ ) = _u_ 1( _τA_ ( _k_ )) and 2( _τA_ ( _k_ ) _− τ_ ) _≥_ 2 _> ϵ_ 0; for 0 _≤ τ ≤ t_ sub = _τA_ ( _k_ ) _−_ 2, telescoping (9) at level _ℓ −_ 1 gives _u_ 1( _τA_ ( _k_ )) _−_ max _i∈_ [ _n_ ] _ui_ ( _τ_ ) _≤_ 2( _t_ sub _− τ_ ) + 1 = 2( _τA_ ( _k_ ) _− τ_ ) _−_ 3 _<_ 2( _τA_ ( _k_ ) _− τ_ ) _− ϵ_ 0. Thus _w_ 0( _τ_ ) _<_ max _i∈_ [ _n_ ] _ui_ ( _τ_ ). 

At _τ_ = _τA_ ( _k_ ), _w_ 0( _τA_ ( _k_ )) = _E_ 0( _k_ ) = _u_ 1( _τA_ ( _k_ )) + _ϵ_ 0 _>_ max _i∈_ [ _n_ ] _ui_ ( _τA_ ( _k_ )) and _wj_ ( _τA_ ( _k_ )) _≤ Ej_ ( _k_ ) _− L_<sup>(</sup><sup>_ℓ_)</sup> _j,j−_ 1<sup>_yj−_1(</sup><sup>_k_)</sup><sup>_< E_0(</sup><sup>_k_)forall</sup><sup>_j≥_1,sohelper</sup><sup>_r_0isthestrictlyuniquemaximizer.</sup> 

### **6.2 Phase B Sequential Helper Cascade and Macro-Cycle Closure** 

Once helper _r_ 0 takes over at _τ_ = _τA_ ( _k_ ), the strictly lower-triangular matrix _L_<sup>(</sup><sup>_ℓ_)</sup> drives a sequential cascade through helpers _j_ = 0 _,_ 1 _, . . . , m −_ 1 at the rising thresholds _Ej_ ( _k_ ). During phases 0 _≤ j ≤ m −_ 2, Row 0’s initial suppression _−_ 2 _y_ 0( _k_ ) keeps all inner strategies well below _E_ 0( _k_ ); during the final phase _j_ = _m −_ 1, Row last’s +2 **1** _n_ coupling lifts the inner utilities back to _U_<sup>(</sup><sup>_ℓ_)</sup> ( _k_ + 1). 

**Lemma 29** (Phase B Sequential Helper Cascade Across Phases 0 _≤ j ≤ m −_ 2) **.** _Under the hypotheses of Lemma 28, let τ_<sup>(</sup><sup>_j_)</sup> := _τA_ ( _k_ ) +<sup>∑︁</sup><sup>_j_</sup> _q_<sup>_−_</sup> =0<sup>1</sup><sup>_yq_(</sup><sup>_k_)</sup><sup>_for_0</sup><sup>_≤j≤m.DuringeachHelperPhase_</sup> 0 _≤ j ≤ m −_ 2 _, for_ 0 _≤ s < yj_ ( _k_ ) _helper rj_ := _n_ + 1 + _j is the strictly unique maximizer of the full utility vector at constant utility wj_ ( _τ_<sup>(</sup><sup>_j_)</sup> + _s_ ) = _Ej_ ( _k_ ) _, and at s_ = _yj_ ( _k_ ) _helper rj_ +1 _takes over as the strictly unique maximizer at wj_ +1( _τ_<sup>(</sup><sup>_j_+1)</sup> ) = _Ej_ +1( _k_ ) _._ 

_Proof._ At _τ_ = _τ_<sup>(</sup><sup>_j_)</sup> + _s_ (0 _≤ s ≤ yj_ ( _k_ )) with cumulative helper play _y_ cur( _τ_ ) :=<sup>∑︁</sup><sup>_j_</sup> _q_<sup>_−_</sup> =0<sup>1</sup><sup>_yq_(</sup><sup>_k_)</sup><sup>_eq_+</sup> 0 = _B_<sup>(</sup><sup>_ℓ_)</sup> _y_ cur( _τ_ ) _sej_ , (10) and _Mℓ_ (︁ _y_ cur( _τ_ ) )︁ (︁ ( _L_<sup>(</sup><sup>_ℓ_)</sup> _−_ ( _L_<sup>(</sup><sup>_ℓ_)</sup> )<sup>_⊤_</sup> ) _y_ cur( _τ_ ) )︁ give _u_ ( _τ_ ) = ∆ _ℓ_ ( _k_ ) **1** _n_ + _U_ 1 _,b⃗k∗,ℓ_ + _B_<sup>(</sup><sup>_ℓ_)</sup> _y_ cur( _τ_ ) and 



<!-- Start of picture text -->
m− 1 m− 1<br>wq ( τ ) =  Eq ( k )  − ∑︂ L ( q,r ℓ ) (︁ yr ( k )  − y cur ,r ( τ ))︁ − ∑︂ L ( r,q ℓ ) y cur ,r ( τ ) . (12)<br>r =0 r =0<br><!-- End of picture text -->

30 

Since _L_<sup>(</sup><sup>_ℓ_)</sup> _q,r_<sup>=0for</sup><sup>_q≤r_,theactivehelper</sup><sup>_r_</sup> _j_<sup>has</sup><sup>_w_</sup> _j_<sup>(</sup><sup>_τ_)=</sup><sup>_E_</sup> _j_<sup>(</sup><sup>_k_)throughout0</sup><sup>_≤s≤y_</sup> _j_<sup>(</sup><sup>_k_).For</sup> 0 _≤ s < yj_ ( _k_ ): (i) earlier helpers _q < j_ have _wq_ ( _τ_ ) _≤ Eq_ ( _k_ ) _< Ej_ ( _k_ ) since _L_<sup>(</sup><sup>_ℓ_)</sup> _≥_ 0; (ii) the next helper _j_ + 1 has _wj_ +1( _τ_<sup>(</sup><sup>_j_)</sup> + _s_ ) = _Ej_ +1( _k_ ) _− L_<sup>(</sup> _j_<sup>_ℓ_</sup> +1<sup>)</sup> _,j_<sup>(</sup><sup>_yj_(</sup><sup>_k_)</sup><sup>_−s_)</sup><sup>_≤Ej_(</sup><sup>_k_) +</sup><sup>_ϵj_+1</sup><sup>_−ϵ_min</sup><sup>_<Ej_(</sup><sup>_k_),</sup> and reaches _Ej_ +1( _k_ ) _> Ej_ ( _k_ ) at _s_ = _yj_ ( _k_ ); (iii) later helpers _q > j_ + 1 have _wq_ ( _τ_ ) _≤ Eq_ ( _k_ ) _− L_<sup>(</sup><sup>_ℓ_)</sup> _q,q−_ 1<sup>_yq−_1(</sup><sup>_k_)</sup><sup>_≤E_0(</sup><sup>_k_)+</sup><sup>_q_</sup><sup>_<u>ϵ</u>_</sup> 2<sup><u>min</u></sup> _m_<sup>_−ϵ_min</sup><sup>_<E_0(</sup><sup>_k_)</sup><sup>_≤Ej_(</sup><sup>_k_);and(iv)forinnerstrategies</sup><sup>_i∈_[</sup><sup>_n_],</sup> ( _B_<sup>(</sup><sup>_ℓ_)</sup> _y_ cur( _τ_ )) _i_ = _−_ 2 _s ≤_ 0 during Phase 0 (ending at _−_ 2 _y_ 0( _k_ ) _≤−_ 10 _b_<sup>(</sup> 0<sup>_ℓ_)(</sup><sup>_k_)),whileduringphases</sup> 1 _≤ j ≤ m −_ 2 the Block- _B_ idx steps alter _ui_ by at most (4 _ℓ_ + 4) _M k_<sup>_<u>ℓ</u>b_</sup> 0<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_)</sup><sup>_≤_2</sup><sup>_b_(</sup> 0<sup>_ℓ_)(</sup><sup>_k_),keeping</sup> _ui_ ( _τ_ ) _≤ u_ 1( _τA_ ( _k_ )) = _E_ 0( _k_ ) _− ϵ_ 0 _< Ej_ ( _k_ ). 

**Lemma 30** (Exit Ramp in Helper Phase _m −_ 1 and Inductive Macro-Cycle Closure) **.** _For every integer ℓ ≥_ 1 _, under single-player FP on Mℓ initialized at U_<sup>(</sup><sup>_ℓ_)</sup> ( _k_ 0( _ℓ_ )) := _U_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b−−−−−→k_ 0( _ℓ_ ) _∗,ℓ_ +1 _, the ceiling invariant_ (9) _holds and (for ℓ ≥_ 2 _) every macro-cycle k ≥ k_ 0( _ℓ_ ) _executes Phase A (τA_ ( _k_ ) _steps) followed by Helper Phases j_ = 0 _, . . . , m−_ 1 _(yj_ ( _k_ ) _steps of rj, tie-free at every step and handover) to reach U_<sup>(</sup><sup>_ℓ_)</sup> ( _k_ +1) _with play increment X_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>(</sup> _−−−−−→k_ + 1 _∗,ℓ_ +1 _−⃗k∗,ℓ_ +1) _. Consequently, for every K ≥ k_ 0( _ℓ_ ) _, at round tK_ := **1**<sup>_⊤_</sup> _n_<sup>_◦_</sup> _ℓ_<sup>_X_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>(</sup><sup>_⃗K∗,ℓ_+1</sup><sup>_−_</sup> _−−−−−→k_ 0( _ℓ_ ) _∗,ℓ_ +1) _we have Xt_<sup>_◦_</sup> _K_<sup>=</sup><sup>_X_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>(</sup><sup>_⃗K∗,ℓ_+1</sup><sup>_−_</sup> _−−−−−→k_ 0( _ℓ_ ) _∗,ℓ_ +1) _and Ut_<sup>_◦_</sup> _K_<sup>=</sup><sup>_U_(</sup><sup>_ℓ_)(</sup><sup>_K_)</sup><sup>_withstrictlyuniquemaximizerStrategy_1</sup><sup>_._</sup> 

_Proof._ We induct on _ℓ ≥_ 1. For _ℓ_ = 1, Lemma 18 gives ∆ _tk_ = 18 _k_ + 9 _≥_ 27 and _U_ 1<sup>(1)(</sup><sup>_k_+ 1)</sup><sup>_−_</sup> _U_ 1<sup>(1)(</sup><sup>_k_)=1,so(9)followsfromLemma2.For</sup><sup>_ℓ≥_2and</sup><sup>_k≥k_0(</sup><sup>_ℓ_),Lemmas28and29establish</sup> Phase A and Helper Phases 0 _≤ j ≤ m −_ 2. At the end of Helper Phase _m −_ 1 ( _τ_ = _τ_<sup>(</sup><sup>_m_)</sup> = ∆ _tk_ ), Lemma 9 and Lemma 25 show that the full-cycle play increment is (︁ _Qb⃗k∗,ℓ_ )︁ = _X_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>(</sup> _−−−−−→k_ + 1 _∗,ℓ_ +1 _− Y_<sup>(</sup><sup>_ℓ_)</sup><sup>_⃗_</sup> _k∗,ℓ k∗,ℓ_ +1) and the utility reaches _U_<sup>(</sup><sup>_ℓ_)</sup> ( _k_ + 1), where _u_ ( _τ_<sup>(</sup><sup>_m_)</sup> ) = ∆ _ℓ_ ( _k_ + 1) **1** _n_ + _U_<sup>(</sup><sup>_ℓ−_1)</sup> ( _K_ init) has unique maximizer Strategy 1 at _u_ 1( _τ_<sup>(</sup><sup>_m_)</sup> ) = _Em−_ 1( _k_ )+ _ϵm_ . During Helper Phase _m −_ 1 (0 _≤ s < ym−_ 1( _k_ )), _B_ :<sup>(</sup> _,_<sup>_ℓ_</sup> last<sup>)= +2</sup><sup>**1**</sup><sup>_n_gives</sup><sup>_ui_(</sup><sup>_τ_(</sup><sup>_m−_1) +</sup><sup>_s_) =</sup><sup>_ui_(</sup><sup>_τ_(</sup><sup>_m_))</sup><sup>_−_2(</sup><sup>_ym−_1(</sup><sup>_k_)</sup><sup>_−s_)</sup><sup>_≤Em−_1(</sup><sup>_k_) +</sup><sup>_ϵm −_2</sup><sup>_< Em−_1(</sup><sup>_k_),so</sup> _rm−_ 1 remains strictly unique until Strategy 1 takes over uniquely at _s_ = _ym−_ 1( _k_ ). Finally, (9) holds at level _ℓ_ since _U_ 1<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_+ 1)</sup><sup>_−_max</sup><sup>_i_(</sup><sup>_U_</sup> _τ_<sup>_◦_</sup> start<sup>_,_(</sup><sup>_ℓ_)</sup> ( _k_ )+ _τ_<sup>)</sup><sup>_i≤_2(</sup><sup>_τA_(</sup><sup>_k_)</sup><sup>_−τ_)</sup><sup>_≤_2(∆</sup><sup>_tk −τ_)</sup><sup>_−_2for0</sup><sup>_≤τ< τA_(</sup><sup>_k_)</sup> and max _i_ ( _Uτ_<sup>_◦_</sup> start<sup>_,_(</sup><sup>_ℓ_)</sup> ( _k_ )+ _τ_<sup>)</sup><sup>_i≥E_0(</sup><sup>_k_)</sup><sup>_> U_</sup> 1<sup>(</sup><sup>_ℓ_)(</sup><sup>_k_+ 1)</sup><sup>_−_1for</sup><sup>_τA_(</sup><sup>_k_)</sup><sup>_≤τ≤_∆</sup><sup>_tk_.</sup> 

### **6.3 Proofs of Lemmas 4 and 5** 

We now complete the proofs of the two milestone lemmas stated in Section 3: Lemma 4 (common denominator divisibility and two-player strict tie-freeness) and Lemma 5 (macro-cycle elapsed-time upper bound and utility lower bound). 

_Proof of Lemma 4._ By Definition 9 and Lemma 25 (with Lemma 19 at _ℓ_ = 1), for every _ℓ ∈ {_ 1 _, . . . , d}_ we have _Mℓ_<sup>_⊤_=</sup><sup>_−Mℓ_,</sup><sup>_n◦_</sup> _ℓ_<sup>= 3+∑︁</sup> _r_<sup>_ℓ_</sup> =2<sup>(4</sup><sup>_r_+5),</sup><sup>_k_0(</sup><sup>_ℓ_)</sup><sup>_, Dℓ∈_Z</sup><sup>_≥_1, and</sup><sup>**1**</sup><sup>_⊤_</sup> _n_<sup>_◦_</sup> _ℓ_<sup>_X_</sup> cum<sup>(</sup><sup>_ℓ_)</sup> _,b,_ : _,_ 0<sup>_≥_18.To</sup> prove _DℓMℓ ∈_ Z<sup>_n_</sup> _ℓ_<sup>_◦×n◦_</sup> _ℓ_ and _DℓU_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_∈_Z</sup><sup>_n_</sup> _ℓ_<sup>_◦×_(</sup><sup>_ℓ_+2)</sup> , we induct on _ℓ ≥_ 1: at _ℓ_ = 1, _D_ 1 = 2 clears _M_ 1 = 21<sup>_A_rpsand</sup><sup>_U_</sup> cum<sup>(1)</sup> _,b_<sup>_∈_Z3</sup><sup>_×_3.For</sup><sup>_ℓ≥_2:(i)inSolveL(</sup><sup>_M, M−_3),each∆</sup><sup>_PAi_=</sup><sup>_M−_3(</sup><sup>_Y_</sup> _A_<sup>(</sup><sup>_ℓ_</sup> _i_<sup>)</sup> _,_ :<sup>)</sup><sup>_⊤J_</sup> _ℓ_<sup>_⊤_</sup> +1<sup>_Y_</sup> _A_<sup>(</sup><sup>_ℓ_</sup> _i_<sup>)</sup> _,_ : satisfies _M_<sup>3</sup> ∆ _PAi ∈_ Z<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> , so Lemma 22 and Lemma 23 give _M_<sup>3</sup> _P_ 21 _, M_<sup>3</sup> _P_ 31 _, M_<sup>3</sup> _P_ 32 _∈_ Z<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> ; (ii) since _cAi_ ( _ℓ_ + 1) _MUAi_ = ( _ℓ_ + 1) _MU_ basis( _ℓ, M_ ) _∈_ Z<sup>(</sup><sup>_ℓ_+1)</sup><sup>_×_(</sup><sup>_ℓ_+1)</sup> , every block of _L_<sup>(</sup><sup>_ℓ_)</sup> has denominator dividing _Kℓ_ := _cA_ 1 _cA_ 2 _cA_ 3( _ℓ_ + 1)<sup>2</sup> _M_<sup>5</sup> , so _ϵ_ min _, ϵr_ , and _Eb_ have denominators dividing 4 _mℓKℓ | DDℓ−ℓ_ 1<sup>;and (iii)</sup><sup>_Dℓ−_1clears</sup><sup>_U_0</sup><sup>_,b, U_1</sup><sup>_,b,_RHS1</sup><sup>_,b, B_(</sup><sup>_ℓ_)while4</sup><sup>_mℓKℓ_clears</sup><sup>_L_(</sup><sup>_ℓ_)and</sup><sup>_Eb_,</sup> giving _DℓMℓ ∈_ Z<sup>_n_</sup> _ℓ_<sup>_◦×n◦_</sup> _ℓ_ and _DℓU_ cum<sup>(</sup><sup>_ℓ_)</sup> _,b_<sup>_∈_Z</sup><sup>_n_</sup> _ℓ_<sup>_◦×_(</sup><sup>_ℓ_+2)</sup> . At _ℓ_ = _d_ , _DdU_ 0<sup>(</sup><sup>_d_)</sup> = ( _DdU_ cum<sup>(</sup><sup>_d_)</sup> _,b_<sup>)</sup> _−−−−−→k_ 0( _d_ ) _∗,d_ +1 _∈_ Z<sup>_n_</sup> _d_<sup>_◦_</sup> , and Lemma 3 yields the two-player trajectory and strict tie-freeness claim. 

31 

_Proof of Lemma 5._ By Lemma 30, each macro-cycle _k ≥ k_ 0( _d_ ) executes ∆ _Tk_ = _τA_ ( _k_ ) + ∑︁ _mj_ =0 _−_ 1<sup>_yj_(</sup><sup>_k_)</sup><sup>_≥_1steps,so(</sup><sup>_TK_)</sup><sup>_K≥k_</sup> 0<sup>(</sup><sup>_d_)isstrictlyincreasing,andatround</sup><sup>_TK_</sup> = 1 + _tK_ Lemma 4 gives ( _Md,_ aug _XTK_ )2 = _U_ 1<sup>(</sup><sup>_d_)(</sup><sup>_K_) + Γ</sup><sup>_d_+</sup><sup>_n◦_</sup> _d_<sup>_δ_pert</sup><sup>_>U_</sup> cum<sup>(</sup><sup>_d_)</sup> _,b,_ 0 _,_ : _⃗_<sup>_K∗,d_+1.For</sup><sup>_d_=1(</sup><sup>_k_0(1)=1,</sup> _K_ min(1) = 3, _c_ time = 18), Lemma 18 gives _TK_ +1 = 9( _K_ + 1)<sup>2</sup> _−_ 8 _<_ 36(︁ _K_ 2+3)︁ = 2 _c_ time _b_<sup>(2)</sup> 0<sup>(</sup><sup>_K_+ 1)</sup> and ( _M_ 1 _,_ aug _XTK_ )2 _> K ≥_<sup><u>1</u></sup> 2<sup>(</sup><sup>_K_+ 1)=</sup><sup><u>1</u></sup> 2<sup>_b_</sup> 0<sup>(1)(</sup><sup>_K_).For</sup><sup>_d≥_2,eachcycle</sup><sup>_k≥k_0(</sup><sup>_d_)hasduration</sup> ∆ _Tk_ = ( _τA,b_ + _s_ )<sup>_⊤⃗_</sup> _k∗,d_ with leading coefficient _τA,b,_ 0 + _s_ 0 = _c_ time. Since 4 _τA,b_ = ( _W_ last _,_ : _− W_ 0 _,_ :)<sup>_⊤_</sup> and _|sr| ≤_ 2 _∥Y_<sup>(</sup><sup>_d_)</sup> _∥_ max + 1 (1 _≤ r ≤ d_ ), we have 2 _d_<sup>∑︁</sup><sup>_d_</sup> _r_ =1<sup>_|τA,b,r_+</sup><sup>_sr| ≤_2</sup><sup>_d_(</sup><sup>_∥W∥_1 + 2</sup><sup>_d∥Y_(</sup><sup>_d_)</sup><sup>_∥_max +</sup><sup>_d_)</sup><sup>_≤_</sup> _k_ 0( _d_ ) _≤ k_ , so Lemma 10 gives ∆ _Tk ≤_ <u>32</u><sup>_c_time</sup><sup>_b_</sup> 0<sup>(</sup><sup>_d_)(</sup><sup>_k_)andsummingover</sup><sup>_k_0(</sup><sup>_d_)</sup><sup>_≤k≤K_gives</sup> _TK_ +1 = 1 +<sup>∑︁</sup><sup>_K_</sup> _k_ = _k_ 0( _d_ )<sup>∆</sup><sup>_Tk≤_2</sup><sup>_c_time</sup><sup>_b_</sup> 0<sup>(</sup><sup>_d_+1)</sup> ( _K_ + 1). Likewise, _U_ cum<sup>(</sup><sup>_d_)</sup> _,b,_ 0 _,_ : _⃗_<sup>_K∗,d_+1=(∆</sup><sup>_b_+</sup><sup>_U_</sup> 0<sup>_⊤_</sup> _,b,_ 0 _,_ :<sup>)</sup><sup>_⊤⃗K∗,d_</sup> has leading coefficient 1 and 2 _d_<sup><u>∑</u></sup><sup>_d_</sup> _r_<sup>︁</sup> =1<sup>_|_∆</sup><sup>_b,r_+</sup><sup>_U_0</sup><sup>_,b,_0</sup><sup>_,r|≤k_0(</sup><sup>_d_)</sup><sup>_≤K_,soLemma10gives</sup> ( _Md,_ aug _XTK_ )2 _> U_ cum<sup>(</sup><sup>_d_)</sup> _,b,_ 0 _,_ : _⃗_<sup>_K∗,d_+1</sup><sup>_≥_</sup><sup><u>1</u></sup> 2<sup>_b_</sup> 0<sup>(</sup><sup>_d_)(</sup><sup>_K_).</sup> 

## **References** 

- [1] Jacob Abernethy, Kevin A. Lai, and Andre Wibisono. Fast convergence of fictitious play for diagonal payoff matrices. In _Proceedings of the 2021 ACM-SIAM Symposium on Discrete Algorithms (SODA)_ , pages 1387–1404, 2021. 

- [2] Jacob Abernethy, John Lazarsfeld, and Andre Wibisono. Arbitrarily slow polynomial convergence of fictitious play. _arXiv preprint arXiv:2610.08768_ , 2026. 

- [3] George W. Brown. Some notes on computation of games solutions. Technical Report P-78, RAND Corporation, 1949. 

- [4] George W. Brown. Iterative solution of games by fictitious play. In Tjalling C. Koopmans, editor, _Activity Analysis of Production and Allocation_ , number 13 in Cowles Commission Monograph, pages 374–376. Wiley, New York, 1951. 

- [5] Yang Cai, Vineet Gupta, Yanchen Jiang, Christopher Liaw, Aranyak Mehta, Grigoris Velegkas, and Di Wang. Cogentic: Multi-agent orchestration for automated proof discovery. _arXiv preprint arXiv:2609.40324_ , 2026. 

- [6] Constantinos Daskalakis and Qinxuan Pan. A counter-example to Karlin’s strong conjecture for fictitious play. In _Proceedings of the 55th Annual IEEE Symposium on Foundations of Computer Science (FOCS)_ , pages 11–20, 2014. 

- [7] Samuel Karlin. _Mathematical Methods and Theory in Games, Programming, and Economics_ , volume I. Addison-Wesley, Reading, MA, 1959. 

- [8] Julia Robinson. An iterative method of solving a game. _Annals of Mathematics_ , 54(2):296–301, 1951. 

- [9] Harold N. Shapiro. Note on a computation method in the theory of games. _Communications on Pure and Applied Mathematics_ , 11(4):587–593, 1958. 

- [10] Yuanhao Wang. Tie-breaking agnostic lower bound for fictitious play. _arXiv preprint arXiv:2507.09902_ , 2025. 

32 

