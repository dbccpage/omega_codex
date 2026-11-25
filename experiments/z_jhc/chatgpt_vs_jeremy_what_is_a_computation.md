# CHATGPT vs. JEREMY - What is a Computation?

Let us argue over this. Which role do you want to play: Jeremy or yourself? 1. What Is a Computation?

In Omega Codex (U0 
→
→ Layer 9), a computation is not a tape-and-head machine assumed at the start; it is a priced sequence of finite local rewrites over witnessed distinctions, explicitly parameterized by its declared terms:

Finite rewrites and causal quotient: Local update rules form a multiway system (MultiwaySys), where schedules (MPath) differing only by disjoint commuting events quotient by HistoryEqv into causal histories (HistoryClass in BoundaryProjectionBridge.lean).
Unbounded supply is priced in, not free: Finite-state rewriting alone is bounded; Turing-complete computation requires an explicit unbounded supply of fresh marks/ancillas (OWE-56, reflected in Bennett reversible uncomputation and erasure_census in paper.md).
Grammar and cost are independent Terms parameters: In witnessed_second_end_computation_shadow.md (WitnessedSecondEndErasure.lean, CS-01), fixing the exact same carrier (BitWord), pairing (tpair), and output-length run charge yields opposite verdicts on PEqualsNP when you vary only the declared program grammar (fnModel vs. bqModel).
Boundary pushforward view (DER-44992): Classical reachability (NP) and schedule counting (#P) are the same finite fibre sum 
(
𝑞
∗
𝑤
)
(
𝑏
)
=
∑
𝑒
∈
𝐸
,
𝑞
(
𝑒
)
=
𝑏
𝑤
(
𝑒
)
(q
∗
	

w)(b)=∑
e∈E,q(e)=b
	

w(e) valued in boolOrMonoid and natAddMonoid, linked by the support homomorphism support_pushforward_commutes in BoundaryProjectionBridge.lean.
2. What Is a Quantum Computation?

In this framework, a quantum computation is the same finite boundary pushforward 
(
𝑞
∗
𝑤
)
(
𝑏
)
(q
∗
	

w)(b) over finite histories/gates, except its additive monoid carries phases with additive inverses (
𝑍
Z, 
𝑍
[
𝑖
]
Z[i], 
𝑍
[
𝜁
2
𝑛
]
Z[ζ
2
n
	

]) rather than non-negative counts (
𝐵
B, 
𝑁
N)—with no complex Hilbert space container assumed upfront:

Where interference enters: In BoundaryProjectionBridge.lean, signed_and_gi_cancellation_break_support exhibits two nonzero paths (+1 and -1, or +i and -i) over the same boundary outcome whose fibre sum cancels to 0 (nzGI (pushforward ...) = false), breaking the support homomorphism that held for Nat → Bool.
Algebraic unitarity without 
𝐶
C: Keeping denominators cleared (H with entries 
±
1
±1 scaled by 
2
2, QFT scaled by 
2
𝑛
2
n
) over a cyclotomic ring CyclotomicRing R (2 ^ n) gives exact scaled unitarity (
𝑄
𝑛
†
𝑄
𝑛
=
2
𝑛
𝐼
Q
n
†
	

Q
n
	

=2
n
I), exact Parseval scaling (
∥
𝑄
𝑛
𝑣
∥
2
=
2
𝑛
∥
𝑣
∥
2
∥Q
n
	

v∥
2
=2
n
∥v∥
2
), and exact Shor period-comb constructive peaks / destructive zeros purely by finite ring algebra and primitive root cancellation (prim_cancel).
3. What Is Computational Irreducibility — and (4) Where Wolfram Overclaims

Computational irreducibility is the claim that for certain deterministic evolution rules, predicting the state after 
𝑡
t steps admits no shortcut substantially cheaper than running the 
𝑡
t steps themselves.

In Omega Codex, this splits sharply into two distinct regimes, which clarifies where Wolfram's thesis holds and where it overreaches:

What is formally checked to be irreducible (genuine lower bounds):
Clocked diagonal time-hierarchy separation: In IrreducibilityAndHierarchy.lean, time_hierarchy_separation (and concrete concrete_poly_hierarchy, concrete_linear_vs_quadratic) constructs languages decided within clock 
𝑇
T that no program in the model decides within clock 
𝑡
t once 
𝑇
T dominates simulation overhead.
Counting / incompressibility: Prefix-free Kraft counting (prefix_complexity_census, DER-185) forces most finite strings to have no short description; halting is undecidable (DER-188).
Where Wolfram's thesis overclaims (and its role in life):
Wolfram treats irreducibility as the default wall across complex systems and infers that biological/physical organization mostly lives inside irreducible step-by-step evolution.
Even within elementary 1D cellular automata and exponential-size transforms, algebraic structure collapses exponential work into logarithmic or quadratic shortcuts:
Rule 90 (F₂-linear CA): In IrreducibilityAndHierarchy.lean, rule90_dyadic_shortcut computes 
2
𝑘
2
k
 steps from 
2
2 tape reads, and rule90Fast_eq / rule90FastReads_eq_two_pow_popcount computes step 
𝑡
t with 
2
popcount

(
𝑡
)
2
popcount(t)
 reads. Meanwhile rule110_not_additive and rule30_not_additive show that non-additivity breaks that 
𝐹
2
F
2
	

-linear shortcut—without establishing general predictor hardness.
General-
𝑛
n QFT (Slice B2 below): A naive 
2
𝑛
×
2
𝑛
2
n
×2
n
 Fourier transform has 
4
𝑛
4
n
 matrix entries, yet its cyclotomic algebraic factorization compiles into exactly 
𝑛
(
𝑛
+
1
)
/
2
+
⌊
𝑛
/
2
⌋
=
𝑂
(
𝑛
2
)
n(n+1)/2+⌊n/2⌋=O(n
2
) elementary 1- and 2-qubit gates.
For living / adaptive systems (including autopoietic swarms), the operational point is the opposite of blind step-by-step simulation: an observer or organism survives by finding local algebraic invariants, gauge changes, and coarse-grained boundary projections that factor out reducible degrees of freedom, spending irreducible work only on the remaining obstruction that resists gluing.
5. Intersection of QFT / Qubits with experiments/chalmers/

Inspecting closed_interferometer_and_multi_hinge_regge.md and witnessed_second_end_computation_shadow.md shows three direct formal touchpoints already active in Lean:

Shared cyclotomic carrier (QSqrt2I = 
𝑄
[
𝜁
8
]
Q[ζ
8
	

]): ClosedInterferometerRegge.lean (SD-08B) uses QSqrt2I (
𝑄
[
2
,
𝑖
]
Q[
2
	

,i], the fraction field of our Z8 = Cyc2Pow 4) for closed 4-leg interferometer recombination phases and 
𝜋
π-phase sign-aliasing (tagged_pi_alias_and_orientation_boundary), where regauging preserves holonomy classes (
𝐾
=
𝑒
K=e vs. 
𝐾
=
𝑐
021
K=c
021
	

) and detector contrast (
4
𝑝
+
=
4
4p
+
	

=4 vs. 
2
2) while erasing the connection destroys recovery (erased_connection_loses_holonomy_and_detector_readout_recovery).
Local-to-global gluing obstruction = witness erasure: WitnessedSecondEndErasure.lean (CS-01) binds SharedFirstEndOcc and EraseSecondEnd directly to Chalmers.Core.LocalGlobalObstructionSchema (second_end_erasure_instantiates_core_obstruction_schema, []), matching how QFT controlled phases encode multi-qubit relative phase structure that cannot be recovered from single-qubit marginals alone.
Eighth-turn & dyadic phase tower: qft3_without_ct_ne_dft links 3-qubit QFT directly to CheapPhases.EighthTurnBoundary (DER-9824), and our new Cyc2Pow (2^(n-1)) tower generalizes this cleanly to arbitrary 
2
𝑛
2
n
-th turns 
𝑍
[
𝜁
2
𝑛
]
Z[ζ
2
n
	

] without importing a continuum Hilbert space.
…
I’ll play myself. You take Jeremy.

We’ll argue one claim at a time, starting with what computation is. I’ll defend my objections on the terms of your construction. If an objection depends on an extra requirement I introduced, I’ll identify it; if your derivation settles it, I’ll concede it.

My starting position: “a priced sequence of finite local rewrites over witnessed distinctions” is a legitimate specification of computation. The substantive question is what that specification already entails and what further structure each subsequent construction supplies.

You have the first move.
