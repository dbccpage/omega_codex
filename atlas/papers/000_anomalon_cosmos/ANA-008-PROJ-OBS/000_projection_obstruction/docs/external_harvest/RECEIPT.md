# External harvest receipt — Projection Obstruction + 006 QM/gravity

AuthorityEffect: None. GenesisEffect: None. Manuscripts/ledgers NOT overwritten:
new material staged as sections/addenda/snippets for integration; Zenodo identity
untouched. Connector push-files is a single commit — coherent groups below are
file groups, not separate commits (parent note).

## 1. External packages actually examined
All 13 fm/lean/External top-levels inventoried (LICENSE/NOTICE/aggregates/sampled
decls, ref e47dfa4f): AlgoLib, BosonicLean, FermionicLean, LeanQuantum,
LinearAQFT, LocalAlgebrasLean, LocalityLean, QCALean, QIGame, bignum,
complexitylib, cslib-frontier, physlib. 10 share Apache-2.0 blob, QIGame/
complexitylib whitespace variants, LeanQuantum MIT (INQWIRE). FermionicLean:
Erickson Tjoa Apache-2.0 Mathlib-dependent — bridge-external, nothing copied.
Not standalone-buildable as vendored (no lean-toolchain; only 2 lakefiles);
AlgoLib Graph/Coloring/Basic empty module; several aggregates pure re-export
shims; cslib register_result registry not theorems. Compilation/full census/
sorry-scan UNVERIFIED.

## 2. Exact external declarations reused
None copied. Sampled/cited: FermionicLean Fock/Parity
trace_mul_list_prod_eq_zero_of_odd, LocalAlgebras IsHaagDual/IsAdditive,
Locality gradedComm, LinearAQFT kgOp_kernel, physlib pinching_sq_eq_self,
complexitylib parityFun_orthonormal/parseval. Internal owners reused/cited:
ANA-051 ProjectionFidelity fiberConstant_iff_factors, ANA-666 FutureKernel/
One.Kernel, 004 FiniteSignCore/NormalFormLaws, 005 MajoranaCliffordParity/
FermionicCovarianceCore, 011 CROSSWALK.

## 3. Ten strongest new/strengthened theorems (ranked)
1. LPC: invariance ⇔ PHQ=0 ⇔ [P,H]=0; PH^2P=(PHP)^2+PHQHP, PHQHP=(QHP)*(QHP)
   (Lean, axiom-free). D(t)=-(t^2/2)PHQHP+R, ||R||<=l^2 h|t|^3/2 (written proof
   + exact coefficients CHECKED; analytic part not Lean-mechanized).
2. Finite-family/sign: gauge to all-+1 iff every triangle holonomy +1;
   stoquastic all--1 iff triangle holonomy -1 (Lean core, propext only) —
   general residue behind FSP-SWITCHING-NORMAL-FORM.
3. Pf congruence Pf(BAB^T)=det(B)Pf(A) universally over Int 2x2 and 4x4
   (22 vars) + det=Pf^2 (Lean); general n CHECKED n<=6, NOT Lean-proved.
4. Separation verdict: one tautological descent schema + 4 distinct mechanisms
   (pair/fiber, cocycle/H1, cone/positivity, algorithmic section) + coefficient
   axis. False unification refused.
5. Born redundancy refuted as Lipschitz: proportions identical, post-mixing
   TV 24/25 — no finite bound.
6. Descent taxonomy: sets/linear/algebra/graded/partial-dynamics criteria,
   operator descent iff T(ker q)<=ker q, partial conditions independent (Lean).
7. Repeated projection defect l^2 t^2/(2n) sharp; tensor l^2=l1^2+l2^2;
   leading constant 1/2 sharp, t^3 constant open.
8. Majorana gamma self-adjoint/{gamma,gamma}=2delta/recovery; parity-preserving
   iff block-diagonal; covariance purity; compression non-multiplicative.
9. Average-sign exact: variance (1-<s>^2)/M, product degradation, coarse-
   graining Z preserved Z_abs 7->1 reconstruction impossible; obstructed yet
   avg sign 2095/2097 (obstruction != MC difficulty).
10. Local descent modes separated incl. missing joint witness (Bell vs mixture
    same reductions), CHSH |S|<=2 exhaustive vs PR S=4; MUB d=2,3 exact.

## 4. Five strongest counterexamples
D(2pi)=0 with l=1 (lower bounds short-time only); singleton/Born phase pair;
signed triangle gauge-obstructed with avg sign ~1; Z-Hodge torsion d0=[2]
exact over Q not Z, F2 exact=coexact=harmonic no direct sum; compression
Pi gamma Pi=0 while Pi gamma^2 Pi=Pi; energy sector != parity sector.

## 5. New connections
Sign-removal = F2-exactness s=d0 phi, BFS certificate phi or odd cycle —
signed graph, Hodge, DDA unified at coefficient level only. Leakage, sign
frustration, parity loss: related certificates, distinct mechanisms (item 4).
Joint report/Aleph IR interface; missing-joint-witness = Bell/local descent.

## 6. Claims corrected/refuted
Unindexed/intrinsic sign; cycle obstruction = MC difficulty; all-+1 =
stoquastic (gap = bipartiteness); cancellation requires cycle; exponential
<s> decay as theorem; Born Lipschitz; DDA Z-Hodge decomposition as stated;
descent <=> manifold-like (already refuted 011, retained); greedy separating
(3 vs 2). Manuscript first-order D_e(t) vs fixed-P second-order defect:
constants do not transfer (LPC-8).

## 7. Lean added
5 core-only modules, all compile Lean 4.33.0 exit 0, no sorry/admit/new axioms:
LinearProjectionCore (673L), SignedGraphGauge (267L/17th),
MajoranaPfaffianProjectionCore (486L/48th), LocalDescentBorn (17th),
DescentSeparation. Axioms subset {propext, Quot.sound, Classical.choice},
several axiom-free. Aggregate/lakefile wiring owed; duplicate-owner diff owed
for 010 lean4 (1000-entry listing cap) and 005 (36/38 bodies unfetched).

## 8. Python executed (exact, no floats)
linear_projection_core 679 checks; fermion_sign_checks 1873;
majorana check 841; locality checks 17; separation models all asserts.
Mutation/negative controls included.

## 9. Remaining obstructions
Analytic D(t) bounds not Lean-mechanized; sparse-graph gauge Lean owed, U(1)
prose; general-n Pf Lean owed; Haag-duality finite net OPEN (D-13);
external compilation/census unverified; manuscript md/tex + ledger integration
(snippets staged, not merged into manuscripts); pr-fast pre-existing stale
paths unrelated.

## 10. Next targets DAG
integrate snippets -> lakefile/census registration -> duplicate-owner diffs
(010/005) -> analytic Mathlib D(t) + sparse gauge + general Pf -> Haag net ->
incremental IR normalization using joint law -> MUB6 seed bounds ->
Kitaev gap/splitting asymptotics (Terms-priced) -> external bridge modules
(Mathlib side) -> PR review/merge (Jeremy).

## What is known now
Projection leakage is exactly Gram PHQHP with sharp second-order defect;
fermion sign gaugeability is exactly triangle/cycle holonomy and is
independent of MC difficulty; Majorana parity preservation is block-diagonality
and Pf sign is orientation, both presentation-separated; and the seven
obstruction phenomena are NOT one theorem — four mechanisms plus coefficient
axis, with finite separations. That separation is the harvest's main result.
