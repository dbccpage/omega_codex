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
1. LPC: invariance ⇔ PHQ=0 ⇔ [P,H]=0; PH^2P=(PHP)^2+PHQHP, Gram
   PHQHP=BB*=(QHP)*(QHP) (Lean star identity, axiom-free; positivity,
   ||BB*||=l^2 operator, tr(BB*)=l_HS^2 analytic). D(t)=-(t^2/2)PHQHP+R,
   ||R||<=l^2(||A||+||C||+h)|t|^3/6<=l^2 h|t|^3/2, trace/HS analogues
   (written proof + exact coefficients CHECKED; analytic part not
   Lean-mechanized).
2. Finite-family/sign: gauge to all-+1 iff every triangle holonomy +1;
   stoquastic all--1 iff triangle holonomy -1 (Lean core, propext only) —
   general residue behind FSP-SWITCHING-NORMAL-FORM.
3. Pf congruence Pf(BAB^T)=det(B)Pf(A) universally over Int 2x2 and 4x4
   (22 vars) + det=Pf^2 (Lean); general n CHECKED n<=6, NOT Lean-proved.
   Pf^2 permutation-invariant; |Pf| invariant only for |det B|=1 (B=2I
   scales by 16); relative sign only as product/ratio under the same
   transform, both nonzero.
4. Separation verdict: observed witnesses, not a classification — one
   tautological descent schema, witnesses grouped by type (pair/fiber,
   cocycle/H1, cone/positivity, algorithmic section) + coefficient axis.
   No exhaustiveness/minimality/mutual-exclusion claimed; non-implications
   only where a separation witness is cited; modes can co-occur. False
   unification refused. Normalizer/seed-search failure is not nonexistence
   (complete BFS/enumeration is the basis where nonexistence is claimed).
5. Born fiber preservation iff monomial (identity/diagonal phase/
   permutation positive, written iff + Lean/Python witnesses); Hadamard
   mixing: proportions identical, post-mixing TV 24/25 — no finite
   Lipschitz bound. Static QM-020 intact.
6. Descent criteria (observed witnesses, not a classification):
   sets/linear/algebra/graded/partial-dynamics criteria,
   operator descent iff T(ker q)<=ker q, partial conditions independent (Lean).
7. Repeated projection defect l^2 t^2/(2n) sharp (n>=1); tensor operator
   l^2=l1^2+l2^2 (P_i nonzero; HS rank-weighted, edge P_1=0 fenced);
   leading constant 1/2 sharp, t^3 bound not attained on witness,
   optimal t^3 constant open.
8. Majorana gamma self-adjoint/{gamma,gamma}=2delta/recovery; parity-preserving
   iff block-diagonal; covariance purity; compression non-multiplicative.
9. Average-sign exact: variance (1-<s>^2)/M, product degradation, coarse-
   graining Z preserved Z_abs 7->1 reconstruction impossible; obstructed yet
   avg sign 2095/2097 (obstruction != MC difficulty).
10. Local descent modes separated incl. missing joint witness (Bell vs mixture
    same reductions), CHSH |S|<=2 exhaustive vs PR S=4; MUB d=2,3 exact.

## 4. Five strongest counterexamples
D(2pi)=0 with l=1 (lower bounds short-time only); singleton/Born phase pair;
signed triangle gauge-obstructed with avg sign ~1; Hodge by coefficient:
Q dims 2/1/0 by rank, Z torsion d0=[2] vs Z triangle lattice index 3 with
H^1=0 (distinct failures), F2 segment exact=coexact=harmonic triple overlap
vs F2 triangle+face decomposes, binary class != rational harmonic component;
compression with actual projector projPlus=diag(1,0): Pi gamma Pi=0 while
Pi gamma^2 Pi=Pi, compression nonmultiplicative for Pi itself; energy
sector != parity sector.

## 5. New connections
Sign-removal = F2-exactness s=d0 phi, BFS certificate phi or odd cycle —
signed graph, Hodge, DDA unified at coefficient level only. Leakage, sign
frustration, parity loss: related certificates, distinct mechanisms (item 4).
Joint report/Aleph IR interface; missing-joint-witness = Bell/local descent.

## 6. Claims corrected/refuted
Unindexed/intrinsic sign; cycle obstruction = MC difficulty; all-+1 =
stoquastic (gap = bipartiteness); cancellation requires cycle; exponential
<s> decay as theorem; Born Lipschitz; graded swap tau^2=-id (PR1512:
tau^2=id, odd-odd tau=-plain swap; J=(-y,x) is not tau); DDA Z-Hodge
decomposition as stated;
descent <=> manifold-like (already refuted 011, retained); greedy separating
(3 vs 2); descent taxonomy as exhaustive/minimal/mutually-exclusive
classification (observed witnesses only); normalizer/seed failure =
nonexistence; |Pf| invariant under general congruence. Manuscript first-order D_e(t) vs fixed-P second-order defect:
constants do not transfer (LPC-8).

## 7. Lean added
5 core-only modules, all compile Lean 4.33.0 exit 0, no sorry/admit/new axioms:
LinearProjectionCore (697L/43th), SignedGraphGauge (267L/17th),
MajoranaPfaffianProjectionCore (545L/56th), LocalDescentBorn (217L/26th),
DescentSeparation (173L/25th); 167 theorems total. Embedded #print axioms
subset {propext, Quot.sound, Classical.choice}, several axiom-free, no
sorryAx. AXIOM_AUDIT.tsv is the pre-repair base audit (141th); per-theorem
audit of the 167 final theorems is still owed. Aggregate/lakefile wiring owed; duplicate-owner diff owed
for 010 lean4 (1000-entry listing cap) and 005 (36/38 bodies unfetched).

## 8. Python executed (exact, no floats)
linear_projection_core 710 checks (property=622, fixture=55, control=33,
external=0; unittest 3 tests OK); fermion_sign_checks 1873;
majorana check 885 (property=764, fixture=99, control=22, external=0);
locality checks 24 (property=1, fixture=21, control=2, external=0);
separation models 76 (property=35, fixture=38, control=3, external=0).
Counts separated by kind, external/Lean never counted; no vacuous
check(True); malformed/dimensional controls included, fail-closed mains.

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
and Pf sign is orientation (|Pf| only for |det B|=1), both
presentation-separated; and the obstruction phenomena are NOT one theorem —
observed witnesses grouped by type plus a coefficient axis, with finite
separations, not an exhaustive classification. That separation is the harvest's main result.
