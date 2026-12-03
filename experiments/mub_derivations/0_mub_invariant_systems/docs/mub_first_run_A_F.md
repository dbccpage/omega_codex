MUB First Run A-F Primitive Map
===============================

Scope: first run only. This is a PrimitiveDifference map and obstruction ledger,
not a terminalization run and not a general MUB(N) theorem.

A. MUB Formulation Declaration
------------------------------

Primary formulation: pinned triple wall / projector-polytope residual.

Target carrier for the implemented benchmark is the canonical product triple
T0 = {Z2 x Z3, X2 x Q0, Y2 x Q1} in C^6. The wall functional is ray-level
fourth-vector feasibility after T0. The exact statement is scoped to this
pinned triple only.

General MUB(N) remains underdetermined in this local corpus: no canonical MUB ENC
entry, all-N carrier, all-N ZeroRel, or all-N certificate family was found.

B. MUB Carrier Decision Matrix
------------------------------

| Target | Carrier | Field / representation | Observer | Status |
|---|---|---|---|---|
| d=6 pinned T0 wall | rays / centered rank-one projectors in Herm0(6) | Q(zeta_24)(sqrt5) for attainment; Q(sqrt2,sqrt3) for PSD | projector-polytope residual R | exact finite benchmark |
| d=10 wall | exploratory room evidence | high-precision / candidate algebraic forms | not terminalized | evidence only |
| general MUB(N) | not declared | not declared | not declared | typed refusal for general theorem |

C. MUB Primitive Difference Map
-------------------------------

| Delta | Domain | ZeroRel |
|---|---|---|
| orthonormality defect | declared basis columns | Gram(B) = I exactly |
| mutual-unbiasedness defect | cross-basis vector pairs | `|<u,v>|^2 = 1/d` exactly |
| fourth-vector feasibility defect | unit ray v after fixed bases | f(v) = 1 exactly |
| pinned wall defect | unit ray v after T0 | f(v) = W exactly |
| PSD certificate defect | level-2 Veronese certificate | polynomial identity and PSD exactly |
| transport-closure defect | lifted identity under symmetry/Galois action | identical exact expression after transport |

D. MUB ZeroRel Declaration
--------------------------

ZeroRel is exact algebraic equality in the declared field. Floating tolerance,
PSLQ guesses, optimizer convergence, and unstated equivalence are not ZeroRel.

E. Transformation-Class Ledger
------------------------------

| Transformation | Class | Boundary |
|---|---|---|
| global phase | allowed | preserves rays/projectors |
| basis/vector permutations | allowed | label-only |
| projector lift | allowed | declared carrier |
| Galois transport | conditional | must preserve identity and positivity claims |
| SOS/PSD lift | conditional | exact identity and PSD replay required |
| CRT / Good-Thomas relabeling | conditional | requires certified pinned-carrier equivalence |
| Newton polish / floating search | forbidden for authority | evidence only |

F. Q1 / Phi1 / Gamma2 Obstruction Ledger
----------------------------------------

| Target | Q1 | Phi1 | Gamma2 | Verdict boundary |
|---|---|---|---|---|
| d=6 pinned T0 wall | projector residual quotient after admitted repair | not formalized as Omega Phi1; pinned feasibility gap is 1 - W = (12 - 3*sqrt6)/100 | zero only after exact PSD identity and kernel/complement replay | source-level exact pinned-triple wall; this first-run map does not replay terminalization and does not solve MUB(6) |
| d=10 exploratory | not terminalized | not certified | not certified | evidence-only survivor |
| general MUB(N) | underdetermined | not defined | not defined | typed refusal |

First finite benchmark selected: d=2 complete-set control. First non-control
Omega implementation target: d=6 canonical pinned triple T0 wall, because the
crate already has exact arithmetic for the local wall verifier.
