# One → physics: first ascent

Source: [One](../../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One).
Bridge: One/9.0.PhysicsAscent.lean. Status: written, not kernel checked.

| Stage | Existing One source | Next mathematical obligation |
|---|---|---|
| 0 | 0.0.MinusOne, 0.1.PreGenesisBridge | Oriented witness; do not assume symmetric apartness |
| 1 | 1.0.Core, 8.0.WitnessedDifference | O(p,f;x,y) = (p(x)=p(y) and f(x)≠f(y)); joint fibers |
| 2 | 1.6.DemandRelativeElimination | Future observational equivalence; legal updates |
| 3 | 5.0–5.3 arithmetic | Explicit admissions for counting, signed differences, localization |
| 4 | 2.2.Transport, 7.2.GenesisGluingAndBell | Local comparison, cycle holonomy, positive gluing obstruction |
| 5 SR | 5.3.GaussianRationals | Hermitian matrices and determinant-preserving normalized congruence |
| 6 QM | 6.0.MssnAlgebraAndQuantum, 7.2.GenesisGluingAndBell | Gaussian amplitudes, positive effects, tensor composition |
| 7 GR | 2.2.Transport, 8.0.WitnessedDifference | Soldering, metric compatibility, hinge curvature, stationary action |
| 8 | master_v001/v002 | Exact residual rank and signed aggregation; independent computational branch |

## First new witness
Coarse endpoint p(u,v)=u+v; demand A(u,v)=u²+v².
p(1,1)=p(0,2)=2, A(1,1)=2≠4=A(0,2).
Thus endpoint-only history cannot recover quadratic cost.
With admitted positive durations h,k and quadratic cost:
u²/h+v²/k−(u+v)²/(h+k)=(ku−hv)²/[hk(h+k)].
Zero iff equal rates. This does not select the quadratic action.

## Parallel branches
SR: H=tI+xσx+yσy+zσz; det H=t²−x²−y²−z².
For A over Q(i) with det A=d positive rational, H↦AHA†/d preserves determinant.
Admission: Hermitian readout, congruence symmetry; not forced by a mark.
QM: amplitude sum distinguishes phase collisions; positivity and composition separate.
Existing Bell negative mass theorem is not a derivation of Born probabilities.
GR: T_e transport; H_cycle ordered product. Nonidentity obstructs path-independent transport.
Curvature is not yet metric curvature. Admit soldering and compatible connection before Regge action.
In n dimensions hinge degree n−2; equality with transverse degree 2 iff n=4.
Dimension selection conditional. Regge action S=Σ A_h ε_h; variation requires Schläfli identity and admitted geometry.

## Master corrections required
The main-branch v002 still states the false unrestricted sparse ANF derivative criterion.
Use actual finite differences D_a f, not directional formal derivatives.
For d=2, f=(x1x2+x1x3+x2x3)x4x5 and a=(1,1,1,0,0),
formal derivative vanishes but D_a f=x4x5. The reverse implication also fails after adding (x1+x2+x3)x4x5.
The scalar-square theorem requires K[T] to be a field, not merely dimension two.
Do not import historical master Lean snippets as certified declarations.

## Next executable target
Reuse SnGaussRat operations to construct Hermitian 2×2 determinant and prove congruence identity.
Then use the same scalar algebra for amplitude norms, and the same transport composition for local frames.
No global carrier, continuum limit, physical law, or TOE is asserted by this bridge.
