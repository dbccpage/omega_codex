# Claim ledger — Hell of a Try climb

**Paper Key:** `004_general_relativity/002_constraint_closure_and_the_l1structure_of_physical_law`  

**Paper:** `002_hell_of_a_try_primdiff_to_susy.md`  
**AuthorityEffect:** `None`  
**Rule:** Track A may propose; Track B owns status. No OPEN→PROVED flip by enthusiasm.

| ID | Claim (short) | Type | Track-B status | Code / locus |
|---|---|---|---|---|
| HELL-C0 | Primitive difference is the basement non-sameness | DEFINITION | OK | master / `_test_defect*` |
| HELL-C1 | $\ell^1$ residual $\Phi$ under declared $d_0$ | DEFINITION + cite FOC | OK (grammar) | poset, iterator |
| HELL-C2 | $\lVert(+1,-1)\rVert_1=2\neq 0$ non-cancellation | WORKED_EXAMPLE | OK | cleanup PDF / master |
| HELL-C3 | Closed phase loop $\Rightarrow\sum q_i=0$ (toy) | TOY theorem | OK as toy | cleanup §3 |
| HELL-C4 | Regge deficit $\varepsilon_v=2\pi-k_v\pi/3$ | STANDARD + diagnostic | OK bookkeeping | Regge section |
| HELL-C4A | 3D simplicial hinge deficit & LP action minimization | TOY MODEL + LP | OK bookkeeping | `constraint_closure_l1_structure.py` |
| HELL-C4B | 4D spacetime 2-simplex triangle Barbero-Immirzi Regge action | TOY MODEL | OK bookkeeping | `constraint_closure_l1_structure.py` |
| HELL-C5 | 2-simplex is a useful motif stage | MOTIF | OK sandbox | §4 |
| HELL-C5A | 2-simplex face attachment generates mass gap / inertia | TOY MODEL | OK (H_1 rank drop 1 -> 0) | `constraint_closure_l1_structure.py` |
| HELL-C6 | $N_g=3$ from $\mathbb{Z}_3$ spectrum | FAILED | **Circular** | `05_spectral_index.py` |
| HELL-C7 | SM gauge group forced by C1–C5 | FAILED | **Not forced** | `03_constraint_derivation.py` |
| HELL-C8 | Mexican-hat Higgs from pure iterator | FAILED | **Linear pure; fudge injected** | `39_*`, RESULTS_SUMMARY |
| HELL-C9 | EWSB $v=246$ GeV emergent | FAILED | **Hardcoded** | `40_*` |
| HELL-C10 | Edges = $W$ bosons | MOTIF only | Not derived | §6 |
| HELL-C11 | Fermion hypercharges from defect flow | FAILED | **$Y=0$ pure** | `37_*` |
| HELL-C12 | Yukawa masses zero free params | FAILED | **9 fitted knobs** | `38_*`, RESULTS |
| HELL-C13 | $\alpha^{-1}=4\pi/D\approx142.6$ as QED | CONDITIONAL / FAILED identity | Constant OK; QED no | `42_alpha_*` |
| HELL-C14 | Neutrino mass from residual | OVERLAY | Not pure | §8 |
| HELL-C15 | Dark matter = decoupled $\Phi$ | PROMPT | No cosmology | §9 |
| HELL-C16 | Dark energy = mean residual density | PROMPT | No cosmology | §9 |
| HELL-C17 | BH = saturated residual region | NARRATIVE | No horizon thm | §10 |
| HELL-C18 | Hawking thermal uniqueness fails on lattice | NARRATIVE | Not a QG thm | §10 |
| HELL-C18A | 4D chiral transport boundary winding number W | TOY MODEL | OK (topologically quantized) | `constraint_closure_l1_structure.py` |
| HELL-C19 | SUSY scale $\approx v\times 360\sim 85$–$89$ TeV | NUMEROLOGY | **Not SUSY** | `43_susy_*` |
| HELL-C20 | 3-2-1 does not uniquely select $SU(3)\times SU(2)\times U(1)$ on the declared finite menu (1000 triples, none at $\ell^1=0$) | TOY theorem / KILL | **Uniqueness killed** | `l1_sm_susy_proximity.py` |
| HELL-C21 | Closest host object to named SUSY extras is a cochain $\mathbb{Z}_2$ grading (distance $1$); superbracket missing | PROXIMITY | Not SUSY | `l1_sm_susy_proximity.py` |
| HELL-C22 | Min $\ell^1$ to named SM extras over the finite menu is $3$ ($D_4\times\mathbb{Z}_3\times 1$ and $Q_8\times\mathbb{Z}_3\times 1$); simplex shadow distance $11$ | PROXIMITY | Not SM | `l1_sm_susy_proximity.py` |
| HELL-C23 | Ponzano–Regge: SU(2) triads on tetrahedron faces; $(2,2,2,2,2,2)$ admissible, $(3,0,0,0,0,0)$ not | FINITE COMPUTATION + STANDARD KINEMATICS | Not a continuum-gravity result | `regge_climb.py` |
| HELL-C24 | 2d Regge deficit $(6-k)\pi/3$ gives a class in $\mathbb{Z}_6$ modulo $2\pi$ | FINITE COMPUTATION | A $\mathbb{Z}_6\to U(1)$ embedding and gauge interpretation are extra | `regge_climb.py` |
| HELL-C25 | On the triangle graph, $Q=d_0+d_0^*$ and $Q^2=\Delta$; separately $d_1d_0=0$ on the filled triangle | FINITE LINEAR ALGEBRA | Conditional on the supplied grading/adjoint; not physical SUSY or MSSM | `regge_climb.py` |
| HELL-W0 | First fire $\|\delta\|_1=2$ from two $0$-simplices | DEFINITION | Unit of the walk | `regge_walk.py` |
| HELL-W1–W4 | Edge $\Phi$, triangle repair + cyclic deficit class, tetra SU(2)-label fixture + $3$d deficit, $4$-simplex $\Lambda_{\mathrm{toy}}$ | TOY walk | Replayed finite fixtures; not Einstein or a gauge derivation | `regge_walk.py` |
| HELL-W5 | Three finite residuals have values $1$, $1$, and $\approx0.0768$ in first-fire units | COMPUTED TOY | Neutrino/DM/dark-energy names are mnemonic overlays, not physical identifications | `regge_walk.py` |
| HELL-W2B | Face attachment gives $H_1:1\to0$ and positive loop stiffness | COMPUTED TOY | Higgs, $W/Z$, and photon identifications are not derived | `regge_walk.py` |
| HELL-W2C | Radius-one updates give a one-edge/tick reachability bound | FINITE GRAPH FACT | The assigned speeds $1$ and $2/5$ have no constructed particle dynamics | `regge_walk.py` |
| HELL-W2D | Named dimensionless expressions evaluate to $6$ and $4\pi/D\approx142.62$ | ARITHMETIC HUNT | No electromagnetic coupling is selected or derived | `regge_walk.py` |
| HELL-W2E | Boundary-inclusive hex deficit is $6+18R$ units and diverges; $4\pi^3+\pi^2+\pi$ lies near the 2022 CODATA $\alpha^{-1}$ value | COMPUTED + POST-HOC COMPARISON | Polynomial is hand-selected and not a wall/QED theorem | `regge_alpha_wall.py` |
| HELL-W2F | After supplying $c_n=1/n$, $w(n)=c_n-c_{n+1}=1/(n(n+1))$ telescopes to $1$ | ANSATZ + EXACT SERIES IDENTITY | LR reach does not derive $c_n$; no Born rule or QED claim | `regge_alpha_wall.py` |
| HELL-W2G | Many-path $Z$ is a kernel sum; a supplied $n_e\neq0$ rules out $\chi=1$; a declared local/global evaluator gives $\Delta_E=-1$ | CONDITIONAL JOIN + BOOLEAN FIXTURE | Face/two-site mapping and QED observable are not constructed; exact $\chi$ is not computed | `path_kernel_lift.py` |
| HELL-META | Candidates ≠ authority | META | Binding | whole paper |

**Aggregate:** Class-A keepers = HELL-C0–C5, HELL-C20–C22, META. Everything SM/cosmo/BH/SUSY *as physics* above is failed, conditional, prompt, or a positive $\ell^1$ distance.
