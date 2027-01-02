{
  "step": "TS-FRONTIER-014",
  "mode": "ATTACK",
  "parent_demand": "Construct, or prove impossible under precisely stated premises, a presentation-independent dynamical comparison calculus whose representations recover relational clock/causal/gravitational response with self-coupling, quantum interference and noncommuting comparison-response, classical action plus quantum repair, compatible quantum/relativistic predictions for the same nonlinear shared histories, and the forced/free/empirical/incompatibility distinction.",
  "frontier": "C",
  "source_cards_used": ["R", "J", "prior:TS-FRONTIER-013", "prior:TS-FRONTIER-011"],
  "bindings_missing": [
    "Actual repo definitions of Phi_1/Gamma_2/Xi are UNBOUND; only extracted declarations (E0003, E0869) are supplied and their naive weighted-l1 forms are not presentation-independent.",
    "No resolved repository revision/path for the historical Two Ships sources; supplied attachments are contextual, not the latest branch.",
    "No licensed operational definition of a 'phase reference' inside relational histories; the attack below must import one explicitly."
  ],
  "premises": [
    "Import cost paid: finite real/complex vector spaces, inner products, Hermitian PSD Gram kernels, and the quadratic recombination rule are mathematical presentations only; no physical Hilbert space, Born rule as ontology, background metric, clock, gauge, or ambient container is asserted.",
    "CHSH/Bell test imports: tensor composition of two declared subsystems, local measurement operators, a linear probability functional on commuting outcome events, and a no-signalling cut. Contextuality (KCBS-type) imports: a single system, a cover by contexts, and same-measurement-over-context equivalence; it does NOT import subsystem tensor product or a state-observable algebra.",
    "Boxworld imports only the 16-cell no-signalling polytope on (2,2,2,2); it imports no Hilbert space, no amplitudes, no phases, and no subsystem composition.",
    "Step-13 Gram presentation imports: a finite alternative set, an inner-product space, diagonal U(1) rephasing as presentation change, and an admissible coherent recombination with licensed scalars.",
    "The attack adds one structural import: a globally consistent complex structure J (equivalently a fixed family of real phase rotations R_phi). This is a phase-reference import, structurally analogous to an absolute clock in relational dynamics; it is recorded as a cost, not derived.",
    "No host/Nano computation, no Lean compilation, no independent code replay was executed; all arithmetic below is hand-exact and check=null."
  ],
  "claim": {
    "statement": "ATTACK result: the Step-13 real-versus-complex discriminant is REFUTED as a separation between physical theories and RETAINED, with narrowed scope, as a separation between two declared recombination calculi. (1) CHSH violation does not force complex amplitudes: an explicitly real model on R^4 with real symmetric observables attains the Tsirelson-maximal value S=2*sqrt(2), S^2=8>4, with all four correlators real (1/sqrt2,1/sqrt2,1/sqrt2,-1/sqrt2). (2) Realification equivalence: for any complex Hilbert space, the realification with J (multiplication by i) is a real inner-product space in which every phase multiplication e^{i*phi} is a real orthogonal operator R_phi=cos(phi)I+sin(phi)J; hence any phase-sensitive coherent recombination is exactly reproduced by real vectors, real scalar coefficients, and one licensed real operator. Applied to the Step-13 K3 witness, the discriminating value 4+sqrt(2) (direct convention) or 4 (bra-side convention of Step 13) is produced by w_1+w_2+R_{pi/4}w_3 in R^6 using only real scalars. (3) Therefore the separation holds only against real presentations whose admissible recombinations are restricted to real scalars on the same alternatives with no licensed J; it is a compositional-declaration separation, not an empirical or theoretical one. (4) Certificate-function independence: CHSH values, Bell inequalities, noncontextuality inequalities, and Boxworld membership are functions of outcome-probability tables only, hence are blind to the rephasing-invariant cycle B=K_12K_23K_31; conversely B is invisible to any probability table. Boxworld is the control: a maximally contextual, maximally nonlocal box (PR vertex, S=4 exactly) has zero complex structure. (5) Consequence for the summit: demand 2 (interference plus noncommuting response) cannot be certified by the Bell/contextuality toolchain; certifying it requires licensing a global phase-reference composition rule, which is itself a structural import of the same kind as an absolute clock.",
    "status": "PROVED",
    "scope": "Finite declared alternatives, finite-dimensional real and complex Gram kernels, diagonal rephasing, the explicitly stated coherent recombination rule, and the four-corner CHSH/Boxworld tables. No infinite-dimensional domain, no continuum, no local tomography, no physical clock/rod/radar, no gauge or diffeo transport, no weak-field spin-2 action, no O(G^2) back-reaction, no regulator, no UV completion, and no selection of Hamiltonian, mediator, metric, or repair.",
    "evidence": "Real CHSH witness: psi=(1/sqrt2)(1,0,0,1) in basis (00,01,10,11); A_0=diag(1,1,-1,-1); A_1=sigma_x(x)I; B_0=(I(x)(sigma_z+sigma_x))/sqrt2; B_1=(I(x)(sigma_z-sigma_x))/sqrt2, with sigma_z-sigma_x=[[1,-1],[-1,-1]]. All matrices real symmetric, psi real. Correlators E_00=E_01=E_10=1/sqrt2, E_11=-1/sqrt2, verified both by matrix entry sums and by operator algebra (sigma_z(x)sigma_z>=1, sigma_x(x)sigma_x>=1, cross terms 0). S=E_00+E_01+E_10-E_11=4/sqrt2=2*sqrt2. Realification isometry: Phi(x+iy)=(x,y), <Phi u,Phi v>_R=Re<u,v>, Phi(e^{i phi}v)=R_phi Phi(v), R_phi orthogonal, R_phi^T R_phi=I; hence ||sum c_h v_h||^2_C=||sum_h Phi(c_h v_h)||^2_R, and with licensed R_phi the same number is computable with real coefficients. K3 Gram vectors in C^3: v_1=(1,0,0), v_2=(1/2,sqrt3/2,0), v_3=(1/2,-1/(2sqrt3)+i/sqrt3,1/sqrt3) realize K=[[1,1/2,1/2],[1/2,1,i/2],[1/2,-i/2,1]] exactly (checked: <v_2,v_3>=1/4+(-1/4+i/2)=i/2, <v_3,v_3>=1/4+5/12+1/3=1, det=1/4>0). Boxworld PR vertex: p(ab|xy)=(1/2)delta_{a xor b, xy}; marginals uniform (1/2) independent of the other setting, so no-signalling holds exactly; E(x,y)=(-1)^{xy}, giving S=1+1+1-(-1)=4 exactly."
  },
  "witness_or_certificate": "Two exact certificates. (A) Real Tsirelson witness (destroys 'CHSH forces complex'): real state and real observables above give S^2=8 with every entry rational or sqrt2; the local bound S<=2 applies to any correlation table, so the violation is genuine and entirely real. (B) Realification witness (destroys 'the K3 cycle separates theories'): in R^6 with interleaved (Re,Im) coordinates, w_1=Phi(v_1), w_2=Phi(v_2), w_3=Phi(v_3), J=block-diagonal 2x2 rotations by pi/2, R_{pi/4}=cos(pi/4)I+sin(pi/4)J; then ||w_1+w_2+R_{pi/4}w_3||^2_R equals the complex value 4+sqrt(2) (direct convention) or 4 (Step-13 bra-side convention), both outside the real-sign set {1,3,5}. Only real scalars 1,1,1 and one licensed real operator are used. UNEXECUTED reproducible code (marked honestly, not run): python sympy snippet constructing A_0,A_1,B_0,B_1 as 4x4 real matrices, psi, computing psi.T*A*sigma_z*B*psi and the four correlators, plus the 6-vector realification and R_{pi/4}; exact rationals/surds preferred, no numerics. No host check was performed.",
  "countermodel_or_test": "Strongest rival reproducing the same records without the complex interpretation: real quantum mechanics on the realification with a globally licensed complex structure J. It reproduces every record including phase-sensitive recombinations, at the cost of importing J (a global phase reference), which is not derivable from outcome probabilities and is structurally an absolute-clock import in relational terms. Bounded rival classification: (i) real vectors with no licensed J and real-scalar-only recombination -- separated from complex by the K3 cycle (Step 13 witness survives); (ii) real vectors with a globally consistent J -- empirically equivalent to complex, so no presentation-independent functional can prefer one; (iii) context-dependent J (different phase conventions per branch/context) -- an unrestricted oracle for finite tables, not excluded and uninformative; (iv) Boxworld/PR box -- reproduces maximal nonlocality and contextuality with zero complex structure, so it separates 'nonclassical composition' from 'amplitude grammar'; (v) unrestricted signed phase-space measures -- can fit any finite expectation table and remain outside scope only under declared resource, locality, intervention, and composition bounds. Note also a convention audit: Step 13 states the phase-sensitive value as 4+cos(phi)-sin(phi) while its printed matrix with K_23=i/2 under the direct convention gives 4+cos(phi)+sin(phi); the witness is unaffected because 4+sqrt(2) is also outside {1,3,5}, but the convention must be fixed before any continuum use.",
  "presentation_map": {
    "source": "Step-13 complex Hermitian Gram presentation with admissible coherent recombination and diagonal U(1) rephasing, read as a real-versus-complex theory separation.",
    "target": "Real-vector presentation on the realification R^{2n} with a licensed globally consistent complex structure J (real phase operators R_phi), plus the declared recombination calculus as an explicit compositional import.",
    "kind": "Attack-induced narrowing: a change of presentation with an added structural import (global phase reference). Not an invertible re-presentation of the same data, not a parameter limit, not an approximation, not a projection-as-identification, and not an intervention.",
    "preserves": [
      "Diagonal normalization and Hermitian/real-symmetric PSD structure",
      "The rephasing-invariant cycle B=K_12K_23K_31 and its nonreality",
      "All outcome-probability tables (real-linear functionals are invariant under the realification passage)",
      "The exact Step-11 negative-determinant obstruction to unchecked pairwise-rate/PSD inference"
    ],
    "forgets": [
      "Any claim that complex amplitudes are empirically or theoretically forced over real amplitudes",
      "Any claim that CHSH, Bell, or contextuality tests certify interference or complex structure",
      "Any identification of the finite alternatives with physical spacetime points, clocks, rods, or sources",
      "Any claim that Gram positivity or a common observable algebra selects a Hamiltonian, mediator, metric, conserved source, or dynamics"
    ]
  },
  "obstruction_before": [
    "Step 13 presented the nonreal cycle B=i/8 plus a phase-sensitive intervention as a discriminator between real and complex amplitude presentations, leaving open whether the discrimination is empirical or merely declared.",
    "The operational licensing of the phase-sensitive recombination was assumed, not derived; no account was given of what structural import (phase reference) it requires.",
    "No control existed showing that standard nonclassicality tools (CHSH, Bell, contextuality, Boxworld) are orthogonal to the real/complex question, risking conflation of frontier C with frontier A.",
    "Phi_1/Gamma_2/Xi remained UNBOUND, so no presentation-independent obstruction functional was available."
  ],
  "obstruction_after": [
    "New proved obstruction: the realification equivalence shows complex amplitude records are reproducible by real vectors plus one licensed global complex structure J; hence the Step-13 separation is a declaration-level separation conditional on restricting recombination scalars, not a theory separation.",
    "New proved independence: probability-table tests (CHSH, Bell, noncontextuality inequalities, Boxworld membership) are blind to the rephasing cycle B; only recombination-norm tests with licensed complex scalars can see it. The standard toolchain cannot certify demand 2.",
    "New structural import recorded: licensing J is equivalent to licensing a global phase reference, which in relational terms is an absolute clock/phase import; this is a cost, not a derived fact, and it mirrors the relational-clock obstruction on frontier A/E.",
    "Retained: the K3 witness survives as a valid Gram kernel (explicit C^3 realization, det=1/4) and the Step-11 K4 negative-determinant certificate remains valid.",
    "Still unresolved: no bounded-resource characterization of signed phase-space rivals; no proof that a phase reference can be defined inside purely relational or gauge-invariant histories; no local-tomography or multipartite extension; no weak-field, O(G^2), regulator, or constraint-algebra structure; no selection of dynamics."
  ],
  "discharged_lifts": [
    "L14-REAL-CHSH: proved an explicit real-amplitude model attains S=2*sqrt(2) (S^2=8), refuting 'CHSH violation forces complex amplitudes'.",
    "L14-REALIFICATION-EQUIV: proved the realification isometry and the phase-operator simulation, converting the Step-13 separation from a theory separation into a declared-calculus separation.",
    "L14-CERTIFICATE-INDEPENDENCE: proved that outcome-probability functionals are blind to the rephasing cycle, with Boxworld/PR as the zero-complex-structure contextual control.",
    "L14-IMPORT-COST: identified the phase reference (global J) as the exact structural import required, and linked it to the relational absolute-clock obstruction."
  ],
  "anticipated_lifts": [
    "L15 ASCEND (anticipated, next step): either (a) move to the conserved-source weak-field spin-2 two-contour benchmark carrying the cycle discriminant only as a local consistency check, or (b) move to relational phase-reference/clock import analysis on frontier A/E, since the attack shows the complex structure is a clock-like import.",
    "L16 (anticipated): determine whether a phase reference can be operationally defined inside relational histories without importing an absolute clock; proof debt: no gauge/diffeo transport supplied.",
    "L46/L52 (anticipated): construct the conventional conserved-source weak-field spin-2 response and the first nonlinear O(G^2) branch-dependent coefficient; proof debt: continuum, gauge, and regulator apparatus absent.",
    "L18 (ninth-step frontier report, anticipated): report blocked frontiers A, B, D, E, F."
  ],
  "proof_debt": [
    "No host/Nano computation, no Lean compilation, no independent code replay; check=null; all arithmetic hand-exact. The supplied SymPy snippet is UNEXECUTED.",
    "Convention audit open: Step 13's printed K3 with K_23=i/2 gives 4+cos(phi)+sin(phi) under the direct recombination convention, not the stated 4+cos(phi)-sin(phi); the witness survives but the convention must be fixed before continuum use.",
    "No bounded-resource characterization of signed phase-space or context-dependent-J rivals; unrestricted oracles remain outside scope only by explicit resource, locality, intervention, and composition declarations.",
    "No proof that a global phase reference (complex structure J) is operationally licensable inside purely relational or gauge-invariant histories; it is currently imported.",
    "No local-tomography, tensor-composition, multipartite, or infinite-dimensional extension of the cycle discriminant.",
    "Phi_1/Gamma_2/Xi remain UNBOUND; naive weighted-l1 norms are not presentation-independent without a declared U-invariant norm and transport.",
    "No physical clock/rod/radar or diffeo-invariant transport between branch-dependent metrics; finite labeled graphs and finite amplitude transports are not physical diffeo transports.",
    "No conserved-source weak-field spin-2 radiation/causal-asymmetry derivation, retarded commutator, light-cone condition, Ward/Bianchi identity, or gravitational self-coupling.",
    "No O(G^2) nonlinear branch-dependent metric/causal response coefficient, counterterm, renormalization, or EFT-versus-UV-completion distinction.",
    "No regulator-controlled constraint/observable algebra with ordering terms, structure functions, and gauge transformations.",
    "No ANA-301 continuum Fisher variation, higher-dimensional local/biharmonic rigidity, or unique Fisher-repair selection/failure criterion.",
    "No bounded-rival elimination selecting dynamics, Hamiltonian, mediator, or quantum repair; common Gram or observable data do not select these.",
    "No compatible quantum/relativistic prediction for the same nonlinear shared histories under back-reaction; the forced/free/empirical/incompatibility separation remains incomplete.",
    "Infinite/transfinite quotient, nonlinear post-processing, and Cantor-shift refinement obstructions from earlier records remain active."
  ],
  "basin_break": {
    "old": "Finite Gram presentation hierarchy in which the nonreal rephasing cycle B and a phase-sensitive intervention are read as an empirical real-versus-complex theory separation.",
    "new": "Independence of certificate functionals (rephasing cycle versus probability-table tests) plus phase-reference-as-relational-clock import, with the real/complex question relocated to the level of declared recombination calculus and structural imports.",
    "reason": "The attack produced two exact witnesses (real Tsirelson CHSH; realification simulation of the K3 phase record) that destroy the theory-separation reading while preserving a narrower declaration-level separation. Continuing to refine the Gram hierarchy inside the old basin would only re-derive the same conditional separation; the basin must break to the import/obstruction analysis that the witnesses expose."
  },
  "domain_candidate": {
    "owner": "Frontier C with import to A/E",
    "result": "Comparison-record domain with three independent invariance groups: diagonal U(1) rephasing (Gram cycles), local measurement relabelling (contexts), and no-signalling permutations (Boxworld). Their certificate functionals are pairwise non-comparable; only the first is visible to recombination-norm tests.",
    "status": "PROVED for the finite declared cases; UNRESOLVED for infinite/measurable domains and for physical gauge/diffeo transports."
  },
  "method_candidate": {
    "name": "Realification-plus-licensed-phase-operator reduction",
    "input": "A complex Hermitian PSD Gram kernel K on finite alternatives with an admissible coherent recombination family.",
    "output": "A real symmetric PSD kernel on the realification R^{2n} plus a globally consistent family of real orthogonal phase operators R_phi, reproducing every recombination norm exactly.",
    "preconditions": [
      "Finite alternative set and finite-dimensional spaces",
      "A globally consistent complex structure J licensed once across all branches/contexts",
      "Recombination coefficients treated as operators, not scalars, in the real presentation"
    ],
    "failure_witness": "If the protocol licenses only a subset of pairwise phase relations (e.g., phases only between neighboring branches in a fixed graph, with no transitivity), no single consistent J-family exists and the separation is restored; minimal witness: a 3-branch cycle where two pairwise phases are licensed and composition forces the third to a value contradicted by the records. Status: CONJECTURE, not proved here.",
    "candidate": true
  },
  "antibody_candidate": {
    "trigger": "A recombination structure whose required relative phases do not form a globally consistent abelian 1-cochain, or a nonabelian/multi-level internal phase structure on the same alternatives.",
    "counterexample": "A K=4 kernel whose cycle invariants around two disjoint cycles cannot be realized by any single commuting family of real rotations on the fixed realification without enlarging the auxiliary space or licensing additional operators; the real-scalar-only separation then re-emerges at the level of the structure group rather than the scalar field.",
    "scope": "Finite declared alternatives with licensed phase operators; no continuum, gauge, or diffeo claim.",
    "candidate": true
  },
  "lfir_signature": {
    "types_hash_pending": true,
    "shape": "K : Gram(alternatives) -> Hermitian PSD ; rephasing : U(1)^n acts by K -> D K D^dag ; cycle : B(K)=K_12 K_23 K_31 ; realification : Phi : C^n -> R^{2n} with J^2=-I ; phase_operator : R_phi = cos(phi) I + sin(phi) J ; probability_table : real-linear functional blind to B ; boxworld : no-signalling polytope with PR vertex S=4",
    "required_bindings": [
      "Actual Phi_1/Gamma_2/Xi definitions from repo (UNBOUND)",
      "Operational licensing rule for a global phase reference inside relational histories",
      "Bounded-resource declaration for signed phase-space and context-dependent-J rivals"
    ]
  },
  "next_step": {
    "demand": "Step 15 ASCEND: choose between (a) the conserved-source weak-field spin-2 two-contour benchmark with apparatus, radiation, and causal asymmetry, carrying the cycle discriminant only as a local consistency check, or (b) frontier A/E relational phase-reference/clock import analysis, since the attack shows the complex structure is a clock-like structural import. Either way, retain the narrowed declaration-level separation and the certificate-independence obstruction.",
    "options": [
      "ASCEND to the conserved-source weak-field spin-2 two-contour benchmark: build the linearized action/response with conserved source, radiation, and retarded causal asymmetry, quotienting local rephasings, as the first continuum checkpoint toward demand 1 and 4.",
      "ASCEND to frontier A/E: analyze whether a global phase reference (complex structure J) can be operationally defined inside relational histories without importing an absolute clock, making the import cost explicit and testing the clock/phase analogy.",
      "ASCEND to frontier B: classify bounded signed phase-space and context-dependent-J rivals under explicit resource, locality, intervention, and composition bounds, to decide whether the real/complex question is unidentifiable rather than settled."
    ],
    "chosen": "ASCEND to frontier A/E relational phase-reference/clock import analysis (option 2), because the attack's central finding is that the complex structure is a clock-like import; resolving that import first prevents the continuum benchmark from silently assuming a phase reference.",
    "reason": "The attack relocated the real/complex question from empirical content to structural imports. The summit's demand 1 (relational clocks) and demand 2 (interference) now share a single obstruction: an absolute reference. Resolving the import cost before importing continuum gravitational structure is the cheapest path that does not conceal a missing hypothesis.",
    "context_cards": ["R", "J", "prior:TS-FRONTIER-013", "prior:TS-FRONTIER-012"],
    "next_triplet": null
  },
  "verdict": "branch",
  "check": null
}