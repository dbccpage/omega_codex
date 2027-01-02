{
  "step": "TS-FRONTIER-001",
  "mode": "CONSTRUCT",
  "parent_demand": "Construct a presentation-independent joint history kernel for four relational histories that remains positive and causal through first nonlinear back-reaction order O(G²), or isolate the narrowest obstruction.",
  "frontier": "D",
  "source_cards_used": ["K", "J", "R"],
  "bindings_missing": [
    "The supplied cards give Phi_1 and Gamma_2 definitions, but no Xi definition: Xi is UNBOUND and unused here.",
    "No O(G²) graviton self-energy, counterterm, retarded-boundary, or full GR Ward-identity calculation is bound in the supplied material."
  ],
  "premises": [
    "The explicit model is a two-level quantum mediator H = C² with two classical binary source controls a,b ∈ {0,1}, applied chronologically as U_{ab}=exp(-i b g Y)exp(-i a g X), using Pauli X,Y.",
    "g is real and c=cos g, s=sin g; the small-coupling statements are expansions g→0.",
    "For each history the record vector is v_{ab}=U_{ab}|0>, and the joint kernel is the Gram matrix K_{h,h'}=<v_h|v_{h'}>.",
    "This is a finite causal-response toy, not a gravitational model, not a general-covariant construction, and not a regulator-independent quantum-gravity calculation."
  ],
  "claim": {
    "statement": "In the stated finite four-history model there is a normalized, Hermitian, positive-semidefinite kernel with a rephasing-invariant nonzero O(g²) Bargmann phase and a branch-dependent causal response. Through O(g²) it realizes the K-card form with Phi_s=Phi_a=-g²+O(g⁴), Gamma_A=Gamma_B=g²/2+O(g⁴), and Gamma_AB=O(g⁴). Consequently its phase cannot be a pure action phase: O(g²) decoherence is mandatory. More generally, any normalized PSD kernel with all off-diagonal moduli equal to one and a nonzero cycle phase is impossible.",
    "status": "PROVED",
    "scope": "Exact finite-dimensional kernel for two sequential binary classical controls on one two-level mediator; positivity and loop identities are exact. The O(g²) influence-parameter identification and any comparison with GR are perturbative statements. This is a finite checkpoint only.",
    "evidence": "Explicit Gram representation below; the global pure-phase no-go follows from rank-one factorization of a PSD matrix with diag 1 and unit off-diagonal moduli."
  },
  "witness_or_certificate": "Let c=cos g, s=sin g. Define v_00=(1,0), v_10=(c,-i s), v_01=(c,s), and v_11=(c²+i s², c s(1-i)). These are exactly exp(-igX)|0>, exp(-igY)|0>, and exp(-igY)exp(-igX)|0>. Put K_{h,h'}=<v_h|v_{h'}>; diagonal entries are 1 and K is PSD of rank at most 2. Relevant entries are <v_00|v_10>=c, <v_00|v_01>=c, <v_00|v_11>=c²+i s², <v_10|v_01>=c²+i s², <v_10|v_11>=c(1+2i s²), and <v_01|v_11>=c. The rephasing-invariant four-cycle product is C=K_{00,10}K_{10,11}K_{11,01}K_{01,00}=c⁴(1+2i s²), so |C|=c⁴ sqrt(1+4s⁴) and arg(C)=arctan(2s²)=2g²+O(g⁴). Expanding the pair phases gives Phi_s=Phi_a=-g²+O(g⁴); with Gamma=-ln|K|, Gamma_A=Gamma_B=g²/2+O(g⁴) and Gamma_AB=O(g⁴). The nonzero loop phase therefore coexists with PSD only with accompanying O(g²) modulus loss.",
  "countermodel_or_test": "Test 1 (pure phase): if diag K=1, |K_{ij}|=1 and K≥0, a Gram representation forces K_{ij}=u_i^*u_j, so every cycle product equals 1; any nonzero loop phase is excluded. Test 2 (commuting rival): setting X=Y, or replacing the two noncommuting couplings by commuting diagonal operators, makes the sequential order irrelevant and removes the loop phase while retaining a real Gram kernel, so such rivals do not reproduce the O(g²) effect. Test 3 (coordinate warning outside the toy): in Schwarzschild isotropic versus areal radius, rho=R-GM/c²-(GM/c²)²/(4R)+O(G³), so coordinate-point identification across differently sourced branches already acquires an O(G²) ambiguity; a relational anchor must replace it. This test does not supply a GR kernel and is not counted as one.",
  "presentation_map": {
    "source": "Source-labelled amplitudes v_{ab} in a chosen mediator Hilbert-space basis, with arbitrary local history phases and arbitrary U(2) basis of C².",
    "target": "The Gram matrix K and its rephasing-invariant loop invariant C, together with |K_{h,h'}| and Gamma_{h,h'}.",
    "kind": "Finite Gram representation with local U(1) rephasing quotient and common unitary basis transport.",
    "preserves": ["Hermiticity", "normalization", "positive semidefiniteness", "pairwise moduli", "closed-cycle phase products"],
    "forgets": ["individual history phases", "the chosen orthonormal basis of C²", "single-history global phase", "any diffeomorphism or metric information, which the toy lacks"]
  },
  "obstruction_before": [
    "The linear fixed-background K-card kernel supplies first-order phase data but no explicit second-order branch-dependent response.",
    "A nonzero cycle phase in a unit-modulus pure-phase kernel is incompatible with PSD.",
    "Coordinate point-matching across differently sourced branches is not presentation independent."
  ],
  "obstruction_after": [
    "In the finite toy the cycle/PSD conflict is resolved by a computable O(g²) decoherence sector; a pure-phase interpretation through O(g²) is excluded.",
    "The same obstruction does not yet bind real GR because graviton self-interaction, constraint/Ward structure, retardation, counterterms, and relational branch transport are absent.",
    "The Schwarzschild O(G²) coordinate mismatch shows why pointwise branch identification cannot be assumed, but a relational map for the four-history kernel remains unbuilt."
  ],
  "discharged_lifts": [
    "Constructed an explicit normalized, Hermitian, PSD four-history kernel with a second-order causal phase.",
    "Computed an exact rephasing-invariant four-cycle Bargmann phase and exact modulus.",
    "Quantified the accompanying O(g²) decoherence and showed noncommutativity is essential.",
    "Separated the invariant kernel data from local history rephasings and mediator-basis choice."
  ],
  "anticipated_lifts": [
    "Replace the two-level mediator by a retarded scalar field with a nonlinear cubic interaction and derive the first nonzero branch-dependent O(g²) coefficient while checking composition and positivity.",
    "Couple matter to the metric and graviton self-interaction at post-Minkowskian O(G²), enforcing the contracted Bianchi/Ward identity and specifying the regularization and counterterm scheme.",
    "Supply a relational clock/rod map across branch-dependent metrics and insert it into the four-history kernel, with Schwarzschild O(G²) redshift and radial null travel as a benchmark.",
    "Show either a full observable-algebra positivity theorem or an explicit physical-state/domain counterexample for the regulated continuum kernel."
  ],
  "proof_debt": [
    "No gravitational back-reaction: the mediator is a two-level system, not a metric or graviton field.",
    "No diffeomorphism invariance, constraint algebra, conserved total stress tensor, or relational branch transport beyond U(1) rephasing.",
    "No radiation, retarded boundary condition, or other genuine spacetime causal asymmetry; only sequential noncommutativity is represented.",
    "No UV regulator, counterterm, renormalization prescription, continuum limit, or universal O(G²) coefficient.",
    "The finite Gram space has rank at most 2 and therefore cannot represent four independent history states; this dimensional restriction must not be lifted by assertion.",
    "No derivation that the O(g²) coefficient is universal or protected; a rival classical stochastic model with additional hidden variables has not yet been classified."
  ],
  "basin_break": {
    "old": "Seeking a pure action phase on four histories identified by fixed coordinates or unchanged linear-exchange data.",
    "new": "Treating the kernel as a PSD Gram/object with a rephasing-invariant loop plus an inseparable decoherence sector, while separating finite causality from metric back-reaction.",
    "reason": "The exact toy shows that a nonzero second-order loop requires O(g²) coherence loss, and the Schwarzschild expansion shows coordinate matching cannot substitute for relational transport."
  },
  "domain_candidate": null,
  "method_candidate": {
    "name": "Finite causal Gram and Bargmann-loop audit",
    "input": "Four history vectors v_h generated by two ordered source interventions on a finite mediator, with K_{h,h'}=<v_h|v_{h'}>.",
    "output": "Exact PSD certificate, pair moduli, decoherence parameters, cycle phase product, and rephasing-invariant obstruction to a pure-phase interpretation.",
    "preconditions": ["A declared finite Hilbert-space realization of every history", "A fixed chronological intervention order", "The kernel is the Gram overlap, not an arbitrary matrix"],
    "failure_witness": "Unit-modulus PSD kernel with nonzero cycle phase; equivalently K_{00,10}K_{10,11}K_{11,01}K_{01,00} not equal to 1 in phase when all moduli are 1.",
    "candidate": true
  },
  "antibody_candidate": {
    "trigger": "A proposed O(G²) or finite-coupling joint kernel asserted from phases alone, or a cycle phase claimed without a positivity/decoherence budget.",
    "counterexample": "The exact four-history Gram kernel above has nonzero loop phase 2g²+O(g⁴) only together with |K|<1 at O(g²); setting all moduli to one destroys PSD or forces the loop to vanish.",
    "scope": "Finite-dimensional PSD Gram kernels with diagonal normalization; not a statement about non-Gram boundary functionals.",
    "candidate": true
  },
  "lfir_signature": {
    "types_hash_pending": true,
    "shape": "Four-history Gram kernel with exact loop product and decoherence parameters; relational/GR lift still open.",
    "required_bindings": ["ambient relational dynamics", "branch-to-branch relational transport", "conserved source/constraint sector", "regulator and O(G²) counterterm prescription"]
  },
  "next_step": {
    "demand": "Attempt to refute or break the finite Gram construction before promoting any part of it to a continuum or gravitational statement.",
    "options": [
      "Replace the two-level mediator by a classical retarded scalar field and test whether the third-order vertex can match the loop phase with the same or smaller positivity cost.",
      "Seek a competing commuting or classical-stochastic model that reproduces all measured |K| values and cycle phases; if found, record it as a nonuniqueness countermodel.",
      "Work backward from the Schwarzschild O(G²) clock/radar benchmark to determine whether a relational transport can be inserted without changing PSD."
    ],
    "chosen": "Test a retarded scalar-field mediator and a commuting/classical-stochastic rival against the exact Gram witness, checking which O(g²) data are actually selected.",
    "reason": "ATTACK must determine whether the toy's noncommutative loop is a generic causal requirement or an artifact of the two-level mediator, and whether hidden classical data can erase the claimed selection.",
    "context_cards": ["K", "J", "R"],
    "next_triplet": null
  },
  "verdict": "advance",
  "check": null
}