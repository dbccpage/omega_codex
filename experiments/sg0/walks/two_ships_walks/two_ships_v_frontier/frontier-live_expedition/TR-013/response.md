{
  "step": "TS-FRONTIER-013",
  "mode": "CONSTRUCT",
  "parent_demand": "Construct, or prove impossible under explicitly stated premises, a presentation-independent dynamical comparison calculus whose representations recover relational clock/causal/gravitational response and self-coupling, quantum interference and noncommuting comparison-response, classical action plus quantum repair, compatible quantum/relativistic predictions for the same nonlinear histories, and the forced/free/empirical/incompatibility distinction.",
  "frontier": "C",
  "source_cards_used": ["R", "prior:TS-FRONTIER-011", "prior:TS-FRONTIER-012"],
  "bindings_missing": [
    "Xi is not defined in the supplied cards or prior records; the obstruction-functional vector remains UNBOUND in its Xi component. Phi_1 and Gamma_2 appear only as REPORTED atlas formulas and were not independently replayed.",
    "No physical relational-clock/rod/radar implementation or diffeomorphism-invariant branch transport is bound.",
    "No continuum, regulator, conserved-source weak-field, or O(G^2) response binding is present."
  ],
  "premises": [
    "All comparison-record sets are finite. Real and complex inner-product spaces are mathematical presentations, not claimed physical Hilbert spaces.",
    "A coherent recombination of history vectors with coefficients c_h is assigned norm-squared probability by the declared record rule; this Born-like quadratic rule is imported explicitly and not derived from coarse probabilities.",
    "Diagonal rephasing K_hh' -> e^{i(theta_h-theta_h')} K_hh' is treated as presentation change, not as an intervention or physical transport.",
    "A phase-sensitive intervention may apply scalar relative phases to a declared history branch. A real-scalar amplitude presentation can supply only real multipliers, so branches receive signs +/-1, not a nontrivial complex scalar.",
    "The signed-measure rival is restricted here to scalar real weights on the declared history atoms, with linear extension under disjoint alternatives. Arbitrary auxiliary phase-space quasiprobabilities are explicitly outside this restriction and are recorded as a rival, not excluded.",
    "No host execution, Nano check, Lean compilation, or independent code replay was performed; the finite algebra below is hand exact and check=null."
  ],
  "claim": {
    "statement": "Finite comparison-presentation theorem. (1) Coarse positive probabilities on declared alternatives do not determine any off-diagonal Gram data or interference contrast. (2) A signed real scalar measure on the same atom algebra is first-order additive and, without an auxiliary phase-space frame, does not supply the second-order coherent cross term ||v+w||^2-||v||^2-||w||^2=2 Re<v,w>; it is therefore not equivalent to a real or complex amplitude presentation. (3) Real amplitude records are exactly real symmetric positive-semidefinite Gram kernels K; complex records are complex Hermitian positive-semidefinite Gram kernels. The cycle invariant B(K)=K_12 K_23 K_31 is invariant under diagonal rephasing. If B is nonreal no diagonal rephasing makes K real, so no real-scalar Gram presentation matches all phase-sensitive records. The normalized positive-definite K3 matrix K=[[1,1/2,1/2],[1/2,1,i/2],[1/2,-i/2,1]] has B=i/8 and implements the separation: the phase-sensitive combination c=(1,1,e^{i*pi/4}) gives norm-squared 4, whereas any real amplitude matching the same real-part data can give only 1, 3, or 5 under relative signs +/-1. (4) Real-part observations alone do not separate real from complex amplitude presentations: if K is Hermitian PSD then Re(K) is real symmetric PSD, so a real Gram realization always exists for the real-part data. (5) None of these presentations selects a Hamiltonian, mediator, metric, conserved source, or gravitational dynamics. The separations are conditional on the declared interventions and bounded latent resources; an unrestricted signed phase-space oracle can fit finite expectation tables and is not excluded.",
    "status": "PROVED",
    "scope": "Finite declared history alternatives, finite-dimensional real or complex Gram kernels, diagonal rephasing, and the explicitly stated scalar relative-phase intervention or its real +/-1 restriction. No infinite-dimensional, continuum, local-tomographic, physical-clock, gauge, metric, weak-field, self-coupling, or regulator claim.",
    "evidence": "For K3: 2x2 principal minor is 3/4 and det K=1-3*(1/2)^2+2 Re(B)=1/4>0 because Re(B)=0; hence K is positive definite. B=(1/2)(i/2)(1/2)=i/8. Under K'_{ij}=e^{i(theta_i-theta_j)}K_{ij}, the product around the 3-cycle is unchanged, so nonreality cannot be removed by diagonal rephasing. For c=(1,1,e^{i phi}), direct expansion gives ||sum c_i v_i||^2=4+cos(phi)-sin(phi), equal to 4 at phi=pi/4. With real relative signs only, the four sign patterns give 5,3,3,1. If K is Hermitian PSD and x is real, x^T Re(K)x=Re(x^T K x)>=0, proving Re(K) PSD. The K4 negative-determinant certificate from Step 11 is retained as the general warning that pairwise and proper-minor checks do not replace Gram positivity."
  },
  "witness_or_certificate": "Exact K3 certificate: K=[[1,1/2,1/2],[1/2,1,i/2],[1/2,-i/2,1]], leading minors 1, 3/4, 1/4, cycle B=i/8 not real. Instrument vector c=(1,1,e^{i*pi/4}) yields 4; real sign combinations (1,+/-1,+/-1) yield {5,3,3,1}. Step-11 K4 PSD-failure certificate remains K=[[1,1/4,1/2,15/16],[1/4,1,1/60,1/2],[1/2,1/60,1,1/4],[15/16,1/2,1/4,1]], with all proper principal minors positive and det=-1351/921600<0.",
  "countermodel_or_test": "Controls and rivals: (i) If only real-part or real-coefficient recombinations are observed, Re(K) is PSD and a real Gram model exists, so complex amplitudes are not forced. (ii) A realification that adjoins a complex structure J or an ancilla carrying J can reproduce complex arithmetic only by importing the declared complex presentation; it is not a real-scalar rival under the premise, and must be audited separately if J itself is operationally licensed. (iii) A signed Wigner-type measure on an unrestricted auxiliary phase space can reproduce any finite linear expectation table and can produce positive values on selected observables while negative elsewhere; it is not excluded by these observations. Bounding its dimension, locality, allowed observables, or requiring global refinement compatibility would be a new assumption. (iv) A signed scalar measure that may use context-dependent arbitrary functions is likewise an unrestricted oracle for finite tables. (v) All four presentations can fit a single diagonal probability vector; only compatible interference and phase-sensitive interventions distinguish them. (vi) Even complex Gram data do not select a Hamiltonian or mediator, as a finite-dimensional Gram realization or a classical spectral mixture can realize any finite PSD K.",
  "presentation_map": {
    "source": "Coarse positive probabilities, scalar signed measures, real Gram kernels, and complex Hermitian Gram kernels over the same declared finite alternatives.",
    "target": "Structural Gram/positivity classification plus the rephasing-invariant three-cycle phase and phase-sensitive intervention test.",
    "kind": "Family-level comparison and strict discriminant, not a single invertible change of presentation, parameter limit, approximation, or physical transport.",
    "preserves": [
      "Diagonal normalization and Born-rule quadratic recombination where imposed",
      "Real symmetric PSD form for real amplitudes and Hermitian PSD form for complex amplitudes",
      "The diagonal U(1)-rephasing invariant B=K12K23K31",
      "Real-part agreement between a complex representation and Re(K) under real-coefficient interventions",
      "The Step-11 negative-determinant obstruction to unchecked pairwise-rate/PSD inference"
    ],
    "forgets": [
      "Any claim that scalar signed additivity is equivalent to second-order amplitude interference",
      "Any claim that coarse diagonal probabilities determine a Gram matrix",
      "Any claim that real-part data alone select complex over real amplitudes",
      "Any identification of the three finite test alternatives with physical spacetime points, clocks, roads, or sources",
      "Any claim that Gram positivity selects a Hamiltonian, mediator, metric, conserved source, or dynamics"
    ]
  },
  "obstruction_before": [
    "Step 12 established finite amplitude/Gram positivity and cocyclic refinement but did not compare coarse probability, signed scalar measures, real amplitudes, and complex amplitudes.",
    "No finite discriminant separated real from complex amplitude presentations.",
    "No statement located which observations fail to force complex amplitudes or which hidden auxiliary frames evade signed-measure separation.",
    "All physical weak-field, conserved-source, radiation, nonlinear and regulator debts from previous steps remained open."
  ],
  "obstruction_after": [
    "New finite obstruction: nonreal rephasing-invariant cycle B=i/8 excludes a real-scalar amplitude realization when the declared branch-phase intervention is admissible, with exact values 4 versus {1,3,5}.",
    "New non-separation: real-coefficient observations alone are always compatible with a real Gram realization because Re(K) is PSD whenever K is PSD.",
    "Unresolved rival: unrestricted auxiliary signed phase-space measures and bounded-resource analogues are not classified; only arbitrary-oracle use is ruled out as evidence.",
    "Unresolved physical status of a phase reference and relative-phase intervention in relational clock/apparatus histories; no gauge or diffeomorphism transport is supplied.",
    "No local-tomography, tensor-composition, or infinite-dimensional extension of the cycle discriminator is proved.",
    "No conserved-source weak-field spin-2 action/response, radiation, causal asymmetry, Ward/Bianchi identity, or retarded commutator is constructed.",
    "No O(G^2) branch-dependent metric/causal response coefficient, counterterm, regulator, or EFT-versus-UV distinction is supplied.",
    "No ANA-301 Fisher-repair selection-or-failure criterion or constraint/observable algebra is obtained.",
    "No dynamics, Hamiltonian, mediator, or gravitational interpretation is selected; common Gram data do not do so.",
    "Xi remains UNBOUND."
  ],
  "discharged_lifts": [
    "L13-PRESENTATION-HIERARCHY: separated the structural roles of coarse probability, scalar signed measure, real Gram, and complex Gram data under explicitly declared operations.",
    "L13-REAL-COMPLEX-DISCRIMINANT: proved the K3 nonreal cycle certificate and the exact phase-intervention witness excluding real-scalar amplitudes under the declared intervention.",
    "L13-REALPART-NONFORCING: proved that real-part observations alone never force complex amplitudes because Re(K) is PSD for every Hermitian PSD K.",
    "L13-SIGNED-BOUNDARY: recorded that signed measures separate only after restricting auxiliary phase-space frames; unrestricted signed or context-dependent oracles are not excluded."
  ],
  "anticipated_lifts": [
    "L14-ATTACK, anticipated: try to destroy the real-versus-complex separation by adjoining a real orthogonal operator/J or an ancilla, by licensing only phase-free interventions, or by allowing a bounded signed auxiliary frame; this is the scheduled ATTACK step.",
    "L15-ASCEND, anticipated: either move to the conserved-source weak-field two-contour benchmark or to relational material-clock/gauge-dressing branch transport, carrying the cycle discriminant only as a local consistency check.",
    "L16+, anticipated: determine whether phase references can be operationally defined inside relational histories without importing a background clock or gauge frame.",
    "L46/L52, anticipated: construct the conventional conserved-source weak-field spin-2 response and first nonlinear branch-dependent coefficient; proof debt: continuum, gauge, and regulator apparatus absent."
  ],
  "proof_debt": [
    "No host/Nano check, Lean compilation, or independent code replay; check=null. The K3/K4 minors and phase evaluation are hand exact only.",
    "No classification for arbitrary phases, zero coherences, higher-order MUBs, infinite dimensions, or non-Hermitian/noisy records.",
    "No proof that the phase-sensitive intervention is available in a purely relational or gauge-invariant description; it currently uses a declared branch scalar.",
    "No treatment of tensor composition, local tomography, multipartite contextuality, or ancilla-assisted real simulation; these are reserved for the adversarial attack.",
    "No bounded-resource characterization of signed auxiliary phase-space presentations; unrestricted signed measures can fit finite expectation tables.",
    "No presentation-independent obstruction vector: Xi remains UNBOUND and Phi_1/Gamma_2 were not independently reconstructed.",
    "No physical clock/rod/radar or diffeo-invariant transport between branch-dependent metrics.",
    "No conserved-source weak-field spin-2 radiation/causal-asymmetry derivation, conserved current, Ward/Bianchi identity, or retarded commutator.",
    "No O(G^2) branch-dependent response coefficient, counterterm, renormalization or EFT/UV distinction.",
    "No regulator-controlled constraint/observable algebra or gauge-dressing treatment.",
    "No ANA-301 continuum Fisher variation or higher-dimensional local/biharmonic rigidity resolution.",
    "No bounded-rival elimination selecting dynamics, Hamiltonian, mediator, or quantum repair.",
    "No physical Hilbert space, actual metric, causal order, or empirical coupling is derived."
  ],
  "basin_break": null,
  "domain_candidate": {
    "owner": "C-frontier finite record comparison",
    "result": "Rephasing-invariant three-cycle phase and real/coarse versus complex Gram discriminant under a declared phase-sensitive intervention, together with Re(K)-PSD non-forcing control.",
    "status": "PROVED"
  },
  "method_candidate": {
    "name": "Three-cycle Gram phase discriminator",
    "input": "A finite positive-semidefinite Hermitian coherence kernel K on three declared alternatives and an allowed relative-phase intervention on one branch.",
    "output": "Whether a diagonal-rephasing class is compatible with real-scalar amplitudes; nonreal B(K) is a refusal certificate.",
    "preconditions": [
      "Gram positivity is already established or supplied as K>=0.",
      "A phase-sensitive intervention distinguishes complex scalar phases from real multipliers.",
      "Diagonal rephasings are treated only as presentation changes."
    ],
    "failure_witness": "If only real coefficients are queried, or if the only observed data are Re(K), then Re(K) is PSD and the test does not exclude a real Gram realization. An ancilla carrying a declared complex structure also evades the test by changing the presentation assumptions.",
    "candidate": true
  },
  "antibody_candidate": {
    "trigger": "Claiming that all pairwise or real-part interference probabilities force a complex Hilbert presentation, or that a positive diagonal table forces an amplitude presentation.",
    "counterexample": "A complex PSD K has PSD real part and hence a real Gram realization for real-coefficient data; diagonal coarse probabilities carry no off-diagonal data. The genuine complex-only signal requires the nonreal cycle B=i/8 together with an allowed non-real phase intervention.",
    "scope": "Finite declared comparison elements with the stated intervention class; not a theorem about all possible laboratory implementations or ancilla-assisted simulations.",
    "candidate": true
  },
  "lfir_signature": {
    "types_hash_pending": true,
    "shape": "Finite K3 cycle-phase discriminant plus K4 PSD-obstruction certificate and explicit restricted/unrestricted signed-measure boundary.",
    "required_bindings": ["Xi obstruction functional", "relational phase-reference transport", "continuum/conserved-source/regulator data"]
  },
  "next_step": {
    "demand": "Step 14 ATTACK: attempt to refute the finite real-versus-complex separation by realification with an orthogonal complex structure or ancilla, by restricting interventions to phase-insensitive recombinations, and by comparing bounded signed phase-space rivals.",
    "options": [
      "ATTACK the K3 witness using realification with an explicit orthogonal J or an ancilla, and specify exactly which operation/observable must be licensed for complex arithmetic to re-enter.",
      "ATTACK signed-measure separation with a bounded latent phase-space construction and identify the smallest resource/locality/composition constraint that restores separation or makes it unidentifiable.",
      "Defer the attack and ascend to the conserved-source weak-field benchmark; this would violate the mandatory triplet attack ordering."
    ],
    "chosen": "ATTACK the K3 real-versus-complex witness with realification/ancilla and phase-reference restrictions, producing either a minimal emulating real model or the precise operational assumption that excludes it.",
    "reason": "Step 13 isolates a finite nonreal cycle and its intervention dependence. The immediate vulnerability is that real amplitudes augmented with a complex structure, an ancilla, or unobserved phase references can change the presentation class; this must be attacked before importing gravitational or continuum structure.",
    "context_cards": ["R", "prior:TS-FRONTIER-011", "prior:TS-FRONTIER-012"],
    "next_triplet": null
  },
  "verdict": "advance",
  "check": null
}